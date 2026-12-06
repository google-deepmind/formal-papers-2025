module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.ModifiedMatrixVector

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Refined Matrix-Equation Perturbation Bounds for the QX Decomposition

This module proves Theorem 2.1 (equations `(2.1)`–`(2.15)`) of
`arXiv:2502.04698v1` for the `QX` decomposition of centrosymmetric matrices via the refined
matrix-equation approach under standard Lean axioms. Remarks `2.16`–`2.18`, Section 2.2 Remark
`(2.33)`–`(2.35)`, and the source discrepancy counterexamples are formalized in
`Papers.arxiv_2502_04698.RefinedMatrixEquationRemarks`.

## Main declarations

- **Matrix equations `(2.5)`–`(2.6)`, `(2.9)`–`(2.12)`, and sharp quadratic bound `(2.8)`**:
  - `frobNorm_transpose_mul_mul_inv_le` and `frobNorm_transpose_mul_mul_inv_eq_of_sq`: norm
    comparison between `(2.4)` and `frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1`.
  - `qx_perturbed_sylvester_eq` and `qx_perturbed_upx_eq`: symmetric matrix equation `(2.5)` and
    double-cone projection equation `(2.6)` for `ΔX * X⁻¹`.
  - `frobNorm_deltaX_mul_inv_le_of_strict`, `frobNorm_deltaX_mul_inv_le`, and
    `frobNorm_deltaX_mul_inv_sq_le`: sharp quadratic bound `(2.8)`, `frobNorm (ΔX * X⁻¹) ≤ 1 / √2`,
    and squared bound `(2.14)`.
  - `frobNorm_deltaX_mul_scaled_inv_le`: scaled relative bound `(2.9)` for `ΔX * (D⁻¹ * X)⁻¹`.
  - `qx_perturbed_deltaQ_eq` and `qx_perturbed_transpose_mul_deltaQ_eq`: equations
    `(2.10)`–`(2.12)`.
- **Theorem 2.1**:
  - `frobNorm_deltaX_le_of_centroPosDiag` and `frobNorm_deltaX_le`: perturbation bound `(2.2)` on
    `frobNorm ΔX` with constant `Real.sqrt 6 + Real.sqrt 3`.
  - `frobNorm_deltaQ_le_of_centroPosDiag` and `frobNorm_deltaQ_le`: exact perturbation bound `(2.3)`
    on `frobNorm ΔQ` for general rectangular `m ≥ n` centrosymmetric matrices.
  - `refined_perturbation_thm21` and `refined_perturbation_thm21_of_sq`: unified Theorem 2.1
    statement and its square-matrix specialization.

## Formalization Notes

- **Equation `(2.4)` in Theorem 2.1 (`paper_2.tex`, L307–309) for rectangular `m > n`**:
  Printed `(2.4)` requires only `‖Qᵀ ΔA X⁻¹‖_F ≤ √(3/2) - 1` alongside `‖ΔA A†‖_2 < 1`. When
  `m > n`, a centrosymmetric perturbation `ΔA` in `ker(Qᵀ)` satisfies `Qᵀ ΔA X⁻¹ = 0` and
  `ΔA A† = 0` while `‖ΔA X⁻¹‖_F` can be arbitrarily large, causing `‖ΔX X⁻¹‖_F > 1 / √2`
  (see `erratum_thm21_square_assumption_counterexample` in `RefinedMatrixEquationRemarks`). Under
  the repaired hypothesis `frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1` (which agrees with `(2.4)`
  when `m = n` since `Q * Qᵀ = 1`), exact `(2.3)` holds for all rectangular `m ≥ n`.

## Source correspondence

- `arXiv:2502.04698v1`, Section 2.1 (Refined Matrix Equation Method), Theorem 2.1
  (Equations `(2.1)`–`(2.15)`, pp. 6–8): `qx_perturbed_sylvester_eq`, `qx_perturbed_upx_eq`,
  `frobNorm_deltaX_mul_inv_le`, `frobNorm_deltaX_mul_inv_sq_le`,
  `frobNorm_deltaX_mul_scaled_inv_le`, `qx_perturbed_deltaQ_eq`,
  `qx_perturbed_transpose_mul_deltaQ_eq`, `frobNorm_deltaX_le`, `frobNorm_deltaQ_le`,
  `refined_perturbation_thm21`, and `refined_perturbation_thm21_of_sq`.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 1. Matrix equations `(2.5)`–`(2.6)`, `(2.10)`–`(2.12)`, and sharp bound `(2.8)` -/

section MatrixEquationsAndSharpBound

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

private lemma zero_lt_sqrt_three_halves_sub_one : 0 < Real.sqrt (3 / 2) - 1 := by
  have h1 : (1 : ℝ) < Real.sqrt (3 / 2) := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  linarith

private lemma sqrt_three_halves_sub_one_lt_one : Real.sqrt (3 / 2) - 1 < 1 := by
  have h2 : Real.sqrt (3 / 2) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma two_mul_add_sq_sqrt_three_halves_sub_one :
    2 * (Real.sqrt (3 / 2) - 1) + (Real.sqrt (3 / 2) - 1) ^ 2 = 1 / 2 := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt_two_mul_sqrt_three_halves : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
  refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  ring

private lemma sqrt_two_mul_sqrt_three : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  ring

private lemma one_div_one_sub_inv_sqrt_two : 1 / (1 - 1 / Real.sqrt 2) = 2 + Real.sqrt 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1_lt; linarith
  field_simp [hsqrt2_pos.ne', hden.ne']; linarith

private lemma sqrt_three_div_sqrt_two_sub_one :
    Real.sqrt 3 / (Real.sqrt 2 - 1) = Real.sqrt 6 + Real.sqrt 3 := by
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h23 := sqrt_two_mul_sqrt_three
  field_simp [(show 0 < Real.sqrt 2 - 1 by linarith).ne']
  calc Real.sqrt 3 = (Real.sqrt 2 ^ 2 - 1) * Real.sqrt 3 := by rw [hsq2]; ring
    _ = (Real.sqrt 2 - 1) * (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 3) := by ring
    _ = (Real.sqrt 2 - 1) * (Real.sqrt 6 + Real.sqrt 3) := by rw [h23]

private lemma hasPosConeDiag_one {n : ℕ} : HasPosConeDiag (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [hasPosConeDiag_def]
  exact ⟨fun i hi ↦ by simp [ne_of_lt hi], fun i _ ↦ by simp⟩

/-- Because `Q` has orthonormal columns (`spectralNorm Qᵀ ≤ 1`), `‖Qᵀ ΔA X⁻¹‖_F ≤ ‖ΔA X⁻¹‖_F`. -/
theorem frobNorm_transpose_mul_mul_inv_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : IsQXFactorization A Q X) :
    frobNorm (Qᵀ * ΔA * X⁻¹) ≤ frobNorm (ΔA * X⁻¹) := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  calc frobNorm (Qᵀ * ΔA * X⁻¹)
      = frobNorm (Qᵀ * (ΔA * X⁻¹)) := by simp only [Matrix.mul_assoc]
    _ ≤ spectralNorm Qᵀ * frobNorm (ΔA * X⁻¹) := frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
    _ ≤ 1 * frobNorm (ΔA * X⁻¹) :=
        mul_le_mul_of_nonneg_right
          (by rw [spectralNorm_transpose]; exact hQP.spectralNorm_le_one) (frobNorm_nonneg _)
    _ = frobNorm (ΔA * X⁻¹) := one_mul _

/-- For square `m = n`, `(2.4)` coincides with `frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1`
because `Q * Qᵀ = 1`. -/
theorem frobNorm_transpose_mul_mul_inv_eq_of_sq {n : ℕ} {A Q ΔA : Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : IsQXFactorization A Q X) :
    frobNorm (Qᵀ * ΔA * X⁻¹) = frobNorm (ΔA * X⁻¹) := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hrew : Q * (Qᵀ * ΔA * X⁻¹) = ΔA * X⁻¹ := by
    calc Q * (Qᵀ * ΔA * X⁻¹) = (Q * Qᵀ) * ΔA * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ΔA * X⁻¹ := by rw [hQP.mul_transpose_eq_one, Matrix.one_mul]
  calc frobNorm (Qᵀ * ΔA * X⁻¹)
      = frobNorm (Q * (Qᵀ * ΔA * X⁻¹)) :=
        (frobNorm_mul_of_transpose_mul_self hQP.transpose_mul_self _).symm
    _ = frobNorm (ΔA * X⁻¹) := by rw [hrew]

/-- **Equation `(2.5)`**: symmetric matrix equation satisfied by `ΔX * X⁻¹` for any perturbed
strict `QX` factorization `A + ΔA = (Q + ΔQ) * (X + ΔX)`. -/
theorem qx_perturbed_sylvester_eq {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ =
      Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ + X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹ - X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹ := by
  obtain ⟨hQP, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨hQP', _, _, hAX'⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hAgram : Aᵀ * A = Xᵀ * X := by
    rw [hAX, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X, hQP.transpose_mul_self,
      Matrix.one_mul]
  have hAgram' : (A + ΔA)ᵀ * (A + ΔA) = (X + ΔX)ᵀ * (X + ΔX) := by
    rw [hAX', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q + ΔQ)ᵀ (Q + ΔQ),
      hQP'.transpose_mul_self, Matrix.one_mul]
  have hcross : Xᵀ * ΔX + ΔXᵀ * X = Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX := by
    have hL : (A + ΔA)ᵀ * (A + ΔA) = Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA := by
      calc (A + ΔA)ᵀ * (A + ΔA)
          = Aᵀ * A + Aᵀ * ΔA + ΔAᵀ * A + ΔAᵀ * ΔA := by
              rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
        _ = Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA := by
              rw [hAgram, hAX, transpose_mul]; simp only [Matrix.mul_assoc]
    have hR : (X + ΔX)ᵀ * (X + ΔX) = Xᵀ * X + (Xᵀ * ΔX + ΔXᵀ * X) + ΔXᵀ * ΔX := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hL, hR] at hAgram'
    have hsub := congrArg (fun M ↦ M - Xᵀ * X - ΔXᵀ * ΔX) hAgram'
    abel_nf at hsub ⊢; exact hsub.symm
  have hmul := congrArg (fun M ↦ X⁻¹ᵀ * M * X⁻¹) hcross
  have hLHS : X⁻¹ᵀ * (Xᵀ * ΔX + ΔXᵀ * X) * X⁻¹ = ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul]
    calc X⁻¹ᵀ * (Xᵀ * ΔX) * X⁻¹ + X⁻¹ᵀ * (ΔXᵀ * X) * X⁻¹
        = (X * X⁻¹)ᵀ * (ΔX * X⁻¹) + X⁻¹ᵀ * ΔXᵀ * (X * X⁻¹) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ := by
            rw [X.mul_nonsing_inv hdetX, transpose_one, Matrix.one_mul, Matrix.mul_one,
              transpose_mul]
  have hRHS : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ =
      Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ + X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹ - X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    have ht1 : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹ = Qᵀ * ΔA * X⁻¹ := by
      calc X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹ = (X * X⁻¹)ᵀ * Qᵀ * ΔA * X⁻¹ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * ΔA * X⁻¹ := by rw [X.mul_nonsing_inv hdetX, transpose_one, Matrix.one_mul]
    have ht2 : X⁻¹ᵀ * (ΔAᵀ * Q * X) * X⁻¹ = (Qᵀ * ΔA * X⁻¹)ᵀ := by
      calc X⁻¹ᵀ * (ΔAᵀ * Q * X) * X⁻¹ = X⁻¹ᵀ * ΔAᵀ * Q * (X * X⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = X⁻¹ᵀ * ΔAᵀ * Q := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
        _ = (Qᵀ * ΔA * X⁻¹)ᵀ := by
            rw [transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [ht1, ht2]; simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS] at hmul; exact hmul

/-- **Equation `(2.6)`**: double-cone projection equation for `ΔX * X⁻¹`. -/
theorem qx_perturbed_upx_eq {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    ΔX * X⁻¹ =
      upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) + upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) -
        upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) := by
  obtain ⟨_, hXX, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, hXX', _, _⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have hΔX : IsXMatrix ΔX := by simpa only [add_sub_cancel_left] using hXX'.sub hXX
  have hsylv := congrArg upx (qx_perturbed_sylvester_eq hQX hQX')
  rw [(hΔX.mul hXX.inv).upx_add_transpose, upx_sub, upx_add] at hsylv; exact hsylv

/-- **Equation `(2.10)`**: expression for `ΔQ` in terms of `ΔA * X⁻¹` and `ΔX * X⁻¹`. -/
theorem qx_perturbed_deltaQ_eq {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    ΔQ = ΔA * X⁻¹ - (Q + ΔQ) * ΔX * X⁻¹ := by
  obtain ⟨_, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, _, _, hAX'⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hΔA : ΔA = ΔQ * X + (Q + ΔQ) * ΔX := by
    have h1 : A + ΔA = Q * X + (ΔQ * X + (Q + ΔQ) * ΔX) := by
      rw [hAX']; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hAX] at h1; exact add_left_cancel h1
  have hmul := congrArg (fun M ↦ M * X⁻¹) hΔA
  rw [Matrix.add_mul, Matrix.mul_assoc ΔQ X X⁻¹, X.mul_nonsing_inv hdetX, Matrix.mul_one] at hmul
  exact eq_sub_of_add_eq hmul.symm

/-- **Equations `(2.11)`–`(2.12)`**: `Qᵀ * ΔQ` expanded via `lowx` and `upx`. -/
theorem qx_perturbed_transpose_mul_deltaQ_eq {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    Qᵀ * ΔQ =
      (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) - upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) +
        upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) - Qᵀ * ΔQ * ΔX * X⁻¹ := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have h1 : Qᵀ * ΔQ = Qᵀ * ΔA * X⁻¹ - ΔX * X⁻¹ - Qᵀ * ΔQ * ΔX * X⁻¹ := by
    have hmul := congrArg (fun M ↦ Qᵀ * M) (qx_perturbed_deltaQ_eq hQX hQX')
    have hQ : Qᵀ * ((Q + ΔQ) * ΔX * X⁻¹) = ΔX * X⁻¹ + Qᵀ * ΔQ * ΔX * X⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_add, hQP.transpose_mul_self,
        Matrix.add_mul, Matrix.one_mul, Matrix.add_mul]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Qᵀ ΔA X⁻¹, hQ] at hmul
    calc Qᵀ * ΔQ = Qᵀ * ΔA * X⁻¹ - (ΔX * X⁻¹ + Qᵀ * ΔQ * ΔX * X⁻¹) := hmul
      _ = Qᵀ * ΔA * X⁻¹ - ΔX * X⁻¹ - Qᵀ * ΔQ * ΔX * X⁻¹ := by abel
  calc Qᵀ * ΔQ
      = Qᵀ * ΔA * X⁻¹ - ΔX * X⁻¹ - Qᵀ * ΔQ * ΔX * X⁻¹ := h1
    _ = (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) - upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) +
          upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) - Qᵀ * ΔQ * ΔX * X⁻¹ := by
        rw [qx_perturbed_upx_eq hQX hQX', ← sub_upx_add_transpose]; abel

private lemma frobNorm_qxPsi_one_le {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q 1 F Z) ≤
      (Real.sqrt 2 * frobNorm (Qᵀ * F) + (1 / Real.sqrt 2) * frobNorm F ^ 2) +
        (1 / Real.sqrt 2) * frobNorm Z ^ 2 := by
  rw [qxPsi_eq_upx_mul (isXMatrix_one.isDoubleCone) Q F Z]
  simp only [inv_one, transpose_one, Matrix.mul_one, Matrix.one_mul]
  have hsym : (Fᵀ * F - Zᵀ * Z).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_mul,
      transpose_transpose]
  have hlin : frobNorm (upx (Qᵀ * F + Fᵀ * Q)) ≤ Real.sqrt 2 * frobNorm (Qᵀ * F) := by
    have htr : (Qᵀ * F)ᵀ = Fᵀ * Q := by rw [transpose_mul, transpose_transpose]
    rw [← htr]; exact frobNorm_upx_add_transpose_le (Qᵀ * F)
  have hquad : frobNorm (upx (Fᵀ * F - Zᵀ * Z)) ≤
      (1 / Real.sqrt 2) * (frobNorm F ^ 2 + frobNorm Z ^ 2) := by
    calc frobNorm (upx (Fᵀ * F - Zᵀ * Z))
        ≤ (1 / Real.sqrt 2) * frobNorm (Fᵀ * F - Zᵀ * Z) := frobNorm_upx_le_of_isSymm hsym
      _ ≤ (1 / Real.sqrt 2) * (frobNorm (Fᵀ * F) + frobNorm (Zᵀ * Z)) :=
          mul_le_mul_of_nonneg_left (frobNorm_sub_le _ _) (by positivity)
      _ ≤ (1 / Real.sqrt 2) * (frobNorm Fᵀ * frobNorm F + frobNorm Zᵀ * frobNorm Z) :=
          mul_le_mul_of_nonneg_left (add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _))
            (by positivity)
      _ = (1 / Real.sqrt 2) * (frobNorm F ^ 2 + frobNorm Z ^ 2) := by
          rw [frobNorm_transpose, frobNorm_transpose, sq, sq]
  calc frobNorm (upx (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zᵀ * Z)))
      = frobNorm (upx (Qᵀ * F + Fᵀ * Q) + upx (Fᵀ * F - Zᵀ * Z)) := by rw [upx_add]
    _ ≤ frobNorm (upx (Qᵀ * F + Fᵀ * Q)) + frobNorm (upx (Fᵀ * F - Zᵀ * Z)) :=
        frobNorm_add_le _ _
    _ ≤ Real.sqrt 2 * frobNorm (Qᵀ * F) +
          (1 / Real.sqrt 2) * (frobNorm F ^ 2 + frobNorm Z ^ 2) := add_le_add hlin hquad
    _ = (Real.sqrt 2 * frobNorm (Qᵀ * F) + (1 / Real.sqrt 2) * frobNorm F ^ 2) +
          (1 / Real.sqrt 2) * frobNorm Z ^ 2 := by ring

private lemma frobNorm_qxPsi_one_sub_le {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q 1 F Z₁ - qxPsi Q 1 F Z₂) ≤
      (1 / Real.sqrt 2) * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
  rw [qxPsi_eq_upx_mul (isXMatrix_one.isDoubleCone) Q F Z₁,
    qxPsi_eq_upx_mul (isXMatrix_one.isDoubleCone) Q F Z₂]
  simp only [inv_one, transpose_one, Matrix.mul_one, Matrix.one_mul, ← upx_sub]
  have hdiff_eq : (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Z₁ᵀ * Z₁)) -
      (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Z₂ᵀ * Z₂)) = Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁ := by abel
  rw [hdiff_eq]
  have hsym : (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_mul,
      transpose_transpose]
  calc frobNorm (upx (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁))
      ≤ (1 / Real.sqrt 2) * frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) := frobNorm_upx_le_of_isSymm hsym
    _ ≤ (1 / Real.sqrt 2) * ((frobNorm Z₂ + frobNorm Z₁) * frobNorm (Z₂ - Z₁)) :=
        mul_le_mul_of_nonneg_left (frobNorm_transpose_mul_self_sub_le Z₂ Z₁) (by positivity)
    _ = (1 / Real.sqrt 2) * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
        rw [add_comm (frobNorm Z₂) (frobNorm Z₁), frobNorm_sub_comm Z₂ Z₁]; ring

private lemma hasPosConeDiag_one_add_of_frobNorm_lt_one {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : IsXMatrix Z) (hZn : frobNorm Z < 1) :
    HasPosConeDiag (1 + Z) := by
  have h1Z : IsXMatrix (1 + Z) := isXMatrix_one.add hZ
  rw [h1Z.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [weaverBlock1_add, weaverBlock1_one, Matrix.add_apply, Matrix.one_apply_eq]
    have hle : |weaverBlock1 Z i i| ≤ frobNorm Z := by
      refine (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg Z)).mp ?_
      rw [sq_abs, hZ.isCentrosymmetric.frobNorm_sq_eq_weaverBlocks]
      have h1 := (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg _)).mpr
        (abs_apply_le_frobNorm (weaverBlock1 Z) i i)
      rw [sq_abs] at h1; exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
    linarith [(abs_lt.mp (hle.trans_lt hZn)).1]
  · rw [weaverBlock2_add, weaverBlock2_one, Matrix.add_apply, Matrix.one_apply_eq]
    have hle : |weaverBlock2 Z i i| ≤ frobNorm Z := by
      refine (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg Z)).mp ?_
      rw [sq_abs, hZ.isCentrosymmetric.frobNorm_sq_eq_weaverBlocks]
      have h2 := (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg _)).mpr
        (abs_apply_le_frobNorm (weaverBlock2 Z) i i)
      rw [sq_abs] at h2; exact h2.trans (le_add_of_nonneg_left (sq_nonneg _))
    linarith [(abs_lt.mp (hle.trans_lt hZn)).1]

private lemma hasPosConeDiag_mul_of_isXMatrix {n : ℕ} {U X : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsXMatrix U) (hUpos : HasPosConeDiag U) (hX : IsXMatrix X) (hXpos : HasPosConeDiag X) :
    HasPosConeDiag (U * X) := by
  have hUX : IsXMatrix (U * X) := hU.mul hX
  rw [hUX.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks]
  obtain ⟨hU1, hU2⟩ := (hU.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks).mp hUpos
  obtain ⟨hX1, hX2⟩ := (hX.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks).mp hXpos
  obtain ⟨_, hUut1, hUut2⟩ := isXMatrix_iff_weaverBlocks.mp hU
  obtain ⟨_, hXut1, hXut2⟩ := isXMatrix_iff_weaverBlocks.mp hX
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hU.isCentrosymmetric.weaverBlock1_mul hX.isCentrosymmetric, Matrix.mul_apply,
      Finset.sum_eq_single i]
    · exact mul_pos (hU1 i) (hX1 i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hUut1 hlt, zero_mul]
      · rw [hXut1 hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hU.isCentrosymmetric.weaverBlock2_mul hX.isCentrosymmetric, Matrix.mul_apply,
      Finset.sum_eq_single i]
    · exact mul_pos (hU2 i) (hX2 i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hUut2 hlt, zero_mul]
      · rw [hXut2 hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma existsUnique_qxPsi_one_fixedPoint {m n : ℕ} {Q F : Matrix (Fin m) (Fin n) ℝ}
    (hQP : IsPerplecticCols Q) (hF : IsCentrosymmetric F)
    (hopen : 4 * frobNorm (Qᵀ * F) + 2 * frobNorm F ^ 2 < 1) :
    let b : ℝ := Real.sqrt 2 * frobNorm (Qᵀ * F) + (1 / Real.sqrt 2) * frobNorm F ^ 2
    let c : ℝ := 1 / Real.sqrt 2
    ∃ (dQ : Matrix (Fin m) (Fin n) ℝ) (Zstar : Matrix (Fin n) (Fin n) ℝ),
      IsQXFactorization (Q + F) (Q + dQ) (1 + Zstar) ∧
        frobNorm Zstar ≤ lyapunovRoot b c ∧ lyapunovRoot b c < 1 / Real.sqrt 2 := by
  intro b c
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.frobeniusNormedSpace
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_pos : 0 < c := div_pos zero_lt_one hsqrt2_pos
  have hb_nn : 0 ≤ b :=
    add_nonneg (mul_nonneg hsqrt2_pos.le (frobNorm_nonneg _)) (mul_nonneg hc_pos.le (sq_nonneg _))
  have h4cb : 4 * c * b = 4 * frobNorm (Qᵀ * F) + 2 * frobNorm F ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp only [b, c]; field_simp [hsqrt2_pos.ne']; nlinarith
  have hcb : c * b < 1 / 4 := by linarith
  let ρ : ℝ := lyapunovRoot b c
  have hρ_nn : 0 ≤ ρ := lyapunovRoot_nonneg hb_nn c
  have hρ_eq : b + c * ρ ^ 2 = ρ := add_mul_lyapunovRoot_sq_eq (show 4 * c * b ≤ 1 by linarith)
  let B : Set (Matrix (Fin n) (Fin n) ℝ) :=
    { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z ∧ frobNorm Z ≤ ρ }
  have hB_closed : IsClosed B := by
    have hX_closed : IsClosed { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z } := by
      have heq : { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z } =
          (⋂ i : Fin n, ⋂ j : Fin n, { Z | Z i.rev j.rev = Z i j }) ∩
            (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : coneDepth j < coneDepth i), { Z | Z i j = 0 }) := by
        ext Z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isXMatrix_def,
          isCentrosymmetric_iff_apply, isDoubleCone_def]
      rw [heq]
      exact IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((continuous_apply j.rev).comp (continuous_apply i.rev))
            ((continuous_apply j).comp (continuous_apply i)))
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const)
    have hnorm_closed : IsClosed { Z : Matrix (Fin n) (Fin n) ℝ | frobNorm Z ≤ ρ } := by
      simp only [frobNorm_eq_frobenius_norm]
      exact isClosed_le continuous_norm continuous_const
    exact hX_closed.inter hnorm_closed
  have h0_mem : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ B :=
    ⟨isXMatrix_zero, by simpa only [frobNorm_zero] using hρ_nn⟩
  have hB_maps : Set.MapsTo (qxPsi Q 1 F) B B := by
    intro Z hZ
    refine ⟨isXMatrix_qxPsi hQP.isCentrosymmetric isXMatrix_one hF hZ.1.isCentrosymmetric, ?_⟩
    have hZsq : frobNorm Z ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (frobNorm_nonneg Z) hρ_nn).mpr hZ.2
    calc frobNorm (qxPsi Q 1 F Z) ≤ b + c * frobNorm Z ^ 2 := frobNorm_qxPsi_one_le Q F Z
      _ ≤ b + c * ρ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hZsq hc_pos.le]
      _ = ρ := hρ_eq
  let K : NNReal := ⟨2 * c * ρ, mul_nonneg (mul_nonneg zero_le_two hc_pos.le) hρ_nn⟩
  let f : B → B := hB_maps.restrict (qxPsi Q 1 F) B B
  have hf_lip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ ↦ ?_
    have hdl : dist (f ⟨Z₁, hZ₁⟩) (f ⟨Z₂, hZ₂⟩) = frobNorm (qxPsi Q 1 F Z₁ - qxPsi Q 1 F Z₂) := by
      change ‖qxPsi Q 1 F Z₁ - qxPsi Q 1 F Z₂‖ = _; exact (frobNorm_eq_frobenius_norm _).symm
    have hdr : dist (⟨Z₁, hZ₁⟩ : B) ⟨Z₂, hZ₂⟩ = frobNorm (Z₁ - Z₂) := by
      change ‖Z₁ - Z₂‖ = _; exact (frobNorm_eq_frobenius_norm _).symm
    rw [hdl, hdr]
    calc frobNorm (qxPsi Q 1 F Z₁ - qxPsi Q 1 F Z₂)
        ≤ c * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) :=
          frobNorm_qxPsi_one_sub_le Q F Z₁ Z₂
      _ ≤ c * (ρ + ρ) * frobNorm (Z₁ - Z₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hZ₁.2 hZ₂.2) hc_pos.le) (frobNorm_nonneg _)
      _ = (2 * c * ρ) * frobNorm (Z₁ - Z₂) := by ring
  have hf_con : ContractingWith K f := ⟨two_mul_mul_lyapunovRoot_lt_one hcb, hf_lip⟩
  have h0_edist : edist (0 : Matrix (Fin n) (Fin n) ℝ) (qxPsi Q 1 F 0) ≠ ⊤ := edist_ne_top _ _
  let Zstar : Matrix (Fin n) (Fin n) ℝ :=
    ContractingWith.efixedPoint' (qxPsi Q 1 F) hB_closed.isComplete hB_maps hf_con 0 h0_mem h0_edist
  have hZstar_mem :=
    ContractingWith.efixedPoint_mem' hB_closed.isComplete hB_maps hf_con h0_mem h0_edist
  have hZstar_fp :=
    ContractingWith.efixedPoint_isFixedPt' hB_closed.isComplete hB_maps hf_con h0_mem h0_edist
  have hρ_lt : ρ < 1 / Real.sqrt 2 := by
    have hinv : 1 / (2 * c) = 1 / Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      dsimp only [c]; field_simp [hsqrt2_pos.ne']; linarith
    exact (lyapunovRoot_lt_inv_two_mul hc_pos hcb).trans_eq hinv
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hZstar_lt_one : frobNorm Zstar < 1 :=
    (hZstar_mem.2.trans_lt hρ_lt).trans ((div_lt_one hsqrt2_pos).mpr h1_lt_sqrt2)
  have hZstar_pos := hasPosConeDiag_one_add_of_frobNorm_lt_one hZstar_mem.1 hZstar_lt_one
  have hZstar_X : IsXMatrix (1 + Zstar) := isXMatrix_one.add hZstar_mem.1
  have hdetU : IsUnit (1 + Zstar).det :=
    (1 + Zstar).isUnit_iff_isUnit_det.mp (hZstar_X.isUnit_of_hasPosConeDiag hZstar_pos)
  have hZstar_eq : Zstar = upx (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zstarᵀ * Zstar)) := by
    have hfp : qxPsi Q 1 F Zstar = Zstar := hZstar_fp
    have hq : qxPsi Q 1 F Zstar = upx (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zstarᵀ * Zstar)) := by
      rw [qxPsi_eq_upx_mul isXMatrix_one.isDoubleCone]
      simp only [inv_one, transpose_one, Matrix.mul_one, Matrix.one_mul]
    exact hfp.symm.trans hq
  have hsymm_eq : Zstar + Zstarᵀ = Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zstarᵀ * Zstar) := by
    have hS : (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zstarᵀ * Zstar)).IsSymm := by
      rw [IsSymm]; simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose]
      abel
    conv_lhs => rw [hZstar_eq]
    exact IsSymm.upx_add_transpose hS
  have hgram : (Q + F)ᵀ * (Q + F) = (1 + Zstar)ᵀ * (1 + Zstar) := by
    calc (Q + F)ᵀ * (Q + F)
        = Qᵀ * Q + Qᵀ * F + Fᵀ * Q + Fᵀ * F := by
            rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = 1 + (Qᵀ * F + Fᵀ * Q + (Fᵀ * F - Zstarᵀ * Zstar)) + Zstarᵀ * Zstar := by
            rw [hQP.transpose_mul_self]; abel
      _ = 1 + (Zstar + Zstarᵀ) + Zstarᵀ * Zstar := by rw [← hsymm_eq]
      _ = (1 + Zstar)ᵀ * (1 + Zstar) := by
            simp only [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add,
              Matrix.one_mul, Matrix.mul_one]
            abel
  let Qnew : Matrix (Fin m) (Fin n) ℝ := (Q + F) * (1 + Zstar)⁻¹
  let dQ : Matrix (Fin m) (Fin n) ℝ := Qnew - Q
  have hQeq : Q + dQ = Qnew := add_sub_cancel Q Qnew
  have hQnew_orth : Qnewᵀ * Qnew = 1 := by
    dsimp [Qnew]
    calc ((Q + F) * (1 + Zstar)⁻¹)ᵀ * ((Q + F) * (1 + Zstar)⁻¹)
        = (1 + Zstar)⁻¹ᵀ * ((Q + F)ᵀ * (Q + F)) * (1 + Zstar)⁻¹ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (1 + Zstar)⁻¹ᵀ * ((1 + Zstar)ᵀ * (1 + Zstar)) * (1 + Zstar)⁻¹ := by rw [hgram]
      _ = ((1 + Zstar) * (1 + Zstar)⁻¹)ᵀ * ((1 + Zstar) * (1 + Zstar)⁻¹) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(1 + Zstar).mul_nonsing_inv hdetU, transpose_one, Matrix.one_mul]
  have hQnew_P : IsPerplecticCols (Q + dQ) :=
    hQeq.symm ▸ isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
      ⟨(hQP.isCentrosymmetric.add hF).mul hZstar_X.isCentrosymmetric.inv, hQnew_orth⟩
  have hfac : Q + F = (Q + dQ) * (1 + Zstar) := by
    rw [hQeq]; dsimp [Qnew]
    rw [Matrix.mul_assoc, (1 + Zstar).nonsing_inv_mul hdetU, Matrix.mul_one]
  exact ⟨dQ, Zstar, (isQXFactorization_def (Q + F) (Q + dQ) (1 + Zstar)).mpr
    ⟨hQnew_P, hZstar_X, hZstar_pos, hfac⟩, hZstar_mem.2, hρ_lt⟩

/-- Open-region form of **Equation `(2.8)`**: whenever
`4 * frobNorm (Qᵀ * ΔA * X⁻¹) + 2 * frobNorm (ΔA * X⁻¹) ^ 2 < 1` (in particular whenever
`frobNorm (ΔA * X⁻¹) < Real.sqrt (3 / 2) - 1`), `ΔX * X⁻¹` satisfies `(2.8)` and strictly
`frobNorm (ΔX * X⁻¹) < 1 / Real.sqrt 2`. -/
theorem frobNorm_deltaX_mul_inv_le_of_strict {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hopen : 4 * frobNorm (Qᵀ * ΔA * X⁻¹) + 2 * frobNorm (ΔA * X⁻¹) ^ 2 < 1) :
    frobNorm (ΔX * X⁻¹) ≤
        (1 / Real.sqrt 2) *
          (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) ∧
      frobNorm (ΔX * X⁻¹) < 1 / Real.sqrt 2 := by
  obtain ⟨hQP, hXX, hXpos, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hopen' : 4 * frobNorm (Qᵀ * (ΔA * X⁻¹)) + 2 * frobNorm (ΔA * X⁻¹) ^ 2 < 1 := by
    simpa only [Matrix.mul_assoc] using hopen
  obtain ⟨dQ', Zstar, hQF, hZle, hZlt⟩ :=
    existsUnique_qxPsi_one_fixedPoint hQP (hΔA.mul hXX.isCentrosymmetric.inv) hopen'
  obtain ⟨hQP2, hZ1X, hZ1pos, hQF_eq⟩ :=
    (isQXFactorization_def (Q + ΔA * X⁻¹) (Q + dQ') (1 + Zstar)).mp hQF
  have hfac_full : A + ΔA = (Q + dQ') * ((1 + Zstar) * X) := by
    calc A + ΔA = Q * X + (ΔA * X⁻¹) * X := by
            rw [hAX, Matrix.mul_assoc, X.nonsing_inv_mul hdetX, Matrix.mul_one]
      _ = (Q + ΔA * X⁻¹) * X := by rw [Matrix.add_mul]
      _ = (Q + dQ') * ((1 + Zstar) * X) := by rw [hQF_eq, Matrix.mul_assoc]
  have hQX2 : IsQXFactorization (A + ΔA) (Q + dQ') ((1 + Zstar) * X) :=
    (isQXFactorization_def (A + ΔA) (Q + dQ') ((1 + Zstar) * X)).mpr
      ⟨hQP2, hZ1X.mul hXX, hasPosConeDiag_mul_of_isXMatrix hZ1X hZ1pos hXX hXpos, hfac_full⟩
  obtain ⟨_, hXeq⟩ := isQXFactorization_unique hQX' hQX2
  have hdX_eq : ΔX = Zstar * X :=
    add_left_cancel (by rw [hXeq, Matrix.add_mul, Matrix.one_mul, add_comm])
  have hZ_eq : ΔX * X⁻¹ = Zstar := by
    rw [hdX_eq, Matrix.mul_assoc, X.mul_nonsing_inv hdetX, Matrix.mul_one]
  rw [hZ_eq]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let b : ℝ :=
    Real.sqrt 2 * frobNorm (Qᵀ * (ΔA * X⁻¹)) + (1 / Real.sqrt 2) * frobNorm (ΔA * X⁻¹) ^ 2
  let c : ℝ := 1 / Real.sqrt 2
  have h4cb : 4 * c * b = 4 * frobNorm (Qᵀ * ΔA * X⁻¹) + 2 * frobNorm (ΔA * X⁻¹) ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp only [b, c]; rw [Matrix.mul_assoc]; field_simp [hsqrt2_pos.ne']; nlinarith
  have hlyap : lyapunovRoot b c =
      (1 / Real.sqrt 2) *
        (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) := by
    have h1 := two_mul_mul_lyapunovRoot (b := b) (c := c) (by linarith)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h2 : 2 * c = Real.sqrt 2 := by
      dsimp only [c]; field_simp [hsqrt2_pos.ne']; linarith
    rw [h2, h4cb,
      show 1 - (4 * frobNorm (Qᵀ * ΔA * X⁻¹) + 2 * frobNorm (ΔA * X⁻¹) ^ 2) =
        1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2 by ring] at h1
    field_simp [hsqrt2_pos.ne'] at h1 ⊢
    exact h1
  exact ⟨hZle.trans_eq hlyap, hZle.trans_lt hZlt⟩

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Equation `(2.8)`** under the repaired closed threshold
`frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1`: proves both the sharp quadratic root bound `(2.8)`
and `frobNorm (ΔX * X⁻¹) ≤ 1 / Real.sqrt 2`. -/
theorem frobNorm_deltaX_mul_inv_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm (ΔX * X⁻¹) ≤
        (1 / Real.sqrt 2) *
          (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) ∧
      frobNorm (ΔX * X⁻¹) ≤ 1 / Real.sqrt 2 := by
  have hq_le : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ frobNorm (ΔA * X⁻¹) :=
    frobNorm_transpose_mul_mul_inv_le hQX
  have hdisc_nn :
      0 ≤ 1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2 := by
    have h1 := two_mul_add_sq_sqrt_three_halves_sub_one
    nlinarith [frobNorm_nonneg (Qᵀ * ΔA * X⁻¹), frobNorm_nonneg (ΔA * X⁻¹)]
  rcases lt_or_eq_of_le (sub_nonneg.mp hdisc_nn) with hopen | hclosed
  · obtain ⟨h1, h2⟩ := frobNorm_deltaX_mul_inv_le_of_strict hQX hΔA hQX' (by linarith)
    exact ⟨h1, h2.le⟩
  · obtain ⟨hQP, hXX, hXpos, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
    have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp only [t]; linarith
    have ht_lt1 : ∀ k : ℕ, t k < 1 := fun k ↦ by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      dsimp only [t]; linarith
    have hseq_exists : ∀ k : ℕ,
        ∃ dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
          IsQXFactorization (A + t k • ΔA) (Q + dQX.1) (X + dQX.2) ∧
            frobNorm (dQX.2 * X⁻¹) ≤ 1 / Real.sqrt 2 := by
      intro k
      have hk_cond : frobNorm ((t k • ΔA) * X⁻¹) < Real.sqrt (3 / 2) - 1 := by
        rw [Matrix.smul_mul, frobNorm_smul, abs_of_pos (ht_pos k)]
        nlinarith [ht_lt1 k, zero_lt_sqrt_three_halves_sub_one, frobNorm_nonneg (ΔA * X⁻¹)]
      have hk_pert : spectralNorm ((t k • ΔA) * A.pinv) < 1 := by
        rw [hQX.spectralNorm_mul_pinv_eq]
        exact (spectralNorm_le_frobNorm _).trans_lt (hk_cond.trans sqrt_three_halves_sub_one_lt_one)
      obtain ⟨dQX, hdQX, _⟩ :=
        existsUnique_perturbation_isQXFactorization hQX (hΔA.smul (t k)) hk_pert
      have hk_open :
          4 * frobNorm (Qᵀ * (t k • ΔA) * X⁻¹) + 2 * frobNorm ((t k • ΔA) * X⁻¹) ^ 2 < 1 := by
        have hqk := frobNorm_transpose_mul_mul_inv_le (ΔA := t k • ΔA) hQX
        have h1 := two_mul_add_sq_sqrt_three_halves_sub_one
        nlinarith [frobNorm_nonneg (Qᵀ * (t k • ΔA) * X⁻¹), frobNorm_nonneg ((t k • ΔA) * X⁻¹)]
      exact ⟨dQX, hdQX,
        (frobNorm_deltaX_mul_inv_le_of_strict hQX (hΔA.smul (t k)) hdQX hk_open).2.le⟩
    choose dQX hdQX_fac hdQX_le using hseq_exists
    let Qseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ Q + (dQX k).1
    let Xseq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ X + (dQX k).2
    let Vseq : ℕ → WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) :=
      fun k ↦ (WithLp.toLp 2 (Qseq k).vec, WithLp.toLp 2 (Xseq k).vec)
    let R : ℝ := max (Real.sqrt (n : ℝ) + 1) (frobNorm X + (1 / Real.sqrt 2) * frobNorm X + 1)
    have hmem : ∀ k : ℕ, Vseq k ∈ Metric.closedBall 0 R := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ ?_
      · dsimp only [Vseq]; rw [frobNorm_vec_eq]
        obtain ⟨hQPk, _, _, _⟩ := (isQXFactorization_def _ _ _).mp (hdQX_fac k)
        have hQle : frobNorm (Qseq k) ≤ Real.sqrt (n : ℝ) := by
          refine (sq_le_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
          rw [frobNorm_sq_eq_trace_transpose_mul, hQPk.transpose_mul_self, Matrix.trace_one,
            Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hQle.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
      · dsimp only [Vseq]; rw [frobNorm_vec_eq]
        have hdX_eq : (dQX k).2 = ((dQX k).2 * X⁻¹) * X := by
          rw [Matrix.mul_assoc, X.nonsing_inv_mul hdetX, Matrix.mul_one]
        have hXle : frobNorm (Xseq k) ≤ frobNorm X + (1 / Real.sqrt 2) * frobNorm X := by
          calc frobNorm (X + (dQX k).2) ≤ frobNorm X + frobNorm (dQX k).2 := frobNorm_add_le _ _
            _ = frobNorm X + frobNorm (((dQX k).2 * X⁻¹) * X) := by rw [← hdX_eq]
            _ ≤ frobNorm X + frobNorm ((dQX k).2 * X⁻¹) * frobNorm X := by
                linarith [frobNorm_mul_le ((dQX k).2 * X⁻¹) X]
            _ ≤ frobNorm X + (1 / Real.sqrt 2) * frobNorm X := by
                linarith [mul_le_mul_of_nonneg_right (hdQX_le k) (frobNorm_nonneg X)]
        exact hXle.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    obtain ⟨vlim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall 0 R).tendsto_subseq hmem
    let Qlim : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ vlim.1.ofLp (j, i)
    let Xlim : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ vlim.2.ofLp (j, i)
    have hQ_entry : ∀ i j, Filter.Tendsto (fun k ↦ Qseq (φ k) i j) Filter.atTop (nhds (Qlim i j)) :=
      fun i j ↦
        (LinearMap.continuous_of_finiteDimensional
          ({ toFun := fun v : WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) ↦
               v.1.ofLp (j, i)
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            (WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n →
              ℝ)) →ₗ[ℝ] ℝ)).continuousAt.tendsto.comp
          hφ_lim
    have hX_entry : ∀ i j, Filter.Tendsto (fun k ↦ Xseq (φ k) i j) Filter.atTop (nhds (Xlim i j)) :=
      fun i j ↦
        (LinearMap.continuous_of_finiteDimensional
          ({ toFun := fun v : WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) ↦
               v.2.ofLp (j, i)
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            (WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n →
              ℝ)) →ₗ[ℝ] ℝ)).continuousAt.tendsto.comp
          hφ_lim
    have hφ1 : StrictMono (fun k ↦ φ k + 1) := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
    have ht_lim : Filter.Tendsto (fun k ↦ t (φ k)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ1.tendsto_atTop
        convert hcomp using 2 with k
        dsimp only [Function.comp]; push_cast; ring
      simpa only [t, sub_zero] using tendsto_const_nhds.sub h1
    have hE_lim_le : frobNorm ((Xlim - X) * X⁻¹) ≤ 1 / Real.sqrt 2 := by
      refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
      rw [frobNorm_sq_eq_sum]
      have hentry : ∀ i j, Filter.Tendsto (fun k : ℕ ↦ (((Xseq (φ k) - X) * X⁻¹) i j) ^ 2)
          Filter.atTop (nhds ((((Xlim - X) * X⁻¹) i j) ^ 2)) := by
        intro i j
        simp only [Matrix.mul_apply, Matrix.sub_apply]
        exact (tendsto_sum_finset (Finset.univ : Finset (Fin n))
          (fun l k ↦ (Xseq (φ k) i l - X i l) * X⁻¹ l j)
          (fun l ↦ (Xlim i l - X i l) * X⁻¹ l j) fun l _ ↦
            ((hX_entry i l).sub tendsto_const_nhds).mul tendsto_const_nhds).pow 2
      have ht : Filter.Tendsto (fun k : ℕ ↦
          ∑ i : Fin n, ∑ j : Fin n, (((Xseq (φ k) - X) * X⁻¹) i j) ^ 2) Filter.atTop
          (nhds (∑ i : Fin n, ∑ j : Fin n, (((Xlim - X) * X⁻¹) i j) ^ 2)) :=
        tendsto_sum_finset Finset.univ _ _ fun i _ ↦ tendsto_sum_finset Finset.univ _ _ fun j _ ↦
          hentry i j
      refine le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ ?_)
      rw [add_sub_cancel_left, ← frobNorm_sq_eq_sum]
      exact (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mpr (hdQX_le (φ k))
    have hQlim_P : IsPerplecticCols Qlim := by
      rw [isPerplecticCols_def]
      refine ⟨?_, ?_⟩
      · ext i j
        have ht : Filter.Tendsto (fun k : ℕ ↦ ((Qseq (φ k))ᵀ * revIdent m * Qseq (φ k)) i j)
            Filter.atTop (nhds ((Qlimᵀ * revIdent m * Qlim) i j)) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact tendsto_sum_finset _ _ _ fun l _ ↦
            (tendsto_sum_finset _ _ _ fun r _ ↦ (hQ_entry r i).mul tendsto_const_nhds).mul
              (hQ_entry l j)
        have heq : (fun k : ℕ ↦ ((Qseq (φ k))ᵀ * revIdent m * Qseq (φ k)) i j) =
            fun _ ↦ revIdent n i j := funext fun k ↦ congrFun (congrFun
          (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).1.transpose_mul_revIdent_mul) i) j
        rw [heq] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
      · ext i j
        have ht : Filter.Tendsto (fun k : ℕ ↦ ((Qseq (φ k))ᵀ * Qseq (φ k)) i j)
            Filter.atTop (nhds ((Qlimᵀ * Qlim) i j)) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact tendsto_sum_finset _ _ _ fun l _ ↦ (hQ_entry l i).mul (hQ_entry l j)
        have heq : (fun k : ℕ ↦ ((Qseq (φ k))ᵀ * Qseq (φ k)) i j) =
            fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j := funext fun k ↦ congrFun (congrFun
          (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).1.transpose_mul_self) i) j
        rw [heq] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
    have hXlim_X : IsXMatrix Xlim := by
      rw [isXMatrix_def, isCentrosymmetric_iff_apply, isDoubleCone_def]
      refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
      · have heq : (fun k ↦ Xseq (φ k) i.rev j.rev) = fun k ↦ Xseq (φ k) i j := funext fun k ↦
          isCentrosymmetric_iff_apply.mp
            ((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.1.isCentrosymmetric i j
        have h1 := hX_entry i.rev j.rev; rw [heq] at h1
        exact tendsto_nhds_unique h1 (hX_entry i j)
      · have heq : (fun k ↦ Xseq (φ k) i j) = fun _ ↦ 0 := funext fun k ↦
          (isDoubleCone_def _).mp
            ((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.1.isDoubleCone i j hij
        have h1 := hX_entry i j; rw [heq] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hXlim_pos : HasPosConeDiag Xlim := by
      let Elim := (Xlim - X) * X⁻¹
      have hU_lt1 : frobNorm Elim < 1 :=
        hE_lim_le.trans_lt
          ((div_lt_one hsqrt2_pos).mpr ((Real.lt_sqrt zero_le_one).mpr (by norm_num)))
      have hXlim_eq : Xlim = (1 + Elim) * X := by
        dsimp only [Elim]; rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
          X.nonsing_inv_mul hdetX, Matrix.mul_one, add_sub_cancel]
      rw [hXlim_eq]
      exact hasPosConeDiag_mul_of_isXMatrix (isXMatrix_one.add ((hXlim_X.sub hXX).mul hXX.inv))
        (hasPosConeDiag_one_add_of_frobNorm_lt_one ((hXlim_X.sub hXX).mul hXX.inv) hU_lt1)
        hXX hXpos
    have hfac_lim : A + ΔA = Qlim * Xlim := by
      ext i j
      have hR : Filter.Tendsto (fun k : ℕ ↦ (Qseq (φ k) * Xseq (φ k)) i j)
          Filter.atTop (nhds ((Qlim * Xlim) i j)) := by
        simp only [Matrix.mul_apply]
        exact tendsto_sum_finset _ _ _ fun l _ ↦ (hQ_entry i l).mul (hX_entry l j)
      have hL : Filter.Tendsto (fun k : ℕ ↦ (A + t (φ k) • ΔA) i j)
          Filter.atTop (nhds ((A + ΔA) i j)) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simpa only [one_mul] using tendsto_const_nhds.add (ht_lim.mul tendsto_const_nhds)
      have heq : (fun k : ℕ ↦ (A + t (φ k) • ΔA) i j) =
          fun k ↦ (Qseq (φ k) * Xseq (φ k)) i j := funext fun k ↦ congrFun (congrFun
        (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.2.2) i) j
      rw [heq] at hL; exact tendsto_nhds_unique hL hR
    obtain ⟨_, hX_uniq⟩ := isQXFactorization_unique hQX'
      ((isQXFactorization_def (A + ΔA) Qlim Xlim).mpr ⟨hQlim_P, hXlim_X, hXlim_pos, hfac_lim⟩)
    have hbound_le : frobNorm (ΔX * X⁻¹) ≤ 1 / Real.sqrt 2 := by
      rw [eq_sub_of_add_eq' hX_uniq]; exact hE_lim_le
    have hdisc0 : 1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2 = 0 := by linarith
    rw [hdisc0, Real.sqrt_zero, sub_zero, mul_one]; exact ⟨hbound_le, hbound_le⟩

/-- **Equation `(2.14)`** (and rectangular extension): under
`frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1`,
`frobNorm (ΔX * X⁻¹) ^ 2 ≤ (5 + 2 * Real.sqrt 6) * frobNorm (ΔA * X⁻¹) ^ 2`. -/
theorem frobNorm_deltaX_mul_inv_sq_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm (ΔX * X⁻¹) ^ 2 ≤ (5 + 2 * Real.sqrt 6) * frobNorm (ΔA * X⁻¹) ^ 2 := by
  obtain ⟨h28, _⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hQX' hcond
  have hq_le := frobNorm_transpose_mul_mul_inv_le (ΔA := ΔA) hQX
  let q : ℝ := frobNorm (Qᵀ * ΔA * X⁻¹)
  let f : ℝ := frobNorm (ΔA * X⁻¹)
  let disc : ℝ := 1 - 4 * q - 2 * f ^ 2
  have hdisc_nn : 0 ≤ disc := by
    have h1 := two_mul_add_sq_sqrt_three_halves_sub_one
    dsimp only [disc, q, f]; nlinarith [frobNorm_nonneg (Qᵀ * ΔA * X⁻¹), frobNorm_nonneg (ΔA * X⁻¹)]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hfrac : (1 / Real.sqrt 2) * (1 - Real.sqrt disc) ≤
      (1 / Real.sqrt 2) * (4 * f + 2 * f ^ 2) := by
    have hdiff : (1 - Real.sqrt disc) * (1 + Real.sqrt disc) = 4 * q + 2 * f ^ 2 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
      dsimp only [disc] at hsq; nlinarith
    have h1 : 1 - Real.sqrt disc ≤ 4 * q + 2 * f ^ 2 := by
      have hle1 : Real.sqrt disc ≤ 1 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
          (by rw [Real.sq_sqrt hdisc_nn]; dsimp only [disc]
              nlinarith [frobNorm_nonneg (Qᵀ * ΔA * X⁻¹), frobNorm_nonneg (ΔA * X⁻¹)])
      have hge1 : 1 ≤ 1 + Real.sqrt disc := le_add_of_nonneg_right (Real.sqrt_nonneg disc)
      nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hle : frobNorm (ΔX * X⁻¹) ≤ (1 / Real.sqrt 2) * (4 * f + 2 * f ^ 2) := h28.trans hfrac
  have hsq_eq : ((1 / Real.sqrt 2) * (4 * f + 2 * f ^ 2)) ^ 2 = 2 * (2 + f) ^ 2 * f ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc ((1 / Real.sqrt 2) * (4 * f + 2 * f ^ 2)) ^ 2
        = (1 / Real.sqrt 2 ^ 2) * (4 * f + 2 * f ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (4 * f + 2 * f ^ 2) ^ 2 := by rw [hsq]
      _ = 2 * (2 + f) ^ 2 * f ^ 2 := by norm_num; ring
  have hcoeff : 2 * (2 + f) ^ 2 ≤ 5 + 2 * Real.sqrt 6 := by
    have h32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have h6 : 2 * Real.sqrt (3 / 2) = Real.sqrt 6 :=
      (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by norm_num)]; nlinarith)
    have h2f : 2 + f ≤ 1 + Real.sqrt (3 / 2) := by dsimp only [f]; linarith
    nlinarith [frobNorm_nonneg (ΔA * X⁻¹)]
  calc frobNorm (ΔX * X⁻¹) ^ 2 ≤ ((1 / Real.sqrt 2) * (4 * f + 2 * f ^ 2)) ^ 2 := by
        nlinarith [frobNorm_nonneg (ΔX * X⁻¹), frobNorm_nonneg (ΔA * X⁻¹)]
    _ = 2 * (2 + f) ^ 2 * f ^ 2 := hsq_eq
    _ ≤ (5 + 2 * Real.sqrt 6) * f ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg f)

end MatrixEquationsAndSharpBound

/-! ### 2. Theorem 2.1 — Bounds `(2.2)` and `(2.3)` -/

section Theorem21

/-- **Equation `(2.9)`**: scaled relative perturbation inequality for `ΔX * (D⁻¹ * X)⁻¹` for any
centrosymmetric positive diagonal scaling `D : CentroPosDiag n`. -/
theorem frobNorm_deltaX_mul_scaled_inv_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (D : CentroPosDiag n) :
    (1 - frobNorm (ΔX * X⁻¹)) * frobNorm (ΔX * (D.toMatrix⁻¹ * X)⁻¹) ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) *
        frobNorm (Qᵀ * ΔA * (D.toMatrix⁻¹ * X)⁻¹) +
      frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * (D.toMatrix⁻¹ * X)⁻¹) := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  let Xhat : Matrix (Fin n) (Fin n) ℝ := D.toMatrix⁻¹ * X
  have hXhat_inv : Xhat⁻¹ = X⁻¹ * D.toMatrix := by
    refine Matrix.inv_eq_right_inv ?_
    calc (D.toMatrix⁻¹ * X) * (X⁻¹ * D.toMatrix)
        = D.toMatrix⁻¹ * (X * X⁻¹) * D.toMatrix := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one, D.inv_mul_toMatrix]
  have h29_eq : ΔX * Xhat⁻¹ =
      (upx (Qᵀ * ΔA * Xhat⁻¹) + D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix) +
        upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹) - upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹) := by
    have hmul := congrArg (fun M ↦ M * D.toMatrix) (qx_perturbed_upx_eq hQX hQX')
    rw [Matrix.mul_assoc ΔX X⁻¹ D.toMatrix, ← hXhat_inv] at hmul
    have hr1 : upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) * D.toMatrix =
        upx (Qᵀ * ΔA * Xhat⁻¹) + D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix := by
      rw [upx_add, Matrix.add_mul, ← upx_mul_centroPosDiag]
      have h1 : Qᵀ * ΔA * X⁻¹ * D.toMatrix = Qᵀ * ΔA * Xhat⁻¹ := by
        rw [hXhat_inv]; simp only [Matrix.mul_assoc]
      have h2 : upx (Qᵀ * ΔA * X⁻¹)ᵀ * D.toMatrix =
          D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix := by
        have htr : (Qᵀ * ΔA * Xhat⁻¹)ᵀ = D.toMatrix * (Qᵀ * ΔA * X⁻¹)ᵀ := by
          rw [hXhat_inv, ← Matrix.mul_assoc (Qᵀ * ΔA), transpose_mul, D.transpose_toMatrix]
        calc upx (Qᵀ * ΔA * X⁻¹)ᵀ * D.toMatrix
            = upx ((Qᵀ * ΔA * X⁻¹)ᵀ * D.toMatrix) := (upx_mul_centroPosDiag _ D).symm
          _ = upx (D.toMatrix⁻¹ * (Qᵀ * ΔA * Xhat⁻¹)ᵀ) * D.toMatrix := by
              rw [htr, ← Matrix.mul_assoc D.toMatrix⁻¹ D.toMatrix, D.inv_mul_toMatrix,
                Matrix.one_mul, upx_mul_centroPosDiag]
          _ = D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix := by
              rw [upx_inv_centroPosDiag_mul]
      rw [h1, h2]
    have hr2 : upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) * D.toMatrix = upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹) := by
      rw [← upx_mul_centroPosDiag, hXhat_inv]; simp only [Matrix.mul_assoc]
    have hr3 : upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) * D.toMatrix = upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹) := by
      rw [← upx_mul_centroPosDiag, hXhat_inv]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.sub_mul, Matrix.add_mul, hr1, hr2, hr3]
  have ht2 : frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹)) ≤
      frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) := by
    have hprod : X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹ = (ΔA * X⁻¹)ᵀ * (ΔA * Xhat⁻¹) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    calc frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹))
        ≤ frobNorm (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹) := frobNorm_upx_le _
      _ = frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * Xhat⁻¹)) := by rw [hprod]
      _ ≤ frobNorm (ΔA * X⁻¹)ᵀ * frobNorm (ΔA * Xhat⁻¹) := frobNorm_mul_le _ _
      _ = frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) := by rw [frobNorm_transpose]
  have ht3 : frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹)) ≤
      frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * Xhat⁻¹) := by
    have hprod : X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹ = (ΔX * X⁻¹)ᵀ * (ΔX * Xhat⁻¹) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    calc frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹))
        ≤ frobNorm (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹) := frobNorm_upx_le _
      _ = frobNorm ((ΔX * X⁻¹)ᵀ * (ΔX * Xhat⁻¹)) := by rw [hprod]
      _ ≤ frobNorm (ΔX * X⁻¹)ᵀ * frobNorm (ΔX * Xhat⁻¹) := frobNorm_mul_le _ _
      _ = frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * Xhat⁻¹) := by rw [frobNorm_transpose]
  have htri : frobNorm (ΔX * Xhat⁻¹) ≤
      frobNorm (upx (Qᵀ * ΔA * Xhat⁻¹) +
        D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix) +
        frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹)) +
        frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹)) := by
    calc frobNorm (ΔX * Xhat⁻¹)
        ≤ frobNorm ((upx (Qᵀ * ΔA * Xhat⁻¹) +
            D.toMatrix⁻¹ * upx (Qᵀ * ΔA * Xhat⁻¹)ᵀ * D.toMatrix) +
            upx (X⁻¹ᵀ * ΔAᵀ * ΔA * Xhat⁻¹)) +
            frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * Xhat⁻¹)) := by
          rw [h29_eq]; exact frobNorm_sub_le _ _
      _ ≤ _ := add_le_add_left (frobNorm_add_le _ _) _
  have ht1 := frobNorm_upx_add_inv_mul_upx_transpose_mul_le D (Qᵀ * ΔA * Xhat⁻¹)
  linarith

private lemma le_mul_ciInf_of_forall {α : Type*} [Nonempty α] (a c : ℝ) (hc : 0 ≤ c)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ∀ x, a ≤ f x * c) : a ≤ (⨅ x, f x) * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [mul_zero] at h ⊢; exact h (Classical.arbitrary α)
  · have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    exact (div_le_iff₀ hc_pos).mp (le_ciInf fun x ↦ (div_le_iff₀ hc_pos).mpr (h x))

/-- Fixed-scaling form of **Equation `(2.2)`** for any `D : CentroPosDiag n`. -/
theorem frobNorm_deltaX_le_of_centroPosDiag {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) (D : CentroPosDiag n) :
    frobNorm ΔX ≤
      (Real.sqrt 6 + Real.sqrt 3) *
        (Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ΔX = 0 := Subsingleton.elim _ _
    rw [h0, frobNorm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _))) (spectralNorm_nonneg Q))
      (frobNorm_nonneg ΔA)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
    have hQ_eq : spectralNorm Q = 1 := hQP.spectralNorm_eq_one hn_pos
    have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
    let Xhat : Matrix (Fin n) (Fin n) ℝ := D.toMatrix⁻¹ * X
    have hdetD : IsUnit D.toMatrix.det := D.toMatrix.isUnit_iff_isUnit_det.mp D.isUnit_toMatrix
    have hdetXhat : IsUnit Xhat.det := by
      dsimp only [Xhat]; rw [Matrix.det_mul]
      exact IsUnit.mul (Matrix.isUnit_nonsing_inv_det D.toMatrix hdetD) hdetX
    obtain ⟨_, h28_half⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hQX' hcond
    have hcore := frobNorm_deltaX_mul_scaled_inv_le hQX hQX' D
    have hQ_frob : frobNorm (Qᵀ * ΔA * Xhat⁻¹) ≤ frobNorm ΔA * spectralNorm Xhat⁻¹ := by
      calc frobNorm (Qᵀ * ΔA * Xhat⁻¹)
          = frobNorm (Qᵀ * (ΔA * Xhat⁻¹)) := by simp only [Matrix.mul_assoc]
        _ ≤ spectralNorm Qᵀ * frobNorm (ΔA * Xhat⁻¹) :=
            frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
        _ ≤ 1 * (frobNorm ΔA * spectralNorm Xhat⁻¹) :=
            mul_le_mul (by rw [spectralNorm_transpose, hQ_eq])
              (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) (frobNorm_nonneg _) zero_le_one
        _ = frobNorm ΔA * spectralNorm Xhat⁻¹ := one_mul _
    have hspr_ge1 : 1 ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg D.centroDiagSpread])
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1_lt_sqrt2; linarith
    have hnn : 0 ≤ frobNorm ΔA * spectralNorm Xhat⁻¹ :=
      mul_nonneg (frobNorm_nonneg ΔA) (spectralNorm_nonneg Xhat⁻¹)
    have hscaled : (1 - 1 / Real.sqrt 2) * frobNorm (ΔX * Xhat⁻¹) ≤
        Real.sqrt (3 / 2) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          (frobNorm ΔA * spectralNorm Xhat⁻¹) := by
      have h1 : (1 - 1 / Real.sqrt 2) * frobNorm (ΔX * Xhat⁻¹) ≤
          (1 - frobNorm (ΔX * X⁻¹)) * frobNorm (ΔX * Xhat⁻¹) :=
        mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg _)
      have h2 : frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) ≤
          (Real.sqrt (3 / 2) - 1) * (frobNorm ΔA * spectralNorm Xhat⁻¹) :=
        mul_le_mul hcond (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
          (frobNorm_nonneg _) zero_lt_sqrt_three_halves_sub_one.le
      have h3 : Real.sqrt (1 + D.centroDiagSpread ^ 2) + (Real.sqrt (3 / 2) - 1) ≤
          Real.sqrt (3 / 2) * Real.sqrt (1 + D.centroDiagSpread ^ 2) := by
        nlinarith [zero_lt_sqrt_three_halves_sub_one]
      calc (1 - 1 / Real.sqrt 2) * frobNorm (ΔX * Xhat⁻¹)
          ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm (Qᵀ * ΔA * Xhat⁻¹) +
              frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * Xhat⁻¹) := h1.trans hcore
        _ ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) * (frobNorm ΔA * spectralNorm Xhat⁻¹) +
              (Real.sqrt (3 / 2) - 1) * (frobNorm ΔA * spectralNorm Xhat⁻¹) :=
            add_le_add (mul_le_mul_of_nonneg_left hQ_frob (Real.sqrt_nonneg _)) h2
        _ = (Real.sqrt (1 + D.centroDiagSpread ^ 2) + (Real.sqrt (3 / 2) - 1)) *
              (frobNorm ΔA * spectralNorm Xhat⁻¹) := by ring
        _ ≤ Real.sqrt (3 / 2) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              (frobNorm ΔA * spectralNorm Xhat⁻¹) := mul_le_mul_of_nonneg_right h3 hnn
    have hconst_eq : Real.sqrt (3 / 2) / (1 - 1 / Real.sqrt 2) = Real.sqrt 6 + Real.sqrt 3 := by
      have h2_32 := sqrt_two_mul_sqrt_three_halves
      have h2_3 := sqrt_two_mul_sqrt_three
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [hsqrt2_pos.ne']
      calc Real.sqrt (3 / 2) * Real.sqrt 2
          = Real.sqrt 2 * Real.sqrt (3 / 2) := mul_comm _ _
        _ = Real.sqrt 3 := h2_32
        _ = (Real.sqrt 2 ^ 2 - 1) * Real.sqrt 3 := by rw [hsq2]; ring
        _ = (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 3) * (Real.sqrt 2 - 1) := by ring
        _ = (Real.sqrt 2 - 1) * (Real.sqrt 6 + Real.sqrt 3) := by rw [h2_3]; ring
    have hdiv := (le_div_iff₀' hden_pos).mpr hscaled
    rw [mul_div_right_comm, mul_div_right_comm, hconst_eq] at hdiv
    have hXeq : ΔX = (ΔX * Xhat⁻¹) * Xhat := by
      rw [Matrix.mul_assoc, Xhat.nonsing_inv_mul hdetXhat, Matrix.mul_one]
    have hl2 : Xhat.l2CondNumber = spectralNorm Xhat * spectralNorm Xhat⁻¹ := by
      rw [l2CondNumber_def, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
    calc frobNorm ΔX = frobNorm ((ΔX * Xhat⁻¹) * Xhat) := by rw [← hXeq]
      _ ≤ frobNorm (ΔX * Xhat⁻¹) * spectralNorm Xhat :=
          frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ ((Real.sqrt 6 + Real.sqrt 3) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            (frobNorm ΔA * spectralNorm Xhat⁻¹)) * spectralNorm Xhat :=
          mul_le_mul_of_nonneg_right hdiv (spectralNorm_nonneg _)
      _ = (Real.sqrt 6 + Real.sqrt 3) *
            (Real.sqrt (1 + D.centroDiagSpread ^ 2) * Xhat.l2CondNumber) *
            spectralNorm Q * frobNorm ΔA := by rw [hl2, hQ_eq]; ring

/-- **Equation `(2.2)`** in Theorem 2.1: infimum over all centrosymmetric positive diagonal
scalings `D : CentroPosDiag n`. -/
theorem frobNorm_deltaX_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔX ≤
      (Real.sqrt 6 + Real.sqrt 3) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA := by
  have hc_nn : 0 ≤ (Real.sqrt 6 + Real.sqrt 3) * spectralNorm Q * frobNorm ΔA :=
    mul_nonneg (mul_nonneg (by positivity) (spectralNorm_nonneg Q)) (frobNorm_nonneg ΔA)
  exact (le_mul_ciInf_of_forall (frobNorm ΔX)
    ((Real.sqrt 6 + Real.sqrt 3) * spectralNorm Q * frobNorm ΔA) hc_nn
    (fun D : CentroPosDiag n ↦
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber)
    (fun D ↦ mul_nonneg (Real.sqrt_nonneg _) (l2CondNumber_nonneg _))
    (fun D ↦ (frobNorm_deltaX_le_of_centroPosDiag hQX hΔA hQX' hcond D).trans_eq
      (by ring))).trans_eq (by ring)

private lemma frobNorm_one_sub_mul_transpose_mul_deltaQ_le {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ} (hQX : IsQXFactorization A Q X)
    (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ((1 - Q * Qᵀ) * ΔQ) ≤ (2 + Real.sqrt 2) * frobNorm ((1 - Q * Qᵀ) * (ΔA * X⁻¹)) := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, h28_half⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hQX' hcond
  let P : Matrix (Fin m) (Fin m) ℝ := 1 - Q * Qᵀ
  have hPQ : P * Q = 0 := by
    dsimp only [P]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQP.transpose_mul_self,
      Matrix.mul_one, sub_self]
  have hP_eq : P * ΔQ = P * (ΔA * X⁻¹) - (P * ΔQ) * (ΔX * X⁻¹) := by
    have hmul := congrArg (fun M ↦ P * M) (qx_perturbed_deltaQ_eq hQX hQX')
    rw [Matrix.mul_sub, Matrix.add_mul Q ΔQ, Matrix.add_mul _ _ X⁻¹,
      Matrix.mul_add P (Q * ΔX * X⁻¹) (ΔQ * ΔX * X⁻¹), ← Matrix.mul_assoc P (Q * ΔX) X⁻¹,
      ← Matrix.mul_assoc P Q ΔX, hPQ, Matrix.zero_mul, Matrix.zero_mul, zero_add] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  have h2 : frobNorm ((P * ΔQ) * (ΔX * X⁻¹)) ≤ (1 / Real.sqrt 2) * frobNorm (P * ΔQ) :=
    (frobNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left h28_half (frobNorm_nonneg _)).trans_eq (mul_comm _ _))
  have htri : frobNorm (P * ΔQ) ≤
      frobNorm (P * (ΔA * X⁻¹)) + frobNorm ((P * ΔQ) * (ΔX * X⁻¹)) := by
    conv_lhs => rw [hP_eq]
    exact frobNorm_sub_le _ _
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr h1_lt_sqrt2
    linarith
  have hdiv := (le_div_iff₀' hden_pos).mpr (show (1 - 1 / Real.sqrt 2) * frobNorm (P * ΔQ) ≤
    frobNorm (P * (ΔA * X⁻¹)) by linarith)
  rwa [div_eq_mul_one_div, mul_comm, one_div_one_sub_inv_sqrt_two] at hdiv

private lemma frobNorm_sq_eq_transpose_add_one_sub {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm M ^ 2 = frobNorm (Qᵀ * M) ^ 2 + frobNorm ((1 - Q * Qᵀ) * M) ^ 2 := by
  have hsplit : M = Q * (Qᵀ * M) + (1 - Q * Qᵀ) * M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
  have horth : (Q * (Qᵀ * M))ᵀ * ((1 - Q * Qᵀ) * M) = 0 := by
    have hq0 : Qᵀ * (1 - Q * Qᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
    calc (Q * (Qᵀ * M))ᵀ * ((1 - Q * Qᵀ) * M)
        = Mᵀ * (Q * (Qᵀ * (1 - Q * Qᵀ))) * M := by
          rw [transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hq0, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]
  have horth2 : ((1 - Q * Qᵀ) * M)ᵀ * (Q * (Qᵀ * M)) = 0 := by
    rw [← transpose_transpose (((1 - Q * Qᵀ) * M)ᵀ * (Q * (Qᵀ * M))), transpose_mul,
      transpose_transpose, horth, transpose_zero]
  rw [frobNorm_sq_eq_trace_transpose_mul, frobNorm_sq_eq_trace_transpose_mul,
    frobNorm_sq_eq_trace_transpose_mul, ← frobNorm_sq_eq_trace_transpose_mul (Qᵀ * M),
    ← frobNorm_mul_of_transpose_mul_self hQ (Qᵀ * M),
    frobNorm_sq_eq_trace_transpose_mul]
  conv_lhs => rw [hsplit]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth, horth2,
    add_zero, zero_add, trace_add]

private lemma real_transpose_deltaQ_comb {q f y t : ℝ} (hq_nn : 0 ≤ q) (hf_nn : 0 ≤ f)
    (hy_nn : 0 ≤ y) (hq_le_f : q ≤ f) (hf_le : f ≤ Real.sqrt (3 / 2) - 1)
    (hy_le : y ≤ (1 / Real.sqrt 2) * (1 - Real.sqrt (1 - 4 * q - 2 * f ^ 2)))
    (ht_le : t ≤ Real.sqrt 2 * q + (1 / Real.sqrt 2) * f ^ 2 + (1 / Real.sqrt 2) * y ^ 2 +
      (1 / Real.sqrt 2) * t) :
    let f₀ : ℝ := Real.sqrt (3 / 2) - 1
    let a0 : ℝ := (Real.sqrt 2 + 1) * (f₀ + 2 * f₀ ^ 3)
    let b0 : ℝ := (Real.sqrt 2 + 1) * (8 * f₀ + 8 * f₀ ^ 2)
    t ≤ (2 * Real.sqrt 2 + 2 + b0) * q + a0 * f := by
  dsimp only
  set f₀ : ℝ := Real.sqrt (3 / 2) - 1
  set a0 : ℝ := (Real.sqrt 2 + 1) * (f₀ + 2 * f₀ ^ 3)
  set b0 : ℝ := (Real.sqrt 2 + 1) * (8 * f₀ + 8 * f₀ ^ 2)
  have hf₀_nn : 0 ≤ f₀ := zero_lt_sqrt_three_halves_sub_one.le
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hy_lin : y ≤ 2 * Real.sqrt 2 * q + Real.sqrt 2 * f₀ * f := by
    have hdisc_nn : 0 ≤ 1 - 4 * q - 2 * f ^ 2 := by
      have h1 := two_mul_add_sq_sqrt_three_halves_sub_one
      nlinarith
    have h1_sub : 1 - Real.sqrt (1 - 4 * q - 2 * f ^ 2) ≤ 4 * q + 2 * f ^ 2 := by
      set s := Real.sqrt (1 - 4 * q - 2 * f ^ 2)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 1 - 4 * q - 2 * f ^ 2 := Real.sq_sqrt hdisc_nn
      have hs_le1 : s ≤ 1 :=
        (sq_le_sq₀ hs_nn zero_le_one).mp (by rw [hs_sq]; nlinarith)
      nlinarith
    have hy1 : y ≤ (1 / Real.sqrt 2) * (4 * q + 2 * f ^ 2) :=
      hy_le.trans (mul_le_mul_of_nonneg_left h1_sub (by positivity))
    have heq1 : (1 / Real.sqrt 2) * (4 * q + 2 * f ^ 2) =
        2 * Real.sqrt 2 * q + Real.sqrt 2 * f * f := by
      have hnum : 4 * q + 2 * f ^ 2 =
          Real.sqrt 2 * (2 * Real.sqrt 2 * q + Real.sqrt 2 * f * f) := by
        calc 4 * q + 2 * f ^ 2 = 2 * Real.sqrt 2 ^ 2 * q + Real.sqrt 2 ^ 2 * f * f := by
              rw [hsq2]; ring
          _ = Real.sqrt 2 * (2 * Real.sqrt 2 * q + Real.sqrt 2 * f * f) := by ring
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hsqrt2_pos.ne', hnum]
    have hf2 : Real.sqrt 2 * f * f ≤ Real.sqrt 2 * f₀ * f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le hsqrt2_pos.le) hf_nn
    linarith
  have hy_sq : y ^ 2 ≤ 8 * q ^ 2 + 8 * f₀ * q * f + 2 * f₀ ^ 2 * f ^ 2 := by
    have hsq_le : y ^ 2 ≤ (2 * Real.sqrt 2 * q + Real.sqrt 2 * f₀ * f) ^ 2 :=
      pow_le_pow_left₀ hy_nn hy_lin 2
    have heq2 : (2 * Real.sqrt 2 * q + Real.sqrt 2 * f₀ * f) ^ 2 =
        8 * q ^ 2 + 8 * f₀ * q * f + 2 * f₀ ^ 2 * f ^ 2 := by
      calc (2 * Real.sqrt 2 * q + Real.sqrt 2 * f₀ * f) ^ 2
          = 4 * Real.sqrt 2 ^ 2 * q ^ 2 + 4 * Real.sqrt 2 ^ 2 * f₀ * q * f +
              Real.sqrt 2 ^ 2 * f₀ ^ 2 * f ^ 2 := by ring
        _ = 8 * q ^ 2 + 8 * f₀ * q * f + 2 * f₀ ^ 2 * f ^ 2 := by rw [hsq2]; ring
    linarith
  have hcomb : f ^ 2 + y ^ 2 ≤ (f₀ + 2 * f₀ ^ 3) * f + (8 * f₀ + 8 * f₀ ^ 2) * q := by
    have hq2 : q ^ 2 ≤ f₀ * q := by nlinarith
    have hqf : q * f ≤ q * f₀ := mul_le_mul_of_nonneg_left hf_le hq_nn
    have hf2 : f ^ 2 ≤ f₀ * f := by nlinarith
    have hf2' : f ^ 2 ≤ f₀ ^ 2 := pow_le_pow_left₀ hf_nn hf_le 2
    nlinarith [sq_nonneg f₀]
  have hquad_comb : (1 / Real.sqrt 2) * f ^ 2 + (1 / Real.sqrt 2) * y ^ 2 ≤
      (1 / Real.sqrt 2) * ((f₀ + 2 * f₀ ^ 3) * f + (8 * f₀ + 8 * f₀ ^ 2) * q) := by
    have := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity)
    linarith
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1_lt_sqrt2; linarith
  have hconst2 : (2 + Real.sqrt 2) * Real.sqrt 2 = 2 * Real.sqrt 2 + 2 := by nlinarith
  have hconst_inv2 : (2 + Real.sqrt 2) * (1 / Real.sqrt 2) = Real.sqrt 2 + 1 := by
    field_simp [hsqrt2_pos.ne']; linarith
  have hdiv := (le_div_iff₀' hden_pos).mpr (show (1 - 1 / Real.sqrt 2) * t ≤
    Real.sqrt 2 * q + (1 / Real.sqrt 2) * ((f₀ + 2 * f₀ ^ 3) * f + (8 * f₀ + 8 * f₀ ^ 2) * q) by
    linarith)
  rw [div_eq_mul_one_div, mul_comm, one_div_one_sub_inv_sqrt_two] at hdiv
  calc t ≤ (2 + Real.sqrt 2) * (Real.sqrt 2 * q +
        (1 / Real.sqrt 2) * ((f₀ + 2 * f₀ ^ 3) * f + (8 * f₀ + 8 * f₀ ^ 2) * q)) := hdiv
    _ = ((2 + Real.sqrt 2) * Real.sqrt 2) * q +
          ((2 + Real.sqrt 2) * (1 / Real.sqrt 2)) *
            ((f₀ + 2 * f₀ ^ 3) * f + (8 * f₀ + 8 * f₀ ^ 2) * q) := by ring
    _ = (2 * Real.sqrt 2 + 2 + b0) * q + a0 * f := by
          rw [hconst2, hconst_inv2]; dsimp only [a0, b0]; ring

private lemma real_deltaQ_sq_comb {q f β dq dq_t dq_p : ℝ} (hq_nn : 0 ≤ q) (hf_nn : 0 ≤ f)
    (hdq_nn : 0 ≤ dq) (hdq_t_nn : 0 ≤ dq_t) (hq_le_f : q ≤ f) (hpyth_A : q ^ 2 + β ^ 2 = f ^ 2)
    (hpyth_Q : dq ^ 2 = dq_t ^ 2 + dq_p ^ 2)
    (h1 : dq_t ≤ (2 * Real.sqrt 2 + 2 +
        (Real.sqrt 2 + 1) * (8 * (Real.sqrt (3 / 2) - 1) + 8 * (Real.sqrt (3 / 2) - 1) ^ 2)) * q +
        (Real.sqrt 2 + 1) * ((Real.sqrt (3 / 2) - 1) + 2 * (Real.sqrt (3 / 2) - 1) ^ 3) * f)
    (h2 : 0 ≤ dq_p ∧ dq_p ≤ (2 + Real.sqrt 2) * β) :
    dq ≤ (2 * Real.sqrt 2 + 2) * f + (2 * Real.sqrt 3 + Real.sqrt 6) * q := by
  set f₀ : ℝ := Real.sqrt (3 / 2) - 1
  set a0 : ℝ := (Real.sqrt 2 + 1) * (f₀ + 2 * f₀ ^ 3)
  set b0 : ℝ := (Real.sqrt 2 + 1) * (8 * f₀ + 8 * f₀ ^ 2)
  set c1 : ℝ := 2 * Real.sqrt 2 + 2
  set c2 : ℝ := 2 * Real.sqrt 3 + Real.sqrt 6
  set c3 : ℝ := 2 + Real.sqrt 2
  have hf₀_nn : 0 ≤ f₀ := zero_lt_sqrt_three_halves_sub_one.le
  have hb0_nn : 0 ≤ b0 := by positivity
  have hab_sum : a0 + b0 = c2 := by
    have hrel : 2 * f₀ ^ 2 = 1 - 4 * f₀ := by
      have h := two_mul_add_sq_sqrt_three_halves_sub_one; linarith
    have hf3 : f₀ + 2 * f₀ ^ 3 + (8 * f₀ + 8 * f₀ ^ 2) = 2 * Real.sqrt (3 / 2) := by
      calc f₀ + 2 * f₀ ^ 3 + (8 * f₀ + 8 * f₀ ^ 2)
          = f₀ + f₀ * (2 * f₀ ^ 2) + 8 * f₀ + 4 * (2 * f₀ ^ 2) := by ring
        _ = f₀ + f₀ * (1 - 4 * f₀) + 8 * f₀ + 4 * (1 - 4 * f₀) := by rw [hrel]
        _ = 4 - 6 * f₀ - 2 * (2 * f₀ ^ 2) := by ring
        _ = 4 - 6 * f₀ - 2 * (1 - 4 * f₀) := by rw [hrel]
        _ = 2 + 2 * f₀ := by ring
        _ = 2 * Real.sqrt (3 / 2) := by ring
    have h6 : 2 * Real.sqrt (3 / 2) = Real.sqrt 6 := by
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    calc a0 + b0 = (Real.sqrt 2 + 1) * (f₀ + 2 * f₀ ^ 3 + (8 * f₀ + 8 * f₀ ^ 2)) := by
          dsimp only [a0, b0]; ring
      _ = (Real.sqrt 2 + 1) * (2 * Real.sqrt (3 / 2)) := by rw [hf3]
      _ = 2 * (Real.sqrt 2 * Real.sqrt (3 / 2)) + 2 * Real.sqrt (3 / 2) := by ring
      _ = c2 := by rw [sqrt_two_mul_sqrt_three_halves, h6]
  have ha0_le1 : a0 ≤ 1 := by
    have hf₀_lt : f₀ < 1 / 4 := by
      have h : Real.sqrt (3 / 2) < 5 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hf₀_sq : f₀ ^ 2 < 1 / 16 := by nlinarith
    have h1_bound : f₀ + 2 * f₀ ^ 3 < 9 / 32 := by nlinarith
    dsimp only [a0]
    nlinarith [Real.sqrt_nonneg 2]
  have ha0_nn : 0 ≤ a0 := by positivity
  have hgap : c3 ^ 2 ≤ c1 ^ 2 - a0 ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hc1_sq : c1 ^ 2 = 12 + 8 * Real.sqrt 2 := by dsimp only [c1]; nlinarith
    have hc3_sq : c3 ^ 2 = 6 + 4 * Real.sqrt 2 := by dsimp only [c3]; nlinarith
    have ha0_sq : a0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  have hQ_t_sq : dq_t ^ 2 ≤ ((c1 + b0) * q + a0 * f) ^ 2 := pow_le_pow_left₀ hdq_t_nn h1 2
  have hQ_p_sq : dq_p ^ 2 ≤ (c3 * β) ^ 2 := pow_le_pow_left₀ h2.1 h2.2 2
  have hβ_sq : β ^ 2 = f ^ 2 - q ^ 2 := by linarith
  have halg : (c1 * f + c2 * q) ^ 2 - (((c1 + b0) * q + a0 * f) ^ 2 + c3 ^ 2 * (f ^ 2 - q ^ 2)) =
      (f - q) * ((c1 ^ 2 - a0 ^ 2 - c3 ^ 2) * f +
        ((c1 - a0) * (c1 + a0 + 2 * b0) - c3 ^ 2) * q) := by
    rw [← hab_sum]; ring
  have hc1_sub_a0 : 0 ≤ c1 - a0 := by
    have : 1 ≤ c1 := by dsimp only [c1]; linarith [Real.sqrt_nonneg 2]
    linarith
  have hterm1 : 0 ≤ c1 ^ 2 - a0 ^ 2 - c3 ^ 2 := by linarith
  have hterm2 : 0 ≤ (c1 - a0) * (c1 + a0 + 2 * b0) - c3 ^ 2 := by
    have h1_prod : c1 ^ 2 - a0 ^ 2 ≤ (c1 - a0) * (c1 + a0 + 2 * b0) := by
      have : 0 ≤ (c1 - a0) * (2 * b0) := mul_nonneg hc1_sub_a0 (by linarith)
      linarith
    linarith
  have hdiff_nn : 0 ≤ (f - q) * ((c1 ^ 2 - a0 ^ 2 - c3 ^ 2) * f +
      ((c1 - a0) * (c1 + a0 + 2 * b0) - c3 ^ 2) * q) :=
    mul_nonneg (sub_nonneg.mpr hq_le_f)
      (add_nonneg (mul_nonneg hterm1 hf_nn) (mul_nonneg hterm2 hq_nn))
  have hsq_bound : dq ^ 2 ≤ (c1 * f + c2 * q) ^ 2 := by
    calc dq ^ 2 ≤ ((c1 + b0) * q + a0 * f) ^ 2 + (c3 * β) ^ 2 := by linarith
      _ = ((c1 + b0) * q + a0 * f) ^ 2 + c3 ^ 2 * (f ^ 2 - q ^ 2) := by rw [mul_pow, hβ_sq]
      _ ≤ (c1 * f + c2 * q) ^ 2 := by linarith
  exact (sq_le_sq₀ hdq_nn (by positivity)).mp hsq_bound

/-- Fixed-scaling form of **Equation `(2.3)`** for general rectangular `m ≥ n` and any
`D : CentroPosDiag n`. -/
theorem frobNorm_deltaQ_le_of_centroPosDiag {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) (D : CentroPosDiag n) :
    frobNorm ΔQ ≤
      (2 * Real.sqrt 2 + 2) *
        (spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
        spectralNorm Q * frobNorm ΔA +
      (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (Qᵀ * ΔA * X⁻¹) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ΔQ = 0 := Subsingleton.elim _ _
    rw [h0, frobNorm_zero]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)))
        (spectralNorm_nonneg _)) (frobNorm_nonneg _))
      (mul_nonneg (by positivity) (frobNorm_nonneg _))
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
    have hQ_eq : spectralNorm Q = 1 := hQP.spectralNorm_eq_one hn_pos
    obtain ⟨h28, h28_half⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hQX' hcond
    have h212 := qx_perturbed_transpose_mul_deltaQ_eq hQX hQX'
    have ht1 := frobNorm_lowx_sub_transpose_le (Qᵀ * ΔA * X⁻¹)
    have ht2 : frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹)) ≤
        (1 / Real.sqrt 2) * frobNorm (ΔA * X⁻¹) ^ 2 := by
      have hprod : X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹ = (ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      have hsym : (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹).IsSymm := by
        rw [hprod, IsSymm, transpose_mul, transpose_transpose]
      calc frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹))
          ≤ (1 / Real.sqrt 2) * frobNorm (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) := frobNorm_upx_le_of_isSymm hsym
        _ = (1 / Real.sqrt 2) * frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹)) := by rw [hprod]
        _ ≤ (1 / Real.sqrt 2) * (frobNorm (ΔA * X⁻¹)ᵀ * frobNorm (ΔA * X⁻¹)) :=
            mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (by positivity)
        _ = (1 / Real.sqrt 2) * frobNorm (ΔA * X⁻¹) ^ 2 := by rw [frobNorm_transpose, sq]
    have ht3 : frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹)) ≤
        (1 / Real.sqrt 2) * frobNorm (ΔX * X⁻¹) ^ 2 := by
      have hprod : X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹ = (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      have hsym : (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹).IsSymm := by
        rw [hprod, IsSymm, transpose_mul, transpose_transpose]
      calc frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹))
          ≤ (1 / Real.sqrt 2) * frobNorm (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) := frobNorm_upx_le_of_isSymm hsym
        _ = (1 / Real.sqrt 2) * frobNorm ((ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) := by rw [hprod]
        _ ≤ (1 / Real.sqrt 2) * (frobNorm (ΔX * X⁻¹)ᵀ * frobNorm (ΔX * X⁻¹)) :=
            mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (by positivity)
        _ = (1 / Real.sqrt 2) * frobNorm (ΔX * X⁻¹) ^ 2 := by rw [frobNorm_transpose, sq]
    have ht4 : frobNorm (Qᵀ * ΔQ * ΔX * X⁻¹) ≤ (1 / Real.sqrt 2) * frobNorm (Qᵀ * ΔQ) := by
      calc frobNorm (Qᵀ * ΔQ * ΔX * X⁻¹) = frobNorm ((Qᵀ * ΔQ) * (ΔX * X⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ ≤ frobNorm (Qᵀ * ΔQ) * frobNorm (ΔX * X⁻¹) := frobNorm_mul_le _ _
        _ ≤ (1 / Real.sqrt 2) * frobNorm (Qᵀ * ΔQ) :=
            (mul_le_mul_of_nonneg_left h28_half (frobNorm_nonneg _)).trans_eq (mul_comm _ _)
    have ht_le : frobNorm (Qᵀ * ΔQ) ≤
        Real.sqrt 2 * frobNorm (Qᵀ * ΔA * X⁻¹) +
          (1 / Real.sqrt 2) * frobNorm (ΔA * X⁻¹) ^ 2 +
          (1 / Real.sqrt 2) * frobNorm (ΔX * X⁻¹) ^ 2 +
          (1 / Real.sqrt 2) * frobNorm (Qᵀ * ΔQ) := by
      have htri : frobNorm (Qᵀ * ΔQ) ≤
          frobNorm (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) +
            frobNorm (upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹)) +
            frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹)) +
            frobNorm (Qᵀ * ΔQ * ΔX * X⁻¹) := by
        conv_lhs => rw [h212]
        calc frobNorm ((lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) -
                upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) + upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹) -
                Qᵀ * ΔQ * ΔX * X⁻¹)
            ≤ frobNorm ((lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) -
                upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹) + upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹)) +
                frobNorm (Qᵀ * ΔQ * ΔX * X⁻¹) := frobNorm_sub_le _ _
          _ ≤ frobNorm ((lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) -
                upx (X⁻¹ᵀ * ΔAᵀ * ΔA * X⁻¹)) +
                frobNorm (upx (X⁻¹ᵀ * ΔXᵀ * ΔX * X⁻¹)) +
                frobNorm (Qᵀ * ΔQ * ΔX * X⁻¹) := add_le_add_left (frobNorm_add_le _ _) _
          _ ≤ _ := add_le_add_left (add_le_add_left (frobNorm_sub_le _ _) _) _
      linarith
    have h1 := real_transpose_deltaQ_comb (frobNorm_nonneg _) (frobNorm_nonneg _)
      (frobNorm_nonneg _) (frobNorm_transpose_mul_mul_inv_le hQX) hcond h28 ht_le
    have h2 := frobNorm_one_sub_mul_transpose_mul_deltaQ_le hQX hΔA hQX' hcond
    have hpyth_A : frobNorm (Qᵀ * ΔA * X⁻¹) ^ 2 + frobNorm ((1 - Q * Qᵀ) * (ΔA * X⁻¹)) ^ 2 =
        frobNorm (ΔA * X⁻¹) ^ 2 := by
      have h := (frobNorm_sq_eq_transpose_add_one_sub hQP.transpose_mul_self (ΔA * X⁻¹)).symm
      rwa [← Matrix.mul_assoc] at h
    have hpyth_Q : frobNorm ΔQ ^ 2 =
        frobNorm (Qᵀ * ΔQ) ^ 2 + frobNorm ((1 - Q * Qᵀ) * ΔQ) ^ 2 :=
      frobNorm_sq_eq_transpose_add_one_sub hQP.transpose_mul_self ΔQ
    have hΔQ_le := real_deltaQ_sq_comb (frobNorm_nonneg _) (frobNorm_nonneg _) (frobNorm_nonneg _)
      (frobNorm_nonneg _) (frobNorm_transpose_mul_mul_inv_le hQX) hpyth_A hpyth_Q h1
      ⟨frobNorm_nonneg _, h2⟩
    have hf_le : frobNorm (ΔA * X⁻¹) ≤
        spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix) *
          spectralNorm Q * frobNorm ΔA := by
      have hfac : ΔA * X⁻¹ = ΔA * (X⁻¹ * D.toMatrix) * D.toMatrix⁻¹ := by
        calc ΔA * X⁻¹ = ΔA * X⁻¹ * (D.toMatrix * D.toMatrix⁻¹) := by
              rw [D.toMatrix_mul_inv, Matrix.mul_one]
          _ = ΔA * (X⁻¹ * D.toMatrix) * D.toMatrix⁻¹ := by simp only [Matrix.mul_assoc]
      have hD_norm : spectralNorm D.toMatrix⁻¹ = spectralNorm (Q * D.toMatrix⁻¹) :=
        (spectralNorm_mul_of_transpose_mul_self hQP.transpose_mul_self D.toMatrix⁻¹).symm
      calc frobNorm (ΔA * X⁻¹)
          = frobNorm (ΔA * (X⁻¹ * D.toMatrix) * D.toMatrix⁻¹) := by rw [hfac]
        _ ≤ frobNorm (ΔA * (X⁻¹ * D.toMatrix)) * spectralNorm D.toMatrix⁻¹ :=
            frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
        _ ≤ (frobNorm ΔA * spectralNorm (X⁻¹ * D.toMatrix)) * spectralNorm (Q * D.toMatrix⁻¹) := by
            rw [hD_norm]
            exact mul_le_mul_of_nonneg_right
              (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) (spectralNorm_nonneg _)
        _ = spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix) *
              spectralNorm Q * frobNorm ΔA := by rw [hQ_eq]; ring
    have hc1_nn : 0 ≤ (2 * Real.sqrt 2 + 2 : ℝ) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hf_le hc1_nn
    linarith [show (2 * Real.sqrt 2 + 2) * (spectralNorm (Q * D.toMatrix⁻¹) *
          spectralNorm (X⁻¹ * D.toMatrix) * spectralNorm Q * frobNorm ΔA) =
        (2 * Real.sqrt 2 + 2) * (spectralNorm (Q * D.toMatrix⁻¹) *
          spectralNorm (X⁻¹ * D.toMatrix)) * spectralNorm Q * frobNorm ΔA by ring]

/-- **Equation `(2.3)`** in Theorem 2.1 for general rectangular `m ≥ n`: infimum over all
centrosymmetric positive diagonal scalings `D : CentroPosDiag n`. -/
theorem frobNorm_deltaQ_le {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ} {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔQ ≤
      (2 * Real.sqrt 2 + 2) *
        (⨅ D : CentroPosDiag n,
          spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
        spectralNorm Q * frobNorm ΔA +
      (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (Qᵀ * ΔA * X⁻¹) := by
  have hc_nn : 0 ≤ (2 * Real.sqrt 2 + 2) * spectralNorm Q * frobNorm ΔA :=
    mul_nonneg (mul_nonneg (by positivity) (spectralNorm_nonneg Q)) (frobNorm_nonneg ΔA)
  have h := le_mul_ciInf_of_forall
    (frobNorm ΔQ - (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (Qᵀ * ΔA * X⁻¹))
    ((2 * Real.sqrt 2 + 2) * spectralNorm Q * frobNorm ΔA) hc_nn
    (fun D : CentroPosDiag n ↦ spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix))
    (fun D ↦ mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
    (fun D ↦ by
      have hD := frobNorm_deltaQ_le_of_centroPosDiag hQX hΔA hQX' hcond D
      linarith [show (2 * Real.sqrt 2 + 2) *
          (spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
          spectralNorm Q * frobNorm ΔA =
        (spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
          ((2 * Real.sqrt 2 + 2) * spectralNorm Q * frobNorm ΔA) by ring])
  linarith [show (⨅ D : CentroPosDiag n,
      spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
      ((2 * Real.sqrt 2 + 2) * spectralNorm Q * frobNorm ΔA) =
    (2 * Real.sqrt 2 + 2) *
      (⨅ D : CentroPosDiag n,
        spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
      spectralNorm Q * frobNorm ΔA by ring]

/-- Square-matrix specialization (`m = n`) of **Equation `(2.3)`**: because `Q * Qᵀ = 1`,
`frobNorm (Qᵀ * ΔA * X⁻¹) = frobNorm (ΔA * X⁻¹)`. -/
theorem frobNorm_deltaQ_le_of_sq {n : ℕ} {A Q ΔA X ΔX ΔQ : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX' : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔQ ≤
      (2 * Real.sqrt 2 + 2) *
        (⨅ D : CentroPosDiag n,
          spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
        spectralNorm Q * frobNorm ΔA +
      (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (ΔA * X⁻¹) := by
  have h := frobNorm_deltaQ_le hQX hΔA hQX' hcond
  rwa [frobNorm_transpose_mul_mul_inv_eq_of_sq hQX] at h

/-- **Theorem 2.1**: unified existence, uniqueness, sharp quadratic bound
`(2.8)`, `X`-factor bound `(2.2)`, and `Q`-factor bound `(2.3)` for centrosymmetric perturbations
satisfying `frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1`. -/
theorem refined_perturbation_thm21 {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    spectralNorm (ΔA * A.pinv) < 1 ∧
      frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 ∧
      ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          frobNorm (dQX.2 * X⁻¹) ≤
            (1 / Real.sqrt 2) *
              (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) ∧
          frobNorm (dQX.2 * X⁻¹) ≤ 1 / Real.sqrt 2 ∧
          frobNorm dQX.2 ≤
            (Real.sqrt 6 + Real.sqrt 3) *
              (⨅ D : CentroPosDiag n,
                Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
              spectralNorm Q * frobNorm ΔA ∧
          frobNorm dQX.1 ≤
            (2 * Real.sqrt 2 + 2) *
              (⨅ D : CentroPosDiag n,
                spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
              spectralNorm Q * frobNorm ΔA +
            (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (Qᵀ * ΔA * X⁻¹) := by
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    rw [hQX.spectralNorm_mul_pinv_eq]
    exact (spectralNorm_le_frobNorm _).trans_lt (hcond.trans_lt sqrt_three_halves_sub_one_lt_one)
  have h24 : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 :=
    (frobNorm_transpose_mul_mul_inv_le hQX).trans hcond
  obtain ⟨dQX, hdQX, huniq⟩ := existsUnique_perturbation_isQXFactorization hQX hΔA hpert
  obtain ⟨h28, h28_half⟩ := frobNorm_deltaX_mul_inv_le hQX hΔA hdQX hcond
  exact ⟨hpert, h24, dQX,
    ⟨hdQX, h28, h28_half, frobNorm_deltaX_le hQX hΔA hdQX hcond,
      frobNorm_deltaQ_le hQX hΔA hdQX hcond⟩,
    fun dQX' ⟨hdQX', _, _, _, _⟩ ↦ huniq dQX' hdQX'⟩

/-- Square-matrix specialization (`m = n`) of **Theorem 2.1**: for square
centrosymmetric `A, ΔA`, printed condition `(2.4)`
`frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1` is equivalent to
`frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1` and directly yields `(2.1)`–`(2.3)` and `(2.8)`. -/
theorem refined_perturbation_thm21_of_sq {n : ℕ} {A Q ΔA X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (h24 : frobNorm (Qᵀ * ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    spectralNorm (ΔA * A.pinv) < 1 ∧
      ∃! dQX : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          frobNorm (dQX.2 * X⁻¹) ≤
            (1 / Real.sqrt 2) *
              (1 - Real.sqrt (1 - 4 * frobNorm (Qᵀ * ΔA * X⁻¹) - 2 * frobNorm (ΔA * X⁻¹) ^ 2)) ∧
          frobNorm (dQX.2 * X⁻¹) ≤ 1 / Real.sqrt 2 ∧
          frobNorm dQX.2 ≤
            (Real.sqrt 6 + Real.sqrt 3) *
              (⨅ D : CentroPosDiag n,
                Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
              spectralNorm Q * frobNorm ΔA ∧
          frobNorm dQX.1 ≤
            (2 * Real.sqrt 2 + 2) *
              (⨅ D : CentroPosDiag n,
                spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
              spectralNorm Q * frobNorm ΔA +
            (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (ΔA * X⁻¹) := by
  have hcond : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 := by
    rw [← frobNorm_transpose_mul_mul_inv_eq_of_sq hQX]; exact h24
  obtain ⟨hpert, _, dQX, ⟨hdQX, h28, h28_half, h22, h23⟩, huniq⟩ :=
    refined_perturbation_thm21 hQX hΔA hcond
  have h23_sq : frobNorm dQX.1 ≤
      (2 * Real.sqrt 2 + 2) *
        (⨅ D : CentroPosDiag n,
          spectralNorm (Q * D.toMatrix⁻¹) * spectralNorm (X⁻¹ * D.toMatrix)) *
        spectralNorm Q * frobNorm ΔA +
      (2 * Real.sqrt 3 + Real.sqrt 6) * frobNorm (ΔA * X⁻¹) := by
    rwa [frobNorm_transpose_mul_mul_inv_eq_of_sq hQX] at h23
  exact ⟨hpert, dQX,
    ⟨hdQX, h28, h28_half, h22, h23_sq⟩,
    fun dQX' ⟨hdQX', h1', h2', h3', h4'⟩ ↦
      huniq dQX' ⟨hdQX', h1', h2', h3', by
        rwa [frobNorm_transpose_mul_mul_inv_eq_of_sq hQX]⟩⟩

end Theorem21

end Papers.arxiv_2502_04698
