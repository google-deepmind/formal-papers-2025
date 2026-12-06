module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.List.Intervals
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform Parts, Frobenius Antecedents, and Matrix Minor Congruences

Formal power-series, logarithmic fundamental-matrix, Cartier-operator, and matrix-congruence
foundations for monic Euler differential operators $L = \delta^n + a_1(z)\delta^{n-1} + \cdots +
a_n(z)$ ($\delta = z \frac{d}{dz}$) with maximal order of multiplicity (MOM) at zero.

## Main declarations

- `psEulerDeriv`, `vecEulerDeriv`, `matEulerDeriv`, `matEvalZero`, `matCartier`, `powDiag`:
  Euler derivation $\delta$, constant-term evaluation, Cartier operators, and diagonal scalings.
- `eulerCompanion`, `eulerDiffEval`, `jetVec`, `IsMomAtZero`: companion systems, intertwining
  (`eulerDiffEval_sum_firstRow_eq_zero`), and nilpotency of $A(0)$.
- `logEulerDeriv`, `matLogEulerDeriv`, `logExpMat`, `uniformPart`: logarithmic fundamental
  matrices, `existsUnique_uniformPart`, and `exists_eq_smul_of_mom_solution`.
- `frobBaseMat`, `frobAntecedentCoeff`, `frobPassageMat`: Frobenius antecedents and passage
  identities (`eulerDiffEval_frobAntecedentCoeff_cartier`,
  `uniformPart_eulerCompanion_frobAntecedentCoeff`, `matEulerDeriv_frobPassageMat`).
- `minorProdMat`, `natCast_pow_dvd_minorProdMat_minor`: invertibility in $R⟦z^p⟧$ and $p^{m-1}$
  divisibility of $2 \times 2$ minors.

## Source correspondence

`arXiv:2502.00768`, Section 2.1 (`eulerCompanion`, `IsMomAtZero`), Remark 4.2 (`rem_sol`),
Lemma 4.3 (`lemm_paso_0`), Proposition 4.4(a),(b),(d) (`lemm_paso_base`), Remark 4.6
(`rem_frob_ac`), and Lemma 5.2 (`lemm_congruences`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open scoped PowerSeries Polynomial Matrix

private lemma map_ringHom_one {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ}
    (f : R₁ →+* R₂) : (1 : Matrix (Fin n) (Fin n) R₁).map f = 1 := f.mapMatrix.map_one
private lemma map_ringHom_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ}
    (f : R₁ →+* R₂) (A B : Matrix (Fin n) (Fin n) R₁) : A.map f * B.map f = (A * B).map f :=
  (f.mapMatrix.map_mul A B).symm
private lemma map_ringHom_add {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {n : ℕ}
    (f : R₁ →+* R₂) (A B : Matrix (Fin n) (Fin n) R₁) : A.map f + B.map f = (A + B).map f :=
  (f.mapMatrix.map_add A B).symm

/-! ### 1. Euler derivation, expansion, Cartier operator, and matrix operations -/

/-- The Euler derivation $\delta = z \frac{d}{dz}$ on formal power series `R⟦X⟧`. -/
noncomputable def psEulerDeriv (R : Type*) [CommRing R] : Derivation R R⟦X⟧ R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) • PowerSeries.derivative (R := R)
/-- Evaluation at $z = 0$ bundled as a matrix ring homomorphism. -/
noncomputable def matEvalZeroRingHom (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R⟦X⟧ →+* Matrix (Fin n) (Fin n) R :=
  (PowerSeries.constantCoeff (R := R)).mapMatrix
section EulerDeriv
variable {R : Type*} [CommRing R]
/-- Explicit formula expressing `psEulerDeriv` as multiplication of the formal derivative by `X`. -/
theorem psEulerDeriv_eq_X_mul_derivative (f : R⟦X⟧) :
    psEulerDeriv R f = PowerSeries.X * PowerSeries.derivative f := by
  simp [psEulerDeriv, smul_eq_mul]
@[simp] theorem constantCoeff_psEulerDeriv (f : R⟦X⟧) :
    PowerSeries.constantCoeff (psEulerDeriv R f) = 0 := by simp [psEulerDeriv_eq_X_mul_derivative]
@[simp] theorem coeff_psEulerDeriv (n : ℕ) (f : R⟦X⟧) :
    (psEulerDeriv R f).coeff n = (n : R) * f.coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [psEulerDeriv_eq_X_mul_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]; push_cast; ring
attribute [local irreducible] psEulerDeriv

@[simp] theorem psEulerDeriv_C (r : R) : psEulerDeriv R (PowerSeries.C r) = 0 := by
  ext n; rw [coeff_psEulerDeriv, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]
@[simp] theorem psEulerDeriv_X : psEulerDeriv R PowerSeries.X = PowerSeries.X := by
  ext n; cases n with | zero => simp | succ n => cases n <;> simp [PowerSeries.coeff_X]
/-- Coefficient of the `k`-th iterate of the Euler derivation $\delta^k$. -/
theorem coeff_iterate_psEulerDeriv (k m : ℕ) (f : R⟦X⟧) :
    ((psEulerDeriv R)^[k] f).coeff m = (m : R) ^ k * f.coeff m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_psEulerDeriv, ih]; ring
/-- Any positive iterate $\delta^k f$ ($k > 0$) has zero constant term. -/
theorem constantCoeff_iterate_psEulerDeriv_of_pos {k : ℕ} (hk : 0 < k) (f : R⟦X⟧) :
    PowerSeries.constantCoeff ((psEulerDeriv R)^[k] f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_iterate_psEulerDeriv,
    Nat.cast_zero, zero_pow hk.ne', zero_mul]
@[simp] theorem psEulerDeriv_expand (m : ℕ) (hm : m ≠ 0) (f : R⟦X⟧) :
    psEulerDeriv R (PowerSeries.expand m hm f) =
      (m : R) • PowerSeries.expand m hm (psEulerDeriv R f) := by
  ext k; rw [coeff_psEulerDeriv, PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hmk : m ∣ k
  · obtain ⟨d, rfl⟩ := hmk
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_psEulerDeriv]
    push_cast; ring
  · simp [PowerSeries.coeff_expand_of_not_dvd m hm _ hmk]
/-- Iterated Euler derivation commutes with `PowerSeries.expand m` up to `(m : R) ^ k`. -/
theorem iterate_psEulerDeriv_expand (m : ℕ) (hm : m ≠ 0) (k : ℕ) (f : R⟦X⟧) :
    (psEulerDeriv R)^[k] (PowerSeries.expand m hm f) =
      ((m : R) ^ k) • PowerSeries.expand m hm ((psEulerDeriv R)^[k] f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Derivation.map_smul, psEulerDeriv_expand,
      Function.iterate_succ_apply', smul_smul, ← pow_succ]
@[simp] theorem cartier_psEulerDeriv (q : ℕ) (f : R⟦X⟧) :
    PowerSeries.cartier R q 0 (psEulerDeriv R f) =
      (q : R) • psEulerDeriv R (PowerSeries.cartier R q 0 f) := by
  ext n; simp only [PowerSeries.coeff_cartier, add_zero, coeff_psEulerDeriv, PowerSeries.coeff_smul,
    smul_eq_mul]; push_cast; ring
/-- Commutation of the residue-zero Cartier operator with iterates of $\delta$. -/
theorem cartier_iterate_psEulerDeriv (q k : ℕ) (f : R⟦X⟧) :
    PowerSeries.cartier R q 0 ((psEulerDeriv R)^[k] f) =
      ((q : R) ^ k) • (psEulerDeriv R)^[k] (PowerSeries.cartier R q 0 f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', cartier_psEulerDeriv, ih, Derivation.map_smul,
      Function.iterate_succ_apply', smul_smul, ← pow_succ']
/-- Iterating the residue-zero Cartier operator $\Lambda_q$ $m$ times gives $\Lambda_{q^m}$. -/
theorem iterate_cartier_zero (q m : ℕ) (f : R⟦X⟧) :
    (PowerSeries.cartier R q 0)^[m] f = PowerSeries.cartier R (q ^ m) 0 f := by
  induction m with
  | zero => simp
  | succ m ih => ext k; simp [Function.iterate_succ_apply', ih, PowerSeries.coeff_cartier,
      pow_succ, mul_assoc]
/-- Componentwise Euler derivation on vectors of formal power series. -/
noncomputable def vecEulerDeriv {ι : Type*} (y : ι → R⟦X⟧) : ι → R⟦X⟧ :=
  fun i ↦ psEulerDeriv R (y i)
@[simp] theorem vecEulerDeriv_apply {ι : Type*} (y : ι → R⟦X⟧) (i : ι) :
    vecEulerDeriv y i = psEulerDeriv R (y i) := by rfl

/-- Entrywise Euler derivation on matrices of formal power series. -/
noncomputable def matEulerDeriv {ι κ : Type*} (M : Matrix ι κ R⟦X⟧) : Matrix ι κ R⟦X⟧ :=
  M.map (psEulerDeriv R)
@[simp] theorem matEulerDeriv_apply {ι κ : Type*} (M : Matrix ι κ R⟦X⟧) (i : ι) (j : κ) :
    matEulerDeriv M i j = psEulerDeriv R (M i j) := by rfl
@[simp] theorem matEulerDeriv_zero {ι κ : Type*} : matEulerDeriv (0 : Matrix ι κ R⟦X⟧) = 0 :=
  Matrix.ext fun _ _ ↦ map_zero (psEulerDeriv R)
@[simp] theorem matEulerDeriv_one {ι : Type*} [DecidableEq ι] :
    matEulerDeriv (1 : Matrix ι ι R⟦X⟧) = 0 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
@[simp] theorem matEulerDeriv_add {ι κ : Type*} (M N : Matrix ι κ R⟦X⟧) :
    matEulerDeriv (M + N) = matEulerDeriv M + matEulerDeriv N :=
  Matrix.ext fun i j ↦ map_add (psEulerDeriv R) (M i j) (N i j)
@[simp] theorem matEulerDeriv_sub {ι κ : Type*} (M N : Matrix ι κ R⟦X⟧) :
    matEulerDeriv (M - N) = matEulerDeriv M - matEulerDeriv N :=
  Matrix.ext fun i j ↦ map_sub (psEulerDeriv R) (M i j) (N i j)
@[simp] theorem matEulerDeriv_smul {ι κ : Type*} (c : R) (M : Matrix ι κ R⟦X⟧) :
    matEulerDeriv (c • M) = c • matEulerDeriv M :=
  Matrix.ext fun i j ↦ Derivation.map_smul (psEulerDeriv R) c (M i j)
@[simp] theorem matEulerDeriv_map_C {ι κ : Type*} (M : Matrix ι κ R) :
    matEulerDeriv (M.map PowerSeries.C) = 0 := Matrix.ext fun i j ↦ psEulerDeriv_C (M i j)

/-- Matrix Leibniz rule for `matEulerDeriv`. -/
theorem matEulerDeriv_mul {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ R⟦X⟧) (N : Matrix κ μ R⟦X⟧) :
    matEulerDeriv (M * N) = matEulerDeriv M * N + M * matEulerDeriv N :=
  Matrix.ext fun i j ↦ by
    simp only [matEulerDeriv_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
/-- Leibniz rule for matrix-vector multiplication under `vecEulerDeriv`. -/
theorem vecEulerDeriv_mulVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ R⟦X⟧) (y : κ → R⟦X⟧) :
    vecEulerDeriv (M *ᵥ y) = matEulerDeriv M *ᵥ y + M *ᵥ vecEulerDeriv y := by
  funext i; simp only [vecEulerDeriv_apply, Matrix.mulVec, dotProduct, Pi.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, matEulerDeriv_apply]
  rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
/-- Entrywise expansion commutes with `matEulerDeriv` up to the scalar `m`. -/
theorem matEulerDeriv_map_expand {ι κ : Type*} (m : ℕ) (hm : m ≠ 0) (M : Matrix ι κ R⟦X⟧) :
    matEulerDeriv (M.map (PowerSeries.expand m hm)) =
      (m : R) • (matEulerDeriv M).map (PowerSeries.expand m hm) :=
  Matrix.ext fun i j ↦ psEulerDeriv_expand m hm (M i j)
/-- Componentwise expansion commutes with `vecEulerDeriv` up to the scalar `m`. -/
theorem vecEulerDeriv_comp_expand {ι : Type*} (m : ℕ) (hm : m ≠ 0) (y : ι → R⟦X⟧) :
    vecEulerDeriv (fun i ↦ PowerSeries.expand m hm (y i)) =
      (m : R) • fun i ↦ PowerSeries.expand m hm (vecEulerDeriv y i) :=
  funext fun i ↦ psEulerDeriv_expand m hm (y i)

/-- Derivative of the inverse of an invertible power-series matrix unit. -/
theorem matEulerDeriv_units_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (U : (Matrix ι ι R⟦X⟧)ˣ) :
    matEulerDeriv (↑U⁻¹ : Matrix ι ι R⟦X⟧) =
      -(↑U⁻¹ : Matrix ι ι R⟦X⟧) * matEulerDeriv (U : Matrix ι ι R⟦X⟧) *
        (↑U⁻¹ : Matrix ι ι R⟦X⟧) := by
  have h1 : matEulerDeriv ((U : Matrix ι ι R⟦X⟧) * (↑U⁻¹ : Matrix ι ι R⟦X⟧)) = 0 := by
    rw [Units.mul_inv, matEulerDeriv_one]
  rw [matEulerDeriv_mul] at h1
  calc matEulerDeriv (↑U⁻¹ : Matrix ι ι R⟦X⟧)
      = (↑U⁻¹ : Matrix ι ι R⟦X⟧) * ((U : Matrix ι ι R⟦X⟧) *
          matEulerDeriv (↑U⁻¹ : Matrix ι ι R⟦X⟧)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right h1, mul_neg, neg_mul, neg_mul, mul_assoc]
/-- Derivative of the nonsingular inverse of a power-series matrix with unit determinant. -/
theorem matEulerDeriv_nonsing_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) R⟦X⟧) (hM : IsUnit M.det) :
    matEulerDeriv M⁻¹ = -M⁻¹ * matEulerDeriv M * M⁻¹ := by
  obtain ⟨U, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  simpa only [Matrix.coe_units_inv] using matEulerDeriv_units_inv U

/-- Evaluation of a power-series matrix at $z = 0$ by taking constant coefficients entrywise. -/
noncomputable def matEvalZero {ι : Type*} (M : Matrix ι ι R⟦X⟧) : Matrix ι ι R :=
  M.map PowerSeries.constantCoeff
@[simp] theorem matEvalZeroRingHom_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R⟦X⟧) :
    matEvalZeroRingHom R n M = matEvalZero M := by rfl
@[simp] theorem matEvalZero_apply {ι : Type*} (M : Matrix ι ι R⟦X⟧) (i j : ι) :
    matEvalZero M i j = PowerSeries.constantCoeff (M i j) := by rfl
@[simp] theorem matEvalZero_zero {ι : Type*} : matEvalZero (0 : Matrix ι ι R⟦X⟧) = 0 :=
  Matrix.ext fun _ _ ↦ map_zero PowerSeries.constantCoeff
@[simp] theorem matEvalZero_one {ι : Type*} [DecidableEq ι] :
    matEvalZero (1 : Matrix ι ι R⟦X⟧) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
@[simp] theorem matEvalZero_add {ι : Type*} (M N : Matrix ι ι R⟦X⟧) :
    matEvalZero (M + N) = matEvalZero M + matEvalZero N :=
  Matrix.ext fun i j ↦ map_add PowerSeries.constantCoeff (M i j) (N i j)
@[simp] theorem matEvalZero_sub {ι : Type*} (M N : Matrix ι ι R⟦X⟧) :
    matEvalZero (M - N) = matEvalZero M - matEvalZero N :=
  Matrix.ext fun i j ↦ map_sub PowerSeries.constantCoeff (M i j) (N i j)
@[simp] theorem matEvalZero_smul {ι : Type*} (c : R) (M : Matrix ι ι R⟦X⟧) :
    matEvalZero (c • M) = c • matEvalZero M := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem matEvalZero_mul {ι : Type*} [Fintype ι] (M N : Matrix ι ι R⟦X⟧) :
    matEvalZero (M * N) = matEvalZero M * matEvalZero N :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]
@[simp] theorem matEvalZero_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) R⟦X⟧) (k : ℕ) :
    matEvalZero (M ^ k) = (matEvalZero M) ^ k := map_pow (matEvalZeroRingHom R n) M k
@[simp] theorem matEvalZero_map_C {ι : Type*} (M : Matrix ι ι R) :
    matEvalZero (M.map PowerSeries.C) = M := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem matEvalZero_matEulerDeriv {ι : Type*} (M : Matrix ι ι R⟦X⟧) :
    matEvalZero (matEulerDeriv M) = 0 := Matrix.ext fun _ _ ↦ by simp
@[simp] theorem matEvalZero_map_expand {ι : Type*} (m : ℕ) (hm : m ≠ 0) (M : Matrix ι ι R⟦X⟧) :
    matEvalZero (M.map (PowerSeries.expand m hm)) = matEvalZero M := Matrix.ext fun _ _ ↦ by simp

/-- The constant term of `det M` is `det (matEvalZero M)`. -/
theorem constantCoeff_det {n : ℕ} (M : Matrix (Fin n) (Fin n) R⟦X⟧) :
    PowerSeries.constantCoeff M.det = (matEvalZero M).det :=
  RingHom.map_det PowerSeries.constantCoeff M
/-- If `matEvalZero M` is invertible over `R`, then `M.det` is a unit in `R⟦X⟧`. -/
theorem isUnit_det_of_isUnit_matEvalZero {n : ℕ} {M : Matrix (Fin n) (Fin n) R⟦X⟧}
    (hM : IsUnit (matEvalZero M)) : IsUnit M.det :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (constantCoeff_det M ▸ (Matrix.isUnit_iff_isUnit_det _).mp hM)
/-- A square power-series matrix is invertible whenever its evaluation at $z = 0$ is invertible. -/
theorem isUnit_of_isUnit_matEvalZero {n : ℕ} {M : Matrix (Fin n) (Fin n) R⟦X⟧}
    (hM : IsUnit (matEvalZero M)) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_det_of_isUnit_matEvalZero hM)
/-- Any square power-series matrix with `matEvalZero M = 1` is a unit. -/
theorem isUnit_of_matEvalZero_eq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) R⟦X⟧}
    (hM : matEvalZero M = 1) : IsUnit M := isUnit_of_isUnit_matEvalZero (hM ▸ isUnit_one)

/-- Entrywise residue-zero Cartier operator $\Lambda_q$ on matrices of formal power series. -/
noncomputable def matCartier {ι κ : Type*} (q : ℕ) (M : Matrix ι κ R⟦X⟧) : Matrix ι κ R⟦X⟧ :=
  M.map (PowerSeries.cartier R q 0)
@[simp] theorem matCartier_apply {ι κ : Type*} (q : ℕ) (M : Matrix ι κ R⟦X⟧) (i : ι) (j : κ) :
    matCartier q M i j = PowerSeries.cartier R q 0 (M i j) := by rfl
/-- At nonzero modulus, `matCartier q` preserves the identity matrix. -/
theorem matCartier_one {ι : Type*} [DecidableEq ι] (q : ℕ) (hq : q ≠ 0) :
    matCartier q (1 : Matrix ι ι R⟦X⟧) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h, hq]
/-- Right multiplication by a constant matrix commutes with `matCartier q`. -/
theorem matCartier_mul_map_C {ι κ μ : Type*} [Fintype κ] (q : ℕ)
    (M : Matrix ι κ R⟦X⟧) (N : Matrix κ μ R) :
    matCartier q (M * N.map PowerSeries.C) = matCartier q M * N.map PowerSeries.C :=
  Matrix.ext fun i j ↦ by
    simp only [matCartier_apply, Matrix.mul_apply, Matrix.map_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_comm (M i k), ← PowerSeries.smul_eq_C_mul, LinearMap.map_smul,
        PowerSeries.smul_eq_C_mul, mul_comm]
@[simp] theorem matEvalZero_matCartier {ι : Type*} (q : ℕ) (M : Matrix ι ι R⟦X⟧) :
    matEvalZero (matCartier q M) = matEvalZero M := Matrix.ext fun _ _ ↦ by simp
/-- Iterating `matCartier q` $m$ times equals `matCartier (q ^ m)`. -/
theorem iterate_matCartier {ι κ : Type*} (q m : ℕ) (M : Matrix ι κ R⟦X⟧) :
    (matCartier q)^[m] M = matCartier (q ^ m) M := by
  induction m with
  | zero => simp [matCartier]
  | succ m ih =>
    refine Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_
    simp [Function.iterate_succ_apply', ih, PowerSeries.coeff_cartier, pow_succ, mul_assoc]

attribute [local irreducible] matCartier
end EulerDeriv

section PowDiag
/-- The geometric diagonal matrix $\mathrm{diag}(1, c, c^2, \dots, c^{n-1})$. -/
def powDiag {R : Type*} [Semiring R] (c : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ c ^ (i : ℕ)
@[simp] theorem powDiag_apply {R : Type*} [Semiring R] (c : R) (n : ℕ) (i j : Fin n) :
    powDiag c n i j = if i = j then c ^ (i : ℕ) else 0 := Matrix.diagonal_apply _ i j
@[simp] theorem powDiag_one {R : Type*} [Semiring R] (n : ℕ) : powDiag (1 : R) n = 1 := by
  simp [powDiag]
private lemma powDiag_map_C {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (powDiag c n).map PowerSeries.C = Matrix.diagonal fun i : Fin n ↦ PowerSeries.C (c ^ (i : ℕ)) :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [powDiag, h]
/-- Multiplicativity of `powDiag` in its scalar parameter over a commutative semiring. -/
theorem powDiag_mul {R : Type*} [CommSemiring R] (c d : R) (n : ℕ) :
    powDiag c n * powDiag d n = powDiag (c * d) n := by
  simp [powDiag, Matrix.diagonal_mul_diagonal, mul_pow]
/-- Left inverse identity `powDiag c⁻¹ n * powDiag c n = 1` for a nonzero field element `c`. -/
theorem powDiag_inv_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (n : ℕ) :
    powDiag c⁻¹ n * powDiag c n = 1 := by rw [powDiag_mul, inv_mul_cancel₀ hc, powDiag_one]
/-- Right inverse identity `powDiag c n * powDiag c⁻¹ n = 1` for a nonzero field element `c`. -/
theorem mul_powDiag_inv {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (n : ℕ) :
    powDiag c n * powDiag c⁻¹ n = 1 := by rw [powDiag_mul, mul_inv_cancel₀ hc, powDiag_one]
/-- `powDiag c n` has unit determinant whenever `c ≠ 0` over a field. -/
theorem isUnit_det_powDiag {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (n : ℕ) :
    IsUnit (powDiag c n).det := Matrix.isUnit_det_of_left_inverse (powDiag_inv_mul hc n)
end PowDiag

/-! ### 2. Companion matrices of monic $\delta$-operators and MOM operators -/

section Companion
/-- Companion matrix of $L = \delta^n + \sum_{j=0}^{n-1} a_j \delta^j$ with bottom row `-a`. -/
def eulerCompanion {S : Type*} [Ring S] {n : ℕ} (a : Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -a j
@[simp] theorem eulerCompanion_apply {S : Type*} [Ring S] {n : ℕ} (a : Fin n → S) (i j : Fin n) :
    eulerCompanion a i j =
      if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -a j := by rfl
/-- Evaluation of the monic operator $L = D^n + \sum_{j=0}^{n-1} a_j D^j$ on an element `f`. -/
def eulerDiffEval {S : Type*} [Semiring S] (D : S → S) {n : ℕ} (a : Fin n → S) (f : S) : S :=
  D^[n] f + ∑ j : Fin n, a j * D^[(j : ℕ)] f
/-- Unfolded formula for `eulerDiffEval`. -/
theorem eulerDiffEval_def {S : Type*} [Semiring S] (D : S → S) {n : ℕ} (a : Fin n → S) (f : S) :
    eulerDiffEval D a f = D^[n] f + ∑ j : Fin n, a j * D^[(j : ℕ)] f := by rfl
/-- Jet vector $(f, D f, \dots, D^{n-1} f)$ of order `n` associated to `f`. -/
def jetVec {S : Type*} (D : S → S) (n : ℕ) (f : S) : Fin n → S := fun i ↦ D^[(i : ℕ)] f
@[simp] theorem jetVec_apply {S : Type*} (D : S → S) (n : ℕ) (f : S) (i : Fin n) :
    jetVec D n f i = D^[(i : ℕ)] f := by rfl
/-- Any `v` solving `D ∘ v = eulerCompanion a *ᵥ v` ($n > 0$) equals `jetVec D n (v 0)`. -/
theorem eq_jetVec_of_comp_eq_eulerCompanion_mulVec {S : Type*} [Ring S] (D : S → S)
    {n : ℕ} [NeZero n] {a : Fin n → S} {v : Fin n → S} (hv : D ∘ v = eulerCompanion a *ᵥ v) :
    v = jetVec D n (v 0) := by
  funext ⟨k, hk⟩; induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hstep := congr_fun hv ⟨k, hk'⟩
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, eulerCompanion_apply, hk,
      ↓reduceIte, ite_mul, one_mul, zero_mul] at hstep
    rw [Finset.sum_eq_single ⟨k + 1, hk⟩ (fun x _ hx ↦ by
      split_ifs with hxk <;> [exact False.elim (hx (Fin.ext hxk)); rfl]) (by simp)] at hstep
    simp only [↓reduceIte] at hstep
    rw [← hstep, ih hk', jetVec_apply, jetVec_apply, Function.iterate_succ_apply']
/-- For `n > 0`, `jetVec D n f` solves `D ∘ jetVec = A *ᵥ jetVec` iff `eulerDiffEval D a f = 0`. -/
theorem comp_jetVec_eq_eulerCompanion_mulVec_iff {S : Type*} [Ring S] (D : S → S)
    {n : ℕ} (hn : 0 < n) (a : Fin n → S) (f : S) :
    (D ∘ jetVec D n f) = eulerCompanion a *ᵥ jetVec D n f ↔ eulerDiffEval D a f = 0 := by
  constructor
  · intro h; let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hlast := congr_fun h last
    simp only [Function.comp_apply, jetVec_apply, Matrix.mulVec, dotProduct, eulerCompanion_apply,
      show ¬ (last : ℕ) + 1 < n by dsimp [last]; omega, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib] at hlast
    rw [← Function.iterate_succ_apply' D (last : ℕ) f, Nat.succ_eq_add_one,
      show (last : ℕ) + 1 = n from Nat.sub_add_cancel hn] at hlast
    rw [eulerDiffEval_def, hlast, neg_add_cancel]
  · intro hf; funext i
    simp only [Function.comp_apply, jetVec_apply, Matrix.mulVec, dotProduct, eulerCompanion_apply]
    rw [← Function.iterate_succ_apply' D (i : ℕ) f, Nat.succ_eq_add_one]
    split_ifs with hi
    · simp only [ite_mul, one_mul, zero_mul]; symm
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩ (fun x _ hx ↦ by
        split_ifs with hxi <;> [exact False.elim (hx (Fin.ext hxi)); rfl]) (by simp)]; simp
    · rw [show (i : ℕ) + 1 = n by omega]
      simp only [neg_mul, Finset.sum_neg_distrib]; exact eq_neg_of_add_eq_zero_left hf
/-- Power-series specialization: `jetVec (psEulerDeriv R) n f` solves the companion system iff
`f` is annihilated by `a`. -/
theorem vecEulerDeriv_jetVec_eq_iff {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (a : Fin n → R⟦X⟧) (f : R⟦X⟧) :
    vecEulerDeriv (jetVec (psEulerDeriv R) n f) =
      eulerCompanion a *ᵥ jetVec (psEulerDeriv R) n f ↔
      eulerDiffEval (psEulerDeriv R) a f = 0 :=
  comp_jetVec_eq_eulerCompanion_mulVec_iff (psEulerDeriv R) hn a f
/-- Initial entry `v 0` of any solution `D ∘ v = eulerCompanion a *ᵥ v` satisfies `L(v 0) = 0`. -/
theorem eulerDiffEval_eq_zero_of_comp_eq_eulerCompanion_mulVec {S : Type*} [Ring S] (D : S → S)
    {n : ℕ} [NeZero n] {a : Fin n → S} {v : Fin n → S} (hv : D ∘ v = eulerCompanion a *ᵥ v) :
    eulerDiffEval D a (v 0) = 0 := by
  have hjet := eq_jetVec_of_comp_eq_eulerCompanion_mulVec D hv
  rw [hjet] at hv; exact (comp_jetVec_eq_eulerCompanion_mulVec_iff D (NeZero.pos n) a (v 0)).mp hv
/-- Intertwining property: if $\delta H = A H - H B$ with $A = \mathrm{eulerCompanion}(a)$ ($n > 0$)
and $\delta y = B y$, then $\sum_j H_{0, j} y_j$ is annihilated by `a`. -/
theorem eulerDiffEval_sum_firstRow_eq_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {a : Fin n → R⟦X⟧} {B H : Matrix (Fin n) (Fin n) R⟦X⟧} {y : Fin n → R⟦X⟧}
    (hH : matEulerDeriv H = eulerCompanion a * H - H * B) (hy : vecEulerDeriv y = B *ᵥ y) :
    eulerDiffEval (psEulerDeriv R) a (∑ j : Fin n, H 0 j * y j) = 0 := by
  have hv : (psEulerDeriv R) ∘ (H *ᵥ y) = eulerCompanion a *ᵥ (H *ᵥ y) := by
    change vecEulerDeriv (H *ᵥ y) = _
    rw [vecEulerDeriv_mulVec, hH, hy, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, sub_add_cancel]
  simpa only [Matrix.mulVec, dotProduct] using
    eulerDiffEval_eq_zero_of_comp_eq_eulerCompanion_mulVec (psEulerDeriv R) hv

/-- Additivity of `eulerDiffEval (psEulerDeriv R) a`. -/
theorem eulerDiffEval_psEulerDeriv_add {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R⟦X⟧) (f g : R⟦X⟧) :
    eulerDiffEval (psEulerDeriv R) a (f + g) =
      eulerDiffEval (psEulerDeriv R) a f + eulerDiffEval (psEulerDeriv R) a g := by
  have hiter : ∀ k, (psEulerDeriv R)^[k] (f + g) =
      (psEulerDeriv R)^[k] f + (psEulerDeriv R)^[k] g := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  simp only [eulerDiffEval_def, hiter, mul_add, Finset.sum_add_distrib]; abel
/-- Scalar linearity of `eulerDiffEval (psEulerDeriv R) a`. -/
theorem eulerDiffEval_psEulerDeriv_smul {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R⟦X⟧) (c : R) (f : R⟦X⟧) :
    eulerDiffEval (psEulerDeriv R) a (c • f) = c • eulerDiffEval (psEulerDeriv R) a f := by
  have hiter : ∀ k, (psEulerDeriv R)^[k] (c • f) = c • (psEulerDeriv R)^[k] f := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Function.iterate_succ_apply']
  simp only [eulerDiffEval_def, hiter, mul_smul_comm, ← Finset.smul_sum, smul_add]

/-- Maximal order of multiplicity (MOM) at zero: every coefficient `a j` vanishes at $z = 0$. -/
def IsMomAtZero {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R⟦X⟧) : Prop :=
  ∀ j : Fin n, PowerSeries.constantCoeff (a j) = 0
@[simp] theorem isMomAtZero_iff {R : Type*} [CommRing R] {n : ℕ} {a : Fin n → R⟦X⟧} :
    IsMomAtZero a ↔ ∀ j : Fin n, PowerSeries.constantCoeff (a j) = 0 := by rfl

/-- For a MOM operator, `matEvalZero (eulerCompanion a)` is the superdiagonal Jordan block $J$. -/
theorem matEvalZero_eulerCompanion_of_isMomAtZero {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R⟦X⟧} (ha : IsMomAtZero a) (i j : Fin n) :
    matEvalZero (eulerCompanion a) i j =
      if (i : ℕ) + 1 < n ∧ (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [matEvalZero_apply, eulerCompanion_apply]
  by_cases h1 : (i : ℕ) + 1 < n
  · by_cases h2 : (j : ℕ) = (i : ℕ) + 1 <;> simp [h1, h2]
  · simp [h1, ha j]

private lemma matEvalZero_eulerCompanion_pow_apply {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R⟦X⟧} (ha : IsMomAtZero a) (r : ℕ) (i j : Fin n) :
    ((matEvalZero (eulerCompanion a)) ^ r) i j =
      if (i : ℕ) + r < n ∧ (j : ℕ) = (i : ℕ) + r then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hij (Fin.ext h.symm)]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]; simp_rw [matEvalZero_eulerCompanion_of_isMomAtZero ha, ih]
    by_cases hir : (i : ℕ) + (r + 1) < n
    · have hi1 : (i : ℕ) + 1 < n := by omega
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩
        (fun k _ hk ↦ by simp [show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hk (Fin.ext h)]) (by simp)]
      simp only [hi1, true_and, ↓reduceIte, one_mul]
      exact if_congr (by constructor <;> (intro h; omega)) rfl rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hir h.1), Finset.sum_eq_zero]
      intro k _; split_ifs <;> [omega; simp; simp; simp]

/-- If `a` is MOM at zero, then `(matEvalZero (eulerCompanion a)) ^ n = 0`. -/
theorem matEvalZero_eulerCompanion_pow_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R⟦X⟧} (ha : IsMomAtZero a) : (matEvalZero (eulerCompanion a)) ^ n = 0 :=
  Matrix.ext fun i j ↦ by
    rw [matEvalZero_eulerCompanion_pow_apply ha n i j, Matrix.zero_apply, ite_eq_right_iff]
    intro h; omega
/-- Scaling commutation $\mathrm{diag}(1, c, \dots, c^{n-1}) (c J) = J \mathrm{diag}(1, c, \dots)$
for the nilpotent Jordan block $J = \mathrm{matEvalZero}(\mathrm{eulerCompanion}(a))$. -/
theorem powDiag_mul_smul_matEvalZero_eulerCompanion {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R⟦X⟧} (ha : IsMomAtZero a) (c : R) :
    powDiag c n * (c • matEvalZero (eulerCompanion a)) =
      matEvalZero (eulerCompanion a) * powDiag c n :=
  Matrix.ext fun i j ↦ by
    rw [powDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      matEvalZero_eulerCompanion_of_isMomAtZero ha]
    split_ifs with h <;> [rw [h.2, pow_succ, mul_one, one_mul]; simp]
end Companion

/-! ### 3. Logarithmic fundamental matrices and the uniform part -/

private noncomputable def polyMapEulerDeriv {R : Type*} [CommRing R] (P : (R⟦X⟧)[X]) :
    (R⟦X⟧)[X] := ∑ k ∈ P.support, Polynomial.monomial k (psEulerDeriv R (P.coeff k))
private lemma coeff_polyMapEulerDeriv {R : Type*} [CommRing R] (P : (R⟦X⟧)[X]) (m : ℕ) :
    (polyMapEulerDeriv P).coeff m = psEulerDeriv R (P.coeff m) := by
  rw [polyMapEulerDeriv, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm <;> [rfl; rw [Polynomial.notMem_support_iff.mp hm, map_zero]]
private noncomputable def polyCoeffEulerDeriv (R : Type*) [CommRing R] :
    Derivation R (R⟦X⟧)[X] (R⟦X⟧)[X] :=
  Derivation.mk'
    { toFun := polyMapEulerDeriv
      map_add' := fun _ _ ↦ by ext k; simp [coeff_polyMapEulerDeriv]
      map_smul' := fun _ _ ↦ by ext k; simp [coeff_polyMapEulerDeriv] }
    fun P Q ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
      rw [smul_eq_mul, smul_eq_mul, mul_comm Q]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_polyMapEulerDeriv, Polynomial.coeff_mul,
        map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Polynomial.coeff_add]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Extended Euler derivation on `(R⟦X⟧)[X]` ($R⟦z⟧[\log z]$), acting as `psEulerDeriv R` on
coefficients and mapping `Polynomial.X` ($\log z$) to `1`. -/
noncomputable def logEulerDeriv (R : Type*) [CommRing R] : Derivation R (R⟦X⟧)[X] (R⟦X⟧)[X] :=
  polyCoeffEulerDeriv R + (Polynomial.derivative').restrictScalars R

section LogEulerDeriv
variable {R : Type*} [CommRing R]

@[simp] theorem coeff_logEulerDeriv (P : (R⟦X⟧)[X]) (k : ℕ) :
    (logEulerDeriv R P).coeff k = psEulerDeriv R (P.coeff k) + P.coeff (k + 1) * (k + 1) := by
  simp [logEulerDeriv, polyCoeffEulerDeriv, coeff_polyMapEulerDeriv, Polynomial.coeff_derivative]
attribute [local irreducible] logEulerDeriv

@[simp] theorem logEulerDeriv_C (f : R⟦X⟧) :
    logEulerDeriv R (Polynomial.C f) = Polynomial.C (psEulerDeriv R f) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by cases k <;> simp
@[simp] theorem logEulerDeriv_X : logEulerDeriv R (Polynomial.X : (R⟦X⟧)[X]) = 1 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    cases k with
    | zero => simp
    | succ k => cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Entrywise extended Euler derivation on matrices over `(R⟦X⟧)[X]`. -/
noncomputable def matLogEulerDeriv {ι κ : Type*} (M : Matrix ι κ (R⟦X⟧)[X]) :
    Matrix ι κ (R⟦X⟧)[X] := M.map (logEulerDeriv R)
@[simp] theorem matLogEulerDeriv_apply {ι κ : Type*} (M : Matrix ι κ (R⟦X⟧)[X]) (i : ι) (j : κ) :
    matLogEulerDeriv M i j = logEulerDeriv R (M i j) := by rfl
@[simp] theorem matLogEulerDeriv_one {ι : Type*} [DecidableEq ι] :
    matLogEulerDeriv (1 : Matrix ι ι (R⟦X⟧)[X]) = 0 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
@[simp] theorem matLogEulerDeriv_map_C {ι κ : Type*} (M : Matrix ι κ R⟦X⟧) :
    matLogEulerDeriv (M.map Polynomial.C) = (matEulerDeriv M).map Polynomial.C :=
  Matrix.ext fun _ _ ↦ by simp
/-- Matrix Leibniz rule for `matLogEulerDeriv`. -/
theorem matLogEulerDeriv_mul {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ (R⟦X⟧)[X]) (N : Matrix κ μ (R⟦X⟧)[X]) :
    matLogEulerDeriv (M * N) = matLogEulerDeriv M * N + M * matLogEulerDeriv N := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [matLogEulerDeriv_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
end LogEulerDeriv

section LogExpAndUniformPart
variable {K : Type*} [Field K]

/-- Truncated logarithmic matrix exponential $\sum_{j=0}^{m-1} \frac{1}{j!} N^j (\log z)^j$. -/
noncomputable def logExpMat {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    Matrix (Fin n) (Fin n) (K⟦X⟧)[X] :=
  ∑ j ∈ Finset.range m, ((j.factorial : K)⁻¹ • (N ^ j)).map fun c ↦
    Polynomial.C (PowerSeries.C c) * Polynomial.X ^ j
/-- When $N^m = 0$, the $d$-th polynomial coefficient of `logExpMat N m` is $\frac{1}{d!} N^d$. -/
theorem coeff_logExpMat_of_pow_eq_zero {n m : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : N ^ m = 0) (i k : Fin n) (d : ℕ) :
    (logExpMat N m i k).coeff d = PowerSeries.C ((d.factorial : K)⁻¹ * (N ^ d) i k) := by
  simp only [logExpMat, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hd : d < m
  · rw [Finset.sum_eq_single d (fun j _ hjd ↦ by simp [hjd.symm])
      (fun hd' ↦ False.elim (hd' (Finset.mem_range.mpr hd)))]; simp
  · have hpow : N ^ d = 0 := by
      rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hd), pow_add, hN, zero_mul]
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [show d ≠ j by have := Finset.mem_range.mp hj; omega]]
    simp [hpow]
@[simp] theorem logExpMat_zero_matrix {n : ℕ} : logExpMat (0 : Matrix (Fin n) (Fin n) K) 1 = 1 :=
  Matrix.ext fun i k ↦ by by_cases hik : i = k <;> simp [logExpMat, Matrix.one_apply, hik]
attribute [local irreducible] logExpMat

/-- Independence of `logExpMat N m` from the truncation bound once $N^m = 0$. -/
theorem logExpMat_eq_of_pow_eq_zero {n m₁ m₂ : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (h₁ : N ^ m₁ = 0) (h₂ : N ^ m₂ = 0) : logExpMat N m₁ = logExpMat N m₂ :=
  Matrix.ext fun i k ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ by
    rw [coeff_logExpMat_of_pow_eq_zero h₁, coeff_logExpMat_of_pow_eq_zero h₂]

private noncomputable def matCoeff {R : Type*} [CommRing R] {ι κ : Type*}
    (k : ℕ) (M : Matrix ι κ R⟦X⟧) : Matrix ι κ R := M.map (PowerSeries.coeff k)
private lemma matrix_powerSeries_ext {R : Type*} [CommRing R] {ι κ : Type*}
    {M N : Matrix ι κ R⟦X⟧} (h : ∀ k, matCoeff k M = matCoeff k N) : M = N :=
  Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ congr_fun (congr_fun (h k) i) j
private lemma matCoeff_zero {R : Type*} [CommRing R] {ι : Type*} (M : Matrix ι ι R⟦X⟧) :
    matCoeff 0 M = matEvalZero M := Matrix.ext fun _ _ ↦ by simp [matCoeff, matEvalZero]
private lemma matCoeff_sub {R : Type*} [CommRing R] {ι κ : Type*}
    (k : ℕ) (M N : Matrix ι κ R⟦X⟧) : matCoeff k (M - N) = matCoeff k M - matCoeff k N :=
  Matrix.ext fun _ _ ↦ by simp [matCoeff]
private lemma matCoeff_matEulerDeriv {R : Type*} [CommRing R] {ι κ : Type*}
    (k : ℕ) (M : Matrix ι κ R⟦X⟧) : matCoeff k (matEulerDeriv M) = (k : R) • matCoeff k M :=
  Matrix.ext fun _ _ ↦ by simp [matCoeff]
private lemma matCoeff_mul_map_C {R : Type*} [CommRing R] {ι κ μ : Type*} [Fintype κ]
    (k : ℕ) (M : Matrix ι κ R⟦X⟧) (N : Matrix κ μ R) :
    matCoeff k (M * N.map PowerSeries.C) = matCoeff k M * N :=
  Matrix.ext fun i j ↦ by
    simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (M i l), PowerSeries.coeff_C_mul, mul_comm]
private lemma matCoeff_succ_mul {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (A Y : Matrix (Fin n) (Fin n) R⟦X⟧) :
    matCoeff (d + 1) (A * Y) = matEvalZero A * matCoeff (d + 1) Y +
      ∑ j : Fin (d + 1), matCoeff ((j : ℕ) + 1) A * matCoeff (d - (j : ℕ)) Y :=
  Matrix.ext fun i l ↦ by
    simp only [matCoeff, matEvalZero, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sum_apply, map_sum, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_comm, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, Nat.succ_sub_succ_eq_sub,
      ← Fin.sum_univ_eq_sum_range]

private def leftMulEnd {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) :=
  { toFun := (N * ·), map_add' := mul_add N, map_smul' := fun _ _ ↦ by simp }
private def rightMulEnd {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) :=
  { toFun := (· * N), map_add' := fun X Y ↦ add_mul X Y N, map_smul' := fun _ _ ↦ by simp }
private lemma leftMulEnd_pow {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (X : Matrix (Fin n) (Fin n) K) : (leftMulEnd N ^ r) X = N ^ r * X := by
  induction r generalizing X with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' (leftMulEnd N), pow_succ' N]; change N * (leftMulEnd N ^ r) X = _
    rw [ih, mul_assoc]
private lemma rightMulEnd_pow {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (X : Matrix (Fin n) (Fin n) K) : (rightMulEnd N ^ r) X = X * N ^ r := by
  induction r generalizing X with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' (rightMulEnd N), pow_succ N, ← mul_assoc]; exact congrArg (· * N) (ih X)
private def adMat {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
    Module.End K (Matrix (Fin n) (Fin n) K) := leftMulEnd N - rightMulEnd N
private lemma adMat_apply {n : ℕ} (N X : Matrix (Fin n) (Fin n) K) :
    adMat N X = N * X - X * N := rfl
private noncomputable def resolventEnd {V : Type*} [AddCommGroup V] [Module K V]
    (c : K) (T : Module.End K V) (M : ℕ) : Module.End K V :=
  ∑ r ∈ Finset.range M, (c⁻¹ ^ (r + 1)) • (T ^ r)
private lemma commute_add_pow_eq_zero {R : Type*} [Ring R] {x y : R} (hxy : Commute x y)
    {m₁ m₂ : ℕ} (hx : x ^ m₁ = 0) (hy : y ^ m₂ = 0) : (x + y) ^ (m₁ + m₂) = 0 := by
  rw [hxy.add_pow', Finset.sum_eq_zero]; intro ab hab; have := Finset.mem_antidiagonal.mp hab
  by_cases h1 : m₁ ≤ ab.1
  · simp [show x ^ ab.1 = 0 by rw [← Nat.add_sub_of_le h1, pow_add, hx, zero_mul]]
  · simp [show y ^ ab.2 = 0 by rw [← Nat.add_sub_of_le (show m₂ ≤ ab.2 by omega), pow_add, hy,
      zero_mul]]
private lemma neg_pow_eq_zero_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {m : ℕ}
    (hx : x ^ m = 0) : (-x) ^ m = 0 := by rw [neg_pow, hx, mul_zero]
private lemma adMat_pow_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) :
    (adMat N) ^ (n + n) = 0 := by
  rw [adMat, sub_eq_add_neg]
  exact commute_add_pow_eq_zero (by ext X; simp [leftMulEnd, rightMulEnd, mul_assoc])
    (by ext X; simp [leftMulEnd_pow, hN])
    (neg_pow_eq_zero_of_pow_eq_zero (by ext X; simp [rightMulEnd_pow, hN]))
private lemma sub_mul_resolventEnd {V : Type*} [AddCommGroup V] [Module K V]
    {c : K} (hc : c ≠ 0) (T : Module.End K V) (M : ℕ) :
    (c • (1 : Module.End K V) - T) * resolventEnd c T M = 1 - (c⁻¹ ^ M) • (T ^ M) := by
  induction M with
  | zero => simp [resolventEnd]
  | succ M ih => rw [resolventEnd, Finset.sum_range_succ, ← resolventEnd, mul_add, ih, sub_mul,
      smul_mul_assoc, one_mul, smul_smul, pow_succ' c⁻¹ M, mul_inv_cancel_left₀ hc,
      mul_smul_comm, ← pow_succ' T M]; abel
private lemma resolventEnd_mul_sub {V : Type*} [AddCommGroup V] [Module K V]
    {c : K} (hc : c ≠ 0) (T : Module.End K V) (M : ℕ) :
    resolventEnd c T M * (c • (1 : Module.End K V) - T) = 1 - (c⁻¹ ^ M) • (T ^ M) := by
  induction M with
  | zero => simp [resolventEnd]
  | succ M ih => rw [resolventEnd, Finset.sum_range_succ, ← resolventEnd, add_mul, ih, mul_sub,
      mul_smul_comm, mul_one, smul_smul, pow_succ' c⁻¹ M, mul_inv_cancel_left₀ hc,
      smul_mul_assoc, ← pow_succ T M]; abel
private noncomputable def uniformPartCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | d + 1 => resolventEnd ((d + 1 : ℕ) : K) (adMat (matEvalZero A)) (n + n)
      (∑ j : Fin (d + 1), matCoeff ((j : ℕ) + 1) A * uniformPartCoeff A (d - (j : ℕ)))
termination_by k => k
decreasing_by omega
/-- Canonical uniform part $Y_A \in M_n(K⟦z⟧)$ of $\delta X = A X$ when $A(0)^n = 0$. -/
noncomputable def uniformPart {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    Matrix (Fin n) (Fin n) K⟦X⟧ :=
  Matrix.of fun i l ↦ PowerSeries.mk fun k ↦ uniformPartCoeff A k i l
private lemma matCoeff_uniformPart {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) (k : ℕ) :
    matCoeff k (uniformPart A) = uniformPartCoeff A k :=
  Matrix.ext fun _ _ ↦ by simp [matCoeff, uniformPart]
attribute [local irreducible] uniformPart
@[simp] theorem matEvalZero_uniformPart {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    matEvalZero (uniformPart A) = 1 := by
  rw [← matCoeff_zero, matCoeff_uniformPart, uniformPartCoeff]
/-- The determinant of `uniformPart A` is a unit in `K⟦X⟧`. -/
theorem isUnit_det_uniformPart {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    IsUnit (uniformPart A).det := isUnit_det_of_isUnit_matEvalZero (by simp)
/-- `uniformPart A` is an invertible matrix in `Matrix (Fin n) (Fin n) K⟦X⟧`. -/
theorem isUnit_uniformPart {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) : IsUnit (uniformPart A) :=
  isUnit_of_matEvalZero_eq_one (matEvalZero_uniformPart A)
/-- `uniformPart A` bundled as a unit in `(Matrix (Fin n) (Fin n) K⟦X⟧)ˣ`. -/
noncomputable def uniformPartUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    (Matrix (Fin n) (Fin n) K⟦X⟧)ˣ := (isUnit_uniformPart A).unit
@[simp] theorem coe_uniformPartUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    (uniformPartUnit A : Matrix (Fin n) (Fin n) K⟦X⟧) = uniformPart A := IsUnit.unit_spec _
/-- The entry $f_0 = (Y_A)_{0, 0}$ of `uniformPart (eulerCompanion a)` has constant term $1$. -/
theorem constantCoeff_uniformPart_eulerCompanion_zero {n : ℕ} [NeZero n] (a : Fin n → K⟦X⟧) :
    PowerSeries.constantCoeff (uniformPart (eulerCompanion a) 0 0) = 1 := by
  simpa using congr_fun (congr_fun (matEvalZero_uniformPart (eulerCompanion a)) 0) 0
/-- Exponential addition law `logExpMat N₁ m₁ * logExpMat N₂ m₂ = logExpMat (N₁ + N₂) (m₁ + m₂)`
for commuting nilpotent constant matrices. -/
theorem logExpMat_mul_of_commute [CharZero K] {n m₁ m₂ : ℕ} {N₁ N₂ : Matrix (Fin n) (Fin n) K}
    (hcomm : Commute N₁ N₂) (h₁ : N₁ ^ m₁ = 0) (h₂ : N₂ ^ m₂ = 0) :
    logExpMat N₁ m₁ * logExpMat N₂ m₂ = logExpMat (N₁ + N₂) (m₁ + m₂) := by
  have h12 : (N₁ + N₂) ^ (m₁ + m₂) = 0 := commute_add_pow_eq_zero hcomm h₁ h₂
  refine Matrix.ext fun i k ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ ?_
  rw [Matrix.mul_apply, Polynomial.finsetSum_coeff, coeff_logExpMat_of_pow_eq_zero h12]
  simp_rw [Polynomial.coeff_mul, coeff_logExpMat_of_pow_eq_zero h₁,
    coeff_logExpMat_of_pow_eq_zero h₂, ← map_mul, ← map_sum]
  congr 1; rw [Finset.sum_comm, hcomm.add_pow' d, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hd : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
  have hchoose : (d.factorial : K)⁻¹ * (d.choose ab.1 : K) =
      (ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹ := by
    have hdf : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have ha : (ab.1.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr ab.1.factorial_ne_zero
    have hb : (ab.2.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr ab.2.factorial_ne_zero
    have hcast : (d.choose ab.1 : K) * ab.1.factorial * ab.2.factorial = d.factorial := by
      rw [show ab.2 = d - ab.1 by omega]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hd)
    have h1 : (d.choose ab.1 : K) =
        (d.factorial : K) * ((ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹) := by
      rw [← hcast]
      calc (d.choose ab.1 : K) = (d.choose ab.1 : K) * (ab.1.factorial * (ab.1.factorial : K)⁻¹) *
            (ab.2.factorial * (ab.2.factorial : K)⁻¹) := by
            rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]
        _ = _ := by ring
    rw [h1, inv_mul_cancel_left₀ hdf]
  simp only [Matrix.smul_apply, nsmul_eq_mul, Matrix.mul_apply]
  rw [← mul_assoc, hchoose, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right inverse identity `logExpMat N m * logExpMat (-N) m = 1` when $N^m = 0$. -/
theorem logExpMat_mul_neg [CharZero K] {n m : ℕ} {N : Matrix (Fin n) (Fin n) K} (hN : N ^ m = 0) :
    logExpMat N m * logExpMat (-N) m = 1 := by
  have hneg : (-N) ^ m = 0 := neg_pow_eq_zero_of_pow_eq_zero hN
  have hcomm : Commute N (-N) := by simp [Commute, SemiconjBy]
  rw [logExpMat_mul_of_commute hcomm hN hneg, add_neg_cancel,
    logExpMat_eq_of_pow_eq_zero (by simpa using commute_add_pow_eq_zero hcomm hN hneg) (pow_one 0),
    logExpMat_zero_matrix]
/-- Left inverse identity `logExpMat (-N) m * logExpMat N m = 1` when $N^m = 0$. -/
theorem neg_mul_logExpMat [CharZero K] {n m : ℕ} {N : Matrix (Fin n) (Fin n) K} (hN : N ^ m = 0) :
    logExpMat (-N) m * logExpMat N m = 1 := by
  simpa using logExpMat_mul_neg (neg_pow_eq_zero_of_pow_eq_zero hN)
/-- `logExpMat N m` bundled as a matrix unit with explicit inverse `logExpMat (-N) m`. -/
noncomputable def logExpMatUnit [CharZero K] {n m : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (hN : N ^ m = 0) : (Matrix (Fin n) (Fin n) (K⟦X⟧)[X])ˣ :=
  ⟨logExpMat N m, logExpMat (-N) m, logExpMat_mul_neg hN, neg_mul_logExpMat hN⟩

private lemma coeff_matLogEulerDeriv_logExpMat [CharZero K] {n m : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ m = 0) (i k : Fin n) (d : ℕ) :
    (matLogEulerDeriv (logExpMat N m) i k).coeff d =
      PowerSeries.C ((d.factorial : K)⁻¹ * (N ^ (d + 1)) i k) := by
  rw [matLogEulerDeriv_apply, coeff_logEulerDeriv, coeff_logExpMat_of_pow_eq_zero hN,
    coeff_logExpMat_of_pow_eq_zero hN, psEulerDeriv_C, zero_add,
    show ((d : K⟦X⟧) + 1) = PowerSeries.C ((d + 1 : ℕ) : K) by simp, ← map_mul]
  congr 1; set x : K := (N ^ (d + 1)) i k
  have hne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  calc ((d.factorial : K)⁻¹ * ((d + 1 : ℕ) : K)⁻¹ * x) * ((d + 1 : ℕ) : K)
      = (d.factorial : K)⁻¹ * x * (((d + 1 : ℕ) : K)⁻¹ * ((d + 1 : ℕ) : K)) := by ring
    _ = (d.factorial : K)⁻¹ * x := by rw [inv_mul_cancel₀ hne, mul_one]

/-- Left differential equation $\delta(X^N) = N X^N$ for a nilpotent constant matrix $N$. -/
theorem matLogEulerDeriv_logExpMat_eq_left [CharZero K] {n m : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : N ^ m = 0) :
    matLogEulerDeriv (logExpMat N m) = N.map (Polynomial.C ∘ PowerSeries.C) * logExpMat N m :=
  Matrix.ext fun i k ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ by
    rw [coeff_matLogEulerDeriv_logExpMat hN, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    simp only [Matrix.map_apply, Function.comp_apply, Polynomial.coeff_C_mul,
      coeff_logExpMat_of_pow_eq_zero hN, ← map_mul, ← map_sum, pow_succ', Matrix.mul_apply,
      Finset.mul_sum]
    exact congrArg PowerSeries.C (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Right differential equation $\delta(X^N) = X^N N$ for a nilpotent constant matrix $N$. -/
theorem matLogEulerDeriv_logExpMat_eq_right [CharZero K] {n m : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : N ^ m = 0) :
    matLogEulerDeriv (logExpMat N m) = logExpMat N m * N.map (Polynomial.C ∘ PowerSeries.C) :=
  Matrix.ext fun i k ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ by
    rw [coeff_matLogEulerDeriv_logExpMat hN, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    have hsum : (∑ x : Fin n, (logExpMat N m i x * Polynomial.C (PowerSeries.C (N x k))).coeff d) =
        PowerSeries.C (∑ x : Fin n, (d.factorial : K)⁻¹ * (N ^ d) i x * N x k) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [mul_comm, Polynomial.coeff_C_mul, coeff_logExpMat_of_pow_eq_zero hN, ← map_mul]
        exact congrArg PowerSeries.C (by ring)
    simp only [Matrix.map_apply, Function.comp_apply]
    rw [hsum, pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact congrArg PowerSeries.C (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Equivalence between $Y X^N$ solving $\delta X = A X$ and $Y$ solving $\delta Y = A Y - Y N$. -/
theorem matLogEulerDeriv_mul_logExpMat_eq_iff [CharZero K] {n m : ℕ}
    (A Y : Matrix (Fin n) (Fin n) K⟦X⟧) {N : Matrix (Fin n) (Fin n) K} (hN : N ^ m = 0) :
    matLogEulerDeriv (Y.map Polynomial.C * logExpMat N m) =
      A.map Polynomial.C * (Y.map Polynomial.C * logExpMat N m) ↔
      matEulerDeriv Y = A * Y - Y * N.map PowerSeries.C := by
  have hN_map : N.map (Polynomial.C ∘ PowerSeries.C) =
      (N.map PowerSeries.C).map Polynomial.C := Matrix.ext fun _ _ ↦ rfl
  rw [matLogEulerDeriv_mul, matLogEulerDeriv_map_C, matLogEulerDeriv_logExpMat_eq_left hN,
    hN_map, ← mul_assoc, map_ringHom_mul Polynomial.C, ← add_mul,
    map_ringHom_add Polynomial.C, ← mul_assoc, map_ringHom_mul Polynomial.C]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_add_cancel]⟩
  have hmul := congrArg (· * logExpMat (-N) m) h
  simp only [mul_assoc, logExpMat_mul_neg hN, mul_one] at hmul
  exact eq_sub_of_add_eq <|
    Matrix.ext fun i j ↦ Polynomial.C_injective (congr_fun (congr_fun hmul i) j)

/-- When `(matEvalZero A) ^ n = 0`, `uniformPart A` satisfies $\delta Y_A = A Y_A - Y_A A(0)$. -/
theorem matEulerDeriv_uniformPart [CharZero K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K⟦X⟧}
    (hA : (matEvalZero A) ^ n = 0) :
    matEulerDeriv (uniformPart A) =
      A * uniformPart A - uniformPart A * (matEvalZero A).map PowerSeries.C := by
  refine matrix_powerSeries_ext fun k ↦ ?_
  cases k with
  | zero => simp [matCoeff_zero]
  | succ d =>
    have hne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hinv := sub_mul_resolventEnd hne (adMat (matEvalZero A)) (n + n)
    rw [adMat_pow_eq_zero hA, smul_zero, sub_zero] at hinv
    rw [matCoeff_matEulerDeriv, matCoeff_sub, matCoeff_succ_mul, matCoeff_mul_map_C]
    simp_rw [matCoeff_uniformPart]
    set S := ∑ j : Fin (d + 1), matCoeff ((j : ℕ) + 1) A * uniformPartCoeff A (d - (j : ℕ))
    have hstep : (((d + 1 : ℕ) : K) • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) -
        adMat (matEvalZero A)) (uniformPartCoeff A (d + 1)) = S := by
      rw [uniformPartCoeff]; exact DFunLike.congr_fun hinv S
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, adMat_apply] at hstep
    rw [eq_add_of_sub_eq' hstep]; abel

/-- Uniqueness of the uniform part: any $Y$ with $Y(0) = I_n$ and $\delta Y = A Y - Y A(0)$
(where $A(0)^n = 0$) equals `uniformPart A`. -/
theorem eq_uniformPart_of_matEulerDeriv [CharZero K] {n : ℕ} {A Y : Matrix (Fin n) (Fin n) K⟦X⟧}
    (hA : (matEvalZero A) ^ n = 0) (hY0 : matEvalZero Y = 1)
    (hY : matEulerDeriv Y = A * Y - Y * (matEvalZero A).map PowerSeries.C) : Y = uniformPart A := by
  refine matrix_powerSeries_ext fun k ↦ ?_
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [matCoeff_zero, hY0, matCoeff_zero, matEvalZero_uniformPart]
    | succ d =>
      have hne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hlinv := resolventEnd_mul_sub hne (adMat (matEvalZero A)) (n + n)
      rw [adMat_pow_eq_zero hA, smul_zero, sub_zero] at hlinv
      have hk := congrArg (matCoeff (d + 1)) hY
      rw [matCoeff_matEulerDeriv, matCoeff_sub, matCoeff_succ_mul, matCoeff_mul_map_C] at hk
      set S := ∑ j : Fin (d + 1), matCoeff ((j : ℕ) + 1) A * matCoeff (d - (j : ℕ)) Y
      have hlin : (((d + 1 : ℕ) : K) • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) -
          adMat (matEvalZero A)) (matCoeff (d + 1) Y) =
          ∑ j : Fin (d + 1), matCoeff ((j : ℕ) + 1) A * uniformPartCoeff A (d - (j : ℕ)) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, adMat_apply, hk]
        rw [show (matEvalZero A * matCoeff (d + 1) Y + S) - matCoeff (d + 1) Y * matEvalZero A -
            (matEvalZero A * matCoeff (d + 1) Y - matCoeff (d + 1) Y * matEvalZero A) = S by abel]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [ih (d - (j : ℕ)) (by omega), matCoeff_uniformPart]
      rw [matCoeff_uniformPart, uniformPartCoeff, ← hlin]
      exact (DFunLike.congr_fun hlinv (matCoeff (d + 1) Y)).symm

/-- Existence and uniqueness of the uniform part $Y_A$ of $\delta X = A X$ when $A(0)^n = 0$. -/
theorem existsUnique_uniformPart [CharZero K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K⟦X⟧}
    (hA : (matEvalZero A) ^ n = 0) :
    ∃! Y : Matrix (Fin n) (Fin n) K⟦X⟧,
      matEvalZero Y = 1 ∧ matEulerDeriv Y = A * Y - Y * (matEvalZero A).map PowerSeries.C :=
  ⟨uniformPart A, ⟨matEvalZero_uniformPart A, matEulerDeriv_uniformPart hA⟩,
    fun _ ⟨hY0, hY⟩ ↦ eq_uniformPart_of_matEulerDeriv hA hY0 hY⟩
/-- Fundamental-matrix equation $\delta(Y_A X^{A(0)}) = A (Y_A X^{A(0)})$ when $A(0)^n = 0$. -/
theorem matLogEulerDeriv_uniformPart_mul_logExpMat [CharZero K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K⟦X⟧} (hA : (matEvalZero A) ^ n = 0) :
    matLogEulerDeriv ((uniformPart A).map Polynomial.C * logExpMat (matEvalZero A) n) =
      A.map Polynomial.C * ((uniformPart A).map Polynomial.C * logExpMat (matEvalZero A) n) :=
  (matLogEulerDeriv_mul_logExpMat_eq_iff A (uniformPart A) hA).mpr (matEulerDeriv_uniformPart hA)

/-- The $n$ columns of $Y_A X^{A(0)}$ are linearly independent over $K$. -/
theorem linearIndependent_cols_uniformPart_mul_logExpMat [CharZero K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K⟦X⟧} (hA : (matEvalZero A) ^ n = 0) :
    LinearIndependent K fun j : Fin n ↦ fun i : Fin n ↦
      ((uniformPart A).map Polynomial.C * logExpMat (matEvalZero A) n) i j := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let Φ := (uniformPart A).map Polynomial.C * logExpMat (matEvalZero A) n
  have hYinv : (uniformPart A)⁻¹.map Polynomial.C * (uniformPart A).map Polynomial.C = 1 := by
    rw [map_ringHom_mul Polynomial.C, Matrix.nonsing_inv_mul _ (isUnit_det_uniformPart A),
      map_ringHom_one Polynomial.C]
  let Φinv := logExpMat (-matEvalZero A) n * (uniformPart A)⁻¹.map Polynomial.C
  have hleft : Φinv * Φ = 1 := by
    change logExpMat (-matEvalZero A) n * (uniformPart A)⁻¹.map Polynomial.C *
      ((uniformPart A).map Polynomial.C * logExpMat (matEvalZero A) n) = 1
    rw [← mul_assoc, mul_assoc (logExpMat (-matEvalZero A) n), hYinv, mul_one, neg_mul_logExpMat hA]
  let v : Fin n → (K⟦X⟧)[X] := fun j ↦ Polynomial.C (PowerSeries.C (c j))
  have hmul : Φ *ᵥ v = 0 := funext fun i ↦ by
    have hi : (∑ x : Fin n, c x • Φ i x) = 0 := by
      simpa only [Φ, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congr_fun hc i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hi]
    refine Finset.sum_congr rfl fun x _ ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun d ↦ ?_
    rw [mul_comm (Φ i x), Polynomial.coeff_C_mul, AddMonoidAlgebra.coeff_smul_apply,
      PowerSeries.smul_eq_C_mul]
  intro j
  have hv0 : v = 0 := by
    rw [← Matrix.one_mulVec v, ← hleft, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact PowerSeries.C_injective (Polynomial.C_injective (by simpa [v] using congr_fun hv0 j))

private lemma vecEulerDeriv_col_zero_uniformPart_eulerCompanion [CharZero K] {n : ℕ} [NeZero n]
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    (psEulerDeriv K) ∘ (fun i : Fin n ↦ uniformPart (eulerCompanion a) i 0) =
      eulerCompanion a *ᵥ (fun i : Fin n ↦ uniformPart (eulerCompanion a) i 0) := by
  have hY := matEulerDeriv_uniformPart (matEvalZero_eulerCompanion_pow_eq_zero ha)
  funext i; have hi := congr_fun (congr_fun hY i) 0
  have hJ0 : (uniformPart (eulerCompanion a) *
      (matEvalZero (eulerCompanion a)).map PowerSeries.C) i 0 = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _; rw [Matrix.map_apply, matEvalZero_eulerCompanion_of_isMomAtZero ha k 0]; simp
  rw [Matrix.sub_apply, hJ0, sub_zero] at hi
  simpa only [Function.comp_apply, matEulerDeriv_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply] using hi

/-- Initial-column entries of `uniformPart (eulerCompanion a)` are $\delta$-iterates of `(0, 0)`. -/
theorem iterate_psEulerDeriv_uniformPart_eulerCompanion_zero [CharZero K] {n : ℕ} [NeZero n]
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) (i : Fin n) :
    (psEulerDeriv K)^[(i : ℕ)] (uniformPart (eulerCompanion a) 0 0) =
      uniformPart (eulerCompanion a) i 0 :=
  (congr_fun (eq_jetVec_of_comp_eq_eulerCompanion_mulVec (psEulerDeriv K)
    (v := fun r : Fin n ↦ uniformPart (eulerCompanion a) r 0)
    (vecEulerDeriv_col_zero_uniformPart_eulerCompanion ha)) i).symm
/-- For a MOM operator `a` ($n > 0$), $f_0 = (Y_A)_{0, 0}$ solves `eulerDiffEval` of `a`. -/
theorem eulerDiffEval_uniformPart_eulerCompanion_zero [CharZero K] {n : ℕ} [NeZero n]
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    eulerDiffEval (psEulerDeriv K) a (uniformPart (eulerCompanion a) 0 0) = 0 :=
  eulerDiffEval_eq_zero_of_comp_eq_eulerCompanion_mulVec (psEulerDeriv K)
    (v := fun r : Fin n ↦ uniformPart (eulerCompanion a) r 0)
    (vecEulerDeriv_col_zero_uniformPart_eulerCompanion ha)

private lemma eq_zero_of_mom_solution_of_constantCoeff_eq_zero [CharZero K] {n : ℕ}
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) {h : K⟦X⟧}
    (hh : eulerDiffEval (psEulerDeriv K) a h = 0) (h0 : PowerSeries.constantCoeff h = 0) :
    h = 0 := by
  ext k; rw [map_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa using h0
    | succ d =>
      have hck := congrArg (PowerSeries.coeff (d + 1)) hh
      rw [map_zero, eulerDiffEval_def, map_add, coeff_iterate_psEulerDeriv, map_sum] at hck
      have hsum : (∑ j : Fin n, (a j * (psEulerDeriv K)^[(j : ℕ)] h).coeff (d + 1)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
          have := Finset.mem_antidiagonal.mp huv
          by_cases huv1 : uv.1 = 0
          · rw [huv1, PowerSeries.coeff_zero_eq_constantCoeff_apply, ha j, zero_mul]
          · rw [coeff_iterate_psEulerDeriv, ih uv.2 (by omega), mul_zero, mul_zero]
      rw [hsum, add_zero] at hck
      exact (mul_eq_zero.mp hck).resolve_left
        (pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)))

/-- Every formal power-series solution $g \in K⟦z⟧$ of a MOM operator ($n > 0$) is a scalar
multiple `constantCoeff g • uniformPart (eulerCompanion a) 0 0`. -/
theorem exists_eq_smul_of_mom_solution [CharZero K] {n : ℕ} [NeZero n] {a : Fin n → K⟦X⟧}
    (ha : IsMomAtZero a) {g : K⟦X⟧} (hg : eulerDiffEval (psEulerDeriv K) a g = 0) :
    g = PowerSeries.constantCoeff g • uniformPart (eulerCompanion a) 0 0 := by
  let f₀ := uniformPart (eulerCompanion a) 0 0
  have hdiff : eulerDiffEval (psEulerDeriv K) a (g - PowerSeries.constantCoeff g • f₀) = 0 := by
    rw [sub_eq_add_neg, eulerDiffEval_psEulerDeriv_add, ← neg_one_smul K (_ • f₀),
      eulerDiffEval_psEulerDeriv_smul, eulerDiffEval_psEulerDeriv_smul,
      eulerDiffEval_uniformPart_eulerCompanion_zero ha, hg]; simp
  have h0 : PowerSeries.constantCoeff (g - PowerSeries.constantCoeff g • f₀) = 0 := by
    simp [f₀, constantCoeff_uniformPart_eulerCompanion_zero]
  exact sub_eq_zero.mp (eq_zero_of_mom_solution_of_constantCoeff_eq_zero ha hdiff h0)

/-- The $n$ initial-row entries of $Y_A X^{A(0)}$ for a MOM companion matrix $A$ are $K$-linearly
independent logarithmic solutions in $(K⟦X⟧)[X]$. -/
theorem linearIndependent_firstRow_uniformPart_mul_logExpMat [CharZero K] {n : ℕ} [NeZero n]
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    LinearIndependent K fun j : Fin n ↦
      ((uniformPart (eulerCompanion a)).map Polynomial.C *
        logExpMat (matEvalZero (eulerCompanion a)) n) 0 j := by
  have hA := matEvalZero_eulerCompanion_pow_eq_zero ha
  let Φ := (uniformPart (eulerCompanion a)).map Polynomial.C *
    logExpMat (matEvalZero (eulerCompanion a)) n
  have hval : ∀ (j k : Fin n), PowerSeries.constantCoeff ((Φ 0 j).coeff (k : ℕ)) =
      if j = k then ((k : ℕ).factorial : K)⁻¹ else 0 := fun j k ↦ by
    simp only [Φ, Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, coeff_logExpMat_of_pow_eq_zero hA, map_sum, map_mul,
      PowerSeries.constantCoeff_C]
    have hY0 : ∀ r : Fin n, PowerSeries.constantCoeff (uniformPart (eulerCompanion a) 0 r) =
        if (0 : Fin n) = r then 1 else 0 := fun r ↦ by
      simpa [Matrix.one_apply] using
        congr_fun (congr_fun (matEvalZero_uniformPart (eulerCompanion a)) 0) r
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hY0 r, hr.symm]) (by simp), hY0 0]
    simp only [↓reduceIte, one_mul, matEvalZero_eulerCompanion_pow_apply ha (k : ℕ) 0 j,
      Fin.val_zero, zero_add, k.isLt, true_and]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hjk (Fin.ext h)]
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hk := congrArg (fun P : (K⟦X⟧)[X] ↦ PowerSeries.constantCoeff (P.coeff (k : ℕ))) hc
  simp only [Polynomial.coeff_zero, map_zero, Polynomial.finsetSum_coeff, map_sum] at hk
  have hterm : ∀ j : Fin n, PowerSeries.constantCoeff ((c j • Φ 0 j).coeff (k : ℕ)) =
      c j * (if j = k then ((k : ℕ).factorial : K)⁻¹ else 0) := fun j ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, PowerSeries.smul_eq_C_mul, map_mul,
      PowerSeries.constantCoeff_C, hval j k]
  change (∑ j : Fin n, PowerSeries.constantCoeff ((c j • Φ 0 j).coeff (k : ℕ))) = 0 at hk
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hterm j]; simp [hjk]) (by simp), hterm k] at hk
  simp only [↓reduceIte] at hk
  exact (mul_eq_zero.mp hk).resolve_right
    (inv_ne_zero (Nat.cast_ne_zero.mpr (k : ℕ).factorial_ne_zero))
end LogExpAndUniformPart

/-! ### 4. Algebraic core of Frobenius antecedent construction -/

section FrobeniusAntecedent
variable {K : Type*} [Field K]
/-- `matCartier p (uniformPart A)` has unit determinant since its value at $z = 0$ is $I_n$. -/
theorem isUnit_det_matCartier_uniformPart {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    IsUnit (matCartier p (uniformPart A)).det := isUnit_det_of_isUnit_matEvalZero (by simp)
/-- `matCartier p (uniformPart A)` is invertible in `Matrix (Fin n) (Fin n) K⟦X⟧`. -/
theorem isUnit_matCartier_uniformPart {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    IsUnit (matCartier p (uniformPart A)) := isUnit_of_matEvalZero_eq_one (by simp)
/-- `(matCartier p (uniformPart A)).map (expand p hp)` always has unit determinant. -/
theorem isUnit_det_map_expand_matCartier_uniformPart {n : ℕ} (p : ℕ) (hp : p ≠ 0)
    (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    IsUnit ((matCartier p (uniformPart A)).map (PowerSeries.expand p hp)).det :=
  isUnit_det_of_isUnit_matEvalZero (by simp)
/-- Base Frobenius matrix
$F = (\delta(\Lambda_p(Y_A)) + \frac{1}{p} \Lambda_p(Y_A) A(0)) \Lambda_p(Y_A)^{-1}$. -/
noncomputable def frobBaseMat {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    Matrix (Fin n) (Fin n) K⟦X⟧ :=
  (matEulerDeriv (matCartier p (uniformPart A)) +
    (p : K)⁻¹ • (matCartier p (uniformPart A) * (matEvalZero A).map PowerSeries.C)) *
    (matCartier p (uniformPart A))⁻¹
/-- Right-multiplying `frobBaseMat p A` by `matCartier p (uniformPart A)` recovers
$\delta(\Lambda_p(Y_A)) + \frac{1}{p}\Lambda_p(Y_A) A(0)$. -/
theorem frobBaseMat_mul_matCartier_uniformPart {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    frobBaseMat p A * matCartier p (uniformPart A) =
      matEulerDeriv (matCartier p (uniformPart A)) +
        (p : K)⁻¹ • (matCartier p (uniformPart A) * (matEvalZero A).map PowerSeries.C) := by
  rw [frobBaseMat, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_matCartier_uniformPart p A),
    mul_one]
attribute [local irreducible] frobBaseMat
/-- Equation $\delta(\Lambda_p(Y_A)) = F \Lambda_p(Y_A) - p^{-1}\Lambda_p(Y_A) A(0)$. -/
theorem matEulerDeriv_matCartier_uniformPart {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    matEulerDeriv (matCartier p (uniformPart A)) =
      frobBaseMat p A * matCartier p (uniformPart A) -
        (p : K)⁻¹ • (matCartier p (uniformPart A) * (matEvalZero A).map PowerSeries.C) :=
  eq_sub_of_add_eq (frobBaseMat_mul_matCartier_uniformPart p A).symm
/-- At $z = 0$, `frobBaseMat p A` evaluates to $\frac{1}{p} A(0)$. -/
theorem matEvalZero_frobBaseMat {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    matEvalZero (frobBaseMat p A) = (p : K)⁻¹ • matEvalZero A := by
  simpa using congrArg matEvalZero (frobBaseMat_mul_matCartier_uniformPart p A)
/-- Coefficient tuple $a_1$ of the Frobenius antecedent MOM operator $\mathcal{L}_1$. -/
noncomputable def frobAntecedentCoeff {n : ℕ} [NeZero n] (p : ℕ) (a : Fin n → K⟦X⟧) :
    Fin n → K⟦X⟧ :=
  fun j ↦ -(((p : K)⁻¹ ^ (n - 1 - (j : ℕ))) •
    frobBaseMat p (eulerCompanion a) ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ j)
/-- If `a` is MOM at zero, then `frobAntecedentCoeff p a` is also MOM at zero. -/
theorem isMomAtZero_frobAntecedentCoeff {n : ℕ} [NeZero n] (p : ℕ) {a : Fin n → K⟦X⟧}
    (ha : IsMomAtZero a) : IsMomAtZero (frobAntecedentCoeff p a) := fun j ↦ by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hm := congr_fun (congr_fun (matEvalZero_frobBaseMat p (eulerCompanion a)) last) j
  rw [matEvalZero_apply, Matrix.smul_apply, matEvalZero_eulerCompanion_of_isMomAtZero ha] at hm
  have hnot : ¬ ((last : ℕ) + 1 < n ∧ (j : ℕ) = (last : ℕ) + 1) := by
    dsimp [last]; have := NeZero.pos n; omega
  have h0 : PowerSeries.constantCoeff (frobBaseMat p (eulerCompanion a) last j) = 0 := by
    simpa [hnot] using hm
  simp [frobAntecedentCoeff, last, h0]
/-- Antecedent companion matrix has the same Jordan block at $z = 0$ as `eulerCompanion a`. -/
theorem matEvalZero_eulerCompanion_frobAntecedentCoeff {n : ℕ} [NeZero n] (p : ℕ)
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    matEvalZero (eulerCompanion (frobAntecedentCoeff p a)) = matEvalZero (eulerCompanion a) :=
  Matrix.ext fun i j ↦ by
    rw [matEvalZero_eulerCompanion_of_isMomAtZero (isMomAtZero_frobAntecedentCoeff p ha),
      matEvalZero_eulerCompanion_of_isMomAtZero ha]
private lemma powDiag_comm_matEvalZero {n : ℕ} {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) (c : K) :
    (powDiag c n).map PowerSeries.C * (c • (matEvalZero (eulerCompanion a)).map PowerSeries.C) =
      (matEvalZero (eulerCompanion a)).map PowerSeries.C * (powDiag c n).map PowerSeries.C := by
  rw [show c • (matEvalZero (eulerCompanion a)).map PowerSeries.C =
      (c • matEvalZero (eulerCompanion a)).map PowerSeries.C from
    Matrix.ext fun _ _ ↦ by simp [PowerSeries.smul_eq_C_mul]]
  rw [map_ringHom_mul PowerSeries.C, map_ringHom_mul PowerSeries.C,
    powDiag_mul_smul_matEvalZero_eulerCompanion ha c]
/-- Passage matrix $\widetilde{H}_1 = Y_A (\Lambda_p(Y_A)(z^p))^{-1} \mathrm{diag}(1, p, \dots)$. -/
noncomputable def frobPassageMat {n : ℕ} (p : ℕ) (hp : p ≠ 0)
    (A : Matrix (Fin n) (Fin n) K⟦X⟧) : Matrix (Fin n) (Fin n) K⟦X⟧ :=
  uniformPart A * ((matCartier p (uniformPart A)).map (PowerSeries.expand p hp))⁻¹ *
    (powDiag (p : K) n).map PowerSeries.C
/-- At $z = 0$, `frobPassageMat p hp A` evaluates to `powDiag (p : K) n`. -/
theorem matEvalZero_frobPassageMat {n : ℕ} (p : ℕ) (hp : p ≠ 0) (A : Matrix (Fin n) (Fin n) K⟦X⟧) :
    matEvalZero (frobPassageMat p hp A) = powDiag (p : K) n := by
  have hinv :
      matEvalZero (((matCartier p (uniformPart A)).map (PowerSeries.expand p hp))⁻¹) = 1 := by
    simpa using congrArg matEvalZero
      (Matrix.mul_nonsing_inv _ (isUnit_det_map_expand_matCartier_uniformPart p hp A))
  simp [frobPassageMat, hinv]
/-- Differential equation $\delta G_0 = p F(z^p) G_0 - G_0 A$ for
$G_0 = \Lambda_p(Y_A)(z^p) Y_A^{-1}$. -/
theorem matEulerDeriv_map_expand_matCartier_mul_inv [CharZero K] {n : ℕ} (p : ℕ) (hp : p ≠ 0)
    {A : Matrix (Fin n) (Fin n) K⟦X⟧} (hA : (matEvalZero A) ^ n = 0) :
    let G₀ := (matCartier p (uniformPart A)).map (PowerSeries.expand p hp) * (uniformPart A)⁻¹
    matEulerDeriv G₀ =
      (p : K) • ((frobBaseMat p A).map (PowerSeries.expand p hp) * G₀) - G₀ * A := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  let Y := uniformPart A; let M := matCartier p Y; let Mexp := M.map (PowerSeries.expand p hp)
  let G₀ := Mexp * Y⁻¹; let φ : K⟦X⟧ →+* K⟦X⟧ := (PowerSeries.expand p hp).toRingHom
  have hG0_mul : G₀ * Y = Mexp := by
    change Mexp * Y⁻¹ * Y = Mexp
    rw [mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_uniformPart A), mul_one]
  have hexp_eq : (p : K) • ((frobBaseMat p A).map (PowerSeries.expand p hp) * Mexp) =
      matEulerDeriv Mexp + Mexp * (matEvalZero A).map PowerSeries.C := by
    have hmap := congrArg (fun X : Matrix (Fin n) (Fin n) K⟦X⟧ ↦ (p : K) • X.map φ)
      (frobBaseMat_mul_matCartier_uniformPart p A)
    have hsmul : ∀ (c : K) (X : Matrix (Fin n) (Fin n) K⟦X⟧), (c • X).map φ = c • X.map φ :=
      fun _ _ ↦ Matrix.ext fun _ _ ↦ by simp [φ, PowerSeries.expand_C, PowerSeries.smul_eq_C_mul]
    have hC : ((matEvalZero A).map PowerSeries.C).map φ = (matEvalZero A).map PowerSeries.C :=
      Matrix.ext fun _ _ ↦ by simp [φ, PowerSeries.expand_C]
    rw [← map_ringHom_mul φ, ← map_ringHom_add φ, hsmul, ← map_ringHom_mul φ, hC,
      smul_add, smul_inv_smul₀ hp_ne] at hmap
    change (p : K) • ((frobBaseMat p A).map (PowerSeries.expand p hp) * Mexp) =
      (p : K) • (matEulerDeriv M).map (PowerSeries.expand p hp) +
        Mexp * (matEvalZero A).map PowerSeries.C at hmap
    rwa [← matEulerDeriv_map_expand] at hmap
  have hprod : (matEulerDeriv G₀ + G₀ * A) * Y =
      (p : K) • ((frobBaseMat p A).map (PowerSeries.expand p hp) * Mexp) := by
    have hd := congrArg matEulerDeriv hG0_mul
    rw [matEulerDeriv_mul, matEulerDeriv_uniformPart hA, mul_sub, ← mul_assoc G₀ A Y,
      ← mul_assoc G₀ Y, hG0_mul, ← add_sub_assoc] at hd
    rw [add_mul, hexp_eq, ← eq_add_of_sub_eq hd]
  have hmul_inv := congrArg (· * Y⁻¹) hprod
  rw [mul_assoc (matEulerDeriv G₀ + G₀ * A) Y Y⁻¹, smul_mul_assoc, mul_assoc _ Mexp Y⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart A), mul_one] at hmul_inv
  exact eq_sub_of_add_eq hmul_inv
private lemma frobBaseMat_superdiag [CharZero K] {n : ℕ} (p : ℕ) [Fact p.Prime]
    {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) {i : Fin n} (hi : (i : ℕ) + 1 < n) (j : Fin n) :
    frobBaseMat p (eulerCompanion a) i j =
      if (j : ℕ) = (i : ℕ) + 1 then PowerSeries.C (p : K)⁻¹ else 0 := by
  let A := eulerCompanion a; let Y := uniformPart A; let M := matCartier p Y
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hY : matEulerDeriv Y + Y * (matEvalZero A).map PowerSeries.C = A * Y := by
    rw [matEulerDeriv_uniformPart (matEvalZero_eulerCompanion_pow_eq_zero ha), sub_add_cancel]
  have hrow : ∀ k : Fin n, (frobBaseMat p A * M) i k = (p : K)⁻¹ • M ⟨(i : ℕ) + 1, hi⟩ k :=
    fun k ↦ by
      have hCart := congrArg (PowerSeries.cartier K p 0) (congr_fun (congr_fun hY i) k)
      rw [Matrix.add_apply, map_add, matEulerDeriv_apply, cartier_psEulerDeriv, ← matCartier_apply,
        ← matCartier_apply, matCartier_mul_map_C] at hCart
      have hArow : (A * Y) i k = Y ⟨(i : ℕ) + 1, hi⟩ k := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩
          (fun x _ hx ↦ by simp [A, eulerCompanion_apply, hi,
            show (x : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hx (Fin.ext h)]) (by simp)]
        simp [A, eulerCompanion_apply, hi]
      rw [hArow, ← matCartier_apply] at hCart; dsimp only [Y, M] at hCart ⊢
      rw [congr_fun (congr_fun (frobBaseMat_mul_matCartier_uniformPart p A) i) k,
        Matrix.add_apply, Matrix.smul_apply, matEulerDeriv_apply, ← hCart, smul_add,
        inv_smul_smul₀ hp_ne]
  let R : Matrix (Fin n) (Fin n) K⟦X⟧ :=
    Matrix.of fun r s ↦ if (s : ℕ) = (r : ℕ) + 1 then PowerSeries.C (p : K)⁻¹ else 0
  have hRM : ∀ k : Fin n, (R * M) i k = (p : K)⁻¹ • M ⟨(i : ℕ) + 1, hi⟩ k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩
      (fun x _ hx ↦ by simp [R, show (x : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hx (Fin.ext h)]) (by simp)]
    simp [R, PowerSeries.smul_eq_C_mul]
  have h1 : ((frobBaseMat p A - R) * M * M⁻¹) i j = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.sub_mul, Matrix.sub_apply, hrow k, hRM k, sub_self, zero_mul]
  rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_matCartier_uniformPart p A), mul_one] at h1
  exact sub_eq_zero.mp h1
/-- Exact conjugation $\mathrm{eulerCompanion}(a_1) = D_{p^{-1}} F D_p$. -/
theorem eulerCompanion_frobAntecedentCoeff_eq [CharZero K] {n : ℕ} [NeZero n] (p : ℕ)
    [Fact p.Prime] {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    eulerCompanion (frobAntecedentCoeff p a) =
      (powDiag (p : K)⁻¹ n).map PowerSeries.C * frobBaseMat p (eulerCompanion a) *
        (powDiag (p : K) n).map PowerSeries.C := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine Matrix.ext fun i j ↦ ?_
  rw [powDiag_map_C, powDiag_map_C, Matrix.mul_diagonal, Matrix.diagonal_mul, eulerCompanion_apply]
  by_cases hi : (i : ℕ) + 1 < n
  · simp only [hi, ↓reduceIte, frobBaseMat_superdiag p ha hi j]
    by_cases hj : (j : ℕ) = (i : ℕ) + 1
    · simp only [hj, ↓reduceIte, ← map_mul, ← pow_succ, ← mul_pow, inv_mul_cancel₀ hp_ne,
        one_pow, map_one]
    · simp [hj]
  · simp only [hi, ↓reduceIte]
    have hi_eq : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    subst hi_eq; dsimp only [frobAntecedentCoeff]; rw [neg_neg, PowerSeries.smul_eq_C_mul]
    have hpow : (p : K)⁻¹ ^ (n - 1) * (p : K) ^ (j : ℕ) = (p : K)⁻¹ ^ (n - 1 - (j : ℕ)) := by
      conv_lhs => rw [(Nat.sub_add_cancel (Nat.le_sub_one_of_lt j.isLt)).symm, pow_add]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hp_ne, one_pow, mul_one]
    rw [mul_comm (_ * _), ← mul_assoc, ← map_mul, mul_comm ((p : K) ^ (j : ℕ)), hpow]
/-- Part (a): If $f \in 1 + z K⟦z⟧$ solves `a`, $\Lambda_p(f)$ solves `frobAntecedentCoeff p a`. -/
theorem eulerDiffEval_frobAntecedentCoeff_cartier [CharZero K] {n : ℕ} [NeZero n] (p : ℕ)
    [Fact p.Prime] {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) {f : K⟦X⟧}
    (hf : eulerDiffEval (psEulerDeriv K) a f = 0) (hf0 : PowerSeries.constantCoeff f = 1) :
    eulerDiffEval (psEulerDeriv K) (frobAntecedentCoeff p a)
      (PowerSeries.cartier K p 0 f) = 0 := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [show f = uniformPart (eulerCompanion a) 0 0 by
    simpa [hf0] using exists_eq_smul_of_mom_solution ha hf]
  let A := eulerCompanion a; let Y := uniformPart A
  have hcol : ∀ i : Fin n, PowerSeries.cartier K p 0 (Y i 0) =
      ((p : K) ^ (i : ℕ)) • (psEulerDeriv K)^[(i : ℕ)] (PowerSeries.cartier K p 0 (Y 0 0)) :=
    fun i ↦ by
      dsimp only [Y, A]
      rw [← iterate_psEulerDeriv_uniformPart_eulerCompanion_zero ha i, cartier_iterate_psEulerDeriv]
  have hFY : vecEulerDeriv (fun i : Fin n ↦ matCartier p Y i 0) =
      frobBaseMat p A *ᵥ (fun i : Fin n ↦ matCartier p Y i 0) := funext fun i ↦ by
    have hi := congr_fun (congr_fun (matEulerDeriv_matCartier_uniformPart p A) i) 0
    have hJ0 : (matCartier p Y * (matEvalZero A).map PowerSeries.C) i 0 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.map_apply, matEvalZero_eulerCompanion_of_isMomAtZero ha k 0]; simp
    rw [Matrix.sub_apply, Matrix.smul_apply, hJ0, smul_zero, sub_zero] at hi
    simpa only [vecEulerDeriv_apply, matEulerDeriv_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] using hi
  refine (vecEulerDeriv_jetVec_eq_iff (NeZero.pos n) _ _).mp ?_
  have hDp_jet : (powDiag (p : K) n).map PowerSeries.C *ᵥ
      jetVec (psEulerDeriv K) n (PowerSeries.cartier K p 0 (Y 0 0)) =
      fun i : Fin n ↦ matCartier p Y i 0 := funext fun i ↦ by
    rw [powDiag_map_C, Matrix.mulVec_diagonal, jetVec_apply, matCartier_apply, hcol i,
      PowerSeries.smul_eq_C_mul]
  rw [eulerCompanion_frobAntecedentCoeff_eq p ha, ← Matrix.mulVec_mulVec, hDp_jet,
    ← Matrix.mulVec_mulVec, ← hFY]; funext i
  rw [powDiag_map_C, Matrix.mulVec_diagonal, vecEulerDeriv_apply, vecEulerDeriv_apply,
    jetVec_apply, matCartier_apply, hcol i, Derivation.map_smul, ← PowerSeries.smul_eq_C_mul,
    smul_smul, ← mul_pow, inv_mul_cancel₀ hp_ne, one_pow, one_smul]
/-- Part (b): The uniform part of $\delta X = A_1 X$ is $D_{p^{-1}} \Lambda_p(Y_A) D_p$. -/
theorem uniformPart_eulerCompanion_frobAntecedentCoeff [CharZero K] {n : ℕ} [NeZero n] (p : ℕ)
    [Fact p.Prime] {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    uniformPart (eulerCompanion (frobAntecedentCoeff p a)) =
      (powDiag (p : K)⁻¹ n).map PowerSeries.C * matCartier p (uniformPart (eulerCompanion a)) *
        (powDiag (p : K) n).map PowerSeries.C := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let A := eulerCompanion a
  let Dinv := (powDiag (p : K)⁻¹ n).map PowerSeries.C
  let Dp := (powDiag (p : K) n).map PowerSeries.C
  have hD_mul_inv : Dp * Dinv = 1 := by
    change (powDiag (p : K) n).map PowerSeries.C * (powDiag (p : K)⁻¹ n).map PowerSeries.C = 1
    rw [map_ringHom_mul PowerSeries.C, mul_powDiag_inv hp_ne, map_ringHom_one PowerSeries.C]
  have h0 : matEvalZero (Dinv * matCartier p (uniformPart A) * Dp) = 1 := by
    change matEvalZero ((powDiag (p : K)⁻¹ n).map PowerSeries.C *
      matCartier p (uniformPart A) * (powDiag (p : K) n).map PowerSeries.C) = 1
    rw [matEvalZero_mul, matEvalZero_mul, matEvalZero_map_C, matEvalZero_matCartier,
      matEvalZero_uniformPart, mul_one, matEvalZero_map_C, powDiag_inv_mul hp_ne]
  symm; refine eq_uniformPart_of_matEulerDeriv
    (matEvalZero_eulerCompanion_pow_eq_zero (isMomAtZero_frobAntecedentCoeff p ha)) h0 ?_
  have hJ : Dp * (matEvalZero A).map PowerSeries.C =
      (p : K)⁻¹ • ((matEvalZero A).map PowerSeries.C * Dp) := by
    have hcomm := powDiag_comm_matEvalZero ha (p : K)
    rw [mul_smul_comm] at hcomm; rw [← hcomm, inv_smul_smul₀ hp_ne]
  rw [matEulerDeriv_mul, matEulerDeriv_mul, matEulerDeriv_map_C (powDiag (p : K)⁻¹ n),
    matEulerDeriv_map_C (powDiag (p : K) n), zero_mul, zero_add, mul_zero, add_zero,
    matEulerDeriv_matCartier_uniformPart, mul_sub, sub_mul,
    matEvalZero_eulerCompanion_frobAntecedentCoeff p ha, eulerCompanion_frobAntecedentCoeff_eq p ha]
  change Dinv * (frobBaseMat p A * matCartier p (uniformPart A)) * Dp -
      Dinv * ((p : K)⁻¹ • (matCartier p (uniformPart A) * (matEvalZero A).map PowerSeries.C)) * Dp =
    Dinv * frobBaseMat p A * Dp * (Dinv * matCartier p (uniformPart A) * Dp) -
      Dinv * matCartier p (uniformPart A) * Dp * (matEvalZero A).map PowerSeries.C
  congr 1
  · symm
    calc Dinv * frobBaseMat p A * Dp * (Dinv * matCartier p (uniformPart A) * Dp)
        = Dinv * frobBaseMat p A * ((Dp * Dinv) * matCartier p (uniformPart A)) * Dp := by
          simp only [mul_assoc]
      _ = Dinv * (frobBaseMat p A * matCartier p (uniformPart A)) * Dp := by
          rw [hD_mul_inv, one_mul, mul_assoc Dinv]
  · calc Dinv * ((p : K)⁻¹ • (matCartier p (uniformPart A) *
          (matEvalZero A).map PowerSeries.C)) * Dp
        = Dinv * matCartier p (uniformPart A) *
            ((p : K)⁻¹ • ((matEvalZero A).map PowerSeries.C * Dp)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = Dinv * matCartier p (uniformPart A) * Dp * (matEvalZero A).map PowerSeries.C := by
          rw [← hJ]; simp only [mul_assoc]

/-- Part (b) in logarithmic fundamental-matrix form: $D_{p^{-1}} \Lambda_p(Y_A) D_p X^{A(0)}$
solves $\delta X = A_1 X$. -/
theorem matLogEulerDeriv_frobAntecedent_fundamental [CharZero K] {n : ℕ} [NeZero n] (p : ℕ)
    [Fact p.Prime] {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    let Y₁ := (powDiag (p : K)⁻¹ n).map PowerSeries.C *
      matCartier p (uniformPart (eulerCompanion a)) * (powDiag (p : K) n).map PowerSeries.C
    matLogEulerDeriv (Y₁.map Polynomial.C * logExpMat (matEvalZero (eulerCompanion a)) n) =
      (eulerCompanion (frobAntecedentCoeff p a)).map Polynomial.C *
        (Y₁.map Polynomial.C * logExpMat (matEvalZero (eulerCompanion a)) n) := by
  simpa only [← uniformPart_eulerCompanion_frobAntecedentCoeff p ha,
    ← matEvalZero_eulerCompanion_frobAntecedentCoeff p ha] using
    matLogEulerDeriv_uniformPart_mul_logExpMat
      (matEvalZero_eulerCompanion_pow_eq_zero (isMomAtZero_frobAntecedentCoeff p ha))

/-- `frobPassageMat p hp A` is invertible whenever `p` is nonzero in characteristic zero. -/
theorem isUnit_frobPassageMat [CharZero K] {n : ℕ} (p : ℕ) (hp : p ≠ 0)
    (A : Matrix (Fin n) (Fin n) K⟦X⟧) : IsUnit (frobPassageMat p hp A) := by
  refine isUnit_of_isUnit_matEvalZero ?_; rw [matEvalZero_frobPassageMat]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_powDiag (Nat.cast_ne_zero.mpr hp) n)

/-- Part (d): $\widetilde{H}_1 = Y_A (\Lambda_p(Y_A)(z^p))^{-1} D_p$ satisfies
$\delta(\widetilde{H}_1) = A \widetilde{H}_1 - p \widetilde{H}_1 A_1(z^p)$. -/
theorem matEulerDeriv_frobPassageMat [CharZero K] {n : ℕ} [NeZero n] (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 0) {a : Fin n → K⟦X⟧} (ha : IsMomAtZero a) :
    matEulerDeriv (frobPassageMat p hp (eulerCompanion a)) =
      eulerCompanion a * frobPassageMat p hp (eulerCompanion a) -
        (p : K) • (frobPassageMat p hp (eulerCompanion a) *
          (eulerCompanion (frobAntecedentCoeff p a)).map (PowerSeries.expand p hp)) := by
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  set A := eulerCompanion a; set A₁ := eulerCompanion (frobAntecedentCoeff p a)
  set Y := uniformPart A; set Mexp := (matCartier p Y).map (PowerSeries.expand p hp)
  set G₀ := Mexp * Y⁻¹; set H₀ := Y * Mexp⁻¹
  set Dp := (powDiag (p : K) n).map PowerSeries.C
  set Fexp := (frobBaseMat p A).map (PowerSeries.expand p hp)
  let φ : K⟦X⟧ →+* K⟦X⟧ := (PowerSeries.expand p hp).toRingHom
  have hHG : H₀ * G₀ = 1 := by
    rw [show H₀ * G₀ = Y * (Mexp⁻¹ * Mexp) * Y⁻¹ by simp only [H₀, G₀, mul_assoc],
      Matrix.nonsing_inv_mul _ (isUnit_det_map_expand_matCartier_uniformPart p hp A), mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart A)]
  have hGH : G₀ * H₀ = 1 := by
    rw [show G₀ * H₀ = Mexp * (Y⁻¹ * Y) * Mexp⁻¹ by simp only [H₀, G₀, mul_assoc],
      Matrix.nonsing_inv_mul _ (isUnit_det_uniformPart A), mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_det_map_expand_matCartier_uniformPart p hp A)]
  have hG0_deriv : matEulerDeriv G₀ = (p : K) • (Fexp * G₀) - G₀ * A :=
    matEulerDeriv_map_expand_matCartier_mul_inv p hp (matEvalZero_eulerCompanion_pow_eq_zero ha)
  have hdH0 : matEulerDeriv H₀ = A * H₀ - (p : K) • (H₀ * Fexp) := by
    have hd1 : matEulerDeriv (H₀ * G₀) = 0 := by rw [hHG, matEulerDeriv_one]
    rw [matEulerDeriv_mul, hG0_deriv] at hd1
    have hd2 := congrArg (· * H₀) (eq_neg_of_add_eq_zero_left hd1)
    rw [mul_assoc (matEulerDeriv H₀), hGH, mul_one, neg_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, ← mul_assoc H₀ Fexp G₀, mul_assoc (H₀ * Fexp) G₀ H₀, hGH, mul_one,
      ← mul_assoc H₀ G₀ A, hHG, one_mul, neg_sub] at hd2
    exact hd2
  have hFA1 : Fexp * Dp = Dp * A₁.map (PowerSeries.expand p hp) := by
    have hD : Dp * (powDiag (p : K)⁻¹ n).map PowerSeries.C = 1 := by
      rw [map_ringHom_mul PowerSeries.C, mul_powDiag_inv hp_ne, map_ringHom_one PowerSeries.C]
    have h1 : Dp * A₁ = frobBaseMat p A * Dp := by
      rw [show A₁ = _ from eulerCompanion_frobAntecedentCoeff_eq p ha, ← mul_assoc, ← mul_assoc,
        hD, one_mul]
    have h2 := congrArg (fun X : Matrix (Fin n) (Fin n) K⟦X⟧ ↦ X.map φ) h1
    have hDp : Dp.map φ = Dp := Matrix.ext fun _ _ ↦ by simp [Dp, φ, PowerSeries.expand_C]
    rw [← map_ringHom_mul φ, ← map_ringHom_mul φ, hDp] at h2; exact h2.symm
  change matEulerDeriv (H₀ * Dp) = A * (H₀ * Dp) -
    (p : K) • ((H₀ * Dp) * A₁.map (PowerSeries.expand p hp))
  rw [matEulerDeriv_mul, matEulerDeriv_map_C (powDiag (p : K) n), mul_zero, add_zero, hdH0, sub_mul,
    smul_mul_assoc, mul_assoc H₀, hFA1]; simp only [mul_assoc]
end FrobeniusAntecedent

/-! ### 5. Iterated matrix minor congruences over commutative rings -/

section MinorCongruences
variable {R : Type*} [CommRing R]

/-- Ordered product $\prod_{l=1}^{m-1} [R_l \cdot \mathrm{diag}(1, c, \dots, c^{n-1})]$ over
`List.Ico 1 m`. -/
noncomputable def minorProdMat {n : ℕ} (c : R) (rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧)
    (m : ℕ) : Matrix (Fin n) (Fin n) R⟦X⟧ :=
  ((List.Ico 1 m).map fun l ↦ rMat l * (powDiag c n).map PowerSeries.C).prod
/-- `minorProdMat c rMat m = 1` whenever `m ≤ 1`. -/
theorem minorProdMat_le_one {n : ℕ} (c : R) (rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧)
    {m : ℕ} (hm : m ≤ 1) : minorProdMat c rMat m = 1 := by
  rw [minorProdMat, List.Ico.eq_nil_of_le hm, List.map_nil, List.prod_nil]
/-- Recursive step for `minorProdMat` when `1 ≤ m`. -/
theorem minorProdMat_succ {n : ℕ} (c : R) (rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧)
    {m : ℕ} (hm : 1 ≤ m) :
    minorProdMat c rMat (m + 1) =
      minorProdMat c rMat m * (rMat m * (powDiag c n).map PowerSeries.C) := by
  have hIco : List.Ico 1 (m + 1) = List.Ico 1 m ++ [m] := by
    rw [← List.Ico.append_consecutive hm (Nat.le_succ m), List.Ico.eq_cons (Nat.lt_succ_self m),
      List.Ico.eq_nil_of_le le_rfl]
  rw [minorProdMat, hIco, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, ← minorProdMat]

/-- Part (i), evaluation at $z = 0$: if `matEvalZero (rMat l) = 1` for $1 \le l < m$, then
`minorProdMat c rMat m 0 0` has constant coefficient $1$. -/
theorem constantCoeff_minorProdMat_zero_zero {n : ℕ} [NeZero n] (c : R)
    {rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧} {m : ℕ}
    (h0 : ∀ l, 1 ≤ l → l < m → matEvalZero (rMat l) = 1) :
    PowerSeries.constantCoeff (minorProdMat c rMat m 0 0) = 1 := by
  induction m with
  | zero => simp [minorProdMat_le_one c rMat (Nat.zero_le 1)]
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [minorProdMat_le_one c rMat le_rfl]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have h00 := congr_fun (congr_fun (show matEvalZero (minorProdMat c rMat (m + 1)) =
          matEvalZero (minorProdMat c rMat m) * powDiag c n by
        rw [minorProdMat_succ c rMat hm1, matEvalZero_mul, matEvalZero_mul,
          h0 m hm1 (Nat.lt_succ_self m), matEvalZero_map_C, one_mul]) 0) 0
      rw [powDiag, Matrix.mul_diagonal, Fin.val_zero, pow_zero, mul_one, matEvalZero_apply,
        matEvalZero_apply] at h00
      rw [h00, ih fun l hl1 hlm ↦ h0 l hl1 (Nat.lt_succ_of_lt hlm)]

/-- Part (i), membership in $R⟦z^p⟧$: entries of `minorProdMat c rMat m` lie in
`Set.range (PowerSeries.expand p hp)`. -/
theorem minorProdMat_entry_mem_range_expand {n : ℕ} (c : R) (p : ℕ) (hp : p ≠ 0)
    {rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧} {m : ℕ}
    (hexp : ∀ l, 1 ≤ l → l < m → ∀ i j : Fin n,
      rMat l i j ∈ Set.range (PowerSeries.expand p hp))
    (μ ν : Fin n) : minorProdMat c rMat m μ ν ∈ Set.range (PowerSeries.expand p hp) := by
  let S : Subring R⟦X⟧ := (PowerSeries.expand p hp).toRingHom.range
  have hmul_S : ∀ A B : Matrix (Fin n) (Fin n) R⟦X⟧,
      (∀ i j, A i j ∈ S) → (∀ i j, B i j ∈ S) → ∀ i j, (A * B) i j ∈ S := fun A B hA hB i j ↦ by
    rw [Matrix.mul_apply]; exact S.sum_mem fun k _ ↦ S.mul_mem (hA i k) (hB k j)
  have hone_S : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) R⟦X⟧) i j ∈ S := fun i j ↦ by
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq]; exact S.one_mem
    · rw [Matrix.one_apply_ne h]; exact S.zero_mem
  have hC_S : ∀ i j : Fin n, ((powDiag c n).map PowerSeries.C) i j ∈ S :=
    fun i j ↦ ⟨PowerSeries.C (powDiag c n i j), PowerSeries.expand_C p hp _⟩
  change minorProdMat c rMat m μ ν ∈ S; revert μ ν; induction m with
  | zero => rw [minorProdMat_le_one c rMat (Nat.zero_le 1)]; exact hone_S
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [minorProdMat_le_one c rMat le_rfl]; exact hone_S
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm; rw [minorProdMat_succ c rMat hm1]
      exact hmul_S _ _ (ih fun l hl1 hlm ↦ hexp l hl1 (Nat.lt_succ_of_lt hlm))
        (hmul_S _ _ (hexp m hm1 (Nat.lt_succ_self m)) hC_S)
/-- Part (i), unit property in $R⟦z^p⟧$: `minorProdMat c rMat m 0 0` has an inverse in
`Set.range (PowerSeries.expand p hp)`. -/
theorem exists_inv_minorProdMat_zero_zero_mem_range_expand {n : ℕ} [NeZero n] (c : R)
    (p : ℕ) (hp : p ≠ 0) {rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧} {m : ℕ}
    (h0 : ∀ l, 1 ≤ l → l < m → matEvalZero (rMat l) = 1)
    (hexp : ∀ l, 1 ≤ l → l < m → ∀ i j : Fin n,
      rMat l i j ∈ Set.range (PowerSeries.expand p hp)) :
    ∃ u : R⟦X⟧ˣ, (u : R⟦X⟧) = minorProdMat c rMat m 0 0 ∧
      (↑u⁻¹ : R⟦X⟧) ∈ Set.range (PowerSeries.expand p hp) := by
  obtain ⟨g, hg⟩ := minorProdMat_entry_mem_range_expand c p hp hexp 0 0
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    have hc0 := constantCoeff_minorProdMat_zero_zero c h0
    rwa [← hg, PowerSeries.constantCoeff_expand] at hc0
  obtain ⟨u₀, rfl⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hg0 ▸ isUnit_one)
  refine ⟨Units.map (PowerSeries.expand p hp).toRingHom.toMonoidHom u₀, hg, ⟨↑u₀⁻¹, ?_⟩⟩
  rw [← map_inv (Units.map (PowerSeries.expand p hp).toRingHom.toMonoidHom) u₀]; rfl
/-- Part (ii), general scalar form: for $m \ge 2$ and $\mu, \nu > 0$, $(C c)^{m - 1}$ divides
$S_{\mu, 0} S_{0, \nu} - S_{0, 0} S_{\mu, \nu}$. -/
theorem pow_dvd_minorProdMat_minor {n : ℕ} [NeZero n] (c : R)
    {rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧} {m : ℕ} (hm : 2 ≤ m)
    (h0 : ∀ l, 1 ≤ l → l < m → matEvalZero (rMat l) = 1)
    {μ ν : Fin n} (hμ : 0 < (μ : ℕ)) (hν : 0 < (ν : ℕ)) :
    PowerSeries.C c ^ (m - 1) ∣
      (minorProdMat c rMat m μ 0 * minorProdMat c rMat m 0 ν -
        minorProdMat c rMat m 0 0 * minorProdMat c rMat m μ ν) := by
  have hcol_dvd : ∀ (l : ℕ) (i j : Fin n), 0 < (j : ℕ) →
      PowerSeries.C c ∣ (rMat l * (powDiag c n).map PowerSeries.C) i j := fun l i j hj ↦ by
    rw [powDiag_map_C, Matrix.mul_diagonal]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; rw [hk, pow_succ', map_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  suffices key : ∀ (d : ℕ), (∀ l, 1 ≤ l → l < 2 + d → matEvalZero (rMat l) = 1) →
      ∀ {μ' ν' : Fin n}, 0 < (μ' : ℕ) → 0 < (ν' : ℕ) →
        PowerSeries.C c ^ (d + 1) ∣
          (minorProdMat c rMat (2 + d) μ' 0 * minorProdMat c rMat (2 + d) 0 ν' -
            minorProdMat c rMat (2 + d) 0 0 * minorProdMat c rMat (2 + d) μ' ν') by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 2 + d - 1 = d + 1 by omega]; exact key d h0 hμ hν
  intro d; induction d with
  | zero =>
    intro _ μ' ν' _ hν'
    have hS2 : minorProdMat c rMat 2 = rMat 1 * (powDiag c n).map PowerSeries.C := by
      rw [minorProdMat_succ c rMat le_rfl, minorProdMat_le_one c rMat le_rfl, one_mul]
    rw [pow_one, Nat.add_zero, hS2]
    exact dvd_sub (dvd_mul_of_dvd_right (hcol_dvd 1 0 ν' hν') _)
      (dvd_mul_of_dvd_right (hcol_dvd 1 μ' ν' hν') _)
  | succ d ih =>
    intro h0' μ' ν' hμ' hν'
    have hprev0 : ∀ l, 1 ≤ l → l < 2 + d → matEvalZero (rMat l) = 1 :=
      fun l hl1 hld ↦ h0' l hl1 (Nat.lt_succ_of_lt hld)
    let S := minorProdMat c rMat (2 + d); let M := rMat (2 + d) * (powDiag c n).map PowerSeries.C
    have hS00_unit : IsUnit (S 0 0) := PowerSeries.isUnit_iff_constantCoeff.mpr
      (constantCoeff_minorProdMat_zero_zero c hprev0 ▸ isUnit_one)
    have hminor_S : ∀ α β : Fin n, PowerSeries.C c ^ (d + 1) ∣ (S μ' α * S 0 β - S 0 α * S μ' β) :=
      fun α β ↦ by
        by_cases hα : (α : ℕ) = 0
        · obtain rfl : α = 0 := Fin.ext hα
          by_cases hβ : (β : ℕ) = 0
          · obtain rfl : β = 0 := Fin.ext hβ; rw [mul_comm (S 0 0), sub_self]; exact dvd_zero _
          · exact ih hprev0 hμ' (Nat.pos_of_ne_zero hβ)
        · by_cases hβ : (β : ℕ) = 0
          · obtain rfl : β = 0 := Fin.ext hβ
            rw [show S μ' α * S 0 0 - S 0 α * S μ' 0 = -(S μ' 0 * S 0 α - S 0 0 * S μ' α) by ring]
            exact dvd_neg.mpr (ih hprev0 hμ' (Nat.pos_of_ne_zero hα))
          · refine hS00_unit.dvd_mul_left.mp ?_
            rw [show S 0 0 * (S μ' α * S 0 β - S 0 α * S μ' β) =
                S 0 α * (S μ' 0 * S 0 β - S 0 0 * S μ' β) -
                  S 0 β * (S μ' 0 * S 0 α - S 0 0 * S μ' α) by ring]
            exact dvd_sub (dvd_mul_of_dvd_right (ih hprev0 hμ' (Nat.pos_of_ne_zero hβ)) _)
              (dvd_mul_of_dvd_right (ih hprev0 hμ' (Nat.pos_of_ne_zero hα)) _)
    rw [show minorProdMat c rMat (2 + (d + 1)) = S * M by
          simpa only [Nat.add_assoc, S, M] using minorProdMat_succ c rMat (m := 2 + d) (by omega),
      pow_succ, show (S * M) μ' 0 * (S * M) 0 ν' - (S * M) 0 0 * (S * M) μ' ν' =
          ∑ α : Fin n, ∑ β : Fin n, (S μ' α * S 0 β - S 0 α * S μ' β) * M α 0 * M β ν' by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Finset.dvd_sum fun α _ ↦ Finset.dvd_sum fun β _ ↦
      mul_dvd_mul (dvd_mul_of_dvd_left (hminor_S α β) _) (hcol_dvd (2 + d) β ν' hν')

/-- Part (ii), specialized to `c = (p : R)`: for $m \ge 2$ and $\mu, \nu > 0$,
`(p : R⟦X⟧) ^ (m - 1)` divides $S_{\mu, 0} S_{0, \nu} - S_{0, 0} S_{\mu, \nu}$. -/
theorem natCast_pow_dvd_minorProdMat_minor {n : ℕ} [NeZero n] (p : ℕ)
    {rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧} {m : ℕ} (hm : 2 ≤ m)
    (h0 : ∀ l, 1 ≤ l → l < m → matEvalZero (rMat l) = 1)
    {μ ν : Fin n} (hμ : 0 < (μ : ℕ)) (hν : 0 < (ν : ℕ)) :
    (p : R⟦X⟧) ^ (m - 1) ∣
      (minorProdMat (p : R) rMat m μ 0 * minorProdMat (p : R) rMat m 0 ν -
        minorProdMat (p : R) rMat m 0 0 * minorProdMat (p : R) rMat m μ ν) := by
  rw [(map_natCast (PowerSeries.C (R := R)) p).symm]
  exact pow_dvd_minorProdMat_minor (p : R) hm h0 hμ hν
end MinorCongruences

end Papers.arxiv_2502_00768
