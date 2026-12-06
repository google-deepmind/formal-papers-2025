module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.ComponentwisePerturbation

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Strong Component-wise Perturbation Bounds (Theorem 2.9) and Section 2.3 Errata

This module formalizes the second half of Section 2.3 (`arXiv:2502.04698v1`, equations
`(2.50)`–`(2.59)`): Theorem 2.9 via the modified matrix-vector equation and
Lyapunov majorant method, Remarks `(2.56)`–`(2.59)`, and formal counterexamples to the four
typographical/rectangular errors in Section 2.3 under standard Lean axioms.

## Main declarations

- **Theorem 2.9 (`(2.50)`–`(2.55)`) and Remarks `(2.56)`–`(2.59)`**:
  - `compMajorantA`, `compMajorantB`, `compMajorantC`: component-wise Lyapunov majorant
    coefficients `â`, `b̂`, `ĉ`.
  - `frobNorm_qxPsi_le_of_isComponentwisePerturbation`: quadratic operator bound `(2.50)`.
  - `existsUnique_qx_perturbation_componentwise_modified`: **Theorem 2.9** establishing existence,
    global uniqueness, and chained Frobenius bounds `(2.52)`–`(2.54)` for `ΔX`.
  - `componentwise_modified_cond_of_simplified_cond`: **Remark `(2.56)`** simplified condition.
  - `frobNorm_deltaX_le_first_order_of_componentwise_modified`: **Remark `(2.57)`** first-order
    perturbation bound with explicit `O(ε ^ 2)` remainder.
  - `existsUnique_qx_perturbation_componentwise_refined`: **Remark `(2.58)`–`(2.59)`**.
- **Source discrepancy counterexamples**:
  - `erratum_thm23_cond239_counterexample`: `(2.39)` is a sufficient smallness condition rather
    than a consequence of Theorem 2.1 (`‖ΔA A†‖_2 < 1`) and `(2.38)`.
  - `erratum_thm23_bound240_counterexample`: `(2.40)` omits `‖D_n⁻¹ X‖_2` inside the infimum over
    `D_n ∈ 𝔻_n`, making its infimum collapse to `0` as `D_n = c I_n` with `c → 0⁺`.
  - `erratum_thm23_rect_bound241_242_counterexample`: for rectangular `m > n`, `(2.41)`–`(2.42)`
    require `‖K |Q|‖_F` rather than `‖|Qᵀ| K |Q|‖_F` (which can vanish while `ΔQ, ΔX ≠ 0`).
  - `erratum_remark256_unabs_counterexample`: `(2.56)` requires entrywise absolute values on `H_X`
    and `Xᵀ ⊗ I_m` (as in `(2.51)`) to imply `ĉ (â ε + b̂ ε ^ 2) ≤ 1 / 4`.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 3. Theorem 2.9 (`(2.50)`–`(2.55)`) and Remarks `(2.56)`–`(2.59)` -/

section Theorem24AndRemarks

/-- Component-wise linear Lyapunov majorant coefficient
`â = ‖|G_X| (|Xᵀ| ⊗ I_m)‖_2 * ‖K |Q|‖_F` in `(2.50)`. -/
noncomputable def compMajorantA {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  spectralNorm ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
    frobNorm (K * Q.entryAbs)

/-- Definitional unfolding of `compMajorantA`. -/
theorem compMajorantA_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    compMajorantA Q X K =
      spectralNorm ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
        frobNorm (K * Q.entryAbs) := by
  unfold compMajorantA; rfl

theorem compMajorantA_nonneg {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ compMajorantA Q X K :=
  mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)

/-- Component-wise quadratic-in-`ε` Lyapunov majorant coefficient
`b̂ = ‖|H_X| (|Xᵀ| ⊗ |Xᵀ|)‖_2 * ‖|Qᵀ| Kᵀ K |Q|‖_F` in `(2.50)`. -/
noncomputable def compMajorantB {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
    frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs)

/-- Definitional unfolding of `compMajorantB`. -/
theorem compMajorantB_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    compMajorantB Q X K =
      spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
        frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) := by
  unfold compMajorantB; rfl

theorem compMajorantB_nonneg {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ compMajorantB Q X K :=
  mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)

/-- Component-wise quadratic-in-`Z` Lyapunov majorant coefficient `ĉ = ‖|H_X|‖_2` in `(2.50)`. -/
noncomputable def compMajorantC {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  spectralNorm (qxHX X).entryAbs

/-- Definitional unfolding of `compMajorantC`. -/
theorem compMajorantC_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    compMajorantC X = spectralNorm (qxHX X).entryAbs := by
  unfold compMajorantC; rfl

theorem compMajorantC_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ compMajorantC X :=
  spectralNorm_nonneg _

private lemma mul_entry_le_mul_of_nonneg_left {I J L : Type*} [Fintype J]
    {A : Matrix I J ℝ} {B C : Matrix J L ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hBC : ∀ j l, B j l ≤ C j l) (i : I) (l : L) :
    (A * B) i l ≤ (A * C) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBC j l) (hA i j)

private lemma mul_entry_le_mul_of_nonneg_right {I J L : Type*} [Fintype J]
    {A B : Matrix I J ℝ} {C : Matrix J L ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (hC : ∀ j l, 0 ≤ C j l) (i : I) (l : L) :
    (A * C) i l ≤ (B * C) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hC j l)

private lemma mul_entry_nonneg {I J L : Type*} [Fintype J]
    {A : Matrix I J ℝ} {B : Matrix J L ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j l, 0 ≤ B j l) (i : I) (l : L) :
    0 ≤ (A * B) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j l)

private lemma entryAbs_le_mul_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (i : Fin m) (j : Fin n) :
    ΔA.entryAbs i j ≤ (ε • ((K * Q.entryAbs) * X.entryAbs)) i j := by
  obtain ⟨_, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have h1 : ΔA.entryAbs i j ≤ ε * (K * A.entryAbs) i j := hcomp.entryAbs_le i j
  have h2 : (K * A.entryAbs) i j ≤ (K * (Q.entryAbs * X.entryAbs)) i j :=
    mul_entry_le_mul_of_nonneg_left hcomp.entry_nonneg
      (fun r c ↦ by rw [hAX]; exact entryAbs_mul_le Q X r c) i j
  rw [← Matrix.mul_assoc] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hcomp.nonneg_eps)

private lemma norm_toLp_le_add_two_of_abs_le {ι : Type*} [Fintype ι]
    {y u₂ u₃ : ι → ℝ} (hu₂ : ∀ i, 0 ≤ u₂ i) (hu₃ : ∀ i, 0 ≤ u₃ i)
    (hy : ∀ i, |y i| ≤ u₂ i + u₃ i) :
    ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 u₂‖ + ‖WithLp.toLp 2 u₃‖ := by
  have hy_u : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (u₂ + u₃)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (add_nonneg (hu₂ i) (hu₃ i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  exact hy_u.trans (by
    simpa only [WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 u₂) (WithLp.toLp 2 u₃))

private lemma norm_toLp_qxGX_mulVec_le {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hcomp : IsComponentwisePerturbation A ΔA K ε) :
    ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec)‖ ≤ compMajorantA Q X K * ε := by
  let u₁ : DoubleConeIdx n → ℝ :=
    (ε • ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *ᵥ
      (K * Q.entryAbs).vec
  have hu₁_nn : ∀ ij, 0 ≤ u₁ ij := fun ij ↦ by
    dsimp [u₁]; simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (mul_nonneg hcomp.nonneg_eps
      (mul_entry_nonneg (entryAbs_nonneg _) (fun r s ↦ by
        rw [kronecker_apply]; exact mul_nonneg (entryAbs_nonneg _ _ _)
          (by simp only [Matrix.one_apply]; split_ifs <;> norm_num)) _ _))
      (mul_entry_nonneg hcomp.entry_nonneg (entryAbs_nonneg Q) _ _)
  have hvec1 : (ε • ((K * Q.entryAbs) * X.entryAbs)).vec =
      (ε • (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *ᵥ (K * Q.entryAbs).vec := by
    rw [show (ε • ((K * Q.entryAbs) * X.entryAbs)).vec =
        ε • ((1 : Matrix (Fin m) (Fin m) ℝ) * (K * Q.entryAbs) * X.entryAbs).vec by
      rw [Matrix.one_mul, vec_smul], vec_mul_mul_eq_kronecker, entryAbs_transpose,
      Matrix.smul_mulVec]
  have ha : ∀ ij, |(qxGX Q X *ᵥ ΔA.vec) ij| ≤ u₁ ij := fun ij ↦ by
    have ha1 : |(qxGX Q X *ᵥ ΔA.vec) ij| ≤ ((qxGX Q X).entryAbs *ᵥ ΔA.entryAbs.vec) ij := by
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
    have ha2 : ((qxGX Q X).entryAbs *ᵥ ΔA.entryAbs.vec) ij ≤ u₁ ij := by
      dsimp [u₁]; rw [← Matrix.mul_smul, ← mulVec_mulVec, ← hvec1]; simp only [mulVec, dotProduct]
      exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (by simpa only [Matrix.vec] using entryAbs_le_mul_of_qx hQX hcomp c.2 c.1)
        (entryAbs_nonneg _ _ _)
    exact ha1.trans ha2
  have hy_u : ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec)‖ ≤ ‖WithLp.toLp 2 u₁‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (hu₁_nn i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hn1 : ‖WithLp.toLp 2 u₁‖ ≤ compMajorantA Q X K * ε := by
    dsimp [u₁]
    have hsp := (spectralNorm_mulVec_le
      (ε • ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))))
      (K * Q.entryAbs).vec).trans_eq (by rw [frobNorm_vec_eq])
    rw [spectralNorm_smul, abs_of_nonneg hcomp.nonneg_eps] at hsp
    exact hsp.trans_eq (by dsimp [compMajorantA]; ring)
  exact hy_u.trans hn1

/-- Equation `(2.50)`: quadratic component-wise Lyapunov majorant bound on `qxPsi Q X ΔA Z`. -/
theorem frobNorm_qxPsi_le_of_isComponentwisePerturbation {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z) ≤
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) +
        compMajorantC X * frobNorm Z ^ 2 := by
  rw [qxPsi_def, frobNorm_xvecRightInv]
  have htri_top : ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)‖ ≤
      ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec)‖ +
        ‖WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)‖ := by
    simpa only [WithLp.toLp_add] using
      norm_add_le (WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec))
        (WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec))
  let u₂ : DoubleConeIdx n → ℝ :=
    (ε ^ 2 • ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs))) *ᵥ
      (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec
  let u₃ : DoubleConeIdx n → ℝ := (qxHX X).entryAbs *ᵥ (Zᵀ * Z).entryAbs.vec
  have hu₂_nn : ∀ ij, 0 ≤ u₂ ij := fun ij ↦ by
    dsimp [u₂]; simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_entry_nonneg (entryAbs_nonneg _) (fun r s ↦ by
        rw [kronecker_apply]
        exact mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)) _ _))
      (mul_entry_nonneg (mul_entry_nonneg (mul_entry_nonneg (entryAbs_nonneg Qᵀ)
        (fun r s ↦ hcomp.entry_nonneg s r)) hcomp.entry_nonneg) (entryAbs_nonneg Q) _ _)
  have hu₃_nn : ∀ ij, 0 ≤ u₃ ij := fun ij ↦ by
    dsimp [u₃]; simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
  have hsq_entry : ∀ r c, (ΔAᵀ * ΔA).entryAbs r c ≤
      (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)) r c := by
    intro r c
    have h1 : (ΔAᵀ * ΔA).entryAbs r c ≤ (ΔA.entryAbsᵀ * ΔA.entryAbs) r c := by
      simpa only [entryAbs_transpose] using entryAbs_mul_le ΔAᵀ ΔA r c
    have hleft : ∀ u v, ΔA.entryAbsᵀ u v ≤ (ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) u v := fun u v ↦
      (entryAbs_le_mul_of_qx hQX hcomp v u).trans_eq (by
        simp only [Matrix.smul_apply, smul_eq_mul]; congr 1
        change ((K * Q.entryAbs) * X.entryAbs)ᵀ u v = _
        rw [transpose_mul, transpose_mul, entryAbs_transpose, entryAbs_transpose, Matrix.mul_assoc])
    have hnn : ∀ u v, 0 ≤ (ε • ((K * Q.entryAbs) * X.entryAbs)) u v := fun u v ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hcomp.nonneg_eps (mul_entry_nonneg
        (mul_entry_nonneg hcomp.entry_nonneg (entryAbs_nonneg Q)) (entryAbs_nonneg X) u v)
    have h2 := (mul_entry_le_mul_of_nonneg_left (fun u v ↦ entryAbs_nonneg ΔA v u)
      (entryAbs_le_mul_of_qx hQX hcomp) r c).trans (mul_entry_le_mul_of_nonneg_right hleft hnn r c)
    have h3 : ((ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) *
        (ε • ((K * Q.entryAbs) * X.entryAbs))) r c =
        (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)) r c := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; simp only [Matrix.mul_assoc]
    exact h1.trans (h2.trans_eq h3)
  have hvec2 : (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)).vec =
      (ε ^ 2 • (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *ᵥ (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec := by
    rw [vec_smul, vec_mul_mul_eq_kronecker, entryAbs_transpose, Matrix.smul_mulVec]
  have hy_le : ∀ ij, |(qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec) ij| ≤ u₂ ij + u₃ ij := fun ij ↦ by
    have hsplit : (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec) ij =
        (qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij - (qxHX X *ᵥ (Zᵀ * Z).vec) ij := by
      rw [vec_sub, mulVec_sub]; rfl
    have hb : |(qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij| ≤ u₂ ij := by
      have hb1 : |(qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij| ≤
          ((qxHX X).entryAbs *ᵥ (ΔAᵀ * ΔA).entryAbs.vec) ij := by
        simp only [mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
      have hb2 : ((qxHX X).entryAbs *ᵥ (ΔAᵀ * ΔA).entryAbs.vec) ij ≤ u₂ ij := by
        dsimp [u₂]; rw [← Matrix.mul_smul, ← mulVec_mulVec, ← hvec2]; simp only [mulVec, dotProduct]
        exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Matrix.vec] using hsq_entry c.2 c.1) (entryAbs_nonneg _ _ _)
      exact hb1.trans hb2
    have hc : |(qxHX X *ᵥ (Zᵀ * Z).vec) ij| ≤ u₃ ij := by
      dsimp [u₃]; simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
    rw [hsplit]; exact (abs_sub _ _).trans (add_le_add hb hc)
  have hn2 : ‖WithLp.toLp 2 u₂‖ ≤ compMajorantB Q X K * ε ^ 2 := by
    dsimp [u₂]
    have hsp := (spectralNorm_mulVec_le
      (ε ^ 2 • ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)))
      (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec).trans_eq (by rw [frobNorm_vec_eq])
    rw [spectralNorm_smul, abs_of_nonneg (sq_nonneg _)] at hsp
    exact hsp.trans_eq (by dsimp [compMajorantB]; ring)
  have hn3 : ‖WithLp.toLp 2 u₃‖ ≤ compMajorantC X * frobNorm Z ^ 2 := by
    dsimp [u₃, compMajorantC]
    have hsp := (spectralNorm_mulVec_le (qxHX X).entryAbs (Zᵀ * Z).entryAbs.vec).trans_eq
      (by rw [frobNorm_vec_eq, frobNorm_entryAbs])
    have hzz : frobNorm (Zᵀ * Z) ≤ frobNorm Z ^ 2 :=
      (frobNorm_mul_le _ _).trans_eq (by rw [frobNorm_transpose, sq])
    exact hsp.trans (mul_le_mul_of_nonneg_left hzz (spectralNorm_nonneg _))
  have h1 := norm_toLp_qxGX_mulVec_le hQX hcomp
  have h23 := (norm_toLp_le_add_two_of_abs_le hu₂_nn hu₃_nn hy_le).trans (add_le_add hn2 hn3)
  linarith

/-- Upper bound `compMajorantB Q X K ≤ compMajorantC X *
(spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2` used in `(2.55)` and Remark `(2.56)`. -/
private lemma compMajorantB_le_compMajorantC_mul_sq {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : ∀ i j, 0 ≤ K i j) :
    compMajorantB Q X K ≤
      compMajorantC X * (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2 := by
  have h1 : spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) ≤
      compMajorantC X * spectralNorm X.entryAbs ^ 2 := by
    calc spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs))
        ≤ spectralNorm (qxHX X).entryAbs *
            spectralNorm (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs) := spectralNorm_mul_le _ _
      _ = compMajorantC X * (spectralNorm Xᵀ.entryAbs * spectralNorm Xᵀ.entryAbs) := by
          rw [compMajorantC_def, spectralNorm_kronecker]
      _ = compMajorantC X * spectralNorm X.entryAbs ^ 2 := by
          rw [entryAbs_transpose, spectralNorm_transpose, sq]
  have h2 : frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) ≤
      frobNorm (K * Q.entryAbs) ^ 2 := by
    have hprod : Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs =
        (K * Q.entryAbs)ᵀ * (K * Q.entryAbs) := by
      rw [transpose_mul, ← entryAbs_transpose]
      simp only [Matrix.mul_assoc]
    rw [hprod]
    calc frobNorm ((K * Q.entryAbs)ᵀ * (K * Q.entryAbs))
        ≤ frobNorm (K * Q.entryAbs)ᵀ * frobNorm (K * Q.entryAbs) := frobNorm_mul_le _ _
      _ = frobNorm (K * Q.entryAbs) ^ 2 := by rw [frobNorm_transpose, sq]
  have _ := hK
  calc compMajorantB Q X K
      = spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
          frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) := compMajorantB_def Q X K
    _ ≤ (compMajorantC X * spectralNorm X.entryAbs ^ 2) * frobNorm (K * Q.entryAbs) ^ 2 :=
        mul_le_mul h1 h2 (frobNorm_nonneg _) (mul_nonneg (compMajorantC_nonneg X) (sq_nonneg _))
    _ = compMajorantC X * (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2 := by ring

/-- Equation `(2.55)`: under
`compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4`
with `0 ≤ ε` and `0 ≤ K i j`, we have `0 ≤ 2 * compMajorantB Q X K * ε` and
`2 * compMajorantB Q X K * ε ≤ spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)`. -/
theorem two_mul_compMajorantB_mul_eps_le {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ i j, 0 ≤ K i j)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4) :
    0 ≤ 2 * compMajorantB Q X K * ε ∧
      2 * compMajorantB Q X K * ε ≤
        spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) := by
  let a := compMajorantA Q X K
  let b := compMajorantB Q X K
  let c := compMajorantC X
  let s := spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K
  have hb : 0 ≤ b := compMajorantB_nonneg Q X K
  have hc : 0 ≤ c := compMajorantC_nonneg X
  have hs : 0 ≤ s := mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)
  refine ⟨by positivity, ?_⟩
  have hb_le : b ≤ c * s ^ 2 := compMajorantB_le_compMajorantC_mul_sq Q X hK
  have hsq : (2 * b * ε) ^ 2 ≤ s ^ 2 := by
    have h4 : 4 * c * (a * ε + b * ε ^ 2) ≤ 1 := by
      have : c * (a * ε + b * ε ^ 2) ≤ 1 / 4 := hcond
      linarith
    have h1 : 4 * c * b * ε ^ 2 ≤ 1 := by
      have : 0 ≤ 4 * c * a * ε := by positivity
      linarith
    calc (2 * b * ε) ^ 2 = 4 * b * (b * ε ^ 2) := by ring
      _ ≤ 4 * (c * s ^ 2) * (b * ε ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le zero_le_four)
            (mul_nonneg hb (sq_nonneg _))
      _ = (4 * c * b * ε ^ 2) * s ^ 2 := by ring
      _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = s ^ 2 := one_mul _
  exact (sq_le_sq₀ (by positivity) hs).mp hsq

private lemma frobNorm_qxPsi_sub_le_comp {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂) ≤
      spectralNorm (qxHX X) * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
  rw [qxPsi_def, qxPsi_def, ← xvecRightInv_sub, frobNorm_xvecRightInv, show
    (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₁ᵀ * Z₁).vec) -
      (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₂ᵀ * Z₂).vec) =
      qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec by
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, ← vec_sub]; congr 2; abel]
  have hsp : ‖WithLp.toLp 2 (qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec)‖ ≤
      spectralNorm (qxHX X) * frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) := by
    simpa only [frobNorm_vec_eq] using spectralNorm_mulVec_le (qxHX X) (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec
  have hdiff : frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) ≤
      (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
    rw [add_comm (frobNorm Z₁) (frobNorm Z₂), frobNorm_sub_comm Z₁ Z₂]
    exact frobNorm_transpose_mul_self_sub_le Z₂ Z₁
  exact hsp.trans
    ((mul_le_mul_of_nonneg_left hdiff (spectralNorm_nonneg (qxHX X))).trans_eq (by ring))

private lemma upperTriangular_inv_diag_entry' {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ i : Fin k, 0 < R i i) (i : Fin k) :
    R⁻¹ i i = (R i i)⁻¹ := by
  have hdet : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  exact eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hR_tri i)

private lemma mul_diag_of_isUpperTriangular {k : ℕ} {U V : Matrix (Fin k) (Fin k) ℝ}
    (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular) (i : Fin k) :
    (U * V) i i = U i i * V i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji; rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [hU hlt, zero_mul]
    · rw [hV hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma boundary_block_lower_bound {k r : ℕ} {i : Fin k} {ρ : ℝ} (hρ : 0 < ρ)
    {BX BZ BW BL : Matrix (Fin k) (Fin k) ℝ} {BA : Matrix (Fin r) (Fin k) ℝ}
    (hBX_tri : BX.IsUpperTriangular) (hBX_pos : ∀ j : Fin k, 0 < BX j j)
    (hBX_ge : ρ ≤ BX i i) (hsum_zero : BX i i + BZ i i = 0) (hBZ_frob : frobNorm BZ ≤ ρ)
    (heq_block : BZ * BX⁻¹ + (BZ * BX⁻¹)ᵀ + (BZ * BX⁻¹)ᵀ * (BZ * BX⁻¹) = BW + BAᵀ * BA)
    (hBL_eq : BL = upPart BW * BX) :
    ρ / 2 ≤ frobNorm BL := by
  have hBZi : BZ i i = -BX i i := eq_neg_of_add_eq_zero_right hsum_zero
  have hBXi_eq : BX i i = ρ := by
    have h1 : BX i i ≤ |BZ i i| := by rw [hBZi, abs_neg, abs_of_pos (hBX_pos i)]
    linarith [abs_apply_le_frobNorm BZ i i]
  have hBZi_eq : BZ i i = -ρ := by linarith
  have hBZ_sq : frobNorm BZ ^ 2 = ρ ^ 2 :=
    le_antisymm (pow_le_pow_left₀ (frobNorm_nonneg _) hBZ_frob 2) (by
      have h := abs_apply_le_frobNorm BZ i i
      rw [hBZi_eq, abs_neg, abs_of_pos hρ] at h; exact pow_le_pow_left₀ hρ.le h 2)
  have hBZ_off : ∀ a b : Fin k, (a, b) ≠ (i, i) → BZ a b = 0 := fun a b hab ↦ by
    have hsum_le : BZ i i ^ 2 + BZ a b ^ 2 ≤ frobNorm BZ ^ 2 := by
      rw [frobNorm_sq_eq_sum]
      by_cases ha : a = i
      · have hbi : b ≠ i := fun hb ↦ hab (Prod.ext ha hb)
        have hrow : BZ i i ^ 2 + BZ i b ^ 2 ≤ ∑ c : Fin k, BZ i c ^ 2 := by
          simpa [Finset.sum_pair hbi.symm] using Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i, b} : Finset (Fin k))) (fun _ _ _ ↦ sq_nonneg _)
        rw [ha]; exact hrow.trans (Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      · have h1 := Finset.single_le_sum (fun c _ ↦ sq_nonneg (BZ i c)) (Finset.mem_univ i)
        have h2 := Finset.single_le_sum (fun c _ ↦ sq_nonneg (BZ a c)) (Finset.mem_univ b)
        have hrows : (∑ c : Fin k, BZ i c ^ 2) + ∑ c : Fin k, BZ a c ^ 2 ≤
            ∑ x : Fin k, ∑ c : Fin k, BZ x c ^ 2 := by
          simpa [Finset.sum_pair (Ne.symm ha)] using Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i, a} : Finset (Fin k)))
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
    have hBZii_sq : BZ i i ^ 2 = ρ ^ 2 := by rw [hBZi_eq, neg_sq]
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  let BY := BZ * BX⁻¹
  have hBY_ne : ∀ a b : Fin k, a ≠ i → BY a b = 0 := fun a b ha ↦ by
    dsimp [BY]; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun t _ ↦ by
      rw [hBZ_off a t (fun h ↦ ha (congrArg Prod.fst h)), zero_mul]
  have hBY_ii : BY i i = -1 := by
    dsimp [BY]; rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hBZi_eq, upperTriangular_inv_diag_entry' hBX_tri hBX_pos i, hBXi_eq]
      field_simp [hρ.ne']
    · intro t _ hti; rw [hBZ_off i t (fun h ↦ hti (congrArg Prod.snd h)), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hBYtBY : (BYᵀ * BY) i i = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [transpose_apply, hBY_ii]; norm_num
    · intro a _ hai; simp only [transpose_apply, hBY_ne a i hai, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hBAtBA_nn : 0 ≤ (BAᵀ * BA) i i := by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun a _ ↦ by
      simp only [transpose_apply, ← sq]; exact sq_nonneg _
  have hBW_ii : BW i i ≤ -1 := by
    have hii := congrFun (congrFun heq_block i) i
    simp only [Matrix.add_apply, transpose_apply] at hii
    change BY i i + BY i i + (BYᵀ * BY) i i = BW i i + (BAᵀ * BA) i i at hii; linarith
  have hup_tri : (upPart BW).IsUpperTriangular := fun a b hab ↦ by
    dsimp only [id_eq] at hab; rw [upPart_apply]
    split_ifs with h1 h2
    · exact absurd (lt_trans h1 hab) (lt_irrefl _)
    · subst h2; exact absurd hab (lt_irrefl _)
    · rfl
  have hBL_ii : BL i i ≤ -(ρ / 2) := by
    rw [hBL_eq, mul_diag_of_isUpperTriangular hup_tri hBX_tri i, upPart_apply]
    simp only [lt_irrefl, ↓reduceIte, hBXi_eq]; nlinarith
  calc ρ / 2 ≤ |BL i i| := by rw [abs_of_nonpos (by linarith)]; linarith
    _ ≤ frobNorm BL := abs_apply_le_frobNorm BL i i

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma existsUnique_qx_perturbation_componentwise_modified_lt {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4) :
    let b : ℝ := compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2
    let c : ℝ := compMajorantC X
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot b c ∧
        lyapunovRoot b c ≤ 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ∧
        2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ≤
          (spectralNorm X.entryAbs +
            2 * spectralNorm ((qxGX Q X).entryAbs *
              (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
            frobNorm (K * Q.entryAbs) * ε := by
  intro b c
  have hb_nn : 0 ≤ b := add_nonneg
    (mul_nonneg (compMajorantA_nonneg Q X K) hcomp.nonneg_eps)
    (mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _))
  have hc_ge : spectralNorm (qxHX X) ≤ c := spectralNorm_le_spectralNorm_entryAbs (qxHX X)
  obtain ⟨dQX, ⟨hdQX, h252, hlyap2⟩, huniq⟩ :=
    existsUnique_qxPsi_fixedPoint_of_majorant hQX hΔA hb_nn hc_ge hcond
      (fun Z _ ↦ frobNorm_qxPsi_le_of_isComponentwisePerturbation hQX hcomp Z)
      (fun Z₁ Z₂ _ _ ↦ (frobNorm_qxPsi_sub_le_comp Q X ΔA Z₁ Z₂).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_ge
            (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
          (frobNorm_nonneg _)))
  have h253 : lyapunovRoot b c ≤
      2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 := by
    calc lyapunovRoot b c ≤ 2 * b := hlyap2
      _ = 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 := by dsimp [b]; ring
  obtain ⟨_, h255⟩ := two_mul_compMajorantB_mul_eps_le Q X hcomp.nonneg_eps hcomp.entry_nonneg
    hcond.le
  have h254 : 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ≤
      (spectralNorm X.entryAbs +
        2 * spectralNorm ((qxGX Q X).entryAbs *
          (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
        frobNorm (K * Q.entryAbs) * ε := by
    calc 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2
        = (2 * compMajorantB Q X K * ε + 2 * compMajorantA Q X K) * ε := by ring
      _ ≤ (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
            2 * compMajorantA Q X K) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hcomp.nonneg_eps
      _ = (spectralNorm X.entryAbs +
            2 * spectralNorm ((qxGX Q X).entryAbs *
              (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
            frobNorm (K * Q.entryAbs) * ε := by
          dsimp [compMajorantA]; ring
  refine ⟨dQX, ⟨hdQX, h252, h253, h254⟩, fun dQX' ⟨hdQX', _, _, _⟩ ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

/-- **Theorem 2.9 (equations `(2.51)`–`(2.54)`)**: under
`hQX : IsQXFactorization A Q X`, `hΔA : IsCentrosymmetric ΔA`,
`hcomp : IsComponentwisePerturbation A ΔA K ε`, and
`compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4`, the
perturbed matrix `A + ΔA` admits a unique strict `QX` perturbation `dQX = (ΔQ, ΔX)` satisfying
the chained bounds `(2.52)`, `(2.53)`, and `(2.54)`. -/
theorem existsUnique_qx_perturbation_componentwise_modified {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4) :
    let b : ℝ := compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2
    let c : ℝ := compMajorantC X
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot b c ∧
        lyapunovRoot b c ≤ 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ∧
        2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ≤
          (spectralNorm X.entryAbs +
            2 * spectralNorm ((qxGX Q X).entryAbs *
              (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
            frobNorm (K * Q.entryAbs) * ε := by
  by_cases hlt : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4
  · exact existsUnique_qx_perturbation_componentwise_modified_lt hQX hΔA hcomp hlt
  · intro b c
    set a := compMajorantA Q X K; set bQuad := compMajorantB Q X K
    have heq_quarter : c * b = 1 / 4 := le_antisymm hcond (not_lt.mp hlt)
    have hb_nn : 0 ≤ b := add_nonneg (mul_nonneg (compMajorantA_nonneg Q X K) hcomp.nonneg_eps)
      (mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _))
    have hc_pos : 0 < c := lt_of_le_of_ne (compMajorantC_nonneg X)
      fun h ↦ by rw [← h, zero_mul] at heq_quarter; norm_num at heq_quarter
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn
      fun h ↦ by rw [← h, mul_zero] at heq_quarter; norm_num at heq_quarter
    have hε_pos : 0 < ε := lt_of_le_of_ne hcomp.nonneg_eps
      fun h ↦ by have hb0 : b = 0 := (by simp [b, ← h]); linarith
    have hlyap_eq : lyapunovRoot b c = 2 * b := by
      rw [lyapunovRoot_def, show 1 - 4 * c * b = 0 by linarith, Real.sqrt_zero, add_zero, div_one]
    have hρ_eq : 2 * b = 1 / (2 * c) := by rw [eq_div_iff (by positivity)]; linarith
    have h253 : lyapunovRoot b c ≤ 2 * a * ε + 2 * bQuad * ε ^ 2 := by
      rw [hlyap_eq]; dsimp [b, a, bQuad]; ring_nf; rfl
    obtain ⟨_, h255⟩ := two_mul_compMajorantB_mul_eps_le Q X hcomp.nonneg_eps hcomp.entry_nonneg
      hcond
    have h254 : 2 * a * ε + 2 * bQuad * ε ^ 2 ≤
        (spectralNorm X.entryAbs + 2 * spectralNorm ((qxGX Q X).entryAbs *
          (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) * frobNorm (K * Q.entryAbs) * ε := by
      calc 2 * a * ε + 2 * bQuad * ε ^ 2 = (2 * bQuad * ε + 2 * a) * ε := by ring
        _ ≤ (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) + 2 * a) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hcomp.nonneg_eps
        _ = _ := by dsimp [a, compMajorantA]; ring
    let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have ht01 : ∀ k : ℕ, 0 < t k ∧ t k < 1 := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      exact ⟨by dsimp [t]; rw [sub_pos, div_lt_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k],
        by dsimp [t]; linarith [one_div_pos.mpr hk]⟩
    have hseq_exists : ∀ k : ℕ, ∃ dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        IsQXFactorization (A + t k • ΔA) (Q + dQX.1) (X + dQX.2) ∧ frobNorm dQX.2 ≤ 2 * b := by
      intro k; obtain ⟨htp, ht1⟩ := ht01 k
      have hcomp_k : IsComponentwisePerturbation A (t k • ΔA) K (t k * ε) :=
        (isComponentwisePerturbation_def _ _ _ _).mpr ⟨mul_nonneg htp.le hcomp.nonneg_eps,
          fun i j ↦ ⟨hcomp.entry_nonneg i j, hcomp.entry_le_one i j⟩, fun i j ↦ by
            rw [entryAbs_apply, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos htp,
              ← entryAbs_apply]
            calc t k * ΔA.entryAbs i j ≤ t k * (ε * (K * A.entryAbs) i j) :=
                  mul_le_mul_of_nonneg_left (hcomp.entryAbs_le i j) htp.le
              _ = t k * ε * (K * A.entryAbs) i j := by ring⟩
      have hb_k_lt : a * (t k * ε) + bQuad * (t k * ε) ^ 2 < b := by
        have ht_sq : t k ^ 2 ≤ t k := by nlinarith
        have hmul1 : a * (t k * ε) + bQuad * (t k * ε) ^ 2 ≤ t k * b := by
          have : 0 ≤ bQuad * ε ^ 2 := mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _)
          nlinarith [show a * (t k * ε) + bQuad * (t k * ε) ^ 2 =
            t k * (a * ε) + t k ^ 2 * (bQuad * ε ^ 2) by ring,
            show b = a * ε + bQuad * ε ^ 2 by rfl]
        linarith [mul_lt_mul_of_pos_right ht1 hb_pos]
      have hcond_k : c * (a * (t k * ε) + bQuad * (t k * ε) ^ 2) < 1 / 4 :=
        (mul_lt_mul_of_pos_left hb_k_lt hc_pos).trans_eq heq_quarter
      obtain ⟨dQX, ⟨hdQX, hd1, hd2, _⟩, _⟩ :=
        existsUnique_qx_perturbation_componentwise_modified_lt hQX (hΔA.smul (t k)) hcomp_k hcond_k
      exact ⟨dQX, hdQX, hd1.trans (hd2.trans (by linarith))⟩
    choose dQX hdQX_fac hdQX_le using hseq_exists
    let Qseq : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ Q + (dQX k).1
    let Xseq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ X + (dQX k).2
    let Vseq : ℕ → WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) :=
      fun k ↦ (WithLp.toLp 2 (Qseq k).vec, WithLp.toLp 2 (Xseq k).vec)
    let R : ℝ := max (Real.sqrt (n : ℝ) + 1) (frobNorm X + 2 * b + 1)
    have hmem : ∀ k : ℕ, Vseq k ∈ Metric.closedBall 0 R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ (by
        dsimp only [Vseq]; rw [frobNorm_vec_eq]
        exact ((frobNorm_add_le X (dQX k).2).trans (add_le_add_right (hdQX_le k) _)).trans
          ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
      dsimp only [Vseq]; rw [frobNorm_vec_eq]
      obtain ⟨hQPk, _, _, _⟩ := (isQXFactorization_def _ _ _).mp (hdQX_fac k)
      have hQle : frobNorm (Qseq k) ≤ Real.sqrt (n : ℝ) :=
        (sq_le_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp (by
          rw [frobNorm_sq_eq_trace_transpose_mul, hQPk.transpose_mul_self, Matrix.trace_one,
            Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg n)])
      exact hQle.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
    obtain ⟨vlim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall 0 R).tendsto_subseq hmem
    let Qlim : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ vlim.1.ofLp (j, i)
    let Xlim : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ vlim.2.ofLp (j, i)
    have hQ_entry : ∀ i j,
        Filter.Tendsto (fun k ↦ Qseq (φ k) i j) Filter.atTop (nhds (Qlim i j)) := fun i j ↦
      (LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun v : WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) ↦
              v.1.ofLp (j, i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℝ] ℝ)).continuousAt.tendsto.comp hφ_lim
    have hX_entry : ∀ i j,
        Filter.Tendsto (fun k ↦ Xseq (φ k) i j) Filter.atTop (nhds (Xlim i j)) := fun i j ↦
      (LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun v : WithLp 2 (Fin n × Fin m → ℝ) × WithLp 2 (Fin n × Fin n → ℝ) ↦
              v.2.ofLp (j, i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℝ] ℝ)).continuousAt.tendsto.comp hφ_lim
    have ht_lim : Filter.Tendsto (fun k ↦ t (φ k)) Filter.atTop (nhds 1) := by
      have hφ1 : StrictMono (fun k ↦ φ k + 1) := fun a' b' h ↦ Nat.add_lt_add_right (hφ_mono h) 1
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ1.tendsto_atTop
        convert hcomp using 2 with k; dsimp only [Function.comp]; push_cast; ring
      simpa only [t, sub_zero] using tendsto_const_nhds.sub h1
    have hZ_lim_le : frobNorm (Xlim - X) ≤ 2 * b := by
      refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
      rw [frobNorm_sq_eq_sum]
      have ht : Filter.Tendsto (fun k ↦ ∑ i : Fin n, ∑ j : Fin n, (Xseq (φ k) i j - X i j) ^ 2)
          Filter.atTop (nhds (∑ i : Fin n, ∑ j : Fin n, (Xlim i j - X i j) ^ 2)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_finset_sum' Finset.univ fun j _ ↦
          ((hX_entry i j).sub tendsto_const_nhds).pow 2
      refine le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ ?_)
      simp only [Xseq, Matrix.add_apply, add_sub_cancel_left]
      rw [← frobNorm_sq_eq_sum]
      exact (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mpr (hdQX_le (φ k))
    have hQlim_P : IsPerplecticCols Qlim := (isPerplecticCols_def _).mpr ⟨by
      ext i j
      have ht : Filter.Tendsto (fun k : ℕ ↦ ∑ l : Fin m,
            (∑ r : Fin m, Qseq (φ k) r i * revIdent m r l) * Qseq (φ k) l j)
          Filter.atTop (nhds (∑ l : Fin m,
            (∑ r : Fin m, Qlim r i * revIdent m r l) * Qlim l j)) :=
        tendsto_finset_sum' Finset.univ fun l _ ↦
          (tendsto_finset_sum' Finset.univ fun r _ ↦ (hQ_entry r i).mul tendsto_const_nhds).mul
            (hQ_entry l j)
      have heq : (fun k : ℕ ↦ ∑ l : Fin m,
            (∑ r : Fin m, Qseq (φ k) r i * revIdent m r l) * Qseq (φ k) l j) =
          fun _ ↦ revIdent n i j := funext fun k ↦ by
        simpa only [Matrix.mul_apply, transpose_apply] using congrFun (congrFun
          (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).1.transpose_mul_revIdent_mul) i) j
      rw [heq] at ht
      simpa only [Matrix.mul_apply, transpose_apply] using
        tendsto_nhds_unique ht tendsto_const_nhds,
      by
      ext i j
      have ht : Filter.Tendsto (fun k : ℕ ↦ ∑ l : Fin m, Qseq (φ k) l i * Qseq (φ k) l j)
          Filter.atTop (nhds (∑ l : Fin m, Qlim l i * Qlim l j)) :=
        tendsto_finset_sum' Finset.univ fun l _ ↦ (hQ_entry l i).mul (hQ_entry l j)
      have heq : (fun k : ℕ ↦ ∑ l : Fin m, Qseq (φ k) l i * Qseq (φ k) l j) =
          fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j := funext fun k ↦ by
        simpa only [Matrix.mul_apply, transpose_apply] using congrFun (congrFun
          (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).1.transpose_mul_self) i) j
      rw [heq] at ht
      simpa only [Matrix.mul_apply, transpose_apply] using
        tendsto_nhds_unique ht tendsto_const_nhds⟩
    have hXlim_X : IsXMatrix Xlim := (isXMatrix_def _).mpr
      ⟨isCentrosymmetric_iff_apply.mpr fun i j ↦ tendsto_nhds_unique (by
        have heq : (fun k ↦ Xseq (φ k) i.rev j.rev) = fun k ↦ Xseq (φ k) i j := funext fun k ↦
          isCentrosymmetric_iff_apply.mp
            ((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.1.isCentrosymmetric i j
        exact heq ▸ hX_entry i.rev j.rev) (hX_entry i j),
      (isDoubleCone_def _).mpr fun i j hij ↦ by
        have heq : (fun k ↦ Xseq (φ k) i j) = fun _ ↦ 0 := funext fun k ↦ (isDoubleCone_def _).mp
          ((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.1.isDoubleCone i j hij
        exact tendsto_nhds_unique (heq ▸ hX_entry i j) tendsto_const_nhds⟩
    have hfac_lim : A + ΔA = Qlim * Xlim := by
      ext i j
      have hR := tendsto_finset_sum' Finset.univ fun l _ ↦ (hQ_entry i l).mul (hX_entry l j)
      have hL : Filter.Tendsto (fun k : ℕ ↦ (A + t (φ k) • ΔA) i j)
          Filter.atTop (nhds ((A + ΔA) i j)) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simpa only [one_mul] using tendsto_const_nhds.add (ht_lim.mul tendsto_const_nhds)
      have heq : (fun k : ℕ ↦ (A + t (φ k) • ΔA) i j) =
          fun k ↦ ∑ x, Qseq (φ k) i x * Xseq (φ k) x j := funext fun k ↦ by
        simpa only [Matrix.mul_apply] using congrFun (congrFun
          (((isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))).2.2.2) i) j
      rw [heq] at hL; simpa only [Matrix.mul_apply] using tendsto_nhds_unique hL hR
    have hXlim_nn : HasNonnegConeDiag Xlim := by
      rw [hXlim_X.isCentrosymmetric.hasNonnegConeDiag_iff_weaverBlocks]
      refine ⟨fun p ↦ ge_of_tendsto (by
        simp only [weaverBlock1_def, Matrix.mul_apply, transpose_apply]
        exact tendsto_finset_sum' _ fun l _ ↦
          (tendsto_finset_sum' _ fun r _ ↦ tendsto_const_nhds.mul (hX_entry r l)).mul
            tendsto_const_nhds) (Filter.Eventually.of_forall fun k ↦ ?_),
        fun p ↦ ge_of_tendsto (by
          simp only [weaverBlock2_def, Matrix.mul_apply, transpose_apply]
          exact tendsto_finset_sum' _ fun l _ ↦
            (tendsto_finset_sum' _ fun r _ ↦ tendsto_const_nhds.mul (hX_entry r l)).mul
              tendsto_const_nhds) (Filter.Eventually.of_forall fun k ↦ ?_)⟩
      · have hk := (isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))
        simpa only [weaverBlock1_def, Matrix.mul_apply, transpose_apply] using
          ((hk.2.1.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks).mp hk.2.2.1).1 p |>.le
      · have hk := (isQXFactorization_def _ _ _).mp (hdQX_fac (φ k))
        simpa only [weaverBlock2_def, Matrix.mul_apply, transpose_apply] using
          ((hk.2.1.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks).mp hk.2.2.1).2 p |>.le
    obtain ⟨hQP, hXX, hXpos, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
    have hXunit : IsUnit X := hQX.isUnit_right
    have hXdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hXunit
    have hXlim_pos : HasPosConeDiag Xlim := by
      by_contra hnot
      rw [hXlim_X.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks, not_and_or] at hnot
      have hnn := (hXlim_X.isCentrosymmetric.hasNonnegConeDiag_iff_weaverBlocks).mp hXlim_nn
      let Z := Xlim - X
      have hZ : IsXMatrix Z := hXlim_X.sub hXX
      have hZC := hZ.isCentrosymmetric; have hXC := hXX.isCentrosymmetric
      have hc_ge : spectralNorm (qxHX X) ≤ c := spectralNorm_le_spectralNorm_entryAbs (qxHX X)
      have hX_tri := (isXMatrix_iff_weaverBlocks.mp hXX).2
      have hX_pos_blocks := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hXpos
      have h_alg : Z * X⁻¹ + (Z * X⁻¹)ᵀ + (Z * X⁻¹)ᵀ * (Z * X⁻¹) =
          (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q) + (ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) := by
        have hXX_eq : Xlimᵀ * Xlim = (A + ΔA)ᵀ * (A + ΔA) := by
          calc Xlimᵀ * Xlim = Xlimᵀ * ((Qlimᵀ * Qlim) * Xlim) := by
                rw [hQlim_P.transpose_mul_self, Matrix.one_mul]
            _ = (Qlim * Xlim)ᵀ * (Qlim * Xlim) := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
            _ = (A + ΔA)ᵀ * (A + ΔA) := by rw [hfac_lim]
        have hL : Xlimᵀ * Xlim = Xᵀ * X + (Xᵀ * Z + Zᵀ * X + Zᵀ * Z) := by
          rw [show Xlim = X + Z from (add_sub_cancel X Xlim).symm, transpose_add, Matrix.add_mul,
            Matrix.mul_add, Matrix.mul_add]; abel
        have hR : (A + ΔA)ᵀ * (A + ΔA) =
            Xᵀ * X + (Xᵀ * (Qᵀ * ΔA) + ΔAᵀ * (Q * X) + ΔAᵀ * ΔA) := by
          rw [hAX, transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          have h1 : Xᵀ * Qᵀ * (Q * X) = Xᵀ * X := by
            calc Xᵀ * Qᵀ * (Q * X) = Xᵀ * ((Qᵀ * Q) * X) := by simp only [Matrix.mul_assoc]
              _ = Xᵀ * X := by rw [hQP.transpose_mul_self, Matrix.one_mul]
          rw [h1]; simp only [Matrix.mul_assoc]; abel
        have hdiff := add_left_cancel (hL.symm.trans (hXX_eq.trans hR))
        have hXinv_T : X⁻¹ᵀ * Xᵀ = 1 := by
          rw [← transpose_mul, X.mul_nonsing_inv hXdet, transpose_one]
        have hX_inv : X * X⁻¹ = 1 := X.mul_nonsing_inv hXdet
        have hconj := congrArg (fun M ↦ X⁻¹ᵀ * M * X⁻¹) hdiff
        simp only [Matrix.mul_add, Matrix.add_mul] at hconj
        have hL1 : X⁻¹ᵀ * (Xᵀ * Z) * X⁻¹ = Z * X⁻¹ := by
          rw [← Matrix.mul_assoc, hXinv_T, Matrix.one_mul]
        have hL2 : X⁻¹ᵀ * (Zᵀ * X) * X⁻¹ = (Z * X⁻¹)ᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hX_inv, Matrix.mul_one, transpose_mul]
        have hR1 : X⁻¹ᵀ * (Xᵀ * (Qᵀ * ΔA)) * X⁻¹ = Qᵀ * ΔA * X⁻¹ := by
          rw [← Matrix.mul_assoc, hXinv_T, Matrix.one_mul]
        have hR2 : X⁻¹ᵀ * (ΔAᵀ * (Q * X)) * X⁻¹ = X⁻¹ᵀ * ΔAᵀ * Q := by
          calc X⁻¹ᵀ * (ΔAᵀ * (Q * X)) * X⁻¹ = X⁻¹ᵀ * ΔAᵀ * Q * (X * X⁻¹) := by
                simp only [Matrix.mul_assoc]
            _ = X⁻¹ᵀ * ΔAᵀ * Q := by rw [hX_inv, Matrix.mul_one]
        simpa only [hL1, hL2, hR1, hR2, transpose_mul, Matrix.mul_assoc] using hconj
      let W := Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q
      have hWC : IsCentrosymmetric W :=
        (hQP.isCentrosymmetric.transpose.mul hΔA |>.mul hXC.inv).add
          (hXC.inv.transpose.mul hΔA.transpose |>.mul hQP.isCentrosymmetric)
      let L := upx W * X
      have hL_frob : frobNorm L ≤ a * ε := by
        dsimp [L, W]
        rw [← norm_toLp_xvec_eq_frobNorm_of_isDoubleCone
          ((isDoubleCone_upx _).mul hXX.isDoubleCone), ← qxGX_mulVec_vec]
        exact norm_toLp_qxGX_mulVec_le hQX hcomp
      have hM_C := hΔA.mul hXC.inv; have hZXinv_C := hZC.mul hXC.inv
      have hρ_pos : 0 < 2 * b := by positivity
      have ha_eps_ge : b ≤ a * ε := by
        have h_half_ge : (2 * b) / 2 ≤ frobNorm L := by
          rcases hnot with h1 | h2
          · rw [not_forall] at h1; obtain ⟨i, hi_not⟩ := h1
            have hi_zero : weaverBlock1 Xlim i i = 0 := le_antisymm (not_lt.mp hi_not) (hnn.1 i)
            have hsum0 : weaverBlock1 X i i + weaverBlock1 Z i i = 0 := by
              dsimp [Z]; rw [weaverBlock1_sub, Matrix.sub_apply] at *; linarith
            have hge_rho : 2 * b ≤ weaverBlock1 X i i := by
              have hlow := inv_two_mul_weaverBlock1_diag_le_spectralNorm_qxHX hXX hXpos i
              have h1' := (div_le_iff₀ (mul_pos zero_lt_two (hX_pos_blocks.1 i))).mp hlow
              rw [hρ_eq, div_le_iff₀ (mul_pos zero_lt_two hc_pos)]; nlinarith [hX_pos_blocks.1 i]
            have hBZ_le : frobNorm (weaverBlock1 Z) ≤ 2 * b :=
              (sq_le_sq₀ (frobNorm_nonneg _) hρ_pos.le).mp ((le_trans (by
                rw [hZC.frobNorm_sq_eq_weaverBlocks]; exact le_add_of_nonneg_right (sq_nonneg _))
                (pow_le_pow_left₀ (frobNorm_nonneg _) hZ_lim_le 2)))
            have heq_b : weaverBlock1 Z * (weaverBlock1 X)⁻¹ +
                  (weaverBlock1 Z * (weaverBlock1 X)⁻¹)ᵀ +
                  (weaverBlock1 Z * (weaverBlock1 X)⁻¹)ᵀ *
                    (weaverBlock1 Z * (weaverBlock1 X)⁻¹) =
                weaverBlock1 W + (weaverBlock1 (ΔA * X⁻¹))ᵀ * weaverBlock1 (ΔA * X⁻¹) := by
              have hb1 := congrArg weaverBlock1 h_alg
              simp only [weaverBlock1_add, weaverBlock1_transpose] at hb1
              rwa [hZC.weaverBlock1_mul hXC.inv, (hXC.weaverBlocks_inv hXunit).1,
                hZXinv_C.transpose.weaverBlock1_mul hZXinv_C, weaverBlock1_transpose,
                hZC.weaverBlock1_mul hXC.inv, (hXC.weaverBlocks_inv hXunit).1,
                hM_C.transpose.weaverBlock1_mul hM_C, weaverBlock1_transpose,
                ← weaverBlock1_add] at hb1
            have hBL : weaverBlock1 L = upPart (weaverBlock1 W) * weaverBlock1 X := by
              dsimp [L]; rw [hWC.upx.weaverBlock1_mul hXC, hWC.weaverBlock1_upx]
            refine (boundary_block_lower_bound hρ_pos hX_tri.1 hX_pos_blocks.1 hge_rho hsum0
              hBZ_le heq_b hBL).trans ((sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_)
            rw [(hWC.upx.mul hXC).frobNorm_sq_eq_weaverBlocks]
            exact le_add_of_nonneg_right (sq_nonneg _)
          · rw [not_forall] at h2; obtain ⟨i, hi_not⟩ := h2
            have hi_zero : weaverBlock2 Xlim i i = 0 := le_antisymm (not_lt.mp hi_not) (hnn.2 i)
            have hsum0 : weaverBlock2 X i i + weaverBlock2 Z i i = 0 := by
              dsimp [Z]; rw [weaverBlock2_sub, Matrix.sub_apply] at *; linarith
            have hge_rho : 2 * b ≤ weaverBlock2 X i i := by
              have hlow := inv_two_mul_weaverBlock2_diag_le_spectralNorm_qxHX hXX hXpos i
              have h1' := (div_le_iff₀ (mul_pos zero_lt_two (hX_pos_blocks.2 i))).mp hlow
              rw [hρ_eq, div_le_iff₀ (mul_pos zero_lt_two hc_pos)]; nlinarith [hX_pos_blocks.2 i]
            have hBZ_le : frobNorm (weaverBlock2 Z) ≤ 2 * b :=
              (sq_le_sq₀ (frobNorm_nonneg _) hρ_pos.le).mp ((le_trans (by
                rw [hZC.frobNorm_sq_eq_weaverBlocks]; exact le_add_of_nonneg_left (sq_nonneg _))
                (pow_le_pow_left₀ (frobNorm_nonneg _) hZ_lim_le 2)))
            have heq_b : weaverBlock2 Z * (weaverBlock2 X)⁻¹ +
                  (weaverBlock2 Z * (weaverBlock2 X)⁻¹)ᵀ +
                  (weaverBlock2 Z * (weaverBlock2 X)⁻¹)ᵀ *
                    (weaverBlock2 Z * (weaverBlock2 X)⁻¹) =
                weaverBlock2 W + (weaverBlock2 (ΔA * X⁻¹))ᵀ * weaverBlock2 (ΔA * X⁻¹) := by
              have hb2 := congrArg weaverBlock2 h_alg
              simp only [weaverBlock2_add, weaverBlock2_transpose] at hb2
              rwa [hZC.weaverBlock2_mul hXC.inv, (hXC.weaverBlocks_inv hXunit).2,
                hZXinv_C.transpose.weaverBlock2_mul hZXinv_C, weaverBlock2_transpose,
                hZC.weaverBlock2_mul hXC.inv, (hXC.weaverBlocks_inv hXunit).2,
                hM_C.transpose.weaverBlock2_mul hM_C, weaverBlock2_transpose,
                ← weaverBlock2_add] at hb2
            have hBL : weaverBlock2 L = upPart (weaverBlock2 W) * weaverBlock2 X := by
              dsimp [L]; rw [hWC.upx.weaverBlock2_mul hXC, hWC.weaverBlock2_upx]
            refine (boundary_block_lower_bound hρ_pos hX_tri.2 hX_pos_blocks.2 hge_rho hsum0
              hBZ_le heq_b hBL).trans ((sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_)
            rw [(hWC.upx.mul hXC).frobNorm_sq_eq_weaverBlocks]
            exact le_add_of_nonneg_left (sq_nonneg _)
        linarith
      have hbQuad_eps : bQuad * ε ^ 2 = 0 := by
        have hnn : 0 ≤ bQuad * ε ^ 2 := mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _)
        linarith
      have hbQuad0 : bQuad = 0 :=
        (mul_eq_zero.mp hbQuad_eps).resolve_right (pow_ne_zero 2 (ne_of_gt hε_pos))
      have ha_pos : 0 < a :=
        (mul_pos_iff.mp (lt_of_lt_of_le hb_pos ha_eps_ge)).resolve_right
          (fun h ↦ hε_pos.not_gt h.2) |>.1
      have hX_diag_pos : ∀ k : Fin n, 0 < X k k := fun k ↦ by
        obtain ⟨h1, h2⟩ := (hasPosConeDiag_def X).mp hXpos
        rcases lt_trichotomy k k.rev with hlt' | heq' | hgt'
        · exact lt_of_le_of_lt (abs_nonneg _) (h1 k hlt')
        · exact h2 k heq'
        · have hX_sym : X k.rev k.rev = X k k := isCentrosymmetric_iff_apply.mp hXC k k
          exact hX_sym ▸ lt_of_le_of_lt (abs_nonneg _)
            (h1 k.rev (by simpa only [Fin.rev_rev] using hgt'))
      have hc_gt0 : ∃ r p, 0 < (qxHX X).entryAbs r p := by
        by_contra hnone; push Not at hnone
        have hzero : (qxHX X).entryAbs = 0 :=
          Matrix.ext fun r p ↦ le_antisymm (hnone r p) (entryAbs_nonneg _ r p)
        rw [show c = spectralNorm (qxHX X).entryAbs by rfl, hzero, spectralNorm_zero] at hc_pos
        exact lt_irrefl 0 hc_pos
      obtain ⟨r, p, hrp⟩ := hc_gt0
      let M_kr := (qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)
      have hMkr_pos : 0 < M_kr r p := by
        have hterm : 0 < (qxHX X).entryAbs r p * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs) p p := by
          refine mul_pos hrp ?_
          rw [kronecker_apply, entryAbs_apply, entryAbs_apply, transpose_apply, transpose_apply]
          exact mul_pos (abs_pos.mpr (ne_of_gt (hX_diag_pos p.1)))
            (abs_pos.mpr (ne_of_gt (hX_diag_pos p.2)))
        dsimp [M_kr]; rw [Matrix.mul_apply]
        exact hterm.trans_le (Finset.single_le_sum
          (f := fun q ↦ (qxHX X).entryAbs r q * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs) q p)
          (fun q _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (by
            rw [kronecker_apply]; exact mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)))
          (Finset.mem_univ p))
      have hsp_Mkr_pos : 0 < spectralNorm M_kr := by
        let ep : Fin n × Fin n → ℝ := Pi.single p (1 : ℝ)
        have he1 : ‖WithLp.toLp 2 ep‖ = 1 :=
          (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
            rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single p]
            · simp [ep]
            · intro q _ hq; simp [ep, Pi.single_eq_of_ne hq]
            · intro h; exact absurd (Finset.mem_univ p) h)
        have hnorm : M_kr r p ≤ ‖WithLp.toLp 2 (M_kr *ᵥ ep)‖ :=
          (sq_le_sq₀ hMkr_pos.le (norm_nonneg _)).mp (by
            rw [PiLp.norm_sq_eq_of_L2]
            have hr_eq : M_kr r p ^ 2 = ‖(M_kr *ᵥ ep) r‖ ^ 2 := by
              rw [Real.norm_eq_abs, sq_abs, mulVec, dotProduct, Finset.sum_eq_single p]
              · simp [ep]
              · intro q _ hq; simp [ep, Pi.single_eq_of_ne hq]
              · intro h; exact absurd (Finset.mem_univ p) h
            exact hr_eq.trans_le (Finset.single_le_sum (f := fun i ↦ ‖(M_kr *ᵥ ep) i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)))
        exact hMkr_pos.trans_le
          ((hnorm.trans (spectralNorm_mulVec_le M_kr ep)).trans_eq (by rw [he1, mul_one]))
      have hKQ_zero : frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) = 0 := by
        have hprod : spectralNorm M_kr * frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) = 0 := by
          simpa [bQuad, compMajorantB, M_kr] using hbQuad0
        exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hsp_Mkr_pos)
      have hKQ_mat : (K * Q.entryAbs)ᵀ * (K * Q.entryAbs) = 0 := by
        have heq : (K * Q.entryAbs)ᵀ * (K * Q.entryAbs) = Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs := by
          rw [transpose_mul, ← entryAbs_transpose]; simp only [Matrix.mul_assoc]
        ext i j
        have h0 := abs_apply_le_frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) i j
        rw [hKQ_zero, abs_nonpos_iff] at h0
        simpa only [heq, Matrix.zero_apply] using h0
      have hfrob_KQ0 : frobNorm (K * Q.entryAbs) = 0 :=
        sq_eq_zero_iff.mp (by rw [frobNorm_sq_eq_trace_transpose_mul, hKQ_mat, Matrix.trace_zero])
      have ha0 : a = 0 := by dsimp [a, compMajorantA]; rw [hfrob_KQ0, mul_zero]
      linarith
    have hfac_full : IsQXFactorization (A + ΔA) Qlim Xlim :=
      (isQXFactorization_def (A + ΔA) Qlim Xlim).mpr ⟨hQlim_P, hXlim_X, hXlim_pos, hfac_lim⟩
    let dQXlim : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ := (Qlim - Q, Xlim - X)
    have hdQXlim : IsQXFactorization (A + ΔA) (Q + dQXlim.1) (X + dQXlim.2) := by
      simpa only [dQXlim, add_sub_cancel] using hfac_full
    refine ⟨dQXlim, ⟨hdQXlim, hlyap_eq ▸ hZ_lim_le, h253, h254⟩, fun dQX' ⟨hdQX', _, _, _⟩ ↦ ?_⟩
    obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQXlim
    exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

/-- **Remark `(2.56)`** (repaired with entrywise absolute values on `H_X` and `Xᵀ ⊗ I_m`):
`‖|H_X|‖_2 * (‖|X|‖_2 ‖K |Q|‖_F + 2 ‖|G_X| (|Xᵀ| ⊗ I_m)‖_2 ‖K |Q|‖_F) * ε ≤ 1 / 2` implies
the quadratic condition `(2.51)` `compMajorantC X * (compMajorantA Q X K * ε +
  compMajorantB Q X K * ε ^ 2) ≤ 1 / 4`. -/
theorem componentwise_modified_cond_of_simplified_cond {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ i j, 0 ≤ K i j)
    (hsimp : spectralNorm (qxHX X).entryAbs *
      (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
        2 * spectralNorm ((qxGX Q X).entryAbs *
          (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
          frobNorm (K * Q.entryAbs)) * ε ≤ 1 / 2) :
    compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4 := by
  let a := compMajorantA Q X K; let b := compMajorantB Q X K; let c := compMajorantC X
  let s := spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K; have hc : 0 ≤ c := compMajorantC_nonneg X
  have hs : 0 ≤ s := mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)
  have hb_le : b ≤ c * s ^ 2 := compMajorantB_le_compMajorantC_mul_sq Q X hK
  let x : ℝ := 2 * c * a * ε; let y : ℝ := c * s * ε
  have hx : 0 ≤ x := (by positivity); have hy : 0 ≤ y := (by positivity)
  have hxy : x + y ≤ 1 / 2 := by
    have heq : x + y = spectralNorm (qxHX X).entryAbs *
        (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
          2 * spectralNorm ((qxGX Q X).entryAbs *
            (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
            frobNorm (K * Q.entryAbs)) * ε := by
      dsimp [x, y, a, c, s, compMajorantA, compMajorantC]; ring
    linarith
  have h2y_le_one : 2 * y ≤ 1 := (by linarith)
  have h2y_sq_le : (2 * y) ^ 2 ≤ 2 * y := by nlinarith
  have h4 : 4 * (c * (a * ε + b * ε ^ 2)) ≤ 2 * x + (2 * y) ^ 2 := by
    have hb_term : 4 * c * b * ε ^ 2 ≤ 4 * c * (c * s ^ 2) * ε ^ 2 := by gcongr
    linarith [show 4 * (c * (a * ε + b * ε ^ 2)) = 4 * c * a * ε + 4 * c * b * ε ^ 2 by ring,
      show 2 * x + (2 * y) ^ 2 = 4 * c * a * ε + 4 * c * (c * s ^ 2) * ε ^ 2 by
        dsimp [x, y]; ring]
  linarith

/-- **Remark `(2.57)`**: explicit first-order perturbation bound with quadratic remainder
`frobNorm ΔX ≤ compMajorantA Q X K * ε + C_rem * ε ^ 2` deduced from `(2.52)` under `(2.51)`. -/
theorem frobNorm_deltaX_le_first_order_of_componentwise_modified {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) ≤ 1 / 4) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          compMajorantA Q X K * ε +
            (compMajorantB Q X K +
              4 * compMajorantC X *
                (compMajorantA Q X K + compMajorantB Q X K * ε) ^ 2) * ε ^ 2 := by
  let a := compMajorantA Q X K; let b := compMajorantB Q X K; let c := compMajorantC X
  let v := a * ε + b * ε ^ 2
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K
  have hb : 0 ≤ b := compMajorantB_nonneg Q X K
  have hc : 0 ≤ c := compMajorantC_nonneg X
  have hv : 0 ≤ v := add_nonneg (mul_nonneg ha hcomp.nonneg_eps) (mul_nonneg hb (sq_nonneg _))
  obtain ⟨dQX, ⟨hdQX, h252, h253, h254⟩, huniq⟩ :=
    existsUnique_qx_perturbation_componentwise_modified hQX hΔA hcomp hcond
  have hlyap_first : lyapunovRoot v c ≤ v + 4 * c * v ^ 2 := by
    rw [lyapunovRoot_def]
    have h4cv : 4 * c * v ≤ 1 := by linarith [show c * v ≤ 1 / 4 from hcond]
    let s := Real.sqrt (1 - 4 * c * v)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - 4 * c * v := Real.sq_sqrt (by linarith)
    have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h1_sub_s : 1 - s ≤ 4 * c * v := by
      nlinarith [show (1 - s) * (1 + s) = 4 * c * v by nlinarith]
    rw [div_le_iff₀ (by linarith)]
    calc 2 * v = v + v * (1 - s) + v * s := by ring
      _ ≤ v + v * (4 * c * v) + v * s := by nlinarith
      _ ≤ v + v * (4 * c * v) + (v + 4 * c * v ^ 2) * s := by
          nlinarith [mul_nonneg (mul_nonneg zero_le_four hc) (sq_nonneg v)]
      _ = (v + 4 * c * v ^ 2) * (1 + s) := by ring
  refine ⟨dQX, ⟨hdQX, h252.trans (hlyap_first.trans_eq (by dsimp [v]; ring))⟩,
    fun dQX' ⟨hdQX', _⟩ ↦ huniq dQX' ⟨hdQX', by
      obtain ⟨_, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
      rw [add_left_cancel hXeq]; exact h252, h253, h254⟩⟩

/-- **Remark `(2.58)`–`(2.59)`**: for all rectangular and square dimensions `m ≥ n`, under
`skeelCond X * frobNorm (K * Q.entryAbs) * ε ≤ Real.sqrt (3 / 2) - 1` (`(2.59)`), the perturbed
factor `ΔX` satisfies `(2.58)`. -/
theorem existsUnique_qx_perturbation_componentwise_refined {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : skeelCond X * frobNorm (K * Q.entryAbs) * ε ≤ Real.sqrt (3 / 2) - 1) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          (Real.sqrt 6 + Real.sqrt 3) *
            (⨅ D : CentroPosDiag n,
              Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                spectralNorm (D.toMatrix⁻¹ * X) *
                spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) *
            frobNorm (K * Q.entryAbs) * ε := by
  obtain ⟨dQX, ⟨hdQX, _, hX_bound, _⟩, huniq⟩ := existsUnique_qx_perturbation_componentwise
    hQX hΔA hcomp (by
      have hcomm : frobNorm (K * Q.entryAbs) * skeelCond X * ε =
          skeelCond X * frobNorm (K * Q.entryAbs) * ε := by ring
      linarith)
  have hinf_eq :
      (⨅ D : CentroPosDiag n, Real.sqrt (1 + D.centroDiagSpread ^ 2) *
        spectralNorm (D.toMatrix⁻¹ * X) * spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) =
      (⨅ D : CentroPosDiag n, Real.sqrt (1 + D.centroDiagSpread ^ 2) *
        spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
        spectralNorm (D.toMatrix⁻¹ * X)) := iInf_congr fun D ↦ by ring
  refine ⟨dQX, ⟨hdQX, by rw [hinf_eq, add_comm (Real.sqrt 6) (Real.sqrt 3)]; exact hX_bound⟩,
    fun dQX' ⟨hdQX', _⟩ ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

end Theorem24AndRemarks

/-! ### 4. Genuine source discrepancy counterexamples (`arXiv:2502.04698v1` Section 2.3) -/

section SourceErrata

private lemma isPosConeDiag_smul_one_fin4 {c : ℝ} (hc : 0 < c) :
    HasPosConeDiag (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  rw [hasPosConeDiag_def]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> simp [Fin.rev] at hi
    all_goals simp [hc]
  · fin_cases i <;> simp [Fin.rev] at hi

/-- **Erratum 1 (Theorem 2.8, equation `(2.39)`)**: the hypotheses of Theorem 2.1
(`spectralNorm (ΔA * A.pinv) < 1`) together with `(2.38)` (`IsComponentwisePerturbation A ΔA K ε`)
do **not** imply `(2.39)`
`frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε < 1 / (√6 + 2)`.
On `Fin 4` with `A = (1 / 1000 : ℝ) • 1`, `Q = 1`, `X = (1 / 1000 : ℝ) • 1`, `K = 1`,
`ε = 1 / 10`, and `ΔA = ε • A`, Theorem 2.1 and `(2.38)` hold while the LHS of `(2.39)` is
`200 > 1 / (√6 + 2)`. -/
theorem erratum_thm23_cond239_counterexample :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := (1 / 1000 : ℝ) • 1
    let A : Matrix (Fin 4) (Fin 4) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ε : ℝ := 1 / 10
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := ε • A
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      spectralNorm (ΔA * A.pinv) < 1 ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      1 / (Real.sqrt 6 + 2) <
        frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε := by
  intro Q X A K ε ΔA
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, isXMatrix_one.smul _, isPosConeDiag_smul_one_fin4 (by norm_num), rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := hQX.isCentrosymmetric.smul ε
  have hXinv : X⁻¹ = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    Matrix.inv_eq_right_inv (by dsimp [X]; rw [smul_mul_smul, Matrix.one_mul]; norm_num)
  have hApinv : A.pinv = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hQX.pinv_eq, hXinv]; dsimp [Q]; rw [transpose_one, Matrix.mul_one]
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    have hprod : ΔA * A.pinv = (1 / 10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      dsimp [ΔA, A, Q, X, ε]; rw [hApinv, Matrix.one_mul, smul_smul, smul_mul_smul, Matrix.one_mul]
      norm_num
    rw [hprod, spectralNorm_smul, spectralNorm_one]; norm_num
  have hcomp : IsComponentwisePerturbation A ΔA K ε := by
    rw [isComponentwisePerturbation_def]
    refine ⟨by norm_num, fun i j ↦ by by_cases h : i = j <;> simp [K, h], fun i j ↦ ?_⟩
    have hA_abs : A.entryAbs = A := by
      dsimp [A, Q, X]; rw [Matrix.one_mul]; ext r c; by_cases h : r = c <;> simp [h]
    have hΔA_abs : ΔA.entryAbs = ΔA := by
      dsimp [ΔA, A, Q, X, ε]; rw [Matrix.one_mul, smul_smul]
      ext r c; by_cases h : r = c <;> simp [h]
    rw [hΔA_abs, hA_abs]; dsimp [ΔA, K]; rw [Matrix.one_mul]
  have hviol : 1 / (Real.sqrt 6 + 2) <
      frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε := by
    have hX_abs : X.entryAbs = X := by dsimp [X]; ext r c; by_cases h : r = c <;> simp [h]
    have hXinv_abs : X⁻¹.entryAbs = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [hXinv]; ext r c; by_cases h : r = c <;> simp [h]
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def, hX_abs, hXinv_abs]; dsimp [X]; rw [smul_mul_smul, Matrix.one_mul]; norm_num
    have h4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hfrob : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) = 2000 := by
      dsimp [Q, K]
      rw [transpose_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, hXinv_abs, frobNorm_smul,
        frobNorm_one, h4]
      norm_num
    rw [hfrob, hskeel, div_lt_iff₀ (by positivity)]
    have : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
    dsimp [ε]; linarith
  exact ⟨hQX, hΔAC, hpert, hcomp, hviol⟩

/-- **Erratum 2 (Theorem 2.8, equation `(2.40)`)**: the stated bound `(2.40)` omits the factor
`‖D_n⁻¹ X‖_2` inside the infimum over `D_n ∈ 𝔻_n`. Taking `A = Q = X = K = 1` on `Fin 4` and
`ΔA = (1 / 100 : ℝ) • 1`, the infimum over `D_n = c • 1` (`c → 0⁺`) in `(2.40)` equals `0`,
whereas the unique perturbed `X`-factor satisfies `frobNorm ΔX = 1 / 50 > 0`. -/
theorem erratum_thm23_bound240_counterexample :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let A : Matrix (Fin 4) (Fin 4) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ε : ℝ := 1 / 100
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := ε • 1
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε < 1 / (Real.sqrt 6 + 2) ∧
      ∃ dQX : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          (⨅ D : CentroPosDiag 4,
            spectralNorm (X.entryAbs * X⁻¹ * D.toMatrix) *
              (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
                (Real.sqrt 3 - Real.sqrt 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)) * ε /
              (Real.sqrt 2 - 1)) < frobNorm dQX.2 := by
  intro Q X A K ε ΔA
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, isXMatrix_one,
       by simpa only [one_smul] using isPosConeDiag_smul_one_fin4 zero_lt_one, rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := isCentrosymmetric_one.smul ε
  have hcomp : IsComponentwisePerturbation A ΔA K ε := by
    rw [isComponentwisePerturbation_def]
    refine ⟨by norm_num, fun i j ↦ by by_cases h : i = j <;> simp [K, h], fun i j ↦ ?_⟩
    have hA_abs : A.entryAbs = 1 := by dsimp [A, Q, X]; rw [Matrix.one_mul, entryAbs_one]
    have hΔA_abs : ΔA.entryAbs = ΔA := by
      dsimp [ΔA, ε]; ext r c; by_cases h : r = c <;> simp [h]
    rw [hΔA_abs, hA_abs]; dsimp [ΔA, K]; rw [Matrix.one_mul]
  have h4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hfrob_Q : frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) = 2 := by
    dsimp [Q, K]; rw [transpose_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, frobNorm_one, h4]
  have hcond239 : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε <
      1 / (Real.sqrt 6 + 2) := by
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def]; dsimp [X]; rw [inv_one, entryAbs_one, Matrix.mul_one, spectralNorm_one]
    have hfrob : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) = 2 := by
      dsimp [Q, K, X]; rw [transpose_one, inv_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul,
        frobNorm_one, h4]
    rw [hfrob, hskeel, lt_div_iff₀ (by positivity)]
    have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ε]; linarith
  let dQX : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ := (0, (1 / 100 : ℝ) • 1)
  have hdQX : IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
    have hX_new : X + dQX.2 = (101 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, dQX]
    have hA_new : A + ΔA = (Q + dQX.1) * (X + dQX.2) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, ΔA, Q, X, dQX, ε, Matrix.mul_apply, Fin.sum_univ_four]
    refine (isQXFactorization_def (A + ΔA) (Q + dQX.1) (X + dQX.2)).mpr ?_
    rw [add_zero, hX_new]
    exact ⟨isPerplecticCols_one, isXMatrix_one.smul _,
      isPosConeDiag_smul_one_fin4 (by norm_num), hA_new.trans (by rw [add_zero, hX_new])⟩
  have hdX_norm : frobNorm dQX.2 = 1 / 50 := by
    dsimp [dQX]; rw [frobNorm_smul, frobNorm_one, h4]; norm_num
  have h21 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have h32 : 0 ≤ Real.sqrt 3 - Real.sqrt 2 :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))
  let g : CentroPosDiag 4 → ℝ := fun D ↦
    spectralNorm (X.entryAbs * X⁻¹ * D.toMatrix) *
      (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
          frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
        (Real.sqrt 3 - Real.sqrt 2) *
          frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)) * ε /
      (Real.sqrt 2 - 1)
  have hg_nn : ∀ D : CentroPosDiag 4, 0 ≤ g D := fun D ↦ div_nonneg (mul_nonneg (mul_nonneg
    (spectralNorm_nonneg _) (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))
      (mul_nonneg h32 (frobNorm_nonneg _)))) (by norm_num [ε])) h21.le
  have hinf_eq_zero : (⨅ D : CentroPosDiag 4, g D) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (le_ciInf hg_nn)
    rw [zero_add]
    let M : ℝ := (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1)
    have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (by linarith) (by norm_num [ε])) h21.le
    let c : ℝ := δ / (M + 1)
    have hc_pos : 0 < c := div_pos hδ (by linarith)
    let Dc : CentroPosDiag 4 := ⟨fun _ ↦ c, fun _ ↦ hc_pos, fun _ ↦ rfl⟩
    have hDc_mat : Dc.toMatrix = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; by_cases h : i = j <;> simp [Dc, CentroPosDiag.toMatrix_apply, h]
    have hDc_spr : Dc.centroDiagSpread ≤ 1 := by
      rw [CentroPosDiag.centroDiagSpread_def]
      refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨i, j, _, rfl⟩); exacts [zero_le_one, by dsimp [Dc]; rw [div_self hc_pos.ne']]
    have hspec : spectralNorm (X.entryAbs * X⁻¹ * Dc.toMatrix) = c := by
      dsimp [X]; rw [inv_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, hDc_mat,
        spectralNorm_smul, spectralNorm_one, abs_of_pos hc_pos, mul_one]
    have hsqrt_le : Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_two, by nlinarith [Dc.centroDiagSpread_nonneg]⟩
    have hDc_val : g Dc ≤ M * c := by
      dsimp [g, M]; rw [hspec, hfrob_Q]
      calc c * (Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
              (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1)
          ≤ c * (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1) := by
            gcongr
        _ = (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1) * c := by ring
    have hMc_le : M * c ≤ δ := by
      dsimp [c]; rw [show M * (δ / (M + 1)) = (M / (M + 1)) * δ by ring]
      exact mul_le_of_le_one_left hδ.le ((div_le_one (by linarith)).mpr (by linarith))
    exact (ciInf_le ⟨0, fun _ ⟨D, hD⟩ ↦ hD ▸ hg_nn D⟩ Dc).trans (hDc_val.trans hMc_le)
  refine ⟨hQX, hΔAC, hcomp, hcond239, dQX, hdQX, ?_⟩
  change (⨅ D : CentroPosDiag 4, g D) < frobNorm dQX.2
  rw [hinf_eq_zero, hdX_norm]; norm_num

/-- **Erratum 3 (Theorem 2.8, rectangular `(2.41)`–`(2.42)`)**: when `m > n` (`m = 4, n = 2`),
taking `Q = [e_0, e_3] ∈ ℝ^{4 × 2}`, `X = I_2`, `A = Q * X`, `K` supported in rows `{1, 2}`
(`K 1 0 = 1`, `K 2 3 = 1`), `ε = 1 / 10`, and `ΔA = ε • (K * A)` gives
`Qᵀ.entryAbs * K * Q.entryAbs = 0`, so the stated right-hand sides of `(2.41)` and `(2.42)`
vanish, while the unique perturbed factors satisfy `frobNorm ΔX > 0` and `frobNorm ΔQ > 0`. -/
theorem erratum_thm23_rect_bound241_242_counterexample :
    let Q : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 4) (Fin 2) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
    let ε : ℝ := 1 / 10
    let ΔA : Matrix (Fin 4) (Fin 2) ℝ := ε • (K * A)
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      frobNorm (K * Q.entryAbs) * skeelCond X * ε < 1 / (Real.sqrt 6 + 2) ∧
      frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) = 0 ∧
      ∃ dQX : Matrix (Fin 4) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          0 < frobNorm dQX.2 ∧ 0 < frobNorm dQX.1 := by
  intro Q X A K ε ΔA
  have hQC : IsCentrosymmetric Q := isCentrosymmetric_iff_apply.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Q, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩, isXMatrix_one,
       (hasPosConeDiag_def X).mpr ⟨fun i hi ↦ by fin_cases i <;> simp [X, Fin.rev] at hi ⊢,
         fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩, rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := isCentrosymmetric_iff_apply.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [ΔA, A, Q, X, K, ε, Fin.rev, Matrix.mul_apply, Fin.sum_univ_four]
  have hcomp : IsComponentwisePerturbation A ΔA K ε :=
    (isComponentwisePerturbation_def _ _ _ _).mpr ⟨by norm_num,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [K],
      fun i j ↦ by fin_cases i <;> fin_cases j <;>
        norm_num [ΔA, A, Q, X, K, ε, Matrix.mul_apply, Fin.sum_univ_four]⟩
  have hQKtQ : Qᵀ.entryAbs * K * Q.entryAbs = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, K, Matrix.mul_apply, Fin.sum_univ_four]
  have hcond239 : frobNorm (K * Q.entryAbs) * skeelCond X * ε < 1 / (Real.sqrt 6 + 2) := by
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def]; dsimp [X]; rw [inv_one, entryAbs_one, Matrix.mul_one, spectralNorm_one]
    have hKQ_frob : frobNorm (K * Q.entryAbs) = Real.sqrt 2 :=
      (sq_eq_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp (by
        rw [frobNorm_sq_eq_sum, Real.sq_sqrt zero_le_two, Fin.sum_univ_four, Fin.sum_univ_two]
        norm_num [Q, K, Matrix.mul_apply, Fin.sum_univ_four])
    rw [hKQ_frob, hskeel, lt_div_iff₀ (by positivity)]
    have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ε]; nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 6]
  let s : ℝ := Real.sqrt 101 / 10
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 101 / 100 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let Q' : Matrix (Fin 4) (Fin 2) ℝ := s⁻¹ • (A + ΔA)
  let X' : Matrix (Fin 2) (Fin 2) ℝ := s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hQ'O : Q'ᵀ * Q' = 1 := by
    ext i j; dsimp [Q']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow, hs_sq]
    fin_cases i <;> fin_cases j <;>
      norm_num [A, ΔA, Q, X, K, ε, Matrix.mul_apply, Fin.sum_univ_four]
  have hQX' : IsQXFactorization (A + ΔA) Q' X' :=
    (isQXFactorization_def (A + ΔA) Q' X').mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
        ⟨(hQX.isCentrosymmetric.add hΔAC).smul s⁻¹, hQ'O⟩,
       isXMatrix_one.smul s, (hasPosConeDiag_def X').mpr
         ⟨fun i hi ↦ by fin_cases i <;> simp [X', Fin.rev, hs_pos] at hi ⊢,
          fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩,
       by dsimp [Q', X']; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ hs_pos.ne', one_smul, Matrix.mul_one]⟩
  let dQX : Matrix (Fin 4) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ := (Q' - Q, X' - X)
  have hdQX : IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
    simpa only [dQX, add_sub_cancel] using hQX'
  have hdX_pos : 0 < frobNorm dQX.2 :=
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (frobNorm_eq_zero_iff.not.mpr fun h0 ↦ by
      have h00 : dQX.2 0 0 = 0 := by rw [h0]; rfl
      dsimp [dQX, X', X] at h00
      simp only [Matrix.one_apply, ↓reduceIte, mul_one] at h00
      have hs1_sq : s ^ 2 = 1 := by rw [sub_eq_zero.mp h00]; norm_num
      linarith))
  have hdQ_pos : 0 < frobNorm dQX.1 :=
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (frobNorm_eq_zero_iff.not.mpr fun h0 ↦ by
      have h10 : dQX.1 1 0 = 0 := by rw [h0]; rfl
      dsimp [dQX, Q', A, ΔA, Q, X, K, ε] at h10
      norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h10; exact hs_pos.ne' h10))
  exact ⟨hQX, hΔAC, hcomp, hcond239, by rw [hQKtQ, frobNorm_zero], dQX, hdQX, hdX_pos, hdQ_pos⟩

/-- **Erratum 4 (Remark `(2.56)`)**: omitting the entrywise absolute values on `H_X` and `Xᵀ ⊗ I_m`
in `(2.56)` invalidates the implication `(2.56) → (2.51)`. On `Fin 2` with `Q = 1`,
`X = !![1, -99/100; -99/100, 1]`, `K = 1`, and `ε = 1 / 6000`, the un-absoluted left-hand side of
`(2.56)` is strictly less than `1 / 2`, whereas the left-hand side of `(2.51)` is strictly
greater than `1 / 4`. -/
theorem erratum_remark256_unabs_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -(99 / 100)], ![-(99 / 100), 1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Q * X
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ε : ℝ := 1 / 6000
    IsQXFactorization A Q X ∧
      spectralNorm (qxHX X) *
        (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            frobNorm (K * Q.entryAbs)) * ε < 1 / 2 ∧
      1 / 4 < compMajorantC X *
        (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) := by
  intro Q X A K ε
  have hXC : IsCentrosymmetric X := isCentrosymmetric_iff_apply.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [X, Fin.rev]
  have hXD : IsDoubleCone X := (isDoubleCone_def X).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [coneDepth_def, Fin.rev] at hij
  have hXpos : HasPosConeDiag X := (hasPosConeDiag_def X).mpr
    ⟨fun i hi ↦ by fin_cases i <;> simp [X, Fin.rev] at hi ⊢; norm_num,
     fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, (isXMatrix_def X).mpr ⟨hXC, hXD⟩, hXpos, rfl⟩
  have hXinv : X⁻¹ =
      Matrix.of ![![(10000 / 199 : ℝ), 9900 / 199], ![9900 / 199, 10000 / 199]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, Matrix.mul_apply, Fin.sum_univ_two])
  have hKQ_frob : frobNorm (K * Q.entryAbs) = Real.sqrt 2 := by
    dsimp [K, Q]; rw [entryAbs_one, Matrix.one_mul, frobNorm_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hXabs_spec : spectralNorm X.entryAbs ≤ 2 := by
    rw [spectralNorm_le_iff (by norm_num)]; intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mulVec, dotProduct, entryAbs_apply, X,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcone2 : ∀ ij : Fin 2 × Fin 2, coneDepth ij.2 ≤ coneDepth ij.1 := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp [coneDepth_def]
  let e : DoubleConeIdx 2 ≃ Fin 2 × Fin 2 := Equiv.subtypeUnivEquiv hcone2
  have hHX_spec : spectralNorm (qxHX X) ≤ 80 := by
    refine (spectralNorm_le_frobNorm _).trans ((sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_)
    rw [frobNorm_sq_eq_sum, Fintype.sum_equiv e (fun x ↦ ∑ j, qxHX X x j ^ 2)
      (fun c ↦ ∑ j, qxHX X (e.symm c) j ^ 2) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
      qxHX_def, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply, kronecker_apply,
      Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
    rw [hXinv]; norm_num [X]
  have hGX_unabs_spec :
      spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≤ 10 := by
    refine (spectralNorm_le_frobNorm _).trans ((sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_)
    rw [frobNorm_sq_eq_sum, Fintype.sum_equiv e
      (fun x ↦ ∑ j, (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) x j ^ 2)
      (fun c ↦ ∑ j, (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) (e.symm c) j ^ 2)
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
      qxGX_def, Matrix.mul_kroneckerComm, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply,
      kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
    rw [hXinv]; norm_num [Q, X]
  have hunabs_lt : spectralNorm (qxHX X) *
      (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
        2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          frobNorm (K * Q.entryAbs)) * ε < 1 / 2 := by
    rw [hKQ_frob]
    have h1 : spectralNorm (qxHX X) *
        (spectralNorm X.entryAbs * Real.sqrt 2 +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            Real.sqrt 2) * ε ≤ 80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000) := by
      have _ := spectralNorm_nonneg (qxHX X); have _ := Real.sqrt_nonneg 2
      have _ := spectralNorm_nonneg X.entryAbs
      have _ := spectralNorm_nonneg (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      dsimp [ε]; gcongr
    have h2 : 80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000) < 1 / 2 := by
      refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
      have : (80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000)) ^ 2 =
          (22 / 75) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      rw [this, Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_le_of_lt h1 h2
  have hfrob_le_two_spec : ∀ M : Matrix (DoubleConeIdx 2) (Fin 2 × Fin 2) ℝ,
      frobNorm M ≤ 2 * spectralNorm M := fun M ↦ by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg zero_le_two (spectralNorm_nonneg _))).mp ?_
    rw [frobNorm_sq_eq_sum, Finset.sum_comm]
    have hcol : ∀ j : Fin 2 × Fin 2, ∑ i : DoubleConeIdx 2, M i j ^ 2 ≤ spectralNorm M ^ 2 := by
      intro j; let ej : Fin 2 × Fin 2 → ℝ := fun k ↦ if k = j then 1 else 0
      have he1 : ‖WithLp.toLp 2 ej‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [PiLp.norm_sq_eq_of_L2]; simp [ej])
      have hsq : ∑ i : DoubleConeIdx 2, M i j ^ 2 = ‖WithLp.toLp 2 (M *ᵥ ej)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [ej, mulVec, dotProduct]
      rw [hsq]; exact (sq_le_sq₀ (norm_nonneg _) (spectralNorm_nonneg _)).mpr
        (by simpa [he1] using spectralNorm_mulVec_le M ej)
    calc ∑ j : Fin 2 × Fin 2, ∑ i : DoubleConeIdx 2, M i j ^ 2
        ≤ ∑ _j : Fin 2 × Fin 2, spectralNorm M ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (2 * spectralNorm M) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hcompC_ge : 25 ≤ compMajorantC X := by
    rw [compMajorantC_def]
    have hfrob_ge : 50 ≤ frobNorm (qxHX X).entryAbs :=
      (sq_le_sq₀ (by norm_num) (frobNorm_nonneg _)).mp (by
        rw [frobNorm_sq_eq_sum, Fintype.sum_equiv e (fun x ↦ ∑ j, (qxHX X).entryAbs x j ^ 2)
          (fun c ↦ ∑ j, (qxHX X).entryAbs (e.symm c) j ^ 2) (fun _ ↦ rfl)]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
          entryAbs_apply, sq_abs, qxHX_def, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply,
          kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
        rw [hXinv]; norm_num [X])
    linarith [hfrob_le_two_spec (qxHX X).entryAbs]
  have hcompA_ge : 70 * Real.sqrt 2 ≤ compMajorantA Q X K := by
    rw [compMajorantA_def, hKQ_frob]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    let M := (qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hfrob_ge : 140 ≤ frobNorm M :=
      (sq_le_sq₀ (by norm_num) (frobNorm_nonneg _)).mp (by
        rw [frobNorm_sq_eq_sum, Fintype.sum_equiv e (fun x ↦ ∑ j, M x j ^ 2)
          (fun c ↦ ∑ j, M (e.symm c) j ^ 2) (fun _ ↦ rfl)]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply, M,
          qxGX_def, Matrix.mul_kroneckerComm, Matrix.mul_apply, entryAbs_apply, xvecMatrix_apply,
          upxMatrix_apply, kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def,
          Fin.rev]
        rw [hXinv]; norm_num [Q, X])
    linarith [hfrob_le_two_spec M]
  have hquad_gt : 1 / 4 < compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) := by
    have hb_nn : 0 ≤ compMajorantB Q X K * ε ^ 2 :=
      mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _)
    have h1 : 25 * ((70 * Real.sqrt 2) * (1 / 6000)) ≤
        compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) :=
      mul_le_mul hcompC_ge (by dsimp [ε] at hb_nn ⊢; linarith) (by positivity)
        (compMajorantC_nonneg X)
    have h2 : 1 / 4 < 25 * ((70 * Real.sqrt 2) * (1 / 6000)) := by
      refine (sq_lt_sq₀ (by norm_num) (by positivity)).mp ?_
      rw [show (25 * ((70 * Real.sqrt 2) * (1 / 6000))) ^ 2 =
        (7 / 24) ^ 2 * Real.sqrt 2 ^ 2 by ring, Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_lt_of_le h2 h1
  exact ⟨hQX, hunabs_lt, hquad_gt⟩

end SourceErrata

end Papers.arxiv_2502_04698
