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

/-!
# Component-wise Perturbation Bounds (Theorem 2.8) for the QX Decomposition

This module formalizes the first half of Section 2.3 (`arXiv:2502.04698v1`, equations
`(2.38)`–`(2.49)`): the component-wise perturbation model `(2.38)` and Theorem 2.8 via the
refined matrix-equation approach under standard Lean axioms. Theorem
2.9 (`(2.50)`–`(2.55)`), Remarks `(2.56)`–`(2.59)`, and the Section 2.3 source discrepancies
counterexamples are formalized in `Papers.arxiv_2502_04698.ComponentwiseStrongPerturbation`.

## Main declarations

- **Component-wise perturbation model `(2.38)`**:
  - `IsComponentwisePerturbation`: entrywise bound `|ΔA| ≤ ε K |A|` with `0 ≤ ε` and `0 ≤ K i j ≤ 1`
    for `K : Matrix (Fin m) (Fin m) ℝ`.
- **Theorem 2.8 (`(2.39)`–`(2.49)`)**:
  - `existsUnique_qx_perturbation_componentwise`: sharp rectangular (`m, n`) existence, global
    uniqueness, and Frobenius perturbation bounds `(2.40)`–`(2.42)` for `ΔX` and `ΔQ` in terms of
    `frobNorm (K * Q.entryAbs)`, `frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)`, and
    `skeelCond X = spectralNorm (X.entryAbs * X⁻¹.entryAbs)`.
  - `existsUnique_qx_perturbation_componentwise_square`: square (`m = n`) specialization matching
    repaired `(2.40)`, `(2.41)`, and `(2.42)` in terms of `frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)`.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 1. Component-wise perturbation model `(2.38)` and entrywise norm bounds -/

section ComponentwiseModel

/-- Component-wise perturbation model `(2.38)`: `|ΔA| ≤ ε K |A|` entrywise with `0 ≤ ε` and
`0 ≤ K i j ≤ 1` for all `i, j : Fin m`. -/
def IsComponentwisePerturbation {m n : ℕ} (A ΔA : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ (∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) ∧ ∀ i j, ΔA.entryAbs i j ≤ ε * (K * A.entryAbs) i j

/-- Definitional unfolding of `IsComponentwisePerturbation`. -/
theorem isComponentwisePerturbation_def {m n : ℕ} (A ΔA : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) :
    IsComponentwisePerturbation A ΔA K ε ↔
      0 ≤ ε ∧ (∀ i j, 0 ≤ K i j ∧ K i j ≤ 1) ∧ ∀ i j, ΔA.entryAbs i j ≤ ε * (K * A.entryAbs) i j :=
  Iff.rfl

theorem IsComponentwisePerturbation.nonneg_eps {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (h : IsComponentwisePerturbation A ΔA K ε) :
    0 ≤ ε :=
  h.1

theorem IsComponentwisePerturbation.entry_nonneg {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (h : IsComponentwisePerturbation A ΔA K ε)
    (i j : Fin m) : 0 ≤ K i j :=
  (h.2.1 i j).1

theorem IsComponentwisePerturbation.entry_le_one {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (h : IsComponentwisePerturbation A ΔA K ε)
    (i j : Fin m) : K i j ≤ 1 :=
  (h.2.1 i j).2

theorem IsComponentwisePerturbation.entryAbs_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (h : IsComponentwisePerturbation A ΔA K ε)
    (i : Fin m) (j : Fin n) : ΔA.entryAbs i j ≤ ε * (K * A.entryAbs) i j :=
  h.2.2 i j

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
  have h3 : ΔA.entryAbs i j ≤ ε * ((K * Q.entryAbs) * X.entryAbs) i j := by
    rw [← Matrix.mul_assoc] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hcomp.nonneg_eps)
  exact h3

private lemma entryAbs_mul_inv_le_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (i : Fin m) (j : Fin n) :
    (ΔA * X⁻¹).entryAbs i j ≤
      (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) i j := by
  have h1 : (ΔA * X⁻¹).entryAbs i j ≤ (ΔA.entryAbs * X⁻¹.entryAbs) i j :=
    entryAbs_mul_le ΔA X⁻¹ i j
  have h2 : (ΔA.entryAbs * X⁻¹.entryAbs) i j ≤
      ((ε • ((K * Q.entryAbs) * X.entryAbs)) * X⁻¹.entryAbs) i j :=
    mul_entry_le_mul_of_nonneg_right (entryAbs_le_mul_of_qx hQX hcomp) (entryAbs_nonneg X⁻¹) i j
  have h3 : ((ε • ((K * Q.entryAbs) * X.entryAbs)) * X⁻¹.entryAbs) i j =
      (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) i j := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  exact h1.trans (h2.trans_eq h3)

private lemma frobNorm_mul_inv_le_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) :
    frobNorm (ΔA * X⁻¹) ≤ frobNorm (K * Q.entryAbs) * skeelCond X * ε := by
  calc frobNorm (ΔA * X⁻¹)
      ≤ frobNorm (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) :=
        frobNorm_mono_of_entryAbs_le (entryAbs_mul_inv_le_of_qx hQX hcomp)
    _ = ε * frobNorm ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs)) := by
        rw [frobNorm_smul, abs_of_nonneg hcomp.nonneg_eps]
    _ ≤ ε * (frobNorm (K * Q.entryAbs) * spectralNorm (X.entryAbs * X⁻¹.entryAbs)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
          hcomp.nonneg_eps
    _ = frobNorm (K * Q.entryAbs) * skeelCond X * ε := by
        rw [skeelCond_def]; ring

private lemma frobNorm_mul_inv_centroPosDiag_le_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (D : CentroPosDiag n) :
    frobNorm (ΔA * X⁻¹ * D.toMatrix) ≤
      spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
        frobNorm (K * Q.entryAbs) * ε := by
  have hDnn : ∀ r c, 0 ≤ D.toMatrix r c := fun r c ↦ by
    rw [← D.entryAbs_toMatrix]; exact entryAbs_nonneg D.toMatrix r c
  have hentry : ∀ i j, (ΔA * X⁻¹ * D.toMatrix).entryAbs i j ≤
      (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) i j := by
    intro i j
    have h1 : (ΔA * X⁻¹ * D.toMatrix).entryAbs i j ≤
        ((ΔA * X⁻¹).entryAbs * D.toMatrix) i j := by
      simpa only [D.entryAbs_toMatrix] using entryAbs_mul_le (ΔA * X⁻¹) D.toMatrix i j
    have h2 : ((ΔA * X⁻¹).entryAbs * D.toMatrix) i j ≤
        ((ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) * D.toMatrix) i j :=
      mul_entry_le_mul_of_nonneg_right (entryAbs_mul_inv_le_of_qx hQX hcomp) hDnn i j
    have h3 : ((ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) * D.toMatrix) i j =
        (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) i j := by
      rw [Matrix.smul_mul, Matrix.mul_assoc]
    exact h1.trans (h2.trans_eq h3)
  calc frobNorm (ΔA * X⁻¹ * D.toMatrix)
      ≤ frobNorm (ε • ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) :=
        frobNorm_mono_of_entryAbs_le hentry
    _ = ε * frobNorm ((K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) := by
        rw [frobNorm_smul, abs_of_nonneg hcomp.nonneg_eps]
    _ ≤ ε * (frobNorm (K * Q.entryAbs) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
          hcomp.nonneg_eps
    _ = spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          frobNorm (K * Q.entryAbs) * ε := by ring

private lemma entryAbs_transpose_mul_inv_le_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (i j : Fin n) :
    (Qᵀ * ΔA * X⁻¹).entryAbs i j ≤
      (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) i j := by
  have h1 : (Qᵀ * ΔA * X⁻¹).entryAbs i j ≤ ((Qᵀ * ΔA).entryAbs * X⁻¹.entryAbs) i j :=
    entryAbs_mul_le (Qᵀ * ΔA) X⁻¹ i j
  have hq : ∀ r c, (Qᵀ * ΔA).entryAbs r c ≤
      (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * X.entryAbs)) r c := by
    intro r c
    have hq1 : (Qᵀ * ΔA).entryAbs r c ≤ (Qᵀ.entryAbs * ΔA.entryAbs) r c :=
      entryAbs_mul_le Qᵀ ΔA r c
    have hq2 : (Qᵀ.entryAbs * ΔA.entryAbs) r c ≤
        (Qᵀ.entryAbs * (ε • ((K * Q.entryAbs) * X.entryAbs))) r c :=
      mul_entry_le_mul_of_nonneg_left (entryAbs_nonneg Qᵀ) (entryAbs_le_mul_of_qx hQX hcomp) r c
    have hq3 : (Qᵀ.entryAbs * (ε • ((K * Q.entryAbs) * X.entryAbs))) r c =
        (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * X.entryAbs)) r c := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact hq1.trans (hq2.trans_eq hq3)
  have h2 : ((Qᵀ * ΔA).entryAbs * X⁻¹.entryAbs) i j ≤
      ((ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * X.entryAbs)) * X⁻¹.entryAbs) i j :=
    mul_entry_le_mul_of_nonneg_right hq (entryAbs_nonneg X⁻¹) i j
  have h3 : ((ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * X.entryAbs)) * X⁻¹.entryAbs) i j =
      (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) i j := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  exact h1.trans (h2.trans_eq h3)

private lemma frobNorm_transpose_mul_inv_le_square_of_qx {n : ℕ}
    {A Q X ΔA K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) :
    frobNorm (Qᵀ * ΔA * X⁻¹) ≤
      frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by
  calc frobNorm (Qᵀ * ΔA * X⁻¹)
      ≤ frobNorm (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) :=
        frobNorm_mono_of_entryAbs_le (entryAbs_transpose_mul_inv_le_of_qx hQX hcomp)
    _ = ε * frobNorm ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs)) := by
        rw [frobNorm_smul, abs_of_nonneg hcomp.nonneg_eps]
    _ ≤ ε * (frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
          hcomp.nonneg_eps
    _ = frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by
        rw [skeelCond_def]; ring

private lemma frobNorm_transpose_mul_inv_centroPosDiag_le_of_qx {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (D : CentroPosDiag n) :
    frobNorm (Qᵀ * ΔA * X⁻¹ * D.toMatrix) ≤
      spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
        frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * ε := by
  have hDnn : ∀ r c, 0 ≤ D.toMatrix r c := fun r c ↦ by
    rw [← D.entryAbs_toMatrix]; exact entryAbs_nonneg D.toMatrix r c
  have hentry : ∀ i j, (Qᵀ * ΔA * X⁻¹ * D.toMatrix).entryAbs i j ≤
      (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) *
        (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) i j := by
    intro i j
    have h1 : (Qᵀ * ΔA * X⁻¹ * D.toMatrix).entryAbs i j ≤
        ((Qᵀ * ΔA * X⁻¹).entryAbs * D.toMatrix) i j := by
      simpa only [D.entryAbs_toMatrix] using entryAbs_mul_le (Qᵀ * ΔA * X⁻¹) D.toMatrix i j
    have h2 : ((Qᵀ * ΔA * X⁻¹).entryAbs * D.toMatrix) i j ≤
        ((ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) *
          D.toMatrix) i j :=
      mul_entry_le_mul_of_nonneg_right (entryAbs_transpose_mul_inv_le_of_qx hQX hcomp) hDnn i j
    have h3 : ((ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs))) *
          D.toMatrix) i j =
        (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) *
          (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) i j := by
      rw [Matrix.smul_mul, Matrix.mul_assoc]
    exact h1.trans (h2.trans_eq h3)
  calc frobNorm (Qᵀ * ΔA * X⁻¹ * D.toMatrix)
      ≤ frobNorm
          (ε • ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix))) :=
        frobNorm_mono_of_entryAbs_le hentry
    _ = ε * frobNorm
          ((Qᵀ.entryAbs * K * Q.entryAbs) * (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) := by
        rw [frobNorm_smul, abs_of_nonneg hcomp.nonneg_eps]
    _ ≤ ε * (frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
          hcomp.nonneg_eps
    _ = spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * ε := by ring

end ComponentwiseModel

/-! ### 2. Theorem 2.8 (`(2.39)`–`(2.49)`): Component-wise perturbation bounds -/

section Theorem23

/-- Rationalization identity `1 / (√6 + 2) = √(3 / 2) - 1`. -/
private lemma one_div_sqrt_six_add_two_eq : 1 / (Real.sqrt 6 + 2) = Real.sqrt (3 / 2) - 1 := by
  have h6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    have h4 : (4 : ℝ) * (3 / 2) = 6 := by norm_num
    rw [← h4, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 6 + 2 ≠ 0 := by positivity
  rw [div_eq_iff hne, h6]
  nlinarith

private lemma sqrt_three_div_two_sub_one_pos : 0 < Real.sqrt (3 / 2) - 1 := by
  have h1 : (1 : ℝ) < Real.sqrt (3 / 2) :=
    (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  linarith

private lemma sqrt_three_div_two_sub_one_lt_one : Real.sqrt (3 / 2) - 1 < 1 := by
  have h2 : Real.sqrt (3 / 2) < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma sqrt_two_mul_sqrt_three_div_two :
    Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
  rw [← Real.sqrt_mul zero_le_two]
  norm_num

private lemma sqrt_two_mul_sqrt_three :
    Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul zero_le_two]
  norm_num

/-- Equation `(2.43)`: exact Sylvester-type identity for `ΔX * X⁻¹`. -/
private lemma deltaX_mul_inv_eq_upx {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    ΔX * X⁻¹ =
      upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) +
        upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) := by
  obtain ⟨hQP, hXX, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨hQP_new, hXX_new, _, hAX_new⟩ :=
    (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX_new
  have hXU : IsUnit X := hQX.isUnit_right
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hXU
  have hΔX_X : IsXMatrix ΔX := by
    have : ΔX = (X + ΔX) - X := (add_sub_cancel_left X ΔX).symm
    rw [this]; exact hXX_new.sub hXX
  have hprod_X : IsXMatrix (ΔX * X⁻¹) := hΔX_X.mul hXX.inv
  have hgram_new : (A + ΔA)ᵀ * (A + ΔA) = (X + ΔX)ᵀ * (X + ΔX) := by
    rw [hAX_new, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q + ΔQ)ᵀ (Q + ΔQ),
      hQP_new.transpose_mul_self, Matrix.one_mul]
  have hgram_old : Aᵀ * A = Xᵀ * X := by
    rw [hAX, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X, hQP.transpose_mul_self,
      Matrix.one_mul]
  have hquad : ΔXᵀ * X + Xᵀ * ΔX =
      Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX := by
    have hexp1 : (A + ΔA)ᵀ * (A + ΔA) =
        Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hgram_old, hAX,
        transpose_mul]
      simp only [Matrix.mul_assoc]; abel
    have hexp2 : (X + ΔX)ᵀ * (X + ΔX) = Xᵀ * X + ΔXᵀ * X + Xᵀ * ΔX + ΔXᵀ * ΔX := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hexp1, hexp2] at hgram_new
    calc ΔXᵀ * X + Xᵀ * ΔX
        = (Xᵀ * X + ΔXᵀ * X + Xᵀ * ΔX + ΔXᵀ * ΔX) - Xᵀ * X - ΔXᵀ * ΔX := by abel
      _ = (Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA) - Xᵀ * X - ΔXᵀ * ΔX := by
          rw [← hgram_new]
      _ = Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX := by abel
  have hconj : ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ =
      Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ + X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ := by
    have hlhs : ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ = X⁻¹ᵀ * (ΔXᵀ * X + Xᵀ * ΔX) * X⁻¹ := by
      rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]
      have ha : X⁻¹ᵀ * (ΔXᵀ * X) * X⁻¹ = X⁻¹ᵀ * ΔXᵀ := by
        simp only [Matrix.mul_assoc]; rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
      have hb : X⁻¹ᵀ * (Xᵀ * ΔX) * X⁻¹ = ΔX * X⁻¹ := by
        have hxx : X⁻¹ᵀ * Xᵀ = 1 := by rw [← transpose_mul, X.mul_nonsing_inv hdetX, transpose_one]
        calc X⁻¹ᵀ * (Xᵀ * ΔX) * X⁻¹ = (X⁻¹ᵀ * Xᵀ) * ΔX * X⁻¹ := by simp only [Matrix.mul_assoc]
          _ = ΔX * X⁻¹ := by rw [hxx, Matrix.one_mul]
      rw [ha, hb, add_comm]
    have hrhs : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ =
        Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ + X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ := by
      have hxx : X⁻¹ᵀ * Xᵀ = 1 := by rw [← transpose_mul, X.mul_nonsing_inv hdetX, transpose_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.add_mul]
      have h1 : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹ = Qᵀ * ΔA * X⁻¹ := by
        calc X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹ = (X⁻¹ᵀ * Xᵀ) * Qᵀ * ΔA * X⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = Qᵀ * ΔA * X⁻¹ := by rw [hxx, Matrix.one_mul]
      have h2 : X⁻¹ᵀ * (ΔAᵀ * Q * X) * X⁻¹ = (Qᵀ * ΔA * X⁻¹)ᵀ := by
        rw [transpose_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]; rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
      rw [h1, h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hlhs, hquad, hrhs]
  calc ΔX * X⁻¹ = upx (ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ) := hprod_X.upx_add_transpose.symm
    _ = upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) +
          upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) := by
        rw [hconj, upx_add]

/-- Equation `(2.44)`: quadratic Frobenius inequality for `y = frobNorm (ΔX * X⁻¹)`. -/
private lemma frobNorm_deltaX_mul_inv_quad_ineq {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)) :
    frobNorm (ΔX * X⁻¹) ≤
      Real.sqrt 2 * frobNorm (ΔA * X⁻¹) +
        (1 / Real.sqrt 2) * frobNorm (ΔA * X⁻¹) ^ 2 +
        (1 / Real.sqrt 2) * frobNorm (ΔX * X⁻¹) ^ 2 := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have heq := deltaX_mul_inv_eq_upx hQX hQX_new
  have h1 : frobNorm (upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ)) ≤
      Real.sqrt 2 * frobNorm (ΔA * X⁻¹) := by
    have hq : frobNorm (Qᵀ * (ΔA * X⁻¹)) ≤ frobNorm (ΔA * X⁻¹) := by
      calc frobNorm (Qᵀ * (ΔA * X⁻¹))
          ≤ spectralNorm Qᵀ * frobNorm (ΔA * X⁻¹) :=
            frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
        _ ≤ 1 * frobNorm (ΔA * X⁻¹) := by
            rw [spectralNorm_transpose]
            exact mul_le_mul_of_nonneg_right hQP.spectralNorm_le_one (frobNorm_nonneg _)
        _ = frobNorm (ΔA * X⁻¹) := one_mul _
    rw [← Matrix.mul_assoc] at hq
    exact (frobNorm_upx_add_transpose_le (Qᵀ * ΔA * X⁻¹)).trans
      (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
  have h2 : frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹)) ≤
      (1 / Real.sqrt 2) * (frobNorm (ΔA * X⁻¹) ^ 2 + frobNorm (ΔX * X⁻¹) ^ 2) := by
    have hsym : (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_sub, transpose_mul, transpose_mul,
        transpose_transpose, transpose_transpose, transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hrew : X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ =
        (ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_mul]
      simp only [Matrix.mul_assoc]
    have hsub : frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) ≤
        frobNorm (ΔA * X⁻¹) ^ 2 + frobNorm (ΔX * X⁻¹) ^ 2 := by
      calc frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹))
          ≤ frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹)) + frobNorm ((ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) :=
            frobNorm_sub_le _ _
        _ ≤ frobNorm (ΔA * X⁻¹)ᵀ * frobNorm (ΔA * X⁻¹) +
              frobNorm (ΔX * X⁻¹)ᵀ * frobNorm (ΔX * X⁻¹) :=
            add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
        _ = frobNorm (ΔA * X⁻¹) ^ 2 + frobNorm (ΔX * X⁻¹) ^ 2 := by
            rw [frobNorm_transpose, frobNorm_transpose, sq, sq]
    calc frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹))
        ≤ (1 / Real.sqrt 2) * frobNorm (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) :=
          frobNorm_upx_le_of_isSymm hsym
      _ = (1 / Real.sqrt 2) *
            frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) := by rw [hrew]
      _ ≤ (1 / Real.sqrt 2) * (frobNorm (ΔA * X⁻¹) ^ 2 + frobNorm (ΔX * X⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
  have htri : frobNorm (ΔX * X⁻¹) ≤
      frobNorm (upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ)) +
        frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹)) := by
    rw [heq]; exact frobNorm_add_le _ _
  linarith

/-- Root-selection bound `(2.ab)`: when `η = frobNorm (ΔA * X⁻¹) ≤ √(3 / 2) - 1`, homotopy
continuity along `t ↦ A + t • ΔA` (`t ∈ [0, 1]`) selects the smaller quadratic root
`frobNorm (ΔX * X⁻¹) ≤ (1 - √(1 - 4 η - 2 η ^ 2)) / √2 ≤ 1 / √2`. -/
private lemma frobNorm_deltaX_mul_inv_le_root {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    let η : ℝ := frobNorm (ΔA * X⁻¹)
    frobNorm (ΔX * X⁻¹) ≤ (1 - Real.sqrt (1 - 4 * η - 2 * η ^ 2)) / Real.sqrt 2 ∧
      frobNorm (ΔX * X⁻¹) ≤ 1 / Real.sqrt 2 := by
  intro η
  have hη_nn : 0 ≤ η := frobNorm_nonneg _
  have hroot_choice : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (dQ : Matrix (Fin m) (Fin n) ℝ)
      (dX : Matrix (Fin n) (Fin n) ℝ),
      IsQXFactorization (A + M) (Q + dQ) (X + dX) →
      frobNorm (M * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 →
      let r := frobNorm (M * X⁻¹)
      frobNorm (dX * X⁻¹) ≤ (1 - Real.sqrt (1 - 4 * r - 2 * r ^ 2)) / Real.sqrt 2 ∨
        (1 + Real.sqrt (1 - 4 * r - 2 * r ^ 2)) / Real.sqrt 2 ≤ frobNorm (dX * X⁻¹) := by
    intro M dQ dX hQXM hr r
    have hquad := frobNorm_deltaX_mul_inv_quad_ineq hQX hQXM
    have hsq_ge : 1 - 4 * r - 2 * r ^ 2 ≤ (Real.sqrt 2 * frobNorm (dX * X⁻¹) - 1) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hmul : Real.sqrt 2 * frobNorm (dX * X⁻¹) ≤
          2 * r + r ^ 2 + frobNorm (dX * X⁻¹) ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_left hquad hpos2.le
        have hr1 : Real.sqrt 2 *
            (Real.sqrt 2 * r + 1 / Real.sqrt 2 * r ^ 2 +
              1 / Real.sqrt 2 * frobNorm (dX * X⁻¹) ^ 2) =
            Real.sqrt 2 ^ 2 * r + r ^ 2 + frobNorm (dX * X⁻¹) ^ 2 := by
          field_simp [hpos2.ne']
        rw [hr1, hs2] at hstep
        exact hstep
      nlinarith [Real.sq_sqrt zero_le_two]
    have habs : Real.sqrt (1 - 4 * r - 2 * r ^ 2) ≤
        |Real.sqrt 2 * frobNorm (dX * X⁻¹) - 1| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_ge
    rcases le_total 0 (Real.sqrt 2 * frobNorm (dX * X⁻¹) - 1) with hsign | hsign
    · rw [abs_of_nonneg hsign] at habs
      right
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      linarith
    · rw [abs_of_nonpos hsign] at habs
      left
      rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      linarith
  have hex_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        IsQXFactorization (A + t • ΔA) (Q + dQX.1) (X + dQX.2) := by
    intro t ht
    have hpert_t : spectralNorm ((t • ΔA) * A.pinv) < 1 := by
      rw [hQX.spectralNorm_mul_pinv_eq, Matrix.smul_mul, spectralNorm_smul, abs_of_nonneg ht.1]
      calc t * spectralNorm (ΔA * X⁻¹) ≤ 1 * frobNorm (ΔA * X⁻¹) :=
            mul_le_mul ht.2 (spectralNorm_le_frobNorm _) (spectralNorm_nonneg _) zero_le_one
        _ = η := one_mul _
        _ ≤ Real.sqrt (3 / 2) - 1 := hη
        _ < 1 := sqrt_three_div_two_sub_one_lt_one
    obtain ⟨dQX, hdQX, _⟩ :=
      existsUnique_perturbation_isQXFactorization hQX (hΔA.smul t) hpert_t
    exact ⟨dQX, hdQX⟩
  let f : ℝ → ℝ := fun t ↦
    if h : t ∈ Set.Icc (0 : ℝ) 1 then frobNorm ((hex_t t h).choose.2 * X⁻¹) else 0
  have hf_eval : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      f t = frobNorm ((hex_t t ht).choose.2 * X⁻¹) := fun t ht ↦ dite_eq_left ht
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro t₀ ht₀
    let Q₀ := Q + (hex_t t₀ ht₀).choose.1
    let X₀ := X + (hex_t t₀ ht₀).choose.2
    have hQX₀ : IsQXFactorization (A + t₀ • ΔA) Q₀ X₀ := (hex_t t₀ ht₀).choose_spec
    let g₀ := spectralNorm (qxGX Q₀ X₀)
    let h₀ := spectralNorm (qxHX X₀)
    let d := frobNorm ΔA
    let C := 2 * (g₀ + h₀ * (d + 1)) * d * frobNorm X⁻¹
    rw [Metric.continuousWithinAt_iff]
    intro ε₀ hε₀
    let δ₁ : ℝ := min 1 (min (1 / (4 * (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 + 1))
      (ε₀ / (C + 1)))
    have hg₀ : 0 ≤ g₀ := spectralNorm_nonneg _
    have hh₀ : 0 ≤ h₀ := spectralNorm_nonneg _
    have hd : 0 ≤ d := frobNorm_nonneg _
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (mul_nonneg (by positivity) hd) (frobNorm_nonneg _)
    have hδ₁_pos : 0 < δ₁ := by positivity
    refine ⟨δ₁, hδ₁_pos, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have ht_lt_one : |t - t₀| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have ht_lt_q : |t - t₀| < 1 / (4 * (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 + 1) :=
      lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
    have ht_lt_e : |t - t₀| < ε₀ / (C + 1) :=
      lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
    let M : Matrix (Fin m) (Fin n) ℝ := (t - t₀) • ΔA
    have hM_frob : frobNorm M = |t - t₀| * d := by rw [frobNorm_smul]
    have hM_le_d : frobNorm M ≤ d + 1 := by
      rw [hM_frob]
      nlinarith [abs_nonneg (t - t₀)]
    have hcond_M : h₀ * (g₀ * frobNorm M + h₀ * frobNorm M ^ 2) < 1 / 4 := by
      have hbound : h₀ * (g₀ * frobNorm M + h₀ * frobNorm M ^ 2) ≤
          (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 * |t - t₀| := by
        calc h₀ * (g₀ * frobNorm M + h₀ * frobNorm M ^ 2)
            = h₀ * (g₀ + h₀ * frobNorm M) * frobNorm M := by ring
          _ ≤ (h₀ + 1) * ((g₀ + h₀ + 1) * (d + 1)) * (|t - t₀| * d) := by
              rw [hM_frob]
              have h1 : g₀ + h₀ * (|t - t₀| * d) ≤ (g₀ + h₀ + 1) * (d + 1) := by
                nlinarith [abs_nonneg (t - t₀)]
              have hprod1 : h₀ * (g₀ + h₀ * (|t - t₀| * d)) ≤
                  (h₀ + 1) * ((g₀ + h₀ + 1) * (d + 1)) := by
                nlinarith [abs_nonneg (t - t₀)]
              exact mul_le_mul_of_nonneg_right hprod1 (by positivity)
          _ ≤ (h₀ + 1) * ((g₀ + h₀ + 1) * (d + 1)) * (|t - t₀| * (d + 1)) := by
              gcongr; linarith
          _ = (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 * |t - t₀| := by ring
      have hden_pos : 0 < 4 * (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 + 1 := by positivity
      have hprod_lt : (4 * (h₀ + 1) * (g₀ + h₀ + 1) * (d + 1) ^ 2 + 1) * |t - t₀| < 1 :=
        (lt_div_iff₀' hden_pos).mp ht_lt_q
      nlinarith [abs_nonneg (t - t₀)]
    obtain ⟨dQX_M, ⟨hdQX_M, h252_M, hlyap_M, _⟩, _⟩ :=
      existsUnique_qx_perturbation_modified hQX₀ (hΔA.smul (t - t₀)) hcond_M
    have hA_split : A + t • ΔA = (A + t₀ • ΔA) + M := by
      dsimp [M]; rw [sub_smul]; abel
    have hQX_t := (hex_t t ht).choose_spec
    rw [← hA_split] at hdQX_M
    obtain ⟨_, hX_uniq⟩ := isQXFactorization_unique hQX_t hdQX_M
    have hX_diff : (hex_t t ht).choose.2 - (hex_t t₀ ht₀).choose.2 = dQX_M.2 := by
      have h1 : X + (hex_t t ht).choose.2 = (X + (hex_t t₀ ht₀).choose.2) + dQX_M.2 := hX_uniq
      calc (hex_t t ht).choose.2 - (hex_t t₀ ht₀).choose.2
          = ((X + (hex_t t ht).choose.2) - X) - (hex_t t₀ ht₀).choose.2 := by
            rw [add_sub_cancel_left]
        _ = (((X + (hex_t t₀ ht₀).choose.2) + dQX_M.2) - X) - (hex_t t₀ ht₀).choose.2 := by
            rw [h1]
        _ = dQX_M.2 := by simp only [add_assoc]; abel
    rw [Real.dist_eq, hf_eval t ht, hf_eval t₀ ht₀]
    have hdiff_norm : |frobNorm ((hex_t t ht).choose.2 * X⁻¹) -
        frobNorm ((hex_t t₀ ht₀).choose.2 * X⁻¹)| ≤
        frobNorm (((hex_t t ht).choose.2 - (hex_t t₀ ht₀).choose.2) * X⁻¹) := by
      rw [sub_mul]
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · have := frobNorm_add_le (((hex_t t ht).choose.2 * X⁻¹) -
          ((hex_t t₀ ht₀).choose.2 * X⁻¹)) ((hex_t t₀ ht₀).choose.2 * X⁻¹)
        rw [sub_add_cancel] at this; linarith
      · have := frobNorm_add_le (((hex_t t₀ ht₀).choose.2 * X⁻¹) -
          ((hex_t t ht).choose.2 * X⁻¹)) ((hex_t t ht).choose.2 * X⁻¹)
        rw [sub_add_cancel, frobNorm_sub_comm] at this; linarith
    have hdQX_M_bound : frobNorm dQX_M.2 ≤ 2 * (g₀ + h₀ * (d + 1)) * d * |t - t₀| := by
      have hM_sq : frobNorm M ^ 2 ≤ (d + 1) * (|t - t₀| * d) := by
        calc frobNorm M ^ 2 = frobNorm M * frobNorm M := sq _
          _ ≤ (d + 1) * (|t - t₀| * d) := by
              rw [← hM_frob]
              exact mul_le_mul_of_nonneg_right hM_le_d (frobNorm_nonneg M)
      rw [hM_frob] at hM_sq
      calc frobNorm dQX_M.2
          ≤ 2 * (g₀ * frobNorm M + h₀ * frobNorm M ^ 2) := h252_M.trans hlyap_M
        _ ≤ 2 * (g₀ * (|t - t₀| * d) + h₀ * ((d + 1) * (|t - t₀| * d))) := by
            rw [hM_frob]; nlinarith
        _ = 2 * (g₀ + h₀ * (d + 1)) * d * |t - t₀| := by ring
    have hstep_norm : frobNorm (((hex_t t ht).choose.2 - (hex_t t₀ ht₀).choose.2) * X⁻¹) ≤
        C * |t - t₀| := by
      rw [hX_diff]
      calc frobNorm (dQX_M.2 * X⁻¹)
          ≤ frobNorm dQX_M.2 * frobNorm X⁻¹ := frobNorm_mul_le _ _
        _ ≤ (2 * (g₀ + h₀ * (d + 1)) * d * |t - t₀|) * frobNorm X⁻¹ :=
            mul_le_mul_of_nonneg_right hdQX_M_bound (frobNorm_nonneg _)
        _ = C * |t - t₀| := by dsimp [C]; ring
    have hC_prod : C * |t - t₀| < ε₀ := by
      have h1 : (C + 1) * |t - t₀| < ε₀ := (lt_div_iff₀' (by linarith)).mp ht_lt_e
      nlinarith [abs_nonneg (t - t₀)]
    linarith
  have hf0 : f 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    rw [hf_eval 0 h0]
    have hQX0 : IsQXFactorization (A + (0 : ℝ) • ΔA) (Q + 0) (X + 0) := by
      simpa only [zero_smul, add_zero] using hQX
    obtain ⟨_, hX0⟩ := isQXFactorization_unique (hex_t 0 h0).choose_spec hQX0
    rw [add_left_cancel hX0, Matrix.zero_mul, frobNorm_zero]
  have hf1 : f 1 = frobNorm (ΔX * X⁻¹) := by
    have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    rw [hf_eval 1 h1]
    have hQX1 : IsQXFactorization (A + (1 : ℝ) • ΔA) (Q + ΔQ) (X + ΔX) := by
      simpa only [one_smul] using hQX_new
    obtain ⟨_, hX1⟩ := isQXFactorization_unique (hex_t 1 h1).choose_spec hQX1
    rw [add_left_cancel hX1]
  have hsmall : frobNorm (ΔX * X⁻¹) ≤ (1 - Real.sqrt (1 - 4 * η - 2 * η ^ 2)) / Real.sqrt 2 := by
    by_contra hnot
    push Not at hnot
    have hbig1 : (1 + Real.sqrt (1 - 4 * η - 2 * η ^ 2)) / Real.sqrt 2 ≤ frobNorm (ΔX * X⁻¹) := by
      rcases hroot_choice ΔA ΔQ ΔX hQX_new hη with hlow | hhigh
      · exact absurd hlow (not_le.mpr hnot)
      · exact hhigh
    have hgt_inv_sqrt2 : 1 / Real.sqrt 2 < f 1 := by
      rw [hf1]
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hγ_nn : 0 ≤ Real.sqrt (1 - 4 * η - 2 * η ^ 2) := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
      · rw [← hγ0, sub_zero] at hnot
        exact hnot
      · have hstrict : 1 / Real.sqrt 2 <
            (1 + Real.sqrt (1 - 4 * η - 2 * η ^ 2)) / Real.sqrt 2 :=
          (div_lt_div_iff_of_pos_right hpos2).mpr (by linarith)
        exact lt_of_lt_of_le hstrict hbig1
    have hf_ne_inv_sqrt2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 1 / Real.sqrt 2 := by
      intro t ht heq_t
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt_one
      · linarith
      · rw [hf_eval t ht] at heq_t
        let r : ℝ := frobNorm ((t • ΔA) * X⁻¹)
        have hr_eq : r = t * η := by
          dsimp [r, η]
          rw [Matrix.smul_mul, frobNorm_smul, abs_of_nonneg ht.1]
        have hr_lt : r < Real.sqrt (3 / 2) - 1 := by
          rw [hr_eq]
          rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
          · rw [← hη0, mul_zero]; exact sqrt_three_div_two_sub_one_pos
          · calc t * η < 1 * η := mul_lt_mul_of_pos_right ht_lt_one hη_pos
              _ = η := one_mul _
              _ ≤ Real.sqrt (3 / 2) - 1 := hη
        have hγ_pos : 0 < 1 - 4 * r - 2 * r ^ 2 := by
          have hr_nn : 0 ≤ r := frobNorm_nonneg _
          have h1 : r + 1 < Real.sqrt (3 / 2) := by linarith
          have h2 : (r + 1) ^ 2 < 3 / 2 := by
            calc (r + 1) ^ 2 < Real.sqrt (3 / 2) ^ 2 :=
                  pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
              _ = 3 / 2 := Real.sq_sqrt (by norm_num)
          linarith
        have hsqrt_pos : 0 < Real.sqrt (1 - 4 * r - 2 * r ^ 2) := Real.sqrt_pos.mpr hγ_pos
        have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        rcases hroot_choice (t • ΔA) (hex_t t ht).choose.1 (hex_t t ht).choose.2
          (hex_t t ht).choose_spec hr_lt.le with hlow | hhigh
        · rw [heq_t] at hlow
          have : 1 ≤ 1 - Real.sqrt (1 - 4 * r - 2 * r ^ 2) :=
            (div_le_div_iff_of_pos_right hpos2).mp hlow
          linarith
        · rw [heq_t] at hhigh
          have : 1 + Real.sqrt (1 - 4 * r - 2 * r ^ 2) ≤ 1 :=
            (div_le_div_iff_of_pos_right hpos2).mp hhigh
          linarith
    have hmem : 1 / Real.sqrt 2 ∈ Set.Icc (f 0) (f 1) := by
      rw [hf0]
      exact ⟨by positivity, hgt_inv_sqrt2.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont hmem
    exact hf_ne_inv_sqrt2 t ht hft
  have hle_inv_sqrt2 : frobNorm (ΔX * X⁻¹) ≤ 1 / Real.sqrt 2 := by
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hγ_nn : 0 ≤ Real.sqrt (1 - 4 * η - 2 * η ^ 2) := Real.sqrt_nonneg _
    exact hsmall.trans ((div_le_div_iff_of_pos_right hpos2).mpr (by linarith))
  exact ⟨hsmall, hle_inv_sqrt2⟩

/-- Linear and squared upper bounds `(2.46)` for `frobNorm (ΔX * X⁻¹)` when
`η = frobNorm (ΔA * X⁻¹) ≤ √(3 / 2) - 1`. -/
private lemma frobNorm_deltaX_mul_inv_le_linear {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    let η : ℝ := frobNorm (ΔA * X⁻¹)
    frobNorm (ΔX * X⁻¹) ≤ (Real.sqrt 2 + Real.sqrt 3) * η ∧
      frobNorm (ΔX * X⁻¹) ^ 2 ≤ (5 + 2 * Real.sqrt 6) * η ^ 2 := by
  intro η
  have hη_nn : 0 ≤ η := frobNorm_nonneg _
  obtain ⟨hsmall, _⟩ := frobNorm_deltaX_mul_inv_le_root hQX hΔA hQX_new hη
  have hγ_nn : 0 ≤ 1 - 4 * η - 2 * η ^ 2 := by
    have h1 : η + 1 ≤ Real.sqrt (3 / 2) := by linarith
    have h2 : (η + 1) ^ 2 ≤ 3 / 2 := by
      calc (η + 1) ^ 2 ≤ Real.sqrt (3 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 3 / 2 := Real.sq_sqrt (by norm_num)
    linarith
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlin : frobNorm (ΔX * X⁻¹) ≤ (Real.sqrt 2 + Real.sqrt 3) * η := by
    have h1 : 1 - Real.sqrt (1 - 4 * η - 2 * η ^ 2) ≤ 4 * η + 2 * η ^ 2 := by
      have hsq : Real.sqrt (1 - 4 * η - 2 * η ^ 2) ^ 2 = 1 - 4 * η - 2 * η ^ 2 :=
        Real.sq_sqrt hγ_nn
      have hsr_nn : 0 ≤ Real.sqrt (1 - 4 * η - 2 * η ^ 2) := Real.sqrt_nonneg _
      nlinarith
    have h2 : (4 * η + 2 * η ^ 2) / Real.sqrt 2 = (2 * Real.sqrt 2 + Real.sqrt 2 * η) * η := by
      rw [div_eq_iff hpos2.ne']
      calc 4 * η + 2 * η ^ 2 = Real.sqrt 2 ^ 2 * (2 * η + η ^ 2) := by rw [hsq2]; ring
        _ = (2 * Real.sqrt 2 + Real.sqrt 2 * η) * η * Real.sqrt 2 := by ring
    have h3 : 2 * Real.sqrt 2 + Real.sqrt 2 * η ≤ Real.sqrt 2 + Real.sqrt 3 := by
      calc 2 * Real.sqrt 2 + Real.sqrt 2 * η
          ≤ 2 * Real.sqrt 2 + Real.sqrt 2 * (Real.sqrt (3 / 2) - 1) := by
            nlinarith
        _ = Real.sqrt 2 + Real.sqrt 2 * Real.sqrt (3 / 2) := by ring
        _ = Real.sqrt 2 + Real.sqrt 3 := by rw [sqrt_two_mul_sqrt_three_div_two]
    calc frobNorm (ΔX * X⁻¹)
        ≤ (1 - Real.sqrt (1 - 4 * η - 2 * η ^ 2)) / Real.sqrt 2 := hsmall
      _ ≤ (4 * η + 2 * η ^ 2) / Real.sqrt 2 :=
          (div_le_div_iff_of_pos_right hpos2).mpr h1
      _ = (2 * Real.sqrt 2 + Real.sqrt 2 * η) * η := h2
      _ ≤ (Real.sqrt 2 + Real.sqrt 3) * η := mul_le_mul_of_nonneg_right h3 hη_nn
  have hsq_bound : frobNorm (ΔX * X⁻¹) ^ 2 ≤ (5 + 2 * Real.sqrt 6) * η ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc frobNorm (ΔX * X⁻¹) ^ 2
        ≤ ((Real.sqrt 2 + Real.sqrt 3) * η) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hlin 2
      _ = (Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 3) + Real.sqrt 3 ^ 2) * η ^ 2 := by
          ring
      _ = (5 + 2 * Real.sqrt 6) * η ^ 2 := by
          rw [hsq2, hsq3, sqrt_two_mul_sqrt_three]; ring
  exact ⟨hlin, hsq_bound⟩

/-- Scaled perturbation bound `(2.40)`–`(2.41)` for `frobNorm (ΔX * X⁻¹ * D.toMatrix)`. -/
theorem frobNorm_deltaX_mul_inv_centroPosDiag_le {m n : ℕ}
    {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) (D : CentroPosDiag n) :
    frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
      (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
          frobNorm (Qᵀ * ΔA * X⁻¹ * D.toMatrix) +
        (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix)) /
        (Real.sqrt 2 - 1) ∧
      frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
        (Real.sqrt 3 + Real.sqrt 6) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          frobNorm (ΔA * X⁻¹ * D.toMatrix) := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, hy_le⟩ := frobNorm_deltaX_mul_inv_le_root hQX hΔA hQX_new hη
  let W : Matrix (Fin n) (Fin n) ℝ := Qᵀ * ΔA * X⁻¹ * D.toMatrix
  have hW_rel : upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) * D.toMatrix =
      upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix := by
    have hWt : D.toMatrix⁻¹ * Wᵀ * D.toMatrix = (Qᵀ * ΔA * X⁻¹)ᵀ * D.toMatrix := by
      dsimp [W]
      rw [transpose_mul, D.transpose_toMatrix, ← Matrix.mul_assoc D.toMatrix⁻¹ D.toMatrix,
        D.inv_mul_toMatrix, Matrix.one_mul]
    calc upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) * D.toMatrix
        = upx ((Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) * D.toMatrix) :=
          (upx_mul_centroPosDiag _ D).symm
      _ = upx (Qᵀ * ΔA * X⁻¹ * D.toMatrix + (Qᵀ * ΔA * X⁻¹)ᵀ * D.toMatrix) := by
          rw [Matrix.add_mul]
      _ = upx W + upx (D.toMatrix⁻¹ * Wᵀ * D.toMatrix) := by
          rw [upx_add, ← hWt]
      _ = upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix := by
          congr 1
          rw [upx_mul_centroPosDiag, upx_inv_centroPosDiag_mul]
  have heq_D : ΔX * X⁻¹ * D.toMatrix =
      (upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix) +
        upx ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
          (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix)) := by
    have h1 := congrArg (· * D.toMatrix) (deltaX_mul_inv_eq_upx hQX hQX_new)
    have hrew : X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ * D.toMatrix =
        (ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
          (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, transpose_mul, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [Matrix.add_mul, hW_rel, ← upx_mul_centroPosDiag, hrew] at h1
    exact h1
  have h1 : frobNorm (upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix) ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm W :=
    frobNorm_upx_add_inv_mul_upx_transpose_mul_le D W
  have h2 : frobNorm (upx ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
      (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix))) ≤
      frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * X⁻¹ * D.toMatrix) +
        frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * X⁻¹ * D.toMatrix) := by
    calc frobNorm (upx ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
            (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix)))
        ≤ frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
            (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix)) := frobNorm_upx_le _
      _ ≤ frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix)) +
            frobNorm ((ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix)) := frobNorm_sub_le _ _
      _ ≤ frobNorm (ΔA * X⁻¹)ᵀ * frobNorm (ΔA * X⁻¹ * D.toMatrix) +
            frobNorm (ΔX * X⁻¹)ᵀ * frobNorm (ΔX * X⁻¹ * D.toMatrix) :=
          add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
      _ = frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * X⁻¹ * D.toMatrix) +
            frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * X⁻¹ * D.toMatrix) := by
          rw [frobNorm_transpose, frobNorm_transpose]
  have htri : frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm W +
        frobNorm (ΔA * X⁻¹) * frobNorm (ΔA * X⁻¹ * D.toMatrix) +
        frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * X⁻¹ * D.toMatrix) := by
    have hadd : frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
        frobNorm (upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix) +
          frobNorm (upx ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹ * D.toMatrix) -
            (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹ * D.toMatrix))) := by
      conv_lhs => rw [heq_D]
      exact frobNorm_add_le _ _
    linarith
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hden_pos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have hstep_div : frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
      (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W +
        (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix)) /
        (Real.sqrt 2 - 1) := by
    have hmul2 : Real.sqrt 2 * frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
        Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W +
          (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix) +
          frobNorm (ΔX * X⁻¹ * D.toMatrix) := by
      have ha : Real.sqrt 2 * (Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm W) =
          Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W := by
        rw [← mul_assoc, ← Real.sqrt_mul zero_le_two]
        congr 2; ring
      have hb : Real.sqrt 2 * frobNorm (ΔA * X⁻¹) ≤ Real.sqrt 3 - Real.sqrt 2 := by
        calc Real.sqrt 2 * frobNorm (ΔA * X⁻¹)
            ≤ Real.sqrt 2 * (Real.sqrt (3 / 2) - 1) :=
              mul_le_mul_of_nonneg_left hη hpos2.le
          _ = Real.sqrt 2 * Real.sqrt (3 / 2) - Real.sqrt 2 := by ring
          _ = Real.sqrt 3 - Real.sqrt 2 := by rw [sqrt_two_mul_sqrt_three_div_two]
      have hc : Real.sqrt 2 * (frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * X⁻¹ * D.toMatrix)) ≤
          frobNorm (ΔX * X⁻¹ * D.toMatrix) := by
        have h1 : Real.sqrt 2 * frobNorm (ΔX * X⁻¹) ≤ 1 := (le_div_iff₀' hpos2).mp hy_le
        calc Real.sqrt 2 * (frobNorm (ΔX * X⁻¹) * frobNorm (ΔX * X⁻¹ * D.toMatrix))
            = (Real.sqrt 2 * frobNorm (ΔX * X⁻¹)) * frobNorm (ΔX * X⁻¹ * D.toMatrix) := by ring
          _ ≤ 1 * frobNorm (ΔX * X⁻¹ * D.toMatrix) :=
              mul_le_mul_of_nonneg_right h1 (frobNorm_nonneg _)
          _ = frobNorm (ΔX * X⁻¹ * D.toMatrix) := one_mul _
      have hscale := mul_le_mul_of_nonneg_left htri hpos2.le
      rw [mul_add, mul_add, ha] at hscale
      nlinarith [frobNorm_nonneg (ΔA * X⁻¹ * D.toMatrix)]
    rw [le_div_iff₀ hden_pos]
    linarith
  have hW_le : frobNorm W ≤ frobNorm (ΔA * X⁻¹ * D.toMatrix) := by
    have hW_assoc : W = Qᵀ * (ΔA * X⁻¹ * D.toMatrix) := by dsimp [W]; simp only [Matrix.mul_assoc]
    rw [hW_assoc]
    calc frobNorm (Qᵀ * (ΔA * X⁻¹ * D.toMatrix))
        ≤ spectralNorm Qᵀ * frobNorm (ΔA * X⁻¹ * D.toMatrix) :=
          frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm (ΔA * X⁻¹ * D.toMatrix) := by
          rw [spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hQP.spectralNorm_le_one (frobNorm_nonneg _)
      _ = frobNorm (ΔA * X⁻¹ * D.toMatrix) := one_mul _
  have hstep_clean : frobNorm (ΔX * X⁻¹ * D.toMatrix) ≤
      (Real.sqrt 3 + Real.sqrt 6) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
        frobNorm (ΔA * X⁻¹ * D.toMatrix) := by
    have hspr_ge_one : 1 ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [sq_nonneg D.centroDiagSpread])
    have h3_sub_2_nn : 0 ≤ Real.sqrt 3 - Real.sqrt 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hnum : Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W +
        (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix) ≤
        Real.sqrt 3 * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          frobNorm (ΔA * X⁻¹ * D.toMatrix) := by
      have ha : Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) =
          Real.sqrt 2 * Real.sqrt (1 + D.centroDiagSpread ^ 2) := by
        rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
      calc Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W +
              (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix)
          = Real.sqrt 2 * Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm W +
              (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix) := by rw [ha]
        _ ≤ Real.sqrt 2 * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              frobNorm (ΔA * X⁻¹ * D.toMatrix) +
              (Real.sqrt 3 - Real.sqrt 2) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              frobNorm (ΔA * X⁻¹ * D.toMatrix) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hW_le (by positivity))
              (mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right h3_sub_2_nn hspr_ge_one) (frobNorm_nonneg _))
        _ = Real.sqrt 3 * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              frobNorm (ΔA * X⁻¹ * D.toMatrix) := by ring
    have hrat : Real.sqrt 3 / (Real.sqrt 2 - 1) = Real.sqrt 3 + Real.sqrt 6 := by
      rw [div_eq_iff hden_pos.ne']
      calc Real.sqrt 3 = Real.sqrt 2 ^ 2 * Real.sqrt 3 - Real.sqrt 3 := by rw [hsq2]; ring
        _ = Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 3 +
              (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 2 - Real.sqrt 2 * Real.sqrt 3 := by ring
        _ = (Real.sqrt 3 + Real.sqrt 6) * (Real.sqrt 2 - 1) := by
            rw [sqrt_two_mul_sqrt_three]; ring
    calc frobNorm (ΔX * X⁻¹ * D.toMatrix)
        ≤ (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm W +
            (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix)) /
            (Real.sqrt 2 - 1) := hstep_div
      _ ≤ (Real.sqrt 3 * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            frobNorm (ΔA * X⁻¹ * D.toMatrix)) / (Real.sqrt 2 - 1) :=
          (div_le_div_iff_of_pos_right hden_pos).mpr hnum
      _ = (Real.sqrt 3 / (Real.sqrt 2 - 1)) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            frobNorm (ΔA * X⁻¹ * D.toMatrix) := by ring
      _ = (Real.sqrt 3 + Real.sqrt 6) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            frobNorm (ΔA * X⁻¹ * D.toMatrix) := by rw [hrat]
  exact ⟨hstep_div, hstep_clean⟩

/-- Neumann inverse bound: if `spectralNorm M ≤ r < 1`, then `IsUnit (1 + M)` and
`spectralNorm ((1 + M)⁻¹) ≤ 1 / (1 - r)`. -/
private lemma isUnit_one_add_and_spectralNorm_inv_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hMr : spectralNorm M ≤ r) (hr1 : r < 1) :
    IsUnit (1 + M) ∧ spectralNorm ((1 + M)⁻¹) ≤ 1 / (1 - r) := by
  have hunit : IsUnit (1 + M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have h1 : v + M *ᵥ v = 0 := by simpa only [add_mulVec, one_mulVec] using hv0
    have hv_eq : WithLp.toLp 2 v = - WithLp.toLp 2 (M *ᵥ v) := by
      rw [eq_neg_iff_add_eq_zero, ← WithLp.toLp_add, h1]; rfl
    have hnorm_le : ‖WithLp.toLp 2 v‖ ≤ r * ‖WithLp.toLp 2 v‖ := by
      conv_lhs => rw [hv_eq, norm_neg]
      exact (spectralNorm_mulVec_le M v).trans
        (mul_le_mul_of_nonneg_right hMr (norm_nonneg (WithLp.toLp 2 v)))
    have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hv_ne (congrArg WithLp.ofLp h0)
    nlinarith
  have hdet : IsUnit (1 + M).det := (1 + M).isUnit_iff_isUnit_det.mp hunit
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨hunit, ?_⟩
  rw [spectralNorm_le_iff (by positivity)]
  intro x
  let y : Fin n → ℝ := (1 + M)⁻¹ *ᵥ x
  have hxy : y + M *ᵥ y = x := by
    have h1 : (1 + M) *ᵥ y = x := by
      dsimp [y]; rw [mulVec_mulVec, (1 + M).mul_nonsing_inv hdet, one_mulVec]
    simpa only [add_mulVec, one_mulVec] using h1
  have hnorm_y : (1 - r) * ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 x‖ := by
    have htri : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 (M *ᵥ y)‖ := by
      have hy_eq : WithLp.toLp 2 y = WithLp.toLp 2 x - WithLp.toLp 2 (M *ᵥ y) := by
        rw [← hxy, WithLp.toLp_add]; abel
      rw [hy_eq]
      exact norm_sub_le _ _
    have hMy : ‖WithLp.toLp 2 (M *ᵥ y)‖ ≤ r * ‖WithLp.toLp 2 y‖ :=
      (spectralNorm_mulVec_le M y).trans
        (mul_le_mul_of_nonneg_right hMr (norm_nonneg _))
    linarith
  calc ‖WithLp.toLp 2 y‖
      = ((1 - r) * ‖WithLp.toLp 2 y‖) / (1 - r) := by field_simp [hden_pos.ne']
    _ ≤ ‖WithLp.toLp 2 x‖ / (1 - r) :=
        (div_le_div_iff_of_pos_right hden_pos).mpr hnorm_y
    _ = (1 / (1 - r)) * ‖WithLp.toLp 2 x‖ := by ring

/-- Factor bound `(2.42)` for `frobNorm ΔQ` valid for all rectangular and square dimensions `m ≥ n`
under `η = frobNorm (ΔA * X⁻¹) ≤ √(3 / 2) - 1`. -/
private lemma frobNorm_deltaQ_le_of_mul_inv {m n : ℕ} {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ}
    {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1) :
    frobNorm ΔQ ≤
      (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) * frobNorm (ΔA * X⁻¹) := by
  obtain ⟨hQP, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, _, _, hAX_new⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX_new
  have hXU : IsUnit X := hQX.isUnit_right
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hXU
  let η := frobNorm (ΔA * X⁻¹)
  let y := frobNorm (ΔX * X⁻¹)
  let α := frobNorm (Qᵀ * (ΔA * X⁻¹))
  let β := frobNorm ((1 - Q * Qᵀ) * (ΔA * X⁻¹))
  have hη_nn : 0 ≤ η := frobNorm_nonneg _
  have hy_nn : 0 ≤ y := frobNorm_nonneg _
  have hα_nn : 0 ≤ α := frobNorm_nonneg _
  have hβ_nn : 0 ≤ β := frobNorm_nonneg _
  obtain ⟨_, hy_le_inv2⟩ := frobNorm_deltaX_mul_inv_le_root hQX hΔA hQX_new hη
  obtain ⟨_, hy_sq⟩ := frobNorm_deltaX_mul_inv_le_linear hQX hΔA hQX_new hη
  have hpyth : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      frobNorm M ^ 2 = frobNorm (Qᵀ * M) ^ 2 + frobNorm ((1 - Q * Qᵀ) * M) ^ 2 := by
    intro M
    have hsplit : M = Q * (Qᵀ * M) + (1 - Q * Qᵀ) * M := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
    have horth : (Q * (Qᵀ * M))ᵀ * ((1 - Q * Qᵀ) * M) = 0 := by
      calc (Q * (Qᵀ * M))ᵀ * ((1 - Q * Qᵀ) * M)
          = Mᵀ * (Q * (Qᵀ * (1 - Q * Qᵀ))) * M := by
            rw [transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            have hq0 : Qᵀ * (1 - Q * Qᵀ) = 0 := by
              rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQP.transpose_mul_self,
                Matrix.one_mul, sub_self]
            rw [hq0, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul]
    have horth2 : ((1 - Q * Qᵀ) * M)ᵀ * (Q * (Qᵀ * M)) = 0 := by
      rw [← transpose_transpose (((1 - Q * Qᵀ) * M)ᵀ * (Q * (Qᵀ * M))), transpose_mul,
        transpose_transpose, horth, transpose_zero]
    rw [frobNorm_sq_eq_trace_transpose_mul, frobNorm_sq_eq_trace_transpose_mul,
      frobNorm_sq_eq_trace_transpose_mul, ← frobNorm_sq_eq_trace_transpose_mul (Qᵀ * M),
      ← frobNorm_mul_of_transpose_mul_self hQP.transpose_mul_self (Qᵀ * M),
      frobNorm_sq_eq_trace_transpose_mul]
    conv_lhs => rw [hsplit]
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth, horth2,
      add_zero, zero_add, trace_add]
  have hαβ : α ^ 2 + β ^ 2 = η ^ 2 := (hpyth (ΔA * X⁻¹)).symm
  have hα_le_η : α ≤ η := by
    nlinarith [sq_nonneg β]
  have hΔQ_eq : ΔQ = (ΔA * X⁻¹ - Q * (ΔX * X⁻¹)) * (1 + ΔX * X⁻¹)⁻¹ := by
    have hmul : ΔQ * (X + ΔX) = ΔA - Q * ΔX := by
      calc ΔQ * (X + ΔX) = (Q + ΔQ) * (X + ΔX) - Q * (X + ΔX) := by rw [Matrix.add_mul]; abel
        _ = (A + ΔA) - (Q * X + Q * ΔX) := by rw [← hAX_new, Matrix.mul_add]
        _ = ΔA - Q * ΔX := by rw [hAX]; abel
    have hXplus : X + ΔX = (1 + ΔX * X⁻¹) * X := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, X.nonsing_inv_mul hdetX,
        Matrix.mul_one]
    have hunit1 : IsUnit (1 + ΔX * X⁻¹) :=
      (isUnit_one_add_and_spectralNorm_inv_le (spectralNorm_le_frobNorm _)
        (lt_of_le_of_lt hy_le_inv2 (by
          rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
          exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)))).1
    have hdet1 : IsUnit (1 + ΔX * X⁻¹).det := (1 + ΔX * X⁻¹).isUnit_iff_isUnit_det.mp hunit1
    have h1 : ΔQ * (1 + ΔX * X⁻¹) = ΔA * X⁻¹ - Q * (ΔX * X⁻¹) := by
      calc ΔQ * (1 + ΔX * X⁻¹) = (ΔQ * ((1 + ΔX * X⁻¹) * X)) * X⁻¹ := by
            simp only [Matrix.mul_assoc]; rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
        _ = (ΔA - Q * ΔX) * X⁻¹ := by rw [← hXplus, hmul]
        _ = ΔA * X⁻¹ - Q * (ΔX * X⁻¹) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
    calc ΔQ = ΔQ * ((1 + ΔX * X⁻¹) * (1 + ΔX * X⁻¹)⁻¹) := by
          rw [(1 + ΔX * X⁻¹).mul_nonsing_inv hdet1, Matrix.mul_one]
      _ = (ΔA * X⁻¹ - Q * (ΔX * X⁻¹)) * (1 + ΔX * X⁻¹)⁻¹ := by
          rw [← Matrix.mul_assoc, h1]
  have hQ_t_eq : Qᵀ * ΔQ =
      lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ -
        upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) -
        Qᵀ * ΔQ * (ΔX * X⁻¹) := by
    have h1 : Qᵀ * ΔA * X⁻¹ = Qᵀ * ΔQ + ΔX * X⁻¹ + Qᵀ * ΔQ * (ΔX * X⁻¹) := by
      have hmul : ΔA = Q * ΔX + ΔQ * X + ΔQ * ΔX := by
        have h := hAX_new
        rw [hAX, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, add_assoc (Q * X)] at h
        exact (add_left_cancel h).trans (add_assoc _ _ _).symm
      calc Qᵀ * ΔA * X⁻¹
          = (Qᵀ * Q) * (ΔX * X⁻¹) + Qᵀ * ΔQ * (X * X⁻¹) + Qᵀ * ΔQ * (ΔX * X⁻¹) := by
            conv_lhs => rw [hmul]
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = Qᵀ * ΔQ + ΔX * X⁻¹ + Qᵀ * ΔQ * (ΔX * X⁻¹) := by
            rw [hQP.transpose_mul_self, Matrix.one_mul, X.mul_nonsing_inv hdetX, Matrix.mul_one]
            abel
    have h2 := deltaX_mul_inv_eq_upx hQX hQX_new
    have h3 : Qᵀ * ΔA * X⁻¹ - upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) =
        lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ :=
      sub_upx_add_transpose (Qᵀ * ΔA * X⁻¹)
    calc Qᵀ * ΔQ
        = (Qᵀ * ΔQ + ΔX * X⁻¹ + Qᵀ * ΔQ * (ΔX * X⁻¹)) -
            (upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ) +
              upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹)) -
            Qᵀ * ΔQ * (ΔX * X⁻¹) := by rw [← h2]; abel
      _ = (Qᵀ * ΔA * X⁻¹ - upx (Qᵀ * ΔA * X⁻¹ + (Qᵀ * ΔA * X⁻¹)ᵀ)) -
            upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) - Qᵀ * ΔQ * (ΔX * X⁻¹) := by
          rw [← h1]; abel
      _ = lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ -
            upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) -
            Qᵀ * ΔQ * (ΔX * X⁻¹) := by rw [h3]
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hden_pos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have h1_sub_y_ge : (Real.sqrt 2 - 1) / Real.sqrt 2 ≤ 1 - y := by
    have : (Real.sqrt 2 - 1) / Real.sqrt 2 = 1 - 1 / Real.sqrt 2 := by
      field_simp [hpos2.ne']
    linarith
  have h1_sub_y_pos : 0 < 1 - y := lt_of_lt_of_le (by positivity) h1_sub_y_ge
  have hQt_bound : (1 - y) * frobNorm (Qᵀ * ΔQ) ≤
      Real.sqrt 2 * α + (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * η ^ 2 := by
    have ha : frobNorm (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) ≤
        Real.sqrt 2 * α := by
      rw [Matrix.mul_assoc]
      exact frobNorm_lowx_sub_transpose_le (Qᵀ * (ΔA * X⁻¹))
    have hb : frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹)) ≤
        (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * η ^ 2 := by
      have hsym : (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹).IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_sub, transpose_mul,
          transpose_mul, transpose_transpose, transpose_transpose, transpose_transpose]
        simp only [Matrix.mul_assoc]
      have hrew : X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ =
          (ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_mul]
        simp only [Matrix.mul_assoc]
      have hsub : frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) ≤
          η ^ 2 + y ^ 2 := by
        calc frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹))
            ≤ frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹)) + frobNorm ((ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) :=
              frobNorm_sub_le _ _
          _ ≤ frobNorm (ΔA * X⁻¹)ᵀ * frobNorm (ΔA * X⁻¹) +
                frobNorm (ΔX * X⁻¹)ᵀ * frobNorm (ΔX * X⁻¹) :=
            add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
          _ = η ^ 2 + y ^ 2 := by
              rw [frobNorm_transpose, frobNorm_transpose, sq, sq]
      have hcoef : (1 / Real.sqrt 2) * (6 + 2 * Real.sqrt 6) =
          3 * Real.sqrt 2 + 2 * Real.sqrt 3 := by
        rw [one_div_mul_eq_div, div_eq_iff hpos2.ne']
        calc 6 + 2 * Real.sqrt 6
            = 3 * Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 3) := by
              rw [hsq2, sqrt_two_mul_sqrt_three]; ring
          _ = (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * Real.sqrt 2 := by ring
      calc frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹))
          ≤ (1 / Real.sqrt 2) * frobNorm (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) :=
            frobNorm_upx_le_of_isSymm hsym
        _ = (1 / Real.sqrt 2) *
              frobNorm ((ΔA * X⁻¹)ᵀ * (ΔA * X⁻¹) - (ΔX * X⁻¹)ᵀ * (ΔX * X⁻¹)) := by rw [hrew]
        _ ≤ (1 / Real.sqrt 2) * (η ^ 2 + (5 + 2 * Real.sqrt 6) * η ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((1 / Real.sqrt 2) * (6 + 2 * Real.sqrt 6)) * η ^ 2 := by ring
        _ = (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * η ^ 2 := by rw [hcoef]
    have hc : frobNorm (Qᵀ * ΔQ * (ΔX * X⁻¹)) ≤ frobNorm (Qᵀ * ΔQ) * y :=
      frobNorm_mul_le _ _
    have htri : frobNorm (Qᵀ * ΔQ) ≤
        frobNorm (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ) +
          frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹)) +
          frobNorm (Qᵀ * ΔQ * (ΔX * X⁻¹)) := by
      have h1 := frobNorm_sub_le
        (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ -
          upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹))
        (Qᵀ * ΔQ * (ΔX * X⁻¹))
      have h2 := frobNorm_sub_le
        (lowx (Qᵀ * ΔA * X⁻¹) - (lowx (Qᵀ * ΔA * X⁻¹))ᵀ)
        (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹))
      conv_lhs => rw [hQ_t_eq]
      linarith
    linarith
  have horth_proj : (1 - y) * frobNorm ((1 - Q * Qᵀ) * ΔQ) ≤ β := by
    have hprojQ : (1 - Q * Qᵀ) * Q = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQP.transpose_mul_self,
        Matrix.mul_one, sub_self]
    have hproj_eq : (1 - Q * Qᵀ) * ΔQ =
        ((1 - Q * Qᵀ) * (ΔA * X⁻¹)) * (1 + ΔX * X⁻¹)⁻¹ := by
      rw [hΔQ_eq, ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc (1 - Q * Qᵀ) Q,
        hprojQ, Matrix.zero_mul, sub_zero]
    have hinv_spec : spectralNorm ((1 + ΔX * X⁻¹)⁻¹) ≤ 1 / (1 - y) :=
      (isUnit_one_add_and_spectralNorm_inv_le (spectralNorm_le_frobNorm _)
        (lt_of_le_of_lt hy_le_inv2 (by
          rw [div_lt_one hpos2]; exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)))).2
    calc (1 - y) * frobNorm ((1 - Q * Qᵀ) * ΔQ)
        ≤ (1 - y) * (β * spectralNorm ((1 + ΔX * X⁻¹)⁻¹)) := by
          rw [hproj_eq]
          exact mul_le_mul_of_nonneg_left
            (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) h1_sub_y_pos.le
      _ ≤ (1 - y) * (β * (1 / (1 - y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_spec hβ_nn) h1_sub_y_pos.le
      _ = β := by field_simp [h1_sub_y_pos.ne']
  have hcombined : (1 - y) * frobNorm ΔQ ≤ (Real.sqrt 2 + Real.sqrt 3) * η := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let c : ℝ := (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * η
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have hc_le : c ≤ Real.sqrt 3 := by
      have hprod : (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * (Real.sqrt (3 / 2) - 1) =
          Real.sqrt 3 := by
        apply mul_left_cancel₀ hpos2.ne'
        calc Real.sqrt 2 * ((3 * Real.sqrt 2 + 2 * Real.sqrt 3) * (Real.sqrt (3 / 2) - 1))
            = (3 * Real.sqrt 2 + 2 * Real.sqrt 3) *
                (Real.sqrt 2 * Real.sqrt (3 / 2) - Real.sqrt 2) := by ring
          _ = (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) := by
                rw [sqrt_two_mul_sqrt_three_div_two]
          _ = 2 * Real.sqrt 3 ^ 2 - 3 * Real.sqrt 2 ^ 2 + Real.sqrt 2 * Real.sqrt 3 := by ring
          _ = Real.sqrt 2 * Real.sqrt 3 := by rw [hsq2, hsq3]; ring
      calc c ≤ (3 * Real.sqrt 2 + 2 * Real.sqrt 3) * (Real.sqrt (3 / 2) - 1) :=
            mul_le_mul_of_nonneg_left hη (by positivity)
        _ = Real.sqrt 3 := hprod
    have hsq_bound : ((1 - y) * frobNorm ΔQ) ^ 2 ≤ ((Real.sqrt 2 + Real.sqrt 3) * η) ^ 2 := by
      calc ((1 - y) * frobNorm ΔQ) ^ 2
          = ((1 - y) * frobNorm (Qᵀ * ΔQ)) ^ 2 +
              ((1 - y) * frobNorm ((1 - Q * Qᵀ) * ΔQ)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hpyth ΔQ]; ring
        _ ≤ (Real.sqrt 2 * α + c * η) ^ 2 + β ^ 2 := by
            refine add_le_add ?_
              (pow_le_pow_left₀ (mul_nonneg h1_sub_y_pos.le (frobNorm_nonneg _)) horth_proj 2)
            refine pow_le_pow_left₀ (mul_nonneg h1_sub_y_pos.le (frobNorm_nonneg _)) ?_ 2
            dsimp [c]; linarith
        _ = (α ^ 2 + β ^ 2) + (Real.sqrt 2 ^ 2 - 1) * α ^ 2 +
              2 * Real.sqrt 2 * c * α * η + c ^ 2 * η ^ 2 := by ring
        _ = η ^ 2 + α ^ 2 + 2 * Real.sqrt 2 * c * α * η + c ^ 2 * η ^ 2 := by
            rw [hαβ, hsq2]; ring
        _ ≤ η ^ 2 + η ^ 2 + 2 * Real.sqrt 2 * c * η * η + c ^ 2 * η ^ 2 := by
            have hα_sq : α ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hα_nn hα_le_η 2
            have hα_eta : 2 * Real.sqrt 2 * c * α * η ≤ 2 * Real.sqrt 2 * c * η * η := by
              have : 0 ≤ 2 * Real.sqrt 2 * c * η := by positivity
              nlinarith
            linarith
        _ = (2 + 2 * Real.sqrt 2 * c + c ^ 2) * η ^ 2 := by ring
        _ ≤ (2 + 2 * Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2) * η ^ 2 := by
            have hc_sq : c ^ 2 ≤ Real.sqrt 3 ^ 2 := pow_le_pow_left₀ hc_nn hc_le 2
            have hlin_c : 2 * Real.sqrt 2 * c ≤ 2 * Real.sqrt 2 * Real.sqrt 3 := by
              nlinarith [Real.sqrt_nonneg 2]
            have hsum_c : 2 + 2 * Real.sqrt 2 * c + c ^ 2 ≤
                2 + 2 * Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by linarith
            exact mul_le_mul_of_nonneg_right hsum_c (sq_nonneg η)
        _ = (Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 3) + Real.sqrt 3 ^ 2) * η ^ 2 := by
            rw [hsq2]; ring
        _ = ((Real.sqrt 2 + Real.sqrt 3) * η) ^ 2 := by ring
    exact (sq_le_sq₀ (mul_nonneg h1_sub_y_pos.le (frobNorm_nonneg _)) (by positivity)).mp hsq_bound
  have hcoef_eq : ((Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 2) / (Real.sqrt 2 - 1) =
      Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hden_pos.ne']
    calc (Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 2
        = Real.sqrt 2 ^ 2 + Real.sqrt 2 * Real.sqrt 3 := by ring
      _ = 2 + Real.sqrt 6 := by rw [hsq2, sqrt_two_mul_sqrt_three]
      _ = (Real.sqrt 2 * Real.sqrt 3 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            (Real.sqrt 2 - 1) := by
          calc 2 + Real.sqrt 6
              = 2 * Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 * Real.sqrt 3 +
                  2 * (Real.sqrt 2 * Real.sqrt 3) - 2 - Real.sqrt 2 * Real.sqrt 3 -
                  2 * Real.sqrt 3 := by
                rw [hsq2, sqrt_two_mul_sqrt_three]; ring
            _ = (Real.sqrt 2 * Real.sqrt 3 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
                  (Real.sqrt 2 - 1) := by ring
      _ = (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) * (Real.sqrt 2 - 1) := by
          rw [sqrt_two_mul_sqrt_three]
  calc frobNorm ΔQ
      = ((1 - y) * frobNorm ΔQ) / (1 - y) := by field_simp [h1_sub_y_pos.ne']
    _ ≤ ((Real.sqrt 2 + Real.sqrt 3) * η) / (1 - y) :=
        (div_le_div_iff_of_pos_right h1_sub_y_pos).mpr hcombined
    _ ≤ ((Real.sqrt 2 + Real.sqrt 3) * η) / ((Real.sqrt 2 - 1) / Real.sqrt 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h1_sub_y_ge
    _ = (((Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 2) / (Real.sqrt 2 - 1)) * η := by
        field_simp [hden_pos.ne', hpos2.ne']
    _ = (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) * η := by rw [hcoef_eq]

private lemma frobNorm_deltaX_le_240_of_bound {m n : ℕ}
    {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {cQ cA ε : ℝ} (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1)
    (hQ_le : ∀ D : CentroPosDiag n,
      frobNorm (Qᵀ * ΔA * X⁻¹ * D.toMatrix) ≤
        spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cQ * ε)
    (hA_le : ∀ D : CentroPosDiag n,
      frobNorm (ΔA * X⁻¹ * D.toMatrix) ≤
        spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cA * ε) :
    frobNorm ΔX ≤
      (⨅ D : CentroPosDiag n,
        spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          spectralNorm (D.toMatrix⁻¹ * X) *
          (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * cQ +
            (Real.sqrt 3 - Real.sqrt 2) * cA) * ε) /
        (Real.sqrt 2 - 1) := by
  have hden_pos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have h32 : 0 ≤ Real.sqrt 3 - Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    linarith
  rw [le_div_iff₀ hden_pos]
  refine le_ciInf fun D ↦ ?_
  have h1 := (le_div_iff₀ hden_pos).mp
    (frobNorm_deltaX_mul_inv_centroPosDiag_le hQX hΔA hQX_new hη D).1
  have hmul_den : frobNorm (ΔX * X⁻¹ * D.toMatrix) * (Real.sqrt 2 - 1) ≤
      spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
        (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * cQ +
          (Real.sqrt 3 - Real.sqrt 2) * cA) * ε := by
    refine h1.trans ?_
    calc Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * frobNorm (Qᵀ * ΔA * X⁻¹ * D.toMatrix) +
            (Real.sqrt 3 - Real.sqrt 2) * frobNorm (ΔA * X⁻¹ * D.toMatrix)
        ≤ Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
            (spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cQ * ε) +
          (Real.sqrt 3 - Real.sqrt 2) *
            (spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cA * ε) :=
          add_le_add (mul_le_mul_of_nonneg_left (hQ_le D) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (hA_le D) h32)
      _ = spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
            (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * cQ +
              (Real.sqrt 3 - Real.sqrt 2) * cA) * ε := by ring
  have hdX_eq : ΔX = (ΔX * X⁻¹ * D.toMatrix) * (D.toMatrix⁻¹ * X) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.toMatrix D.toMatrix⁻¹, D.toMatrix_mul_inv, Matrix.one_mul,
      X.nonsing_inv_mul (X.isUnit_iff_isUnit_det.mp hQX.isUnit_right), Matrix.mul_one]
  calc frobNorm ΔX * (Real.sqrt 2 - 1)
      = frobNorm ((ΔX * X⁻¹ * D.toMatrix) * (D.toMatrix⁻¹ * X)) * (Real.sqrt 2 - 1) := by
        rw [← hdX_eq]
    _ ≤ (frobNorm (ΔX * X⁻¹ * D.toMatrix) * spectralNorm (D.toMatrix⁻¹ * X)) *
          (Real.sqrt 2 - 1) :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hden_pos.le
    _ = (frobNorm (ΔX * X⁻¹ * D.toMatrix) * (Real.sqrt 2 - 1)) *
          spectralNorm (D.toMatrix⁻¹ * X) := by
        ring
    _ ≤ (spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * cQ +
            (Real.sqrt 3 - Real.sqrt 2) * cA) * ε) *
          spectralNorm (D.toMatrix⁻¹ * X) :=
        mul_le_mul_of_nonneg_right hmul_den (spectralNorm_nonneg _)
    _ = spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * spectralNorm (D.toMatrix⁻¹ * X) *
          (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) * cQ +
            (Real.sqrt 3 - Real.sqrt 2) * cA) * ε := by ring

private lemma frobNorm_deltaX_le_241_of_bound {m n : ℕ}
    {A Q ΔA ΔQ : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {cA ε : ℝ} (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX))
    (hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1)
    (hcA : 0 ≤ cA) (hε : 0 ≤ ε)
    (hA_le : ∀ D : CentroPosDiag n,
      frobNorm (ΔA * X⁻¹ * D.toMatrix) ≤
        spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cA * ε) :
    frobNorm ΔX ≤
      (Real.sqrt 3 + Real.sqrt 6) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
            spectralNorm (D.toMatrix⁻¹ * X)) *
        cA * ε := by
  have hcoeff_nn : 0 ≤ (Real.sqrt 3 + Real.sqrt 6) * (cA * ε) :=
    mul_nonneg (by positivity) (mul_nonneg hcA hε)
  have hinf_le : frobNorm ΔX ≤
      ((Real.sqrt 3 + Real.sqrt 6) * (cA * ε)) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
            spectralNorm (D.toMatrix⁻¹ * X)) := by
    rw [Real.mul_iInf_of_nonneg hcoeff_nn]
    refine le_ciInf fun D ↦ ?_
    have hD_step := (frobNorm_deltaX_mul_inv_centroPosDiag_le hQX hΔA hQX_new hη D).2
    have hdX_eq : ΔX = (ΔX * X⁻¹ * D.toMatrix) * (D.toMatrix⁻¹ * X) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.toMatrix D.toMatrix⁻¹, D.toMatrix_mul_inv, Matrix.one_mul,
        X.nonsing_inv_mul (X.isUnit_iff_isUnit_det.mp hQX.isUnit_right), Matrix.mul_one]
    calc frobNorm ΔX
        = frobNorm ((ΔX * X⁻¹ * D.toMatrix) * (D.toMatrix⁻¹ * X)) := by rw [← hdX_eq]
      _ ≤ frobNorm (ΔX * X⁻¹ * D.toMatrix) * spectralNorm (D.toMatrix⁻¹ * X) :=
          frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ ((Real.sqrt 3 + Real.sqrt 6) * Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            (spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) * cA * ε)) *
            spectralNorm (D.toMatrix⁻¹ * X) := by
          refine mul_le_mul_of_nonneg_right ?_ (spectralNorm_nonneg _)
          exact hD_step.trans (mul_le_mul_of_nonneg_left (hA_le D) (by positivity))
      _ = ((Real.sqrt 3 + Real.sqrt 6) * (cA * ε)) *
            (Real.sqrt (1 + D.centroDiagSpread ^ 2) *
              spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
              spectralNorm (D.toMatrix⁻¹ * X)) := by ring
  linarith [show ((Real.sqrt 3 + Real.sqrt 6) * (cA * ε)) *
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          spectralNorm (D.toMatrix⁻¹ * X)) =
    (Real.sqrt 3 + Real.sqrt 6) *
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          spectralNorm (D.toMatrix⁻¹ * X)) *
      cA * ε by ring]

/-- **Theorem 2.8 (rectangular `m, n` form)**: under
`hQX : IsQXFactorization A Q X`, `hΔA : IsCentrosymmetric ΔA`,
`hcomp : IsComponentwisePerturbation A ΔA K ε`, and
`frobNorm (K * Q.entryAbs) * skeelCond X * ε ≤ Real.sqrt (3 / 2) - 1`, the perturbed matrix
`A + ΔA` admits a unique strict `QX` perturbation `dQX = (ΔQ, ΔX)` satisfying repaired `(2.40)`,
the `(2.41)`-type scaled infimum bound, and the `(2.42)`-type orthogonal factor bound. -/
theorem existsUnique_qx_perturbation_componentwise {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : frobNorm (K * Q.entryAbs) * skeelCond X * ε ≤ Real.sqrt (3 / 2) - 1) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          (⨅ D : CentroPosDiag n,
            spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
              spectralNorm (D.toMatrix⁻¹ * X) *
              (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
                (Real.sqrt 3 - Real.sqrt 2) * frobNorm (K * Q.entryAbs)) * ε) /
            (Real.sqrt 2 - 1) ∧
        frobNorm dQX.2 ≤
          (Real.sqrt 3 + Real.sqrt 6) *
            (⨅ D : CentroPosDiag n,
              Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
                spectralNorm (D.toMatrix⁻¹ * X)) *
            frobNorm (K * Q.entryAbs) * ε ∧
        frobNorm dQX.1 ≤
          (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            frobNorm (K * Q.entryAbs) * skeelCond X * ε := by
  have hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 :=
    (frobNorm_mul_inv_le_of_qx hQX hcomp).trans hcond
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    rw [hQX.spectralNorm_mul_pinv_eq]
    exact lt_of_le_of_lt ((spectralNorm_le_frobNorm _).trans hη)
      sqrt_three_div_two_sub_one_lt_one
  obtain ⟨dQX, hdQX, huniq⟩ := existsUnique_perturbation_isQXFactorization hQX hΔA hpert
  have hX_bound_240 := frobNorm_deltaX_le_240_of_bound hQX hΔA hdQX hη
    (frobNorm_transpose_mul_inv_centroPosDiag_le_of_qx hQX hcomp)
    (frobNorm_mul_inv_centroPosDiag_le_of_qx hQX hcomp)
  have hX_bound := frobNorm_deltaX_le_241_of_bound hQX hΔA hdQX hη (frobNorm_nonneg _)
    hcomp.nonneg_eps (frobNorm_mul_inv_centroPosDiag_le_of_qx hQX hcomp)
  have hQ_bound : frobNorm dQX.1 ≤
      (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
        frobNorm (K * Q.entryAbs) * skeelCond X * ε := by
    calc frobNorm dQX.1
        ≤ (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) * frobNorm (ΔA * X⁻¹) :=
          frobNorm_deltaQ_le_of_mul_inv hQX hΔA hdQX hη
      _ ≤ (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            (frobNorm (K * Q.entryAbs) * skeelCond X * ε) :=
          mul_le_mul_of_nonneg_left (frobNorm_mul_inv_le_of_qx hQX hcomp) (by positivity)
      _ = (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            frobNorm (K * Q.entryAbs) * skeelCond X * ε := by ring
  refine ⟨dQX, ⟨hdQX, hX_bound_240, hX_bound, hQ_bound⟩,
    fun dQX' ⟨hdQX', _, _, _⟩ ↦ huniq dQX' hdQX'⟩

/-- **Theorem 2.8 (square `m = n` form, equations `(2.40)`–`(2.42)`)**: for
square `n × n` matrices (`Q * Qᵀ = 1`), `frobNorm (ΔA * X⁻¹) = frobNorm (Qᵀ * ΔA * X⁻¹)`, yielding
repaired `(2.40)`, `(2.41)`, and `(2.42)` in terms of `frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)`
under `frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε ≤ Real.sqrt (3 / 2) - 1` (which
corresponds to threshold `1 / (Real.sqrt 6 + 2) = Real.sqrt (3 / 2) - 1` in `(2.39)`). -/
theorem existsUnique_qx_perturbation_componentwise_square {n : ℕ}
    {A Q X ΔA K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε ≤
      Real.sqrt (3 / 2) - 1) :
    ∃! dQX : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          (⨅ D : CentroPosDiag n,
            spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
              spectralNorm (D.toMatrix⁻¹ * X) *
              (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
                (Real.sqrt 3 - Real.sqrt 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)) * ε) /
            (Real.sqrt 2 - 1) ∧
        frobNorm dQX.2 ≤
          (Real.sqrt 3 + Real.sqrt 6) *
            (⨅ D : CentroPosDiag n,
              Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
                spectralNorm (D.toMatrix⁻¹ * X)) *
            frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * ε ∧
        frobNorm dQX.1 ≤
          (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hQQt : Q * Qᵀ = 1 := hQP.mul_transpose_eq_one
  have hmul_inv_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, frobNorm (ΔA * X⁻¹ * M) =
      frobNorm (Qᵀ * ΔA * X⁻¹ * M) := by
    intro M
    have heq : ΔA * X⁻¹ * M = Q * (Qᵀ * ΔA * X⁻¹ * M) := by
      simp only [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
    rw [heq, frobNorm_mul_of_transpose_mul_self hQP.transpose_mul_self]
  have hη_sq : frobNorm (ΔA * X⁻¹) ≤
      frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by
    have h1 : frobNorm (ΔA * X⁻¹) = frobNorm (Qᵀ * ΔA * X⁻¹) := by
      simpa only [Matrix.mul_one] using hmul_inv_eq 1
    rw [h1]
    exact frobNorm_transpose_mul_inv_le_square_of_qx hQX hcomp
  have hη : frobNorm (ΔA * X⁻¹) ≤ Real.sqrt (3 / 2) - 1 := hη_sq.trans hcond
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    rw [hQX.spectralNorm_mul_pinv_eq]
    exact lt_of_le_of_lt ((spectralNorm_le_frobNorm _).trans hη)
      sqrt_three_div_two_sub_one_lt_one
  obtain ⟨dQX, hdQX, huniq⟩ := existsUnique_perturbation_isQXFactorization hQX hΔA hpert
  have hD_rhs : ∀ D : CentroPosDiag n, frobNorm (ΔA * X⁻¹ * D.toMatrix) ≤
      spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
        frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * ε := fun D ↦ by
    rw [hmul_inv_eq D.toMatrix]
    exact frobNorm_transpose_mul_inv_centroPosDiag_le_of_qx hQX hcomp D
  have hX_bound_240 := frobNorm_deltaX_le_240_of_bound hQX hΔA hdQX hη
    (frobNorm_transpose_mul_inv_centroPosDiag_le_of_qx hQX hcomp) hD_rhs
  have hX_bound := frobNorm_deltaX_le_241_of_bound hQX hΔA hdQX hη (frobNorm_nonneg _)
    hcomp.nonneg_eps hD_rhs
  have hQ_bound : frobNorm dQX.1 ≤
      (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
        frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by
    calc frobNorm dQX.1
        ≤ (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) * frobNorm (ΔA * X⁻¹) :=
          frobNorm_deltaQ_le_of_mul_inv hQX hΔA hdQX hη
      _ ≤ (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            (frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε) :=
          mul_le_mul_of_nonneg_left hη_sq (by positivity)
      _ = (Real.sqrt 6 + 2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3) *
            frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) * skeelCond X * ε := by ring
  refine ⟨dQX, ⟨hdQX, hX_bound_240, hX_bound, hQ_bound⟩,
    fun dQX' ⟨hdQX', _, _, _⟩ ↦ huniq dQX' hdQX'⟩

end Theorem23

end Papers.arxiv_2502_04698
