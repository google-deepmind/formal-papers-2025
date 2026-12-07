module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.CommutatorApproximations

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Perturbation Sensitivity of Rotation Metrics, Semi-Metrics, and Illustrative Examples

This module formalizes Sections 3.5 and 4 of P. D. Ledger, W. R. B. Lionheart, and J. Elgy,
*"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms, building on `Papers.arxiv_2502_13038.CommutatorApproximations`.

## Main declarations

* **Wilkinson eigenvalue and eigenvector perturbation bounds (Section 3.5, lines 552–563)**:
  - `Papers.arxiv_2502_13038.vecEuclidNorm`, `Papers.arxiv_2502_13038.minEigGap3`: Euclidean
    vector norm on `Fin n → ℝ` and minimum adjacent eigenvalue gap on `Fin 3`.
  - `Papers.arxiv_2502_13038.orderedEigenvalues_perturbation_le`: Lipschitz stability
    `|λ_i(A) - λ_i(A + ε • S_A)| ≤ |ε| * ‖S_A‖` for all `n` (eq. 29).
  - `Papers.arxiv_2502_13038.exists_aligned_perturbed_spectral_so3`: sign-aligned `SO(3)`
    spectral basis `Q_{A_ε} ∈ SO(3)` satisfying Wilkinson's inverse-gap eigenvector perturbation
    bound (eq. 30).
* **Lemma 3.6 (eqs. 31a–b)**:
  - `Papers.arxiv_2502_13038.lemma_3_6_cos_dr_df_perturbation` and
    `Papers.arxiv_2502_13038.lemma_3_6_minSignRotDist_perturbation`: inverse-eigenvalue-gap
    perturbation bounds for `|cos d_R(Q_{A_ε}, Q_{B_ε}) - cos d_R(Q_A, Q_B)|` and
    `(1 / 4) * |d_F(Q_{A_ε}, Q_{B_ε}) ^ 2 - d_F(Q_A, Q_B) ^ 2|`, both for aligned `SO(3)`
    eigenbases and for `minSignRotDist`.
* **Lemma 3.7 and Remark 3.8 (lines 606–633)**:
  - `Papers.arxiv_2502_13038.lemma_3_7_semimetric_perturbation` and
    `Papers.arxiv_2502_13038.lemma_3_7_semimetric_perturbation_unit_entries`: gap-independent
    `O(ε)` Lipschitz stability of `dEPlus`, `dEMinus`, `minAbsDE`, and `commutatorDist` for
    general `n × n` symmetric matrices.
  - `Papers.arxiv_2502_13038.remark_3_8_normMatrix_perturbation`: `O(ε)` perturbation bounds for
    the diagonal entries of `normMatrixM` and `normMatrixN`.
* **Section 4 illustrative `3 × 3` symmetric matrices**:
  - `Papers.arxiv_2502_13038.exampleMatrix1` and
    `Papers.arxiv_2502_13038.exampleMatrix1_well_separated`: well-separated distinct eigenvalues
    `λ₀ ∈ (5, 6)`, `λ₁ ∈ (4, 9 / 2)`, `λ₂ ∈ (2, 3)` with `minEigGap3 ≥ 1 / 2`.
  - `Papers.arxiv_2502_13038.exampleMatrix2` and
    `Papers.arxiv_2502_13038.exampleMatrix2_close_distinct_eigenvalues`: family with three
    strictly distinct eigenvalues for all `|ε| ≤ 1 / 4` and an `O(|ε|)` close pair near `1`.

## Source correspondence

Corresponds to `mptnumanalpaperv8.tex` (`arXiv:2502.13038v1`):
* Section 3.5 (lines 547–637): Wilkinson eigenvalue/eigenvector
  perturbation bounds, Lemma 3.6, Lemma 3.7, and Remark 3.8 (regularizing behavior of `M(A_ε,
  B_ε)` and `N(A_ε, B_ε)`).
* Section 4 (lines 639–705): spectral properties of the two
  illustrative `3 × 3` symmetric matrices.

## Formalization Notes

None in the statements of Lemmas 3.6 and 3.7, Remark 3.8, or Section 4 (note only an intermediate
typographical omission of `2` in `6 - tr(R)` on line 602 inside the proof of Lemma 3.6 before the
correct identity `4(1 - cos θ)`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_13038

/-! ### Euclidean vector norm, minimum eigenvalue gap, and Wilkinson eigenvalue stability -/

/-- Euclidean `ℓ²` norm `√(v ⬝ᵥ v)` of a vector `v : Fin n → ℝ`. -/
def vecEuclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Unfolding equation for `vecEuclidNorm`. -/
theorem vecEuclidNorm_def {n : ℕ} (v : Fin n → ℝ) :
    vecEuclidNorm v = Real.sqrt (v ⬝ᵥ v) :=
  (rfl)

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Nonnegativity of `vecEuclidNorm`. -/
theorem vecEuclidNorm_nonneg {n : ℕ} (v : Fin n → ℝ) :
    0 ≤ vecEuclidNorm v :=
  Real.sqrt_nonneg _

/-- Squared `vecEuclidNorm` equals `v ⬝ᵥ v`. -/
@[simp]
theorem sq_vecEuclidNorm {n : ℕ} (v : Fin n → ℝ) :
    vecEuclidNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

/-- `vecEuclidNorm (-v) = vecEuclidNorm v`. -/
@[simp]
theorem vecEuclidNorm_neg {n : ℕ} (v : Fin n → ℝ) :
    vecEuclidNorm (-v) = vecEuclidNorm v := by
  simp [vecEuclidNorm_def]

private lemma dotProduct_cauchy_schwarz_sq {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hv : v ⬝ᵥ v = 0
  · have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hv
        i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp h0
    have huv : u ⬝ᵥ v = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hv0 i]
    simp [hv, huv]
  · have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm hv)
    let t : ℝ := (u ⬝ᵥ v) / (v ⬝ᵥ v)
    have hnn : 0 ≤ ∑ i : Fin n, (u i - t * v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin n, (u i - t * v i) ^ 2 =
        (u ⬝ᵥ u) - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v) := by
      have hpt : ∀ i : Fin n, (u i - t * v i) ^ 2 =
          (u i * u i - 2 * (t * (u i * v i))) + t ^ 2 * (v i * v i) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [dotProduct]; ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn hv_pos.le
    have hident : ((u ⬝ᵥ u) - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v)) * (v ⬝ᵥ v) =
        (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
      dsimp [t]; field_simp; ring
    linarith

/-- Cauchy–Schwarz inequality `|u ⬝ᵥ v| ≤ vecEuclidNorm u * vecEuclidNorm v`. -/
theorem abs_dotProduct_le_vecEuclidNorm {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ vecEuclidNorm u * vecEuclidNorm v := by
  have hcs := dotProduct_cauchy_schwarz_sq u v
  rw [← sq_vecEuclidNorm u, ← sq_vecEuclidNorm v, ← mul_pow] at hcs
  exact (sq_le_sq.mp (by simpa [sq_abs] using hcs)).trans_eq
    (abs_of_nonneg (mul_nonneg (vecEuclidNorm_nonneg u) (vecEuclidNorm_nonneg v)))

/-- Frobenius compatibility `vecEuclidNorm (M *ᵥ v) ≤ ‖M‖ * vecEuclidNorm v`. -/
theorem vecEuclidNorm_mulVec_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    vecEuclidNorm (M *ᵥ v) ≤ ‖M‖ * vecEuclidNorm v := by
  have hsq : vecEuclidNorm (M *ᵥ v) ^ 2 ≤ (‖M‖ * vecEuclidNorm v) ^ 2 := by
    rw [sq_vecEuclidNorm, mul_pow, sq_vecEuclidNorm, frobenius_norm_sq_eq_sum_sq]
    calc
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ i : Fin n, (M.row i ⬝ᵥ v) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, sq]
      _ ≤ ∑ i : Fin n, (M.row i ⬝ᵥ M.row i) * (v ⬝ᵥ v) :=
        Finset.sum_le_sum fun i _ ↦ dotProduct_cauchy_schwarz_sq (M.row i) v
      _ = (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) * (v ⬝ᵥ v) := by
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [dotProduct, sq]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (vecEuclidNorm_nonneg v))

/-- Symmetry preservation under real linear perturbation `A + ε • S`. -/
theorem isHermitian_add_smul {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hS : S.IsHermitian) (ε : ℝ) :
    (A + ε • S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA hS ⊢
  rw [Matrix.transpose_add, Matrix.transpose_smul, hA, hS]

/-- **Wilkinson eigenvalue perturbation bound (Section 3.5, eq. 29, line 554)**:
`|λ_i(A) - λ_i(A + ε • S_A)| ≤ |ε| * ‖S_A‖` (with constant `C = 1` when `‖S_A‖ = 1`). -/
theorem orderedEigenvalues_perturbation_le {n : ℕ} {A S_A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {ε : ℝ} (hAε : (A + ε • S_A).IsHermitian) (i : Fin n) :
    |orderedEigenvalues hA i - orderedEigenvalues hAε i| ≤ |ε| * ‖S_A‖ := by
  have hsingle : (orderedEigenvalues hA i - orderedEigenvalues hAε i) ^ 2 ≤
      ∑ j : Fin n, (orderedEigenvalues hA j - orderedEigenvalues hAε j) ^ 2 :=
    Finset.single_le_sum
      (f := fun j : Fin n ↦ (orderedEigenvalues hA j - orderedEigenvalues hAε j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hhw := sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hAε
  have hdiff : A - (A + ε • S_A) = -(ε • S_A) := by abel
  have hnorm : ‖A - (A + ε • S_A)‖ = |ε| * ‖S_A‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
  have hsq : |orderedEigenvalues hA i - orderedEigenvalues hAε i| ^ 2 ≤ (|ε| * ‖S_A‖) ^ 2 := by
    rw [sq_abs, ← hnorm]; exact hsingle.trans hhw
  exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg ε) (norm_nonneg S_A))

/-- Minimum adjacent eigenvalue gap `min(λ₀ - λ₁, λ₁ - λ₂)` of a `3 × 3` symmetric matrix `A`. -/
def minEigGap3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) : ℝ :=
  min (orderedEigenvalues hA 0 - orderedEigenvalues hA 1)
    (orderedEigenvalues hA 1 - orderedEigenvalues hA 2)

/-- Unfolding equation for `minEigGap3`. -/
theorem minEigGap3_def {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    minEigGap3 hA =
      min (orderedEigenvalues hA 0 - orderedEigenvalues hA 1)
        (orderedEigenvalues hA 1 - orderedEigenvalues hA 2) :=
  (rfl)

/-- `minEigGap3 hA` is nonnegative, and strictly positive iff `A` has strictly decreasing
eigenvalues. -/
theorem minEigGap3_pos_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    0 < minEigGap3 hA ↔ StrictAnti hA.eigenvalues₀ := by
  rw [← strictAnti_orderedEigenvalues_iff hA, minEigGap3_def, lt_min_iff]
  constructor
  · rintro ⟨h01, h12⟩ i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij.ne
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; linarith
    · dsimp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]; linarith
    · exact absurd hij (by decide)
    · exact absurd rfl hij.ne
    · dsimp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; linarith
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd rfl hij.ne
  · intro hs
    exact ⟨sub_pos.mpr (hs (by decide)), sub_pos.mpr (hs (by decide))⟩

/-- `minEigGap3 hA` lower-bounds `|λ_i(A) - λ_j(A)|` for every off-diagonal pair `i ≠ j`. -/
theorem minEigGap3_le_abs_sub_of_ne {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    {i j : Fin 3} (hij : i ≠ j) :
    minEigGap3 hA ≤ |orderedEigenvalues hA i - orderedEigenvalues hA j| := by
  have ha := orderedEigenvalues_antitone hA
  have h01 : 0 ≤ orderedEigenvalues hA 0 - orderedEigenvalues hA 1 :=
    sub_nonneg.mpr (ha (by decide))
  have h12 : 0 ≤ orderedEigenvalues hA 1 - orderedEigenvalues hA 2 :=
    sub_nonneg.mpr (ha (by decide))
  have hm1 : minEigGap3 hA ≤ orderedEigenvalues hA 0 - orderedEigenvalues hA 1 :=
    min_le_left _ _
  have hm2 : minEigGap3 hA ≤ orderedEigenvalues hA 1 - orderedEigenvalues hA 2 :=
    min_le_right _ _
  have h02 : 0 ≤ orderedEigenvalues hA 0 - orderedEigenvalues hA 2 := by linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [abs_of_nonneg h01]; exact hm1
  · dsimp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
    rw [abs_of_nonneg h02]; linarith
  · dsimp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
    rw [abs_sub_comm, abs_of_nonneg h01]; exact hm1
  · exact absurd rfl hij
  · dsimp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [abs_of_nonneg h12]; exact hm2
  · dsimp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue]
    rw [abs_sub_comm, abs_of_nonneg h02]; linarith
  · dsimp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue]
    rw [abs_sub_comm, abs_of_nonneg h12]; exact hm2
  · exact absurd rfl hij

/-! ### Wilkinson eigenvector perturbation bound and Lemma 3.6 -/

private lemma col_transpose_dot_col_transpose_of_orth {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (i k : Fin n) :
    Qᵀ.col i ⬝ᵥ Qᵀ.col k = if i = k then 1 else 0 := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hentry := congrFun (congrFun hQQ i) k
  simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply, Matrix.one_apply] using hentry

private lemma vecEuclidNorm_col_transpose_of_orth {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    vecEuclidNorm (Qᵀ.col i) = 1 := by
  rw [vecEuclidNorm_def, col_transpose_dot_col_transpose_of_orth hQ i i]; simp

private lemma basis_expand_of_orth {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (v : Fin n → ℝ) :
    v = ∑ k : Fin n, (Qᵀ.col k ⬝ᵥ v) • Qᵀ.col k ∧
      v ⬝ᵥ v = ∑ k : Fin n, (Qᵀ.col k ⬝ᵥ v) ^ 2 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hexp : v = ∑ k : Fin n, (Qᵀ.col k ⬝ᵥ v) • Qᵀ.col k := by
    have hv : v = (Qᵀ * Q) *ᵥ v := by rw [hQtQ, Matrix.one_mulVec]
    ext r
    conv_lhs => rw [hv, ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  refine ⟨hexp, ?_⟩
  have hQv : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v :=
    (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hQ) v v
  rw [← hQv]
  simp [dotProduct, Matrix.mulVec, Matrix.col_apply, sq]

private lemma trace_le_one_of_orth_det_neg_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : M.det = -1) :
    M.trace ≤ 1 := by
  have hneg_orth : (-M) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, neg_mul_neg]
    exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM
  have hneg_det : (-M).det = 1 := by
    rw [Matrix.det_neg, Fintype.card_fin, hdet]
    norm_num
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨-M, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hneg_orth, hneg_det⟩⟩
  have hcos : -1 ≤ Real.cos (riemannianDistSO3 R 1) := Real.neg_one_le_cos _
  rw [cos_riemannianDistSO3] at hcos
  have htr : (R.1 * (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1ᵀ).trace = -M.trace := by
    simp [R]
  rw [htr] at hcos
  linarith

/-- **Wilkinson sign-aligned `SO(3)` eigenvector perturbation theorem (Section 3.5, eq. 30)**:
if `A` has strictly decreasing eigenvalues with gap `minEigGap3 hA`,
`‖S_A‖ ≤ 1`, and `0 ≤ ε ≤ minEigGap3 hA / 16`, then `A_ε = A + ε • S_A` also has strictly
decreasing eigenvalues and admits a sign-aligned `SO(3)` eigenbasis `QAε` whose eigenvectors
`q_i(A_ε) = QAε.1ᵀ.col i` satisfy eq. (30) with universal constant `C = 3`. -/
theorem exists_aligned_perturbed_spectral_so3 {A S_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (QA : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAspec : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hSA : S_A.IsHermitian) (hSA_norm : ‖S_A‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_small : ε ≤ minEigGap3 hA / 16) :
    let hAε := isHermitian_add_smul hA hSA ε
    StrictAnti hAε.eigenvalues₀ ∧
      ∃ QAε : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        A + ε • S_A = QAε.1ᵀ * Matrix.diagonal (orderedEigenvalues hAε) * QAε.1 ∧
        ∀ i : Fin 3,
          vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) ≤
            3 * ε * ∑ j ∈ Finset.univ.erase i,
              (|(QA.1ᵀ.col j) ⬝ᵥ (S_A *ᵥ QA.1ᵀ.col i)| /
                |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
                vecEuclidNorm (QA.1ᵀ.col j) := by
  intro hAε
  have hgap_pos : 0 < minEigGap3 hA := (minEigGap3_pos_iff hA).mpr hsA
  have heig_pert (r : Fin 3) : |orderedEigenvalues hA r - orderedEigenvalues hAε r| ≤ ε := by
    have hp := orderedEigenvalues_perturbation_le hA hAε r
    rw [abs_of_nonneg hε0] at hp
    exact hp.trans (mul_le_of_le_one_right hε0 hSA_norm)
  have hsAε : StrictAnti hAε.eigenvalues₀ := by
    rw [← minEigGap3_pos_iff hAε, minEigGap3_def, lt_min_iff]
    have h0 := abs_le.mp (heig_pert 0)
    have h1 := abs_le.mp (heig_pert 1)
    have h2 := abs_le.mp (heig_pert 2)
    have hm1 : minEigGap3 hA ≤ orderedEigenvalues hA 0 - orderedEigenvalues hA 1 := min_le_left _ _
    have hm2 : minEigGap3 hA ≤ orderedEigenvalues hA 1 - orderedEigenvalues hA 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  refine ⟨hsAε, ?_⟩
  let QA₀ := chosenSpectralRot hAε
  have hQA₀_spec : A + ε • S_A = QA₀.1ᵀ * Matrix.diagonal (orderedEigenvalues hAε) * QA₀.1 :=
    chosenSpectralRot_spec hAε
  let q : Fin 3 → Fin 3 → ℝ := fun k ↦ QA.1ᵀ.col k
  let s : Fin 3 → ℝ := fun i ↦ if 0 ≤ q i ⬝ᵥ QA₀.1ᵀ.col i then 1 else -1
  have hs_pm (i : Fin 3) : s i = 1 ∨ s i = -1 := by
    dsimp only [s]; split_ifs <;> simp
  have hs_sq (i : Fin 3) : s i * s i = 1 := by
    rcases hs_pm i with h | h <;> simp [h]
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal s * QA₀.1
  have hDs_orth : Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hs_sq i]
    · simp [hij]
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hDs_orth QA₀.2.1
  have hU_spec : A + ε • S_A = Uᵀ * Matrix.diagonal (orderedEigenvalues hAε) * U := by
    have hdiag_conj : Matrix.diagonal s * Matrix.diagonal (orderedEigenvalues hAε) *
        Matrix.diagonal s = Matrix.diagonal (orderedEigenvalues hAε) := by
      simp only [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      linear_combination orderedEigenvalues hAε i * hs_sq i
    calc
      A + ε • S_A = QA₀.1ᵀ * Matrix.diagonal (orderedEigenvalues hAε) * QA₀.1 := hQA₀_spec
      _ = QA₀.1ᵀ * (Matrix.diagonal s * Matrix.diagonal (orderedEigenvalues hAε) *
            Matrix.diagonal s) * QA₀.1 := by rw [hdiag_conj]
      _ = Uᵀ * Matrix.diagonal (orderedEigenvalues hAε) * U := by
        simp only [U, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  let qε : Fin 3 → Fin 3 → ℝ := fun i ↦ Uᵀ.col i
  have hqε_eq (i : Fin 3) : qε i = s i • QA₀.1ᵀ.col i := by
    ext r
    dsimp only [qε, U, Matrix.col_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.diagonal_mul]
  have hdot_nonneg (i : Fin 3) : 0 ≤ q i ⬝ᵥ qε i := by
    rw [hqε_eq i, dotProduct_smul, smul_eq_mul]
    dsimp only [s]
    split_ifs with h <;> linarith
  have hA_symm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have hq_eig (k : Fin 3) : A *ᵥ q k = orderedEigenvalues hA k • q k :=
    mulVec_transpose_col_of_spectral hAspec k
  have hqε_eig (i : Fin 3) : (A + ε • S_A) *ᵥ qε i = orderedEigenvalues hAε i • qε i := by
    rw [hqε_eq i, Matrix.mulVec_smul, mulVec_transpose_col_of_spectral hQA₀_spec i, smul_comm]
  have hq_norm (k : Fin 3) : vecEuclidNorm (q k) = 1 :=
    vecEuclidNorm_col_transpose_of_orth QA.2.1 k
  have hqε_unit (i : Fin 3) : qε i ⬝ᵥ qε i = 1 :=
    (col_transpose_dot_col_transpose_of_orth hU_orth i i).trans (by simp)
  have hrow_bound : ∀ i : Fin 3,
      (q i - qε i) ⬝ᵥ (q i - qε i) ≤
        (3 * ε * ∑ j ∈ Finset.univ.erase i,
          |(q j) ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) ^ 2 ∧
      (1 / 2 : ℝ) < q i ⬝ᵥ qε i := by
    intro i
    let β : Fin 3 → ℝ := fun k ↦ q k ⬝ᵥ qε i
    obtain ⟨hexp, hparseval⟩ := basis_expand_of_orth QA.2.1 (qε i)
    have hsum_sq : ∑ k : Fin 3, β k ^ 2 = 1 := by
      dsimp [β]; rw [← hparseval, hqε_unit i]
    have habs_β (k : Fin 3) : |β k| ≤ 1 := by
      have hle : β k ^ 2 ≤ 1 ^ 2 := by
        rw [one_pow, ← hsum_sq]
        exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (β m)) (Finset.mem_univ k)
      simpa using hle
    have hmat_entry (j k : Fin 3) : |q j ⬝ᵥ (S_A *ᵥ q k)| ≤ 1 := by
      calc |q j ⬝ᵥ (S_A *ᵥ q k)|
          ≤ vecEuclidNorm (q j) * vecEuclidNorm (S_A *ᵥ q k) :=
            abs_dotProduct_le_vecEuclidNorm _ _
        _ ≤ 1 * (‖S_A‖ * vecEuclidNorm (q k)) := by
            rw [hq_norm j]
            exact mul_le_mul_of_nonneg_left (vecEuclidNorm_mulVec_le_frobenius S_A (q k))
              zero_le_one
        _ ≤ 1 := by rw [hq_norm k, mul_one, one_mul]; exact hSA_norm
    let Soff : ℝ := ∑ j ∈ Finset.univ.erase i, |β j|
    let Wi : ℝ := ε * ∑ j ∈ Finset.univ.erase i,
      |q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|
    have hSoff_nn : 0 ≤ Soff := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hWi_nn : 0 ≤ Wi :=
      mul_nonneg hε0 (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))
    have hβ_off (j : Fin 3) (hji : j ≠ i) :
        |β j| ≤ (4 / 3 : ℝ) * ε *
            (|q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) +
          (4 / 3 : ℝ) * (ε / minEigGap3 hA) * Soff := by
      have hgap_ij : minEigGap3 hA ≤ |orderedEigenvalues hA i - orderedEigenvalues hA j| :=
        minEigGap3_le_abs_sub_of_ne hA hji.symm
      have hij_pos : 0 < |orderedEigenvalues hA i - orderedEigenvalues hA j| :=
        hgap_pos.trans_le hgap_ij
      have hdenom : (3 / 4 : ℝ) * |orderedEigenvalues hA i - orderedEigenvalues hA j| ≤
          |orderedEigenvalues hAε i - orderedEigenvalues hA j| := by
        have htri := abs_sub_abs_le_abs_sub (orderedEigenvalues hA i - orderedEigenvalues hA j)
          (orderedEigenvalues hA i - orderedEigenvalues hAε i)
        have hrew : (orderedEigenvalues hA i - orderedEigenvalues hA j) -
            (orderedEigenvalues hA i - orderedEigenvalues hAε i) =
            orderedEigenvalues hAε i - orderedEigenvalues hA j := by ring
        rw [hrew] at htri
        have hp := heig_pert i
        linarith
      have hrel : (orderedEigenvalues hAε i - orderedEigenvalues hA j) * β j =
          ε * (q j ⬝ᵥ (S_A *ᵥ qε i)) := by
        have hdot := congrArg (fun v ↦ q j ⬝ᵥ v) (hqε_eig i)
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
        have hsym : q j ⬝ᵥ (A *ᵥ qε i) = orderedEigenvalues hA j * β j := by
          have hadj : q j ⬝ᵥ (A *ᵥ qε i) = (Aᵀ *ᵥ q j) ⬝ᵥ qε i := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
          rw [hadj, hA_symm, hq_eig j, smul_dotProduct, smul_eq_mul]
        rw [hsym] at hdot
        dsimp [β] at hdot ⊢
        linarith
      have hrhs_expand : q j ⬝ᵥ (S_A *ᵥ qε i) =
          ∑ k : Fin 3, β k * (q j ⬝ᵥ (S_A *ᵥ q k)) := by
        conv_lhs => rw [hexp]
        rw [Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hrhs_le : |q j ⬝ᵥ (S_A *ᵥ qε i)| ≤ |q j ⬝ᵥ (S_A *ᵥ q i)| + Soff := by
        rw [hrhs_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (habs_β i)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hmat_entry j k)
      have habs_rel : |orderedEigenvalues hAε i - orderedEigenvalues hA j| * |β j| ≤
          ε * (|q j ⬝ᵥ (S_A *ᵥ q i)| + Soff) := by
        rw [← abs_mul, hrel, abs_mul, abs_of_nonneg hε0]
        exact mul_le_mul_of_nonneg_left hrhs_le hε0
      have hstep1 : (3 / 4 : ℝ) * |orderedEigenvalues hA i - orderedEigenvalues hA j| * |β j| ≤
          ε * |q j ⬝ᵥ (S_A *ᵥ q i)| + ε * Soff := by
        calc (3 / 4 : ℝ) * |orderedEigenvalues hA i - orderedEigenvalues hA j| * |β j|
            ≤ |orderedEigenvalues hAε i - orderedEigenvalues hA j| * |β j| :=
              mul_le_mul_of_nonneg_right hdenom (abs_nonneg _)
          _ ≤ ε * (|q j ⬝ᵥ (S_A *ᵥ q i)| + Soff) := habs_rel
          _ = ε * |q j ⬝ᵥ (S_A *ᵥ q i)| + ε * Soff := mul_add _ _ _
      have hdiv1 : |β j| ≤
          (4 / 3 : ℝ) * ε *
            (|q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) +
          (4 / 3 : ℝ) *
            (ε / |orderedEigenvalues hA i - orderedEigenvalues hA j|) * Soff := by
        have hpos34 : 0 < (3 / 4 : ℝ) * |orderedEigenvalues hA i - orderedEigenvalues hA j| :=
          by positivity
        rw [← le_div_iff₀' hpos34] at hstep1
        refine hstep1.trans_eq ?_
        have hne : |orderedEigenvalues hA i - orderedEigenvalues hA j| ≠ 0 := hij_pos.ne'
        field_simp
      refine hdiv1.trans (add_le_add le_rfl ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hSoff_nn
      exact div_le_div_of_nonneg_left hε0 hgap_pos hgap_ij
    have hcard_erase : ((Finset.univ.erase i : Finset (Fin 3)).card : ℝ) = 2 := by
      fin_cases i <;> norm_num
    have hsum_off : Soff ≤ (4 / 3 : ℝ) * Wi + (1 / 6 : ℝ) * Soff := by
      have hs1 : Soff ≤ ∑ j ∈ Finset.univ.erase i,
          ((4 / 3 : ℝ) * ε *
            (|q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) +
          (4 / 3 : ℝ) * (ε / minEigGap3 hA) * Soff) :=
        Finset.sum_le_sum fun j hj ↦ hβ_off j (Finset.ne_of_mem_erase hj)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hcard_erase] at hs1
      have hsmall' : 2 * ((4 / 3 : ℝ) * (ε / minEigGap3 hA) * Soff) ≤ (1 / 6 : ℝ) * Soff := by
        have hrat : ε / minEigGap3 hA ≤ 1 / 16 := by
          rw [div_le_iff₀ hgap_pos]; linarith
        nlinarith
      have hWi_rew : (4 / 3 : ℝ) * ε * (∑ j ∈ Finset.univ.erase i,
          |q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) =
          (4 / 3 : ℝ) * Wi := by dsimp [Wi]; ring
      linarith
    have hSoff_le : Soff ≤ 2 * Wi := by linarith
    have hdiff_sq : (q i - qε i) ⬝ᵥ (q i - qε i) = 2 - 2 * β i := by
      have hqq : q i ⬝ᵥ q i = 1 := by
        simpa [q] using col_transpose_dot_col_transpose_of_orth QA.2.1 i i
      have hsym_dot : qε i ⬝ᵥ q i = q i ⬝ᵥ qε i := dotProduct_comm _ _
      simp only [sub_dotProduct, dotProduct_sub, hqq, hqε_unit i, hsym_dot]
      dsimp [β]; ring
    have h1_sub_sq : 1 - β i ^ 2 = ∑ j ∈ Finset.univ.erase i, β j ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ β k ^ 2) (Finset.mem_univ i)
      linarith [hsum_sq, hsplit]
    have hsum_sq_le_Soff : ∑ j ∈ Finset.univ.erase i, β j ^ 2 ≤ Soff ^ 2 := by
      have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      fin_cases i
      · dsimp only [Soff, Fin.zero_eta, Fin.isValue]
        rw [h0, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
          ← sq_abs (β 1), ← sq_abs (β 2)]
        nlinarith [abs_nonneg (β 1), abs_nonneg (β 2)]
      · dsimp only [Soff, Fin.mk_one, Fin.isValue]
        rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
          ← sq_abs (β 0), ← sq_abs (β 2)]
        nlinarith [abs_nonneg (β 0), abs_nonneg (β 2)]
      · dsimp only [Soff, Fin.reduceFinMk, Fin.isValue]
        rw [h2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
          ← sq_abs (β 0), ← sq_abs (β 1)]
        nlinarith [abs_nonneg (β 0), abs_nonneg (β 1)]
    have hdiff_le : (q i - qε i) ⬝ᵥ (q i - qε i) ≤ (3 * Wi) ^ 2 := by
      have hβi_nn : 0 ≤ β i := hdot_nonneg i
      have hβi_le1 : β i ≤ 1 := (le_abs_self _).trans (habs_β i)
      calc (q i - qε i) ⬝ᵥ (q i - qε i)
          = 2 * (1 - β i) := by rw [hdiff_sq]; ring
        _ ≤ 2 * ((1 - β i) * (1 + β i)) := by nlinarith
        _ = 2 * (1 - β i ^ 2) := by ring
        _ = 2 * ∑ j ∈ Finset.univ.erase i, β j ^ 2 := by rw [h1_sub_sq]
        _ ≤ 2 * Soff ^ 2 := mul_le_mul_of_nonneg_left hsum_sq_le_Soff zero_le_two
        _ ≤ 2 * (2 * Wi) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSoff_nn hSoff_le 2) zero_le_two
        _ ≤ (3 * Wi) ^ 2 := by nlinarith [sq_nonneg Wi]
    have hWi_le : Wi ≤ 1 / 8 := by
      have hsum_le : (∑ j ∈ Finset.univ.erase i,
          |q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) ≤
          2 / minEigGap3 hA := by
        calc _ ≤ ∑ j ∈ Finset.univ.erase i, (1 / minEigGap3 hA) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              calc |q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|
                  ≤ 1 / |orderedEigenvalues hA i - orderedEigenvalues hA j| :=
                    div_le_div_of_nonneg_right (hmat_entry j i) (abs_nonneg _)
                _ ≤ 1 / minEigGap3 hA :=
                    div_le_div_of_nonneg_left zero_le_one hgap_pos
                      (minEigGap3_le_abs_sub_of_ne hA hji.symm)
          _ = 2 / minEigGap3 hA := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]; ring
      calc Wi ≤ ε * (2 / minEigGap3 hA) := mul_le_mul_of_nonneg_left hsum_le hε0
        _ ≤ (minEigGap3 hA / 16) * (2 / minEigGap3 hA) :=
            mul_le_mul_of_nonneg_right hε_small (by positivity)
        _ = 1 / 8 := by have hne := hgap_pos.ne'; field_simp; ring
    have hdot_gt : (1 / 2 : ℝ) < β i := by
      have h9 : (3 * Wi) ^ 2 ≤ (3 * (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith [hdiff_sq, hdiff_le, h9]
    refine ⟨?_, hdot_gt⟩
    simpa [Wi, mul_assoc] using hdiff_le
  have hU_det : U.det = 1 := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := U * QA.1ᵀ
    have hQA_t_orth : QA.1ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by
        rw [Matrix.transpose_transpose]
        exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QA.2.1)
    have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hU_orth hQA_t_orth
    have hM_diag (i : Fin 3) : M i i = q i ⬝ᵥ qε i := by
      simp [M, q, qε, Matrix.mul_apply, dotProduct, mul_comm]
    have hM_tr : 1 < M.trace := by
      rw [Matrix.trace_fin_three, hM_diag 0, hM_diag 1, hM_diag 2]
      linarith [(hrow_bound 0).2, (hrow_bound 1).2, (hrow_bound 2).2]
    have hM_det : M.det = 1 := by
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hM_orth with hd | hd
      · exact hd
      · linarith [trace_le_one_of_orth_det_neg_one hM_orth hd]
    have hU_eq : U = M * QA.1 := by
      dsimp [M]
      rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QA.2.1, Matrix.mul_one]
    rw [hU_eq, Matrix.det_mul, hM_det, (Matrix.mem_specialOrthogonalGroup_iff.mp QA.2).2, mul_one]
  let QAε : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨U, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hU_orth, hU_det⟩⟩
  refine ⟨QAε, hU_spec, fun i ↦ ?_⟩
  have hsq := (hrow_bound i).1
  have hrhs_eq :
      3 * ε * (∑ j ∈ Finset.univ.erase i,
        |q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) =
      3 * ε * ∑ j ∈ Finset.univ.erase i,
        (|q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
          vecEuclidNorm (q j) := by
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hq_norm j, mul_one]
  have hrhs_nn : 0 ≤ 3 * ε * ∑ j ∈ Finset.univ.erase i,
      (|q j ⬝ᵥ (S_A *ᵥ q i)| / |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
        vecEuclidNorm (q j) :=
    mul_nonneg (mul_nonneg (by norm_num) hε0)
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) (vecEuclidNorm_nonneg _))
  rw [hrhs_eq] at hsq
  exact le_of_sq_le_sq (by rw [sq_vecEuclidNorm]; exact hsq) hrhs_nn

/-- **Lemma 3.6 (eqs. 31a–b)**: for `3 × 3` symmetric matrices `A, B` with strictly decreasing
eigenvalues and symmetric perturbations `‖S_A‖ ≤ 1`, `‖S_B‖ ≤ 1`, for sufficiently small
`ε > 0` (`0 ≤ ε ≤ ε₀`) the aligned `SO(3)` spectral rotations `QAε, QBε` satisfy both (31a) and
(31b) with universal constant `C = 3 / 2`. -/
theorem lemma_3_6_cos_dr_df_perturbation {A B S_A S_B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : StrictAnti hA.eigenvalues₀) (hsB : StrictAnti hB.eigenvalues₀)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAspec : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1)
    (hSA : S_A.IsHermitian) (hSB : S_B.IsHermitian)
    (hSA_norm : ‖S_A‖ ≤ 1) (hSB_norm : ‖S_B‖ ≤ 1) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      let hAε := isHermitian_add_smul hA hSA ε
      let hBε := isHermitian_add_smul hB hSB ε
      ∃ QAε QBε : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        A + ε • S_A = QAε.1ᵀ * Matrix.diagonal (orderedEigenvalues hAε) * QAε.1 ∧
        B + ε • S_B = QBε.1ᵀ * Matrix.diagonal (orderedEigenvalues hBε) * QBε.1 ∧
        (1 / 4 : ℝ) * |chordalDistSOn QAε QBε ^ 2 - chordalDistSOn QA QB ^ 2| =
          |Real.cos (riemannianDistSO3 QAε QBε) - Real.cos (riemannianDistSO3 QA QB)| ∧
        |Real.cos (riemannianDistSO3 QAε QBε) - Real.cos (riemannianDistSO3 QA QB)| ≤
          (3 / 2 : ℝ) * ε *
            (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
              ((|(QA.1ᵀ.col j) ⬝ᵥ (S_A *ᵥ QA.1ᵀ.col i)| /
                  |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
                  vecEuclidNorm (QA.1ᵀ.col j) * vecEuclidNorm (QB.1ᵀ.col i) +
                (|(QB.1ᵀ.col j) ⬝ᵥ (S_B *ᵥ QB.1ᵀ.col i)| /
                  |orderedEigenvalues hB i - orderedEigenvalues hB j|) *
                  vecEuclidNorm (QB.1ᵀ.col j) * vecEuclidNorm (QA.1ᵀ.col i))) := by
  have hgapA : 0 < minEigGap3 hA := (minEigGap3_pos_iff hA).mpr hsA
  have hgapB : 0 < minEigGap3 hB := (minEigGap3_pos_iff hB).mpr hsB
  refine ⟨min (minEigGap3 hA) (minEigGap3 hB) / 16, by positivity, fun {ε} hε0 hε_small ↦ ?_⟩
  intro hAε hBε
  have hεA : ε ≤ minEigGap3 hA / 16 :=
    hε_small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεB : ε ≤ minEigGap3 hB / 16 :=
    hε_small.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨_, QAε, hQAε_spec, hQAε_err⟩ :=
    exists_aligned_perturbed_spectral_so3 hA hsA QA hAspec hSA hSA_norm hε0 hεA
  obtain ⟨_, QBε, hQBε_spec, hQBε_err⟩ :=
    exists_aligned_perturbed_spectral_so3 hB hsB QB hBspec hSB hSB_norm hε0 hεB
  refine ⟨QAε, QBε, hQAε_spec, hQBε_spec, ?_, ?_⟩
  · rw [chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3,
      chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3]
    have hrew : 4 * (1 - Real.cos (riemannianDistSO3 QAε QBε)) -
        4 * (1 - Real.cos (riemannianDistSO3 QA QB)) =
        -4 * (Real.cos (riemannianDistSO3 QAε QBε) - Real.cos (riemannianDistSO3 QA QB)) := by
      ring
    rw [hrew, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]; ring
  · rw [cos_riemannianDistSO3, cos_riemannianDistSO3]
    have htr_eq (P Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        (P.1 * Q.1ᵀ).trace = ∑ i : Fin 3, (P.1ᵀ.col i) ⬝ᵥ (Q.1ᵀ.col i) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.col_apply]
    have hsub_div : ((QAε.1 * QBε.1ᵀ).trace - 1) / 2 - ((QA.1 * QB.1ᵀ).trace - 1) / 2 =
        (1 / 2 : ℝ) * ((QAε.1 * QBε.1ᵀ).trace - (QA.1 * QB.1ᵀ).trace) := by ring
    rw [hsub_div, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, htr_eq, htr_eq,
      ← Finset.sum_sub_distrib]
    have hterm (i : Fin 3) :
        |(QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i)| ≤
          vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) * vecEuclidNorm (QB.1ᵀ.col i) +
            vecEuclidNorm (QB.1ᵀ.col i - QBε.1ᵀ.col i) * vecEuclidNorm (QA.1ᵀ.col i) := by
      have htel : (QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i) =
          -((QA.1ᵀ.col i - QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i)) -
            (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i - QBε.1ᵀ.col i) := by
        simp only [sub_dotProduct, dotProduct_sub]; ring
      rw [htel]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      have h1 := abs_dotProduct_le_vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) (QBε.1ᵀ.col i)
      have h2 := abs_dotProduct_le_vecEuclidNorm (QA.1ᵀ.col i) (QB.1ᵀ.col i - QBε.1ᵀ.col i)
      rw [vecEuclidNorm_col_transpose_of_orth QBε.2.1 i,
        ← vecEuclidNorm_col_transpose_of_orth QB.2.1 i] at h1
      linarith
    calc
      (1 / 2 : ℝ) * |∑ i : Fin 3,
          ((QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i))|
          ≤ (1 / 2 : ℝ) * ∑ i : Fin 3,
              |(QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 3,
            (vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) * vecEuclidNorm (QB.1ᵀ.col i) +
              vecEuclidNorm (QB.1ᵀ.col i - QBε.1ᵀ.col i) * vecEuclidNorm (QA.1ᵀ.col i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 3,
            ((3 * ε * ∑ j ∈ Finset.univ.erase i,
                (|(QA.1ᵀ.col j) ⬝ᵥ (S_A *ᵥ QA.1ᵀ.col i)| /
                  |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
                  vecEuclidNorm (QA.1ᵀ.col j)) * vecEuclidNorm (QB.1ᵀ.col i) +
              (3 * ε * ∑ j ∈ Finset.univ.erase i,
                (|(QB.1ᵀ.col j) ⬝ᵥ (S_B *ᵥ QB.1ᵀ.col i)| /
                  |orderedEigenvalues hB i - orderedEigenvalues hB j|) *
                  vecEuclidNorm (QB.1ᵀ.col j)) * vecEuclidNorm (QA.1ᵀ.col i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ add_le_add
            (mul_le_mul_of_nonneg_right (hQAε_err i) (vecEuclidNorm_nonneg _))
            (mul_le_mul_of_nonneg_right (hQBε_err i) (vecEuclidNorm_nonneg _))) (by norm_num)
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_sup'_sub_sup'_le {ι : Type*} [Fintype ι]
    {hne : (Finset.univ : Finset ι).Nonempty}
    (f g : ι → ℝ) {M : ℝ} (hbound : ∀ x : ι, |f x - g x| ≤ M) :
    |Finset.univ.sup' hne f - Finset.univ.sup' hne g| ≤ M := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' hne f
    have hy := Finset.le_sup' g (Finset.mem_univ x)
    linarith [(abs_sub_le_iff.mp (hbound x)).1]
  · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' hne g
    have hx := Finset.le_sup' f (Finset.mem_univ y)
    linarith [(abs_sub_le_iff.mp (hbound y)).2]

/-- **Sign-orbit invariant Lemma 3.6 (`minSignRotDist` form)**: for ANY choices of `SO(3)`
spectral bases `QA, QB, QA₁, QB₁` diagonalizing `A, B, A_ε, B_ε`, for sufficiently small
`ε > 0` (`0 ≤ ε ≤ ε₀`), the minimum-over-sign-flips distances `minSignRotDist riemannianDistSO3`
and `minSignRotDist chordalDistSOn` satisfy Lemma 3.6 with universal constant `C = 3 / 2`. -/
theorem lemma_3_6_minSignRotDist_perturbation {A B S_A S_B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : StrictAnti hA.eigenvalues₀) (hsB : StrictAnti hB.eigenvalues₀)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAspec : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1)
    (hSA : S_A.IsHermitian) (hSB : S_B.IsHermitian)
    (hSA_norm : ‖S_A‖ ≤ 1) (hSB_norm : ‖S_B‖ ≤ 1) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      ∀ (QA₁ QB₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
        A + ε • S_A =
          QA₁.1ᵀ * Matrix.diagonal (orderedEigenvalues (isHermitian_add_smul hA hSA ε)) * QA₁.1 →
        B + ε • S_B =
          QB₁.1ᵀ * Matrix.diagonal (orderedEigenvalues (isHermitian_add_smul hB hSB ε)) * QB₁.1 →
        let Bnd := (3 / 2 : ℝ) * ε *
          (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            ((|(QA.1ᵀ.col j) ⬝ᵥ (S_A *ᵥ QA.1ᵀ.col i)| /
                |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
                vecEuclidNorm (QA.1ᵀ.col j) * vecEuclidNorm (QB.1ᵀ.col i) +
              (|(QB.1ᵀ.col j) ⬝ᵥ (S_B *ᵥ QB.1ᵀ.col i)| /
                |orderedEigenvalues hB i - orderedEigenvalues hB j|) *
                vecEuclidNorm (QB.1ᵀ.col j) * vecEuclidNorm (QA.1ᵀ.col i)))
        |Real.cos (minSignRotDist riemannianDistSO3 QA₁ QB₁) -
            Real.cos (minSignRotDist riemannianDistSO3 QA QB)| ≤ Bnd ∧
          (1 / 4 : ℝ) * |minSignRotDist chordalDistSOn QA₁ QB₁ ^ 2 -
              minSignRotDist chordalDistSOn QA QB ^ 2| ≤ Bnd := by
  have hgapA : 0 < minEigGap3 hA := (minEigGap3_pos_iff hA).mpr hsA
  have hgapB : 0 < minEigGap3 hB := (minEigGap3_pos_iff hB).mpr hsB
  refine ⟨min (minEigGap3 hA) (minEigGap3 hB) / 16, by positivity,
    fun {ε} hε0 hε_small QA₁ QB₁ hQA₁ hQB₁ ↦ ?_⟩
  intro Bnd
  let hAε := isHermitian_add_smul hA hSA ε
  let hBε := isHermitian_add_smul hB hSB ε
  have hεA : ε ≤ minEigGap3 hA / 16 :=
    hε_small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεB : ε ≤ minEigGap3 hB / 16 :=
    hε_small.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨hsAε, QAε, hQAε_spec, hQAε_err⟩ :=
    exists_aligned_perturbed_spectral_so3 hA hsA QA hAspec hSA hSA_norm hε0 hεA
  obtain ⟨hsBε, QBε, hQBε_spec, hQBε_err⟩ :=
    exists_aligned_perturbed_spectral_so3 hB hsB QB hBspec hSB hSB_norm hε0 hεB
  let TA : evenSignDiagGroup 3 :=
    ⟨QA₁ * QAε⁻¹, eq_mul_evenSignDiagGroup_of_spectral_eq hAε hsAε hQAε_spec hQA₁⟩
  let TB : evenSignDiagGroup 3 :=
    ⟨QB₁ * QBε⁻¹, eq_mul_evenSignDiagGroup_of_spectral_eq hBε hsBε hQBε_spec hQB₁⟩
  have hQA₁_eq : QA₁ = TA.1 * QAε := by
    change QA₁ = (QA₁ * QAε⁻¹) * QAε; rw [mul_assoc, inv_mul_cancel, mul_one]
  have hQB₁_eq : QB₁ = TB.1 * QBε := by
    change QB₁ = (QB₁ * QBε⁻¹) * QBε; rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [hQA₁_eq, hQB₁_eq, minSignRotDist_mul_left riemannianDistSO3_mul_left,
    minSignRotDist_mul_right, minSignRotDist_mul_left chordalDistSOn_mul_left,
    minSignRotDist_mul_right]
  have hcos_sup (P Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Real.cos (minSignRotDist riemannianDistSO3 P Q) =
        Finset.univ.sup' (evenSignDiagGroup_nonempty 3)
          fun S : evenSignDiagGroup 3 ↦ Real.cos (riemannianDistSO3 P (S.1 * Q)) := by
    obtain ⟨S₀, hS₀⟩ := exists_minSignRotDist_eq riemannianDistSO3 P Q
    apply le_antisymm
    · rw [hS₀]
      exact Finset.le_sup' (fun S : evenSignDiagGroup 3 ↦ Real.cos (riemannianDistSO3 P (S.1 * Q)))
        (Finset.mem_univ S₀)
    · refine Finset.sup'_le _ _ fun S _ ↦ ?_
      rw [hS₀]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨riemannianDistSO3_nonneg _ _, riemannianDistSO3_le_pi _ _⟩
        ⟨riemannianDistSO3_nonneg _ _, riemannianDistSO3_le_pi _ _⟩
        (hS₀ ▸ minSignRotDist_le riemannianDistSO3 P Q S)
  have hchord_sq_eq (P Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      minSignRotDist chordalDistSOn P Q ^ 2 =
        4 * (1 - Real.cos (minSignRotDist riemannianDistSO3 P Q)) := by
    have hinf_sq : minSignRotDist chordalDistSOn P Q ^ 2 =
        Finset.univ.inf' (evenSignDiagGroup_nonempty 3)
          fun S : evenSignDiagGroup 3 ↦ chordalDistSOn P (S.1 * Q) ^ 2 := by
      obtain ⟨S₀, hS₀⟩ := exists_minSignRotDist_eq chordalDistSOn P Q
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun S _ ↦ ?_
        exact pow_le_pow_left₀
          (minSignRotDist_nonneg (fun _ _ ↦ by rw [chordalDistSOn_def]; exact norm_nonneg _) P Q)
          (minSignRotDist_le chordalDistSOn P Q S) 2
      · rw [hS₀]
        exact Finset.inf'_le (fun S : evenSignDiagGroup 3 ↦ chordalDistSOn P (S.1 * Q) ^ 2)
          (Finset.mem_univ S₀)
    rw [hinf_sq, hcos_sup]
    obtain ⟨S₁, -, hS₁⟩ := Finset.exists_mem_eq_sup' (evenSignDiagGroup_nonempty 3)
      fun S : evenSignDiagGroup 3 ↦ Real.cos (riemannianDistSO3 P (S.1 * Q))
    apply le_antisymm
    · have hle := Finset.inf'_le (fun S : evenSignDiagGroup 3 ↦ chordalDistSOn P (S.1 * Q) ^ 2)
        (Finset.mem_univ S₁)
      rw [chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3, ← hS₁] at hle
      exact hle
    · refine Finset.le_inf' _ _ fun S _ ↦ ?_
      rw [chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3]
      have hle := Finset.le_sup'
        (fun X : evenSignDiagGroup 3 ↦ Real.cos (riemannianDistSO3 P (X.1 * Q)))
        (Finset.mem_univ S)
      linarith
  have hS_bound (S : evenSignDiagGroup 3) :
      |Real.cos (riemannianDistSO3 QAε (S.1 * QBε)) -
        Real.cos (riemannianDistSO3 QA (S.1 * QB))| ≤ Bnd := by
    obtain ⟨s, hs, hSd⟩ := (mem_evenSignDiagGroup_iff S.1).mp S.2
    have hcol (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
        (S.1.1 * M)ᵀ.col i = s i • Mᵀ.col i := by
      ext r
      dsimp only [Matrix.col_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
      rw [hSd, Matrix.diagonal_mul]
    have hs_abs (i : Fin 3) : |s i| = 1 := by
      rcases hs i with h | h <;> simp [h]
    rw [cos_riemannianDistSO3, cos_riemannianDistSO3]
    have htr_eq (P Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        (P.1 * Q.1ᵀ).trace = ∑ i : Fin 3, (P.1ᵀ.col i) ⬝ᵥ (Q.1ᵀ.col i) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.col_apply]
    have hsub_div : ((QAε.1 * (S.1 * QBε).1ᵀ).trace - 1) / 2 -
        ((QA.1 * (S.1 * QB).1ᵀ).trace - 1) / 2 =
        (1 / 2 : ℝ) * ((QAε.1 * (S.1 * QBε).1ᵀ).trace - (QA.1 * (S.1 * QB).1ᵀ).trace) := by ring
    rw [hsub_div, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, htr_eq, htr_eq,
      ← Finset.sum_sub_distrib]
    have hterm (i : Fin 3) :
        |(QAε.1ᵀ.col i) ⬝ᵥ ((S.1 * QBε).1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ ((S.1 * QB).1ᵀ.col i)| ≤
          vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) * vecEuclidNorm (QB.1ᵀ.col i) +
            vecEuclidNorm (QB.1ᵀ.col i - QBε.1ᵀ.col i) * vecEuclidNorm (QA.1ᵀ.col i) := by
      change |(QAε.1ᵀ.col i) ⬝ᵥ ((S.1.1 * QBε.1)ᵀ.col i) -
          (QA.1ᵀ.col i) ⬝ᵥ ((S.1.1 * QB.1)ᵀ.col i)| ≤ _
      rw [hcol QBε.1 i, hcol QB.1 i, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_sub, abs_mul, hs_abs i, one_mul]
      have htel : (QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i) - (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i) =
          -((QA.1ᵀ.col i - QAε.1ᵀ.col i) ⬝ᵥ (QBε.1ᵀ.col i)) -
            (QA.1ᵀ.col i) ⬝ᵥ (QB.1ᵀ.col i - QBε.1ᵀ.col i) := by
        simp only [sub_dotProduct, dotProduct_sub]; ring
      rw [htel]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      have h1 := abs_dotProduct_le_vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) (QBε.1ᵀ.col i)
      have h2 := abs_dotProduct_le_vecEuclidNorm (QA.1ᵀ.col i) (QB.1ᵀ.col i - QBε.1ᵀ.col i)
      rw [vecEuclidNorm_col_transpose_of_orth QBε.2.1 i,
        ← vecEuclidNorm_col_transpose_of_orth QB.2.1 i] at h1
      linarith
    calc
      (1 / 2 : ℝ) * |∑ i : Fin 3,
          ((QAε.1ᵀ.col i) ⬝ᵥ ((S.1 * QBε).1ᵀ.col i) -
            (QA.1ᵀ.col i) ⬝ᵥ ((S.1 * QB).1ᵀ.col i))|
          ≤ (1 / 2 : ℝ) * ∑ i : Fin 3,
              (vecEuclidNorm (QA.1ᵀ.col i - QAε.1ᵀ.col i) * vecEuclidNorm (QB.1ᵀ.col i) +
                vecEuclidNorm (QB.1ᵀ.col i - QBε.1ᵀ.col i) * vecEuclidNorm (QA.1ᵀ.col i)) := by
            refine mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
              (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 3,
            ((3 * ε * ∑ j ∈ Finset.univ.erase i,
                (|(QA.1ᵀ.col j) ⬝ᵥ (S_A *ᵥ QA.1ᵀ.col i)| /
                  |orderedEigenvalues hA i - orderedEigenvalues hA j|) *
                  vecEuclidNorm (QA.1ᵀ.col j)) * vecEuclidNorm (QB.1ᵀ.col i) +
              (3 * ε * ∑ j ∈ Finset.univ.erase i,
                (|(QB.1ᵀ.col j) ⬝ᵥ (S_B *ᵥ QB.1ᵀ.col i)| /
                  |orderedEigenvalues hB i - orderedEigenvalues hB j|) *
                  vecEuclidNorm (QB.1ᵀ.col j)) * vecEuclidNorm (QA.1ᵀ.col i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ add_le_add
            (mul_le_mul_of_nonneg_right (hQAε_err i) (vecEuclidNorm_nonneg _))
            (mul_le_mul_of_nonneg_right (hQBε_err i) (vecEuclidNorm_nonneg _))) (by norm_num)
      _ = Bnd := by
          dsimp [Bnd]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcos_main :
      |Real.cos (minSignRotDist riemannianDistSO3 QAε QBε) -
        Real.cos (minSignRotDist riemannianDistSO3 QA QB)| ≤ Bnd := by
    rw [hcos_sup QAε QBε, hcos_sup QA QB]
    exact abs_sup'_sub_sup'_le _ _ hS_bound
  refine ⟨hcos_main, ?_⟩
  rw [hchord_sq_eq QAε QBε, hchord_sq_eq QA QB]
  have hrew : 4 * (1 - Real.cos (minSignRotDist riemannianDistSO3 QAε QBε)) -
      4 * (1 - Real.cos (minSignRotDist riemannianDistSO3 QA QB)) =
      -4 * (Real.cos (minSignRotDist riemannianDistSO3 QAε QBε) -
        Real.cos (minSignRotDist riemannianDistSO3 QA QB)) := by ring
  rw [hrew, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
  linarith

/-! ### Lemma 3.7 and Remark 3.8: Perturbation Stability of `d_E^±`, `d_C`, `M`, and `N` -/

/-- **Lemma 3.7 (`mptnumanalpaperv8.tex`, lines 607–613)**: for any `n × n` symmetric
matrices `A, B` and symmetric perturbations `S_A, S_B` with `‖S_A‖ ≤ 1`, `‖S_B‖ ≤ 1`, for
sufficiently small `ε > 0` (`0 ≤ ε ≤ ε₀`), `dEPlus`, `dEMinus`, `minAbsDE`, and `commutatorDist`
satisfy explicit `O(ε)` Lipschitz bounds completely independent of eigenvalue separation. -/
theorem lemma_3_7_semimetric_perturbation {n : ℕ} {A B S_A S_B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hSA : S_A.IsHermitian) (hSB : S_B.IsHermitian)
    (hSA_norm : ‖S_A‖ ≤ 1) (hSB_norm : ‖S_B‖ ≤ 1) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      let hAε := isHermitian_add_smul hA hSA ε
      let hBε := isHermitian_add_smul hB hSB ε
      |dEPlus hA hB - dEPlus hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε ∧
        |dEMinus hA hB - dEMinus hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε ∧
        |minAbsDE hA hB - minAbsDE hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε ∧
        |commutatorDist A B - commutatorDist (A + ε • S_A) (B + ε • S_B)| ≤
          2 * (‖A‖ + ‖B‖ + 1) * ε := by
  refine ⟨1, zero_lt_one, fun {ε} hε0 hε1 ↦ ?_⟩
  intro hAε hBε
  let Aε := A + ε • S_A
  let Bε := B + ε • S_B
  have hnorm_SA_ε : ‖ε • S_A‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    exact mul_le_of_le_one_right hε0 hSA_norm
  have hnorm_SB_ε : ‖ε • S_B‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    exact mul_le_of_le_one_right hε0 hSB_norm
  have hAB_diff : ‖(A - B) - (Aε - Bε)‖ ≤ 2 * ε := by
    have hrew : (A - B) - (Aε - Bε) = -(ε • S_A) + ε • S_B := by dsimp [Aε, Bε]; abel
    rw [hrew]
    calc ‖-(ε • S_A) + ε • S_B‖ ≤ ‖-(ε • S_A)‖ + ‖ε • S_B‖ := norm_add_le _ _
      _ = ‖ε • S_A‖ + ‖ε • S_B‖ := by rw [norm_neg]
      _ ≤ 2 * ε := by linarith
  have hAB_sum : ‖A - B‖ + ‖Aε - Bε‖ ≤ 2 * (‖A‖ + ‖B‖ + 1) := by
    have h1 : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
    have h2 : ‖Aε - Bε‖ ≤ ‖A‖ + ‖B‖ + 2 * ε := by
      calc ‖Aε - Bε‖ ≤ ‖Aε‖ + ‖Bε‖ := norm_sub_le _ _
        _ ≤ (‖A‖ + ‖ε • S_A‖) + (‖B‖ + ‖ε • S_B‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ ‖A‖ + ‖B‖ + 2 * ε := by linarith
    linarith
  have hmat_sq : |‖A - B‖ ^ 2 - ‖Aε - Bε‖ ^ 2| ≤ 4 * (‖A‖ + ‖B‖ + 1) * ε := by
    have hfac : ‖A - B‖ ^ 2 - ‖Aε - Bε‖ ^ 2 =
        (‖A - B‖ - ‖Aε - Bε‖) * (‖A - B‖ + ‖Aε - Bε‖) := by ring
    rw [hfac, abs_mul]
    have hd : |‖A - B‖ - ‖Aε - Bε‖| ≤ 2 * ε :=
      (abs_norm_sub_norm_le _ _).trans hAB_diff
    have hs : |‖A - B‖ + ‖Aε - Bε‖| ≤ 2 * (‖A‖ + ‖B‖ + 1) := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hAB_sum
    exact (mul_le_mul hd hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let u : Fin n → ℝ := fun i ↦ orderedEigenvalues hA i - orderedEigenvalues hB i
  let v : Fin n → ℝ := fun i ↦ orderedEigenvalues hAε i - orderedEigenvalues hBε i
  have hu_norm : vecEuclidNorm u ≤ ‖A - B‖ := by
    have hsq : vecEuclidNorm u ^ 2 ≤ ‖A - B‖ ^ 2 := by
      rw [sq_vecEuclidNorm]
      simpa [dotProduct, u, sq] using sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hB
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hv_norm : vecEuclidNorm v ≤ ‖Aε - Bε‖ := by
    have hsq : vecEuclidNorm v ^ 2 ≤ ‖Aε - Bε‖ ^ 2 := by
      rw [sq_vecEuclidNorm]
      simpa [dotProduct, v, sq] using
        sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hAε hBε
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have huv_diff : vecEuclidNorm (u - v) ≤ 2 * ε := by
    let dA : Fin n → ℝ := fun i ↦ orderedEigenvalues hA i - orderedEigenvalues hAε i
    let dB : Fin n → ℝ := fun i ↦ orderedEigenvalues hB i - orderedEigenvalues hBε i
    have hdA_sq : dA ⬝ᵥ dA ≤ ε ^ 2 := by
      have hhw := sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hAε
      have hn : ‖A - Aε‖ ≤ ε := by
        have hr : A - Aε = -(ε • S_A) := by dsimp [Aε]; abel
        rw [hr, norm_neg]; exact hnorm_SA_ε
      calc dA ⬝ᵥ dA = ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hAε i) ^ 2 := by
            simp [dotProduct, dA, sq]
        _ ≤ ‖A - Aε‖ ^ 2 := hhw
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hdB_sq : dB ⬝ᵥ dB ≤ ε ^ 2 := by
      have hhw := sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hB hBε
      have hn : ‖B - Bε‖ ≤ ε := by
        have hr : B - Bε = -(ε • S_B) := by dsimp [Bε]; abel
        rw [hr, norm_neg]; exact hnorm_SB_ε
      calc dB ⬝ᵥ dB = ∑ i : Fin n, (orderedEigenvalues hB i - orderedEigenvalues hBε i) ^ 2 := by
            simp [dotProduct, dB, sq]
        _ ≤ ‖B - Bε‖ ^ 2 := hhw
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have huv_eq : (u - v) ⬝ᵥ (u - v) ≤ (2 * ε) ^ 2 := by
      have hpt : (u - v) ⬝ᵥ (u - v) ≤ 2 * (dA ⬝ᵥ dA + dB ⬝ᵥ dB) := by
        simp only [dotProduct, Pi.sub_apply, u, v, dA, dB, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        nlinarith [sq_nonneg ((orderedEigenvalues hA i - orderedEigenvalues hAε i) +
          (orderedEigenvalues hB i - orderedEigenvalues hBε i))]
      linarith
    exact le_of_sq_le_sq (by rwa [sq_vecEuclidNorm]) (by positivity)
  have huv_sum : vecEuclidNorm (u + v) ≤ 2 * (‖A‖ + ‖B‖ + 1) := by
    have htri_sq : vecEuclidNorm (u + v) ^ 2 ≤ (vecEuclidNorm u + vecEuclidNorm v) ^ 2 := by
      rw [sq_vecEuclidNorm, add_sq, sq_vecEuclidNorm, sq_vecEuclidNorm]
      have hexp : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
        simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
      rw [hexp]
      linarith [le_abs_self (u ⬝ᵥ v), abs_dotProduct_le_vecEuclidNorm u v]
    have htri := le_of_sq_le_sq htri_sq
      (add_nonneg (vecEuclidNorm_nonneg u) (vecEuclidNorm_nonneg v))
    linarith [hu_norm, hv_norm, hAB_sum]
  have heig_sq : |(∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, v i ^ 2| ≤
      4 * (‖A‖ + ‖B‖ + 1) * ε := by
    have hdot_eq : (∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, v i ^ 2 = (u - v) ⬝ᵥ (u + v) := by
      rw [← Finset.sum_sub_distrib]
      simp only [dotProduct, Pi.sub_apply, Pi.add_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot_eq]
    calc |(u - v) ⬝ᵥ (u + v)|
        ≤ vecEuclidNorm (u - v) * vecEuclidNorm (u + v) := abs_dotProduct_le_vecEuclidNorm _ _
      _ ≤ (2 * ε) * (2 * (‖A‖ + ‖B‖ + 1)) :=
          mul_le_mul huv_diff huv_sum (vecEuclidNorm_nonneg _) (by positivity)
      _ = 4 * (‖A‖ + ‖B‖ + 1) * ε := by ring
  have hdEPlus : |dEPlus hA hB - dEPlus hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε := by
    rw [dEPlus_eq_sub, dEPlus_eq_sub]
    have hrew : (‖A - B‖ ^ 2 - ∑ i : Fin n, u i ^ 2) - (‖Aε - Bε‖ ^ 2 - ∑ i : Fin n, v i ^ 2) =
        (‖A - B‖ ^ 2 - ‖Aε - Bε‖ ^ 2) - ((∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, v i ^ 2) := by
      ring
    change |(‖A - B‖ ^ 2 - ∑ i : Fin n, u i ^ 2) - (‖Aε - Bε‖ ^ 2 - ∑ i : Fin n, v i ^ 2)| ≤ _
    rw [hrew]
    linarith [abs_sub (‖A - B‖ ^ 2 - ‖Aε - Bε‖ ^ 2)
      ((∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, v i ^ 2)]
  have hdEMinus : |dEMinus hA hB - dEMinus hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε := by
    rw [dEMinus_eq_neg_dEPlus, dEMinus_eq_neg_dEPlus]
    have hrew : -dEPlus hA hB - -dEPlus hAε hBε = -(dEPlus hA hB - dEPlus hAε hBε) := by ring
    rw [hrew, abs_neg]; exact hdEPlus
  have hminAbs : |minAbsDE hA hB - minAbsDE hAε hBε| ≤ 8 * (‖A‖ + ‖B‖ + 1) * ε := by
    rw [minAbsDE_eq_dEPlus, minAbsDE_eq_dEPlus]; exact hdEPlus
  have hdC : |commutatorDist A B - commutatorDist Aε Bε| ≤ 2 * (‖A‖ + ‖B‖ + 1) * ε := by
    rw [commutatorDist_def, commutatorDist_def]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have hcomm_sub : matrixCommutator A B - matrixCommutator Aε Bε =
        -(matrixCommutator (ε • S_A) B + matrixCommutator A (ε • S_B) +
          matrixCommutator (ε • S_A) (ε • S_B)) := by
      dsimp [Aε, Bε]
      simp only [matrixCommutator_def, Matrix.add_mul, Matrix.mul_add]
      abel
    have hcomm_norm (X Y : Matrix (Fin n) (Fin n) ℝ) :
        ‖matrixCommutator X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
      rw [matrixCommutator_def]
      calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le X Y) (norm_mul_le Y X)
        _ = 2 * ‖X‖ * ‖Y‖ := by ring
    rw [hcomm_sub, norm_neg]
    calc ‖matrixCommutator (ε • S_A) B + matrixCommutator A (ε • S_B) +
            matrixCommutator (ε • S_A) (ε • S_B)‖
        ≤ ‖matrixCommutator (ε • S_A) B‖ + ‖matrixCommutator A (ε • S_B)‖ +
            ‖matrixCommutator (ε • S_A) (ε • S_B)‖ := by
          linarith [norm_add_le (matrixCommutator (ε • S_A) B + matrixCommutator A (ε • S_B))
            (matrixCommutator (ε • S_A) (ε • S_B)),
            norm_add_le (matrixCommutator (ε • S_A) B) (matrixCommutator A (ε • S_B))]
      _ ≤ 2 * ‖ε • S_A‖ * ‖B‖ + 2 * ‖A‖ * ‖ε • S_B‖ + 2 * ‖ε • S_A‖ * ‖ε • S_B‖ := by
          linarith [hcomm_norm (ε • S_A) B, hcomm_norm A (ε • S_B),
            hcomm_norm (ε • S_A) (ε • S_B)]
      _ ≤ 2 * ε * ‖B‖ + 2 * ‖A‖ * ε + 2 * ε * 1 := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm_SA_ε zero_le_two) (norm_nonneg B)
          have h2 := mul_le_mul_of_nonneg_left hnorm_SB_ε
            (mul_nonneg zero_le_two (norm_nonneg A))
          have h3 : 2 * ‖ε • S_A‖ * ‖ε • S_B‖ ≤ 2 * ε * 1 := by
            have hb1 : ‖ε • S_B‖ ≤ 1 := hnorm_SB_ε.trans hε1
            calc 2 * ‖ε • S_A‖ * ‖ε • S_B‖ ≤ 2 * ε * ‖ε • S_B‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hnorm_SA_ε zero_le_two) (norm_nonneg _)
              _ ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left hb1 (by positivity)
          linarith
      _ = 2 * (‖A‖ + ‖B‖ + 1) * ε := by ring
  exact ⟨hdEPlus, hdEMinus, hminAbs, hdC⟩

/-- Uniform `O(ε)` corollary of Lemma 3.7 for `n × n` matrices with entrywise magnitude
`|A_{ij}| ≤ 1` and `|B_{ij}| ≤ 1` (`mptnumanalpaperv8.tex`, Section 3.5, line 551). -/
theorem lemma_3_7_semimetric_perturbation_unit_entries {n : ℕ}
    {A B S_A S_B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_ent : ∀ i j, |A i j| ≤ 1) (hB_ent : ∀ i j, |B i j| ≤ 1)
    (hSA : S_A.IsHermitian) (hSB : S_B.IsHermitian)
    (hSA_norm : ‖S_A‖ ≤ 1) (hSB_norm : ‖S_B‖ ≤ 1) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      let hAε := isHermitian_add_smul hA hSA ε
      let hBε := isHermitian_add_smul hB hSB ε
      |dEPlus hA hB - dEPlus hAε hBε| ≤ 8 * (2 * (n : ℝ) + 1) * ε ∧
        |dEMinus hA hB - dEMinus hAε hBε| ≤ 8 * (2 * (n : ℝ) + 1) * ε ∧
        |minAbsDE hA hB - minAbsDE hAε hBε| ≤ 8 * (2 * (n : ℝ) + 1) * ε ∧
        |commutatorDist A B - commutatorDist (A + ε • S_A) (B + ε • S_B)| ≤
          2 * (2 * (n : ℝ) + 1) * ε := by
  have hnorm_le_n (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, |M i j| ≤ 1) : ‖M‖ ≤ n := by
    have hsq : ‖M‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      calc ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2).trans_eq (one_pow 2)
        _ = (n : ℝ) ^ 2 := by simp [sq]
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg n)
  have hAn := hnorm_le_n A hA_ent
  have hBn := hnorm_le_n B hB_ent
  obtain ⟨ε₀, hε₀_pos, hbound⟩ :=
    lemma_3_7_semimetric_perturbation hA hB hSA hSB hSA_norm hSB_norm
  refine ⟨ε₀, hε₀_pos, fun {ε} hε0 hε ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbound hε0 hε
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;> nlinarith

/-- **Remark 3.8 (`lines 614–633`, `O(ε)` perturbation of `M(A_ε, B_ε)` and `N(A_ε, B_ε)`)**:
under `‖S_A‖ ≤ 1`, `‖S_B‖ ≤ 1`, and `0 ≤ ε ≤ 1`, every diagonal entry of `normMatrixM` and
`normMatrixN` varies by `O(ε)` independently of eigenvalue proximity. -/
theorem remark_3_8_normMatrix_perturbation {A B S_A S_B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hSA : S_A.IsHermitian) (hSB : S_B.IsHermitian)
    (hSA_norm : ‖S_A‖ ≤ 1) (hSB_norm : ‖S_B‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin 3) :
    let hAε := isHermitian_add_smul hA hSA ε
    let hBε := isHermitian_add_smul hB hSB ε
    |normMatrixM hAε hBε i i - normMatrixM hA hB i i| ≤
        4 * (‖A‖ + ‖B‖ + 1) * ε ∧
      |normMatrixN hAε hBε i i - normMatrixN hA hB i i| ≤
        64 * (‖A‖ + 1) * (‖B‖ + 1) * (‖A‖ + ‖B‖ + 2) * ε := by
  intro hAε hBε
  have heig_le (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian) (r : Fin 3) :
      |orderedEigenvalues hM r| ≤ ‖M‖ := by
    have hsq : orderedEigenvalues hM r ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_orderedEigenvalues_sq hM]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ r)
    exact (sq_le_sq.mp (by simpa [sq_abs] using hsq)).trans_eq (abs_of_nonneg (norm_nonneg M))
  have hpertA (r : Fin 3) : |orderedEigenvalues hAε r - orderedEigenvalues hA r| ≤ ε := by
    rw [abs_sub_comm]
    exact (orderedEigenvalues_perturbation_le hA hAε r).trans
      (by rw [abs_of_nonneg hε0]; exact mul_le_of_le_one_right hε0 hSA_norm)
  have hpertB (r : Fin 3) : |orderedEigenvalues hBε r - orderedEigenvalues hB r| ≤ ε := by
    rw [abs_sub_comm]
    exact (orderedEigenvalues_perturbation_le hB hBε r).trans
      (by rw [abs_of_nonneg hε0]; exact mul_le_of_le_one_right hε0 hSB_norm)
  have hpair (r s : Fin 3) :
      |(-(orderedEigenvalues hAε r - orderedEigenvalues hAε s) *
          (orderedEigenvalues hBε r - orderedEigenvalues hBε s)) -
        (-(orderedEigenvalues hA r - orderedEigenvalues hA s) *
          (orderedEigenvalues hB r - orderedEigenvalues hB s))| ≤
        4 * (‖A‖ + ‖B‖ + 1) * ε ∧
      |2 * (orderedEigenvalues hAε r - orderedEigenvalues hAε s) ^ 2 *
          (orderedEigenvalues hBε r - orderedEigenvalues hBε s) ^ 2 -
        2 * (orderedEigenvalues hA r - orderedEigenvalues hA s) ^ 2 *
          (orderedEigenvalues hB r - orderedEigenvalues hB s) ^ 2| ≤
        64 * (‖A‖ + 1) * (‖B‖ + 1) * (‖A‖ + ‖B‖ + 2) * ε := by
    let gA := orderedEigenvalues hA r - orderedEigenvalues hA s
    let gA' := orderedEigenvalues hAε r - orderedEigenvalues hAε s
    let gB := orderedEigenvalues hB r - orderedEigenvalues hB s
    let gB' := orderedEigenvalues hBε r - orderedEigenvalues hBε s
    have hgA : |gA| ≤ 2 * ‖A‖ := by
      dsimp [gA]
      linarith [abs_sub (orderedEigenvalues hA r) (orderedEigenvalues hA s),
        heig_le A hA r, heig_le A hA s]
    have hgB : |gB| ≤ 2 * ‖B‖ := by
      dsimp [gB]
      linarith [abs_sub (orderedEigenvalues hB r) (orderedEigenvalues hB s),
        heig_le B hB r, heig_le B hB s]
    have hdA : |gA' - gA| ≤ 2 * ε := by
      have hrw : gA' - gA = (orderedEigenvalues hAε r - orderedEigenvalues hA r) -
          (orderedEigenvalues hAε s - orderedEigenvalues hA s) := by dsimp [gA, gA']; ring
      rw [hrw]; linarith [abs_sub (orderedEigenvalues hAε r - orderedEigenvalues hA r)
        (orderedEigenvalues hAε s - orderedEigenvalues hA s), hpertA r, hpertA s]
    have hdB : |gB' - gB| ≤ 2 * ε := by
      have hrw : gB' - gB = (orderedEigenvalues hBε r - orderedEigenvalues hB r) -
          (orderedEigenvalues hBε s - orderedEigenvalues hB s) := by dsimp [gB, gB']; ring
      rw [hrw]; linarith [abs_sub (orderedEigenvalues hBε r - orderedEigenvalues hB r)
        (orderedEigenvalues hBε s - orderedEigenvalues hB s), hpertB r, hpertB s]
    have hgA' : |gA'| ≤ 2 * (‖A‖ + 1) := by
      have hrw : gA' = gA + (gA' - gA) := by ring
      rw [hrw]; linarith [abs_add_le gA (gA' - gA)]
    have hgB' : |gB'| ≤ 2 * (‖B‖ + 1) := by
      have hrw : gB' = gB + (gB' - gB) := by ring
      rw [hrw]; linarith [abs_add_le gB (gB' - gB)]
    have hM_bound : |(-gA' * gB') - (-gA * gB)| ≤ 4 * (‖A‖ + ‖B‖ + 1) * ε := by
      have hrw : (-gA' * gB') - (-gA * gB) = -((gA' - gA) * gB' + gA * (gB' - gB)) := by ring
      rw [hrw, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hdA hgB' (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hgA hdB (abs_nonneg _) (by positivity)
      linarith
    have hN_bound : |2 * gA' ^ 2 * gB' ^ 2 - 2 * gA ^ 2 * gB ^ 2| ≤
        64 * (‖A‖ + 1) * (‖B‖ + 1) * (‖A‖ + ‖B‖ + 2) * ε := by
      have hrw : 2 * gA' ^ 2 * gB' ^ 2 - 2 * gA ^ 2 * gB ^ 2 =
          2 * ((gA' - gA) * (gA' + gA) * gB' ^ 2 + gA ^ 2 * (gB' - gB) * (gB' + gB)) := by ring
      rw [hrw, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hsA_sum : |gA' + gA| ≤ 4 * (‖A‖ + 1) := by
        linarith [abs_add_le gA' gA, norm_nonneg A]
      have hsB_sum : |gB' + gB| ≤ 4 * (‖B‖ + 1) := by
        linarith [abs_add_le gB' gB, norm_nonneg B]
      have hsqB' : |gB' ^ 2| ≤ 4 * (‖B‖ + 1) ^ 2 := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hgB' 2).trans_eq (by ring)
      have hsqA : |gA ^ 2| ≤ 4 * (‖A‖ + 1) ^ 2 := by
        rw [abs_pow]
        have hgA1 : |gA| ≤ 2 * (‖A‖ + 1) := by linarith
        exact (pow_le_pow_left₀ (abs_nonneg _) hgA1 2).trans_eq (by ring)
      have ht1 : |(gA' - gA) * (gA' + gA) * gB' ^ 2| ≤
          32 * (‖A‖ + 1) * (‖B‖ + 1) ^ 2 * ε := by
        rw [abs_mul, abs_mul]
        calc |gA' - gA| * |gA' + gA| * |gB' ^ 2|
            ≤ (2 * ε) * (4 * (‖A‖ + 1)) * (4 * (‖B‖ + 1) ^ 2) := by
              refine mul_le_mul (mul_le_mul hdA hsA_sum (abs_nonneg _) (by positivity))
                hsqB' (abs_nonneg _) (by positivity)
          _ = 32 * (‖A‖ + 1) * (‖B‖ + 1) ^ 2 * ε := by ring
      have ht2 : |gA ^ 2 * (gB' - gB) * (gB' + gB)| ≤
          32 * (‖A‖ + 1) ^ 2 * (‖B‖ + 1) * ε := by
        rw [abs_mul, abs_mul]
        calc |gA ^ 2| * |gB' - gB| * |gB' + gB|
            ≤ (4 * (‖A‖ + 1) ^ 2) * (2 * ε) * (4 * (‖B‖ + 1)) := by
              refine mul_le_mul (mul_le_mul hsqA hdB (abs_nonneg _) (by positivity))
                hsB_sum (abs_nonneg _) (by positivity)
          _ = 32 * (‖A‖ + 1) ^ 2 * (‖B‖ + 1) * ε := by ring
      have hsum_t := (abs_add_le ((gA' - gA) * (gA' + gA) * gB' ^ 2)
        (gA ^ 2 * (gB' - gB) * (gB' + gB))).trans (add_le_add ht1 ht2)
      linarith
    exact ⟨hM_bound, hN_bound⟩
  fin_cases i
  · simpa using hpair 1 2
  · simpa using hpair 0 2
  · simpa using hpair 0 1

/-! ### Section 4: Illustrative `3 × 3` symmetric matrices -/

/-- First illustrative `3 × 3` symmetric matrix of Section 4 (`mptnumanalpaperv8.tex`,
lines 655–659). -/
def exampleMatrix1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3
    | 0, 1 => 1
    | 0, 2 => 1 / 2
    | 1, 0 => 1
    | 1, 1 => 4
    | 1, 2 => 1 / 4
    | 2, 0 => 1 / 2
    | 2, 1 => 1 / 4
    | 2, 2 => 5

/-- Second illustrative `3 × 3` perturbed symmetric matrix family of Section 4
(`mptnumanalpaperv8.tex`, lines 685–689). -/
def exampleMatrix2 (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + ε
    | 0, 1 => 1 / 100
    | 0, 2 => 1 / 100
    | 1, 0 => 1 / 100
    | 1, 1 => 1 - ε
    | 1, 2 => 1 / 100
    | 2, 0 => 1 / 100
    | 2, 1 => 1 / 100
    | 2, 2 => 2

/-- Symmetry of `exampleMatrix1`. -/
theorem isHermitian_exampleMatrix1 : exampleMatrix1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleMatrix1]

/-- Symmetry of `exampleMatrix2 ε`. -/
theorem isHermitian_exampleMatrix2 (ε : ℝ) : (exampleMatrix2 ε).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleMatrix2]

private lemma exists_ordered_roots_of_sign_changes {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsHermitian) {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h0 : a₀ < b₀) (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hb2_le_a1 : b₂ ≤ a₁) (hb1_le_a0 : b₁ ≤ a₀)
    (hp_a2 : (a₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det < 0)
    (hp_b2 : 0 < (b₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det)
    (hp_a1 : 0 < (a₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det)
    (hp_b1 : (b₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det < 0)
    (hp_a0 : (a₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det < 0)
    (hp_b0 : 0 < (b₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det) :
    orderedEigenvalues hM 0 ∈ Set.Ioo a₀ b₀ ∧
      orderedEigenvalues hM 1 ∈ Set.Ioo a₁ b₁ ∧
      orderedEigenvalues hM 2 ∈ Set.Ioo a₂ b₂ := by
  let f : ℝ → ℝ := fun x ↦ M.charpoly.eval x
  have hf_eq (x : ℝ) : f x = (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det := by
    have hdiag : Matrix.diagonal (fun _ : Fin 3 ↦ x) = x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [← hdiag]; simp [f, Matrix.eval_charpoly]
  have hf_cont : Continuous f := M.charpoly.continuous
  have hex_root {u v : ℝ} (huv : u < v)
      (hsign : (f u < 0 ∧ 0 < f v) ∨ (0 < f u ∧ f v < 0)) :
      ∃ r ∈ Set.Ioo u v, f r = 0 := by
    rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc huv.le hf_cont.continuousOn
        ⟨hu.le, hv.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hr_mem.2 fun h ↦ by subst h; linarith⟩, hr0⟩
    · obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' huv.le hf_cont.continuousOn
        ⟨hv.le, hu.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith,
        lt_of_le_of_ne hr_mem.2 fun h ↦ by subst h; linarith⟩, hr0⟩
  obtain ⟨r₂, hr₂, hz₂⟩ := hex_root h2 (Or.inl ⟨hf_eq a₂ ▸ hp_a2, hf_eq b₂ ▸ hp_b2⟩)
  obtain ⟨r₁, hr₁, hz₁⟩ := hex_root h1 (Or.inr ⟨hf_eq a₁ ▸ hp_a1, hf_eq b₁ ▸ hp_b1⟩)
  obtain ⟨r₀, hr₀, hz₀⟩ := hex_root h0 (Or.inl ⟨hf_eq a₀ ▸ hp_a0, hf_eq b₀ ▸ hp_b0⟩)
  have hlt21 : r₂ < r₁ := hr₂.2.trans_le (hb2_le_a1.trans hr₁.1.le)
  have hlt10 : r₁ < r₀ := hr₁.2.trans_le (hb1_le_a0.trans hr₀.1.le)
  have hdeg : M.charpoly.natDegree = 3 := by
    simp [Fintype.card_fin]
  have hne0 : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hmem0 : r₀ ∈ M.charpoly.roots := (Polynomial.mem_roots hne0).mpr hz₀
  have hmem1 : r₁ ∈ M.charpoly.roots := (Polynomial.mem_roots hne0).mpr hz₁
  have hmem2 : r₂ ∈ M.charpoly.roots := (Polynomial.mem_roots hne0).mpr hz₂
  let s : Finset ℝ := {r₀, r₁, r₂}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hlt21.ne']
    · simp [hlt10.ne', (hlt21.trans hlt10).ne']
  have hsub_val : s.val ⊆ M.charpoly.roots := by
    rw [Multiset.subset_iff]
    intro x hx
    simp only [s, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem0
    · exact hmem1
    · exact hmem2
  have hle_roots : s.val ≤ M.charpoly.roots :=
    (Multiset.le_iff_subset s.nodup).mpr hsub_val
  have hcard_le : Multiset.card M.charpoly.roots ≤ 3 :=
    (Polynomial.card_roots' M.charpoly).trans_eq hdeg
  have hroots_eq : M.charpoly.roots = s.val := by
    refine (Multiset.eq_of_le_of_card_le hle_roots ?_).symm
    exact hcard_le.trans_eq hs_card.symm
  let d : Fin 3 → ℝ := ![r₀, r₁, r₂]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hlt10.le
    · exact (hlt21.trans hlt10).le
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hlt21.le
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hs_eq_d : s.val = ↑(List.ofFn d) := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset s.nodup).mpr ?_) ?_
    · intro x hx
      simp only [s, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
      simp [d, hx]
    · simp [hs_card, d]
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hmap_id : Multiset.map (⇑RCLike.re) M.charpoly.roots = ↑(List.ofFn d) := by
    rw [hroots_eq, hs_eq_d]; simp
  have hm1 : (↑(List.ofFn (orderedEigenvalues hM)) : Multiset ℝ) =
      ↑(List.ofFn hM.eigenvalues₀) := by
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
      (Fin.castOrderIso (Fintype.card_fin 3).symm).toEquiv
    have hfn : orderedEigenvalues hM = hM.eigenvalues₀ ∘ e := funext (orderedEigenvalues_def hM)
    rw [hfn, List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.map_coe]
    have huniv1 : (↑(List.finRange 3) : Multiset (Fin 3)) = Finset.univ.val := rfl
    have huniv2 : (↑(List.finRange (Fintype.card (Fin 3))) :
        Multiset (Fin (Fintype.card (Fin 3)))) = Finset.univ.val := rfl
    rw [huniv1, huniv2, ← (by simp : Finset.univ.val.map e = Finset.univ.val), Multiset.map_map]
  have hm2 : (↑(List.ofFn hM.eigenvalues₀) : Multiset ℝ) = ↑(List.ofFn d) := by
    rw [← hsort, Multiset.sort_eq, hmap_id]
  have hperm : (List.ofFn (orderedEigenvalues hM)).Perm (List.ofFn d) :=
    Multiset.coe_eq_coe.mp (hm1.trans hm2)
  have hp1 : List.Pairwise (· ≥ ·) (List.ofFn (orderedEigenvalues hM)) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ orderedEigenvalues_antitone hM hij.le
  have hp2 : List.Pairwise (· ≥ ·) (List.ofFn d) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hd_anti hij.le
  have heq_fn : orderedEigenvalues hM = d :=
    List.ofFn_inj.mp (hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hp1 hp2)
  rw [heq_fn]
  exact ⟨hr₀, hr₁, hr₂⟩

/-- **Section 4 first example (`lines 655–676`)**: `exampleMatrix1` has strictly decreasing,
well-separated eigenvalues `λ₀ ∈ (5, 6)`, `λ₁ ∈ (4, 9 / 2)`, `λ₂ ∈ (2, 3)` with
`1 / 2 ≤ minEigGap3 isHermitian_exampleMatrix1`. -/
theorem exampleMatrix1_well_separated :
    HasStrictDecrEigenvalues exampleMatrix1 ∧
      orderedEigenvalues isHermitian_exampleMatrix1 0 ∈ Set.Ioo (5 : ℝ) 6 ∧
      orderedEigenvalues isHermitian_exampleMatrix1 1 ∈ Set.Ioo (4 : ℝ) (9 / 2) ∧
      orderedEigenvalues isHermitian_exampleMatrix1 2 ∈ Set.Ioo (2 : ℝ) 3 ∧
      (1 / 2 : ℝ) ≤ minEigGap3 isHermitian_exampleMatrix1 := by
  have hdet (x : ℝ) :
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - exampleMatrix1).det =
        x ^ 3 - 12 * x ^ 2 + (731 / 16 : ℝ) * x - 865 / 16 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      exampleMatrix1, Matrix.of_apply, Fin.isValue, ↓reduceIte]
    norm_num
    ring
  obtain ⟨h0, h1, h2⟩ := exists_ordered_roots_of_sign_changes isHermitian_exampleMatrix1
    (a₀ := 5) (b₀ := 6) (a₁ := 4) (b₁ := 9 / 2) (a₂ := 2) (b₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hdet]; norm_num) (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num) (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num) (by rw [hdet]; norm_num)
  have hgap : (1 / 2 : ℝ) ≤ minEigGap3 isHermitian_exampleMatrix1 := by
    rw [minEigGap3_def, le_min_iff]
    exact ⟨by linarith [h0.1, h1.2], by linarith [h1.1, h2.2]⟩
  have hs : StrictAnti isHermitian_exampleMatrix1.eigenvalues₀ :=
    (minEigGap3_pos_iff isHermitian_exampleMatrix1).mp (by linarith)
  exact ⟨(hasStrictDecrEigenvalues_iff _).mpr ⟨isHermitian_exampleMatrix1, hs⟩, h0, h1, h2, hgap⟩

/-- **Section 4 second example (`lines 685–696`)**: for every `ε` with `|ε| ≤ 1 / 4`,
`exampleMatrix2 ε` has three strictly distinct eigenvalues `λ₀ ∈ (3 / 2, 3)`, `λ₁ ∈ (1, 3 / 2)`,
`λ₂ ∈ (1 / 2, 1)` whose lower pair `(λ₁, λ₂)` has `O(|ε|)` separation
`0 < λ₁ - λ₂ ≤ 2 * |ε| + 3 / 50`. -/
theorem exampleMatrix2_close_distinct_eigenvalues {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    let hM := isHermitian_exampleMatrix2 ε
    HasStrictDecrEigenvalues (exampleMatrix2 ε) ∧
      orderedEigenvalues hM 0 ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧
      orderedEigenvalues hM 1 ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧
      orderedEigenvalues hM 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      0 < orderedEigenvalues hM 1 - orderedEigenvalues hM 2 ∧
      orderedEigenvalues hM 1 - orderedEigenvalues hM 2 ≤ 2 * |ε| + 3 / 50 := by
  intro hM
  have hε_nn : 0 ≤ |ε| := abs_nonneg ε
  have hε_sq : ε ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ hε_nn hε 2).trans_eq (by norm_num)
  have habs_sq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
  have hdet (x : ℝ) :
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - exampleMatrix2 ε).det =
        (x - 2) * ((x - 1) ^ 2 - ε ^ 2) - (3 / 10000 : ℝ) * x + 398 / 1000000 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      exampleMatrix2, Matrix.of_apply, Fin.isValue, ↓reduceIte]
    norm_num
    ring
  obtain ⟨h0, h1, h2⟩ := exists_ordered_roots_of_sign_changes hM
    (a₀ := 3 / 2) (b₀ := 3)
    (a₁ := 1) (b₁ := 1 + |ε| + 3 / 100)
    (a₂ := 1 - |ε| - 3 / 100) (b₂ := 1)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
    (by rw [hdet, ← habs_sq]; nlinarith)
    (by rw [hdet]; nlinarith [sq_nonneg ε])
    (by rw [hdet]; nlinarith [sq_nonneg ε])
    (by rw [hdet, ← habs_sq]; nlinarith)
    (by rw [hdet]; nlinarith [hε_sq])
    (by rw [hdet]; nlinarith [hε_sq])
  have h1_mem : orderedEigenvalues hM 1 ∈ Set.Ioo (1 : ℝ) (3 / 2) :=
    ⟨h1.1, h1.2.trans_le (by linarith)⟩
  have h2_mem : orderedEigenvalues hM 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨(by linarith : (1 / 2 : ℝ) < 1 - |ε| - 3 / 100).trans h2.1, h2.2⟩
  have hs : StrictAnti hM.eigenvalues₀ := by
    rw [← minEigGap3_pos_iff hM, minEigGap3_def, lt_min_iff]
    exact ⟨by linarith [h0.1, h1_mem.2], by linarith [h1_mem.1, h2_mem.2]⟩
  exact ⟨(hasStrictDecrEigenvalues_iff _).mpr ⟨hM, hs⟩, h0, h1_mem, h2_mem,
    by linarith [h1_mem.1, h2_mem.2], by linarith [h1.2, h2.1]⟩

end Papers.arxiv_2502_13038
