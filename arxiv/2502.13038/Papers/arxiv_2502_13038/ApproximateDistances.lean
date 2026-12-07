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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2502_13038.SymmetricEigensystem

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Semi-Metrics, Small-Angle Approximate Distances, and Rotational Invariance

This module formalizes under standard Lean axioms Sections 3.3 and 3.4 of P. D. Ledger,
W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric matrices from commuting? With an
application to object characterisation and identification in metal detection"*
(`arXiv:2502.13038v1`), building on `Papers.arxiv_2502_13038.RotationMetrics` and
`Papers.arxiv_2502_13038.SymmetricEigensystem`.

## Main declarations

* **Eigenvalue helpers and commutator semi-metric `d_C`**:
  - `Papers.arxiv_2502_13038.isHermitian_diagonal_real`,
    `Papers.arxiv_2502_13038.orderedEigenvalues_diagonal_of_antitone`,
    `Papers.arxiv_2502_13038.hasStrictDecrEigenvalues_diagonal_of_strictAnti`,
    `Papers.arxiv_2502_13038.orderedEigenvalues_neg`: symmetry and ordered-eigenvalue formulas
    for diagonal and negated symmetric matrices.
  - `Papers.arxiv_2502_13038.commutatorDist`: `d_C(A, B) = ‖[A, B]‖`, symmetry, vanishing iff
    `Commute A B`, order-one homogeneity in each argument, concrete failure of the triangle
    inequality on `3 × 3` symmetric matrices with strictly decreasing eigenvalues, and Frobenius
    inner-product and angle identities (eq. 18, line 406).
* **Hoffman–Wielandt permutation bounds and semi-metrics `d_E^±`**:
  - `Papers.arxiv_2502_13038.hoffman_wielandt_two_sided_bounds`: lower and upper permutation
    bounds on `‖A - B‖ ^ 2` over `Equiv.Perm (Fin n)` (lines 257–267), attained at `1` and
    `Fin.revPerm`, plus the relative-rotation identity `‖A - B‖ = ‖Λ_A - R Λ_B Rᵀ‖` (line 276).
  - `Papers.arxiv_2502_13038.dEPlus`, `Papers.arxiv_2502_13038.dEMinus`,
    `Papers.arxiv_2502_13038.minAbsDE`: permutation semi-metrics (line 285), closed forms
    `dEPlus = ‖A - B‖ ^ 2 - ∑ i, (λ_i(A) - λ_i(B)) ^ 2`, `dEMinus = -dEPlus`,
    `minAbsDE = dEPlus ≥ 0`, symmetry, and concrete failure of the triangle inequality.
* **Small-angle expansions and normalizing matrix `M(A, B)`**:
  - `Papers.arxiv_2502_13038.frobenius_sub_sq_trace_expansion`,
    `Papers.arxiv_2502_13038.dEPlus_taylor_two_mul_theta_sq`, and
    `Papers.arxiv_2502_13038.riemannianDistSO3_sq_approx_minAbsDE`: exact Rodrigues trace
    expansion and repaired Lemma 3.1 (`-2 * θ ^ 2` leading coefficient with explicit `O(|θ| ^ 3)`
    remainder), paired with
    `Papers.arxiv_2502_13038.lemma_3_1_missing_factor_two_erratum_counterexample`.
  - `Papers.arxiv_2502_13038.normMatrixM`: diagonal non-positive definite matrix `M(A, B)` from
    Lemma 3.2 (eqs. 14a–c, 15), quadratic-form identity, Rayleigh bounds, repaired Remark 3.3
    deviatoric operator-norm bound (`-4 * ‖dev A‖_{op} * ‖dev B‖_{op}`), and
    `Papers.arxiv_2502_13038.remark_3_3_erratum_counterexample`.

## Source correspondence

Corresponds to `mptnumanalpaperv8.tex` (`arXiv:2502.13038v1`):
* Section 3.3 (lines 237–252): commutator semi-metric `d_C`, homogeneity,
  and non-satisfaction of the triangle inequality.
* Section 3.3.1 (lines 254–387): Hoffman–Wielandt two-sided
  bounds, `d_E^±`, Lemmas 3.1 and 3.2, and Remark 3.3.
* Section 3.3.2 (lines 389–408): Frobenius inner-product and angle identity (eq. 18, line 406).
  (Lemmas 3.4 and 3.5, `d_{E,θ}`, `d_{C,θ}`, and Section 3.4 rotational invariance continue in
  `CommutatorApproximations`.)

## Formalization Notes

Two mathematical discrepancies in Section 3.3.1 of `arXiv:2502.13038v1` are verified here:
1. Lemma 3.1 (eq. 10, lines 294–332) omits a factor of `2` when passing from
   `tr(A B) - tr(Λ_A Λ_B)` to `‖A - B‖ ^ 2 - ‖Λ_A - Λ_B‖ ^ 2 = -2 (tr(A B) - tr(Λ_A Λ_B))`: for
   `A = diag(2, 1, 0)` and `B(θ) = exp(θ K)ᵀ A exp(θ K)` with `k = (1, 0, 0)`, one has
   `minAbsDE = 2 sin² θ` and `|tr(K² Λ_B Λ_A) - tr(K Λ_A K Λ_B)| = 1`, so the un-halved ratio
   `2 sin² θ` differs from `θ²` by `θ² + O(θ⁴)` rather than `O(θ³)`
   (`lemma_3_1_missing_factor_two_erratum_counterexample`), whereas dividing by
   `2 |tr(K² Λ_B Λ_A) - tr(K Λ_A K Λ_B)|` yields `θ² + O(|θ|³)` (`dEPlus_taylor_two_mul_theta_sq`).
2. Remark 3.3 (lines 368–381) writes `Λ(dev(A)) = diag(λ₂ - λ₃, λ₁ - λ₃, λ₁ - λ₂)` instead of
   `diag(λ₁ - m, λ₂ - m, λ₃ - m)` (`m = tr(A) / 3`) and states
   `-‖dev(A)‖_{op} ‖dev(B)‖_{op} ≤ kᵀ M k ≤ 0`: for `A = B = diag(1, 0, -1)` and `k = (0, 1, 0)`,
   `‖dev(A)‖_{op} = 1` while `kᵀ M k = -4 < -1` (`remark_3_3_erratum_counterexample`), whereas the
   sharp repaired lower bound is `-4 ‖dev(A)‖_{op} ‖dev(B)‖_{op} ≤ kᵀ M k ≤ 0`
   (`quadForm_normMatrixM_deviatoric_bounds`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_13038

/-! ### Eigenvalue helpers for diagonal, orthogonally conjugate, and negated symmetric matrices -/

/-- Every real diagonal matrix is Hermitian (symmetric). -/
theorem isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]

/-- For an antitone vector `d : Fin n → ℝ`, `orderedEigenvalues` of `Matrix.diagonal d` is `d`. -/
theorem orderedEigenvalues_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (hD : (Matrix.diagonal d).IsHermitian := isHermitian_diagonal_real d) :
    orderedEigenvalues hD = d := by
  have hsort := hD.sort_roots_charpoly_eq_eigenvalues₀
  have hroots : Multiset.map (⇑RCLike.re) (Matrix.diagonal d).charpoly.roots = ↑(List.ofFn d) := by
    have hcp : (Matrix.diagonal d).charpoly =
        ((List.ofFn d).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Matrix.charpoly_diagonal, ← List.prod_ofFn]; congr 1; ext i; simp
    rw [hcp, ← Multiset.prod_coe, ← Multiset.map_coe, Polynomial.roots_multiset_prod_X_sub_C]
    simp [Function.comp_def]
  have hm1 : (↑(List.ofFn (orderedEigenvalues hD)) : Multiset ℝ) =
      ↑(List.ofFn hD.eigenvalues₀) := by
    let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
    have hfn : orderedEigenvalues hD = hD.eigenvalues₀ ∘ e := funext (orderedEigenvalues_def hD)
    rw [hfn, List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.map_coe]
    have huniv1 : (↑(List.finRange n) : Multiset (Fin n)) = Finset.univ.val := rfl
    have huniv2 : (↑(List.finRange (Fintype.card (Fin n))) :
        Multiset (Fin (Fintype.card (Fin n)))) = Finset.univ.val := rfl
    rw [huniv1, huniv2, ← (by simp : Finset.univ.val.map e = Finset.univ.val), Multiset.map_map]
  have hm2 : (↑(List.ofFn hD.eigenvalues₀) : Multiset ℝ) = ↑(List.ofFn d) := by
    rw [← hsort, Multiset.sort_eq, hroots]
  have hperm : (List.ofFn (orderedEigenvalues hD)).Perm (List.ofFn d) :=
    Multiset.coe_eq_coe.mp (hm1.trans hm2)
  have hp1 : List.Pairwise (· ≥ ·) (List.ofFn (orderedEigenvalues hD)) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ orderedEigenvalues_antitone hD hij.le
  have hp2 : List.Pairwise (· ≥ ·) (List.ofFn d) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hd hij.le
  exact List.ofFn_inj.mp (hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hp1 hp2)

private lemma orderedEigenvalues_eq_of_orth_conj_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : Antitone d) (hconj : U * A * Uᵀ = Matrix.diagonal d) :
    orderedEigenvalues hA = d := by
  have he0 := (exists_orthogonal_conj_eq_iff_eigenvalues₀_eq hA
    (isHermitian_diagonal_real d)).mp ⟨U, hU, hconj⟩
  have hord : orderedEigenvalues hA = orderedEigenvalues (isHermitian_diagonal_real d) := by
    ext i; rw [orderedEigenvalues_def, orderedEigenvalues_def, he0]
  exact hord.trans (orderedEigenvalues_diagonal_of_antitone hd)

private lemma orderedEigenvalues_eq_of_spectral_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (QA : Matrix.specialOrthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : Antitone d) (hspec : A = QA.1ᵀ * Matrix.diagonal d * QA.1) :
    orderedEigenvalues hA = d := by
  have hAA : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp QA.2.1
  refine orderedEigenvalues_eq_of_orth_conj_diagonal hA QA.2.1 hd ?_
  rw [hspec]
  calc
    QA.1 * (QA.1ᵀ * Matrix.diagonal d * QA.1) * QA.1ᵀ =
        (QA.1 * QA.1ᵀ) * Matrix.diagonal d * (QA.1 * QA.1ᵀ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d := by rw [hAA, Matrix.one_mul, Matrix.mul_one]

/-- For a strictly antitone `d : Fin n → ℝ`, `Matrix.diagonal d` has strictly decreasing
eigenvalues. -/
theorem hasStrictDecrEigenvalues_diagonal_of_strictAnti {n : ℕ} {d : Fin n → ℝ}
    (hd : StrictAnti d) :
    HasStrictDecrEigenvalues (Matrix.diagonal d) := by
  rw [hasStrictDecrEigenvalues_iff]
  refine ⟨isHermitian_diagonal_real d, (strictAnti_orderedEigenvalues_iff _).mp ?_⟩
  rwa [orderedEigenvalues_diagonal_of_antitone hd.antitone]

/-- Squared Frobenius norm of a real symmetric matrix equals `∑ i, orderedEigenvalues hA i ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_orderedEigenvalues_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ∑ i : Fin n, orderedEigenvalues hA i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_eigenvalues₀_sq hA]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  refine ((Equiv.sum_comp e fun j ↦ hA.eigenvalues₀ j ^ 2).symm).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [orderedEigenvalues_def]; rfl

/-- Negating a real symmetric matrix reverses and negates `orderedEigenvalues`:
`λ_i(-B) = -λ_{rev i}(B)`. -/
theorem orderedEigenvalues_neg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    orderedEigenvalues hB.neg = fun i ↦ -orderedEigenvalues hB (Fin.revPerm i) := by
  let d : Fin n → ℝ := fun i ↦ -orderedEigenvalues hB (Fin.revPerm i)
  have hd_anti : Antitone d := fun _ _ hij ↦
    neg_le_neg (orderedEigenvalues_antitone hB (Fin.rev_le_rev.mpr hij))
  obtain ⟨QB, hQB⟩ := exists_specialOrthogonal_spectral hB
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j = i.rev then 1 else 0
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i.rev]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_symm : Pᵀ = P := by
    ext i j; simp only [Matrix.transpose_apply, P, Matrix.of_apply]
    exact if_congr ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩ rfl rfl
  have hP_diag : P * Matrix.diagonal (fun i ↦ -orderedEigenvalues hB i) * Pᵀ =
      Matrix.diagonal d := by
    rw [hP_symm]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, P, Matrix.of_apply]
    have hinner : ∀ x : Fin n,
        (∑ k : Fin n, (if k = i.rev then (1 : ℝ) else 0) *
          (if k = x then -orderedEigenvalues hB k else 0)) =
        if x = i.rev then -orderedEigenvalues hB i.rev else 0 := fun x ↦ by
      rw [Finset.sum_eq_single i.rev]
      · simp [eq_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single i.rev]
    · by_cases hij : i = j
      · subst hij; simp [d]
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp QB.2.1
  have hneg_diag : -(Matrix.diagonal (orderedEigenvalues hB)) =
      Matrix.diagonal (fun i ↦ -orderedEigenvalues hB i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  refine orderedEigenvalues_eq_of_orth_conj_diagonal hB.neg (Submonoid.mul_mem _ hP_orth QB.2.1)
    hd_anti ?_
  calc
    (P * QB.1) * (-B) * (P * QB.1)ᵀ = P * (QB.1 * (-B) * QB.1ᵀ) * Pᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P * (-(QB.1 * (QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1) * QB.1ᵀ)) * Pᵀ := by
      conv_lhs => rw [hQB]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
    _ = P * (-(Matrix.diagonal (orderedEigenvalues hB))) * Pᵀ := by
      have hmid : QB.1 * (QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1) * QB.1ᵀ =
          (QB.1 * QB.1ᵀ) * Matrix.diagonal (orderedEigenvalues hB) * (QB.1 * QB.1ᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hQBB, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal d := by rw [hneg_diag, hP_diag]

/-! ### Section 3.3 & 3.3.2 (intro): Commutator semi-metric `d_C` and Frobenius angle identity -/

/-- The commutator semi-metric `d_C(A, B) = ‖[A, B]‖` on `n × n` real matrices. -/
def commutatorDist {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖matrixCommutator A B‖

/-- Unfolding equation for `commutatorDist`. -/
theorem commutatorDist_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A B = ‖matrixCommutator A B‖ :=
  (rfl)

/-- Explicit Frobenius norm expansion `commutatorDist A B = ‖A * B - B * A‖`. -/
theorem commutatorDist_eq_norm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A B = ‖A * B - B * A‖ := by
  rw [commutatorDist_def, matrixCommutator_def]

/-- Nonnegativity of `commutatorDist`. -/
theorem commutatorDist_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ commutatorDist A B :=
  norm_nonneg _

/-- Self-distance vanishes for `commutatorDist`. -/
@[simp]
theorem commutatorDist_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A A = 0 := by
  rw [commutatorDist_def, matrixCommutator_self, norm_zero]

/-- Symmetry of `commutatorDist`: `d_C(A, B) = d_C(B, A)`. -/
theorem commutatorDist_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A B = commutatorDist B A := by
  rw [commutatorDist_def, commutatorDist_def, matrixCommutator_swap, norm_neg]

/-- `commutatorDist A B = 0` if and only if `A` and `B` commute. -/
@[simp]
theorem commutatorDist_eq_zero_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A B = 0 ↔ Commute A B := by
  rw [commutatorDist_def, norm_eq_zero, matrixCommutator_eq_zero_iff_commute]

/-- Order-one homogeneity of `commutatorDist` in the first argument. -/
theorem commutatorDist_smul_left {n : ℕ} (α : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist (α • A) B = |α| * commutatorDist A B := by
  have hsmul : matrixCommutator (α • A) B = α • matrixCommutator A B := by
    rw [matrixCommutator_def, matrixCommutator_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [commutatorDist_def, hsmul, norm_smul, Real.norm_eq_abs, commutatorDist_def]

/-- Order-one homogeneity of `commutatorDist` in the second argument. -/
theorem commutatorDist_smul_right {n : ℕ} (α : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist A (α • B) = |α| * commutatorDist A B := by
  rw [commutatorDist_comm, commutatorDist_smul_left, commutatorDist_comm]

/-- Joint scaling homogeneity `d_C(α • A, α • B) = α ^ 2 * d_C(A, B)`. -/
theorem commutatorDist_smul_both {n : ℕ} (α : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    commutatorDist (α • A) (α • B) = α ^ 2 * commutatorDist A B := by
  rw [commutatorDist_smul_left, commutatorDist_smul_right, ← mul_assoc, ← sq, sq_abs]

private def rot345 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![(3 : ℝ) / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [Matrix.det_fin_three]; simp; norm_num⟩

private lemma tri_witness_props :
    let dB : Fin 3 → ℝ := ![3, 2, 1]
    let dA : Fin 3 → ℝ := ![6, 4, 2]
    let B := Matrix.diagonal dB
    let A := Matrix.diagonal dA
    let C := rot345.1 * B * rot345.1ᵀ
    StrictAnti dA ∧ StrictAnti dB ∧ A = (2 : ℝ) • B ∧
      ∃ hC : C.IsHermitian, orderedEigenvalues hC = dB ∧ StrictAnti hC.eigenvalues₀ := by
  intro dB dA B A C
  have hdB : StrictAnti dB := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [dB] at hij ⊢; norm_num
  have hdA : StrictAnti dA := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [dA] at hij ⊢ <;> norm_num
  have hA2B : A = (2 : ℝ) • B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, dA, dB] <;> norm_num
  have hC : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [C, B, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have heigC : orderedEigenvalues hC = dB := by
    have hconj : rot345.1ᵀ * C * (rot345.1ᵀ)ᵀ = B := by
      have hRR : rot345.1ᵀ * rot345.1 = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp rot345.2.1
      rw [Matrix.transpose_transpose]
      calc
        rot345.1ᵀ * (rot345.1 * B * rot345.1ᵀ) * rot345.1 =
            (rot345.1ᵀ * rot345.1) * B * (rot345.1ᵀ * rot345.1) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hRR, Matrix.one_mul, Matrix.mul_one]
    exact orderedEigenvalues_eq_of_orth_conj_diagonal hC (rot345⁻¹).2.1 hdB.antitone hconj
  have hsC : StrictAnti hC.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hC, heigC]; exact hdB
  exact ⟨hdA, hdB, hA2B, hC, heigC, hsC⟩

/-- **Failure of the triangle inequality for `commutatorDist`** on `3 × 3` symmetric matrices with
strictly decreasing eigenvalues. -/
theorem commutatorDist_not_triangle :
    ∃ A B C : Matrix (Fin 3) (Fin 3) ℝ,
      HasStrictDecrEigenvalues A ∧ HasStrictDecrEigenvalues B ∧ HasStrictDecrEigenvalues C ∧
        commutatorDist A B + commutatorDist B C < commutatorDist A C := by
  obtain ⟨hdA, hdB, hA2B, hC, _, hsC⟩ := tri_witness_props
  let B := Matrix.diagonal (![3, 2, 1] : Fin 3 → ℝ)
  let A := Matrix.diagonal (![6, 4, 2] : Fin 3 → ℝ)
  let C := rot345.1 * B * rot345.1ᵀ
  have hBC_pos : 0 < commutatorDist B C := by
    rw [commutatorDist_eq_norm_sub, norm_pos_iff]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp only [Matrix.sub_apply, Matrix.zero_apply, B, C, rot345, Matrix.diagonal_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply] at h01
    norm_num at h01
  have hAB : commutatorDist A B = 0 := by
    rw [show A = (2 : ℝ) • B from hA2B, commutatorDist_smul_left, commutatorDist_self, mul_zero]
  have hAC : commutatorDist A C = 2 * commutatorDist B C := by
    rw [show A = (2 : ℝ) • B from hA2B, commutatorDist_smul_left]; norm_num
  exact ⟨A, B, C, hasStrictDecrEigenvalues_diagonal_of_strictAnti hdA,
    hasStrictDecrEigenvalues_diagonal_of_strictAnti hdB,
    (hasStrictDecrEigenvalues_iff C).mpr ⟨hC, hsC⟩, by linarith⟩

/-- For real symmetric `A` and `B`, `‖B * A‖ = ‖A * B‖`. -/
theorem frobenius_norm_mul_comm_of_isHermitian {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖B * A‖ = ‖A * B‖ := by
  have hAs : Aᵀ = A := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hBs : Bᵀ = B := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have htr : (A * B)ᵀ = B * A := by rw [Matrix.transpose_mul, hAs, hBs]
  rw [← htr]
  have hsq : ‖(A * B)ᵀ‖ ^ 2 = ‖A * B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; rfl
  nlinarith [norm_nonneg (A * B)ᵀ, norm_nonneg (A * B)]

/-- For real symmetric `A` and `B`, `tr(A B A B) = ⟪A * B, B * A⟫_ℝ`. -/
theorem trace_mul_self_eq_frobenius_inner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B * (A * B)).trace = ⟪A * B, B * A⟫_ℝ := by
  have hAs : Aᵀ = A := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hBs : Bᵀ = B := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← trace_mul_transpose_eq_frobenius_inner, Matrix.transpose_mul, hAs, hBs]

/-- For real symmetric `A` and `B`, `d_C(A, B) ^ 2 = 2 * ‖A * B‖ ^ 2 - 2 * ⟪A * B, B * A⟫_ℝ`. -/
theorem commutatorDist_sq_eq_two_mul_norm_sq_sub_inner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    commutatorDist A B ^ 2 = 2 * ‖A * B‖ ^ 2 - 2 * ⟪A * B, B * A⟫_ℝ := by
  rw [commutatorDist_eq_norm_sub, norm_sub_sq_real, frobenius_norm_mul_comm_of_isHermitian hA hB]
  ring

/-- **Frobenius angle identity for `commutatorDist` (eq. 18)**. -/
theorem commutatorDist_div_norm_mul_eq_sqrt {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B ≠ 0) :
    commutatorDist A B / ‖A * B‖ =
      Real.sqrt (2 * (1 - ⟪A * B, B * A⟫_ℝ / ‖A * B‖ ^ 2)) ∧
    commutatorDist A B / ‖A * B‖ =
      Real.sqrt (2 * (1 - Real.cos (InnerProductGeometry.angle (A * B) (B * A)))) := by
  have hpos : 0 < ‖A * B‖ := norm_pos_iff.mpr hAB
  have hsq : (commutatorDist A B / ‖A * B‖) ^ 2 =
      2 * (1 - ⟪A * B, B * A⟫_ℝ / ‖A * B‖ ^ 2) := by
    rw [div_pow, commutatorDist_sq_eq_two_mul_norm_sq_sub_inner hA hB]; field_simp
  have h1 : commutatorDist A B / ‖A * B‖ =
      Real.sqrt (2 * (1 - ⟪A * B, B * A⟫_ℝ / ‖A * B‖ ^ 2)) := by
    rw [← hsq, Real.sqrt_sq (div_nonneg (commutatorDist_nonneg A B) hpos.le)]
  exact ⟨h1, by rw [h1, InnerProductGeometry.cos_angle,
    frobenius_norm_mul_comm_of_isHermitian hA hB, ← sq]⟩

/-! ### Section 3.3.1: Hoffman–Wielandt two-sided permutation bounds and `d_E^±` -/

/-- Rearrangement lower bound for antitone sequences on `Fin n`. -/
theorem sum_sq_sub_le_perm_of_antitone {n : ℕ} {a b : Fin n → ℝ} (ha : Antitone a)
    (hb : Antitone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (a i - b i) ^ 2 ≤ ∑ i : Fin n, (a i - b (σ i)) ^ 2 := by
  have hdot : ∑ i : Fin n, a i * b (σ i) ≤ ∑ i : Fin n, a i * b i :=
    Monovary.sum_mul_comp_perm_le_sum_mul (ha.monovary hb)
  have hsqB : ∑ i : Fin n, b (σ i) ^ 2 = ∑ i : Fin n, b i ^ 2 :=
    Equiv.sum_comp σ fun j ↦ b j ^ 2
  have hexp (τ : Equiv.Perm (Fin n)) :
      ∑ i : Fin n, (a i - b (τ i)) ^ 2 =
        ∑ i, a i ^ 2 + ∑ i, b (τ i) ^ 2 - 2 * ∑ i, a i * b (τ i) := by
    have hpt : ∀ i : Fin n, (a i - b (τ i)) ^ 2 =
        (a i ^ 2 + b (τ i) ^ 2) - 2 * (a i * b (τ i)) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := hexp 1; simp only [Equiv.Perm.coe_one, id_eq] at h1
  rw [h1, hexp σ, hsqB]; linarith

/-- Rearrangement upper bound for antitone sequences on `Fin n` (attained at `Fin.revPerm`). -/
theorem sum_sq_sub_perm_le_revPerm_of_antitone {n : ℕ} {a b : Fin n → ℝ} (ha : Antitone a)
    (hb : Antitone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (a i - b (σ i)) ^ 2 ≤ ∑ i : Fin n, (a i - b (Fin.revPerm i)) ^ 2 := by
  let g : Fin n → ℝ := fun i ↦ b (Fin.revPerm i)
  have hg : Monotone g := fun _ _ hij ↦ hb (Fin.rev_le_rev.mpr hij)
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.symm * σ
  have hdot : ∑ i : Fin n, a i * g i ≤ ∑ i : Fin n, a i * g (τ i) :=
    Antivary.sum_mul_le_sum_mul_comp_perm (σ := τ) (ha.antivary hg)
  have hgτ : ∀ i : Fin n, g (τ i) = b (σ i) := fun i ↦ by simp [g, τ, Equiv.Perm.mul_apply]
  simp_rw [hgτ] at hdot
  have hsq1 : ∑ i : Fin n, b (σ i) ^ 2 = ∑ i : Fin n, b i ^ 2 :=
    Equiv.sum_comp σ fun j ↦ b j ^ 2
  have hsq2 : ∑ i : Fin n, b (Fin.revPerm i) ^ 2 = ∑ i : Fin n, b i ^ 2 :=
    Equiv.sum_comp Fin.revPerm fun j ↦ b j ^ 2
  have hexp (π : Equiv.Perm (Fin n)) :
      ∑ i : Fin n, (a i - b (π i)) ^ 2 =
        ∑ i, a i ^ 2 + ∑ i, b (π i) ^ 2 - 2 * ∑ i, a i * b (π i) := by
    have hpt : ∀ i : Fin n, (a i - b (π i)) ^ 2 =
        (a i ^ 2 + b (π i) ^ 2) - 2 * (a i * b (π i)) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp σ, hexp Fin.revPerm, hsq1, hsq2]; linarith

/-- **Hoffman–Wielandt lower bound on `orderedEigenvalues` (eq. 5)**. -/
theorem sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  have hsum : ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 =
      ∑ j : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp e fun j ↦ (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2)
    rw [orderedEigenvalues_def, orderedEigenvalues_def]; rfl
  rw [hsum]; exact Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hA hB

/-- **Hoffman–Wielandt upper bound on `orderedEigenvalues` (eq. 4, right inequality)**. -/
theorem frobenius_norm_sub_sq_le_sum_sq_orderedEigenvalues_sub_revPerm {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖A - B‖ ^ 2 ≤
      ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (Fin.revPerm i)) ^ 2 := by
  have hhw := sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hB.neg
  rw [orderedEigenvalues_neg hB, sub_neg_eq_add] at hhw
  have hpar_mat : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpar_eig :
      (∑ i : Fin n, (orderedEigenvalues hA i - -orderedEigenvalues hB (Fin.revPerm i)) ^ 2) +
        (∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (Fin.revPerm i)) ^ 2) =
      2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_orderedEigenvalues_sq hA,
      frobenius_norm_sq_eq_sum_orderedEigenvalues_sq hB,
      ← Equiv.sum_comp Fin.revPerm fun j ↦ orderedEigenvalues hB j ^ 2, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Two-sided Hoffman–Wielandt permutation bounds (eqs. 3–5)**. -/
theorem hoffman_wielandt_two_sided_bounds {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
    let f : Equiv.Perm (Fin n) → ℝ :=
      fun σ ↦ ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2
    Finset.univ.inf' hne f = ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 ∧
    Finset.univ.sup' hne f =
      ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (Fin.revPerm i)) ^ 2 ∧
    Finset.univ.inf' hne f ≤ ‖A - B‖ ^ 2 ∧
    ‖A - B‖ ^ 2 ≤ Finset.univ.sup' hne f := by
  intro hne f
  have hinf : Finset.univ.inf' hne f = f 1 := by
    apply le_antisymm (Finset.inf'_le f (Finset.mem_univ 1))
    exact Finset.le_inf' hne f fun σ _ ↦ sum_sq_sub_le_perm_of_antitone
      (orderedEigenvalues_antitone hA) (orderedEigenvalues_antitone hB) σ
  have hsup : Finset.univ.sup' hne f = f Fin.revPerm := by
    apply le_antisymm
    · exact Finset.sup'_le hne f fun σ _ ↦ sum_sq_sub_perm_le_revPerm_of_antitone
        (orderedEigenvalues_antitone hA) (orderedEigenvalues_antitone hB) σ
    · exact Finset.le_sup' f (Finset.mem_univ Fin.revPerm)
  exact ⟨hinf, hsup, hinf ▸ sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hB,
    hsup ▸ frobenius_norm_sub_sq_le_sum_sq_orderedEigenvalues_sub_revPerm hA hB⟩

/-- **Relative-rotation Frobenius identity (eq. 6)**: `‖A - B‖ = ‖Λ_A - R Λ_B Rᵀ‖` for
`R = Q_A Q_Bᵀ`. -/
theorem frobenius_norm_sub_eq_of_spectral {n : ℕ}
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (Λ_A Λ_B : Matrix (Fin n) (Fin n) ℝ) :
    ‖QA.1ᵀ * Λ_A * QA.1 - QB.1ᵀ * Λ_B * QB.1‖ =
      ‖Λ_A - (QA.1 * QB.1ᵀ) * Λ_B * (QA.1 * QB.1ᵀ)ᵀ‖ := by
  have hAA : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp QA.2.1
  have hrew : QA.1 * (QA.1ᵀ * Λ_A * QA.1 - QB.1ᵀ * Λ_B * QB.1) * QA.1ᵀ =
      Λ_A - (QA.1 * QB.1ᵀ) * Λ_B * (QA.1 * QB.1ᵀ)ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : QA.1 * (QA.1ᵀ * Λ_A * QA.1) * QA.1ᵀ = (QA.1 * QA.1ᵀ) * Λ_A * (QA.1 * QA.1ᵀ) := by
      simp only [Matrix.mul_assoc]
    have h2 : QA.1 * (QB.1ᵀ * Λ_B * QB.1) * QA.1ᵀ =
        (QA.1 * QB.1ᵀ) * Λ_B * (QA.1 * QB.1ᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, hAA, Matrix.one_mul, Matrix.mul_one, h2]
  have hinv : QA.1ᵀ = (QA⁻¹).1 := rfl
  rw [← hrew, hinv, frobenius_norm_mul_specialOrthogonal _ (QA⁻¹),
    frobenius_norm_specialOrthogonal_mul]

/-- The upper Hoffman–Wielandt permutation semi-metric `d_E^+(A, B)` (lines 284–286). -/
def dEPlus {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' ⟨1, Finset.mem_univ 1⟩ fun σ ↦
    ‖A - B‖ ^ 2 - ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2

/-- Unfolding equation for `dEPlus`. -/
theorem dEPlus_def {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEPlus hA hB =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' ⟨1, Finset.mem_univ 1⟩ fun σ ↦
        ‖A - B‖ ^ 2 - ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2 :=
  (rfl)

/-- The lower Hoffman–Wielandt permutation semi-metric `d_E^-(A, B)` (lines 284–286). -/
def dEMinus {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' ⟨1, Finset.mem_univ 1⟩ fun σ ↦
    -‖A - B‖ ^ 2 + ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2

/-- Unfolding equation for `dEMinus`. -/
theorem dEMinus_def {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEMinus hA hB =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' ⟨1, Finset.mem_univ 1⟩ fun σ ↦
        -‖A - B‖ ^ 2 + ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2 :=
  (rfl)

/-- The combined Hoffman–Wielandt semi-metric `min_{±} |d_E^±(A, B)|` (lines 284–286). -/
def minAbsDE {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ℝ :=
  min |dEPlus hA hB| |dEMinus hA hB|

/-- Unfolding equation for `minAbsDE`. -/
theorem minAbsDE_def {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    minAbsDE hA hB = min |dEPlus hA hB| |dEMinus hA hB| :=
  (rfl)

/-- Closed-form evaluation `d_E^+(A, B) = ‖A - B‖ ^ 2 - ∑ i, (λ_i(A) - λ_i(B)) ^ 2` (at `σ = 1`). -/
theorem dEPlus_eq_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEPlus hA hB =
      ‖A - B‖ ^ 2 - ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 := by
  rw [dEPlus_def]
  apply le_antisymm
  · refine Finset.sup'_le ⟨1, Finset.mem_univ 1⟩ _ fun σ _ ↦ ?_
    linarith [sum_sq_sub_le_perm_of_antitone (orderedEigenvalues_antitone hA)
      (orderedEigenvalues_antitone hB) σ]
  · have h1 := Finset.le_sup'
      (fun σ : Equiv.Perm (Fin n) ↦
        ‖A - B‖ ^ 2 - ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2)
      (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    simpa only [Equiv.Perm.coe_one, id_eq] using h1

/-- Exact negation relation `d_E^-(A, B) = -d_E^+(A, B)`. -/
theorem dEMinus_eq_neg_dEPlus {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEMinus hA hB = -dEPlus hA hB := by
  rw [dEMinus_def, dEPlus_eq_sub]
  apply le_antisymm
  · have h1 := Finset.inf'_le
      (fun σ : Equiv.Perm (Fin n) ↦
        -‖A - B‖ ^ 2 + ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB (σ i)) ^ 2)
      (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    simp only [Equiv.Perm.coe_one, id_eq] at h1; linarith
  · refine Finset.le_inf' ⟨1, Finset.mem_univ 1⟩ _ fun σ _ ↦ ?_
    linarith [sum_sq_sub_le_perm_of_antitone (orderedEigenvalues_antitone hA)
      (orderedEigenvalues_antitone hB) σ]

/-- Nonnegativity `0 ≤ d_E^+(A, B)`. -/
theorem dEPlus_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    0 ≤ dEPlus hA hB := by
  rw [dEPlus_eq_sub]; linarith [sum_sq_orderedEigenvalues_sub_le_frobenius_norm_sub_sq hA hB]

/-- Because `d_E^- = -d_E^+` and `0 ≤ d_E^+`, `minAbsDE hA hB = dEPlus hA hB`. -/
@[simp]
theorem minAbsDE_eq_dEPlus {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    minAbsDE hA hB = dEPlus hA hB := by
  rw [minAbsDE_def, dEMinus_eq_neg_dEPlus, abs_neg, min_self, abs_of_nonneg (dEPlus_nonneg hA hB)]

/-- Nonnegativity of `minAbsDE`. -/
theorem minAbsDE_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    0 ≤ minAbsDE hA hB := by
  rw [minAbsDE_eq_dEPlus]; exact dEPlus_nonneg hA hB

/-- Self-distance vanishes for `dEPlus`. -/
@[simp]
theorem dEPlus_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    dEPlus hA hA = 0 := by simp [dEPlus_eq_sub]

/-- Self-distance vanishes for `dEMinus`. -/
@[simp]
theorem dEMinus_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    dEMinus hA hA = 0 := by rw [dEMinus_eq_neg_dEPlus, dEPlus_self, neg_zero]

/-- Self-distance vanishes for `minAbsDE`. -/
theorem minAbsDE_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    minAbsDE hA hA = 0 := by rw [minAbsDE_eq_dEPlus, dEPlus_self]

/-- Symmetry of `dEPlus`. -/
theorem dEPlus_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEPlus hA hB = dEPlus hB hA := by
  rw [dEPlus_eq_sub, dEPlus_eq_sub, norm_sub_rev]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Symmetry of `dEMinus`. -/
theorem dEMinus_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    dEMinus hA hB = dEMinus hB hA := by
  rw [dEMinus_eq_neg_dEPlus, dEMinus_eq_neg_dEPlus, dEPlus_comm]

/-- Symmetry of `minAbsDE`. -/
theorem minAbsDE_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    minAbsDE hA hB = minAbsDE hB hA := by
  rw [minAbsDE_eq_dEPlus, minAbsDE_eq_dEPlus, dEPlus_comm]

/-- Trace formula `d_E^+(A, B) = 2 * ∑ i, λ_i(A) * λ_i(B) - 2 * tr(A * B)`. -/
theorem dEPlus_eq_two_mul_sum_mul_sub_trace {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    dEPlus hA hB =
      2 * (∑ i : Fin n, orderedEigenvalues hA i * orderedEigenvalues hB i) -
        2 * (A * B).trace := by
  have hBs : Bᵀ = B := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (A * B).trace := by
    rw [norm_sub_sq_real, ← trace_mul_transpose_eq_frobenius_inner, hBs]; ring
  have hsum : ∑ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 =
      (∑ i, orderedEigenvalues hA i ^ 2) + (∑ i, orderedEigenvalues hB i ^ 2) -
        2 * ∑ i, orderedEigenvalues hA i * orderedEigenvalues hB i := by
    have hpt : ∀ i : Fin n, (orderedEigenvalues hA i - orderedEigenvalues hB i) ^ 2 =
        (orderedEigenvalues hA i ^ 2 + orderedEigenvalues hB i ^ 2) -
          2 * (orderedEigenvalues hA i * orderedEigenvalues hB i) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dEPlus_eq_sub, hnorm, frobenius_norm_sq_eq_sum_orderedEigenvalues_sq hA,
    frobenius_norm_sq_eq_sum_orderedEigenvalues_sq hB, hsum]; ring

/-- **Failure of the triangle inequality for `dEPlus` and `minAbsDE`** on `3 × 3` symmetric
matrices with strictly decreasing eigenvalues. -/
theorem minAbsDE_not_triangle :
    ∃ (A B C : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (hC : C.IsHermitian),
      StrictAnti hA.eigenvalues₀ ∧ StrictAnti hB.eigenvalues₀ ∧ StrictAnti hC.eigenvalues₀ ∧
        minAbsDE hA hB + minAbsDE hB hC < minAbsDE hA hC ∧
        dEPlus hA hB + dEPlus hB hC < dEPlus hA hC := by
  obtain ⟨hdA, hdB, hA2B, hC, heigC, hsC⟩ := tri_witness_props
  let dB : Fin 3 → ℝ := ![3, 2, 1]
  let dA : Fin 3 → ℝ := ![6, 4, 2]
  let hA := isHermitian_diagonal_real dA
  let hB := isHermitian_diagonal_real dB
  let C := rot345.1 * Matrix.diagonal dB * rot345.1ᵀ
  have heigA : orderedEigenvalues hA = dA := orderedEigenvalues_diagonal_of_antitone hdA.antitone
  have heigB : orderedEigenvalues hB = dB := orderedEigenvalues_diagonal_of_antitone hdB.antitone
  have hsA : StrictAnti hA.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA, heigA]; exact hdA
  have hsB : StrictAnti hB.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hB, heigB]; exact hdB
  have hAB0 : dEPlus hA hB = 0 := by
    rw [dEPlus_eq_sub, heigA, heigB, frobenius_norm_sq_eq_sum_sq]; simp [dA, dB, Fin.sum_univ_three]
  have hBC_pos : 0 < dEPlus hB hC := by
    rw [dEPlus_eq_sub, heigB, heigC]
    have hzero : (∑ i : Fin 3, (dB i - dB i) ^ 2) = 0 := by simp
    rw [hzero, sub_zero]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hsub ↦ ?_)
    have h01 := congrFun (congrFun hsub 0) 1
    simp only [Matrix.sub_apply, Matrix.zero_apply, dB, rot345, Matrix.diagonal_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply] at h01
    norm_num at h01
  have hAC_two : dEPlus hA hC = 2 * dEPlus hB hC := by
    have hdA2 : ∀ i, dA i = 2 * dB i := fun i ↦ by fin_cases i <;> simp [dA, dB] <;> norm_num
    rw [dEPlus_eq_two_mul_sum_mul_sub_trace hA hC, dEPlus_eq_two_mul_sum_mul_sub_trace hB hC,
      heigA, heigB, heigC]
    change 2 * ∑ i, dA i * dB i - 2 * (Matrix.diagonal dA * C).trace =
      2 * (2 * ∑ i, dB i * dB i - 2 * (Matrix.diagonal dB * C).trace)
    rw [show Matrix.diagonal dA = (2 : ℝ) • Matrix.diagonal dB from hA2B,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hdA2, mul_assoc, ← Finset.mul_sum]; ring
  refine ⟨Matrix.diagonal dA, Matrix.diagonal dB, C, hA, hB, hC, hsA, hsB, hsC, ?_, by linarith⟩
  simp only [minAbsDE_eq_dEPlus]; linarith

/-! ### Section 3.3.1: Lemmas 3.1–3.2, Remark 3.3, and Erratum 1–2 counterexamples -/

private lemma one_sub_cos_eq_two_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma one_sub_cos_bounds (θ : ℝ) :
    0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_sin_half_sq]
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
  linarith

private lemma abs_sin_sq_sub_sq_le (θ : ℝ) :
    |Real.sin θ ^ 2 - θ ^ 2| ≤ |θ| ^ 4 / 3 := by
  have hfac : Real.sin θ ^ 2 - θ ^ 2 = -(θ - Real.sin θ) * (Real.sin θ + θ) := by ring
  have h1 : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := Real.abs_sub_sin_le θ
  have h2 : |Real.sin θ + θ| ≤ 2 * |θ| := by
    linarith [abs_add_le (Real.sin θ) θ, Real.abs_sin_le_abs (x := θ)]
  rw [hfac, abs_mul, abs_neg]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_two_mul_one_sub_cos_sub_sq_le (θ : ℝ) :
    |2 * (1 - Real.cos θ) - θ ^ 2| ≤ |θ| ^ 4 / 12 := by
  have hrew : 2 * (1 - Real.cos θ) - θ ^ 2 = 4 * (Real.sin (θ / 2) ^ 2 - (θ / 2) ^ 2) := by
    rw [one_sub_cos_eq_two_sin_half_sq]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
  have hb := abs_sin_sq_sub_sq_le (θ / 2)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hb
  linarith

private lemma rodrigues_conj_expand (s c : ℝ) (M₁ M₂ K Kt : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 + s • Kt + c • K ^ 2) * M₁ * (1 + s • K + c • K ^ 2) * M₂ =
      M₁ * M₂ + s • (M₁ * K * M₂ + Kt * M₁ * M₂) +
        c • (M₁ * K ^ 2 * M₂ + K ^ 2 * M₁ * M₂) +
        (s ^ 2) • (Kt * M₁ * K * M₂) +
        (s * c) • (K ^ 2 * M₁ * K * M₂ + Kt * M₁ * K ^ 2 * M₂) +
        (c ^ 2) • (K ^ 2 * M₁ * K ^ 2 * M₂) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul, sq, Matrix.mul_assoc, mul_comm c s]
  abel

/-- **Rodrigues trace expansion (`lines 309–322`)** for `tr(A * B)` when `Q_A Q_Bᵀ = exp(θ • K)`. -/
theorem trace_mul_rodrigues_expansion {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k)) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1)).trace =
      (Λ_A * Λ_B).trace +
        2 * (1 - Real.cos θ) * (K ^ 2 * Λ_B * Λ_A).trace +
        Real.sin θ ^ 2 * (Kᵀ * Λ_A * K * Λ_B).trace +
        Real.sin θ * (1 - Real.cos θ) *
          ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace) +
        (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace := by
  intro Λ_A Λ_B K
  let R := QA.1 * QB.1ᵀ
  have hBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QB.2.1
  have htrR : ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1)).trace =
      (Rᵀ * Λ_A * R * Λ_B).trace := by
    have hmul : QB.1 * ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1)) * QB.1ᵀ =
        (Rᵀ * Λ_A * R) * (Λ_B * (QB.1 * QB.1ᵀ)) := by
      simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hcyc : (QB.1 * ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1)) * QB.1ᵀ).trace =
        ((QA.1ᵀ * Λ_A * QA.1) * (QB.1ᵀ * Λ_B * QB.1)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QB.2.1, Matrix.one_mul]
    rw [← hcyc, hmul, hBB, Matrix.mul_one, ← Matrix.mul_assoc]
  have hR_exp : R = 1 + Real.sin θ • K + (1 - Real.cos θ) • K ^ 2 := by
    dsimp [R, K]; rw [hR, exp_smul_crossProductMatrix hk θ]
  have hK_skew : Kᵀ = -K := TauCeti.transpose_crossProductMatrix k
  have hK2_symm : (K ^ 2)ᵀ = K ^ 2 := by rw [sq, Matrix.transpose_mul, hK_skew, neg_mul_neg]
  have hRt : Rᵀ = 1 + Real.sin θ • Kᵀ + (1 - Real.cos θ) • K ^ 2 := by
    rw [hR_exp, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_smul, hK2_symm]
  have hcommAB : Λ_A * Λ_B = Λ_B * Λ_A := by
    dsimp [Λ_A, Λ_B]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hlin1 : (Λ_A * K * Λ_B).trace + (Kᵀ * Λ_A * Λ_B).trace = 0 := by
    rw [trace_mul_cycle3 Λ_A K Λ_B, Matrix.mul_assoc K Λ_B Λ_A, ← hcommAB,
      ← Matrix.mul_assoc K Λ_A Λ_B, hK_skew, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
      add_neg_cancel]
  have hlin2 : (Λ_A * K ^ 2 * Λ_B).trace + (K ^ 2 * Λ_A * Λ_B).trace =
      2 * (K ^ 2 * Λ_B * Λ_A).trace := by
    rw [trace_mul_cycle3 Λ_A (K ^ 2) Λ_B, Matrix.mul_assoc (K ^ 2) Λ_A Λ_B, hcommAB,
      ← Matrix.mul_assoc (K ^ 2) Λ_B Λ_A]; ring
  have hcub : (Kᵀ * Λ_A * K ^ 2 * Λ_B).trace = -(K ^ 2 * Λ_B * K * Λ_A).trace := by
    rw [hK_skew, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    rw [Matrix.mul_assoc (K * Λ_A) (K ^ 2) Λ_B, Matrix.trace_mul_comm (K * Λ_A) (K ^ 2 * Λ_B),
      ← Matrix.mul_assoc (K ^ 2 * Λ_B) K Λ_A]
  rw [htrR, hRt, hR_exp, rodrigues_conj_expand]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hlin1, hlin2, hcub]; ring

/-- **Exact Frobenius-difference trace expansion (`lines 303–323`)** with factor `-2`. -/
theorem frobenius_sub_sq_trace_expansion {dA dB : Fin 3 → ℝ} {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k)) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let A := QA.1ᵀ * Λ_A * QA.1
    let B := QB.1ᵀ * Λ_B * QB.1
    ‖A - B‖ ^ 2 - ‖Λ_A - Λ_B‖ ^ 2 =
      -4 * (1 - Real.cos θ) * (K ^ 2 * Λ_B * Λ_A).trace -
        2 * Real.sin θ ^ 2 * (Kᵀ * Λ_A * K * Λ_B).trace -
        2 * Real.sin θ * (1 - Real.cos θ) *
          ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace) -
        2 * (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace := by
  intro Λ_A Λ_B K A B
  have hnormA : ‖A‖ = ‖Λ_A‖ := by
    have hinv : QA.1ᵀ = (QA⁻¹).1 := rfl
    dsimp [A]
    rw [frobenius_norm_mul_specialOrthogonal _ QA, hinv,
      frobenius_norm_specialOrthogonal_mul (QA⁻¹)]
  have hnormB : ‖B‖ = ‖Λ_B‖ := by
    have hinv : QB.1ᵀ = (QB⁻¹).1 := rfl
    dsimp [B]
    rw [frobenius_norm_mul_specialOrthogonal _ QB, hinv,
      frobenius_norm_specialOrthogonal_mul (QB⁻¹)]
  have hBs : Bᵀ = B := by
    dsimp [B, Λ_B]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiff : ‖A - B‖ ^ 2 - ‖Λ_A - Λ_B‖ ^ 2 =
      2 * (Λ_A * Λ_B).trace - 2 * (A * B).trace := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hnormA, hnormB,
      ← trace_mul_transpose_eq_frobenius_inner A B, hBs,
      ← trace_mul_transpose_eq_frobenius_inner Λ_A Λ_B, Matrix.diagonal_transpose]; ring
  rw [hdiff, trace_mul_rodrigues_expansion hk QA QB θ hR]; ring

/-- **Repaired Lemma 3.1 (Taylor expansion)**: `dEPlus hA hB` equals
`-2 * θ ^ 2 * (tr(K² Λ_B Λ_A) - tr(K Λ_A K Λ_B))` up to an explicit `O(|θ| ^ 3)` remainder. -/
theorem dEPlus_taylor_two_mul_theta_sq {dA dB : Fin 3 → ℝ} (hdA : Antitone dA) (hdB : Antitone dB)
    {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAspec : A = QA.1ᵀ * Matrix.diagonal dA * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal dB * QB.1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    |dEPlus hA hB - (-2 * θ ^ 2 * ((K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace))| ≤
      (|(K ^ 2 * Λ_B * Λ_A).trace| / 6 +
        2 * |(K * Λ_A * K * Λ_B).trace| / 3 +
        |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| +
        |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2) * |θ| ^ 3 := by
  intro Λ_A Λ_B K
  have heigA := orderedEigenvalues_eq_of_spectral_antitone hA QA hdA hAspec
  have heigB := orderedEigenvalues_eq_of_spectral_antitone hB QB hdB hBspec
  have hdiag_norm : ‖Λ_A - Λ_B‖ ^ 2 = ∑ i : Fin 3, (dA i - dB i) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp [Λ_A, Λ_B, Fin.sum_univ_three]
  have hdE : dEPlus hA hB = ‖A - B‖ ^ 2 - ‖Λ_A - Λ_B‖ ^ 2 := by
    rw [dEPlus_eq_sub, heigA, heigB, ← hdiag_norm]
  have hKt : (Kᵀ * Λ_A * K * Λ_B).trace = -(K * Λ_A * K * Λ_B).trace := by
    rw [TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.trace_neg]
  have hrem : dEPlus hA hB -
      (-2 * θ ^ 2 * ((K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace)) =
      (-2 * (2 * (1 - Real.cos θ) - θ ^ 2) * (K ^ 2 * Λ_B * Λ_A).trace +
        2 * (Real.sin θ ^ 2 - θ ^ 2) * (K * Λ_A * K * Λ_B).trace) +
      (-2 * (Real.sin θ * (1 - Real.cos θ)) *
          ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace) +
        -2 * (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace) := by
    rw [hdE, hAspec, hBspec, frobenius_sub_sq_trace_expansion hk QA QB θ hR, hKt]; ring
  have hpow4 : |θ| ^ 4 ≤ |θ| ^ 3 := by
    have h4 : |θ| ^ 4 = |θ| ^ 3 * |θ| := by ring
    nlinarith [pow_nonneg (abs_nonneg θ) 3]
  have hb1 : |-2 * (2 * (1 - Real.cos θ) - θ ^ 2) * (K ^ 2 * Λ_B * Λ_A).trace| ≤
      (|(K ^ 2 * Λ_B * Λ_A).trace| / 6) * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hc' : |2 * (1 - Real.cos θ) - θ ^ 2| ≤ |θ| ^ 3 / 12 := by
      linarith [abs_two_mul_one_sub_cos_sub_sq_le θ]
    calc
      2 * |2 * (1 - Real.cos θ) - θ ^ 2| * |(K ^ 2 * Λ_B * Λ_A).trace| ≤
          2 * (|θ| ^ 3 / 12) * |(K ^ 2 * Λ_B * Λ_A).trace| := by gcongr
      _ = (|(K ^ 2 * Λ_B * Λ_A).trace| / 6) * |θ| ^ 3 := by ring
  have hb2 : |2 * (Real.sin θ ^ 2 - θ ^ 2) * (K * Λ_A * K * Λ_B).trace| ≤
      (2 * |(K * Λ_A * K * Λ_B).trace| / 3) * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hs' : |Real.sin θ ^ 2 - θ ^ 2| ≤ |θ| ^ 3 / 3 := by linarith [abs_sin_sq_sub_sq_le θ]
    calc
      2 * |Real.sin θ ^ 2 - θ ^ 2| * |(K * Λ_A * K * Λ_B).trace| ≤
          2 * (|θ| ^ 3 / 3) * |(K * Λ_A * K * Λ_B).trace| := by gcongr
      _ = (2 * |(K * Λ_A * K * Λ_B).trace| / 3) * |θ| ^ 3 := by ring
  have hb3 : |-2 * (Real.sin θ * (1 - Real.cos θ)) *
      ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace)| ≤
      |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (one_sub_cos_bounds θ).1]
    have hsc : |Real.sin θ| * (1 - Real.cos θ) ≤ |θ| * (|θ| ^ 2 / 2) := by
      have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      exact mul_le_mul Real.abs_sin_le_abs (hsq ▸ (one_sub_cos_bounds θ).2)
        (one_sub_cos_bounds θ).1 (abs_nonneg θ)
    have hsc' : 2 * (|Real.sin θ| * (1 - Real.cos θ)) ≤ |θ| ^ 3 := by linarith
    calc
      2 * (|Real.sin θ| * (1 - Real.cos θ)) *
          |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| ≤
          |θ| ^ 3 * |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| := by gcongr
      _ = |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| * |θ| ^ 3 :=
        mul_comm _ _
  have hb4 : |-2 * (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| ≤
      (|(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2) * |θ| ^ 3 := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg _)]
    have hc2 : (1 - Real.cos θ) ^ 2 ≤ |θ| ^ 3 / 4 := by
      have hsq := pow_le_pow_left₀ (one_sub_cos_bounds θ).1 (one_sub_cos_bounds θ).2 2
      have hθ4 : (θ ^ 2 / 2) ^ 2 = |θ| ^ 4 / 4 := by
        have habs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        calc (θ ^ 2 / 2) ^ 2 = (|θ| ^ 2) ^ 2 / 4 := by rw [habs]; ring
          _ = |θ| ^ 4 / 4 := by ring
      linarith
    calc
      2 * (1 - Real.cos θ) ^ 2 * |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| ≤
          2 * (|θ| ^ 3 / 4) * |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| := by gcongr
      _ = (|(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2) * |θ| ^ 3 := by ring
  rw [hrem]
  linarith [abs_add_le
      (-2 * (2 * (1 - Real.cos θ) - θ ^ 2) * (K ^ 2 * Λ_B * Λ_A).trace +
        2 * (Real.sin θ ^ 2 - θ ^ 2) * (K * Λ_A * K * Λ_B).trace)
      (-2 * (Real.sin θ * (1 - Real.cos θ)) *
          ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace) +
        -2 * (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace),
    abs_add_le (-2 * (2 * (1 - Real.cos θ) - θ ^ 2) * (K ^ 2 * Λ_B * Λ_A).trace)
      (2 * (Real.sin θ ^ 2 - θ ^ 2) * (K * Λ_A * K * Λ_B).trace),
    abs_add_le (-2 * (Real.sin θ * (1 - Real.cos θ)) *
        ((K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace))
      (-2 * (1 - Real.cos θ) ^ 2 * (K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace)]

/-- **Lemma 3.1 discrepancy counterexample (missing factor of `2`)**. -/
theorem lemma_3_1_missing_factor_two_erratum_counterexample :
    let d₀ : Fin 3 → ℝ := ![2, 1, 0]
    let k₀ : Fin 3 → ℝ := ![1, 0, 0]
    let K₀ := TauCeti.crossProductMatrix ℝ k₀
    let Λ := Matrix.diagonal d₀
    let hA := isHermitian_diagonal_real d₀
    let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun θ ↦ (NormedSpace.exp (θ • K₀))ᵀ * Λ * NormedSpace.exp (θ • K₀)
    StrictAnti d₀ ∧
      k₀ ⬝ᵥ k₀ = 1 ∧
      (K₀ ^ 2 * Λ * Λ).trace - (K₀ * Λ * K₀ * Λ).trace = -1 ∧
      (∀ θ : ℝ, ∃ hB : (B θ).IsHermitian, StrictAnti hB.eigenvalues₀ ∧
        minAbsDE hA hB = 2 * Real.sin θ ^ 2) ∧
      (∀ θ : ℝ, 0 < |θ| → |θ| ≤ 1 / 2 → ∀ hB : (B θ).IsHermitian,
        θ ^ 2 / 2 ≤
          |θ ^ 2 - minAbsDE hA hB / (|(K₀ ^ 2 * Λ * Λ).trace - (K₀ * Λ * K₀ * Λ).trace|)|) ∧
      (∀ C : ℝ, 0 < C → ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ hB : (B θ).IsHermitian,
        C * |θ| ^ 3 <
          |θ ^ 2 - minAbsDE hA hB / (|(K₀ ^ 2 * Λ * Λ).trace - (K₀ * Λ * K₀ * Λ).trace|)|) := by
  intro d₀ k₀ K₀ Λ hA B
  have hd₀ : StrictAnti d₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d₀] at hij ⊢
  have hk₀ : k₀ ⬝ᵥ k₀ = 1 := by simp [k₀, dotProduct, Fin.sum_univ_three]
  have htr : (K₀ ^ 2 * Λ * Λ).trace - (K₀ * Λ * K₀ * Λ).trace = -1 := by
    simp only [K₀, Λ, d₀, k₀, sq, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
    norm_num
  have hmin (θ : ℝ) (hB : (B θ).IsHermitian) : minAbsDE hA hB = 2 * Real.sin θ ^ 2 := by
    let QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨NormedSpace.exp (θ • K₀), exp_smul_crossProductMatrix_mem_specialOrthogonalGroup k₀ θ⟩
    have hK_skew : K₀ᵀ = -K₀ := TauCeti.transpose_crossProductMatrix k₀
    have hK2_symm : (K₀ ^ 2)ᵀ = K₀ ^ 2 := by rw [sq, Matrix.transpose_mul, hK_skew, neg_mul_neg]
    have hR : (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * QB.1ᵀ =
        NormedSpace.exp ((-θ) • K₀) := by
      change 1 * (NormedSpace.exp (θ • K₀))ᵀ = _
      rw [Matrix.one_mul, exp_smul_crossProductMatrix hk₀ θ, exp_smul_crossProductMatrix hk₀ (-θ),
        Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_smul, hK2_symm, hK_skew, smul_neg, Real.sin_neg, neg_smul, Real.cos_neg]
    have hBspec : B θ = QB.1ᵀ * Λ * QB.1 := rfl
    have heigA := orderedEigenvalues_diagonal_of_antitone hd₀.antitone hA
    have heigB := orderedEigenvalues_eq_of_spectral_antitone hB QB hd₀.antitone hBspec
    rw [minAbsDE_eq_dEPlus, dEPlus_eq_sub, heigA, heigB]
    have hzero : (∑ i : Fin 3, (d₀ i - d₀ i) ^ 2) = 0 := by simp
    rw [hzero, sub_zero]
    have hexp := frobenius_sub_sq_trace_expansion (dA := d₀) (dB := d₀) hk₀ 1 QB (-θ) hR
    simp only [Submonoid.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self,
      norm_zero, zero_pow two_ne_zero, sub_zero, Real.sin_neg, neg_sq, Real.cos_neg] at hexp
    change ‖Λ - QB.1ᵀ * Λ * QB.1‖ ^ 2 = _
    rw [hexp]
    have ht1 : (K₀ ^ 2 * Λ * Λ).trace = -1 := by
      simp only [K₀, Λ, d₀, k₀, sq, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
        TauCeti.crossProductMatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
      norm_num
    have ht2 : (K₀ᵀ * Λ * K₀ * Λ).trace = 0 := by
      simp only [K₀, Λ, d₀, k₀, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
        TauCeti.crossProductMatrix_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.of_apply]
      norm_num
    have ht4 : (K₀ ^ 2 * Λ * K₀ ^ 2 * Λ).trace = 1 := by
      simp only [K₀, Λ, d₀, k₀, sq, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
        TauCeti.crossProductMatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
      norm_num
    change -4 * (1 - Real.cos θ) * (K₀ ^ 2 * Λ * Λ).trace -
        2 * Real.sin θ ^ 2 * (K₀ᵀ * Λ * K₀ * Λ).trace -
        2 * (-Real.sin θ) * (1 - Real.cos θ) * 0 -
        2 * (1 - Real.cos θ) ^ 2 * (K₀ ^ 2 * Λ * K₀ ^ 2 * Λ).trace = _
    rw [ht1, ht2, ht4]; linarith [Real.sin_sq_add_cos_sq θ]
  have hB_exists (θ : ℝ) : ∃ hB : (B θ).IsHermitian, StrictAnti hB.eigenvalues₀ ∧
      minAbsDE hA hB = 2 * Real.sin θ ^ 2 := by
    have hBs : (B θ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [B, Λ]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    let QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨NormedSpace.exp (θ • K₀), exp_smul_crossProductMatrix_mem_specialOrthogonalGroup k₀ θ⟩
    have hBspec : B θ = QB.1ᵀ * Λ * QB.1 := rfl
    have heigB := orderedEigenvalues_eq_of_spectral_antitone hBs QB hd₀.antitone hBspec
    have hsB : StrictAnti hBs.eigenvalues₀ := by
      rw [← strictAnti_orderedEigenvalues_iff hBs, heigB]; exact hd₀
    exact ⟨hBs, hsB, hmin θ hBs⟩
  have hlb (θ : ℝ) (_hpos : 0 < |θ|) (hle : |θ| ≤ 1 / 2) (hB : (B θ).IsHermitian) :
      θ ^ 2 / 2 ≤
        |θ ^ 2 - minAbsDE hA hB / (|(K₀ ^ 2 * Λ * Λ).trace - (K₀ * Λ * K₀ * Λ).trace|)| := by
    rw [hmin θ hB, htr, abs_neg, abs_one, div_one]
    have hs := abs_sin_sq_sub_sq_le θ
    have hθ2 : θ ^ 2 ≤ 1 / 4 := by
      have hsq : |θ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) hle 2
      rw [sq_abs] at hsq; linarith
    have hθ4 : |θ| ^ 4 ≤ θ ^ 2 / 4 := by
      have habs4 : |θ| ^ 4 = θ ^ 2 * θ ^ 2 := by rw [← sq_abs]; ring
      rw [habs4]; nlinarith [sq_nonneg θ]
    exact le_abs.mpr (Or.inr (by linarith [sq_nonneg θ, (abs_le.mp hs).1]))
  refine ⟨hd₀, hk₀, htr, hB_exists, hlb, fun C hC ↦ ?_⟩
  let θ : ℝ := min (1 / 4) (1 / (4 * C))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt : θ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hCθ : C * θ ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 4) (1 / (4 * C))) hC.le
    rwa [show C * (1 / (4 * C)) = 1 / 4 by field_simp] at hmul
  refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, fun hB ↦ ?_⟩
  have h1 := hlb θ (abs_pos.mpr hθ_pos.ne') (by rw [abs_of_pos hθ_pos]; exact hθ_lt.le) hB
  have hcub : C * |θ| ^ 3 < θ ^ 2 / 2 := by
    rw [abs_of_pos hθ_pos, show C * θ ^ 3 = (C * θ) * θ ^ 2 by ring]
    nlinarith [sq_pos_of_pos hθ_pos]
  exact hcub.trans_le h1

/-- The `3 × 3` diagonal normalizing matrix `M(A, B)` of Lemma 3.2 (eqs. 14a–c). -/
def normMatrixM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![-(orderedEigenvalues hA 1 - orderedEigenvalues hA 2) *
        (orderedEigenvalues hB 1 - orderedEigenvalues hB 2),
      -(orderedEigenvalues hA 0 - orderedEigenvalues hA 2) *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 2),
      -(orderedEigenvalues hA 0 - orderedEigenvalues hA 1) *
        (orderedEigenvalues hB 0 - orderedEigenvalues hB 1)]

/-- Unfolding equation for `normMatrixM`. -/
theorem normMatrixM_def {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixM hA hB =
      Matrix.diagonal
        ![-(orderedEigenvalues hA 1 - orderedEigenvalues hA 2) *
            (orderedEigenvalues hB 1 - orderedEigenvalues hB 2),
          -(orderedEigenvalues hA 0 - orderedEigenvalues hA 2) *
            (orderedEigenvalues hB 0 - orderedEigenvalues hB 2),
          -(orderedEigenvalues hA 0 - orderedEigenvalues hA 1) *
            (orderedEigenvalues hB 0 - orderedEigenvalues hB 1)] :=
  (rfl)

/-- Diagonal entries `M_{11}`, `M_{22}`, `M_{33}` of `normMatrixM` (eqs. 14a–c). -/
@[simp]
theorem normMatrixM_apply_zero {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixM hA hB 0 0 = -(orderedEigenvalues hA 1 - orderedEigenvalues hA 2) *
      (orderedEigenvalues hB 1 - orderedEigenvalues hB 2) := (rfl)

/-- Entry `(1, 1)` (`M_{22}`) of `normMatrixM` (eq. 14b). -/
@[simp]
theorem normMatrixM_apply_one {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixM hA hB 1 1 = -(orderedEigenvalues hA 0 - orderedEigenvalues hA 2) *
      (orderedEigenvalues hB 0 - orderedEigenvalues hB 2) := (rfl)

/-- Entry `(2, 2)` (`M_{33}`) of `normMatrixM` (eq. 14c). -/
@[simp]
theorem normMatrixM_apply_two {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixM hA hB 2 2 = -(orderedEigenvalues hA 0 - orderedEigenvalues hA 1) *
      (orderedEigenvalues hB 0 - orderedEigenvalues hB 1) := (rfl)

/-- Off-diagonal entries of `normMatrixM` vanish. -/
@[simp]
theorem normMatrixM_apply_of_ne {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {i j : Fin 3} (hij : i ≠ j) :
    normMatrixM hA hB i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- `normMatrixM` is symmetric in `(A, B)`. -/
theorem normMatrixM_comm {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    normMatrixM hA hB = normMatrixM hB hA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `normMatrixM hA hB` is diagonal. -/
theorem isDiag_normMatrixM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (normMatrixM hA hB).IsDiag :=
  Matrix.isDiag_diagonal _

/-- Every diagonal entry of `normMatrixM hA hB` is nonpositive. -/
theorem normMatrixM_diag_nonpos {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin 3) :
    normMatrixM hA hB i i ≤ 0 := by
  have ha := orderedEigenvalues_antitone hA
  have hb := orderedEigenvalues_antitone hB
  fin_cases i <;> simp
  · nlinarith [ha (show (1 : Fin 3) ≤ 2 by decide), hb (show (1 : Fin 3) ≤ 2 by decide)]
  · nlinarith [ha (show (0 : Fin 3) ≤ 2 by decide), hb (show (0 : Fin 3) ≤ 2 by decide)]
  · nlinarith [ha (show (0 : Fin 3) ≤ 1 by decide), hb (show (0 : Fin 3) ≤ 1 by decide)]

/-- `normMatrixM hA hB` is negative semidefinite (`vᵀ M(A, B) v ≤ 0`). -/
theorem dotProduct_mulVec_normMatrixM_nonpos {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (normMatrixM hA hB *ᵥ v) ≤ 0 := by
  have hquad : v ⬝ᵥ (normMatrixM hA hB *ᵥ v) = ∑ i : Fin 3, normMatrixM hA hB i i * v i ^ 2 := by
    simp [normMatrixM_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  rw [hquad]
  exact Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (normMatrixM_diag_nonpos hA hB i) (sq_nonneg _)

/-- Strict negativity `M(A, B)_{ii} < 0` when `A` and `B` have distinct eigenvalues
(eqs. 14a–c). -/
theorem normMatrixM_diag_neg_of_strictAnti {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀) (hsB : StrictAnti hB.eigenvalues₀)
    (i : Fin 3) :
    normMatrixM hA hB i i < 0 := by
  have hA' := (strictAnti_orderedEigenvalues_iff hA).mpr hsA
  have hB' := (strictAnti_orderedEigenvalues_iff hB).mpr hsB
  fin_cases i <;> simp
  · nlinarith [hA' (show (1 : Fin 3) < 2 by decide), hB' (show (1 : Fin 3) < 2 by decide)]
  · nlinarith [hA' (show (0 : Fin 3) < 2 by decide), hB' (show (0 : Fin 3) < 2 by decide)]
  · nlinarith [hA' (show (0 : Fin 3) < 1 by decide), hB' (show (0 : Fin 3) < 1 by decide)]

/-- **Lemma 3.2 (quadratic-form identity)**:
`tr(K² Λ_B Λ_A) - tr(K Λ_A K Λ_B) = kᵀ M(A, B) k`. -/
theorem trace_sub_eq_quadForm_normMatrixM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : Fin 3 → ℝ) :
    let Λ_A := Matrix.diagonal (orderedEigenvalues hA)
    let Λ_B := Matrix.diagonal (orderedEigenvalues hB)
    let K := TauCeti.crossProductMatrix ℝ k
    (K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace =
      k ⬝ᵥ (normMatrixM hA hB *ᵥ k) := by
  intro Λ_A Λ_B K
  simp only [K, Λ_A, Λ_B, normMatrixM_def, sq, TauCeti.crossProductMatrix_apply,
    Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
    dotProduct, Matrix.mulVec_diagonal]
  simp
  ring

/-- **Rayleigh quotient bounds for `normMatrixM` (eq. 15)** for unit `k` (`k ⬝ᵥ k = 1`). -/
theorem rayleigh_bounds_normMatrixM {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ normMatrixM hA hB i i) ≤
      k ⬝ᵥ (normMatrixM hA hB *ᵥ k) ∧
    k ⬝ᵥ (normMatrixM hA hB *ᵥ k) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ normMatrixM hA hB i i) := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ normMatrixM hA hB i i)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ normMatrixM hA hB i i)
  have hquad : k ⬝ᵥ (normMatrixM hA hB *ᵥ k) = ∑ i : Fin 3, normMatrixM hA hB i i * k i ^ 2 := by
    simp [normMatrixM_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  have hksq : ∑ i : Fin 3, k i ^ 2 = 1 := by simpa [dotProduct, sq] using hk
  rw [hquad]
  refine ⟨?_, ?_⟩
  · calc m = ∑ i : Fin 3, m * k i ^ 2 := by rw [← Finset.mul_sum, hksq, mul_one]
      _ ≤ ∑ i : Fin 3, normMatrixM hA hB i i * k i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.inf'_le (fun j ↦ normMatrixM hA hB j j) (Finset.mem_univ i)) (sq_nonneg _)
  · calc ∑ i : Fin 3, normMatrixM hA hB i i * k i ^ 2 ≤ ∑ i : Fin 3, M * k i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ normMatrixM hA hB j j) (Finset.mem_univ i)) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hksq, mul_one]

/-- Strict negativity `kᵀ M(A, B) k < 0` for unit `k` and strictly decreasing eigenvalues. -/
theorem quadForm_normMatrixM_neg_of_strictAnti {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    k ⬝ᵥ (normMatrixM hA hB *ᵥ k) < 0 :=
  (rayleigh_bounds_normMatrixM hA hB hk).2.trans_lt
    ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
      normMatrixM_diag_neg_of_strictAnti hA hB hsA hsB i)

/-- **Repaired Lemma 3.1 (eq. 10, normalized `d_R ^ 2` form)** with explicit
`θ`-independent `O(|θ| ^ 3)` error constant depending only on `k` and the ordered spectra of
`A` and `B`. -/
theorem riemannianDistSO3_sq_approx_minAbsDE {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsA : StrictAnti hA.eigenvalues₀)
    (hsB : StrictAnti hB.eigenvalues₀) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ} (hθ : |θ| ≤ 1)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
    (hAspec : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hBspec : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1) :
    let Λ_A := Matrix.diagonal (orderedEigenvalues hA)
    let Λ_B := Matrix.diagonal (orderedEigenvalues hB)
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := (K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace
    c₀ < 0 ∧
      |riemannianDistSO3 QA QB ^ 2 - minAbsDE hA hB / (2 * |c₀|)| ≤
        ((|(K ^ 2 * Λ_B * Λ_A).trace| / 6 + 2 * |(K * Λ_A * K * Λ_B).trace| / 3 +
          |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| +
          |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2) / (2 * |c₀|)) * |θ| ^ 3 := by
  intro Λ_A Λ_B K c₀
  have hc₀_eq : c₀ = k ⬝ᵥ (normMatrixM hA hB *ᵥ k) := trace_sub_eq_quadForm_normMatrixM hA hB k
  have hc₀_neg : c₀ < 0 := hc₀_eq ▸ quadForm_normMatrixM_neg_of_strictAnti hA hB hsA hsB hk
  refine ⟨hc₀_neg, ?_⟩
  let C₀ : ℝ :=
    |(K ^ 2 * Λ_B * Λ_A).trace| / 6 + 2 * |(K * Λ_A * K * Λ_B).trace| / 3 +
      |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| +
      |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2
  have htaylor : |dEPlus hA hB - (-2 * θ ^ 2 * c₀)| ≤ C₀ * |θ| ^ 3 :=
    dEPlus_taylor_two_mul_theta_sq (orderedEigenvalues_antitone hA)
      (orderedEigenvalues_antitone hB) hk QA QB hθ hR hA hB hAspec hBspec
  have hdR : riemannianDistSO3 QA QB ^ 2 = θ ^ 2 := by
    rw [riemannianDistSO3_eq_abs_of_exp_smul_crossProductMatrix hk
      (hθ.trans (by linarith [Real.two_le_pi])) hR, sq_abs]
  have habs_c₀ : |c₀| = -c₀ := abs_of_neg hc₀_neg
  have hden_pos : 0 < 2 * |c₀| := by linarith
  change |riemannianDistSO3 QA QB ^ 2 - minAbsDE hA hB / (2 * |c₀|)| ≤
    (C₀ / (2 * |c₀|)) * |θ| ^ 3
  rw [hdR, minAbsDE_eq_dEPlus]
  have hrew : θ ^ 2 - dEPlus hA hB / (2 * |c₀|) =
      -(dEPlus hA hB - (-2 * θ ^ 2 * c₀)) / (2 * |c₀|) := by
    have hne : c₀ ≠ 0 := hc₀_neg.ne
    rw [habs_c₀]; field_simp; ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hden_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right htaylor hden_pos.le

/-- **Uniform-in-`θ` repaired Lemma 3.1**: for fixed strictly decreasing spectra `dA, dB` and unit
rotation axis `k`, there exists a single `θ`-independent constant `C ≥ 0` bounding the `O(|θ| ^ 3)`
approximation error uniformly over all `QA, QB ∈ SO(3)` and `|θ| ≤ 1` with
`QA * QBᵀ = exp(θ • K)`. -/
theorem riemannianDistSO3_sq_approx_minAbsDE_uniform {dA dB : Fin 3 → ℝ}
    (hdA : StrictAnti dA) (hdB : StrictAnti dB) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := (K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace
    c₀ < 0 ∧
      ∃ C ≥ 0, ∀ (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {θ : ℝ},
        |θ| ≤ 1 →
        QA.1 * QB.1ᵀ = NormedSpace.exp (θ • K) →
        ∀ {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
          A = QA.1ᵀ * Λ_A * QA.1 → B = QB.1ᵀ * Λ_B * QB.1 →
          |riemannianDistSO3 QA QB ^ 2 - minAbsDE hA hB / (2 * |c₀|)| ≤ C * |θ| ^ 3 := by
  intro Λ_A Λ_B K c₀
  let hA₀ := isHermitian_diagonal_real dA
  let hB₀ := isHermitian_diagonal_real dB
  have heigA₀ : orderedEigenvalues hA₀ = dA := orderedEigenvalues_diagonal_of_antitone hdA.antitone
  have heigB₀ : orderedEigenvalues hB₀ = dB := orderedEigenvalues_diagonal_of_antitone hdB.antitone
  have hsA₀ : StrictAnti hA₀.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA₀, heigA₀]; exact hdA
  have hsB₀ : StrictAnti hB₀.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hB₀, heigB₀]; exact hdB
  have hc₀_neg : c₀ < 0 := by
    have htr : c₀ = k ⬝ᵥ (normMatrixM hA₀ hB₀ *ᵥ k) := by
      simpa only [heigA₀, heigB₀] using trace_sub_eq_quadForm_normMatrixM hA₀ hB₀ k
    exact htr ▸ quadForm_normMatrixM_neg_of_strictAnti hA₀ hB₀ hsA₀ hsB₀ hk
  let C₀ : ℝ :=
    |(K ^ 2 * Λ_B * Λ_A).trace| / 6 + 2 * |(K * Λ_A * K * Λ_B).trace| / 3 +
      |(K ^ 2 * Λ_A * K * Λ_B).trace - (K ^ 2 * Λ_B * K * Λ_A).trace| +
      |(K ^ 2 * Λ_A * K ^ 2 * Λ_B).trace| / 2
  refine ⟨hc₀_neg, C₀ / (2 * |c₀|), div_nonneg (by positivity) (by positivity), ?_⟩
  intro QA QB θ hθ hR A B hA hB hAspec hBspec
  have heigA : orderedEigenvalues hA = dA :=
    orderedEigenvalues_eq_of_spectral_antitone hA QA hdA.antitone hAspec
  have heigB : orderedEigenvalues hB = dB :=
    orderedEigenvalues_eq_of_spectral_antitone hB QB hdB.antitone hBspec
  have hsA : StrictAnti hA.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA, heigA]; exact hdA
  have hsB : StrictAnti hB.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hB, heigB]; exact hdB
  have hAspec' : A = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1 := by rwa [heigA]
  have hBspec' : B = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1 := by rwa [heigB]
  have hmain := (riemannianDistSO3_sq_approx_minAbsDE hA hB hsA hsB hk QA QB hθ hR
    hAspec' hBspec').2
  simpa only [heigA, heigB] using hmain

/-- **Asymptotic (`O(θ³)`) form of repaired Lemma 3.1**: for fixed strictly decreasing spectra
`dA, dB`, unit rotation axis `k`, and families `QA θ, QB θ ∈ SO(3)`, `A θ, B θ` parametrized by
`θ : ℝ` with `QA θ * (QB θ)ᵀ = exp(θ • K)` and spectral decompositions near `θ = 0`, we have
`d_R(Q_A, Q_B)^2 - min_± |d_E^±(A, B)| / (2 |c₀|) = O(θ^3)` as `θ → 0` without any explicit
`|θ| ≤ 1` hypothesis. -/
theorem riemannianDistSO3_sq_approx_minAbsDE_isBigO {dA dB : Fin 3 → ℝ}
    (hdA : StrictAnti dA) (hdB : StrictAnti dB) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (QA QB : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ θ, (A θ).IsHermitian) (hB : ∀ θ, (B θ).IsHermitian)
    (hR : Filter.Eventually
      (fun θ ↦ (QA θ).1 * (QB θ).1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k))
      (nhds (0 : ℝ)))
    (hAspec : Filter.Eventually
      (fun θ ↦ A θ = (QA θ).1ᵀ * Matrix.diagonal dA * (QA θ).1) (nhds (0 : ℝ)))
    (hBspec : Filter.Eventually
      (fun θ ↦ B θ = (QB θ).1ᵀ * Matrix.diagonal dB * (QB θ).1) (nhds (0 : ℝ))) :
    let Λ_A := Matrix.diagonal dA
    let Λ_B := Matrix.diagonal dB
    let K := TauCeti.crossProductMatrix ℝ k
    let c₀ := (K ^ 2 * Λ_B * Λ_A).trace - (K * Λ_A * K * Λ_B).trace
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun θ ↦ riemannianDistSO3 (QA θ) (QB θ) ^ 2 - minAbsDE (hA θ) (hB θ) / (2 * |c₀|))
      (fun θ : ℝ ↦ θ ^ 3) := by
  intro Λ_A Λ_B K c₀
  obtain ⟨_, C, _, hC⟩ := riemannianDistSO3_sq_approx_minAbsDE_uniform hdA hdB hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hθ1 : Filter.Eventually (fun θ : ℝ ↦ |θ| ≤ 1) (nhds (0 : ℝ)) :=
    Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun {θ} hθ ↦ by
      rw [Real.dist_eq, sub_zero] at hθ; exact hθ.le⟩
  filter_upwards [hθ1, hR, hAspec, hBspec] with θ hθ hRθ hAθ hBθ
  simpa only [Real.norm_eq_abs, abs_pow] using
    hC (QA θ) (QB θ) hθ hRθ (hA θ) (hB θ) hAθ hBθ

/-- Ordered eigenvalues of `deviatoric3 A`: `λ_i(dev A) = λ_i(A) - tr(A) / 3`. -/
theorem orderedEigenvalues_deviatoric3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (i : Fin 3) :
    orderedEigenvalues (IsHermitian.deviatoric3 hA) i = orderedEigenvalues hA i - A.trace / 3 := by
  let m := A.trace / 3
  let d : Fin 3 → ℝ := fun j ↦ orderedEigenvalues hA j - m
  have hd_anti : Antitone d := fun _ _ hij ↦ sub_le_sub_right (orderedEigenvalues_antitone hA hij) m
  obtain ⟨QA, hQA⟩ := exists_specialOrthogonal_spectral hA
  have hQtQ : QA.1ᵀ * QA.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QA.2.1
  have hspec : deviatoric3 A = QA.1ᵀ * Matrix.diagonal d * QA.1 := by
    have hm1 : m • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        QA.1ᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ m) * QA.1 := by
      have hdm : Matrix.diagonal (fun _ : Fin 3 ↦ m) = m • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [hdm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ]
    have hsub : Matrix.diagonal d =
        Matrix.diagonal (orderedEigenvalues hA) - Matrix.diagonal (fun _ : Fin 3 ↦ m) := by
      ext r c; by_cases hrc : r = c <;> simp [d, hrc]
    rw [deviatoric3_def]
    change A - m • 1 = _
    conv_lhs => rw [hQA, hm1]
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul]
  exact congrFun
    (orderedEigenvalues_eq_of_spectral_antitone (IsHermitian.deviatoric3 hA) QA hd_anti hspec) i

/-- Every eigenvalue gap `λ_i(A) - λ_j(A)` (`i ≤ j`) is bounded by `2 * ‖dev(A)‖_{op}`. -/
theorem orderedEigenvalues_sub_le_two_mul_opNorm_deviatoric3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) {i j : Fin 3} (_hij : i ≤ j) :
    orderedEigenvalues hA i - orderedEigenvalues hA j ≤
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ := by
  let hD := IsHermitian.deviatoric3 hA
  have hbound (r : Fin 3) : |orderedEigenvalues hD r| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ := by
    rw [norm_toEuclideanCLM_eq_symmSpectralRadius hD, orderedEigenvalues_def]
    exact abs_eigenvalues₀_le_symmSpectralRadius hD _
  have hi := (abs_le.mp (hbound i)).2
  have hj := (abs_le.mp (hbound j)).1
  rw [orderedEigenvalues_deviatoric3 hA i] at hi
  rw [orderedEigenvalues_deviatoric3 hA j] at hj
  linarith

/-- **Repaired Remark 3.3**: `-4 * ‖dev(A)‖_{op} * ‖dev(B)‖_{op} ≤ kᵀ M(A, B) k ≤ 0` for unit
`k`. -/
theorem quadForm_normMatrixM_deviatoric_bounds {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    -4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 B)‖ ≤
      k ⬝ᵥ (normMatrixM hA hB *ᵥ k) ∧
    k ⬝ᵥ (normMatrixM hA hB *ᵥ k) ≤ 0 := by
  refine ⟨le_trans ?_ (rayleigh_bounds_normMatrixM hA hB hk).1,
    dotProduct_mulVec_normMatrixM_nonpos hA hB k⟩
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  have hgapA (r s : Fin 3) (hrs : r ≤ s) :=
    And.intro (sub_nonneg.mpr (orderedEigenvalues_antitone hA hrs))
      (orderedEigenvalues_sub_le_two_mul_opNorm_deviatoric3 hA hrs)
  have hgapB (r s : Fin 3) (hrs : r ≤ s) :=
    And.intro (sub_nonneg.mpr (orderedEigenvalues_antitone hB hrs))
      (orderedEigenvalues_sub_le_two_mul_opNorm_deviatoric3 hB hrs)
  fin_cases i
  · obtain ⟨ha0, ha⟩ := hgapA 1 2 (by decide)
    obtain ⟨hb0, hb⟩ := hgapB 1 2 (by decide)
    have hmul := mul_le_mul ha hb hb0 (by positivity)
    simp only [Fin.zero_eta, normMatrixM_apply_zero]; linarith
  · obtain ⟨ha0, ha⟩ := hgapA 0 2 (by decide)
    obtain ⟨hb0, hb⟩ := hgapB 0 2 (by decide)
    have hmul := mul_le_mul ha hb hb0 (by positivity)
    simp only [Fin.mk_one, normMatrixM_apply_one]; linarith
  · obtain ⟨ha0, ha⟩ := hgapA 0 1 (by decide)
    obtain ⟨hb0, hb⟩ := hgapB 0 1 (by decide)
    have hmul := mul_le_mul ha hb hb0 (by positivity)
    simp only [Fin.reduceFinMk, normMatrixM_apply_two]; linarith

/-- **Erratum 2 counterexample (Remark 3.3, missing factor of `4`)**. -/
theorem remark_3_3_erratum_counterexample :
    let d : Fin 3 → ℝ := ![1, 0, -1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    let hA := isHermitian_diagonal_real d
    let k : Fin 3 → ℝ := ![0, 1, 0]
    StrictAnti hA.eigenvalues₀ ∧
      k ⬝ᵥ k = 1 ∧
      deviatoric3 A = A ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ = 1 ∧
      k ⬝ᵥ (normMatrixM hA hA *ᵥ k) = -4 ∧
      k ⬝ᵥ (normMatrixM hA hA *ᵥ k) <
        -‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ := by
  intro d A hA k
  have hd : StrictAnti d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have heig : orderedEigenvalues hA = d := orderedEigenvalues_diagonal_of_antitone hd.antitone
  have hsA : StrictAnti hA.eigenvalues₀ := by
    rw [← strictAnti_orderedEigenvalues_iff hA, heig]; exact hd
  have hk : k ⬝ᵥ k = 1 := by simp [k, dotProduct, Fin.sum_univ_three]
  have hdev : deviatoric3 A = A := by
    have htr : A.trace = 0 := by simp [A, d, Fin.sum_univ_three]
    rw [deviatoric3_def, htr, zero_div, zero_smul, sub_zero]
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deviatoric3 A)‖ = 1 := by
    rw [hdev, norm_toEuclideanCLM_eq_symmSpectralRadius hA, symmSpectralRadius_eq_sup']
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
      (Fin.castOrderIso (Fintype.card_fin 3).symm).toEquiv
    have he (r : Fin 3) : hA.eigenvalues₀ (e r) = d r := by
      have hcast : e r = Fin.cast (Fintype.card_fin 3).symm r := rfl
      rw [hcast, ← orderedEigenvalues_def, heig]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [he i]
      fin_cases i <;> simp [d]
    · have h0 := Finset.le_sup' (fun j ↦ |hA.eigenvalues₀ j|) (Finset.mem_univ (e 0))
      have h0val : |hA.eigenvalues₀ (e 0)| = 1 := by rw [he 0]; simp [d]
      linarith
  have hquad : k ⬝ᵥ (normMatrixM hA hA *ᵥ k) = -4 := by
    simp [normMatrixM_def, heig, d, k, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    norm_num
  exact ⟨hsA, hk, hdev, hop, hquad, by rw [hquad, hop]; norm_num⟩

end Papers.arxiv_2502_13038
