module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotically Equivalent Sequences of Matrices and Gray's Theorem

Formalizes Appendix A-A (`appEqSeq`) of Fahs, Abou Faycal, and Issa (`arXiv:2501.12066v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `matL2Norm`, `matWeakNorm`, `AsympEquiv`, `AsympEquivReal`, and closure laws (`.refl`, `.symm`,
  `.trans`, `.add`, `.smul`, `.sub`, `.conjTranspose`, `.mul`, `.pow`, `.inv`, `.inv_eventually`).
- `not_asymeq_inv_of_weakNorm_bound`: diagonal counterexample showing weak-norm inverse bounds do
  not preserve asymptotic equivalence.
- `tendsto_sub_eigenvalue_avg_zero_of_asympEquiv`, `tendsto_eigenvalue_avg_iff`, and real /
  Hermitian spectral bridges.

## Source correspondence
- `appEqSeq`, `th:asymeq` items 1–3, and `th:contfct` in Appendix A-A (`ISIT_arxiv.tex`
  L1441–1504).

## Formalization notes
- `th:asymeq` item 3 (`ISIT_arxiv.tex` L1472): uniform weak-norm bounds on `(A n)⁻¹` and `(B n)⁻¹`
  do not imply `(A n)⁻¹ ~ (B n)⁻¹` (`not_asymeq_inv_of_weakNorm_bound`); repaired via uniform strong
  `ℓ²` operator-norm bounds (`AsympEquiv.inv`, `AsympEquiv.inv_eventually`).
-/

public section
noncomputable section
open scoped Filter Topology Matrix Polynomial
namespace Papers.arxiv_2501_12066

/-! ### 1. Strong `ℓ²` Operator Norm and Weak Matrix Norm -/
section MatrixNorms

/-- Strong `ℓ²` operator norm on `n × n` complex matrices, extracted from
`Matrix.instL2OpNormedAddCommGroup` to avoid norm instance conflicts. -/
@[expose] noncomputable def matL2Norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  @Norm.norm (Matrix (Fin n) (Fin n) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A
/-- Definitional unfolding of `matL2Norm`. -/
theorem matL2Norm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : matL2Norm A =
    @Norm.norm (Matrix (Fin n) (Fin n) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

section L2Helper
open scoped Matrix.Norms.L2Operator
@[simp] theorem matL2Norm_zero {n : ℕ} : matL2Norm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := norm_zero
/-- Nonnegativity of `matL2Norm`. -/
theorem matL2Norm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matL2Norm A := norm_nonneg A
@[simp] theorem matL2Norm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm (-A) = matL2Norm A := norm_neg A
/-- Triangle inequality for `matL2Norm` of a sum. -/
theorem matL2Norm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm (A + B) ≤ matL2Norm A + matL2Norm B := norm_add_le A B
/-- Triangle inequality for `matL2Norm` of a difference. -/
theorem matL2Norm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm (A - B) ≤ matL2Norm A + matL2Norm B := norm_sub_le A B
/-- Scalar homogeneity of `matL2Norm`. -/
theorem matL2Norm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm (c • A) = ‖c‖ * matL2Norm A := norm_smul c A
/-- Submultiplicativity of `matL2Norm`. -/
theorem matL2Norm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm (A * B) ≤ matL2Norm A * matL2Norm B := Matrix.l2_opNorm_mul A B
/-- Upper bound `matL2Norm 1 ≤ 1` for every dimension `n`. -/
theorem matL2Norm_one_le {n : ℕ} : matL2Norm (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 :=
  Matrix.l2_opNorm_one_le
/-- Exact identity `matL2Norm 1 = 1` when `0 < n`. -/
theorem matL2Norm_one {n : ℕ} (hn : 0 < n) : matL2Norm (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact Matrix.l2_opNorm_one
@[simp] theorem matL2Norm_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matL2Norm Aᴴ = matL2Norm A := Matrix.l2_opNorm_conjTranspose A
/-- Strong `ℓ²` operator norm of a diagonal matrix equals the sup-norm of its diagonal. -/
theorem matL2Norm_diagonal {n : ℕ} (v : Fin n → ℂ) :
    matL2Norm (Matrix.diagonal v) = ‖v‖ := Matrix.l2_opNorm_diagonal v
/-- Each entry norm is bounded above by `matL2Norm`. -/
theorem matL2Norm_apply_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ matL2Norm A := Matrix.norm_apply_le_l2_opNorm A i j

private lemma norm_sq_symm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : Fin n → 𝕜) :
    ‖(EuclideanSpace.equiv (Fin n) 𝕜).symm v‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma norm_toEuclideanCLM_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A x‖ =
      ‖(EuclideanSpace.equiv (Fin n) 𝕜).symm (A *ᵥ x)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, norm_sq_symm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.ofLp_toEuclideanCLM]

/-- Bound `matL2Norm A ≤ K` from the Euclidean vector-action bound `‖A *ᵥ x‖₂ ≤ K * ‖x‖₂`. -/
theorem matL2Norm_le_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : EuclideanSpace ℂ (Fin n),
      ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ x)‖ ≤ K * ‖x‖) : matL2Norm A ≤ K := by
  rw [matL2Norm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ hK fun x ↦ by rw [norm_toEuclideanCLM_eq]; exact h x

/-- Complexification preserves the `ℓ²` operator norm of a real square matrix. -/
theorem matL2Norm_ofReal_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm (A.map Complex.ofReal) =
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  set nrmR : ℝ := @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A
  refine le_antisymm ?_ ?_
  · refine matL2Norm_le_of_mulVec _ (norm_nonneg A) fun z ↦
      le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg z))
    let xr : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i).re
    let xi : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i).im
    have hzr : ‖xr‖ ^ 2 + ‖xi‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [xr, xi, sq]
    calc ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((A.map Complex.ofReal) *ᵥ z)‖ ^ 2
        = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ xr)‖ ^ 2 +
            ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ xi)‖ ^ 2 := by
          rw [norm_sq_symm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            show ((A.map Complex.ofReal *ᵥ z) i).re = (A *ᵥ xr) i by
              simp [Matrix.mulVec, dotProduct, Complex.re_sum, xr],
            show ((A.map Complex.ofReal *ᵥ z) i).im = (A *ᵥ xi) i by
              simp [Matrix.mulVec, dotProduct, Complex.im_sum, xi]]; simp [sq]
      _ ≤ (nrmR * ‖xr‖) ^ 2 + (nrmR * ‖xi‖) ^ 2 := add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xr) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xi) 2)
      _ = (nrmR * ‖z‖) ^ 2 := by linear_combination nrmR ^ 2 * hzr
  · rw [show nrmR = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ from
      (Matrix.l2_opNorm_toEuclideanCLM A).symm]
    refine ContinuousLinearMap.opNorm_le_bound _ (matL2Norm_nonneg _) fun x ↦ ?_
    let zc : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm fun i ↦ (x i : ℂ)
    have hzc : ‖zc‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_symm, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.norm_real, sq_abs]
    have hmul : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ =
        ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((A.map Complex.ofReal) *ᵥ zc)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_toEuclideanCLM_eq, norm_sq_symm, norm_sq_symm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show ((A.map Complex.ofReal) *ᵥ zc) i = ((A *ᵥ x) i : ℂ) by
            simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, zc], Complex.norm_real]
    rw [hmul, ← hzc, matL2Norm_def]; exact Matrix.l2_opNorm_mulVec _ zc
end L2Helper

/-- Weak norm `‖A‖ = √(n⁻¹ * ∑ i, ∑ j, ‖A i j‖ ^ 2)` of an `n × n` complex matrix. -/
@[expose] noncomputable def matWeakNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2)
/-- Definitional unfolding of `matWeakNorm`. -/
theorem matWeakNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm A = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) := rfl
private lemma matWeakNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm A ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [matWeakNorm_def, Real.sq_sqrt]; positivity

section WeakHelper
open scoped Matrix.Norms.Frobenius
/-- Weak norm expressed via the Frobenius norm scaled by `√(n⁻¹)`. -/
theorem matWeakNorm_eq_inv_sqrt_mul_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm A = Real.sqrt (n : ℝ)⁻¹ *
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  rw [matWeakNorm_def, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp_rw [Real.rpow_two]
/-- Nonnegativity of `matWeakNorm`. -/
theorem matWeakNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matWeakNorm A :=
  Real.sqrt_nonneg _
@[simp] theorem matWeakNorm_zero {n : ℕ} :
    matWeakNorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [matWeakNorm_def]
@[simp] theorem matWeakNorm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (-A) = matWeakNorm A := by simp [matWeakNorm_def]
/-- Scalar homogeneity of `matWeakNorm`. -/
theorem matWeakNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (c • A) = ‖c‖ * matWeakNorm A := by
  rw [matWeakNorm_eq_inv_sqrt_mul_frobenius, matWeakNorm_eq_inv_sqrt_mul_frobenius,
    norm_smul c A]; ring
/-- Triangle inequality for `matWeakNorm` of a sum. -/
theorem matWeakNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (A + B) ≤ matWeakNorm A + matWeakNorm B := by
  simp_rw [matWeakNorm_eq_inv_sqrt_mul_frobenius, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le A B) (Real.sqrt_nonneg _)
/-- Triangle inequality for `matWeakNorm` of a difference. -/
theorem matWeakNorm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (A - B) ≤ matWeakNorm A + matWeakNorm B := by
  rw [sub_eq_add_neg]; simpa only [matWeakNorm_neg] using matWeakNorm_add_le A (-B)
@[simp] theorem matWeakNorm_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm Aᴴ = matWeakNorm A := by
  simp only [matWeakNorm_def]; congr 2; rw [Finset.sum_comm]; simp [Matrix.conjTranspose_apply]
@[simp] theorem matWeakNorm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm Aᵀ = matWeakNorm A := by
  simp only [matWeakNorm_def]; congr 2; rw [Finset.sum_comm]; rfl
/-- Weak norm of a diagonal matrix. -/
theorem matWeakNorm_diagonal {n : ℕ} (v : Fin n → ℂ) :
    matWeakNorm (Matrix.diagonal v) = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2) := by
  rw [matWeakNorm_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Matrix.diagonal_apply_ne _ h.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
/-- Weak norm of the complexification of a real matrix. -/
theorem matWeakNorm_ofReal_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matWeakNorm (A.map Complex.ofReal) =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [matWeakNorm_def]; congr 2; simp [Complex.norm_real, sq_abs]
/-- Weak norm is bounded above by strong `ℓ²` operator norm. -/
theorem matWeakNorm_le_matL2Norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm A ≤ matL2Norm A := by
  by_cases hn : n = 0
  · subst hn; simp [matWeakNorm_def, matL2Norm_nonneg A]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfrob := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A
    simp only [Fintype.card_fin] at hfrob; rw [← matL2Norm_def] at hfrob
    rw [matWeakNorm_eq_inv_sqrt_mul_frobenius]
    refine (mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ hpos.ne',
      Real.sqrt_one, one_mul]
end WeakHelper

section WeakMulAndTrace
open scoped Matrix.Norms.L2Operator
/-- Left operator-norm submultiplicativity for `matWeakNorm`: `‖A * B‖_w ≤ ‖A‖₂ * ‖B‖_w`. -/
theorem matWeakNorm_mul_le_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (A * B) ≤ matL2Norm A * matWeakNorm B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (matL2Norm_nonneg A) (matWeakNorm_nonneg B))
  rw [matWeakNorm_sq, mul_pow, matWeakNorm_sq, matL2Norm_def, Finset.sum_comm]
  have hcol (j : Fin n) :
      ∑ i : Fin n, ‖(A * B) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ k : Fin n, ‖B k j‖ ^ 2 := by
    let b : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm fun k ↦ B k j
    rw [show ∑ i : Fin n, ‖(A * B) i j‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ b)‖ ^ 2 by
          rw [norm_sq_symm]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, b],
      show ∑ k : Fin n, ‖B k j‖ ^ 2 = ‖b‖ ^ 2 by rw [norm_sq_symm], ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec b) 2
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcol j) (by positivity)).trans_eq
    ?_
  rw [← Finset.mul_sum, Finset.sum_comm]; ring

/-- Right operator-norm submultiplicativity for `matWeakNorm`: `‖A * B‖_w ≤ ‖A‖_w * ‖B‖₂`. -/
theorem matWeakNorm_mul_le_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matWeakNorm (A * B) ≤ matWeakNorm A * matL2Norm B := by
  rw [← matWeakNorm_conjTranspose (A * B), Matrix.conjTranspose_mul]
  simpa [mul_comm] using matWeakNorm_mul_le_left Bᴴ Aᴴ

/-- Normalized trace bound `‖n⁻¹ tr(A)‖ ≤ matWeakNorm A`. -/
theorem norm_trace_div_le_matWeakNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖((n : ℂ)⁻¹ * A.trace)‖ ≤ matWeakNorm A := by
  by_cases hn : n = 0
  · subst hn; simp [matWeakNorm_def]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine le_of_sq_le_sq ?_ (matWeakNorm_nonneg A); rw [matWeakNorm_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖A i i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have h1 : ‖((n : ℂ)⁻¹ * A.trace)‖ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖A i i‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr; simpa only [Matrix.trace, Matrix.diag_apply] using norm_sum_le Finset.univ _
    have h2 : ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖A i i‖) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖A i i‖ ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
        (by field_simp [hpos.ne'])
    refine (h1.trans h2).trans ?_
    gcongr; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A _ j‖) (Finset.mem_univ _)
end WeakMulAndTrace
end MatrixNorms

/-! ### 2. Asymptotic Equivalence and Closure Properties -/
section AsympEquivSection

/-- Two sequences of `n × n` complex matrices are asymptotically equivalent (`A ~ B`) if both
are uniformly bounded in strong `ℓ²` operator norm and `matWeakNorm (A n - B n) → 0`. -/
@[expose] def AsympEquiv (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∃ K, ∀ n, matL2Norm (A n) ≤ K) ∧ (∃ K, ∀ n, matL2Norm (B n) ≤ K) ∧
  Filter.Tendsto (fun n ↦ matWeakNorm (A n - B n)) Filter.atTop (𝓝 0)
/-- Definitional unfolding of `AsympEquiv`. -/
theorem AsympEquiv_def (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) : AsympEquiv A B =
    ((∃ K, ∀ n, matL2Norm (A n) ≤ K) ∧ (∃ K, ∀ n, matL2Norm (B n) ≤ K) ∧
      Filter.Tendsto (fun n ↦ matWeakNorm (A n - B n)) Filter.atTop (𝓝 0)) := rfl
theorem AsympEquiv_iff (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) : AsympEquiv A B ↔
    (∃ K, ∀ n, matL2Norm (A n) ≤ K) ∧ (∃ K, ∀ n, matL2Norm (B n) ≤ K) ∧
      Filter.Tendsto (fun n ↦ matWeakNorm (A n - B n)) Filter.atTop (𝓝 0) := Iff.rfl

/-- Real-matrix asymptotic equivalence via embedding `ℝ → ℂ`. -/
@[expose] def AsympEquivReal (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AsympEquiv (fun n ↦ (A n).map Complex.ofReal) (fun n ↦ (B n).map Complex.ofReal)
/-- Definitional unfolding of `AsympEquivReal`. -/
theorem AsympEquivReal_def (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : AsympEquivReal A B =
    AsympEquiv (fun n ↦ (A n).map Complex.ofReal) (fun n ↦ (B n).map Complex.ofReal) := rfl
theorem AsympEquivReal_iff (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : AsympEquivReal A B ↔
    (∃ K, ∀ n, @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A n) ≤ K) ∧
    (∃ K, ∀ n, @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (B n) ≤ K) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
      (A n i j - B n i j) ^ 2)) Filter.atTop (𝓝 0) := by
  rw [AsympEquivReal_def, AsympEquiv_iff]
  simp_rw [matL2Norm_ofReal_map, show ∀ n, (A n).map Complex.ofReal -
    (B n).map Complex.ofReal = (A n - B n).map Complex.ofReal from fun n ↦ by ext i j; simp,
    matWeakNorm_ofReal_map]; rfl

private lemma exists_forall_le_of_eventually {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∃ K, ∀ᶠ n in Filter.atTop, f n ≤ K) : ∃ K, ∀ n, f n ≤ K := by
  obtain ⟨K, hK⟩ := hf; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK
  refine ⟨max K 0 + ∑ m ∈ Finset.range N, f m, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_add_of_le_of_nonneg (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ hf0 _))
  · exact (Finset.single_le_sum (fun m _ ↦ hf0 m) (Finset.mem_range.mpr
      (Nat.lt_of_not_ge hn))).trans (le_add_of_nonneg_of_le (le_max_right _ _) le_rfl)

/-- Establish `AsympEquiv A B` from eventual `ℓ²` operator-norm bounds and weak-norm decay. -/
theorem AsympEquiv.of_eventually_l2_bound {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hA : ∃ K, ∀ᶠ n in Filter.atTop, matL2Norm (A n) ≤ K)
    (hB : ∃ K, ∀ᶠ n in Filter.atTop, matL2Norm (B n) ≤ K)
    (htend : Filter.Tendsto (fun n ↦ matWeakNorm (A n - B n)) Filter.atTop (𝓝 0)) :
    AsympEquiv A B :=
  ⟨exists_forall_le_of_eventually (fun n ↦ matL2Norm_nonneg (A n)) hA,
   exists_forall_le_of_eventually (fun n ↦ matL2Norm_nonneg (B n)) hB, htend⟩
/-- Reflexivity of `AsympEquiv` on uniformly `ℓ²`-bounded sequences. -/
theorem AsympEquiv.refl {A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hA : ∃ K, ∀ n, matL2Norm (A n) ≤ K) : AsympEquiv A A :=
  ⟨hA, hA, by simp only [sub_self, matWeakNorm_zero]; exact tendsto_const_nhds⟩
/-- Symmetry of `AsympEquiv`. -/
theorem AsympEquiv.symm {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (h : AsympEquiv A B) : AsympEquiv B A :=
  ⟨h.2.1, h.1, by simpa only [← neg_sub (A _), matWeakNorm_neg] using h.2.2⟩
/-- Transitivity of `AsympEquiv` (`th:asymeq` item 1). -/
theorem AsympEquiv.trans {A B C : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) (hBC : AsympEquiv B C) : AsympEquiv A C :=
  ⟨hAB.1, hBC.2.1, squeeze_zero (fun _ ↦ matWeakNorm_nonneg _)
    (fun n ↦ by simpa only [sub_add_sub_cancel] using matWeakNorm_add_le (A n - B n) (B n - C n))
    (by simpa only [add_zero] using hAB.2.2.add hBC.2.2)⟩
/-- Closure of `AsympEquiv` under pointwise addition. -/
theorem AsympEquiv.add {A B C D : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) (hCD : AsympEquiv C D) :
    AsympEquiv (fun n ↦ A n + C n) (fun n ↦ B n + D n) := by
  rcases hAB with ⟨⟨KA, hKA⟩, ⟨KB, hKB⟩, htAB⟩; rcases hCD with ⟨⟨KC, hKC⟩, ⟨KD, hKD⟩, htCD⟩
  refine ⟨⟨KA + KC, fun n ↦ (matL2Norm_add_le _ _).trans (add_le_add (hKA n) (hKC n))⟩,
    ⟨KB + KD, fun n ↦ (matL2Norm_add_le _ _).trans (add_le_add (hKB n) (hKD n))⟩,
    squeeze_zero (fun _ ↦ matWeakNorm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using htAB.add htCD)⟩
  rw [show A n + C n - (B n + D n) = (A n - B n) + (C n - D n) by abel]
  exact matWeakNorm_add_le _ _
/-- Closure of `AsympEquiv` under complex scalar multiplication. -/
theorem AsympEquiv.smul {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (c : ℂ)
    (hAB : AsympEquiv A B) : AsympEquiv (fun n ↦ c • A n) (fun n ↦ c • B n) := by
  rcases hAB with ⟨⟨KA, hKA⟩, ⟨KB, hKB⟩, htAB⟩
  refine ⟨⟨‖c‖ * max KA 0, fun n ↦ (matL2Norm_smul c (A n)).le.trans
      (mul_le_mul_of_nonneg_left ((hKA n).trans (le_max_left _ _)) (norm_nonneg c))⟩,
    ⟨‖c‖ * max KB 0, fun n ↦ (matL2Norm_smul c (B n)).le.trans
      (mul_le_mul_of_nonneg_left ((hKB n).trans (le_max_left _ _)) (norm_nonneg c))⟩,
    by simp_rw [← smul_sub, matWeakNorm_smul]; simpa only [mul_zero] using htAB.const_mul ‖c‖⟩
/-- Closure of `AsympEquiv` under pointwise subtraction. -/
theorem AsympEquiv.sub {A B C D : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) (hCD : AsympEquiv C D) :
    AsympEquiv (fun n ↦ A n - C n) (fun n ↦ B n - D n) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hAB.add (hCD.smul (-1))
/-- Closure of `AsympEquiv` under conjugate transpose. -/
theorem AsympEquiv.conjTranspose {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) : AsympEquiv (fun n ↦ (A n)ᴴ) (fun n ↦ (B n)ᴴ) := by
  rcases hAB with ⟨⟨KA, hKA⟩, ⟨KB, hKB⟩, htAB⟩
  exact ⟨⟨KA, fun n ↦ by simpa only [matL2Norm_conjTranspose] using hKA n⟩,
    ⟨KB, fun n ↦ by simpa only [matL2Norm_conjTranspose] using hKB n⟩,
    by simpa only [← Matrix.conjTranspose_sub, matWeakNorm_conjTranspose] using htAB⟩
/-- Closure of `AsympEquiv` under matrix multiplication (`th:asymeq` item 2). -/
theorem AsympEquiv.mul {A B C D : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) (hCD : AsympEquiv C D) :
    AsympEquiv (fun n ↦ A n * C n) (fun n ↦ B n * D n) := by
  rcases hAB with ⟨⟨KA, hKA⟩, ⟨KB, hKB⟩, htAB⟩; rcases hCD with ⟨⟨KC, hKC⟩, ⟨KD, hKD⟩, htCD⟩
  let KA' := max KA 0; let KB' := max KB 0; let KC' := max KC 0; let KD' := max KD 0
  refine ⟨⟨KA' * KC', fun n ↦ (matL2Norm_mul_le _ _).trans (mul_le_mul ((hKA n).trans
      (le_max_left _ _)) ((hKC n).trans (le_max_left _ _)) (matL2Norm_nonneg _)
      (le_max_right _ _))⟩,
    ⟨KB' * KD', fun n ↦ (matL2Norm_mul_le _ _).trans (mul_le_mul ((hKB n).trans
      (le_max_left _ _)) ((hKD n).trans (le_max_left _ _)) (matL2Norm_nonneg _)
      (le_max_right _ _))⟩,
    squeeze_zero (fun _ ↦ matWeakNorm_nonneg _) (fun n ↦ ?_) (by simpa only
      [mul_zero, zero_mul, add_zero] using (htAB.mul_const KC').add (htCD.const_mul KB'))⟩
  rw [show A n * C n - B n * D n = (A n - B n) * C n + B n * (C n - D n) by
    rw [sub_mul, mul_sub]; abel]
  exact (matWeakNorm_add_le _ _).trans (add_le_add ((matWeakNorm_mul_le_right _ _).trans
    (mul_le_mul_of_nonneg_left ((hKC n).trans (le_max_left _ _)) (matWeakNorm_nonneg _)))
    ((matWeakNorm_mul_le_left _ _).trans (mul_le_mul_of_nonneg_right
      ((hKB n).trans (le_max_left _ _)) (matWeakNorm_nonneg _))))
/-- Closure of `AsympEquiv` under matrix powers `A n ^ p`. -/
theorem AsympEquiv.pow {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) : ∀ p : ℕ, AsympEquiv (fun n ↦ A n ^ p) (fun n ↦ B n ^ p)
  | 0 => ⟨⟨1, fun _ ↦ matL2Norm_one_le⟩, ⟨1, fun _ ↦ matL2Norm_one_le⟩, by
      simp only [pow_zero, sub_self, matWeakNorm_zero]; exact tendsto_const_nhds⟩
  | p + 1 => by simpa only [pow_succ] using (hAB.pow p).mul hAB

/-- Repaired inversion closure (`th:asymeq` item 3, eventual form): uniform `ℓ²` operator-norm
bounds on `(A n)⁻¹` and `(B n)⁻¹` preserve asymptotic equivalence. -/
theorem AsympEquiv.inv_eventually {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B)
    (hA_unit : ∀ᶠ n in Filter.atTop, IsUnit (A n)) (hB_unit : ∀ᶠ n in Filter.atTop, IsUnit (B n))
    (hA_inv : ∃ K, ∀ᶠ n in Filter.atTop, matL2Norm (A n)⁻¹ ≤ K)
    (hB_inv : ∃ K, ∀ᶠ n in Filter.atTop, matL2Norm (B n)⁻¹ ≤ K) :
    AsympEquiv (fun n ↦ (A n)⁻¹) (fun n ↦ (B n)⁻¹) := by
  obtain ⟨KA, hKA⟩ := hA_inv; obtain ⟨KB, hKB⟩ := hB_inv
  let KA' := max KA 0; let KB' := max KB 0
  have htBA : Filter.Tendsto (fun n ↦ KA' * matWeakNorm (B n - A n) * KB')
      Filter.atTop (𝓝 0) := by
    simpa only [← neg_sub (A _), matWeakNorm_neg, mul_zero, zero_mul] using
      (hAB.2.2.const_mul KA').mul_const KB'
  refine AsympEquiv.of_eventually_l2_bound ⟨KA', hKA.mono fun _ hn ↦ hn.trans (le_max_left _ _)⟩
    ⟨KB', hKB.mono fun _ hn ↦ hn.trans (le_max_left _ _)⟩
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htBA
      (Filter.Eventually.of_forall fun _ ↦ matWeakNorm_nonneg _) ?_)
  filter_upwards [hA_unit, hB_unit, hKA, hKB] with n huA huB hnA hnB
  rw [show (A n)⁻¹ - (B n)⁻¹ = (A n)⁻¹ * (B n - A n) * (B n)⁻¹ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huB), Matrix.mul_one,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huA), Matrix.one_mul]]
  exact (matWeakNorm_mul_le_right _ _).trans (mul_le_mul ((matWeakNorm_mul_le_left _ _).trans
    (mul_le_mul_of_nonneg_right (hnA.trans (le_max_left _ _)) (matWeakNorm_nonneg _)))
    (hnB.trans (le_max_left _ _)) (matL2Norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (matWeakNorm_nonneg _)))
/-- Repaired inversion closure (`th:asymeq` item 3) under uniform `ℓ²` operator-norm bounds on
`(A n)⁻¹` and `(B n)⁻¹`. -/
theorem AsympEquiv.inv {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B)
    (hA_unit : ∀ n, IsUnit (A n)) (hB_unit : ∀ n, IsUnit (B n))
    (hA_inv : ∃ K, ∀ n, matL2Norm (A n)⁻¹ ≤ K) (hB_inv : ∃ K, ∀ n, matL2Norm (B n)⁻¹ ≤ K) :
    AsympEquiv (fun n ↦ (A n)⁻¹) (fun n ↦ (B n)⁻¹) :=
  hAB.inv_eventually (.of_forall hA_unit) (.of_forall hB_unit)
    ⟨hA_inv.choose, .of_forall hA_inv.choose_spec⟩ ⟨hB_inv.choose, .of_forall hB_inv.choose_spec⟩

/-- Reflexivity of `AsympEquivReal` on uniformly `ℓ²`-bounded real matrix sequences. -/
theorem AsympEquivReal.refl {A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hA : ∃ K, ∀ n, @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A n) ≤ K) :
    AsympEquivReal A A :=
  AsympEquiv.refl ⟨hA.choose, fun n ↦ by rw [matL2Norm_ofReal_map]; exact hA.choose_spec n⟩
/-- Symmetry of `AsympEquivReal`. -/
theorem AsympEquivReal.symm {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (h : AsympEquivReal A B) : AsympEquivReal B A := AsympEquiv.symm h
/-- Transitivity of `AsympEquivReal`. -/
theorem AsympEquivReal.trans {A B C : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hAB : AsympEquivReal A B) (hBC : AsympEquivReal B C) : AsympEquivReal A C :=
  AsympEquiv.trans hAB hBC
/-- Closure of `AsympEquivReal` under real matrix multiplication. -/
theorem AsympEquivReal.mul {A B C D : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hAB : AsympEquivReal A B) (hCD : AsympEquivReal C D) :
    AsympEquivReal (fun n ↦ A n * C n) (fun n ↦ B n * D n) := by
  have hmul (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  simpa only [AsympEquivReal_def, hmul] using AsympEquiv.mul hAB hCD
/-- Closure of `AsympEquivReal` under matrix powers `A n ^ p`. -/
theorem AsympEquivReal.pow {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hAB : AsympEquivReal A B) : ∀ p : ℕ, AsympEquivReal (fun n ↦ A n ^ p) (fun n ↦ B n ^ p)
  | 0 => by simpa only [pow_zero] using AsympEquivReal.refl ⟨1, fun _ ↦ by
      open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le⟩
  | p + 1 => by simpa only [pow_succ] using (hAB.pow p).mul hAB

private lemma isUnit_ofReal_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit (A.map Complex.ofReal) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  rw [show (A.map Complex.ofReal).det = (A.det : ℂ) from
    (RingHom.map_det Complex.ofRealHom A).symm]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).map Complex.ofRealHom
private lemma ofReal_map_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (A⁻¹).map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  change (A⁻¹).map Complex.ofRealHom * A.map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

/-- Eventual inversion closure for `AsympEquivReal` under uniform `ℓ²` operator-norm bounds on
`(A n)⁻¹` and `(B n)⁻¹`. -/
theorem AsympEquivReal.inv_eventually {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hAB : AsympEquivReal A B)
    (hA_unit : ∀ᶠ n in Filter.atTop, IsUnit (A n)) (hB_unit : ∀ᶠ n in Filter.atTop, IsUnit (B n))
    (hA_inv : ∃ K, ∀ᶠ n in Filter.atTop,
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A n)⁻¹ ≤ K)
    (hB_inv : ∃ K, ∀ᶠ n in Filter.atTop,
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (B n)⁻¹ ≤ K) :
    AsympEquivReal (fun n ↦ (A n)⁻¹) (fun n ↦ (B n)⁻¹) := by
  obtain ⟨KA, hKA⟩ := hA_inv; obtain ⟨KB, hKB⟩ := hB_inv
  have hinv := AsympEquiv.inv_eventually (A := fun n ↦ (A n).map Complex.ofReal)
    (B := fun n ↦ (B n).map Complex.ofReal) hAB
    (hA_unit.mono fun _ ↦ isUnit_ofReal_map) (hB_unit.mono fun _ ↦ isUnit_ofReal_map)
    ⟨KA, hA_unit.and hKA |>.mono fun _ ⟨hu, hn⟩ ↦ by
      rw [← ofReal_map_inv hu, matL2Norm_ofReal_map]; exact hn⟩
    ⟨KB, hB_unit.and hKB |>.mono fun _ ⟨hu, hn⟩ ↦ by
      rw [← ofReal_map_inv hu, matL2Norm_ofReal_map]; exact hn⟩
  exact AsympEquiv.of_eventually_l2_bound
    ⟨KA, hKA.mono fun _ hn ↦ by rwa [matL2Norm_ofReal_map]⟩
    ⟨KB, hKB.mono fun _ hn ↦ by rwa [matL2Norm_ofReal_map]⟩
    (hinv.2.2.congr' ((hA_unit.and hB_unit).mono fun _ ⟨hA, hB⟩ ↦ by
      dsimp only; rw [ofReal_map_inv hA, ofReal_map_inv hB]))
/-- Inversion closure for `AsympEquivReal` under uniform `ℓ²` operator-norm bounds on `(A n)⁻¹`
and `(B n)⁻¹`. -/
theorem AsympEquivReal.inv {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hAB : AsympEquivReal A B)
    (hA_unit : ∀ n, IsUnit (A n)) (hB_unit : ∀ n, IsUnit (B n))
    (hA_inv : ∃ K, ∀ n, @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A n)⁻¹ ≤ K)
    (hB_inv : ∃ K, ∀ n, @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (B n)⁻¹ ≤ K) :
    AsympEquivReal (fun n ↦ (A n)⁻¹) (fun n ↦ (B n)⁻¹) :=
  hAB.inv_eventually (.of_forall hA_unit) (.of_forall hB_unit)
    ⟨hA_inv.choose, .of_forall hA_inv.choose_spec⟩ ⟨hB_inv.choose, .of_forall hB_inv.choose_spec⟩

/-! #### Formalization Note (`th:asymeq` item 3): Weak-Norm Boundedness Does Not Imply `A⁻¹ ~
B⁻¹` -/
private lemma matWeakNorm_diag_ite {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    matWeakNorm (Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then x else y) =
      Real.sqrt ((n : ℝ)⁻¹ * (‖x‖ ^ 2 + ((n : ℝ) - 1) * ‖y‖ ^ 2)) := by
  rw [matWeakNorm_diagonal]; congr 2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) (Finset.mem_erase.mp hi).1],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

/-- Disproof of the literal weak-norm inverse criterion in Appendix A-A (`th:asymeq` item 3):
`A n = diag(n^{-1/2}, 1, …, 1)` and `B n = diag(2⁻¹ n^{-1/2}, 1, …, 1)` satisfy `A ~ B`,
`IsUnit`, and uniform weak-norm bounds `matWeakNorm (A n)⁻¹ ≤ 3` and `matWeakNorm (B n)⁻¹ ≤ 3`,
yet `matWeakNorm ((A n)⁻¹ - (B n)⁻¹) = 1` for all `n ≥ 1`. -/
theorem not_asymeq_inv_of_weakNorm_bound :
    ∃ (A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ) (K : ℝ),
      AsympEquiv A B ∧ (∀ n, IsUnit (A n) ∧ IsUnit (B n)) ∧
      (∀ n, matWeakNorm (A n)⁻¹ ≤ K ∧ matWeakNorm (B n)⁻¹ ≤ K) ∧
      ¬ AsympEquiv (fun n ↦ (A n)⁻¹) (fun n ↦ (B n)⁻¹) := by
  let d : ℂ → ∀ n, Fin n → ℂ := fun c n i ↦ if i.1 = 0 then c * (Real.sqrt n : ℂ)⁻¹ else 1
  let D : ℂ → ∀ n, Matrix (Fin n) (Fin n) ℂ := fun c n ↦ Matrix.diagonal (d c n)
  have hsne {n : ℕ} (hn : 0 < n) : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hD_l2 {c : ℂ} (hc : ‖c‖ ≤ 1) : ∃ K, ∀ n, matL2Norm (D c n) ≤ K := ⟨1, fun n ↦ by
    dsimp only [D]; rw [matL2Norm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hi : i.1 = 0
    · simp only [d, hi, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (by positivity) hc).trans
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast i.pos)))
    · simp [d, hi]⟩
  have hD_unit {c : ℂ} (hc : c ≠ 0) (n : ℕ) : IsUnit (D c n) := by
    dsimp only [D]; rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases hi : i.1 = 0 <;> simp [d, hi, hc, hsne i.pos])
  have hD_inv {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) : (D c n)⁻¹ =
      Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then c⁻¹ * (Real.sqrt n : ℂ) else 1 :=
    Matrix.inv_eq_left_inv <| by
      dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp only [d, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> [field_simp [hc, hsne hn]; exact one_mul 1]
      · simp [hij]
  have hD_weak {c : ℂ} (hc : c ≠ 0) (hc_le : ‖c⁻¹‖ ≤ 2) (n : ℕ) : matWeakNorm (D c n)⁻¹ ≤ 3 := by
    by_cases hn : n = 0
    · subst hn; simp [D, matWeakNorm_def]
    · have hpos_n := Nat.pos_of_ne_zero hn; have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hpos_n
      rw [hD_inv hc hpos_n, matWeakNorm_diag_ite hpos_n]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), norm_one, one_pow, mul_one]
      have hsq : ‖c⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg c⁻¹]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, (inv_mul_le_iff₀ hpos).mpr (by nlinarith)⟩
  have htend_diff : Filter.Tendsto (fun n ↦ matWeakNorm (D 1 n - D (2 : ℂ)⁻¹ n))
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ matWeakNorm_nonneg _) (fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [matWeakNorm_def]
      · have hsub : D 1 n - D (2 : ℂ)⁻¹ n = Matrix.diagonal fun i : Fin n ↦
            if i.1 = 0 then (2 : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ else 0 := by
          ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [D, d, *]; split_ifs <;> ring
        rw [hsub, matWeakNorm_diag_ite (Nat.pos_of_ne_zero hn)]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [show (n : ℝ)⁻¹ * (((2 : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹) = (2⁻¹ * (n : ℝ)⁻¹) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        exact mul_le_of_le_one_left (by positivity) (by norm_num))
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine ⟨D 1, D (2 : ℂ)⁻¹, 3, ⟨hD_l2 (by norm_num), hD_l2 (by norm_num), htend_diff⟩,
    fun n ↦ ⟨hD_unit one_ne_zero n, hD_unit (by norm_num) n⟩,
    fun n ↦ ⟨hD_weak one_ne_zero (by norm_num) n, hD_weak (by norm_num) (by norm_num) n⟩,
    fun ⟨_, _, htend⟩ ↦ ?_⟩
  have hconst : ∀ᶠ n in Filter.atTop, matWeakNorm ((D 1 n)⁻¹ - (D (2 : ℂ)⁻¹ n)⁻¹) = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hdiff : (D 1 n)⁻¹ - (D (2 : ℂ)⁻¹ n)⁻¹ =
        Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then -(Real.sqrt n : ℂ) else 0 := by
      rw [hD_inv one_ne_zero hn, hD_inv (by norm_num) hn]
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]; split_ifs <;> ring
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hdiff, matWeakNorm_diag_ite hn]
    simp [Complex.norm_real, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_cancel₀ hpos.ne']
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (htend.congr' hconst))
end AsympEquivSection

/-! ### 3. Gray's Theorem for Asymptotically Equivalent Matrices -/
section GraysTheorem

private lemma tendsto_iff_of_sub_zero {f g : ℕ → ℝ} {L : ℝ}
    (hdiff : Filter.Tendsto (fun n ↦ f n - g n) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 L) ↔ Filter.Tendsto g Filter.atTop (𝓝 L) :=
  ⟨fun hf ↦ by simpa only [sub_sub_cancel, sub_zero] using hf.sub hdiff,
   fun hg ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add hg⟩

private lemma abs_sub_multiset_map_sum_le {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    |(s.map f).sum - (s.map g).sum| ≤ (s.map fun z ↦ |f z - g z|).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simpa only [Multiset.map_cons, Multiset.sum_cons, add_sub_add_comm] using
      (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_roots_re_pow_eq_trace_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hreal : ∀ z ∈ M.charpoly.roots, z.im = 0) (k : ℕ) :
    (((M.charpoly.roots.map fun z ↦ z.re ^ k).sum : ℝ) : ℂ) = (M ^ k).trace := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  rw [hroots, Multiset.map_map, Function.comp_def,
    show (Finset.univ.val.map fun i : Fin n ↦ ((star U * M * U) i i).re ^ k).sum =
      ∑ i : Fin n, ((star U * M * U) i i).re ^ k from rfl, Complex.ofReal_sum,
    Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him : ((star U * M * U) i i).im = 0 :=
    hreal _ (by rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [Complex.ofReal_pow, show (((star U * M * U) i i).re : ℂ) = (star U * M * U) i i from
    Complex.ext rfl him.symm]

private lemma tendsto_sub_eigenvalue_pow_avg_zero {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B)
    (hA_real : ∀ᶠ n in Filter.atTop, ∀ z ∈ (A n).charpoly.roots, z.im = 0)
    (hB_real : ∀ᶠ n in Filter.atTop, ∀ z ∈ (B n).charpoly.roots, z.im = 0) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ z.re ^ k).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ z.re ^ k).sum) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hAB.pow k).2.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hA_real, hB_real] with n hAr hBr
  rw [← Complex.norm_real]; push_cast
  rw [sum_roots_re_pow_eq_trace_pow (A n) hAr k,
    sum_roots_re_pow_eq_trace_pow (B n) hBr k, ← mul_sub, ← Matrix.trace_sub]
  exact norm_trace_div_le_matWeakNorm (A n ^ k - B n ^ k)

private lemma tendsto_sub_eigenvalue_poly_avg_zero {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B)
    (hA_real : ∀ᶠ n in Filter.atTop, ∀ z ∈ (A n).charpoly.roots, z.im = 0)
    (hB_real : ∀ᶠ n in Filter.atTop, ∀ z ∈ (B n).charpoly.roots, z.im = 0) (P : ℝ[X]) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ P.eval z.re).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ P.eval z.re).sum) Filter.atTop (𝓝 0) := by
  have heval (s : Multiset ℂ) : (s.map fun z ↦ P.eval z.re).sum =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (s.map fun z ↦ z.re ^ k).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih]; rw [Polynomial.eval_eq_sum_range]
        simp only [mul_add, Finset.sum_add_distrib]
  have heq (n : ℕ) : (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ P.eval z.re).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ P.eval z.re).sum =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k *
        ((n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ z.re ^ k).sum -
         (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ z.re ^ k).sum) := by
    simp_rw [heval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heq]
  convert tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ ↦ by
    simpa only [mul_zero] using
      (tendsto_sub_eigenvalue_pow_avg_zero hAB hA_real hB_real k).const_mul (P.coeff k)
  simp

/-- Gray's theorem (`th:contfct`, eventual-spectrum form): if `A ~ B` and eventually all
eigenvalues of `A n` and `B n` are real and lie in `[m, M]`, then for any `F` continuous on
`[m, M]`, the difference of normalized eigenvalue averages `n⁻¹ ∑ F(α_k) - n⁻¹ ∑ F(β_k)` tends
to `0`. -/
theorem tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B) {m M : ℝ}
    (hA_spec : ∀ᶠ n in Filter.atTop, ∀ z ∈ (A n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    (hB_spec : ∀ᶠ n in Filter.atTop, ∀ z ∈ (B n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ F z.re).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ F z.re).sum) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn m M F hF (ε / 4) (by linarith)
  have hpoly := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp
    (tendsto_sub_eigenvalue_poly_avg_zero hAB
      (hA_spec.mono fun _ h z hz ↦ (h z hz).1) (hB_spec.mono fun _ h z hz ↦ (h z hz).1) P)
    (ε / 4) (by linarith))
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hA_spec, hB_spec, hpoly] with n hAn hBn hPn
  have happrox (X : Matrix (Fin n) (Fin n) ℂ)
      (hX : ∀ z ∈ X.charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M) :
      |(n : ℝ)⁻¹ * (X.charpoly.roots.map fun z ↦ F z.re).sum -
       (n : ℝ)⁻¹ * (X.charpoly.roots.map fun z ↦ P.eval z.re).sum| ≤ ε / 4 := by
    by_cases hn : n = 0
    · subst hn; simp; linarith
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular X
      have hcard : ((X.charpoly.roots.map fun z ↦ |F z.re - P.eval z.re|).card : ℝ) = n := by
        simp [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
      have hsum : |(X.charpoly.roots.map fun z ↦ F z.re).sum -
          (X.charpoly.roots.map fun z ↦ P.eval z.re).sum| ≤ (n : ℝ) * (ε / 4) := by
        refine (abs_sub_multiset_map_sum_le X.charpoly.roots _ _).trans ?_
        rw [← hcard, ← nsmul_eq_mul]
        exact Multiset.sum_le_card_nsmul _ _ fun r hr ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
          rw [abs_sub_comm]; exact (hP z.re (hX z hz).2).le
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hpos.ne'])
  rw [Real.dist_eq, sub_zero] at hPn ⊢
  have htri (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |d - c| :=
    (abs_sub_le a c d).trans (add_le_add (abs_sub_le a b c) (abs_sub_comm c d).le)
  have h1 := happrox (A n) hAn; have h2 := happrox (B n) hBn
  linarith [htri ((n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ F z.re).sum)
    ((n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ P.eval z.re).sum)
    ((n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ P.eval z.re).sum)
    ((n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ F z.re).sum)]

/-- Gray's theorem (`th:contfct`): uniform `[m, M]` real-eigenvalue form for all `n`. -/
theorem tendsto_sub_eigenvalue_avg_zero_of_asympEquiv
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B) {m M : ℝ}
    (hA_spec : ∀ n, ∀ z ∈ (A n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    (hB_spec : ∀ n, ∀ z ∈ (B n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ F z.re).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ F z.re).sum) Filter.atTop (𝓝 0) :=
  tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually hAB
    (Filter.Eventually.of_forall hA_spec) (Filter.Eventually.of_forall hB_spec) hF
/-- Gray's theorem (`th:contfct`, limit-equivalence form): if `A ~ B` have real eigenvalues in
`[m, M]` eventually and `F` is continuous on `[m, M]`, their normalized eigenvalue averages
converge to `L` simultaneously. -/
theorem tendsto_eigenvalue_avg_iff
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B) {m M L : ℝ}
    (hA_spec : ∀ᶠ n in Filter.atTop, ∀ z ∈ (A n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    (hB_spec : ∀ᶠ n in Filter.atTop, ∀ z ∈ (B n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map fun z ↦ F z.re).sum)
      Filter.atTop (𝓝 L) ↔
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((B n).charpoly.roots.map fun z ↦ F z.re).sum)
      Filter.atTop (𝓝 L) :=
  tendsto_iff_of_sub_zero
    (tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually hAB hA_spec hB_spec hF)

/-! #### Real-Matrix and Hermitian Spectral Bridges -/
/-- Characteristic-polynomial roots of a split real matrix embed via `Complex.ofReal`. -/
theorem roots_charpoly_ofReal_map_of_splits {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsplits : A.charpoly.Splits) :
    (A.map Complex.ofReal).charpoly.roots = A.charpoly.roots.map Complex.ofReal := by
  rw [show A.map Complex.ofReal = A.map (Complex.ofRealHom : ℝ →+* ℂ) from rfl,
    Matrix.charpoly_map]
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic A)]
  rw [Polynomial.map_multiset_prod, Multiset.map_map, show (A.charpoly.roots.map
      ((Polynomial.map Complex.ofRealHom) ∘ fun r : ℝ ↦ Polynomial.X - Polynomial.C r)) =
      (A.charpoly.roots.map Complex.ofReal).map fun z : ℂ ↦ Polynomial.X - Polynomial.C z by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun r _ ↦ by simp,
    Polynomial.roots_multiset_prod_X_sub_C]
private lemma eventually_real_spec_of_splits {A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {m M : ℝ}
    (hs : ∀ᶠ n in Filter.atTop, (A n).charpoly.Splits)
    (hr : ∀ᶠ n in Filter.atTop, ∀ r ∈ (A n).charpoly.roots, r ∈ Set.Icc m M) :
    ∀ᶠ n in Filter.atTop,
      ∀ z ∈ ((A n).map Complex.ofReal).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M := by
  filter_upwards [hs, hr] with n hsn hrn z hz
  rw [roots_charpoly_ofReal_map_of_splits hsn, Multiset.mem_map] at hz
  obtain ⟨r, hrmem, rfl⟩ := hz; exact ⟨Complex.ofReal_im r, hrn r hrmem⟩

/-- Gray's theorem (`th:contfct`) for asymptotically equivalent real split matrices. -/
theorem tendsto_sub_eigenvalue_avg_zero_of_asympEquivReal
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hAB : AsympEquivReal A B) {m M : ℝ}
    (hA_splits : ∀ᶠ n in Filter.atTop, (A n).charpoly.Splits)
    (hA_roots : ∀ᶠ n in Filter.atTop, ∀ r ∈ (A n).charpoly.roots, r ∈ Set.Icc m M)
    (hB_splits : ∀ᶠ n in Filter.atTop, (B n).charpoly.Splits)
    (hB_roots : ∀ᶠ n in Filter.atTop, ∀ r ∈ (B n).charpoly.roots, r ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map F).sum -
      (n : ℝ)⁻¹ * ((B n).charpoly.roots.map F).sum) Filter.atTop (𝓝 0) := by
  refine (tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually hAB
    (eventually_real_spec_of_splits hA_splits hA_roots)
    (eventually_real_spec_of_splits hB_splits hB_roots) hF).congr' ?_
  filter_upwards [hA_splits, hB_splits] with n hsA hsB
  simp only [roots_charpoly_ofReal_map_of_splits hsA, roots_charpoly_ofReal_map_of_splits hsB,
    Multiset.map_map, Function.comp_def, Complex.ofReal_re]
/-- Limit-equivalence form of Gray's theorem (`th:contfct`) for real split matrices. -/
theorem tendsto_eigenvalue_avg_iff_of_asympEquivReal
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hAB : AsympEquivReal A B) {m M L : ℝ}
    (hA_splits : ∀ᶠ n in Filter.atTop, (A n).charpoly.Splits)
    (hA_roots : ∀ᶠ n in Filter.atTop, ∀ r ∈ (A n).charpoly.roots, r ∈ Set.Icc m M)
    (hB_splits : ∀ᶠ n in Filter.atTop, (B n).charpoly.Splits)
    (hB_roots : ∀ᶠ n in Filter.atTop, ∀ r ∈ (B n).charpoly.roots, r ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((A n).charpoly.roots.map F).sum) Filter.atTop (𝓝 L) ↔
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((B n).charpoly.roots.map F).sum)
      Filter.atTop (𝓝 L) :=
  tendsto_iff_of_sub_zero (tendsto_sub_eigenvalue_avg_zero_of_asympEquivReal
    hAB hA_splits hA_roots hB_splits hB_roots hF)

/-- Sum of `F` over the characteristic-polynomial roots of a Hermitian matrix equals the sum over
`hM.eigenvalues`. -/
theorem sum_map_charpoly_roots_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (F : ℝ → ℝ) :
    (M.charpoly.roots.map fun z ↦ F (RCLike.re z)).sum = ∑ i : Fin n, F (hM.eigenvalues i) := by
  rw [hM.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_def]
  simp only [Function.comp_apply, RCLike.ofReal_re]; rfl
private lemma isHermitian_roots_spec {X : ∀ n, Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ n, (X n).IsHermitian) {m M : ℝ}
    (he : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hX n).eigenvalues i ∈ Set.Icc m M) :
    ∀ᶠ n in Filter.atTop, ∀ z ∈ (X n).charpoly.roots, z.im = 0 ∧ z.re ∈ Set.Icc m M :=
  he.mono fun n hn z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ((hX n).roots_charpoly_eq_eigenvalues ▸ hz)
    exact ⟨Complex.ofReal_im _, hn i⟩
private lemma isHermitian_real_roots_spec {X : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ n, (X n).IsHermitian) {m M : ℝ}
    (he : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hX n).eigenvalues i ∈ Set.Icc m M) :
    ∀ᶠ n in Filter.atTop, ∀ r ∈ (X n).charpoly.roots, r ∈ Set.Icc m M :=
  he.mono fun n hn r hr ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ((hX n).roots_charpoly_eq_eigenvalues ▸ hr)
    exact hn i
/-- Gray's theorem (`th:contfct`) for complex Hermitian matrix sequences. -/
theorem tendsto_sub_eigenvalue_avg_zero_of_isHermitian
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B)
    (hA : ∀ n, (A n).IsHermitian) (hB : ∀ n, (B n).IsHermitian) {m M : ℝ}
    (hA_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hA n).eigenvalues i ∈ Set.Icc m M)
    (hB_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hB n).eigenvalues i ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hA n).eigenvalues i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hB n).eigenvalues i)) Filter.atTop (𝓝 0) := by
  simpa only [← sum_map_charpoly_roots_of_isHermitian (hA _) F,
    ← sum_map_charpoly_roots_of_isHermitian (hB _) F, RCLike.re_to_complex] using
    tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually hAB
      (isHermitian_roots_spec hA hA_eigs) (isHermitian_roots_spec hB hB_eigs) hF
/-- Limit-equivalence form of Gray's theorem (`th:contfct`) for complex Hermitian matrices. -/
theorem tendsto_eigenvalue_avg_iff_of_isHermitian
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ} (hAB : AsympEquiv A B)
    (hA : ∀ n, (A n).IsHermitian) (hB : ∀ n, (B n).IsHermitian) {m M L : ℝ}
    (hA_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hA n).eigenvalues i ∈ Set.Icc m M)
    (hB_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hB n).eigenvalues i ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hA n).eigenvalues i))
      Filter.atTop (𝓝 L) ↔ Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hB n).eigenvalues i)) Filter.atTop (𝓝 L) :=
  tendsto_iff_of_sub_zero
    (tendsto_sub_eigenvalue_avg_zero_of_isHermitian hAB hA hB hA_eigs hB_eigs hF)
/-- Gray's theorem (`th:contfct`) for real symmetric/Hermitian matrix sequences. -/
theorem tendsto_sub_eigenvalue_avg_zero_of_isHermitian_real
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hAB : AsympEquivReal A B)
    (hA : ∀ n, (A n).IsHermitian) (hB : ∀ n, (B n).IsHermitian) {m M : ℝ}
    (hA_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hA n).eigenvalues i ∈ Set.Icc m M)
    (hB_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hB n).eigenvalues i ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hA n).eigenvalues i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hB n).eigenvalues i)) Filter.atTop (𝓝 0) := by
  simpa only [← sum_map_charpoly_roots_of_isHermitian (hA _) F,
    ← sum_map_charpoly_roots_of_isHermitian (hB _) F, RCLike.re_to_real] using
    tendsto_sub_eigenvalue_avg_zero_of_asympEquivReal hAB
      (.of_forall fun n ↦ (hA n).splits_charpoly) (isHermitian_real_roots_spec hA hA_eigs)
      (.of_forall fun n ↦ (hB n).splits_charpoly) (isHermitian_real_roots_spec hB hB_eigs) hF
/-- Limit-equivalence form of Gray's theorem (`th:contfct`) for real Hermitian matrices. -/
theorem tendsto_eigenvalue_avg_iff_of_isHermitian_real
    {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hAB : AsympEquivReal A B)
    (hA : ∀ n, (A n).IsHermitian) (hB : ∀ n, (B n).IsHermitian) {m M L : ℝ}
    (hA_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hA n).eigenvalues i ∈ Set.Icc m M)
    (hB_eigs : ∀ᶠ n in Filter.atTop, ∀ i : Fin n, (hB n).eigenvalues i ∈ Set.Icc m M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hA n).eigenvalues i))
      Filter.atTop (𝓝 L) ↔ Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((hB n).eigenvalues i)) Filter.atTop (𝓝 L) :=
  tendsto_iff_of_sub_zero
    (tendsto_sub_eigenvalue_avg_zero_of_isHermitian_real hAB hA hB hA_eigs hB_eigs hF)
end GraysTheorem
end Papers.arxiv_2501_12066
end
