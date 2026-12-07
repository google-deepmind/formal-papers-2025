module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Norms, Singular Value Bounds, and Neural Activations

Euclidean vector/matrix operators (`diagMatrix`, `hadamard`, `rowMatrix`, `colMatrix`,
`frobeniusInner`), canonical spectral norm (`Matrix.spectralNorm`, transparently abbreviated as
`spectralNorm`) and Frobenius norm (`frobeniusNorm`, tied to `Matrix.Norms.Frobenius`), Weyl
perturbation inequalities on `Matrix.minSingularValue`, symmetric positive-semidefinite contraction
estimates, and analytic properties of `NeuralNetwork.relu`, `Real.sigmoid`, and `twoSigmoid` used
throughout `arXiv:2501.18092v6`.

## Main declarations

* `Papers.arxiv_2501_18092.diagMatrix`, `Papers.arxiv_2501_18092.hadamard`,
  `Papers.arxiv_2501_18092.rowMatrix`, `Papers.arxiv_2501_18092.colMatrix`,
  `Papers.arxiv_2501_18092.frobeniusInner`: coordinate-wise vector/matrix embeddings and inner
  products.
* `Papers.arxiv_2501_18092.spectralNorm`, `Papers.arxiv_2501_18092.frobeniusNorm`: canonical
  matrix $2$-norm (`Matrix.spectralNorm`) and Frobenius norm with submultiplicativity.
* `Papers.arxiv_2501_18092.minSingularValue_smul_of_nonneg`,
  `Papers.arxiv_2501_18092.minSingularValue_sub_spectralNorm_le`,
  `Papers.arxiv_2501_18092.minSingularValue_sub_frobeniusNorm_le`: scaling and Weyl perturbation
  inequalities for `Matrix.minSingularValue`.
* `Papers.arxiv_2501_18092.norm_sq_mul_le_inner_of_symm_psd`,
  `Papers.arxiv_2501_18092.spectralNorm_one_sub_psd_le_one`: spectral properties of
  $\frac{1}{\beta}\mathbf{M}^\top\mathbf{M}$.
* `Papers.arxiv_2501_18092.twoSigmoid`,
  `Papers.arxiv_2501_18092.sigmoid_mul_one_sub_le_quarter`,
  `Papers.arxiv_2501_18092.twoSigmoidDeriv_min_on_Icc`:
  matrix ReLU bounds for `NeuralNetwork.relu`, derivative/MVT/Lipschitz bounds for `Real.sigmoid`
  and `twoSigmoid`, and unimodal interval-minimum characterization.

## Source correspondence

* Section 2, Appendix A.4 (`sec/2_preliminary.tex`, `sec/appendix.tex`):
  `Papers.arxiv_2501_18092.diagMatrix`, `Papers.arxiv_2501_18092.hadamard`,
  `Papers.arxiv_2501_18092.spectralNorm`, `Papers.arxiv_2501_18092.frobeniusNorm`,
  `Matrix.minSingularValue`, `NeuralNetwork.relu`, `Real.sigmoid`,
  `Papers.arxiv_2501_18092.twoSigmoid`.
* `lemma:lb_gradient` (`sec/appendix.tex`, lines 2081–2095):
  `Papers.arxiv_2501_18092.twoSigmoidDeriv_min_on_Icc`.

## Formalization Notes

None in this module; the faulty quadratic claim in the proof of `lemma:lb_gradient` is replaced by
monotonicity and even symmetry of $\sigma(x)(1 - \sigma(x))$.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Vector and Matrix Embeddings -/

section DiagAndHadamard
variable {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d))

/-- The diagonalization operator $\mathcal{D}(v)$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def diagMatrix : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal v.ofLp

theorem diagMatrix_def : diagMatrix v = Matrix.diagonal v.ofLp := by rfl

@[simp] theorem diagMatrix_apply_same (i : Fin d) : diagMatrix v i i = v.ofLp i := by
  simp [diagMatrix]

theorem diagMatrix_apply_ne {i j : Fin d} (h : i ≠ j) : diagMatrix v i j = 0 := by
  simp [diagMatrix, h]

@[simp] theorem diagMatrix_transpose : (diagMatrix v).transpose = diagMatrix v := by
  simp [diagMatrix]

theorem diagMatrix_sub : diagMatrix u - diagMatrix v = diagMatrix (u - v) := by
  ext i j; by_cases h : i = j <;> simp [diagMatrix, h]

@[simp] theorem toEuclideanLin_diagMatrix_apply (i : Fin d) :
    (Matrix.toEuclideanLin (diagMatrix v) x).ofLp i = v.ofLp i * x.ofLp i := by
  simp [diagMatrix, Matrix.mulVec_diagonal]

/-- The coordinate-wise Hadamard product $u \odot v$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def hadamard : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ u.ofLp i * v.ofLp i)

theorem hadamard_def :
    hadamard u v = WithLp.toLp 2 (fun i : Fin d ↦ u.ofLp i * v.ofLp i) := by rfl

@[simp] theorem hadamard_ofLp_apply (i : Fin d) :
    (hadamard u v).ofLp i = u.ofLp i * v.ofLp i := by rfl

/-- Applying $\mathcal{D}(u)$ as a Euclidean linear operator equals $u \odot v$. -/
theorem toEuclideanLin_diagMatrix_eq_hadamard :
    Matrix.toEuclideanLin (diagMatrix u) v = hadamard u v := by ext i; simp

/-- Embed a Euclidean vector $v \in \mathbb{R}^d$ as a $1 \times d$ row matrix $v^\top$. -/
@[expose] def rowMatrix : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ j ↦ v.ofLp j)

theorem rowMatrix_def : rowMatrix v = Matrix.of (fun _ j ↦ v.ofLp j) := by rfl

@[simp] theorem rowMatrix_apply (r : Fin 1) (j : Fin d) : rowMatrix v r j = v.ofLp j := by rfl

/-- Embed a Euclidean vector $v \in \mathbb{R}^d$ as a $d \times 1$ column matrix. -/
@[expose] def colMatrix : Matrix (Fin d) (Fin 1) ℝ := Matrix.of (fun i _ ↦ v.ofLp i)

theorem colMatrix_def : colMatrix v = Matrix.of (fun i _ ↦ v.ofLp i) := by rfl

@[simp] theorem colMatrix_apply (i : Fin d) (c : Fin 1) : colMatrix v i c = v.ofLp i := by rfl

@[simp] theorem rowMatrix_transpose : (rowMatrix v).transpose = colMatrix v := by ext i c; rfl

@[simp] theorem colMatrix_transpose : (colMatrix v).transpose = rowMatrix v := by ext r j; rfl

end DiagAndHadamard

/-- Standard Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{i,j} B_{i,j}$. -/
@[expose] def frobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

theorem frobeniusInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

theorem toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by ext i; simp

theorem toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i; simp

/-! ### Section 2: Spectral Norm, Frobenius Norm, and Minimum Singular Value -/

section MatrixNorms
variable {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)

/-- Transparent abbreviation for the canonical spectral norm `Matrix.spectralNorm`
from `PaperLib.Analysis.Matrix.SingularSubspacePerturbation`. -/
noncomputable abbrev spectralNorm : ℝ := Matrix.spectralNorm A

theorem spectralNorm_def :
    spectralNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by rfl

theorem spectralNorm_nonneg : 0 ≤ spectralNorm A := Matrix.spectralNorm_nonneg A

theorem spectralNorm_zero (m n : ℕ) :
    spectralNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := Matrix.spectralNorm_zero

theorem spectralNorm_neg : spectralNorm (-A) = spectralNorm A := Matrix.spectralNorm_neg A

theorem spectralNorm_smul (c : ℝ) : spectralNorm (c • A) = |c| * spectralNorm A :=
  Matrix.spectralNorm_smul c A

theorem spectralNorm_add_le : spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B :=
  Matrix.spectralNorm_add_le A B

theorem spectralNorm_sub_le : spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B :=
  Matrix.spectralNorm_sub_le A B

theorem spectralNorm_le_add_spectralNorm_sub :
    spectralNorm A ≤ spectralNorm B + spectralNorm (A - B) := by
  simpa [add_sub_cancel] using Matrix.spectralNorm_add_le B (A - B)

/-- Weyl perturbation inequality for the spectral norm: $|\|A\|_2 - \|B\|_2| \le \|A - B\|_2$. -/
theorem abs_spectralNorm_sub_spectralNorm_le :
    |spectralNorm A - spectralNorm B| ≤ spectralNorm (A - B) := by
  simpa [Matrix.spectralNorm_def, map_sub] using abs_norm_sub_norm_le
    (Matrix.toEuclideanLin A).toContinuousLinearMap (Matrix.toEuclideanLin B).toContinuousLinearMap

/-- Fundamental operator norm bound $\|A x\|_2 \le \|A\|_2 \|x\|_2$. -/
theorem norm_toEuclideanLin_le (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ spectralNorm A * ‖x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A x

end MatrixNorms

/-- Submultiplicativity of the spectral norm: $\|A B\|_2 \le \|A\|_2 \|B\|_2$. -/
theorem spectralNorm_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B :=
  Matrix.spectralNorm_mul_le A B

/-- The spectral norm of the $d \times d$ identity matrix is at most $1$. -/
theorem spectralNorm_one_le (d : ℕ) : spectralNorm (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 :=
  (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by rw [toEuclideanLin_one_apply, one_mul]

/-- Adjoint identity $\langle M u, v \rangle = \langle u, M^\top v \rangle$. -/
theorem inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin M u) v = inner ℝ u (Matrix.toEuclideanLin M.transpose v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))

theorem spectralNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralNorm A.transpose = spectralNorm A :=
  Matrix.spectralNorm_transpose A

/-- Spectral norm bound $\|\mathcal{D}(v)\|_2 \le C$ under coordinate bound $|v_i| \le C$. -/
theorem spectralNorm_diagMatrix_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, |v.ofLp i| ≤ C) : spectralNorm (diagMatrix v) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin (diagMatrix v) x)),
    ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  rw [toEuclideanLin_diagMatrix_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (v.ofLp i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2

/-- Strict spectral norm bound $\|\mathcal{D}(v)\|_2 < C$ when $d > 0$ and $|v_i| < C$. -/
theorem spectralNorm_diagMatrix_lt {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hv : ∀ i, |v.ofLp i| < C) : spectralNorm (diagMatrix v) < C := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |v.ofLp i|)
    Finset.univ_nonempty
  refine (spectralNorm_diagMatrix_le v (abs_nonneg (v.ofLp i₀))
    (fun i ↦ hi₀ i (Finset.mem_univ i))).trans_lt (hv i₀)

/-- Euclidean norm of a $1 \times n$ matrix row equals its spectral norm. -/
theorem norm_row_le_spectralNorm {n : ℕ} (R : Matrix (Fin 1) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (fun j : Fin n ↦ R 0 j)‖ ≤ spectralNorm R := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ R 0 j)
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact spectralNorm_nonneg R
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hRu : ‖Matrix.toEuclideanLin R u‖ = ‖u‖ ^ 2 := by
      have h0 : (Matrix.toEuclideanLin R u).ofLp 0 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, u, Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, h0, Real.sqrt_sq (sq_nonneg _)]
    have hle := norm_toEuclideanLin_le R u
    rw [hRu, sq] at hle
    exact le_of_mul_le_mul_right hle hu_pos

section FrobeniusAndSingular
variable {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)

/-- The Frobenius norm $\|A\|_F = \sqrt{\sum_{i,j} A_{i,j}^2}$ of an $m \times n$ real matrix. -/
@[expose] noncomputable def frobeniusNorm : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)

theorem frobeniusNorm_def :
    frobeniusNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by rfl

theorem frobeniusNorm_nonneg : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

theorem frobeniusNorm_sq : frobeniusNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNorm A` coincides with Mathlib's canonical `Matrix.Norms.Frobenius` norm `‖A‖`. -/
theorem frobeniusNorm_eq_frobenius_norm : frobeniusNorm A = ‖A‖ := by
  have hsq : frobeniusNorm A ^ 2 = ‖A‖ ^ 2 := by
    rw [frobeniusNorm_sq, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq (A i j)
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg A) (norm_nonneg A)).mp hsq

@[simp] theorem frobeniusNorm_zero (m n : ℕ) :
    frobeniusNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [frobeniusNorm]

@[simp] theorem frobeniusNorm_neg : frobeniusNorm (-A) = frobeniusNorm A := by simp [frobeniusNorm]

@[simp] theorem frobeniusNorm_transpose : frobeniusNorm A.transpose = frobeniusNorm A := by
  simp only [frobeniusNorm, Matrix.transpose_apply]; rw [Finset.sum_comm]

theorem frobeniusNorm_smul (c : ℝ) : frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  simp only [frobeniusNorm, Matrix.smul_apply, smul_eq_mul, mul_pow]; simp_rw [← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem frobeniusNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    frobeniusNorm (c • A) = c * frobeniusNorm A := by rw [frobeniusNorm_smul, abs_of_nonneg hc]

/-- Every entry of a matrix is bounded in absolute value by its Frobenius norm. -/
theorem abs_entry_le_frobeniusNorm (i : Fin m) (j : Fin n) : |A i j| ≤ frobeniusNorm A := by
  rw [← Real.sqrt_sq_eq_abs, frobeniusNorm]; refine Real.sqrt_le_sqrt ?_
  have hj : (A i j) ^ 2 ≤ ∑ j' : Fin n, (A i j') ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ i))

/-- The spectral norm of any matrix is bounded by its Frobenius norm: $\|A\|_2 \le \|A\|_F$. -/
theorem spectralNorm_le_frobeniusNorm : spectralNorm A ≤ frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_frobenius_norm]
  exact Matrix.spectralNorm_le_frobenius_norm A

/-- Cauchy–Schwarz inequality for Frobenius inner product. -/
theorem abs_frobeniusInner_le : |frobeniusInner A B| ≤ frobeniusNorm A * frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_frobenius_norm A, frobeniusNorm_eq_frobenius_norm B,
    frobeniusInner_def, ← Matrix.frobenius_real_inner_eq_sum_mul A B]
  exact abs_real_inner_le_norm A B

/-- Triangle inequality for the Frobenius norm: $\|A + B\|_F \le \|A\|_F + \|B\|_F$. -/
theorem frobeniusNorm_add_le : frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_frobenius_norm, frobeniusNorm_eq_frobenius_norm,
    frobeniusNorm_eq_frobenius_norm]
  exact norm_add_le A B

/-- Subtraction triangle inequality for the Frobenius norm: $\|A - B\|_F \le \|A\|_F + \|B\|_F$. -/
theorem frobeniusNorm_sub_le : frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  simpa [sub_eq_add_neg] using frobeniusNorm_add_le A (-B)

end FrobeniusAndSingular

/-- Mixed spectral-Frobenius submultiplicativity: $\|W G\|_F \le \|W\|_2 \|G\|_F$. -/
theorem frobeniusNorm_mul_le {l m n : ℕ} (W : Matrix (Fin l) (Fin m) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (W * G) ≤ spectralNorm W * frobeniusNorm G := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_frobenius_norm, frobeniusNorm_eq_frobenius_norm]
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul W G

/-- Right-mixed Frobenius-spectral submultiplicativity: $\|A B\|_F \le \|A\|_F \|B\|_2$. -/
theorem frobeniusNorm_mul_spectralNorm_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * spectralNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_frobenius_norm, frobeniusNorm_eq_frobenius_norm]
  exact Matrix.frobenius_norm_mul_le_mul_spectralNorm A B

/-- Frobenius norm of a rank-1 outer product $u v^\top$ equals $\|u\|_2 \|v\|_2$. -/
theorem frobeniusNorm_col_mul_row {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    frobeniusNorm (colMatrix u * rowMatrix v) = ‖u‖ * ‖v‖ := by
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v)), frobeniusNorm]
  congr 1; rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Matrix.mul_apply, colMatrix, rowMatrix, Real.norm_eq_abs, sq_abs]; ring

section MinSingularValue
variable {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)

/-- Nonnegative scaling of the canonical minimum singular value:
`Matrix.minSingularValue (c • A) = c * Matrix.minSingularValue A` for `0 ≤ c`. -/
theorem minSingularValue_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (c • A).minSingularValue = c * A.minSingularValue := by
  rw [Matrix.minSingularValue_def, map_smul, LinearMap.singularValues_smul,
    Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc,
    Matrix.minSingularValue_def]

/-- Weyl singular-value perturbation inequality in spectral norm for `Matrix.minSingularValue`. -/
theorem minSingularValue_sub_spectralNorm_le :
    A.minSingularValue - spectralNorm (A - B) ≤ B.minSingularValue := by
  by_cases hn : 0 < n
  · have hrank : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]; omega
    let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨n - 1, hrank⟩
    let v : EuclideanSpace ℝ (Fin n) := B.toEuclideanLin.rightSingularBasis k
    have hv_norm : ‖v‖ = 1 := B.toEuclideanLin.rightSingularBasis.norm_eq_one k
    have hBv : ‖B.toEuclideanLin v‖ = B.minSingularValue := by
      simp [v, k, Matrix.minSingularValue_def, Fintype.card_fin]
    have hAv : A.minSingularValue ≤ ‖A.toEuclideanLin v‖ := by
      simpa [hv_norm] using Matrix.minSingularValue_mul_norm_le A v
    have hsplit : A.toEuclideanLin v = B.toEuclideanLin v + (A - B).toEuclideanLin v := by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
    have h1 : ‖A.toEuclideanLin v‖ ≤ ‖B.toEuclideanLin v‖ + ‖(A - B).toEuclideanLin v‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have h2 : ‖(A - B).toEuclideanLin v‖ ≤ spectralNorm (A - B) := by
      simpa [hv_norm] using norm_toEuclideanLin_le (A - B) v
    linarith
  · have : IsEmpty (Fin n) := ⟨fun i ↦ hn (Nat.zero_lt_of_lt i.isLt)⟩
    rw [Matrix.minSingularValue_of_isEmpty, Matrix.minSingularValue_of_isEmpty]
    linarith [spectralNorm_nonneg (A - B)]

/-- Weyl singular-value perturbation inequality in Frobenius norm for `Matrix.minSingularValue`. -/
theorem minSingularValue_sub_frobeniusNorm_le :
    A.minSingularValue - frobeniusNorm (A - B) ≤ B.minSingularValue :=
  (sub_le_sub_left (spectralNorm_le_frobeniusNorm (A - B)) _).trans
    (minSingularValue_sub_spectralNorm_le A B)

end MinSingularValue

/-! ### Section 3: Symmetric Contraction Spectral Lemmas -/

/-- For a symmetric PSD matrix $A \in \mathbb{R}^{d \times d}$ with $\|A\|_2 \le 1$,
$\|A x\|_2^2 \le \langle x, A x \rangle$ and $\|(I - A) x\|_2 \le \|x\|_2$. -/
theorem norm_sq_mul_le_inner_of_symm_psd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : A.transpose = A) (hPSD : ∀ x, 0 ≤ inner ℝ x (Matrix.toEuclideanLin A x))
    (hNorm : spectralNorm A ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x) := by
  classical
  have hHerm : A.IsHermitian := by simpa [Matrix.IsHermitian] using hSymm
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hev_bound : ∀ i : Fin d, 0 ≤ ev i ∧ ev i ≤ 1 := by
    intro i
    have hbi_norm : ‖(b i : EuclideanSpace ℝ (Fin d))‖ = 1 := b.orthonormal.1 i
    have hAbi : Matrix.toEuclideanLin A (b i) = ev i • (b i : EuclideanSpace ℝ (Fin d)) := by
      ext j; exact congrFun (hHerm.mulVec_eigenvectorBasis i) j
    have hev_eq :
        ev i = inner ℝ (b i : EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanLin A (b i)) := by
      rw [hAbi, inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one]
    have h0 : 0 ≤ ev i := by rw [hev_eq]; exact hPSD (b i)
    have h1 : ev i ≤ 1 := by
      have hle := norm_toEuclideanLin_le A (b i)
      rw [hAbi, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, hbi_norm, mul_one, mul_one] at hle
      exact hle.trans hNorm
    exact ⟨h0, h1⟩
  have hx_repr : x = ∑ i : Fin d,
      inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x • (b i : EuclideanSpace ℝ (Fin d)) :=
    (b.sum_repr' x).symm
  have hAx_repr : Matrix.toEuclideanLin A x = ∑ i : Fin d,
      (ev i * inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) • (b i : EuclideanSpace ℝ (Fin d)) := by
    conv_lhs => rw [hx_repr, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul, (by ext j; exact congrFun (hHerm.mulVec_eigenvectorBasis i) j :
      Matrix.toEuclideanLin A (b i) = ev i • (b i : EuclideanSpace ℝ (Fin d))), smul_smul, mul_comm]
  have hb_orth : ∀ i j : Fin d,
      inner ℝ (b i : EuclideanSpace ℝ (Fin d)) (b j : EuclideanSpace ℝ (Fin d)) =
        if i = j then 1 else 0 := by
    intro i j; by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1]
    · simp [hij, b.orthonormal.2 hij]
  have hnorm_Ax : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ i : Fin d, (ev i * inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hAx_repr, sum_inner]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp_rw [inner_sum, real_inner_smul_left, inner_smul_right, hb_orth]
    simp [sq]
  have hinner_Ax : inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin d, ev i * (inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) ^ 2 := by
    let ax := Matrix.toEuclideanLin A x
    have hax : ax = ∑ i : Fin d,
        (ev i * inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) • (b i : EuclideanSpace ℝ (Fin d)) :=
      hAx_repr
    change inner ℝ x ax = _
    rw [hx_repr, hax, sum_inner]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp_rw [inner_sum, real_inner_smul_left, inner_smul_right, hb_orth]
    simp; ring
  rw [hnorm_Ax, hinner_Ax]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have ⟨h0, h1⟩ := hev_bound i
  have hsq : ev i ^ 2 ≤ ev i := by nlinarith
  calc (ev i * inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) ^ 2
      = ev i ^ 2 * (inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) ^ 2 := by ring
    _ ≤ ev i * (inner ℝ (b i : EuclideanSpace ℝ (Fin d)) x) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- For symmetric PSD $A$ with $\|A\|_2 \le 1$, $\|I - A\|_2 \le 1$. -/
theorem spectralNorm_one_sub_psd_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : A.transpose = A) (hPSD : ∀ x, 0 ≤ inner ℝ x (Matrix.toEuclideanLin A x))
    (hNorm : spectralNorm A ≤ 1) : spectralNorm (1 - A) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ ?_)
  change ‖Matrix.toEuclideanLin (1 - A) x‖ ≤ 1 * ‖x‖
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  have hsplit : Matrix.toEuclideanLin (1 - A) x = x - Matrix.toEuclideanLin A x := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  have hle := norm_sq_mul_le_inner_of_symm_psd A hSymm hPSD hNorm x
  have hnn : 0 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := sq_nonneg _
  rw [hsplit, norm_sub_sq_real]
  linarith

/-! ### Section 4: Activations (`NeuralNetwork.relu`, `Real.sigmoid`, `twoSigmoid`) -/

theorem abs_relu_le (x : ℝ) : |NeuralNetwork.relu x| ≤ |x| := by
  rw [abs_of_nonneg (NeuralNetwork.relu_nonneg x), NeuralNetwork.relu_def]
  exact max_le (le_abs_self x) (abs_nonneg x)

/-- $1$-Lipschitz property of `NeuralNetwork.relu`:
$|\mathrm{ReLU}(x) - \mathrm{ReLU}(y)| \le |x - y|$. -/
theorem abs_relu_sub_relu_le (x y : ℝ) :
    |NeuralNetwork.relu x - NeuralNetwork.relu y| ≤ |x - y| := by
  simpa [Real.dist_eq] using NeuralNetwork.lipschitzWith_relu.dist_le_mul x y

theorem frobeniusNorm_map_relu_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A.map NeuralNetwork.relu) ≤ frobeniusNorm A := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ ?_)))
  rw [Matrix.map_apply, ← sq_abs (NeuralNetwork.relu (A i j)), ← sq_abs (A i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_relu_le (A i j)) 2

theorem frobeniusNorm_map_relu_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A.map NeuralNetwork.relu - B.map NeuralNetwork.relu) ≤
      frobeniusNorm (A - B) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ ?_)))
  simp only [Matrix.sub_apply, Matrix.map_apply]
  rw [← sq_abs (NeuralNetwork.relu (A i j) - NeuralNetwork.relu (B i j)), ← sq_abs (A i j - B i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_relu_sub_relu_le (A i j) (B i j)) 2

theorem map_relu_smul {m n : ℕ} {e : ℝ} (he : 0 ≤ e) (A : Matrix (Fin m) (Fin n) ℝ) :
    (e • A).map NeuralNetwork.relu = e • A.map NeuralNetwork.relu := by
  ext i j; simp [NeuralNetwork.relu_mul_of_nonneg he]

/-- The scaled output activation $2\sigma(x)$ confining step sizes to $(0, 2)$. -/
@[expose] noncomputable def twoSigmoid (x : ℝ) : ℝ := 2 * Real.sigmoid x

theorem twoSigmoid_def (x : ℝ) : twoSigmoid x = 2 * Real.sigmoid x := by rfl

@[simp] theorem twoSigmoid_zero : twoSigmoid 0 = 1 := by
  norm_num [twoSigmoid, Real.sigmoid_zero]

theorem twoSigmoid_pos (x : ℝ) : 0 < twoSigmoid x := by
  linarith [Real.sigmoid_pos x, twoSigmoid_def x]

theorem twoSigmoid_lt_two (x : ℝ) : twoSigmoid x < 2 := by
  linarith [Real.sigmoid_lt_one x, twoSigmoid_def x]

theorem sigmoid_mul_one_sub_pos (x : ℝ) : 0 < Real.sigmoid x * (1 - Real.sigmoid x) :=
  mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))

/-- Uniform upper bound $\sigma(x)(1 - \sigma(x)) \le \frac{1}{4}$. -/
theorem sigmoid_mul_one_sub_le_quarter (x : ℝ) :
    Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4 := by
  linarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

theorem twoSigmoid_mul_one_sub_half_eq (x : ℝ) :
    twoSigmoid x * (1 - twoSigmoid x / 2) = 2 * Real.sigmoid x * (1 - Real.sigmoid x) := by
  rw [twoSigmoid]; ring

theorem twoSigmoid_mul_one_sub_half_le_half (x : ℝ) :
    |twoSigmoid x * (1 - twoSigmoid x / 2)| ≤ 1 / 2 := by
  rw [twoSigmoid_mul_one_sub_half_eq, abs_of_pos (by linarith [sigmoid_mul_one_sub_pos x])]
  linarith [sigmoid_mul_one_sub_le_quarter x]

/-- Derivative of $2\sigma$: $(2\sigma)'(x) = 2\sigma(x)(1 - \sigma(x))$. -/
theorem hasDerivAt_twoSigmoid (x : ℝ) :
    HasDerivAt twoSigmoid (2 * Real.sigmoid x * (1 - Real.sigmoid x)) x := by
  rw [mul_assoc]; exact (Real.hasDerivAt_sigmoid x).const_mul 2

/-- Mean Value Theorem for $2\sigma$ on $[\min(x, y), \max(x, y)]$. -/
theorem exists_twoSigmoid_sub_eq_deriv_mul (x y : ℝ) :
    ∃ c ∈ Set.Icc (min x y) (max x y),
      twoSigmoid x - twoSigmoid y = (2 * Real.sigmoid c * (1 - Real.sigmoid c)) * (x - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn twoSigmoid (Set.Icc x y) :=
      fun z _ ↦ (hasDerivAt_twoSigmoid z).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y,
        HasDerivAt twoSigmoid (2 * Real.sigmoid z * (1 - Real.sigmoid z)) z :=
      fun z _ ↦ hasDerivAt_twoSigmoid z
    rcases exists_hasDerivAt_eq_slope twoSigmoid _ hxy hcont hderiv with ⟨c, hc, hslope⟩
    refine ⟨c, ?_, ?_⟩
    · rw [min_eq_left hxy.le, max_eq_right hxy.le]; exact Set.Ioo_subset_Icc_self hc
    · rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope; linarith
  · exact ⟨x, by simp, by ring⟩
  · have hcont : ContinuousOn twoSigmoid (Set.Icc y x) :=
      fun z _ ↦ (hasDerivAt_twoSigmoid z).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo y x,
        HasDerivAt twoSigmoid (2 * Real.sigmoid z * (1 - Real.sigmoid z)) z :=
      fun z _ ↦ hasDerivAt_twoSigmoid z
    rcases exists_hasDerivAt_eq_slope twoSigmoid _ hyx hcont hderiv with ⟨c, hc, hslope⟩
    refine ⟨c, ?_, ?_⟩
    · rw [min_eq_right hyx.le, max_eq_left hyx.le]; exact Set.Ioo_subset_Icc_self hc
    · rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hslope; linarith

/-- $\frac{1}{2}$-Lipschitz continuity of $2\sigma$. -/
theorem abs_twoSigmoid_sub_le (x y : ℝ) :
    |twoSigmoid x - twoSigmoid y| ≤ (1 / 2 : ℝ) * |x - y| := by
  rcases exists_twoSigmoid_sub_eq_deriv_mul x y with ⟨c, -, hc⟩
  rw [hc, abs_mul, abs_of_pos (by linarith [sigmoid_mul_one_sub_pos c])]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [sigmoid_mul_one_sub_le_quarter c]

/-- $\frac{1}{2}$-Lipschitz continuity of the derivative $2\sigma(1 - \sigma)$. -/
theorem abs_twoSigmoidDeriv_sub_le (x y : ℝ) :
    |2 * Real.sigmoid x * (1 - Real.sigmoid x) - 2 * Real.sigmoid y * (1 - Real.sigmoid y)| ≤
      (1 / 2 : ℝ) * |x - y| := by
  have hd : ∀ z : ℝ, HasDerivAt (fun t ↦ 2 * Real.sigmoid t * (1 - Real.sigmoid t))
      (2 * Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)) z := by
    intro z
    have h1 := Real.hasDerivAt_sigmoid z
    have h2 : HasDerivAt (fun t ↦ 1 - Real.sigmoid t)
        (-(Real.sigmoid z * (1 - Real.sigmoid z))) z := by
      simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub h1
    convert (h1.const_mul 2).mul h2 using 1; ring
  have hbd : ∀ z : ℝ,
      |2 * Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)| ≤ 1 / 2 := by
    intro z
    have h0 := Real.sigmoid_pos z
    have h1 := Real.sigmoid_lt_one z
    have hq := sigmoid_mul_one_sub_le_quarter z
    have h12 : |1 - 2 * Real.sigmoid z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by linarith [sigmoid_mul_one_sub_pos z])]
    exact (mul_le_mul (show 2 * Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 2 by linarith)
      h12 (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn (fun t ↦ 2 * Real.sigmoid t * (1 - Real.sigmoid t)) (Set.Icc x y) :=
      fun z _ ↦ (hd z).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope _ _ hxy hcont (fun z _ ↦ hd z) with ⟨c, -, hc⟩
    rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hc
    rw [abs_sub_comm x y, abs_sub_comm _ _, ← hc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn (fun t ↦ 2 * Real.sigmoid t * (1 - Real.sigmoid t)) (Set.Icc y x) :=
      fun z _ ↦ (hd z).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope _ _ hyx hcont (fun z _ ↦ hd z) with ⟨c, -, hc⟩
    rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hc
    have hsub :
        2 * Real.sigmoid x * (1 - Real.sigmoid x) -
            2 * Real.sigmoid y * (1 - Real.sigmoid y) =
          2 * Real.sigmoid c * (1 - Real.sigmoid c) * (1 - 2 * Real.sigmoid c) * (x - y) := by
      linarith
    rw [hsub, abs_mul]; exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)

/-- Lower bound for $2\sigma(x)(1 - \sigma(x))$ on any closed interval $[b, B]$
(`lemma:lb_gradient`). -/
theorem twoSigmoidDeriv_min_on_Icc {b B x : ℝ} (hbx : b ≤ x) (hxB : x ≤ B) :
    min (2 * Real.sigmoid b * (1 - Real.sigmoid b))
        (2 * Real.sigmoid B * (1 - Real.sigmoid B)) ≤
      2 * Real.sigmoid x * (1 - Real.sigmoid x) := by
  have hsymm : ∀ z : ℝ, 2 * Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) =
      2 * Real.sigmoid z * (1 - Real.sigmoid z) := fun z ↦ by rw [Real.sigmoid_neg]; ring
  have hanti : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      2 * Real.sigmoid v * (1 - Real.sigmoid v) ≤
        2 * Real.sigmoid u * (1 - Real.sigmoid u) := by
    intro u v hu huv
    have hsu := Real.sigmoid_monotone hu
    have hsv := Real.sigmoid_monotone huv
    have hhalf : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
    have heq : 2 * Real.sigmoid u * (1 - Real.sigmoid u) -
          2 * Real.sigmoid v * (1 - Real.sigmoid v) =
        2 * (Real.sigmoid v - Real.sigmoid u) * (Real.sigmoid u + Real.sigmoid v - 1) := by ring
    nlinarith
  rcases le_total 0 x with hx | hx
  · exact min_le_of_right_le (hanti hx hxB)
  · rw [← hsymm x, ← hsymm b]
    exact min_le_of_left_le (hanti (neg_nonneg.mpr hx) (neg_le_neg hbx))

end Papers.arxiv_2501_18092
