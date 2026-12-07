module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix Norm and Spectral Inequalities for Multi-Agent Q-Learning Dynamics

This module formalizes the Euclidean ($\ell^2$) operator norm, spectral radius, extremal
eigenvalue, and Kronecker product inequalities used in the convergence and connectivity analysis
of multi-agent Q-learning dynamics in random networks.

## Main declarations

- `Papers.arxiv_2503_10186.matrixSpectralRadius`,
  `Papers.arxiv_2503_10186.matrixSpectralRadius_def`,
  `Papers.arxiv_2503_10186.matrixSpectralRadius_nonneg`: real spectral radius $\rho(A)$ of a
  finite real square matrix.
- `Papers.arxiv_2503_10186.l2_opNorm_eq_sqrt_lambdaMax_transpose_mul_self`: Gram matrix
  characterization $\|A\|_2 = \sqrt{\lambda_{\max}(A^\top A)}$.
- `Papers.arxiv_2503_10186.isSymm_l2_opNorm_eq_realSpectralRadius`: equality $\|A\|_2 = \rho(A)$
  for real symmetric matrices.
- `Papers.arxiv_2503_10186.l2_opNorm_transpose`: transpose invariance $\|A^\top\|_2 = \|A\|_2$.
- `Papers.arxiv_2503_10186.le_minEigenvalue_add`: Weyl's superadditivity inequality
  $\lambda_{\min}(D) + \lambda_{\min}(N) \le \lambda_{\min}(D + N)$ for real symmetric matrices.
- `Papers.arxiv_2503_10186.l2_opNorm_kronecker`: multiplicativity
  $\|G \otimes A\|_2 = \|G\|_2 \|A\|_2$ of the Euclidean operator norm under Kronecker products.
- `Papers.arxiv_2503_10186.quadForm_kronecker_eq`: block bilinear form expansion of $G \otimes A$.
- `Papers.arxiv_2503_10186.abs_minEigenvalue_le_realSpectralRadius`: bound
  $|\lambda_{\min}(A)| \le \rho(A)$ for real symmetric matrices.
- `Papers.arxiv_2503_10186.l2_opNorm_le_of_nonneg_le`: entrywise monotonicity
  $\|A\|_2 \le \|B\|_2$ for $0 \le A_{ij} \le B_{ij}$.

## Source correspondence

Corresponds to `tex_files/appendix.tex` (`\label{appendix:A}`,
Subsection `Matrix Norms`):
- First proposition of Appendix A.1 (`\|A\|_2 = \sqrt{\lambda_{\max}(A^\top A)}` and
  `\|A\|_2 = \rho(A)` for symmetric `A`): `matrixSpectralRadius`, `matrixSpectralRadius_def`,
  `matrixSpectralRadius_nonneg`, `l2_opNorm_eq_sqrt_lambdaMax_transpose_mul_self`,
  `isSymm_l2_opNorm_eq_realSpectralRadius`, and `l2_opNorm_transpose`.
- Second proposition of Appendix A.1 (Weyl's inequality for `\lambda_{\min}`):
  `le_minEigenvalue_add`.
- `\label{prop::kron-two-norm}` (`\|G \otimes A\|_2 = \|G\|_2 \|A\|_2`): `l2_opNorm_kronecker`,
  supported by `quadForm_kronecker_eq`.
- Fourth proposition of Appendix A.1 (`|\lambda_{\min}(A)| \le \rho(A)` for symmetric `A`):
  `abs_minEigenvalue_le_realSpectralRadius`.
- `\label{lem::operator_norm_ineq_for_nonnegative_matrices}` (`\|A\|_2 \le \|B\|_2` for
  `0 \le A_{ij} \le B_{ij}`): `l2_opNorm_le_of_nonneg_le`.

## Formalization notes

None.
-/

public section

open scoped ENNReal Kronecker Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2503_10186

/-! ### Gram Characterization, Symmetric Spectral Radius, and Transpose Invariance -/

/-- The real spectral radius $\rho(A)$ of a finite real square matrix `A`, defined via the complex
spectral radius `(spectralRadius ℂ (A.map Complex.ofRealHom)).toReal`. -/
noncomputable def matrixSpectralRadius {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ)).toReal

/-- Definitional unfolding of `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matrixSpectralRadius A =
      (spectralRadius ℂ (A.map Complex.ofRealHom : Matrix n n ℂ)).toReal := by
  rfl

/-- Nonnegativity of `matrixSpectralRadius A`. -/
theorem matrixSpectralRadius_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ matrixSpectralRadius A :=
  ENNReal.toReal_nonneg

private lemma ofReal_matrixSpectralRadius_eq_aux {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    ENNReal.ofReal (matrixSpectralRadius A) =
      spectralRadius ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) := by
  classical
  have hle : spectralRadius ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) ≤
      ((‖(A.map Complex.ofRealHom : Matrix V V ℂ)‖₊ * ‖(1 : Matrix V V ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun z hz ↦ by exact_mod_cast spectrum.norm_le_norm_mul_of_mem hz
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)

private lemma matrixSpectralRadius_isEmpty_aux {V : Type*} [Fintype V] [IsEmpty V]
    (A : Matrix V V ℝ) : matrixSpectralRadius A = 0 := by
  rw [matrixSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]

private lemma abs_le_matrixSpectralRadius_of_mulVec_eq_smul_aux {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {r : ℝ} {v : V → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = r • v) :
    |r| ≤ matrixSpectralRadius A := by
  classical
  let z : V → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨i, by simpa [z] using hi⟩
  have hAz : (A.map Complex.ofRealHom : Matrix V V ℂ) *ᵥ z = (r : ℂ) • z := by
    ext i
    simpa [z, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
  have hle : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (matrixSpectralRadius A) := by
    rw [ofReal_matrixSpectralRadius_eq_aux, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  have hof : ENNReal.ofReal |r| = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
    rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
  rw [← hof] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (matrixSpectralRadius_nonneg A)).mp hle

private lemma maxEigenvalue_le_matrixSpectralRadius_aux {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) : hA.maxEigenvalue ≤ matrixSpectralRadius A := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    exact matrixSpectralRadius_nonneg A
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (le_abs_self hA.maxEigenvalue).trans
      (abs_le_matrixSpectralRadius_of_mulVec_eq_smul_aux hv heig)

private lemma neg_matrixSpectralRadius_le_minEigenvalue_aux {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) : -(matrixSpectralRadius A) ≤ hA.minEigenvalue := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
    exact neg_nonpos.mpr (matrixSpectralRadius_nonneg A)
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact neg_le.mp ((neg_le_abs hA.minEigenvalue).trans
      (abs_le_matrixSpectralRadius_of_mulVec_eq_smul_aux hv heig))

private lemma matrixSpectralRadius_eq_max_abs_eigenvalues_aux {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) :
    matrixSpectralRadius A =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i| := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ |hH.eigenvalues i|
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i : V ↦ |hH.eigenvalues i|) (Finset.mem_univ i₀))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · have hof : ENNReal.ofReal (matrixSpectralRadius A) ≤ ENNReal.ofReal M := by
      rw [ofReal_matrixSpectralRadius_eq_aux, spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      have hroot : Polynomial.IsRoot ((A.map Complex.ofRealHom : Matrix V V ℂ).charpoly) μ :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
      rw [Polynomial.IsRoot, Matrix.charpoly_map, hH.charpoly_eq, Polynomial.map_prod] at hroot
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
        Finset.mem_univ, true_and] at hroot
      obtain ⟨i, hi⟩ := hroot
      have hμ_eq : μ = (hH.eigenvalues i : ℂ) := sub_eq_zero.mp hi
      have hle_M : ‖μ‖ ≤ M := by
        rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs]
        exact Finset.le_sup' (fun j : V ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hle_M
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hof
  · have hv : (⇑(hH.eigenvectorBasis i) : V → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    exact abs_le_matrixSpectralRadius_of_mulVec_eq_smul_aux hv (hH.mulVec_eigenvectorBasis i)

/-- The Euclidean operator norm of any finite real matrix `A` equals the square root of the
largest eigenvalue of its Gram matrix `Aᵀ * A`. -/
theorem l2_opNorm_eq_sqrt_lambdaMax_transpose_mul_self
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (Aᵀ * A).lambdaMax := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hA0 : A = 0 := Subsingleton.elim A 0
    rw [hA0, norm_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.lambdaMax_empty,
      Real.sqrt_zero]
  · have hAt : Aᴴ = Aᵀ := by
      ext
      simp
    rw [← Real.sqrt_sq (norm_nonneg A),
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A, ← hAt,
      (Matrix.isHermitian_conjTranspose_mul_self A).lambdaMax_eq_eigenvalues₀]

/-- For a real symmetric matrix `A`, the Euclidean operator norm `‖A‖` equals its real spectral
radius `matrixSpectralRadius A`. -/
theorem isSymm_l2_opNorm_eq_realSpectralRadius
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ‖A‖ = matrixSpectralRadius A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hA0 : A = 0 := Subsingleton.elim A 0
    rw [hA0, norm_zero, matrixSpectralRadius_isEmpty_aux]
  · let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    rw [hH.l2_opNorm_eq_norm_eigenvalues, matrixSpectralRadius_eq_max_abs_eigenvalues_aux hA]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
      · obtain ⟨i₀⟩ := hn
        exact (abs_nonneg _).trans
          (Finset.le_sup' (fun j : n ↦ |hH.eigenvalues j|) (Finset.mem_univ i₀))
      · rw [Real.norm_eq_abs]
        exact Finset.le_sup' (fun j : n ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm hH.eigenvalues i

/-- The Euclidean operator norm of a real matrix is invariant under transposition. -/
theorem l2_opNorm_transpose
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hAt : Aᵀ = Aᴴ := by
    ext
    simp
  rw [hAt, Matrix.l2_opNorm_conjTranspose]

/-! ### Weyl's Inequality and Smallest Eigenvalue Spectral Radius Bound -/

/-- Weyl's additive inequality for the smallest eigenvalue of a sum of real symmetric matrices:
`λ_min(D) + λ_min(N) ≤ λ_min(D + N)`. -/
theorem le_minEigenvalue_add
    {n : Type*} [Fintype n] {D N : Matrix n n ℝ} (hD : D.IsSymm) (hN : N.IsSymm) :
    hD.minEigenvalue + hN.minEigenvalue ≤ (hD.add hN).minEigenvalue := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Matrix.IsSymm.minEigenvalue_def, Matrix.IsSymm.minEigenvalue_def,
      Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Set.range_eq_empty,
      Set.range_eq_empty, Real.sInf_empty]
    linarith
  · obtain ⟨v, hv1, heig⟩ := (hD.add hN).exists_unit_eigenvector_minEigenvalue
    have hDv : hD.minEigenvalue ≤ dotProduct v (D *ᵥ v) := by
      simpa only [hv1, mul_one] using hD.minEigenvalue_mul_dotProduct_le v
    have hNv : hN.minEigenvalue ≤ dotProduct v (N *ᵥ v) := by
      simpa only [hv1, mul_one] using hN.minEigenvalue_mul_dotProduct_le v
    have hDNv : dotProduct v (D *ᵥ v) + dotProduct v (N *ᵥ v) = (hD.add hN).minEigenvalue := by
      calc dotProduct v (D *ᵥ v) + dotProduct v (N *ᵥ v)
          = dotProduct v ((D + N) *ᵥ v) := by rw [← dotProduct_add, Matrix.add_mulVec]
        _ = dotProduct v ((hD.add hN).minEigenvalue • v) := by rw [heig]
        _ = (hD.add hN).minEigenvalue := by rw [dotProduct_smul, smul_eq_mul, hv1, mul_one]
    linarith

/-- For any real symmetric matrix `A`, the absolute value of its smallest eigenvalue is at most
its real spectral radius: `|λ_min(A)| ≤ ρ(A)`. -/
theorem abs_minEigenvalue_le_realSpectralRadius
    {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    |hA.minEigenvalue| ≤ matrixSpectralRadius A := by
  refine abs_le.mpr ⟨neg_matrixSpectralRadius_le_minEigenvalue_aux hA, ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
    exact matrixSpectralRadius_nonneg A
  · exact hA.minEigenvalue_le_maxEigenvalue.trans (maxEigenvalue_le_matrixSpectralRadius_aux hA)

/-! ### Kronecker Product Bilinear Form and Euclidean Operator Norm -/

/-- Block bilinear form expansion of the Kronecker product `G ⊗ₖ A`: pairing `(G ⊗ₖ A) *ᵥ y` with
`x` decomposes as `∑ i, ∑ k, G i k * dotProduct (x i) (A *ᵥ y k)`. -/
theorem quadForm_kronecker_eq
    {p q m n : Type*} [Fintype p] [Fintype q] [Fintype m] [Fintype n]
    (G : Matrix p q ℝ) (A : Matrix m n ℝ) (x : p → m → ℝ) (y : q → n → ℝ) :
    dotProduct (fun ij : p × m ↦ x ij.1 ij.2) ((G ⊗ₖ A) *ᵥ (fun kl : q × n ↦ y kl.1 kl.2)) =
      ∑ i : p, ∑ k : q, G i k * dotProduct (x i) (A *ᵥ y k) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma l2_opNorm_kronecker_one_le
    {p q m : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype m] [DecidableEq m] (G : Matrix p q ℝ) :
    ‖G ⊗ₖ (1 : Matrix m m ℝ)‖ ≤ ‖G‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun w ↦ ?_
  change ‖(G ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w‖ ≤ ‖G‖ * ‖w‖
  have hsq : ‖(G ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w‖ ^ 2 ≤ (‖G‖ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hslice (j : m) :
        ∑ i : p, (((G ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w).ofLp (i, j)) ^ 2 ≤
          ‖G‖ ^ 2 * ∑ k : q, (w.ofLp (k, j)) ^ 2 := by
      let wj : EuclideanSpace ℝ q := WithLp.toLp 2 (fun k : q ↦ w.ofLp (k, j))
      have hcoord (i : p) :
          ((G ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w).ofLp (i, j) =
            (G.toEuclideanLin wj).ofLp i := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.kronecker_apply, wj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          simp [Ne.symm hlj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hnorm : ‖G.toEuclideanLin wj‖ ≤ ‖G‖ * ‖wj‖ :=
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) G).le_opNorm wj
      have hnorm_sq : ‖G.toEuclideanLin wj‖ ^ 2 ≤ (‖G‖ * ‖wj‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      simpa only [hcoord, wj] using hnorm_sq
    calc ∑ j : m, ∑ i : p, (((G ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w).ofLp (i, j)) ^ 2
        ≤ ∑ j : m, ‖G‖ ^ 2 * ∑ k : q, (w.ofLp (k, j)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hslice j
      _ = ‖G‖ ^ 2 * ∑ j : m, ∑ k : q, (w.ofLp (k, j)) ^ 2 := by rw [← Finset.mul_sum]
      _ = (‖G‖ * ‖w‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg G) (norm_nonneg w))

private lemma l2_opNorm_one_kronecker_le
    {q m n : Type*} [Fintype q] [DecidableEq q] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(1 : Matrix q q ℝ) ⊗ₖ A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  change ‖((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖
  have hsq : ‖((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    have hslice (k : q) :
        ∑ i : m, ((((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w).ofLp (k, i)) ^ 2 ≤
          ‖A‖ ^ 2 * ∑ l : n, (w.ofLp (k, l)) ^ 2 := by
      let wk : EuclideanSpace ℝ n := WithLp.toLp 2 (fun l : n ↦ w.ofLp (k, l))
      have hcoord (i : m) :
          (((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w).ofLp (k, i) =
            (A.toEuclideanLin wk).ofLp i := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.kronecker_apply, wk]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [Ne.symm hk']
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      have hnorm : ‖A.toEuclideanLin wk‖ ≤ ‖A‖ * ‖wk‖ :=
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm wk
      have hnorm_sq : ‖A.toEuclideanLin wk‖ ^ 2 ≤ (‖A‖ * ‖wk‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      simpa only [hcoord, wk] using hnorm_sq
    calc ∑ k : q, ∑ i : m, ((((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w).ofLp (k, i)) ^ 2
        ≤ ∑ k : q, ‖A‖ ^ 2 * ∑ l : n, (w.ofLp (k, l)) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hslice k
      _ = ‖A‖ ^ 2 * ∑ k : q, ∑ l : n, (w.ofLp (k, l)) ^ 2 := by rw [← Finset.mul_sum]
      _ = (‖A‖ * ‖w‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg w))

/-- The Euclidean operator norm is multiplicative under Kronecker products:
`‖G ⊗ₖ A‖ = ‖G‖ * ‖A‖`. -/
theorem l2_opNorm_kronecker
    {p q m n : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype n] [DecidableEq n]
    (G : Matrix p q ℝ) (A : Matrix m n ℝ) :
    ‖G ⊗ₖ A‖ = ‖G‖ * ‖A‖ := by
  classical
  refine le_antisymm ?_ ?_
  · have hfac : G ⊗ₖ A = (G ⊗ₖ (1 : Matrix m m ℝ)) * ((1 : Matrix q q ℝ) ⊗ₖ A) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hfac]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (l2_opNorm_kronecker_one_le G) (l2_opNorm_one_kronecker_le A)
        (norm_nonneg _) (norm_nonneg G))
  · rcases isEmpty_or_nonempty q with hq | hq
    · have hG0 : G = 0 := Subsingleton.elim G 0
      simp [hG0]
    rcases isEmpty_or_nonempty n with hn | hn
    · have hA0 : A = 0 := Subsingleton.elim A 0
      simp [hA0]
    obtain ⟨u, hu1, _, huG⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self G
    obtain ⟨v, hv1, _, hvA⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
    let w : EuclideanSpace ℝ (q × n) := WithLp.toLp 2 (fun kl : q × n ↦ u.ofLp kl.1 * v.ofLp kl.2)
    have hw1 : ‖w‖ = 1 := by
      have hw_sq : ‖w‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ k : q, ∑ l : n, (u.ofLp k * v.ofLp l) ^ 2
            = (∑ k : q, (u.ofLp k) ^ 2) * (∑ l : n, (v.ofLp l) ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
                rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          _ = 1 ^ 2 := by
                rw [hu1, hv1]
                norm_num
      exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hw_sq
    have hcoord (i : p) (j : m) :
        ((G ⊗ₖ A).toEuclideanLin w).ofLp (i, j) =
          (G.toEuclideanLin u).ofLp i * (A.toEuclideanLin v).ofLp j := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kronecker_apply, w]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hval_sq : ‖(G ⊗ₖ A).toEuclideanLin w‖ ^ 2 = (‖G‖ * ‖A‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      calc ∑ i : p, ∑ j : m, (((G ⊗ₖ A).toEuclideanLin w).ofLp (i, j)) ^ 2
          = (∑ i : p, ((G.toEuclideanLin u).ofLp i) ^ 2) *
              (∑ j : m, ((A.toEuclideanLin v).ofLp j) ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoord i j]
              ring
        _ = ‖G.toEuclideanLin u‖ ^ 2 * ‖A.toEuclideanLin v‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        _ = (‖G‖ * ‖A‖) ^ 2 := by rw [huG, hvA, mul_pow]
    have hval : ‖(G ⊗ₖ A).toEuclideanLin w‖ = ‖G‖ * ‖A‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg G) (norm_nonneg A))).mp hval_sq
    have hle : ‖(G ⊗ₖ A).toEuclideanLin w‖ ≤ ‖G ⊗ₖ A‖ * ‖w‖ :=
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (G ⊗ₖ A)).le_opNorm w
    rwa [hval, hw1, mul_one] at hle

/-! ### Nonnegative Matrix Operator Norm Monotonicity -/

/-- Entrywise monotonicity of the Euclidean operator norm for nonnegative real matrices:
if `0 ≤ A i j ≤ B i j` for all `i, j`, then `‖A‖ ≤ ‖B‖`. -/
theorem l2_opNorm_le_of_nonneg_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A B : Matrix m n ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ B i j) :
    ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  change ‖A.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j : n ↦ |x.ofLp j|)
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ sq_abs (x.ofLp j)
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hy_sq
  have hcomp_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖B.toEuclideanLin y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |(A.toEuclideanLin x).ofLp i| ≤ (B.toEuclideanLin y).ofLp i := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, y]
      calc |∑ j : n, A i j * x.ofLp j|
          ≤ ∑ j : n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, A i j * |x.ofLp j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (h0 i j)]
        _ ≤ ∑ j : n, B i j * |x.ofLp j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (abs_nonneg _)
    calc ((A.toEuclideanLin x).ofLp i) ^ 2
        = |(A.toEuclideanLin x).ofLp i| ^ 2 := (sq_abs _).symm
      _ ≤ ((B.toEuclideanLin y).ofLp i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcomp : ‖A.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hcomp_sq
  have hB : ‖B.toEuclideanLin y‖ ≤ ‖B‖ * ‖y‖ :=
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B).le_opNorm y
  have hAx : ‖A.toEuclideanLin x‖ ≤ ‖B‖ * ‖y‖ := hcomp.trans hB
  rwa [hy_norm] at hAx

end Papers.arxiv_2503_10186
