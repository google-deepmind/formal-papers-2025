module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Topology.Instances.Matrix
/-!
# Gaussian Sketch Projection Spectral Lower Bound (`eq:alpha-bound` in `thm:rbk_gaussian`)
Formalizes `gaussianRBKRateConst`, `expectedGaussianProj`, `posDef_expectedGaussianProj`,
and `minPosSingularValue_expectedGaussianProj_ge` from Goldshlager, Hu, and Lin
(`arXiv:2502.00882v3`, Section 4, `thm:rbk_gaussian`, `eq:alpha-bound`, lines 388–390 & 856–859),
following Dereziński et al. (Theorem 3.1). Source discrepancies: None.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder NNReal RealInnerProductSpace
namespace Papers.arxiv_2502_00882
/-! ### 1. Explicit domain constant `C_{n,k}` (`gaussianRBKRateConst`) -/
section RateConstant
/-- Explicit positive prefactor `C_{n,k}` in `eq:alpha-bound` of `thm:rbk_gaussian`. -/
def gaussianRBKRateConst (n k : ℕ) : ℝ :=
  if n ≤ k then 1
  else if n < 2 * k then 1 / (12 * ((k : ℝ) + 2))
  else max (1 / 36) (1 - ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ)))
/-- Definitional expansion of `gaussianRBKRateConst`. -/
theorem gaussianRBKRateConst_def (n k : ℕ) :
    gaussianRBKRateConst n k =
      if n ≤ k then 1
      else if n < 2 * k then 1 / (12 * ((k : ℝ) + 2))
      else max (1 / 36) (1 - ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) := by
  dsimp only [gaussianRBKRateConst]
/-- `gaussianRBKRateConst n k` is strictly positive for all `n, k : ℕ`. -/
theorem gaussianRBKRateConst_pos (n k : ℕ) : 0 < gaussianRBKRateConst n k := by
  rw [gaussianRBKRateConst_def]
  split_ifs with h1 h2
  · exact zero_lt_one
  · positivity
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
/-- `gaussianRBKRateConst n k` never exceeds `1`. -/
theorem gaussianRBKRateConst_le_one (n k : ℕ) : gaussianRBKRateConst n k ≤ 1 := by
  rw [gaussianRBKRateConst_def]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  · refine max_le (by norm_num) ?_
    have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge h1)
      linarith
    have hdiv : 0 ≤ ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ)) := by positivity
    linarith
/-- For fixed `k`, `gaussianRBKRateConst n k → 1` as `n → ∞`. -/
theorem tendsto_gaussianRBKRateConst (k : ℕ) :
    Tendsto (fun n ↦ gaussianRBKRateConst n k) atTop (nhds 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      gaussianRBKRateConst n k = 1 - ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop (4 * k + 6)] with n hn
    rw [gaussianRBKRateConst_def, ite_eq_right (by omega), ite_eq_right (by omega), max_eq_right]
    have hnk : 3 * ((k : ℝ) + 2) ≤ (n : ℝ) - (k : ℝ) := by
      rw [← Nat.cast_sub (by omega : k ≤ n)]
      exact_mod_cast (by omega : 3 * (k + 2) ≤ n - k)
    have hpos : 0 < (n : ℝ) - (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    linarith
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsub)
private lemma gaussianRBKRateConst_le_one_sub_inv {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    gaussianRBKRateConst n k ≤ 1 - ((n : ℝ))⁻¹ := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hinv2 : ((n : ℝ))⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [gaussianRBKRateConst_def, ite_eq_right (Nat.not_le.mpr hkn)]
  split_ifs with h2k
  · have h1 : 1 / (12 * ((k : ℝ) + 2)) ≤ 1 / 36 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · refine max_le (by linarith) ?_
    have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hinv : ((n : ℝ))⁻¹ ≤ ((k : ℝ) + 2) / ((n : ℝ) - (k : ℝ)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hnk_pos]; nlinarith
    linarith
/-- Monotonicity of `gaussianRBKRateConst` under `(n, k) ↦ (n - m, k - m)` for `m < k < n`. -/
theorem gaussianRBKRateConst_mono_sub {n k m : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hm : m < k) :
    gaussianRBKRateConst n k ≤ gaussianRBKRateConst (n - m) (k - m) := by
  have hlt' : k - m < n - m := by omega
  have hle36 : 1 / (12 * ((k : ℝ) + 2)) ≤ 1 / 36 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [gaussianRBKRateConst_def, gaussianRBKRateConst_def,
    ite_eq_right (Nat.not_le.mpr hkn), ite_eq_right (Nat.not_le.mpr hlt')]
  split_ifs with h2k h2l
  · have hkl : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k m)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact hle36.trans (le_max_left _ _)
  · exfalso; omega
  · refine max_le_max_left _ ?_
    have hdiffR : ((n - m : ℕ) : ℝ) - ((k - m : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [← Nat.cast_sub (by omega : k - m ≤ n - m),
        show n - m - (k - m) = n - k by omega, Nat.cast_sub hkn.le]
    rw [hdiffR]
    have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hnum : ((k - m : ℕ) : ℝ) + 2 ≤ (k : ℝ) + 2 := by
      have : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k m)
      linarith
    exact sub_le_sub_left (div_le_div_of_nonneg_right hnum hnk_pos.le) 1
end RateConstant
/-! ### 2. Expected Gaussian sketch projection matrix and deterministic projector algebra -/
section ProjectorAlgebra
/-- Orthogonal row-space projector `A.pinv * A` of a real `k × n` matrix `A`. -/
def projMat {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.pinv * A
/-- Expected projection matrix `𝔼[(Z * Lᵀ)⁺ * (Z * Lᵀ)]` under `stdGaussianMatrix k n`. -/
def expectedGaussianProj (k n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ Z, projMat (Z * Lᵀ) i j ∂(stdGaussianMatrix k n)
private lemma projMat_isSymm {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : (projMat A).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_pinv_mul A).eq
private lemma projMat_mul_self {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    projMat A * projMat A = projMat A := by
  simp only [projMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A A.pinv A, Matrix.mul_pinv_mul_self]
private lemma projMat_posSemidef {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (projMat A).PosSemidef := by
  have h1 : (projMat A)ᴴ * projMat A = projMat A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (projMat_isSymm A).eq, projMat_mul_self]
  rw [← h1]; exact Matrix.posSemidef_conjTranspose_mul_self (projMat A)
private lemma projMat_le_one {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : projMat A ≤ 1 := by
  rw [Matrix.le_iff]
  have h1 : (1 - projMat A)ᴴ * (1 - projMat A) = 1 - projMat A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, (projMat_isSymm A).eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, projMat_mul_self]
    abel_nf; rw [Matrix.one_mul]
  rw [← h1]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - projMat A)
private lemma abs_projMat_apply_le_one {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (i j : Fin n) :
    |projMat A i j| ≤ 1 := by
  have hle1 : projMat A j j ≤ 1 := by
    have hpsd :=
      (Matrix.le_iff.mp (projMat_le_one A)).dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
    simpa using hpsd
  have hsq : (projMat A i j) ^ 2 ≤ projMat A j j := by
    have hjj : projMat A j j = ∑ l : Fin n, (projMat A l j) ^ 2 := by
      conv_lhs => rw [← projMat_mul_self A, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : projMat A j l = projMat A l j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (projMat_isSymm A).eq l) j
      rw [hsym, sq]
    rw [hjj]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (projMat A l j)) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (a := projMat A i j) (b := 1)
    (by simpa only [one_pow] using hsq.trans hle1) zero_le_one)
private lemma pinv_mul_orthogonal {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU1 : Uᵀ * U = 1) :
    (A * Uᵀ).pinv = U * A.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (A * Uᵀ) * (U * A.pinv) * (A * Uᵀ)
        = A * (Uᵀ * U) * A.pinv * A * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = A * Uᵀ := by rw [hU1, Matrix.mul_one, Matrix.mul_pinv_mul_self]
  · calc (U * A.pinv) * (A * Uᵀ) * (U * A.pinv)
        = U * (A.pinv * A * (Uᵀ * U) * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = U * A.pinv := by rw [hU1, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
  · have h1 : (A * Uᵀ) * (U * A.pinv) = A * A.pinv := by
      calc (A * Uᵀ) * (U * A.pinv) = A * (Uᵀ * U) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A * A.pinv := by rw [hU1, Matrix.mul_one]
    rw [h1]; exact Matrix.isHermitian_mul_pinv A
  · have h2 : (U * A.pinv) * (A * Uᵀ) = U * projMat A * Uᵀ := by
      simp only [projMat, Matrix.mul_assoc]
    rw [h2, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (projMat_isSymm A).eq, Matrix.mul_assoc]
private lemma projMat_mul_orthogonal {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU1 : Uᵀ * U = 1) :
    projMat (A * Uᵀ) = U * projMat A * Uᵀ := by
  simp only [projMat, pinv_mul_orthogonal A hU1, Matrix.mul_assoc]
private lemma projMat_left_mul_le {r k n : ℕ} (Q : Matrix (Fin r) (Fin k) ℝ)
    (A : Matrix (Fin k) (Fin n) ℝ) :
    projMat (Q * A) ≤ projMat A := by
  rw [Matrix.le_iff]
  let P₁ := projMat A
  let P₂ := projMat (Q * A)
  have hP₂P₁ : P₂ * P₁ = P₂ := by
    simp only [P₁, P₂, projMat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A.pinv A, Matrix.mul_pinv_mul_self]
  have hP₁_symm : P₁ᵀ = P₁ := (projMat_isSymm A).eq
  have hP₂_symm : P₂ᵀ = P₂ := (projMat_isSymm (Q * A)).eq
  have hP₁P₂ : P₁ * P₂ = P₂ := by
    rw [← Matrix.transpose_transpose (P₁ * P₂), Matrix.transpose_mul, hP₂_symm, hP₁_symm, hP₂P₁]
    exact hP₂_symm
  have hidem : (P₁ - P₂)ᴴ * (P₁ - P₂) = P₁ - P₂ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hP₁_symm, hP₂_symm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      projMat_mul_self, projMat_mul_self, hP₁P₂, hP₂P₁]
    module
  rw [← hidem]
  exact Matrix.posSemidef_conjTranspose_mul_self (P₁ - P₂)
private lemma measurable_projMat (k n : ℕ) :
    Measurable (projMat (k := k) (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [projMat, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    ((Matrix.measurable_apply (i := i) (j := l)).comp
      (Matrix.measurable_pinv (m := k) (n := n))).mul
      (Matrix.measurable_apply (i := l) (j := j))
private lemma measurable_projMat_mul_const {k n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) :
    Measurable (fun Z : Matrix (Fin k) (Fin n) ℝ ↦ projMat (Z * M) i j) :=
  (Matrix.measurable_apply (i := i) (j := j)).comp
    ((measurable_projMat k m).comp (continuous_id.matrix_mul continuous_const).measurable)
private lemma integrable_projMat_mul_transpose (k n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    Integrable (fun Z : Matrix (Fin k) (Fin n) ℝ ↦ projMat (Z * Lᵀ) i j)
      (stdGaussianMatrix k n) :=
  Integrable.of_bound (measurable_projMat_mul_const Lᵀ i j).aestronglyMeasurable 1
    (Eventually.of_forall fun Z ↦ by rw [Real.norm_eq_abs]; exact abs_projMat_apply_le_one _ i j)
/-- When `n ≤ k` and `IsUnit L`, `expectedGaussianProj k n L = 1`. -/
theorem expectedGaussianProj_eq_one_of_le {k n : ℕ} (hnk : n ≤ k)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    expectedGaussianProj k n L = 1 := by
  have hdetLt : IsUnit Lᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hae_zt : ∀ᵐ Z ∂stdGaussianMatrix k n, (Zᵀ * Z).PosDef := by
    have htr_meas : Measurable (Matrix.transpose : Matrix (Fin k) (Fin n) ℝ →
        Matrix (Fin n) (Fin k) ℝ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Matrix.measurable_apply (i := j) (j := i)
    have hmp : MeasurePreserving Matrix.transpose (stdGaussianMatrix k n) (stdGaussianMatrix n k) :=
      ⟨htr_meas, map_transpose_stdGaussianMatrix k n⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix (k := n) (n := k) hnk)] with Z hZ
    simpa [Matrix.transpose_transpose] using hZ
  have hae_eq : ∀ᵐ Z ∂stdGaussianMatrix k n, projMat (Z * Lᵀ) = 1 := by
    filter_upwards [hae_zt] with Z hZ
    have hmulLt_inj : ∀ u : Fin n → ℝ, Lᵀ *ᵥ u = 0 → u = 0 := by
      intro u h0
      have h1 := congrArg (Lᵀ⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lᵀ hdetLt, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    have hinj : Function.Injective (Z * Lᵀ).mulVec := by
      intro u v huv
      have h0 : (Z * Lᵀ) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact huv
      have hquad : dotProduct (Lᵀ *ᵥ (u - v)) ((Zᵀ * Z) *ᵥ (Lᵀ *ᵥ (u - v))) = 0 := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, h0, dotProduct_zero]
      have hLu : Lᵀ *ᵥ (u - v) = 0 := by
        by_contra hne
        have hpos := hZ.dotProduct_mulVec_pos hne; simp only [star_trivial] at hpos; linarith
      exact sub_eq_zero.mp (hmulLt_inj (u - v) hLu)
    have hpinv : (Z * Lᵀ).pinv = ((Z * Lᵀ)ᵀ * (Z * Lᵀ))⁻¹ * (Z * Lᵀ)ᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_eq_of_mulVec_injective hinj
    have hgram_pos : ((Z * Lᵀ)ᵀ * (Z * Lᵀ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx ↦ ?_⟩
      have hpos := hZ.dotProduct_mulVec_pos (fun h0 ↦ hx (hmulLt_inj x h0))
      simpa only [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose, Matrix.transpose_mul] using hpos
    rw [projMat, hpinv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hgram_pos.isUnit)]
  ext i j
  simp only [expectedGaussianProj, Matrix.of_apply]
  rw [integral_congr_ae (hae_eq.mono fun Z hZ ↦ congrFun (congrFun hZ i) j), integral_const]
  simp
end ProjectorAlgebra
/-! ### 3. SVD reduction and sign-flip diagonality -/
section SVDReduction
/-- Expected projection matrix for a diagonal singular-value factor `Matrix.diagonal σ`. -/
def diagProjExpect (k n : ℕ) (σ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  expectedGaussianProj k n (Matrix.diagonal σ)
/-- Reducing `expectedGaussianProj k n L` to `Y * diagProjExpect k n σ * Yᵀ` via SVD. -/
theorem expectedGaussianProj_eq_conj_diagProjExpect {k n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Y : Matrix.unitaryGroup (Fin n) ℝ,
      expectedGaussianProj k n L =
        (Y : Matrix (Fin n) (Fin n) ℝ) *
          diagProjExpect k n (fun i : Fin n ↦ L.toEuclideanLin.singularValues i) *
          (Y : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  obtain ⟨W, Y₀, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Lᵀ
  let Y : Matrix.unitaryGroup (Fin n) ℝ := star Y₀
  have hWW : W.1ᵀ * W.1 = 1 := by
    simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp W.2).1
  have hY_tr : Y.1ᵀ = Y₀.1 := by change (Y₀.1ᵀ)ᵀ = _; exact Matrix.transpose_transpose _
  have hYY : Y.1ᵀ * Y.1 = 1 := by
    have h := (Unitary.mem_iff.mp Y₀.2).2
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rwa [hY_tr]
  have hsv_eq : (fun i : Fin n ↦ Lᵀ.toEuclideanLin.singularValues i) =
      fun i : Fin n ↦ L.toEuclideanLin.singularValues i := funext fun i ↦ by
    have hadj : Lᵀ.toEuclideanLin.singularValues = L.toEuclideanLin.singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    exact congrArg (fun f : ℕ →₀ ℝ ↦ f (i : ℕ)) hadj
  have hLt_eq : Lᵀ =
      W.1 * Matrix.diagonal (fun i : Fin n ↦ L.toEuclideanLin.singularValues i) * Y.1ᵀ := by
    rw [hSVD, hY_tr]; simp only [RCLike.ofReal_real_eq_id, id_eq, hsv_eq]
  refine ⟨Y, ?_⟩
  have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := k) hWW
  ext i j
  simp only [expectedGaussianProj, diagProjExpect, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  let D_sv := Matrix.diagonal (fun l : Fin n ↦ L.toEuclideanLin.singularValues l)
  have hpt (Z : Matrix (Fin k) (Fin n) ℝ) :
      projMat (Z * Lᵀ) i j = ∑ b : Fin n, ∑ a : Fin n,
        ((Y : Matrix (Fin n) (Fin n) ℝ) i a * (Y : Matrix (Fin n) (Fin n) ℝ) j b) *
          projMat ((Z * (W : Matrix (Fin n) (Fin n) ℝ)) * D_svᵀ) a b := by
    have hmat : projMat (Z * Lᵀ) = (Y : Matrix (Fin n) (Fin n) ℝ) *
        projMat ((Z * (W : Matrix (Fin n) (Fin n) ℝ)) * D_svᵀ) *
        (Y : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [hLt_eq, Matrix.diagonal_transpose, ← projMat_mul_orthogonal _ hYY]
      simp only [Matrix.mul_assoc]
    rw [hmat]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hint_term (a b : Fin n) : Integrable (fun Z : Matrix (Fin k) (Fin n) ℝ ↦
      ((Y : Matrix (Fin n) (Fin n) ℝ) i a * (Y : Matrix (Fin n) (Fin n) ℝ) j b) *
        projMat ((Z * (W : Matrix (Fin n) (Fin n) ℝ)) * D_svᵀ) a b) (stdGaussianMatrix k n) :=
    (Integrable.of_bound ((measurable_projMat_mul_const D_svᵀ a b).comp
      hmp.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_projMat_apply_le_one _ a b)).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
    hint_term a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_term a b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  have him := integral_map (μ := stdGaussianMatrix k n) hmp.measurable.aemeasurable
    (measurable_projMat_mul_const D_svᵀ a b).aestronglyMeasurable
  rw [hmp.map_eq] at him; rw [him]; ring
/-- Sign-flip invariance proves `diagProjExpect k n σ r j = 0` for `r ≠ j`. -/
theorem diagProjExpect_apply_eq_zero_of_ne (k n : ℕ) (σ : Fin n → ℝ) {r j : Fin n} (hrj : r ≠ j) :
    diagProjExpect k n σ r j = 0 := by
  let s : Fin n → ℝ := fun i ↦ if i = r then -1 else 1
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
  have hS_tr : Sᵀ = S := Matrix.diagonal_transpose s
  have hSS : Sᵀ * S = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by by_cases h : i = r <;> simp [s, h])
  have hSS_tr : S * Sᵀ = 1 := by rw [hS_tr] at hSS ⊢; exact hSS
  have hcomm : S * (Matrix.diagonal σ)ᵀ = (Matrix.diagonal σ)ᵀ * S := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
  have hmp : MeasurePreserving (fun G : Matrix (Fin k) (Fin n) ℝ ↦ G * S)
      (stdGaussianMatrix k n) (stdGaussianMatrix k n) :=
    measurePreserving_mul_right_stdGaussianMatrix hSS
  have hshift : diagProjExpect k n σ r j =
      ∫ G, projMat ((G * S) * (Matrix.diagonal σ)ᵀ) r j ∂(stdGaussianMatrix k n) := by
    have him := integral_map (μ := stdGaussianMatrix k n) hmp.measurable.aemeasurable
      (measurable_projMat_mul_const (Matrix.diagonal σ)ᵀ r j).aestronglyMeasurable
    rw [hmp.map_eq] at him; exact him
  have hneg : ∫ G, projMat ((G * S) * (Matrix.diagonal σ)ᵀ) r j ∂(stdGaussianMatrix k n) =
      -diagProjExpect k n σ r j := by
    have hpt (G : Matrix (Fin k) (Fin n) ℝ) :
        projMat ((G * S) * (Matrix.diagonal σ)ᵀ) r j = -projMat (G * (Matrix.diagonal σ)ᵀ) r j := by
      have hmat : projMat ((G * S) * (Matrix.diagonal σ)ᵀ) =
          S * projMat (G * (Matrix.diagonal σ)ᵀ) * S := by
        have h1 := projMat_mul_orthogonal (G * (Matrix.diagonal σ)ᵀ) hSS
        rw [hS_tr] at h1
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, h1]
      rw [hmat, Matrix.diagonal_transpose]
      dsimp only [S]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [s, hrj.symm]
    simp_rw [hpt]; rw [integral_neg]; rfl
  linarith
private lemma diagProjExpect_diag_perm {k n : ℕ} (σ : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    diagProjExpect k n σ (π j) (π j) =
      ∫ G, projMat (G * (Matrix.diagonal (σ ∘ π))ᵀ) j j ∂(stdGaussianMatrix k n) := by
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l ↦ if π i = l then 1 else 0
  have hTT : Tᵀ * T = 1 := by
    ext i l; simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, boole_mul]
    rw [Finset.sum_eq_single (π.symm i)]
    · simp
    · intro b _ hb
      have hne : π b ≠ i := fun h ↦ hb ((Equiv.symm_apply_eq π).mpr h.symm).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTT_tr : T * Tᵀ = 1 := by
    ext i l; simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, boole_mul]
    rw [Finset.sum_eq_single (π i)]
    · simp [π.injective.eq_iff, eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : T * (Matrix.diagonal σ)ᵀ * Tᵀ = (Matrix.diagonal (σ ∘ π))ᵀ := by
    ext a b
    simp only [T, Matrix.diagonal_transpose, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Function.comp_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hab : a = b <;> simp [hab, π.injective.eq_iff, eq_comm]
  have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := k) (R := T) hTT
  have him := integral_map (μ := stdGaussianMatrix k n) hmp.measurable.aemeasurable
    (measurable_projMat_mul_const (Matrix.diagonal σ)ᵀ (π j) (π j)).aestronglyMeasurable
  rw [hmp.map_eq] at him
  dsimp only [diagProjExpect, expectedGaussianProj, Matrix.of_apply]
  refine him.trans (integral_congr_ae (ae_of_all _ fun G ↦ ?_))
  have hmat : projMat ((G * T) * (Matrix.diagonal σ)ᵀ) =
      Tᵀ * projMat (G * (Matrix.diagonal (σ ∘ π))ᵀ) * T := by
    have hassoc : (G * T) * (Matrix.diagonal σ)ᵀ = (G * (Matrix.diagonal (σ ∘ π))ᵀ) * T := by
      calc (G * T) * (Matrix.diagonal σ)ᵀ
          = G * (T * (Matrix.diagonal σ)ᵀ * 1) := by rw [Matrix.mul_one, Matrix.mul_assoc]
        _ = G * (T * (Matrix.diagonal σ)ᵀ * (Tᵀ * T)) := by rw [hTT]
        _ = (G * (T * (Matrix.diagonal σ)ᵀ * Tᵀ)) * T := by simp only [Matrix.mul_assoc]
        _ = (G * (Matrix.diagonal (σ ∘ π))ᵀ) * T := by rw [hconj]
    have h1 := projMat_mul_orthogonal (G * (Matrix.diagonal (σ ∘ π))ᵀ) (U := Tᵀ)
      (by simpa using hTT_tr)
    rw [Matrix.transpose_transpose] at h1; exact hassoc ▸ h1
  dsimp only; rw [hmat]
  simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, π.injective.eq_iff,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite,
    mul_one, mul_zero]
end SVDReduction
/-! ### 4. Sherman–Morrison rank-1 formula, swap monotonicity, and symmetrization bound -/
section ShermanMorrisonAndSymmetrization
private lemma mulVec_vecMulVec_self {k : ℕ} (z x : Fin k → ℝ) :
    Matrix.vecMulVec z z *ᵥ x = (dotProduct z x) • z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring
private lemma sherman_morrison_rankOne_dotProduct {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (z : Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (M + c • Matrix.vecMulVec z z).PosDef ∧
      c * dotProduct z ((M + c • Matrix.vecMulVec z z)⁻¹ *ᵥ z) =
        (c * dotProduct z (M⁻¹ *ᵥ z)) / (1 + c * dotProduct z (M⁻¹ *ᵥ z)) := by
  have hposDef : (M + c • Matrix.vecMulVec z z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM.isHermitian.add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_vecMulVec]), fun x hx ↦ ?_⟩
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm z x]
    have h1 := hM.dotProduct_mulVec_pos hx
    simp only [star_trivial] at h1
    nlinarith [sq_nonneg (dotProduct z x)]
  refine ⟨hposDef, ?_⟩
  set q : ℝ := dotProduct z (M⁻¹ *ᵥ z)
  have hq : 0 ≤ q := by
    simpa only [q, star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hden : 0 < 1 + c * q := by positivity
  let v : Fin k → ℝ := (1 + c * q)⁻¹ • (M⁻¹ *ᵥ z)
  have hMv : (M + c • Matrix.vecMulVec z z) *ᵥ v = z := by
    dsimp only [v]
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_self, smul_smul]
    have hcomb : z + (c * dotProduct z (M⁻¹ *ᵥ z)) • z = (1 + c * q) • z := by
      ext i; simp [q]; ring
    rw [hcomb, smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
  have hinv_z : (M + c • Matrix.vecMulVec z z)⁻¹ *ᵥ z = v := by
    have h1 := congrArg ((M + c • Matrix.vecMulVec z z)⁻¹ *ᵥ ·) hMv.symm
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hposDef.isUnit), Matrix.one_mulVec] at h1
  rw [hinv_z]
  dsimp only [v]
  rw [dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
  ring
private def leaveColGram {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ) (σ : Fin n → ℝ) (j : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ i ∈ Finset.univ.erase j, (σ i ^ 2) • Matrix.vecMulVec (fun a ↦ G a i) (fun a ↦ G a i)
private lemma gram_diag_eq_leaveColGram_add {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ)
    (σ : Fin n → ℝ) (j : Fin n) :
    (G * Matrix.diagonal σ) * (G * Matrix.diagonal σ)ᵀ =
      leaveColGram G σ j +
        (σ j ^ 2) • Matrix.vecMulVec (fun a ↦ G a j) (fun a ↦ G a j) := by
  ext a b
  rw [Matrix.mul_apply]
  have hsum : ∑ l : Fin n, (G * Matrix.diagonal σ) a l * (G * Matrix.diagonal σ)ᵀ l b =
      ∑ l : Fin n, (σ l ^ 2) * (G a l * G b l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [leaveColGram, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring
private lemma projMat_diag_eq_shermanMorrison {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ)
    (σ : Fin n → ℝ) (j : Fin n) (hMj : (leaveColGram G σ j).PosDef) :
    projMat (G * Matrix.diagonal σ) j j =
      (σ j ^ 2 * dotProduct (fun a ↦ G a j) ((leaveColGram G σ j)⁻¹ *ᵥ (fun a ↦ G a j))) /
        (1 + σ j ^ 2 * dotProduct (fun a ↦ G a j) ((leaveColGram G σ j)⁻¹ *ᵥ (fun a ↦ G a j))) := by
  obtain ⟨hgram, hsm⟩ := sherman_morrison_rankOne_dotProduct hMj (fun a ↦ G a j) (sq_nonneg (σ j))
  rw [← gram_diag_eq_leaveColGram_add G σ j] at hgram hsm
  have hpinv := (pinv_eq_of_posDef_mul_transpose hgram).2.1
  have hentry : projMat (G * Matrix.diagonal σ) j j =
      σ j ^ 2 * dotProduct (fun a ↦ G a j)
        (((G * Matrix.diagonal σ) * (G * Matrix.diagonal σ)ᵀ)⁻¹ *ᵥ (fun a ↦ G a j)) := by
    simp only [projMat, hpinv, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsymm_ab := congrFun (congrFun hgram.isHermitian.inv.isSymm.eq a) b
    simp only [Matrix.transpose_apply, Matrix.mul_assoc] at hsymm_ab; rw [hsymm_ab]; ring
  rw [hentry, hsm]
private lemma posDef_leaveColGram_of_one {k n : ℕ} {G : Matrix (Fin k) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i) (j : Fin n)
    (h1 : (leaveColGram G (fun _ ↦ 1) j).PosDef) :
    (leaveColGram G σ j).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [leaveColGram, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec]
  · have hpos0 : 0 < dotProduct x (leaveColGram G (fun _ ↦ 1) j *ᵥ x) := by
      simpa only [star_trivial] using h1.dotProduct_mulVec_pos hx
    have hexp : dotProduct x (leaveColGram G σ j *ᵥ x) =
        ∑ i ∈ Finset.univ.erase j, (σ i) ^ 2 * (dotProduct (fun a ↦ G a i) x) ^ 2 := by
      simp only [leaveColGram, Matrix.sum_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_self]
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm x]; ring
    have hexp0 : dotProduct x (leaveColGram G (fun _ ↦ 1) j *ᵥ x) =
        ∑ i ∈ Finset.univ.erase j, (dotProduct (fun a ↦ G a i) x) ^ 2 := by
      simp only [leaveColGram, Matrix.sum_mulVec, mulVec_vecMulVec_self, one_pow, one_smul]
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm x]; ring
    have hex_ne : ∃ i ∈ Finset.univ.erase j, dotProduct (fun a ↦ G a i) x ≠ 0 := by
      by_contra hall; push Not at hall
      rw [hexp0, Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]] at hpos0
      exact lt_irrefl 0 hpos0
    obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex_ne
    rw [star_trivial, hexp]
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, hi₀_mem, mul_pos (sq_pos_of_pos (hσ _)) (sq_pos_of_ne_zero hi₀)⟩
private lemma ae_posDef_leaveColGram {k n : ℕ} (hkn : k < n) {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i) (j : Fin n) :
    ∀ᵐ G ∂stdGaussianMatrix k n, (leaveColGram G σ j).PosDef := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hkr : k ≤ r := by omega
  let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove j, Fin.succAbove_right_injective⟩
  let dropCol : Matrix (Fin k) (Fin (r + 1)) ℝ → Matrix (Fin k) (Fin r) ℝ :=
    fun G ↦ G.submatrix id emb
  have hdrop_mp :
      MeasurePreserving dropCol (stdGaussianMatrix k (r + 1)) (stdGaussianMatrix k r) := by
    let R : Matrix (Fin (r + 1)) (Fin r) ℝ := Matrix.of fun i l ↦ if emb l = i then 1 else 0
    have hRR : Rᵀ * R = 1 := by
      ext a b
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        boole_mul]
      rw [Finset.sum_eq_single (emb a)]
      · simp [emb.injective.eq_iff, eq_comm]
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdrop_eq : dropCol = fun G ↦ G * R := by
      funext G; ext a l
      simp only [dropCol, R, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.of_apply,
        mul_boole]
      rw [Finset.sum_eq_single (emb l)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdrop_eq]; exact measurePreserving_mul_right_stdGaussianMatrix hRR
  filter_upwards [hdrop_mp.quasiMeasurePreserving.ae
    (ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := r) hkr)] with G hG
  refine posDef_leaveColGram_of_one hσ j ?_
  have hgram_eq : leaveColGram G (fun _ ↦ 1) j = dropCol G * (dropCol G)ᵀ := by
    have hmap_eq : Finset.univ.erase j = Finset.univ.map emb := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_map, emb]
      exact (Fin.exists_succAbove_eq_iff).symm
    ext a b
    simp only [leaveColGram, hmap_eq, Finset.sum_map, one_pow,
      one_smul, Matrix.sum_apply, Matrix.vecMulVec_apply, dropCol, Matrix.mul_apply,
      Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
  rwa [hgram_eq]
/-- Swap Loewner monotonicity of diagonal entries of `diagProjExpect k n σ`. -/
theorem diagProjExpect_diag_antitone {k n : ℕ} (hkn : k < n) {σ : Fin n → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ) :
    Antitone (fun i : Fin n ↦ diagProjExpect k n σ i i) := by
  intro a b hab
  dsimp only
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hdb : diagProjExpect k n σ b b =
      ∫ G, projMat (G * (Matrix.diagonal (σ ∘ τ))ᵀ) a a ∂(stdGaussianMatrix k n) := by
    simpa [τ] using diagProjExpect_diag_perm σ τ a
  rw [hdb]
  refine integral_mono_ae
    (integrable_projMat_mul_transpose k n (Matrix.diagonal (σ ∘ τ)) a a)
    (integrable_projMat_mul_transpose k n (Matrix.diagonal σ) a a) ?_
  filter_upwards [ae_posDef_leaveColGram hkn hσ_pos a,
    ae_posDef_leaveColGram hkn (fun i ↦ hσ_pos (τ i)) a] with G hMa hMa'
  rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose,
    projMat_diag_eq_shermanMorrison G (σ ∘ τ) a hMa',
    projMat_diag_eq_shermanMorrison G σ a hMa]
  set z : Fin k → ℝ := fun r ↦ G r a
  set q : ℝ := dotProduct z ((leaveColGram G σ a)⁻¹ *ᵥ z)
  set q' : ℝ := dotProduct z ((leaveColGram G (σ ∘ τ) a)⁻¹ *ᵥ z)
  have hq_nn : 0 ≤ q := by
    have h := hMa.inv.posSemidef.dotProduct_mulVec_nonneg z
    simp only [star_trivial] at h; exact h
  have hq'_nn : 0 ≤ q' := by
    have h := hMa'.inv.posSemidef.dotProduct_mulVec_nonneg z
    simp only [star_trivial] at h; exact h
  have hM_le : leaveColGram G σ a ≤ leaveColGram G (σ ∘ τ) a := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMa'.isHermitian.sub hMa.isHermitian, fun x ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    simp only [leaveColGram, Matrix.sum_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_self,
      Function.comp_apply]
    rw [dotProduct_sum, dotProduct_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm x]
    refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg (dotProduct (fun a ↦ G a i) x))
    by_cases hib : i = b
    · subst hib; rw [Equiv.swap_apply_right]
      exact pow_le_pow_left₀ (hσ_pos i).le (hσ_anti hlt.le) 2
    · rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hi).1 hib]
  have hq'_le_q : q' ≤ q := by
    set u : Fin k → ℝ := (leaveColGram G σ a)⁻¹ *ᵥ z
    set v : Fin k → ℝ := (leaveColGram G (σ ∘ τ) a)⁻¹ *ᵥ z
    have hAu : leaveColGram G σ a *ᵥ u = z := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec]
      have h1 : leaveColGram G σ a * (leaveColGram G σ a)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMa.isUnit)
      rw [h1, Matrix.one_mulVec]
    have hBv : leaveColGram G (σ ∘ τ) a *ᵥ v = z := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec]
      have h1 : leaveColGram G (σ ∘ τ) a * (leaveColGram G (σ ∘ τ) a)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMa'.isUnit)
      rw [h1, Matrix.one_mulVec]
    have hq_eq : q = dotProduct u z := dotProduct_comm z u
    have hq'_eq : q' = dotProduct v z := dotProduct_comm z v
    have hsymm_uv : dotProduct u (leaveColGram G σ a *ᵥ v) = dotProduct v z := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMa.isHermitian.isSymm.eq, hAu,
        dotProduct_comm]
    have hterm1 : 0 ≤ dotProduct (u - v) (leaveColGram G σ a *ᵥ (u - v)) := by
      have h := hMa.posSemidef.dotProduct_mulVec_nonneg (u - v)
      simp only [star_trivial] at h; exact h
    have hterm2 : 0 ≤ dotProduct v ((leaveColGram G (σ ∘ τ) a - leaveColGram G σ a) *ᵥ v) := by
      have h := (Matrix.le_iff.mp hM_le).dotProduct_mulVec_nonneg v
      simp only [star_trivial] at h; exact h
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_uv, hAu] at hterm1
    rw [Matrix.sub_mulVec, dotProduct_sub, hBv] at hterm2
    linarith
  have hσ_le : (σ (τ a)) ^ 2 ≤ (σ a) ^ 2 := by
    rw [show τ a = b from Equiv.swap_apply_left a b]
    exact pow_le_pow_left₀ (hσ_pos b).le (hσ_anti hlt.le) 2
  have hnum_le : (σ (τ a)) ^ 2 * q' ≤ (σ a) ^ 2 * q :=
    mul_le_mul hσ_le hq'_le_q hq'_nn (sq_nonneg _)
  simp only [Function.comp_apply]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
private lemma variational_one_div_one_add_quadForm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) (z v : Fin k → ℝ) :
    1 / (1 + c * dotProduct z (M⁻¹ *ᵥ z)) ≤
      (1 - dotProduct z v) ^ 2 + c⁻¹ * dotProduct v (M *ᵥ v) := by
  set q : ℝ := dotProduct z (M⁻¹ *ᵥ z)
  have hq : 0 ≤ q := by
    simpa only [q, star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hden : 0 < 1 + c * q := by positivity
  let v₀ : Fin k → ℝ := (c / (1 + c * q)) • (M⁻¹ *ᵥ z)
  let w : Fin k → ℝ := v - v₀
  have hv : v = v₀ + w := (add_sub_cancel v₀ v).symm
  have hMv₀ : M *ᵥ v₀ = (c / (1 + c * q)) • z := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]
  have hzv₀ : dotProduct z v₀ = c * q / (1 + c * q) := by
    dsimp only [v₀, q]; rw [dotProduct_smul, smul_eq_mul]; ring
  have hv₀Mv₀ : dotProduct v₀ (M *ᵥ v₀) = (c / (1 + c * q)) ^ 2 * q := by
    rw [hMv₀, dotProduct_smul, smul_eq_mul]
    dsimp only [v₀, q]; rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (M⁻¹ *ᵥ z) z]; ring
  have hsymm : dotProduct v₀ (M *ᵥ w) = dotProduct w (M *ᵥ v₀) := by
    rw [dotProduct_comm v₀ (M *ᵥ w), dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hM.isHermitian.isSymm.eq]
  have hexp : (1 - dotProduct z v) ^ 2 + c⁻¹ * dotProduct v (M *ᵥ v) =
      1 / (1 + c * q) + ((dotProduct z w) ^ 2 + c⁻¹ * dotProduct w (M *ᵥ w)) := by
    rw [hv, dotProduct_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hzv₀, hv₀Mv₀, hsymm, hMv₀, dotProduct_smul, smul_eq_mul, dotProduct_comm w z]
    field_simp [hc.ne', hden.ne']; ring
  rw [hexp]
  have hw_nn : 0 ≤ (dotProduct z w) ^ 2 + c⁻¹ * dotProduct w (M *ᵥ w) := by
    have h1 : 0 ≤ dotProduct w (M *ᵥ w) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg w
    positivity
  linarith
private lemma convex_quadForm_div_one_add {k : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin k) (Fin k) ℝ) (hM : ∀ i, (M i).PosDef)
    (θ : ι → ℝ) (hθ_nn : ∀ i, 0 ≤ θ i) (hθ_sum : ∑ i, θ i = 1)
    {c : ℝ} (hc : 0 < c) (z : Fin k → ℝ) :
    let M_avg := ∑ i, θ i • M i
    (c * dotProduct z (M_avg⁻¹ *ᵥ z)) / (1 + c * dotProduct z (M_avg⁻¹ *ᵥ z)) ≤
      ∑ i, θ i * ((c * dotProduct z ((M i)⁻¹ *ᵥ z)) / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) := by
  intro M_avg
  have hM_avg : M_avg.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [M_avg, Matrix.transpose_sum, Matrix.transpose_smul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (θ i • ·) (hM i).isHermitian.isSymm.eq
    · simp only [M_avg, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hex : ∃ i₀ : ι, 0 < θ i₀ := by
        by_contra hall; push Not at hall
        have hle0 : ∑ i, θ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have h1 := (hM i).posSemidef.dotProduct_mulVec_nonneg x
        simp only [star_trivial] at h1; exact mul_nonneg (hθ_nn i) h1
      · have h1 := (hM i₀).dotProduct_mulVec_pos hx
        simp only [star_trivial] at h1; exact mul_pos hi₀ h1
  set q_avg : ℝ := dotProduct z (M_avg⁻¹ *ᵥ z)
  have hq_avg : 0 ≤ q_avg := by
    simpa only [q_avg, star_trivial] using hM_avg.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hden_avg : 0 < 1 + c * q_avg := by positivity
  let v₀ : Fin k → ℝ := (c / (1 + c * q_avg)) • (M_avg⁻¹ *ᵥ z)
  have hMv₀ : M_avg *ᵥ v₀ = (c / (1 + c * q_avg)) • z := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M_avg ((Matrix.isUnit_iff_isUnit_det M_avg).mp hM_avg.isUnit),
      Matrix.one_mulVec]
  have hzv₀ : dotProduct z v₀ = c * q_avg / (1 + c * q_avg) := by
    dsimp only [v₀, q_avg]; rw [dotProduct_smul, smul_eq_mul]; ring
  have hv₀_eq : (1 - dotProduct z v₀) ^ 2 + c⁻¹ * dotProduct v₀ (M_avg *ᵥ v₀) =
      1 / (1 + c * q_avg) := by
    rw [hMv₀, hzv₀, dotProduct_smul, smul_eq_mul, dotProduct_comm v₀ z, hzv₀]
    field_simp [hc.ne', hden_avg.ne']; ring
  have hsum_one_div : ∑ i, θ i * (1 / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) ≤
      1 / (1 + c * q_avg) := by
    calc ∑ i, θ i * (1 / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z)))
        ≤ ∑ i, θ i * ((1 - dotProduct z v₀) ^ 2 + c⁻¹ * dotProduct v₀ ((M i) *ᵥ v₀)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (variational_one_div_one_add_quadForm (hM i) hc z v₀)
              (hθ_nn i)
      _ = (∑ i, θ i) * (1 - dotProduct z v₀) ^ 2 +
            c⁻¹ * dotProduct v₀ ((∑ i, θ i • M i) *ᵥ v₀) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Matrix.sum_mulVec,
            dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 / (1 + c * q_avg) := by rw [hθ_sum, one_mul]; exact hv₀_eq
  have hcomp_id : ∀ x : ℝ, 0 ≤ x → c * x / (1 + c * x) = 1 - 1 / (1 + c * x) := by
    intro x hx
    have hd : 0 < 1 + c * x := by positivity
    field_simp [hd.ne']; ring
  rw [hcomp_id q_avg hq_avg]
  have hrhs_eq : ∑ i, θ i * ((c * dotProduct z ((M i)⁻¹ *ᵥ z)) /
        (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) =
      1 - ∑ i, θ i * (1 / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) := by
    have hterm (i : ι) :
        θ i * ((c * dotProduct z ((M i)⁻¹ *ᵥ z)) / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) =
          θ i - θ i * (1 / (1 + c * dotProduct z ((M i)⁻¹ *ᵥ z))) := by
      have hqi : 0 ≤ dotProduct z ((M i)⁻¹ *ᵥ z) := by
        simpa only [star_trivial] using (hM i).inv.posSemidef.dotProduct_mulVec_nonneg z
      rw [hcomp_id _ hqi]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, hθ_sum]
  rw [hrhs_eq]
  linarith
private lemma diagProjExpect_isotropic_eq_div {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    diagProjExpect k n (fun _ ↦ 1) i i = (k : ℝ) / (n : ℝ) := by
  have hall_eq : ∀ j : Fin n,
      diagProjExpect k n (fun _ ↦ 1) j j = diagProjExpect k n (fun _ ↦ 1) i i := fun j ↦ by
    have h := diagProjExpect_diag_perm (k := k) (fun _ : Fin n ↦ (1 : ℝ)) (Equiv.swap i j) j
    rw [Equiv.swap_apply_right] at h; exact h.symm
  have hae_tr : ∀ᵐ G ∂stdGaussianMatrix k n,
      (projMat (G * (Matrix.diagonal fun _ : Fin n ↦ (1 : ℝ))ᵀ)).trace = (k : ℝ) := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hkn.le] with G hG
    rw [Matrix.diagonal_transpose, Matrix.diagonal_one, Matrix.mul_one, projMat,
      (pinv_eq_of_posDef_mul_transpose hG).2.1, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
      Matrix.trace_one, Fintype.card_fin]
  have hsum_tr : ∑ j : Fin n, diagProjExpect k n (fun _ ↦ 1) j j = (k : ℝ) := by
    dsimp only [diagProjExpect, expectedGaussianProj, Matrix.of_apply]
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      integrable_projMat_mul_transpose k n (Matrix.diagonal fun _ ↦ 1) j j]
    change ∫ a, (projMat (a * (Matrix.diagonal fun _ : Fin n ↦ (1 : ℝ))ᵀ)).trace
      ∂(stdGaussianMatrix k n) = (k : ℝ)
    rw [integral_congr_ae hae_tr, integral_const]; simp
  simp_rw [hall_eq] at hsum_tr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_tr
  rw [eq_div_iff (by exact_mod_cast (by omega : n ≠ 0)), mul_comm]; exact hsum_tr
/-- **Core lower bound on the smallest diagonal entry (`diagProjExpect_last_ge`, Term 1)**. -/
theorem diagProjExpect_last_ge {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {σ : Fin n → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ) :
    gaussianRBKRateConst n k *
        ((k : ℝ) * (σ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) ^ 2 /
          ∑ i : Fin n, (σ i) ^ 2) ≤
      diagProjExpect k n σ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hkr : k ≤ r := by omega
  let j_last : Fin (r + 1) := Fin.last r
  rw [show (⟨r + 1 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (r + 1)) = j_last by
    ext; simp [j_last]]
  let S_init : ℝ := ∑ i : Fin r, (σ (Fin.castSucc i)) ^ 2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hS_init_pos : 0 < S_init :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hσ_pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let σ_bar_sq : ℝ := S_init / (r : ℝ)
  have hσ_bar_pos : 0 < σ_bar_sq := div_pos hS_init_pos hr_pos
  have hσ_bar_ge : (σ j_last) ^ 2 ≤ σ_bar_sq := by
    rw [le_div_iff₀ hr_pos]
    have hsum_ge : ∑ i : Fin r, (σ j_last) ^ 2 ≤ S_init :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (hσ_pos j_last).le (hσ_anti (Fin.le_last (Fin.castSucc i))) 2
    simpa [S_init, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm] using hsum_ge
  let c₀ : ℝ := (σ j_last) ^ 2 / σ_bar_sq
  have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_pos (hσ_pos j_last)) hσ_bar_pos
  have hc₀_le_one : c₀ ≤ 1 := (div_le_one hσ_bar_pos).mpr hσ_bar_ge
  let liftPerm : Equiv.Perm (Fin r) → Equiv.Perm (Fin (r + 1)) := fun π ↦
    { toFun := Fin.lastCases j_last (fun i ↦ Fin.castSucc (π i))
      invFun := Fin.lastCases j_last (fun i ↦ Fin.castSucc (π.symm i))
      left_inv := fun x ↦ Fin.lastCases (by simp [j_last]) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.lastCases (by simp [j_last]) (fun i ↦ by simp) x }
  have hlift_last (π : Equiv.Perm (Fin r)) : liftPerm π j_last = j_last := by
    simp [liftPerm, j_last]
  have hlift_cast (π : Equiv.Perm (Fin r)) (i : Fin r) :
      liftPerm π (Fin.castSucc i) = Fin.castSucc (π i) := by simp [liftPerm]
  have hperm_eq (π : Equiv.Perm (Fin r)) :
      diagProjExpect k (r + 1) σ j_last j_last =
        ∫ G, projMat (G * (Matrix.diagonal (σ ∘ liftPerm π))ᵀ) j_last j_last
          ∂(stdGaussianMatrix k (r + 1)) := by
    have h := diagProjExpect_diag_perm (k := k) σ (liftPerm π) j_last; rwa [hlift_last] at h
  let N_perm : ℝ := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)
  have hN_pos : 0 < N_perm := Nat.cast_pos.mpr Fintype.card_pos
  have havg_eq : diagProjExpect k (r + 1) σ j_last j_last =
      ∫ G, N_perm⁻¹ * ∑ π : Equiv.Perm (Fin r),
        projMat (G * (Matrix.diagonal (σ ∘ liftPerm π))ᵀ) j_last j_last
        ∂(stdGaussianMatrix k (r + 1)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦
      integrable_projMat_mul_transpose k (r + 1) (Matrix.diagonal (σ ∘ liftPerm π)) j_last j_last]
    simp_rw [← hperm_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  have hperm_sq_avg (i : Fin r) :
      N_perm⁻¹ * ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π i))) ^ 2 = σ_bar_sq := by
    let idx0 : Fin r := ⟨0, by omega⟩
    have hconst (j : Fin r) : ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π j))) ^ 2 =
        ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π idx0))) ^ 2 :=
      Fintype.sum_bijective (Equiv.mulRight (Equiv.swap j idx0))
        (Equiv.bijective _) _ _ fun π ↦ by simp
    have hsum_all : (r : ℝ) * ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π idx0))) ^ 2 =
        N_perm * S_init := by
      calc (r : ℝ) * ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π idx0))) ^ 2
          = ∑ j : Fin r, ∑ π : Equiv.Perm (Fin r), (σ (Fin.castSucc (π j))) ^ 2 := by
            simp_rw [hconst]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ π : Equiv.Perm (Fin r), ∑ j : Fin r, (σ (Fin.castSucc (π j))) ^ 2 := Finset.sum_comm
        _ = ∑ π : Equiv.Perm (Fin r), S_init :=
            Finset.sum_congr rfl fun π _ ↦ Fintype.sum_bijective π π.bijective _ _ fun _ ↦ rfl
        _ = N_perm * S_init := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst i, inv_mul_eq_div, div_eq_iff hN_pos.ne']
    dsimp only [σ_bar_sq]; field_simp [hr_pos.ne']; linarith
  let σ_iso : Fin (r + 1) → ℝ := fun _ ↦ 1
  have hae_pt : ∀ᵐ G ∂stdGaussianMatrix k (r + 1),
      c₀ * projMat (G * (Matrix.diagonal σ_iso)ᵀ) j_last j_last ≤
        N_perm⁻¹ * ∑ π : Equiv.Perm (Fin r),
          projMat (G * (Matrix.diagonal (σ ∘ liftPerm π))ᵀ) j_last j_last := by
    filter_upwards [ae_posDef_leaveColGram hkn (fun _ ↦ zero_lt_one) j_last] with G hM_iso
    have hM_perm (π : Equiv.Perm (Fin r)) : (leaveColGram G (σ ∘ liftPerm π) j_last).PosDef :=
      posDef_leaveColGram_of_one (fun i ↦ hσ_pos _) j_last hM_iso
    have hM_avg_eq :
        (∑ π : Equiv.Perm (Fin r), N_perm⁻¹ • leaveColGram G (σ ∘ liftPerm π) j_last) =
          σ_bar_sq • leaveColGram G σ_iso j_last := by
      have herase_eq : Finset.univ.erase j_last = Finset.univ.map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]
        exact ⟨fun hi ↦ Fin.exists_castSucc_eq.mpr hi, fun ⟨l, hl⟩ ↦ hl ▸ Fin.castSucc_ne_last l⟩
      simp only [leaveColGram, herase_eq, Finset.sum_map, Fin.coe_castSuccEmb,
        Function.comp_apply, hlift_cast, σ_iso, one_pow, one_smul]
      simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [smul_smul]; rw [← Finset.sum_smul, ← Finset.mul_sum, hperm_sq_avg i]
    rw [Matrix.diagonal_transpose, projMat_diag_eq_shermanMorrison G σ_iso j_last hM_iso]
    simp_rw [Matrix.diagonal_transpose,
      fun π ↦ projMat_diag_eq_shermanMorrison G (σ ∘ liftPerm π) j_last (hM_perm π),
      Function.comp_apply, hlift_last]
    have hconv := convex_quadForm_div_one_add
      (fun π : Equiv.Perm (Fin r) ↦ leaveColGram G (σ ∘ liftPerm π) j_last) hM_perm
      (fun _ ↦ N_perm⁻¹) (fun _ ↦ inv_nonneg.mpr hN_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne'])
      (sq_pos_of_pos (hσ_pos j_last)) (fun a ↦ G a j_last)
    dsimp only at hconv; rw [hM_avg_eq] at hconv
    have hsmul_inv : (σ_bar_sq • leaveColGram G σ_iso j_last)⁻¹ =
        σ_bar_sq⁻¹ • (leaveColGram G σ_iso j_last)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ_bar_pos.ne', one_smul,
        Matrix.mul_nonsing_inv (leaveColGram G σ_iso j_last)
          ((Matrix.isUnit_iff_isUnit_det _).mp hM_iso.isUnit)]
    rw [hsmul_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hconv
    set q₀ : ℝ := dotProduct (fun a ↦ G a j_last) ((leaveColGram G σ_iso j_last)⁻¹ *ᵥ
      (fun a ↦ G a j_last))
    have hq₀ : 0 ≤ q₀ := by
      simpa only [q₀, star_trivial] using hM_iso.inv.posSemidef.dotProduct_mulVec_nonneg _
    rw [show (σ j_last) ^ 2 * (σ_bar_sq⁻¹ * q₀) = c₀ * q₀ by
      dsimp only [c₀, div_eq_mul_inv]; ring] at hconv
    simp only [σ_iso, one_pow, one_mul, ← Finset.mul_sum] at hconv ⊢
    have hmono : c₀ * (q₀ / (1 + q₀)) ≤ (c₀ * q₀) / (1 + c₀ * q₀) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hc₀_pos.le hq₀, mul_nonneg (sub_nonneg.mpr hc₀_le_one) hq₀]
    exact hmono.trans hconv
  have hmono_int := integral_mono_ae
    ((integrable_projMat_mul_transpose k (r + 1)
      (Matrix.diagonal σ_iso) j_last j_last).const_mul c₀)
    ((integrable_finsetSum Finset.univ fun π _ ↦
      integrable_projMat_mul_transpose k (r + 1) (Matrix.diagonal (σ ∘ liftPerm π))
        j_last j_last).const_mul N_perm⁻¹) hae_pt
  rw [integral_const_mul, ← havg_eq] at hmono_int
  change c₀ * diagProjExpect k (r + 1) (fun _ ↦ 1) j_last j_last ≤
    diagProjExpect k (r + 1) σ j_last j_last at hmono_int
  rw [diagProjExpect_isotropic_eq_div hk hkn j_last] at hmono_int
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hc₀_mul : c₀ * ((k : ℝ) / ((r + 1 : ℕ) : ℝ)) =
      (1 - (((r + 1 : ℕ) : ℝ))⁻¹) * ((k : ℝ) * (σ j_last) ^ 2 / S_init) := by
    dsimp only [c₀, σ_bar_sq]
    have h1sub : 1 - (((r + 1 : ℕ) : ℝ))⁻¹ = (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hr1_pos.ne']; ring
    rw [h1sub]; field_simp [hS_init_pos.ne', hr_pos.ne', hr1_pos.ne']
  have h1sub_nn : 0 ≤ 1 - (((r + 1 : ℕ) : ℝ))⁻¹ := by
    have h2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r + 1)
    have hinv : (((r + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hfrac_le : (k : ℝ) * (σ j_last) ^ 2 / ∑ i : Fin (r + 1), (σ i) ^ 2 ≤
      (k : ℝ) * (σ j_last) ^ 2 / S_init :=
    div_le_div_of_nonneg_left (by positivity) hS_init_pos
      (by rw [Fin.sum_univ_castSucc]; linarith [sq_nonneg (σ j_last)])
  calc gaussianRBKRateConst (r + 1) k *
          ((k : ℝ) * (σ j_last) ^ 2 / ∑ i : Fin (r + 1), (σ i) ^ 2)
      ≤ (1 - (((r + 1 : ℕ) : ℝ))⁻¹) * ((k : ℝ) * (σ j_last) ^ 2 / S_init) :=
        mul_le_mul (gaussianRBKRateConst_le_one_sub_inv hk hkn) hfrac_le (by positivity) h1sub_nn
    _ = c₀ * ((k : ℝ) / ((r + 1 : ℕ) : ℝ)) := hc₀_mul.symm
    _ ≤ diagProjExpect k (r + 1) σ j_last j_last := hmono_int
end ShermanMorrisonAndSymmetrization
/-! ### 5. Tail-subspace projection reduction (Term 2) and main theorems -/
section TailProjectionAndMain
private lemma exists_isometry_ker_transpose {k m k' : ℕ} (hmk : m + k' ≤ k)
    (B : Matrix (Fin k) (Fin m) ℝ) :
    ∃ Q : Matrix (Fin k) (Fin k') ℝ, Qᵀ * Q = 1 ∧ Qᵀ * B = 0 := by
  let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Bᵀ.toEuclideanLin
  have hrank_null := LinearMap.finrank_range_add_finrank_ker T
  rw [finrank_euclideanSpace, Fintype.card_fin] at hrank_null
  have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by rw [finrank_euclideanSpace, Fintype.card_fin])
  have hker_ge : k' ≤ Module.finrank ℝ (LinearMap.ker T) := by omega
  let b := stdOrthonormalBasis ℝ (LinearMap.ker T)
  let emb : Fin k' ↪ Fin (Module.finrank ℝ (LinearMap.ker T)) := Fin.castLEEmb hker_ge
  let Q : Matrix (Fin k) (Fin k') ℝ := Matrix.of fun i l ↦ (b (emb l)).1 i
  refine ⟨Q, ?_, ?_⟩
  · ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth : inner ℝ (b (emb c)) (b (emb a)) = if emb c = emb a then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal (emb c) (emb a)
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      emb.injective.eq_iff, eq_comm] at horth
    exact horth.symm
  · ext l j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hj : T (b (emb l)) j = 0 := by rw [LinearMap.mem_ker.mp (b (emb l)).2]; rfl
    have hT_eq : T (b (emb l)) j = ∑ i : Fin k, Q i l * B i j := by
      change (Bᵀ *ᵥ (b (emb l)).1.ofLp) j = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, Matrix.of_apply, mul_comm]
    simp only [Matrix.transpose_apply]; rw [← hT_eq]; exact hj
private lemma projMat_zero_concat {r m n' : ℕ} (M : Matrix (Fin r) (Fin n') ℝ) (j : Fin n') :
    let Z0 : Matrix (Fin r) (Fin (m + n')) ℝ :=
      Matrix.of fun i idx ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (fun l ↦ M i l) (finSumFinEquiv.symm idx)
    projMat Z0 (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr j)) = projMat M j j := by
  intro Z0
  let P_big : Matrix (Fin (m + n')) (Fin r) ℝ :=
    Matrix.of fun a b ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (fun i ↦ M.pinv i b) (finSumFinEquiv.symm a)
  have hZ0_pinv : Z0.pinv = P_big := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hZ0P : Z0 * P_big = M * M.pinv := by
      ext i a
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
      simp [Z0, P_big]
    have hPZ0 : P_big * Z0 =
        Matrix.of fun a b ↦
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inr i, Sum.inr l => projMat M i l
          | _, _ => 0 := by
      ext a b
      rw [Matrix.mul_apply]
      cases h1 : finSumFinEquiv.symm a <;> cases h2 : finSumFinEquiv.symm b <;>
        simp [Z0, P_big, projMat, Matrix.mul_apply, h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i b
      rw [hZ0P, Matrix.mul_apply]
      cases h2 : finSumFinEquiv.symm b with
      | inl _ => simp [Z0, h2]
      | inr l =>
        have hcol : ∀ r', Z0 r' b = M r' l := fun r' ↦ by simp [Z0, h2]
        simp_rw [hcol]
        change ∑ k_1, (M * M.pinv) i k_1 * M k_1 l = M i l
        rw [← Matrix.mul_apply, Matrix.mul_pinv_mul_self M]
    · ext a c
      rw [hPZ0, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv]
      cases h1 : finSumFinEquiv.symm a with
      | inl _ => simp [P_big, h1]
      | inr i =>
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
          zero_mul, Finset.sum_const_zero, zero_add, P_big, Matrix.of_apply, h1]
        have h3 : projMat M * M.pinv = M.pinv := by
          simp only [projMat, Matrix.pinv_mul_self_mul_pinv]
        change ∑ k_1, projMat M i k_1 * M.pinv k_1 c = M.pinv i c
        rw [← Matrix.mul_apply, h3]
    · rw [hZ0P]; exact Matrix.isHermitian_mul_pinv M
    · rw [hPZ0, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]
      cases h1 : finSumFinEquiv.symm a with
      | inl _ => cases h2 : finSumFinEquiv.symm b <;> rfl
      | inr i =>
        cases h2 : finSumFinEquiv.symm b with
        | inl _ => rfl
        | inr l =>
          dsimp only
          exact (congrFun (congrFun (projMat_isSymm M).eq i) l : projMat M l i = projMat M i l)
  simp only [projMat, hZ0_pinv]
  simp [Z0, P_big, Matrix.mul_apply]
/-- **Tail-subspace lower bound (`diagProjExpect_last_ge_tail`, Term 2)**. -/
theorem diagProjExpect_last_ge_tail {k n ℓ : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hℓ : 2 ≤ ℓ) (hℓk : ℓ < k) {σ : Fin n → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ) :
    gaussianRBKRateConst n k *
        (((ℓ : ℝ) - 1) * (σ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) ^ 2 /
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2) ≤
      diagProjExpect k n σ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  let m : ℕ := k - ℓ - 2
  let n' : ℕ := n - m
  let k' : ℕ := k - m
  have hm_lt_k : m < k := by dsimp [m]; omega
  have hmn_eq : m + n' = n := by dsimp [n']; omega
  have hmk_eq : m + k' = k := by dsimp [k']; omega
  have hk'_pos : 1 ≤ k' := by dsimp [k']; omega
  have hk'_lt_n' : k' < n' := by dsimp [k', n']; omega
  let e_idx : Fin (m + n') ≃ Fin n := finCongr hmn_eq
  let σ_re : Fin (m + n') → ℝ := σ ∘ e_idx
  let σ₁ : Fin m → ℝ := fun i ↦ σ_re (finSumFinEquiv (Sum.inl i))
  let σ₂ : Fin n' → ℝ := fun j ↦ σ_re (finSumFinEquiv (Sum.inr j))
  have hσ₂_pos : ∀ j : Fin n', 0 < σ₂ j := fun j ↦ hσ_pos _
  have hσ₂_anti : Antitone σ₂ := fun a b hab ↦ hσ_anti (Nat.add_le_add_left hab m)
  let j_last_n' : Fin n' := ⟨n' - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have he_last : e_idx (finSumFinEquiv (Sum.inr j_last_n')) = j_last := by
    ext; simp [e_idx, j_last_n', j_last, n']; omega
  let splitCols : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin n') ℝ :=
    fun G ↦
      (Matrix.of fun r i ↦ G r (e_idx (finSumFinEquiv (Sum.inl i))),
       Matrix.of fun r j ↦ G r (e_idx (finSumFinEquiv (Sum.inr j))))
  let joinCols : Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin n') ℝ → Matrix (Fin k) (Fin n) ℝ :=
    fun p ↦ Matrix.of fun r idx ↦
      Sum.elim (fun i ↦ p.1 r i) (fun j ↦ p.2 r j) (finSumFinEquiv.symm (e_idx.symm idx))
  have hjoin_split (G : Matrix (Fin k) (Fin n) ℝ) : joinCols (splitCols G) = G := by
    ext r idx; simp only [joinCols, splitCols, Matrix.of_apply]
    cases h : finSumFinEquiv.symm (e_idx.symm idx) with
    | inl i =>
      have hi : e_idx (finSumFinEquiv (Sum.inl i)) = idx := by
        rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [Sum.elim_inl]; rw [hi]
    | inr j =>
      have hj : e_idx (finSumFinEquiv (Sum.inr j)) = idx := by
        rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [Sum.elim_inr]; rw [hj]
  have hsplit_join (p : Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin n') ℝ) :
      splitCols (joinCols p) = p := by
    ext r i <;> simp [splitCols, joinCols]
  have hmp_split : MeasurePreserving splitCols (stdGaussianMatrix k n)
      ((stdGaussianMatrix k m).prod (stdGaussianMatrix k n')) := by
    let e_prod : (Fin k × Fin m) ⊕ (Fin k × Fin n') ≃ Fin k × Fin n :=
      (Equiv.prodSumDistrib (Fin k) (Fin m) (Fin n')).symm.trans
        ((Equiv.refl (Fin k)).prodCongr (finSumFinEquiv.trans e_idx))
    have hcomp := ((measurePreserving_of_pi_stdGaussianMatrix k m).prod
        (measurePreserving_of_pi_stdGaussianMatrix k n')).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ ↦ gaussianReal 0 1)).comp
        (((measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e_prod).symm
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_prod)).comp
          (measurePreserving_entry_stdGaussianMatrix k n)))
    convert hcomp using 1
    funext G; refine Prod.ext ?_ ?_ <;> ext r i <;>
      simp [splitCols, e_prod, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  have hmp_join : MeasurePreserving joinCols
      ((stdGaussianMatrix k m).prod (stdGaussianMatrix k n')) (stdGaussianMatrix k n) :=
    hmp_split.symm
      { toFun := splitCols, invFun := joinCols, left_inv := hjoin_split, right_inv := hsplit_join,
        measurable_toFun := by
          refine Measurable.prodMk ?_ ?_ <;>
            exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
              Matrix.measurable_apply
        measurable_invFun := by
          refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun idx ↦ ?_
          dsimp only [Equiv.coe_fn_symm_mk, joinCols, Matrix.of_apply]
          cases finSumFinEquiv.symm (e_idx.symm idx) with
          | inl i => exact (Matrix.measurable_apply (i := r) (j := i)).comp measurable_fst
          | inr j => exact (Matrix.measurable_apply (i := r) (j := j)).comp measurable_snd }
  have hmeas_join : Measurable (fun p : Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin n') ℝ ↦
      projMat (joinCols p * (Matrix.diagonal σ)ᵀ) j_last j_last) :=
    (measurable_projMat_mul_const (Matrix.diagonal σ)ᵀ j_last j_last).comp hmp_join.measurable
  have hint_join : Integrable (fun p : Matrix (Fin k) (Fin m) ℝ × Matrix (Fin k) (Fin n') ℝ ↦
      projMat (joinCols p * (Matrix.diagonal σ)ᵀ) j_last j_last)
      ((stdGaussianMatrix k m).prod (stdGaussianMatrix k n')) :=
    Integrable.of_bound hmeas_join.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_projMat_apply_le_one _ _ _)
  have hdbl : diagProjExpect k n σ j_last j_last =
      ∫ G₁, ∫ G₂, projMat (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) j_last j_last
        ∂(stdGaussianMatrix k n') ∂(stdGaussianMatrix k m) := by
    have him := integral_map (μ := (stdGaussianMatrix k m).prod (stdGaussianMatrix k n'))
      hmp_join.measurable.aemeasurable
      (measurable_projMat_mul_const (Matrix.diagonal σ)ᵀ j_last j_last).aestronglyMeasurable
    rw [hmp_join.map_eq] at him
    exact him.trans (integral_prod _ hint_join)
  have hinner_ge (G₁ : Matrix (Fin k) (Fin m) ℝ) :
      diagProjExpect k' n' σ₂ j_last_n' j_last_n' ≤
        ∫ G₂, projMat (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) j_last j_last
          ∂(stdGaussianMatrix k n') := by
    obtain ⟨Q, hQ_orth, hQ_ann⟩ :=
      exists_isometry_ker_transpose (Nat.le_of_eq hmk_eq) (G₁ * Matrix.diagonal σ₁)
    have hmp_Q : MeasurePreserving (fun G₂ : Matrix (Fin k) (Fin n') ℝ ↦ Qᵀ * G₂)
        (stdGaussianMatrix k n') (stdGaussianMatrix k' n') :=
      measurePreserving_transpose_mul_stdGaussianMatrix hQ_orth
    have hint_G₂ : Integrable (fun G₂ : Matrix (Fin k) (Fin n') ℝ ↦
        projMat (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) j_last j_last)
        (stdGaussianMatrix k n') :=
      Integrable.of_bound
        (hmeas_join.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_projMat_apply_le_one _ _ _)
    have hint_QG₂ : Integrable (fun G₂ : Matrix (Fin k) (Fin n') ℝ ↦
        projMat ((Qᵀ * G₂) * (Matrix.diagonal σ₂)ᵀ) j_last_n' j_last_n')
        (stdGaussianMatrix k n') :=
      Integrable.of_bound
        ((measurable_projMat_mul_const (Matrix.diagonal σ₂)ᵀ j_last_n' j_last_n').comp
          hmp_Q.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_projMat_apply_le_one _ _ _)
    have hQ_eval : ∫ G₂, projMat ((Qᵀ * G₂) * (Matrix.diagonal σ₂)ᵀ) j_last_n' j_last_n'
        ∂(stdGaussianMatrix k n') = diagProjExpect k' n' σ₂ j_last_n' j_last_n' := by
      have hm := measurable_projMat_mul_const (k := k') (Matrix.diagonal σ₂)ᵀ j_last_n' j_last_n'
      have him := integral_map (μ := stdGaussianMatrix k n') hmp_Q.measurable.aemeasurable
        hm.aestronglyMeasurable
      rw [hmp_Q.map_eq] at him; exact him.symm
    rw [← hQ_eval]
    refine integral_mono hint_QG₂ hint_G₂ fun G₂ ↦ ?_
    let A := joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ
    have hLoewner := (Matrix.le_iff.mp (projMat_left_mul_le Qᵀ A)).dotProduct_mulVec_nonneg
      (Pi.single j_last (1 : ℝ))
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hLoewner
    simp only [single_dotProduct, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      Matrix.col_apply, one_mul] at hLoewner
    let T_re : Matrix (Fin (m + n')) (Fin n) ℝ := e_idx.toPEquiv.toMatrix
    have hTT_re_mul : T_re * T_reᵀ = 1 := by
      ext i j
      simp only [T_re, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e_idx i)]
      · by_cases hij : i = j <;> simp [hij, eq_comm]
      · intro b _ hb; have hne : e_idx i ≠ b := hb.symm; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let Z0 : Matrix (Fin k') (Fin (m + n')) ℝ :=
      Matrix.of fun r idx ↦
        Sum.elim (fun _ ↦ (0 : ℝ)) (fun l ↦ ((Qᵀ * G₂) * (Matrix.diagonal σ₂)ᵀ) r l)
          (finSumFinEquiv.symm idx)
    have hQA_eq : Qᵀ * A = Z0 * T_re := by
      ext r idx
      change ∑ j : Fin k, Qᵀ r j * A j idx = ∑ l : Fin (m + n'), Z0 r l * T_re l idx
      have hZr : ∑ l : Fin (m + n'), Z0 r l * T_re l idx = Z0 r (e_idx.symm idx) := by
        rw [Finset.sum_eq_single (e_idx.symm idx)]
        · simp [T_re, Equiv.toPEquiv_apply]
        · intro l _ hl
          have hne : e_idx l ≠ idx := fun h ↦ hl ((Equiv.symm_apply_eq e_idx).mpr h.symm).symm
          simp [T_re, Equiv.toPEquiv_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hZr]; dsimp only [A, Z0, Matrix.of_apply]
      cases h : finSumFinEquiv.symm (e_idx.symm idx) with
      | inl i =>
        have hi : e_idx (finSumFinEquiv (Sum.inl i)) = idx := by
          rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hann := congrFun (congrFun hQ_ann r) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hann
        simp only [Sum.elim_inl]
        have hcol : ∀ l : Fin k, (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) l idx =
            G₁ l i * σ idx := fun l ↦ by
          simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, joinCols, Matrix.of_apply,
            h, Sum.elim_inl]
        simp_rw [hcol, ← hi]
        simpa only [σ₁, σ_re, Function.comp_apply, Matrix.transpose_apply, mul_assoc] using hann
      | inr j =>
        have hj : e_idx (finSumFinEquiv (Sum.inr j)) = idx := by
          rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp only [Sum.elim_inr]
        have hcol : ∀ l : Fin k, (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) l idx =
            G₂ l j * σ idx := fun l ↦ by
          simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, joinCols, Matrix.of_apply,
            h, Sum.elim_inr]
        simp_rw [hcol, ← hj]
        simp only [σ₂, σ_re, Function.comp_apply, Matrix.diagonal_transpose,
          Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]
    have hproj_eq : projMat (Qᵀ * A) j_last j_last =
        projMat ((Qᵀ * G₂) * (Matrix.diagonal σ₂)ᵀ) j_last_n' j_last_n' := by
      have hpinv_re : (Z0 * T_re).pinv = T_reᵀ * Z0.pinv := by
        refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
        · calc (Z0 * T_re) * (T_reᵀ * Z0.pinv) * (Z0 * T_re)
              = Z0 * (T_re * T_reᵀ) * Z0.pinv * Z0 * T_re := by simp only [Matrix.mul_assoc]
            _ = Z0 * T_re := by rw [hTT_re_mul, Matrix.mul_one, Matrix.mul_pinv_mul_self]
        · calc (T_reᵀ * Z0.pinv) * (Z0 * T_re) * (T_reᵀ * Z0.pinv)
              = T_reᵀ * (Z0.pinv * Z0 * (T_re * T_reᵀ) * Z0.pinv) := by simp only [Matrix.mul_assoc]
            _ = T_reᵀ * Z0.pinv := by rw [hTT_re_mul, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
        · have h1 : (Z0 * T_re) * (T_reᵀ * Z0.pinv) = Z0 * Z0.pinv := by
            calc (Z0 * T_re) * (T_reᵀ * Z0.pinv)
                = Z0 * (T_re * T_reᵀ) * Z0.pinv := by simp only [Matrix.mul_assoc]
              _ = Z0 * Z0.pinv := by rw [hTT_re_mul, Matrix.mul_one]
          rw [h1]; exact Matrix.isHermitian_mul_pinv Z0
        · have h2 : (T_reᵀ * Z0.pinv) * (Z0 * T_re) = T_reᵀ * projMat Z0 * T_re := by
            simp only [projMat, Matrix.mul_assoc]
          rw [h2, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.transpose_transpose, (projMat_isSymm Z0).eq,
            Matrix.mul_assoc]
      rw [hQA_eq, projMat, hpinv_re, Matrix.mul_assoc]
      change (T_reᵀ * (Z0.pinv * (Z0 * T_re))) j_last j_last = _
      have hT_entry (r : Fin (m + n')) :
          T_re r j_last = if r = e_idx.symm j_last then 1 else 0 := by
        simp only [T_re, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
          Option.some.injEq, Equiv.eq_symm_apply, eq_comm]
      have hquad : (T_reᵀ * (Z0.pinv * (Z0 * T_re))) j_last j_last =
          projMat Z0 (e_idx.symm j_last) (e_idx.symm j_last) := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, hT_entry, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, mul_ite, mul_one,
          mul_zero, projMat]
      rw [hquad]
      have hidx : e_idx.symm j_last = finSumFinEquiv (Sum.inr j_last_n') := by
        rw [← he_last, Equiv.symm_apply_apply]
      rw [hidx]; exact projMat_zero_concat ((Qᵀ * G₂) * (Matrix.diagonal σ₂)ᵀ) j_last_n'
    rw [← hproj_eq]; exact hLoewner
  have houter_ge : diagProjExpect k' n' σ₂ j_last_n' j_last_n' ≤
      diagProjExpect k n σ j_last j_last := by
    rw [hdbl]
    calc diagProjExpect k' n' σ₂ j_last_n' j_last_n'
        = ∫ _ : Matrix (Fin k) (Fin m) ℝ, diagProjExpect k' n' σ₂ j_last_n' j_last_n'
            ∂(stdGaussianMatrix k m) := by simp
      _ ≤ ∫ G₁, ∫ G₂, projMat (joinCols (G₁, G₂) * (Matrix.diagonal σ)ᵀ) j_last j_last
            ∂(stdGaussianMatrix k n') ∂(stdGaussianMatrix k m) :=
          integral_mono (integrable_const _) hint_join.integral_prod_left hinner_ge
  have hcore := diagProjExpect_last_ge hk'_pos hk'_lt_n' hσ₂_pos hσ₂_anti
  have hσ₂_last : σ₂ j_last_n' = σ j_last := by
    dsimp only [σ₂, σ_re, Function.comp_apply]; rw [he_last]
  have hval (j : Fin n') : (e_idx (finSumFinEquiv (Sum.inr j))).val = j.val + m := by
    simp [e_idx, finSumFinEquiv, Nat.add_comm]
  have hsum_tail_eq : ∑ j : Fin n', (σ₂ j) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2 := by
    refine Finset.sum_bij (fun (j : Fin n') _ ↦ e_idx (finSumFinEquiv (Sum.inr j)))
      (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hval]; dsimp only [m]; omega
    · exact Sum.inr.inj (finSumFinEquiv.injective (e_idx.injective h))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hge_m : m ≤ i.val := by dsimp only [m]; omega
      refine ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; rw [hval]; dsimp only [m]; omega
  have hden_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2 := by
    rw [← hsum_tail_eq]
    exact Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hσ₂_pos j)) ⟨j_last_n', Finset.mem_univ _⟩
  have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    linarith
  have hnum_le : ((ℓ : ℝ) - 1) * (σ j_last) ^ 2 ≤ ((k' : ℝ)) * (σ₂ j_last_n') ^ 2 := by
    rw [hσ₂_last]
    have hℓ_le_k' : (ℓ : ℝ) - 1 ≤ (k' : ℝ) := by
      have hk'_nat : ℓ - 1 ≤ k' := by dsimp [k', m]; omega
      have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
        simpa using Nat.cast_sub (m := 1) (n := ℓ) (by omega)
      rw [← hcast]; exact_mod_cast hk'_nat
    exact mul_le_mul_of_nonneg_right hℓ_le_k' (sq_nonneg _)
  have hfrac_le : ((ℓ : ℝ) - 1) * (σ j_last) ^ 2 /
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2 ≤
      (k' : ℝ) * (σ₂ j_last_n') ^ 2 / ∑ j : Fin n', (σ₂ j) ^ 2 := by
    rw [← hsum_tail_eq]
    exact div_le_div_of_nonneg_right hnum_le (hsum_tail_eq ▸ hden_pos.le)
  calc gaussianRBKRateConst n k *
          (((ℓ : ℝ) - 1) * (σ j_last) ^ 2 /
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2)
      ≤ gaussianRBKRateConst n' k' *
          ((k' : ℝ) * (σ₂ j_last_n') ^ 2 / ∑ j : Fin n', (σ₂ j) ^ 2) :=
        mul_le_mul (gaussianRBKRateConst_mono_sub hk hkn hm_lt_k) hfrac_le
          (div_nonneg (mul_nonneg hℓ1 (sq_nonneg _)) hden_pos.le)
          (gaussianRBKRateConst_pos n' k').le
    _ ≤ diagProjExpect k' n' σ₂ j_last_n' j_last_n' := hcore
    _ ≤ diagProjExpect k n σ j_last j_last := houter_ge
private lemma diagProjExpect_eq_diagonal (k n : ℕ) (σ : Fin n → ℝ) :
    diagProjExpect k n σ = Matrix.diagonal (fun i : Fin n ↦ diagProjExpect k n σ i i) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, diagProjExpect_apply_eq_zero_of_ne k n σ hij]
private lemma diagProjExpect_posDef_of_isUnit {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    (diagProjExpect k n (fun i : Fin n ↦ L.toEuclideanLin.singularValues i)).PosDef := by
  have _ : NeZero n := ⟨by omega⟩
  let σ : Fin n → ℝ := fun i ↦ L.toEuclideanLin.singularValues i
  have hσ_pos : ∀ i : Fin n, 0 < σ i := fun i ↦ by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← L.rank_eq_finrank_range_toEuclideanLin, L.rank_of_isUnit hL, Fintype.card_fin]
    exact i.isLt
  have hσ_anti : Antitone σ := fun i j hij ↦ L.toEuclideanLin.singularValues_antitone hij
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hd_last_pos : 0 < diagProjExpect k n σ j_last j_last := by
    have hsum_pos : 0 < ∑ i : Fin n, (σ i) ^ 2 :=
      Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hσ_pos i)) ⟨j_last, Finset.mem_univ j_last⟩
    refine lt_of_lt_of_le (mul_pos (gaussianRBKRateConst_pos n k)
      (div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (hσ_pos j_last)))
        hsum_pos)) (diagProjExpect_last_ge hk hkn hσ_pos hσ_anti)
  rw [diagProjExpect_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact fun i ↦ lt_of_lt_of_le hd_last_pos
    (diagProjExpect_diag_antitone hkn hσ_pos hσ_anti (Nat.le_sub_one_of_lt i.isLt))
/-- Positive definiteness of `expectedGaussianProj k n L` for `1 ≤ k` and `IsUnit L`. -/
theorem posDef_expectedGaussianProj {k n : ℕ} (hk : 1 ≤ k)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    (expectedGaussianProj k n L).PosDef := by
  by_cases hnk : n ≤ k
  · rw [expectedGaussianProj_eq_one_of_le hnk hL]; exact Matrix.PosDef.one
  · have hkn : k < n := Nat.lt_of_not_ge hnk
    have hD_posDef := diagProjExpect_posDef_of_isUnit hk hkn hL
    obtain ⟨Y, hP_eq⟩ := expectedGaussianProj_eq_conj_diagProjExpect (k := k) L
    rw [hP_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hD_posDef.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · have hYY : (Y : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
        simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Unitary.mem_iff.mp Y.property).2
      have hYx_ne : (Y : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
        have h1 := congrArg ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hYY, Matrix.one_mulVec, Matrix.mulVec_zero] at h1)
      have hpos := hD_posDef.dotProduct_mulVec_pos hYx_ne
      simpa only [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose] using hpos
/-- **Gaussian RBK spectral lower bound (`eq:alpha-bound` in `thm:rbk_gaussian`)**: for `1 ≤ k ≤ n`
and nonsingular `L : Matrix (Fin n) (Fin n) ℝ`, `Pbar = expectedGaussianProj k n L` is positive
definite and `Pbar.minPosSingularValue` satisfies both `k * σ_min^2 / ‖L‖_F^2` and tail bounds. -/
theorem minPosSingularValue_expectedGaussianProj_ge {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) :
    let Pbar := expectedGaussianProj k n L
    let σ : Fin n → ℝ := fun i ↦ L.toEuclideanLin.singularValues i
    let j_last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    Pbar.PosDef ∧
      (open scoped Matrix.Norms.Frobenius in
        gaussianRBKRateConst n k * ((k : ℝ) * (σ j_last) ^ 2 / ‖L‖ ^ 2) ≤
          Pbar.minPosSingularValue) ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k →
        gaussianRBKRateConst n k *
            (((ℓ : ℝ) - 1) * (σ j_last) ^ 2 /
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2) ≤
          Pbar.minPosSingularValue) := by
  intro Pbar σ j_last
  have _ : NeZero n := ⟨by omega⟩
  have hP_posDef : Pbar.PosDef := posDef_expectedGaussianProj hk hL
  have hσ_pos : ∀ i : Fin n, 0 < σ i := fun i ↦ by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← L.rank_eq_finrank_range_toEuclideanLin, L.rank_of_isUnit hL, Fintype.card_fin]
    exact i.isLt
  have hσ_anti : Antitone σ := fun i j hij ↦ L.toEuclideanLin.singularValues_antitone hij
  have hfrob_sq : (open scoped Matrix.Norms.Frobenius in ‖L‖ ^ 2) = ∑ i : Fin n, (σ i) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.norm_eq_abs]
    obtain ⟨W, Y₀, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary L
    rw [show ∑ i : Fin n, ∑ j : Fin n, L i j ^ 2 = (Lᵀ * L).trace by
        rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq],
      show L = W.1 * Matrix.diagonal σ * Y₀.1 by simpa [σ] using hSVD,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      show Y₀.1ᵀ * (Matrix.diagonal σ * W.1ᵀ) * (W.1 * Matrix.diagonal σ * Y₀.1) =
          Y₀.1ᵀ * ((Matrix.diagonal σ * Matrix.diagonal σ) * Y₀.1) by
        have hWW : W.1ᵀ * W.1 = 1 := by
          simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Unitary.mem_iff.mp W.2).1
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc W.1ᵀ, hWW, Matrix.one_mul],
      Matrix.trace_mul_comm, Matrix.mul_assoc,
      show Y₀.1 * Y₀.1ᵀ = 1 by
        simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Unitary.mem_iff.mp Y₀.2).2,
      Matrix.mul_one]
    simp [Matrix.trace, sq]
  refine ⟨hP_posDef, ?_⟩
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · have hmin1 : Pbar.minPosSingularValue = 1 := by
      dsimp only [Pbar]
      rw [expectedGaussianProj_eq_one_of_le le_rfl hL, Matrix.minPosSingularValue_def,
        Matrix.rank_one, Fintype.card_fin, ← Matrix.diagonal_one]
      simpa [j_last, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
        Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℝ)
          (fun _ : Fin k ↦ (1 : ℝ)) (Equiv.refl _) (fun _ _ _ ↦ le_rfl) j_last
    rw [hmin1, show gaussianRBKRateConst k k = 1 by rw [gaussianRBKRateConst_def]; simp, one_mul]
    have hpos_sum : ∀ S : Finset (Fin k), j_last ∈ S → 0 < ∑ i ∈ S, (σ i) ^ 2 := fun S hjS ↦
      Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hσ_pos i)) ⟨j_last, hjS⟩
    have hle_sum : ∀ S : Finset (Fin k), (S.card : ℝ) * (σ j_last) ^ 2 ≤ ∑ i ∈ S, (σ i) ^ 2 :=
      fun S ↦ by simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := S) fun i _ ↦
        pow_le_pow_left₀ (hσ_pos j_last).le (hσ_anti (Nat.le_sub_one_of_lt i.isLt)) 2
    refine ⟨?_, ?_⟩
    · rw [hfrob_sq, div_le_one (hpos_sum Finset.univ (Finset.mem_univ j_last))]
      have h1 := hle_sum Finset.univ; rw [Finset.card_univ, Fintype.card_fin] at h1; linarith
    · intro ℓ hℓ hℓk
      let S_filt := Finset.univ.filter (fun i : Fin k ↦ k ≤ i.val + ℓ + 2)
      have hj_mem : j_last ∈ S_filt := by simp [S_filt, j_last]; omega
      rw [one_mul, div_le_one (hpos_sum S_filt hj_mem)]
      have h1 := hle_sum S_filt
      let emb : Fin (ℓ - 1) ↪ S_filt :=
        ⟨fun t ↦ ⟨⟨k - 1 - t.val, by omega⟩, by simp [S_filt]; omega⟩, fun a b h ↦ by
          ext; have hv := congrArg (fun x : S_filt ↦ x.1.val) h; dsimp at hv; omega⟩
      have h2 : (ℓ : ℝ) - 1 ≤ (S_filt.card : ℝ) := by
        rw [← show ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 by
          simpa using Nat.cast_sub (m := 1) (n := ℓ) (by omega)]
        exact_mod_cast (by simpa using Fintype.card_le_of_injective emb emb.2 : ℓ - 1 ≤ S_filt.card)
      nlinarith [sq_pos_of_pos (hσ_pos j_last)]
  · obtain ⟨Y, hP_eq⟩ := expectedGaussianProj_eq_conj_diagProjExpect (k := k) L
    have hd_anti := diagProjExpect_diag_antitone hkn_lt hσ_pos hσ_anti
    have hd_nonneg : ∀ i : Fin n, 0 ≤ diagProjExpect k n σ i i := fun i ↦ by
      have hp : (diagProjExpect k n σ).PosDef := diagProjExpect_posDef_of_isUnit hk hkn_lt hL
      rw [diagProjExpect_eq_diagonal] at hp; exact (Matrix.posDef_diagonal_iff.mp hp i).le
    have hmin_eq : Pbar.minPosSingularValue = diagProjExpect k n σ j_last j_last := by
      rw [Matrix.minPosSingularValue_def, Pbar.rank_of_isUnit hP_posDef.isUnit, Fintype.card_fin]
      dsimp only [Pbar]
      rw [hP_eq, show (Y : Matrix (Fin n) (Fin n) ℝ)ᵀ = ↑(star Y) from rfl,
        Matrix.singularValues_toEuclideanLin_mul_unitary _ (star Y),
        Matrix.singularValues_toEuclideanLin_unitary_mul _ Y, diagProjExpect_eq_diagonal,
        Matrix.diagonal_apply_eq]
      simpa [Real.norm_of_nonneg (hd_nonneg j_last), ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
        using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ)
          (fun i : Fin n ↦ diagProjExpect k n σ i i) (Equiv.refl _) (fun i j hij ↦ by
            simpa [Real.norm_of_nonneg (hd_nonneg i), Real.norm_of_nonneg (hd_nonneg j)] using
              hd_anti hij) j_last
    rw [hmin_eq, hfrob_sq]
    exact ⟨diagProjExpect_last_ge hk hkn_lt hσ_pos hσ_anti,
      fun ℓ hℓ hℓk ↦ diagProjExpect_last_ge_tail hk hkn_lt hℓ hℓk hσ_pos hσ_anti⟩
end TailProjectionAndMain
end Papers.arxiv_2502_00882
