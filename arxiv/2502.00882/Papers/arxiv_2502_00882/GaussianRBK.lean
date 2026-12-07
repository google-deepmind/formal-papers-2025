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

public import Papers.arxiv_2502_00882.GaussianRBKStat
public import Mathlib.Probability.ProductMeasure

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.Basic
import TauCeti.Probability.Moments.Covariance
import all Papers.arxiv_2502_00882.GaussianRBKSpectral

/-!
# Randomized Block Kaczmarz for Gaussian Data (`sec:gauss_data`, `thm:rbk_gaussian`, `coro:gauss`)

Formalizes Sections 4 and Appendix B of Goldshlager, Hu, and Lin
(`arXiv:2502.00882v3`) building on `GaussianRBKStat`: expected projection upper bound
`expectedGaussianProj_le_one`, step variance `gaussianRBKStepVariance`, Theorem 4.1
(`rbk_gaussian_theorem`), Corollary 4.2 (`polyDecayRateConst`, `rbk_gaussian_polyDecay_rate_ge`,
`msgd_spectral_rate_le`, `coro_gauss`), and the concrete `n = 12, k = 6, β = 2` non-vacuity
witness `rbk_gaussian_witness`.

## Main declarations

* `Papers.arxiv_2502_00882.expectedGaussianProj_le_one`: Loewner upper bound `Pbar ≤ 1`.
* `Papers.arxiv_2502_00882.gaussianRBKStepVariance`: single-step RBK residual variance `V`.
* `Papers.arxiv_2502_00882.rbk_gaussian_convergence_of_rowBlock`,
  `Papers.arxiv_2502_00882.rbk_gaussian_convergence_of_stdGaussian`,
  `Papers.arxiv_2502_00882.rbk_gaussian_variance_le`,
  `Papers.arxiv_2502_00882.gaussianRBK_fixedPoint_zero_bias`,
  `Papers.arxiv_2502_00882.rbk_gaussian_theorem`:
  Gaussian RBK convergence and `thm:rbk_gaussian`.
* `Papers.arxiv_2502_00882.polyDecayRateConst`,
  `Papers.arxiv_2502_00882.rbk_gaussian_polyDecay_rate_ge`,
  `Papers.arxiv_2502_00882.msgd_stepSize_le_of_secondMoment_contraction`,
  `Papers.arxiv_2502_00882.msgd_spectral_rate_le`,
  `Papers.arxiv_2502_00882.coro_gauss`: polynomial decay comparison (`coro:gauss`).
* `Papers.arxiv_2502_00882.rbk_gaussian_witness`: concrete `12 × 12` witness (`n = 12, k = 6`).

## Source correspondence & errata

* `reblock_article.tex`: lines 387–409 & 854–895 (`v1`).
  Source discrepancies: None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2502_00882

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Block (k n : ℕ) := Mat k n × Vec k

private lemma unitary_tr_mul {n : ℕ} (U : unitaryGroup (Fin n) ℝ) : U.1ᵀ * U.1 = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Unitary.mem_iff.mp U.2).1

private lemma unitary_mul_tr {n : ℕ} (U : unitaryGroup (Fin n) ℝ) : U.1 * U.1ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Unitary.mem_iff.mp U.2).2

private lemma mul_diag_mul_tr_of_mul_tr {m n : ℕ} (W : Mat m n) {Y : Mat n n} (hY : Y * Yᵀ = 1)
    (σ : Fin n → ℝ) : (W * diagonal σ * Y) * (W * diagonal σ * Y)ᵀ =
      W * diagonal (fun i ↦ σ i ^ 2) * Wᵀ := by
  simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Y, hY, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
    diagonal_mul_diagonal]
  simp only [sq]

private lemma norm_sq_isometry_of_tr_mul {n : ℕ} {M : Mat n n} (hM : Mᵀ * M = 1) (w : Vec n) :
    ‖M.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← inner_transpose_mul_self_toEuclideanLin, hM, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]

private lemma singularValues_transpose_apply {n : ℕ} (L : Mat n n) (i : Fin n) :
    Lᵀ.toEuclideanLin.singularValues i = L.toEuclideanLin.singularValues i :=
  congrArg (fun f : ℕ →₀ ℝ ↦ f (i : ℕ)) <| by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]

private lemma singularValue_pos_of_isUnit {n : ℕ} {L : Mat n n} (hL : IsUnit L) (i : Fin n) :
    0 < L.toEuclideanLin.singularValues i := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← L.rank_eq_finrank_range_toEuclideanLin, L.rank_of_isUnit hL, Fintype.card_fin]
  exact i.isLt

private lemma integrable_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ := (hmp.map_eq.symm ▸ hg).comp_measurable hmp.measurable

private lemma map_stdGaussianMatrix_mul_transpose (k : ℕ) {n m : ℕ} (M : Mat m n) :
    (stdGaussianMatrix k n).map (fun Z ↦ Z * Mᵀ) =
      matrixNormalMeasure (0 : Mat k m) 1 (M * Mᵀ) := by
  rw [show (fun Z : Mat k n ↦ Z * Mᵀ) = fun Z ↦ (1 : Mat k k) * Z * Mᵀ + 0 from funext
      fun _ ↦ by simp, stdGaussianMatrix_def, map_mul_mul_add_matrixNormalMeasure 0
      PosSemidef.one PosSemidef.one 1 Mᵀ 0]
  simp

private lemma det_transpose_isUnit {n : ℕ} {L : Mat n n} (hL : IsUnit L) : IsUnit Lᵀ.det := by
  rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det L).mp hL

private lemma mulVec_transpose_cancel {n : ℕ} {L : Mat n n} (hL : IsUnit L) {x y : Fin n → ℝ}
    (h : Lᵀ *ᵥ x = Lᵀ *ᵥ y) : x = y := by
  have h1 := congrArg (Lᵀ⁻¹ *ᵥ ·) h
  rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (det_transpose_isUnit hL), one_mulVec,
    one_mulVec] at h1

private lemma stdGaussianMatrix_entry_moments (k n : ℕ) :
    (∀ p : Fin k × Fin n, MemLp (fun G : Mat k n ↦ G p.1 p.2) 4 (stdGaussianMatrix k n)) ∧
    (∀ p : Fin k × Fin n, ∫ G : Mat k n, G p.1 p.2 ∂(stdGaussianMatrix k n) = 0) ∧
    (∀ p : Fin k × Fin n, ∫ G : Mat k n, (G p.1 p.2) ^ 2 ∂(stdGaussianMatrix k n) = 1) ∧
    iIndepFun (fun p : Fin k × Fin n ↦ fun G : Mat k n ↦ G p.1 p.2) (stdGaussianMatrix k n) := by
  have hmp (p : Fin k × Fin n) : MeasurePreserving (fun G : Mat k n ↦ G p.1 p.2)
      (stdGaussianMatrix k n) (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) p).comp
      (measurePreserving_entry_stdGaussianMatrix k n)
  have hmean (p : Fin k × Fin n) : ∫ G : Mat k n, G p.1 p.2 ∂(stdGaussianMatrix k n) = 0 := by
    change ∫ G : Mat k n, id (G p.1 p.2) ∂(stdGaussianMatrix k n) = 0
    rw [← integral_map (hmp p).measurable.aemeasurable aestronglyMeasurable_id, (hmp p).map_eq]
    simp
  have hsq (p : Fin k × Fin n) :
      ∫ G : Mat k n, (G p.1 p.2) ^ 2 ∂(stdGaussianMatrix k n) = 1 := by
    change ∫ G : Mat k n, (fun y : ℝ ↦ y ^ 2) (G p.1 p.2) ∂(stdGaussianMatrix k n) = 1
    rw [← integral_map (hmp p).measurable.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, (hmp p).map_eq]
    simpa using integral_sq_gaussianReal 0 1
  refine ⟨fun p ↦ by
      have h := memLp_apply_matrixNormalMeasure (0 : Mat k n) 1 1 p.1 p.2 4
      simpa [stdGaussianMatrix_def] using h,
    hmean, hsq,
    (iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Matrix.measurable_apply.aemeasurable).mpr ?_⟩
  rw [(measurePreserving_entry_stdGaussianMatrix k n).map_eq]
  congr 1; exact funext fun p ↦ (hmp p).map_eq.symm

/-! ### 3. Convergence, spectral rate (`eq:alpha-bound`), and variance (`eq:variance-gauss`) -/

section ConvergenceAndVariance

private lemma inner_matrix_toEuclideanLin_eq_sum {n : ℕ} (M : Mat n n) (y : Vec n) :
    ⟪y, M.toEuclideanLin y⟫_ℝ = ∑ p : Fin n × Fin n, M p.1 p.2 * (y p.1 * y p.2) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, toEuclideanLin,
    toLpLin_apply, mulVec, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ (by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma range_posDef_eq_top {n : ℕ} {P : Mat n n} (hP : P.PosDef) (x : Vec n) :
    x ∈ LinearMap.range P.toEuclideanLin := ⟨P⁻¹.toEuclideanLin x, WithLp.ofLp_injective 2 <| by
  change P *ᵥ (P⁻¹ *ᵥ x.ofLp) = x.ofLp; rw [mulVec_mulVec, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det P).mp hP.isUnit), one_mulVec]⟩

/-- `expectedGaussianProj k n L` is symmetric and bounded above by `1` in the Loewner order. -/
theorem expectedGaussianProj_le_one {k n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    expectedGaussianProj k n L ≤ 1 := by
  have hP_int := integrable_projMat_mul_transpose k n L; let μ₀ := stdGaussianMatrix k n
  refine Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩)
  · rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, transpose_one]; congr 1; ext i j
    exact integral_congr_ae (Eventually.of_forall fun Z ↦ congrFun (congrFun
      (projMat_isSymm (Z * Lᵀ)).eq i) j)
  · have hquad (M : Mat n n) : x ⬝ᵥ ((1 - M) *ᵥ x) = ∑ p : Fin n × Fin n,
        (x p.1 * x p.2) * ((1 : Mat n n) p.1 p.2 - M p.1 p.2) := by
      simp only [dotProduct, mulVec, Matrix.sub_apply, Finset.mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ ∫ Z, x ⬝ᵥ ((1 - projMat (Z * Lᵀ)) *ᵥ x) ∂μ₀ := integral_nonneg fun Z ↦ by
      simpa [star_trivial] using
        (Matrix.le_iff.mp (projMat_le_one (Z * Lᵀ))).dotProduct_mulVec_nonneg x
    rw [star_trivial, hquad]; simp_rw [hquad (projMat _)] at hnn
    rw [integral_finsetSum Finset.univ fun p _ ↦ ((integrable_const ((1 : Mat n n) p.1 p.2)).sub
      (hP_int p.1 p.2)).const_mul (x p.1 * x p.2)] at hnn
    refine hnn.trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [integral_const_mul, integral_sub (integrable_const _) (hP_int p.1 p.2), integral_const,
      probReal_univ, one_smul]; rfl

/-- Single-step Gaussian RBK residual variance `V = 𝔼‖A_t⁺ (b_t - A_t x^*)‖²`
(`reblock_article.tex`, lines 391–394 & 860–885). -/
def gaussianRBKStepVariance (k : ℕ) {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∫ D : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k),
    ‖D.1.pinv.toEuclideanLin (D.2 - D.1.toEuclideanLin (gaussianStatLSSol Q))‖ ^ 2
    ∂(gaussianRowBlockMeasure k Q)

private lemma gaussianRBKStepVariance_eq_integral_stdGaussian {k n : ℕ}
    {Q L : Mat (n + 1) (n + 1)} (hQ : Q.PosSemidef) (hL_tri : L.IsLowerTriangular)
    (hLL : Q = L * Lᵀ) (hQn : (topLeftBlock Q).PosDef) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc
    let r_last := (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j) -
      (L.submatrix Fin.castSucc id)ᵀ.toEuclideanLin (gaussianStatLSSol Q)) (Fin.last n)
    gaussianRBKStepVariance k Q = ∫ Z : Mat k (n + 1),
      ‖(splitFirstCols Z * L_nᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)‖ ^ 2
      ∂(stdGaussianMatrix k (n + 1)) := by
  rw [gaussianRBKStepVariance, ← (map_mul_transpose_stdGaussianMatrix_eq_gaussianRowBlockMeasure
      k hLL).1, integral_map (measurable_splitMul k L).aemeasurable
      (measurable_rbkVarStep k n (gaussianStatLSSol Q)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun Z ↦ by
    have ha := splitLastCol_algebra hQ hL_tri hLL hQn Z; dsimp only; rw [ha.2.2, ha.1])

private lemma rbk_randBlockIterate_step_norm_sq_eq {Ω : Type*} {k n : ℕ}
    (Z_seq : ℕ → Ω → Block k n) (x₀ xStar : Vec n) (s : ℕ) (ω : Ω) :
    let T := randBlockIterate (rbkMassMatrix k n) Z_seq x₀
    ‖T (s + 1) ω - xStar‖ ^ 2 = ⟪T s ω - xStar, (1 - (Z_seq s ω).1.pinv * (Z_seq s ω).1
      ).toEuclideanLin (T s ω - xStar)⟫_ℝ + ‖(Z_seq s ω).1.pinv.toEuclideanLin
      ((Z_seq s ω).2 - (Z_seq s ω).1.toEuclideanLin xStar)‖ ^ 2 := by
  intro T; set A := (Z_seq s ω).1; set y := T s ω - xStar
  set P := genProjMatrix (rbkMassMatrix k n) A (1 : Mat k k)
  have hpinv : Aᵀ * rbkMassMatrix k n A = A.pinv := by
    rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hP_eq : P = A.pinv * A := by dsimp [P]; rw [genProjMatrix_rbkMassMatrix_eq, transpose_one,
    Matrix.one_mul]
  have horth : ⟪(1 - P).toEuclideanLin y, A.pinv.toEuclideanLin
      ((Z_seq s ω).2 - A.toEuclideanLin xStar)⟫_ℝ = 0 := by
    simpa only [P, transpose_one, Matrix.one_mul] using
      inner_one_sub_genProjMatrix_rbk_pinv_eq_zero A (1 : Mat k k) y
        ((Z_seq s ω).2 - A.toEuclideanLin xStar)
  have hQ_symm : (1 - P)ᴴ = 1 - P := by simp [conjTranspose_eq_transpose_of_trivial, P,
    transpose_genProjMatrix_rbk]
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    dsimp [P]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, genProjMatrix_rbk_mul_self]
    abel
  rw [randBlockIterate_sub_eq, show Aᵀ * rbkMassMatrix k n A * A = P by rw [hP_eq, hpinv], hpinv,
    sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, ← hP_eq]
  congr 1; rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hQ_symm, toEuclideanLin, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, hQ_idem]

private lemma rbk_gaussian_step_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Pbar : Mat n n} (hP_pd : Pbar.PosDef)
    (hP_le : Pbar ≤ 1) {D_seq : ℕ → Ω → Block k n} (hind : iIndepFun D_seq μ)
    (hD_meas : ∀ t, Measurable (D_seq t)) (hP_int : ∀ t i j, Integrable (fun ω ↦
      ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 * (D_seq t ω).1) i j) μ)
    (hP_eq : ∀ t i j, ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 *
      (D_seq t ω).1) i j ∂μ = Pbar i j) (x₀ xStar : Vec n) (V : ℝ) (s : ℕ)
    (hV_int : Integrable (fun ω ↦ ‖(D_seq s ω).1.pinv.toEuclideanLin ((D_seq s ω).2 -
      (D_seq s ω).1.toEuclideanLin xStar)‖ ^ 2) μ) (hV_eq : ∫ ω, ‖(D_seq s ω).1.pinv.toEuclideanLin
      ((D_seq s ω).2 - (D_seq s ω).1.toEuclideanLin xStar)‖ ^ 2 ∂μ = V)
    (hs_int : Integrable (fun ω ↦ ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ s ω - xStar‖ ^ 2)
      μ) :
    let T := randBlockIterate (rbkMassMatrix k n) D_seq x₀
    Integrable (fun ω ↦ ‖T (s + 1) ω - xStar‖ ^ 2) μ ∧ ∫ ω, ‖T (s + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - Pbar.minPosSingularValue) * ∫ ω, ‖T s ω - xStar‖ ^ 2 ∂μ + V := by
  intro T; let y := fun ω ↦ T s ω - xStar
  let Qs : Ω → Mat n n := fun ω ↦ 1 - (D_seq s ω).1.pinv * (D_seq s ω).1
  have hy_coord (i : Fin n) : Measurable[sampleFiltration D_seq s] (fun ω ↦ y ω i) :=
    (@measurable_euclideanSpace_iff Ω (sampleFiltration D_seq s) n _).mp
      ((randBlockIterate_stronglyMeasurable (rbkMassMatrix k n) (measurable_rbkMassMatrix k n)
        D_seq x₀ s).sub (stronglyMeasurable_const :
          StronglyMeasurable[sampleFiltration D_seq s] fun _ ↦ xStar)).measurable i
  have hy_ij_int (i j : Fin n) : Integrable (fun ω ↦ y ω i * y ω j) μ := by
    have hy_c (r : Fin n) : AEStronglyMeasurable (fun ω ↦ y ω r) μ :=
      ((hy_coord r).mono (sampleFiltration_le hD_meas s) le_rfl).aestronglyMeasurable
    have hbd (ω : Ω) : ‖y ω i * y ω j‖ ≤ ‖y ω‖ ^ 2 := by
      simpa [Real.norm_eq_abs, abs_mul, sq] using
        mul_le_mul (PiLp.norm_apply_le (y ω) i) (PiLp.norm_apply_le (y ω) j)
          (norm_nonneg _) (norm_nonneg _)
    exact hs_int.mono' ((hy_c i).mul (hy_c j)) (Eventually.of_forall hbd)
  have hQ_rw (i j : Fin n) : (fun ω ↦ Qs ω i j) = fun ω ↦ (1 : Mat n n) i j -
      ((D_seq s ω).1ᵀ * rbkMassMatrix k n (D_seq s ω).1 * (D_seq s ω).1) i j := funext fun ω ↦ by
    dsimp [Qs]; rw [rbkMassMatrix_def, transpose_mul_self_mul_transpose_pinv]
  have hQ_int (i j : Fin n) : Integrable (fun ω ↦ Qs ω i j) μ :=
    hQ_rw i j ▸ (integrable_const ((1 : Mat n n) i j)).sub (hP_int s i j)
  have hind_ij (i j : Fin n) : IndepFun (fun ω ↦ Qs ω i j) (fun ω ↦ y ω i * y ω j) μ :=
    (@IndepFun_iff_Indep Ω ℝ ℝ _ _ _ _ _ μ).mpr fun A₁ A₂ hA₁ hA₂ ↦
      indep_comap_sampleFiltration hind hD_meas s A₁ A₂ (((measurable_const.sub
        (measurable_pinv_mul_self k n i j)).comp (@Measurable.of_comap_le _ _
          (MeasurableSpace.comap (D_seq s) inferInstance) _ (D_seq s) le_rfl)).comap_le A₁ hA₁)
        (((hy_coord i).mul (hy_coord j)).comap_le A₂ hA₂)
  let f₁ : Ω → ℝ := fun ω ↦ ⟪y ω, (Qs ω).toEuclideanLin (y ω)⟫_ℝ
  have hf₁_eq : f₁ = fun ω ↦ ∑ p : Fin n × Fin n, Qs ω p.1 p.2 * (y ω p.1 * y ω p.2) :=
    funext fun ω ↦ inner_matrix_toEuclideanLin_eq_sum (Qs ω) (y ω)
  have hpi (p : Fin n × Fin n) : Integrable (fun ω ↦ Qs ω p.1 p.2 * (y ω p.1 * y ω p.2)) μ :=
    (hind_ij p.1 p.2).integrable_mul (hQ_int p.1 p.2) (hy_ij_int p.1 p.2)
  have hf₁_int := hf₁_eq ▸ integrable_finsetSum Finset.univ fun p _ ↦ hpi p
  have hf₁_Pbar : ∫ ω, f₁ ω ∂μ = ∫ ω, ⟪y ω, (1 - Pbar).toEuclideanLin (y ω)⟫_ℝ ∂μ := by
    simp_rw [hf₁_eq, inner_matrix_toEuclideanLin_eq_sum]
    rw [integral_finsetSum Finset.univ fun p _ ↦ hpi p, integral_finsetSum Finset.univ fun p _ ↦
      (hy_ij_int p.1 p.2).const_mul _]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hf : (fun ω ↦ Qs ω p.1 p.2 * (y ω p.1 * y ω p.2)) =
        (fun ω ↦ Qs ω p.1 p.2) * (fun ω ↦ y ω p.1 * y ω p.2) := rfl
    have hQ_exp : ∫ ω, Qs ω p.1 p.2 ∂μ = (1 - Pbar) p.1 p.2 := by
      rw [hQ_rw, integral_sub (integrable_const _) (hP_int s p.1 p.2), integral_const]
      simp [hP_eq s p.1 p.2]
    rw [hf, (hind_ij p.1 p.2).integral_mul_eq_mul_integral (hQ_int p.1 p.2).aestronglyMeasurable
        (hy_ij_int p.1 p.2).aestronglyMeasurable, hQ_exp, integral_const_mul]
  have hquad_le : ∫ ω, ⟪y ω, (1 - Pbar).toEuclideanLin (y ω)⟫_ℝ ∂μ ≤
      (1 - Pbar.minPosSingularValue) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]; refine integral_mono (by
      simp_rw [inner_matrix_toEuclideanLin_eq_sum]
      exact integrable_finsetSum Finset.univ fun p _ ↦ (hy_ij_int p.1 p.2).const_mul _)
      (hs_int.const_mul _) fun ω ↦ by simpa only [pow_one] using
      inner_one_sub_pow_le_of_mem_range hP_pd.posSemidef hP_le (range_posDef_eq_top hP_pd (y ω)) 1
  rw [show (fun ω ↦ ‖T (s + 1) ω - xStar‖ ^ 2) = fun ω ↦ f₁ ω + ‖(D_seq s ω).1.pinv.toEuclideanLin
      ((D_seq s ω).2 - (D_seq s ω).1.toEuclideanLin xStar)‖ ^ 2 from
      funext fun ω ↦ rbk_randBlockIterate_step_norm_sq_eq D_seq x₀ xStar s ω,
    integral_add hf₁_int hV_int, hf₁_Pbar, hV_eq]
  exact ⟨hf₁_int.add hV_int, by gcongr⟩

/-- Gaussian RBK mean-square, expectation, and tail-averaged convergence for ANY i.i.d. sequence
`D_seq` of `(A_t, b_t)` blocks drawn from `gaussianRowBlockMeasure k Q` (`thm:rbk_gaussian`). -/
theorem rbk_gaussian_convergence_of_rowBlock {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hQn : (topLeftBlock Q).PosDef) {L_n : Matrix (Fin n) (Fin n) ℝ}
    (hLn_eq : topLeftBlock Q = L_n * L_nᵀ)
    {D_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun D_seq μ) (hD_meas : ∀ t, Measurable (D_seq t))
    (hD_law : ∀ t, HasLaw (D_seq t) (gaussianRowBlockMeasure k Q) μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let xStar := gaussianStatLSSol Q; let Pbar := expectedGaussianProj k n L_n
    let α := Pbar.minPosSingularValue; let V := gaussianRBKStepVariance k Q
    Pbar.PosDef ∧ Pbar ≤ 1 ∧ 0 < α ∧
    (∀ t, Integrable (fun ω ↦ ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ t ω - xStar‖ ^ 2) μ) ∧
    (∀ s, ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ (s + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) * ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ s ω - xStar‖ ^ 2 ∂μ + V) ∧
    (∀ T, ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + V / α) ∧
    (∀ T, ‖(∫ ω, randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω ∂μ) - xStar‖ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖) ∧
    (∀ {Tb T : ℕ}, Tb < T → Integrable (fun ω ↦
      ‖tailAverage (randBlockIterate (rbkMassMatrix k n) D_seq x₀) Tb T ω - xStar‖ ^ 2) μ ∧
      ∫ ω, ‖tailAverage (randBlockIterate (rbkMassMatrix k n) D_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V) := by
  intro xStar Pbar α V; have hn0 : NeZero n := ⟨by omega⟩; let μ₀ := stdGaussianMatrix k n
  let T := randBlockIterate (rbkMassMatrix k n) D_seq x₀
  obtain ⟨L, hL_tri, _, hLL, _, hLc_unit, hQn_L, _⟩ :=
    exists_lowerTriangular_cholesky_partition hQ hQn
  let L_c := L.submatrix Fin.castSucc Fin.castSucc
  have hPbar_eq : Pbar = expectedGaussianProj k n L_c := by
    have hmap : μ₀.map (fun Z ↦ Z * L_nᵀ) = μ₀.map (fun Z ↦ Z * L_cᵀ) := by
      rw [map_stdGaussianMatrix_mul_transpose, map_stdGaussianMatrix_mul_transpose,
        ← hLn_eq, ← hQn_L]
    ext i j; have hm : Measurable (fun A : Mat k n ↦ projMat A i j) :=
      (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_projMat k n)
    have hm_mul : Measurable (fun Z : Mat k n ↦ Z * L_cᵀ) :=
      (continuous_id'.matrix_mul continuous_const).measurable
    change ∫ Z, projMat (Z * L_nᵀ) i j ∂μ₀ = ∫ Z, projMat (Z * L_cᵀ) i j ∂μ₀
    rw [← integral_map (continuous_id'.matrix_mul continuous_const).measurable.aemeasurable
        hm.aestronglyMeasurable, hmap, integral_map hm_mul.aemeasurable hm.aestronglyMeasurable]
  have hP_pd : Pbar.PosDef := hPbar_eq ▸ posDef_expectedGaussianProj hk hLc_unit
  have hP_le : Pbar ≤ 1 := hPbar_eq ▸ expectedGaussianProj_le_one L_c
  have hα_pos : 0 < α := minPosSingularValue_pos_iff.mpr hP_pd.isUnit.ne_zero
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr (minPosSingularValue_le_one_of_posSemidef_le_one
    hP_pd.posSemidef hP_le)
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hP_int, hP_eq', hg_int, hg_zero, hV_int, hV_eq'⟩ :=
    gaussianRBK_rowBlock_moment_conditions hk hkn hQ hL_tri hLL hQn hD_meas hD_law
  have hP_eq (t i j) : ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1 * (D_seq t ω).1) i j
      ∂μ = Pbar i j := (hP_eq' t i j).trans (by rw [hPbar_eq])
  have hV_eq (s) : ∫ ω, ‖(D_seq s ω).1.pinv.toEuclideanLin
      ((D_seq s ω).2 - (D_seq s ω).1.toEuclideanLin xStar)‖ ^ 2 ∂μ = V :=
    (hV_eq' s).trans (gaussianRBKStepVariance_eq_integral_stdGaussian hQ hL_tri hLL hQn).symm
  have hstep (s) (hs : Integrable (fun ω ↦ ‖T s ω - xStar‖ ^ 2) μ) := rbk_gaussian_step_le hP_pd
    hP_le hind hD_meas hP_int hP_eq x₀ xStar V s (hV_int s) (hV_eq s) hs
  have hint (t : ℕ) : Integrable (fun ω ↦ ‖T t ω - xStar‖ ^ 2) μ := by
    induction t with | zero => simp [T] | succ s ih => exact (hstep s ih).1
  have hgeom (K : ℕ) : ∫ ω, ‖T K ω - xStar‖ ^ 2 ∂μ ≤ (1 - α) ^ K * ‖x₀ - xStar‖ ^ 2 + V / α := by
    induction K with
    | zero => simp only [T, randBlockIterate_zero, integral_const, probReal_univ, one_smul,
        pow_zero, one_mul]; exact le_add_of_nonneg_right (div_nonneg hV_nn hα_pos.le)
    | succ s ih => refine (hstep s (hint s)).2.trans ((add_le_add (mul_le_mul_of_nonneg_left ih
        h1α_nn) le_rfl).trans_eq (by rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc,
          show (1 - α) * (V / α) + V = V / α by field_simp [hα_pos.ne']; ring]))
  refine ⟨hP_pd, hP_le, hα_pos, hint, fun s ↦ (hstep s (hint s)).2, hgeom, fun K ↦ ?_,
    fun {Tb K} hTb ↦ ?_⟩
  · rw [integral_randBlockIterate_sub (measurable_rbkMassMatrix k n) hind hD_meas hP_int hP_eq
      hg_int hg_zero K]; exact norm_one_sub_pow_le_of_mem_range hP_pd.posSemidef hP_le
      (range_posDef_eq_top hP_pd _) K
  · have ht := tailAverage_randBlockIterate_norm_sq_expect_le (measurable_rbkMassMatrix k n) hind
      hD_meas hP_int hP_eq hg_int hg_zero hP_pd.posSemidef hP_le hα_pos
      (fun _ ↦ Eventually.of_forall fun _ ↦ range_posDef_eq_top hP_pd _) hint (sq_nonneg _)
      (div_nonneg hV_nn hα_pos.le) hgeom hTb
    have hK : (0 : ℝ) < (K - Tb : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTb)
    dsimp only [α] at *; exact ⟨ht.1, ht.2.trans_eq (by field_simp [hα_pos.ne', hK.ne'])⟩

/-- Gaussian RBK mean-square, expectation, and tail-averaged convergence in the `Z_seq`
representation (`thm:rbk_gaussian`, `reblock_article.tex`, lines 387–390 & 847–854). -/
theorem rbk_gaussian_convergence_of_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {Q L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hL_tri : L.IsLowerTriangular) (hLL : Q = L * Lᵀ) (hQn : (topLeftBlock Q).PosDef)
    {Z_seq : ℕ → Ω → Matrix (Fin k) (Fin (n + 1)) ℝ} (hind : iIndepFun Z_seq μ)
    (hZ_meas : ∀ t, Measurable (Z_seq t))
    (hZ_law : ∀ t, HasLaw (Z_seq t) (stdGaussianMatrix k (n + 1)) μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let L_n := L.submatrix Fin.castSucc Fin.castSucc
    let D_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun t ω ↦ splitGaussianData (Z_seq t ω * Lᵀ)
    let xStar := gaussianStatLSSol Q; let Pbar := expectedGaussianProj k n L_n
    let α := Pbar.minPosSingularValue; let V := gaussianRBKStepVariance k Q
    Pbar.PosDef ∧ Pbar ≤ 1 ∧ 0 < α ∧
    (∀ t, Integrable (fun ω ↦ ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ t ω - xStar‖ ^ 2) μ) ∧
    (∀ s, ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ (s + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) * ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ s ω - xStar‖ ^ 2 ∂μ + V) ∧
    (∀ T, ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + V / α) ∧
    (∀ T, ‖(∫ ω, randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω ∂μ) - xStar‖ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖) ∧
    (∀ {Tb T : ℕ}, Tb < T → Integrable (fun ω ↦
      ‖tailAverage (randBlockIterate (rbkMassMatrix k n) D_seq x₀) Tb T ω - xStar‖ ^ 2) μ ∧
      ∫ ω, ‖tailAverage (randBlockIterate (rbkMassMatrix k n) D_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V) :=
  rbk_gaussian_convergence_of_rowBlock hk hkn hQ hQn (posDef_topLeft_mul_transpose hL_tri hLL.symm)
    (hind.comp (fun _ Z ↦ splitGaussianData (Z * Lᵀ)) (fun _ ↦ measurable_splitMul k L))
    (fun t ↦ (measurable_splitMul k L).comp (hZ_meas t))
    (fun t ↦ hasLaw_splitMul hLL (hZ_meas t) (hZ_law t)) x₀

private lemma singularValues_eq_of_mul_transpose_eq {n : ℕ} {A B : Mat n n}
    (hAB : A * Aᵀ = B * Bᵀ) :
    A.toEuclideanLin.singularValues = B.toEuclideanLin.singularValues := by
  let TA := LinearMap.adjoint A.toEuclideanLin; let TB := LinearMap.adjoint B.toEuclideanLin
  have hnorm (x : Vec n) : ‖TA x‖ = ‖TB x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hc : A.toEuclideanLin ∘ₗ TA = B.toEuclideanLin ∘ₗ TB := by simp only [TA, TB,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, ← toLpLin_mul_same, hAB]
    rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_right, ← real_inner_self_eq_norm_sq,
      LinearMap.adjoint_inner_right]; exact congrArg (fun u ↦ ⟪u, x⟫_ℝ) (LinearMap.congr_fun hc x)
  simpa [TA, TB, LinearMap.singularValues_adjoint] using
    LinearMap.singularValues_eq_of_norm_apply_eq hnorm

section VarianceBound
open scoped Matrix.Norms.L2Operator

/-- **Variance bound (`eq:variance-gauss` in `thm:rbk_gaussian`)**: for `k ≥ 6` and `2k ≤ n`,
`V ≤ (200 / σ_{2k}²) * gaussianStatRisk Q x^*` (`reblock_article.tex`, lines 391–394 & 860–885). -/
theorem rbk_gaussian_variance_le {k n : ℕ} (hk : 6 ≤ k) (h2kn : 2 * k ≤ n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hQn : (topLeftBlock Q).PosDef) {L_n : Matrix (Fin n) (Fin n) ℝ}
    (hLn_eq : topLeftBlock Q = L_n * L_nᵀ) :
    let j_2k : Fin n := ⟨2 * k - 1, by omega⟩
    gaussianRBKStepVariance k Q ≤ (200 / (L_n.toEuclideanLin.singularValues j_2k) ^ 2) *
      gaussianStatRisk Q (gaussianStatLSSol Q) := by
  intro j_2k; have hk1 : 1 ≤ k := (by omega); have hkn2 : k + 2 ≤ n := (by omega)
  have hk0 : NeZero k := ⟨by omega⟩; have hn0 : NeZero n := ⟨by omega⟩
  let μ₀ := stdGaussianMatrix k n
  obtain ⟨L, hL_tri, _, hLL, _, _, hQn_L, _⟩ := exists_lowerTriangular_cholesky_partition hQ hQn
  let L_c := L.submatrix Fin.castSucc Fin.castSucc
  have hLc_unit := hQn.isUnit_of_eq_mul_transpose_self hQn_L
  rw [← singularValues_eq_of_mul_transpose_eq (hQn_L.symm.trans hLn_eq)]
  let σ : Fin n → ℝ := fun i ↦ L_c.toEuclideanLin.singularValues i
  have hσ_pos : 0 < σ j_2k := singularValue_pos_of_isUnit hLc_unit j_2k
  let r_last := (WithLp.toLp 2 (fun j : Fin (n + 1) ↦ L (Fin.last n) j) -
    (L.submatrix Fin.castSucc id)ᵀ.toEuclideanLin (gaussianStatLSSol Q)) (Fin.last n)
  rw [gaussianRBKStepVariance_eq_integral_stdGaussian hQ hL_tri hLL hQn,
    ← (statResidual_props hQ hL_tri hLL hQn).2.2.2]
  have hpt_le := (pinv_smul_lastCol_integral_le hk1 hkn2 hLc_unit r_last).2
  obtain ⟨W, Y, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary L_cᵀ
  let inc : Fin (2 * k) → Fin n := Fin.castLE h2kn
  let R : Mat n (2 * k) := Matrix.of fun i r ↦ if inc r = i then 1 else 0
  have hRR : Rᵀ * R = 1 := by
    ext r s
    simp only [R, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, boole_mul]
    rw [Finset.sum_eq_single (inc r) (fun i _ hi ↦ by simp [Ne.symm hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [(Fin.castLE_injective h2kn).eq_iff, inc, eq_comm]
  let proj2k : Mat k n → Mat k (2 * k) := fun Z₁ ↦ Z₁ * W.1 * R
  have hmp_proj2k : MeasurePreserving proj2k μ₀ (stdGaussianMatrix k (2 * k)) :=
    ((measurePreserving_mul_right_stdGaussianMatrix (m := k) hRR).comp
      (measurePreserving_mul_right_stdGaussianMatrix (m := k) (unitary_tr_mul W))).congr
      (by fun_prop) (Eventually.of_forall fun _ ↦ rfl)
  have hcomp_2k (Z₁ : Mat k n) :
      (σ j_2k ^ 2) • (proj2k Z₁ * (proj2k Z₁)ᵀ) ≤ (Z₁ * L_cᵀ) * (Z₁ * L_cᵀ)ᵀ := by
    let G := Z₁ * W.1
    rw [show (Z₁ * L_cᵀ) * (Z₁ * L_cᵀ)ᵀ = G * diagonal (fun i ↦ σ i ^ 2) * Gᵀ by
        rw [show L_cᵀ = W.1 * diagonal σ * Y.1 by simpa [σ, singularValues_transpose_apply] using
            hSVD, show Z₁ * (W.1 * diagonal σ * Y.1) = G * diagonal σ * Y.1 by simp only [G,
            Matrix.mul_assoc]]; exact mul_diag_mul_tr_of_mul_tr G (unitary_mul_tr Y) σ,
      show proj2k Z₁ * (proj2k Z₁)ᵀ = G * (R * Rᵀ) * Gᵀ by simp [proj2k, G, Matrix.mul_assoc],
      Matrix.le_iff]
    let D_diff := diagonal (fun i : Fin n ↦ σ i ^ 2) - (σ j_2k ^ 2) • (R * Rᵀ)
    have hD_psd : D_diff.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by simp [D_diff, IsHermitian, conjTranspose_eq_transpose_of_trivial], fun x ↦ by
        have hRx : x ⬝ᵥ ((R * Rᵀ) *ᵥ x) = ∑ r : Fin (2 * k), x (inc r) ^ 2 := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
          simp [dotProduct, mulVec, R, sq]
        have h1 : ∑ r : Fin (2 * k), σ j_2k ^ 2 * x (inc r) ^ 2 ≤
            ∑ r : Fin (2 * k), σ (inc r) ^ 2 * x (inc r) ^ 2 := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le
            (L_c.toEuclideanLin.singularValues_antitone (show r.val ≤ 2 * k - 1 by omega)) 2)
            (sq_nonneg _)
        have hsum_img : ∑ r : Fin (2 * k), σ (inc r) ^ 2 * x (inc r) ^ 2 =
            ∑ i ∈ Finset.image inc Finset.univ, σ i ^ 2 * x i ^ 2 := by
          rw [← Finset.sum_image (f := fun i : Fin n ↦ σ i ^ 2 * x i ^ 2)
            (s := Finset.univ) (g := inc) fun a _ b _ h ↦ Fin.castLE_injective h2kn h]
        have h2 : ∑ r : Fin (2 * k), σ (inc r) ^ 2 * x (inc r) ^ 2 ≤
            ∑ i : Fin n, σ i ^ 2 * x i ^ 2 :=
          hsum_img ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          show x ⬝ᵥ (diagonal (fun i ↦ σ i ^ 2) *ᵥ x) = ∑ i : Fin n, σ i ^ 2 * x i ^ 2 by
            simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hRx, Finset.mul_sum]; linarith⟩
    have hconj := hD_psd.mul_mul_conjTranspose_same G
    rwa [show G * D_diff * Gᴴ = G * diagonal (fun i ↦ σ i ^ 2) * Gᵀ - (σ j_2k ^ 2) •
        (G * (R * Rᵀ) * Gᵀ) by simp [D_diff, conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]] at hconj
  have hae_2k := hmp_proj2k.quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix
    (k := k) (n := 2 * k) (by omega))
  have hae_Lc := integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul hk1 hkn2 hLc_unit
  have hW_mp : MeasurePreserving (fun Z₁ ↦ gramSym (proj2k Z₁)) μ₀
      (nonsingularWishartMeasure ((k : ℝ) + k) (1 : Mat k k)) :=
    ⟨(measurable_gramSym k (2 * k)).comp hmp_proj2k.measurable, by
      rw [show (fun Z₁ ↦ gramSym (proj2k Z₁)) = gramSym ∘ proj2k from rfl, ← Measure.map_map
        (measurable_gramSym k (2 * k)) hmp_proj2k.measurable, hmp_proj2k.map_eq,
        map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (by omega),
        show ((2 * k : ℕ) : ℝ) = k + k by push_cast; ring]⟩
  have hwishart_int : Integrable (fun Z₁ ↦
      (σ j_2k ^ 2)⁻¹ * (wishartMinEigenvalue (gramSym (proj2k Z₁)))⁻¹) μ₀ := (integrable_comp_mp
    hW_mp (integrable_inv_minEigenvalue_nonsingularWishartMeasure (k := k) (p := k) hk1
      (by omega))).const_mul _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hwishart_le : ∫ Z₁, ‖(Z₁ * L_cᵀ).pinv‖ ^ 2 ∂μ₀ ≤ (200 : ℝ) / ((k : ℝ) * σ j_2k ^ 2) := by
    have hae_le : ∀ᵐ Z₁ ∂μ₀, ‖(Z₁ * L_cᵀ).pinv‖ ^ 2 ≤
        (σ j_2k ^ 2)⁻¹ * (wishartMinEigenvalue (gramSym (proj2k Z₁)))⁻¹ := by
      filter_upwards [hae_2k, hae_Lc.1] with Z₁ hG2k hLcZ
      exact l2_opNorm_pinv_sq_le_of_smul_le hk1 (sq_pos_of_pos hσ_pos) hLcZ hG2k (hcomp_2k Z₁)
    refine (integral_mono_ae hae_Lc.2 hwishart_int hae_le).trans ?_
    rw [integral_const_mul, ← integral_map (f := fun W : selfAdjoint.submodule ℝ (Mat k k) ↦
        (wishartMinEigenvalue W)⁻¹) hW_mp.measurable.aemeasurable
      (measurable_wishartMinEigenvalue k).inv.aestronglyMeasurable, hW_mp.map_eq]
    have hnum_bd : (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((k : ℝ) + k) / (k : ℝ) ^ 2) ≤ 200 / k := by
      rw [show (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((k : ℝ) + k) / (k : ℝ) ^ 2) =
          (17 / 10 : ℝ) * Real.exp 1 ^ 2 / k by field_simp [hkpos.ne']; ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1])
        hkpos.le
    have hW_int :=
      (integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal
        (k := k) (p := k) hk1 (by omega : 2 ≤ k)).trans hnum_bd
    exact (mul_le_mul_of_nonneg_left hW_int (inv_nonneg.mpr (sq_nonneg _))).trans_eq
      (by field_simp [hkpos.ne', hσ_pos.ne'])
  have hfin : ∫ Z : Mat k (n + 1),
      ‖(splitFirstCols Z * L_cᵀ).pinv.toEuclideanLin (r_last • splitLastCol Z)‖ ^ 2
      ∂(stdGaussianMatrix k (n + 1)) ≤ (200 / σ j_2k ^ 2) * r_last ^ 2 :=
    (hpt_le.trans (mul_le_mul_of_nonneg_right hwishart_le (mul_nonneg (sq_nonneg _)
      hkpos.le))).trans_eq (by field_simp [hkpos.ne', hσ_pos.ne'])
  simpa only [r_last, σ, L_c] using hfin

end VarianceBound

/-- Fixed-point property `x^{(ρ)} = x^*` directly under `gaussianRowBlockMeasure k Q`. -/
theorem gaussianRBK_fixedPoint_zero_bias {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hQn : (topLeftBlock Q).PosDef) :
    ∫ D : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k),
      (D.1ᵀ * rbkMassMatrix k n D.1).toEuclideanLin
        (D.2 - D.1.toEuclideanLin (gaussianStatLSSol Q))
      ∂(gaussianRowBlockMeasure k Q) = 0 := by
  obtain ⟨L, hL_tri, _, hLL, _, _, _, _⟩ := exists_lowerTriangular_cholesky_partition hQ hQn
  exact (gaussianRBK_rowBlock_moment_conditions hk hkn hQ hL_tri hLL hQn
    (fun _ ↦ measurable_id) (fun _ ↦ ⟨measurable_id.aemeasurable, by simp⟩)).2.2.2.1 0

/-- **Theorem 4.1** combining fixed-point recovery `x^{(ρ)} = x^*`,
mean-square / expectation / tail-averaged convergence, the spectral lower bound
`eq:alpha-bound` (with `gaussianRBKRateConst n k → 1` as `n → ∞`), and the variance bound
`eq:variance-gauss` for `6 ≤ k` and `2 * k ≤ n`. -/
theorem rbk_gaussian_theorem {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 6 ≤ k) (h2kn : 2 * k ≤ n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.PosSemidef)
    (hQn : (topLeftBlock Q).PosDef) {L_n : Matrix (Fin n) (Fin n) ℝ}
    (hLn_eq : topLeftBlock Q = L_n * L_nᵀ)
    {D_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun D_seq μ) (hD_meas : ∀ t, Measurable (D_seq t))
    (hD_law : ∀ t, HasLaw (D_seq t) (gaussianRowBlockMeasure k Q) μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let xStar := gaussianStatLSSol Q; let Pbar := expectedGaussianProj k n L_n
    let α := Pbar.minPosSingularValue; let V := gaussianRBKStepVariance k Q
    let σ : Fin n → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
    let j_last : Fin n := ⟨n - 1, by omega⟩; let j_2k : Fin n := ⟨2 * k - 1, by omega⟩
    Pbar.PosDef ∧ Pbar ≤ 1 ∧ 0 < α ∧
    (∀ t, ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin xStar) ∂μ = 0) ∧
    (∀ T, ‖(∫ ω, randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω ∂μ) - xStar‖ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖) ∧
    (∀ T, ∫ ω, ‖randBlockIterate (rbkMassMatrix k n) D_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + V / α) ∧
    (∀ {Tb T : ℕ}, Tb < T → ∫ ω, ‖tailAverage (randBlockIterate (rbkMassMatrix k n) D_seq x₀)
      Tb T ω - xStar‖ ^ 2 ∂μ ≤ (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 +
        2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V) ∧
    (open scoped Matrix.Norms.Frobenius in
      gaussianRBKRateConst n k * ((k : ℝ) * (σ j_last) ^ 2 / ‖L_n‖ ^ 2) ≤ α) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k → gaussianRBKRateConst n k * (((ℓ : ℝ) - 1) * (σ j_last) ^ 2 /
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val + ℓ + 2), (σ i) ^ 2) ≤ α) ∧
    Tendsto (fun m ↦ gaussianRBKRateConst m k) atTop (nhds 1) ∧
    V ≤ (200 / (σ j_2k) ^ 2) * gaussianStatRisk Q xStar := by
  have hk1 : 1 ≤ k := (by omega); have hkn2 : k + 2 ≤ n := (by omega)
  have hconv := rbk_gaussian_convergence_of_rowBlock hk1 hkn2 hQ hQn hLn_eq hind hD_meas hD_law x₀
  have hspec := minPosSingularValue_expectedGaussianProj_ge hk1 (by omega : k ≤ n)
    (hQn.isUnit_of_eq_mul_transpose_self hLn_eq)
  have hbias (t : ℕ) : ∫ ω, ((D_seq t ω).1ᵀ * rbkMassMatrix k n (D_seq t ω).1).toEuclideanLin
      ((D_seq t ω).2 - (D_seq t ω).1.toEuclideanLin (gaussianStatLSSol Q)) ∂μ = 0 := by
    rw [← integral_map (hD_meas t).aemeasurable
        (measurable_rbkBiasStep k n (gaussianStatLSSol Q)).aestronglyMeasurable, (hD_law t).map_eq]
    exact gaussianRBK_fixedPoint_zero_bias hk1 hkn2 hQ hQn
  refine ⟨hconv.1, hconv.2.1, hconv.2.2.1, hbias, hconv.2.2.2.2.2.2.1, hconv.2.2.2.2.2.1,
    fun {Tb T} hTb ↦ (hconv.2.2.2.2.2.2.2 hTb).2, hspec.2.1, hspec.2.2,
    tendsto_gaussianRBKRateConst k, rbk_gaussian_variance_le hk h2kn hQ hQn hLn_eq⟩

end ConvergenceAndVariance

/-! ### 4. Corollary 4.2 (`coro:gauss`) and concrete non-vacuity witness -/

section CorollaryGauss
open scoped Matrix.Norms.Frobenius

/-- Explicit positive constant `C(β)` in Corollary 4.2 (`coro:gauss`) for `β > 1`. -/
def polyDecayRateConst (β : ℝ) : ℝ := (β - 1) / (144 * β * (7 : ℝ) ^ (β - 1))

/-- `polyDecayRateConst β` is strictly positive whenever `β > 1`. -/
theorem polyDecayRateConst_pos {β : ℝ} (hβ : 1 < β) : 0 < polyDecayRateConst β :=
  div_pos (sub_pos.mpr hβ) (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans hβ))
    (Real.rpow_pos_of_pos (by norm_num) _))

private lemma frobenius_norm_sq_eq_sum_sq_singularValues {n : ℕ} (L : Mat n n) :
    ‖L‖ ^ 2 = ∑ i : Fin n, (L.toEuclideanLin.singularValues i) ^ 2 := by
  let σ : Fin n → ℝ := fun i ↦ L.toEuclideanLin.singularValues i
  obtain ⟨W, Y₀, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary L
  have hM :=
    mul_diag_mul_tr_of_mul_tr Y₀.1ᵀ (by rw [transpose_transpose]; exact unitary_tr_mul W) σ
  have hLt : Lᵀ = Y₀.1ᵀ * diagonal σ * W.1ᵀ := by
    simpa [σ, transpose_mul, diagonal_transpose, Matrix.mul_assoc] using congrArg transpose hSVD
  rw [← hLt] at hM; simp only [transpose_transpose] at hM
  rw [frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show ∑ i, ∑ j, L i j ^ 2 = (Lᵀ * L).trace by rw [Finset.sum_comm]; simp [trace, diag_apply,
    Matrix.mul_apply, sq], hM, trace_mul_cycle, unitary_mul_tr Y₀, Matrix.one_mul]; simp [trace, σ]

private lemma sum_Icc_rpow_neg_le {M n : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n) {β : ℝ} (hβ : 1 < β) :
    ∑ m ∈ Finset.Icc M n, (m : ℝ) ^ (-β) ≤ ((M - 1 : ℕ) : ℝ) ^ (1 - β) / (β - 1) := by
  let g : ℝ → ℝ := fun t ↦ -(t ^ (1 - β)) / (β - 1); have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hg (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ^ (-β) ≤ g (m : ℝ) - g ((m - 1 : ℕ) : ℝ) := by
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-β)) (by exact_mod_cast
      (by omega : m - 1 < m) : ((m - 1 : ℕ) : ℝ) < m) ((ContinuousOn.neg (ContinuousOn.rpow_const
      continuousOn_id fun _ ht ↦ Or.inl (by dsimp; linarith [ht.1]))).div_const _) fun t ht ↦ by
        convert ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl (hm1.trans ht.1).ne')).neg
          ).div_const (β - 1) using 1
        rw [show (1 - β) - 1 = -β by ring]
        field_simp [hβ1.ne']
        ring
    rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring,
      div_one] at hslope
    rw [← hslope, Real.rpow_neg (hm1.trans hc.1).le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hm1.trans hc.1) β) (Real.rpow_le_rpow
      (hm1.trans hc.1).le hc.2.le (zero_lt_one.trans hβ).le)
  have htele :
      ∑ m ∈ Finset.Icc M n, (g (m : ℝ) - g ((m - 1 : ℕ) : ℝ)) = g n - g ((M - 1 : ℕ) : ℝ) := by
    induction n, hMn using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
        ring
  linarith [Finset.sum_le_sum (s := Finset.Icc M n) fun m hm ↦ hg m (le_trans hM
    (Finset.mem_Icc.mp hm).1), div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg
    (Nat.cast_nonneg n) (1 - β))) hβ1.le, show -g ((M - 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) ^ (1 - β) /
    (β - 1) by dsimp [g]; ring]

/-- **Polynomial spectral decay rate bound (`coro:gauss`)**: for `1 ≤ k`, `2 * k ≤ n`,
nonsingular `L_n`, and `σ_i² ≤ (i + 1)^{-β} σ_0²` with `β > 1`,
`α^{RBK} ≥ C(β) * k^β * σ_n² / ‖L_n‖_F²`. -/
theorem rbk_gaussian_polyDecay_rate_ge {k n : ℕ} (hk : 1 ≤ k) (h2kn : 2 * k ≤ n)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn : IsUnit L_n) {β : ℝ} (hβ : 1 < β)
    (hdecay : ∀ i : Fin n, (L_n.toEuclideanLin.singularValues i) ^ 2 ≤
      (((i.val : ℝ) + 1) ^ (-β)) * (L_n.toEuclideanLin.singularValues 0) ^ 2) :
    let σ : Fin n → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
    let j_last : Fin n := ⟨n - 1, by omega⟩
    polyDecayRateConst β * ((k : ℝ) ^ β * (σ j_last) ^ 2 / ‖L_n‖ ^ 2) ≤
      (expectedGaussianProj k n L_n).minPosSingularValue := by
  intro σ j_last; have hn0 : NeZero n := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := (by exact_mod_cast hk); have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hspec := minPosSingularValue_expectedGaussianProj_ge hk (by omega : k ≤ n) hLn
  have hrate : (1 / 36 : ℝ) ≤ gaussianRBKRateConst n k := by
    rw [gaussianRBKRateConst_def, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact le_max_left _ _
  have hfrob := frobenius_norm_sq_eq_sum_sq_singularValues L_n
  have hfrob_pos : 0 < ‖L_n‖ ^ 2 := hfrob ▸ Finset.sum_pos
    (fun i _ ↦ sq_pos_of_pos (singularValue_pos_of_isUnit hLn i)) ⟨j_last, Finset.mem_univ _⟩
  by_cases hk7 : k ≤ 7
  · have hC : polyDecayRateConst β * (k : ℝ) ^ (β - 1) ≤ 1 / 36 := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hkpos.le (by exact_mod_cast hk7 :
        (k : ℝ) ≤ 7) hβ1.le) (polyDecayRateConst_pos hβ).le).trans ?_
      rw [polyDecayRateConst, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) (β - 1)]
    have hkβ : (k : ℝ) ^ β = (k : ℝ) ^ (β - 1) * k := by
      rw [← Real.rpow_add_one hkpos.ne']
      congr 1
      ring
    have h1 : polyDecayRateConst β * (k : ℝ) ^ β ≤ gaussianRBKRateConst n k * k := by
      rw [hkβ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC.trans hrate) hkpos.le
    exact ((mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (σ j_last)) hfrob_pos.le)
      ).trans_eq' (by ring)).trans ((le_of_eq (by ring)).trans hspec.2.1)
  · let ℓ := k / 2; let M := k - ℓ - 1; let S_filt := Finset.univ.filter (fun i : Fin n ↦
      k ≤ i.val + ℓ + 2)
    have hS_pos : 0 < ∑ i ∈ S_filt, σ i ^ 2 := Finset.sum_pos (fun i _ ↦ sq_pos_of_pos
      (singularValue_pos_of_isUnit hLn i)) ⟨j_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [j_last, ℓ]; omega⟩⟩
    have hM1 : (k : ℝ) / 4 ≤ ((M - 1 : ℕ) : ℝ) := by
      have hk_le : (k : ℝ) ≤ 4 * ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [M, ℓ]; omega : k ≤ 4 * (M - 1))
      linarith
    have hℓ1 : (k : ℝ) / 4 ≤ (ℓ : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by dsimp [ℓ]; omega)]
      linarith [show (k : ℝ) ≤ 4 * ((ℓ - 1 : ℕ) : ℝ) by exact_mod_cast (by dsimp [ℓ]; omega)]
    have h4p : (0 : ℝ) < (4 : ℝ) ^ (β - 1) := by positivity
    have hS_le : ∑ i ∈ S_filt, σ i ^ 2 ≤ (∑ m ∈ Finset.Icc M n, (m : ℝ) ^ (-β)) * σ 0 ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ show σ i ^ 2 ≤ ((i.val + 1 : ℕ) : ℝ) ^ (-β) * σ 0 ^ 2 by
        simpa [σ] using hdecay i).trans <| by
        rw [← Finset.sum_mul, ← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ) ^ (-β))
          (g := fun i : Fin n ↦ i.val + 1) fun a _ b _ h ↦ Fin.ext (Nat.succ_inj.mp h)]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
          fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_filter, S_filt] at hi; dsimp [M]; omega,
          i.isLt⟩
    have hrpow : ((M - 1 : ℕ) : ℝ) ^ (1 - β) ≤ (4 : ℝ) ^ (β - 1) * (k : ℝ) ^ (1 - β) := (show
      ((M - 1 : ℕ) : ℝ) ^ (1 - β) ≤ ((k : ℝ) / 4) ^ (1 - β) by
        rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hM1 hβ1.le)).trans_eq
      (by rw [div_eq_mul_inv, Real.mul_rpow hkpos.le (by norm_num), mul_comm,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 2; ring)
    have hS_up := hS_le.trans ((mul_le_mul (sum_Icc_rpow_neg_le (M := M) (n := n) (by omega)
      (by omega) hβ) (hfrob ▸ Finset.single_le_sum (fun i _ ↦ sq_nonneg (σ i))
      (Finset.mem_univ 0)) (sq_nonneg _) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      hβ1.le)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hβ1.le)
      hfrob_pos.le))
    have hC_bd : polyDecayRateConst β ≤ (1 / 36 : ℝ) * ((β - 1) / (4 * (4 : ℝ) ^ (β - 1))) := by
      rw [polyDecayRateConst, show (1 / 36 : ℝ) * ((β - 1) / (4 * (4 : ℝ) ^ (β - 1))) =
        (β - 1) / (144 * 1 * (4 : ℝ) ^ (β - 1)) by ring]
      exact div_le_div_of_nonneg_left hβ1.le (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left
        (by linarith) (by norm_num)) (Real.rpow_le_rpow (by norm_num) (by norm_num) hβ1.le)
        h4p.le (by positivity))
    have hmain : (1 / 36 : ℝ) * ((β - 1) / (4 * (4 : ℝ) ^ (β - 1))) * ((k : ℝ) ^ β * σ j_last ^ 2
        / ‖L_n‖ ^ 2) ≤ (1 / 36 : ℝ) * (((ℓ : ℝ) - 1) * σ j_last ^ 2 / ∑ i ∈ S_filt, σ i ^ 2) :=
      by
        rw [mul_assoc, show ((β - 1) / (4 * (4 : ℝ) ^ (β - 1))) * ((k : ℝ) ^ β * σ j_last ^ 2 /
            ‖L_n‖ ^ 2) = (k / 4) * σ j_last ^ 2 / (((4 : ℝ) ^ (β - 1) * (k : ℝ) ^ (1 - β) /
            (β - 1)) * ‖L_n‖ ^ 2) by
          rw [show (k : ℝ) ^ β = k / (k : ℝ) ^ (1 - β) by rw [div_eq_mul_inv, ← Real.rpow_neg
            hkpos.le, ← Real.rpow_one_add' hkpos.le (by linarith)]; congr 1; ring]
          have hkrp : (k : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
          field_simp [h4p.ne', hβ1.ne', hfrob_pos.ne', hkrp]]
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg (by linarith [hℓ1]) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hℓ1 (sq_nonneg _)) hS_pos hS_up) (by norm_num)
    exact ((mul_le_mul_of_nonneg_right hC_bd (by positivity)).trans (hmain.trans
      (mul_le_mul_of_nonneg_right hrate (div_nonneg (mul_nonneg (by linarith [hℓ1, hkpos])
        (sq_nonneg _)) hS_pos.le)))).trans (hspec.2.2 ℓ (by omega) (by omega))

private lemma integral_gram_col_zero_sq_ge {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (i : Fin n) :
    (k : ℝ) ≤ ∫ G : Mat k n, ((Gᵀ * G) i 0) ^ 2 ∂(stdGaussianMatrix k n) := by
  let μ₀ := stdGaussianMatrix k n; obtain ⟨hmem4, hmean0, hsq1, hind⟩ :=
    stdGaussianMatrix_entry_moments k n
  have hmem2 (r : Fin k) (c : Fin n) : MemLp (fun G : Mat k n ↦ G r c * G r 0) 2 μ₀ :=
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    (hmem4 (r, c)).fun_mul (hmem4 (r, 0))
  by_cases hi0 : i = 0
  · subst hi0
    have hfun : (fun G : Mat k n ↦ (Gᵀ * G) 0 0) = fun G ↦ ∑ r : Fin k, G r 0 ^ 2 :=
      funext fun G ↦ by rw [Matrix.mul_apply]; simp [sq]
    have hmean : ∫ G : Mat k n, (Gᵀ * G) 0 0 ∂μ₀ = k := by
      rw [hfun, integral_finsetSum Finset.univ
        fun r _ ↦ ((hmem4 (r, 0)).mono_exponent (by norm_num)).integrable_sq]
      simp [fun r ↦ hsq1 (r, 0)]
    have hvar := variance_nonneg (fun G : Mat k n ↦ (Gᵀ * G) 0 0) μ₀
    rw [variance_eq_sub (hfun ▸ memLp_finsetSum Finset.univ fun r _ ↦ by
      simpa [sq] using hmem2 r 0), hmean] at hvar
    simp only [Pi.pow_apply] at hvar; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  · have hterm (r s : Fin k) : Integrable (fun G : Mat k n ↦ (G r i * G r 0) * (G s i * G s 0))
        μ₀ := (hmem2 r i).integrable_mul (hmem2 s i)
    have hme (a : Fin k) (b : Fin n) : AEStronglyMeasurable (fun G : Mat k n ↦ G a b) μ₀ :=
      Matrix.measurable_apply.aestronglyMeasurable
    have hne (r : Fin k) : (r, i) ≠ (r, (0 : Fin n)) := fun h ↦ hi0 (congrArg Prod.snd h)
    have hdiag (r : Fin k) : ∫ G : Mat k n, (G r i * G r 0) * (G r i * G r 0) ∂μ₀ = 1 := by
      have hsq_eq : (fun G : Mat k n ↦ (G r i * G r 0) * (G r i * G r 0)) =
          fun G ↦ G r i ^ 2 * G r 0 ^ 2 := funext fun G ↦ by ring
      rw [hsq_eq]
      simpa only [Pi.mul_apply, Function.comp_apply, hsq1 (r, i), hsq1 (r, 0), one_mul] using
        ((hind.indepFun (hne r)).comp (continuous_pow 2).measurable
          (continuous_pow 2).measurable).integral_mul_eq_mul_integral
          ((continuous_pow 2).measurable.comp Matrix.measurable_apply).aestronglyMeasurable
          ((continuous_pow 2).measurable.comp Matrix.measurable_apply).aestronglyMeasurable
    have hoff {r s : Fin k} (hrs : r ≠ s) :
        ∫ G : Mat k n, (G r i * G r 0) * (G s i * G s 0) ∂μ₀ = 0 := by
      have hf : ∀ c d : Fin n, (r, c) ≠ (s, d) := fun _ _ h ↦ hrs (congrArg Prod.fst h)
      have h0r := (hind.indepFun (hne r)).integral_mul_eq_mul_integral (hme r i) (hme r 0)
      simp only [Pi.mul_apply, hmean0 (r, i), zero_mul] at h0r
      simpa only [Pi.mul_apply, h0r, zero_mul] using (hind.indepFun_mul_mul
        (fun _ ↦ Matrix.measurable_apply) (r, i) (r, 0) (s, i) (s, 0) (hf i i) (hf i 0) (hf 0 i)
        (hf 0 0)).integral_mul_eq_mul_integral ((hme r i).mul (hme r 0)) ((hme s i).mul (hme s 0))
    have hsum_eq : (fun G : Mat k n ↦ ((Gᵀ * G) i 0) ^ 2) = fun G ↦
        ∑ r : Fin k, ∑ s : Fin k, (G r i * G r 0) * (G s i * G s 0) := funext fun G ↦ by
      rw [sq, Matrix.mul_apply, Finset.sum_mul]; simp_rw [transpose_apply, Finset.mul_sum]
    have hsum_int : Integrable
        (fun G ↦ ∑ r : Fin k, ∑ s : Fin k, (G r i * G r 0) * (G s i * G s 0)) μ₀ :=
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun s _ ↦ hterm r s
    rw [hsum_eq, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hterm r s]
    simp_rw [integral_finsetSum Finset.univ fun s _ ↦ hterm _ s]
    rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_eq_single r (fun _ _ hrs ↦ hoff hrs.symm)
      (fun h ↦ absurd (Finset.mem_univ r) h)]; simp [hdiag]

/-- **mSGD step-size upper bound from second-moment contraction (`coro:gauss`, line 894)**:
if `k ≥ 1`, `n ≥ 1`, `IsUnit L_n`, `η > 0`, and the minibatch SGD operator `I - (η / k) Aᵀ A`
satisfies `𝔼‖(I - (η / k) Aᵀ A) v‖² ≤ ‖v‖² - η ⟪v, Q_n v⟫` on all `v` under
`A = Z₁ L_nᵀ` (`Z₁ ~ stdGaussianMatrix k n`), then `η ≤ k / ‖L_n‖_F²`. -/
theorem msgd_stepSize_le_of_secondMoment_contraction {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn : IsUnit L_n) {η : ℝ} (hη : 0 < η)
    (hcontract : ∀ v : EuclideanSpace ℝ (Fin n),
      ∫ Z₁ : Matrix (Fin k) (Fin n) ℝ,
        ‖v - (η / (k : ℝ)) • (Z₁ * L_nᵀ)ᵀ.toEuclideanLin ((Z₁ * L_nᵀ).toEuclideanLin v)‖ ^ 2
        ∂(stdGaussianMatrix k n) ≤ ‖v‖ ^ 2 - η * ⟪v, (L_n * L_nᵀ).toEuclideanLin v⟫_ℝ) :
    η ≤ (k : ℝ) / ‖L_n‖ ^ 2 := by
  have hn0 : NeZero n := ⟨by omega⟩; let μ₀ := stdGaussianMatrix k n
  let σ : Fin n → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
  have hσ0 : 0 < σ 0 := singularValue_pos_of_isUnit hLn 0
  obtain ⟨W, Y, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary L_nᵀ
  have hLnt : L_nᵀ = W.1 * diagonal σ * Y.1 := by
    simpa [σ, singularValues_transpose_apply] using hSVD
  have hLn_eq : L_n = Y.1ᵀ * diagonal σ * W.1ᵀ := by
    simpa [transpose_mul, diagonal_transpose, Matrix.mul_assoc] using congrArg transpose hLnt
  let e₀ : Vec n := EuclideanSpace.single 0 1; let v := Y.1ᵀ.toEuclideanLin e₀
  let g (Z₁ : Mat k n) := (Z₁ * L_nᵀ)ᵀ.toEuclideanLin ((Z₁ * L_nᵀ).toEuclideanLin v)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
  have hv_norm : ‖v‖ ^ 2 = 1 :=
    (norm_sq_isometry_of_tr_mul (by simpa using unitary_mul_tr Y) e₀).trans he₀
  have hYv : Y.1.toEuclideanLin v = e₀ := WithLp.ofLp_injective 2 <| by
    change Y.1 *ᵥ (Y.1ᵀ *ᵥ e₀.ofLp) = _; rw [mulVec_mulVec, unitary_mul_tr Y, one_mulVec]
  have hLnt_v : L_nᵀ.toEuclideanLin v = σ 0 • W.1.toEuclideanLin e₀ := by
    rw [hLnt, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, hYv,
      show (diagonal σ).toEuclideanLin e₀ = σ 0 • e₀ by
        ext i; change (diagonal σ *ᵥ e₀.ofLp) i = _; rw [mulVec_diagonal]
        by_cases hi : i = 0 <;> simp [e₀, hi], map_smul]
  have hQn_v : ⟪v, (L_n * L_nᵀ).toEuclideanLin v⟫_ℝ = σ 0 ^ 2 := by
    rw [show ⟪v, (L_n * L_nᵀ).toEuclideanLin v⟫_ℝ = ‖L_nᵀ.toEuclideanLin v‖ ^ 2 by
      conv_lhs => rhs; lhs; rw [← transpose_transpose L_n]
      exact inner_transpose_mul_self_toEuclideanLin L_nᵀ v, hLnt_v, norm_smul,
      Real.norm_of_nonneg hσ0.le, mul_pow,
      (norm_sq_isometry_of_tr_mul (unitary_tr_mul W) e₀).trans he₀, mul_one]
  have hu_pt (Z₁ : Mat k n) : ⟪v, g Z₁⟫_ℝ = σ 0 ^ 2 * ((Z₁ * W.1)ᵀ * (Z₁ * W.1)) 0 0 ∧
      ‖g Z₁‖ ^ 2 = ∑ i : Fin n, σ i ^ 2 * σ 0 ^ 2 * (((Z₁ * W.1)ᵀ * (Z₁ * W.1)) i 0) ^ 2 := by
    let G := Z₁ * W.1
    have hu_eq : (Z₁ * L_nᵀ).toEuclideanLin v = σ 0 • G.toEuclideanLin e₀ := by
      rw [mul_toEuclideanLin_apply, hLnt_v, map_smul, ← mul_toEuclideanLin_apply]
    refine ⟨?_, ?_⟩
    · dsimp only [g]; rw [← mul_toEuclideanLin_apply, inner_transpose_mul_self_toEuclideanLin,
        hu_eq, norm_smul, Real.norm_of_nonneg hσ0.le, mul_pow, show ‖G.toEuclideanLin e₀‖ ^ 2 =
        (Gᵀ * G) 0 0 by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, toEuclideanLin, toLpLin_apply,
          Matrix.mul_apply, sq]]
    · rw [show g Z₁ = (Y.1ᵀ * (diagonal σ * (Gᵀ * G))).toEuclideanLin (σ 0 • e₀) by
        dsimp only [g]; rw [hu_eq, transpose_mul, transpose_transpose, hLn_eq]
        simp only [Matrix.mul_assoc, mul_toEuclideanLin_apply, map_smul]
        rw [← mul_toEuclideanLin_apply W.1ᵀ Z₁ᵀ, ← transpose_mul], mul_toEuclideanLin_apply,
        norm_sq_isometry_of_tr_mul (by simpa using unitary_mul_tr Y), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd : ((diagonal σ * (Gᵀ * G)).toEuclideanLin e₀) i = σ i * (Gᵀ * G) i 0 := by
        rw [mul_toEuclideanLin_apply]; change (diagonal σ *ᵥ ((Gᵀ * G) *ᵥ e₀.ofLp)) i = _
        rw [mulVec_diagonal]; simp [mulVec, dotProduct, e₀]
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hd, Real.norm_eq_abs, sq_abs]; ring
  obtain ⟨hmem4, _, hsq1, _⟩ := stdGaussianMatrix_entry_moments k n
  have hG00_fn : (fun G : Mat k n ↦ (Gᵀ * G) 0 0) = fun G ↦ ∑ r : Fin k, G r 0 ^ 2 :=
    funext fun G ↦ by rw [Matrix.mul_apply]; simp [sq]
  have h00_int (r : Fin k) := ((hmem4 (r, 0)).mono_exponent (by norm_num)).integrable_sq
  have hG_00_int := hG00_fn ▸ integrable_finsetSum Finset.univ fun r _ ↦ h00_int r
  have hG_i0_sq_int (i : Fin n) : Integrable (fun G : Mat k n ↦ ((Gᵀ * G) i 0) ^ 2) μ₀ :=
    MemLp.integrable_sq <| by
      rw [show (fun G : Mat k n ↦ (Gᵀ * G) i 0) = fun G ↦ ∑ r : Fin k, G r i * G r 0 from
        funext fun G ↦ by rw [Matrix.mul_apply]; simp]
      exact memLp_finsetSum Finset.univ fun r _ ↦
        have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
        (hmem4 (r, i)).fun_mul (hmem4 (r, 0))
  let t₁ (G : Mat k n) := 1 - 2 * (η / k) * σ 0 ^ 2 * (Gᵀ * G) 0 0
  let t₂ (G : Mat k n) := (η / k) ^ 2 * ∑ i : Fin n, σ i ^ 2 * σ 0 ^ 2 * ((Gᵀ * G) i 0) ^ 2
  have hmp_W := measurePreserving_mul_right_stdGaussianMatrix (m := k) (unitary_tr_mul W)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hI_eq : ∫ Z₁ : Mat k n, ‖v - (η / k) • g Z₁‖ ^ 2 ∂μ₀ = 1 - 2 * η * σ 0 ^ 2 +
      (η / k) ^ 2 * ∑ i : Fin n, σ i ^ 2 * σ 0 ^ 2 * ∫ G, ((Gᵀ * G) i 0) ^ 2 ∂μ₀ := by
    have ht1_int : Integrable t₁ μ₀ := (integrable_const (1 : ℝ)).sub (hG_00_int.const_mul _)
    have ht2_int : Integrable t₂ μ₀ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hG_i0_sq_int i).const_mul _).const_mul _
    have hG00 : ∫ G : Mat k n, (Gᵀ * G) 0 0 ∂μ₀ = k := by
      rw [hG00_fn, integral_finsetSum Finset.univ fun r _ ↦ h00_int r]; simp [fun r ↦ hsq1 (r, 0)]
    have hm : Measurable (fun G : Mat k n ↦ t₁ G + t₂ G) := by
      dsimp only [t₁, t₂]; simp only [Matrix.mul_apply, transpose_apply]; fun_prop
    have hlhs (Z₁ : Mat k n) : ‖v - (η / k) • g Z₁‖ ^ 2 = t₁ (Z₁ * W.1) + t₂ (Z₁ * W.1) := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, hv_norm, (hu_pt Z₁).1, (hu_pt Z₁).2]
      dsimp [t₁, t₂]; ring
    simp_rw [hlhs]
    rw [← integral_map hmp_W.measurable.aemeasurable hm.aestronglyMeasurable,
      hmp_W.map_eq, integral_add ht1_int ht2_int,
      show ∫ G, t₁ G ∂μ₀ = ∫ G, (1 : ℝ) ∂μ₀ - ∫ G, 2 * (η / k) * σ 0 ^ 2 * (Gᵀ * G) 0 0 ∂μ₀
        from integral_sub (integrable_const _) (hG_00_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hG00]
    dsimp only [t₂]; rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hG_i0_sq_int i).const_mul _]
    simp only [integral_const_mul]
    rw [show 1 - 2 * (η / k) * σ 0 ^ 2 * k = 1 - 2 * η * σ 0 ^ 2 by field_simp [hkpos.ne']]
  have hsum_ge : (k : ℝ) * σ 0 ^ 2 * ∑ i : Fin n, σ i ^ 2 ≤
      ∑ i : Fin n, σ i ^ 2 * σ 0 ^ 2 * ∫ G : Mat k n, ((Gᵀ * G) i 0) ^ 2 ∂μ₀ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      linarith [mul_le_mul_of_nonneg_left (integral_gram_col_zero_sq_ge hk i)
        (mul_nonneg (sq_nonneg (σ i)) (sq_nonneg (σ 0)))]
  have hc := hcontract v; change ∫ Z₁ : Mat k n, ‖v - (η / k) • g Z₁‖ ^ 2 ∂μ₀ ≤ _ at hc
  rw [hI_eq, hv_norm, hQn_v] at hc; rw [frobenius_norm_sq_eq_sum_sq_singularValues]
  have hle1 : (η / k) * ∑ i : Fin n, σ i ^ 2 ≤ 1 := le_of_mul_le_mul_left (by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg (η / k))
    have h2 : (η / k) ^ 2 * (k * σ 0 ^ 2 * ∑ i : Fin n, σ i ^ 2) =
      (η * σ 0 ^ 2) * ((η / k) * ∑ i : Fin n, σ i ^ 2) := by field_simp [hkpos.ne']
    linarith) (mul_pos hη (sq_pos_of_pos hσ0))
  rw [div_mul_eq_mul_div, div_le_one hkpos] at hle1
  exact (le_div_iff₀ (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (singularValue_pos_of_isUnit hLn i))
    ⟨0, Finset.mem_univ 0⟩)).mpr hle1

/-- **mSGD spectral rate upper bound (`eq:coro_gauss_msgd` in `coro:gauss`)**: under second-moment
contraction with `η > 0`, the expected mSGD contraction matrix `P_mSGD := η • Q_n` satisfies
`P_mSGD.PosDef`, `P_mSGD ≤ 1`, and `P_mSGD.minPosSingularValue ≤ k * σ_n^2 / ‖L_n‖_F^2`. -/
theorem msgd_spectral_rate_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn : IsUnit L_n) {η : ℝ} (hη : 0 < η)
    (hcontract : ∀ v : EuclideanSpace ℝ (Fin n),
      ∫ Z₁ : Matrix (Fin k) (Fin n) ℝ,
        ‖v - (η / (k : ℝ)) • (Z₁ * L_nᵀ)ᵀ.toEuclideanLin ((Z₁ * L_nᵀ).toEuclideanLin v)‖ ^ 2
        ∂(stdGaussianMatrix k n) ≤ ‖v‖ ^ 2 - η * ⟪v, (L_n * L_nᵀ).toEuclideanLin v⟫_ℝ) :
    let Q_n := L_n * L_nᵀ; let P_mSGD := η • Q_n
    let σ : Fin n → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
    let j_last : Fin n := ⟨n - 1, by omega⟩
    P_mSGD.PosDef ∧ P_mSGD ≤ 1 ∧ P_mSGD.minPosSingularValue ≤ (k : ℝ) * (σ j_last) ^ 2 / ‖L_n‖ ^ 2
    := by
  intro Q_n P_mSGD σ j_last; have hn0 : NeZero n := ⟨by omega⟩
  have hP_pd : P_mSGD.PosDef := (PosDef.of_dotProduct_mulVec_pos (by simpa only
      [conjTranspose_eq_transpose_of_trivial] using (posSemidef_self_mul_conjTranspose L_n
      ).isHermitian) fun x hx ↦ by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact dotProduct_self_star_pos_iff.mpr fun h0 ↦ hx
      (mulVec_transpose_cancel hLn (h0.trans (mulVec_zero L_nᵀ).symm))).smul hη
  have hP_le : P_mSGD ≤ 1 := by
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_one.sub hP_pd.isHermitian, fun x ↦ ?_⟩
    let v : Vec n := WithLp.toLp 2 x
    have hnn := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hcontract v)
    have hxx : x ⬝ᵥ x = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
    have hxQx : x ⬝ᵥ (Q_n *ᵥ x) = ⟪v, Q_n.toEuclideanLin v⟫_ℝ := by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply,
        dotProduct_comm]
    rw [star_trivial, sub_mulVec, dotProduct_sub, one_mulVec, smul_mulVec, dotProduct_smul,
      smul_eq_mul, hxx, hxQx]
    linarith
  obtain ⟨W, Y, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary L_n
  have hP_svd : P_mSGD = W.1 * diagonal (fun i : Fin n ↦ η * σ i ^ 2) * W.1ᵀ := by
    have hQn : Q_n = W.1 * diagonal (fun i : Fin n ↦ σ i ^ 2) * W.1ᵀ := by
      dsimp only [Q_n]; rw [show L_n = W.1 * diagonal σ * Y.1 by simpa [σ] using hSVD]
      exact mul_diag_mul_tr_of_mul_tr W.1 (unitary_mul_tr Y) σ
    rw [show P_mSGD = η • Q_n from rfl, hQn]; ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, diagonal_apply, transpose_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring
  have hmin_eq : P_mSGD.minPosSingularValue = η * σ j_last ^ 2 := by
    have hnn (i : Fin n) : 0 ≤ η * σ i ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    have hanti : Antitone fun i : Fin n ↦ ‖η * σ i ^ 2‖ := fun i j hij ↦ by
      simpa [Real.norm_of_nonneg (hnn i), Real.norm_of_nonneg (hnn j)] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L_n.toEuclideanLin.singularValues_nonneg j)
          (L_n.toEuclideanLin.singularValues_antitone hij) 2) hη.le
    rw [minPosSingularValue_def, P_mSGD.rank_of_isUnit hP_pd.isUnit, Fintype.card_fin, hP_svd,
      show W.1ᵀ = ↑(star W) from rfl, singularValues_toEuclideanLin_mul_unitary _ (star W),
      singularValues_toEuclideanLin_unitary_mul _ W,
      show (diagonal fun i : Fin n ↦ η * σ i ^ 2).toEuclideanLin = toLin
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (diagonal fun i : Fin n ↦ η * σ i ^ 2) by simp [toEuclideanLin_eq_toLin_orthonormal],
      singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ)
        (fun i : Fin n ↦ η * σ i ^ 2) (Equiv.refl _) hanti j_last]
    exact Real.norm_of_nonneg (hnn j_last)
  refine ⟨hP_pd, hP_le, ?_⟩; rw [hmin_eq, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (msgd_stepSize_le_of_secondMoment_contraction hk hn hLn hη hcontract) (sq_nonneg _)

/-- **Corollary 4.2**: under polynomial spectral decay
`σ_i² ≤ (i + 1)^{-β} σ_0²` (`β > 1`, `1 ≤ k`, `2 * k ≤ n`), Gaussian RBK attains
`α^{RBK} ≥ C(β) k^β σ_n^2 / ‖L_n‖_F^2`, whereas any mSGD step size `η > 0` satisfying second-moment
contraction has convergence rate `α^{mSGD} ≤ k σ_n^2 / ‖L_n‖_F^2`. -/
theorem coro_gauss {k n : ℕ} (hk : 1 ≤ k) (h2kn : 2 * k ≤ n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQn : (topLeftBlock Q).PosDef)
    {L_n : Matrix (Fin n) (Fin n) ℝ} (hLn_eq : topLeftBlock Q = L_n * L_nᵀ) {β : ℝ} (hβ : 1 < β)
    (hdecay : ∀ i : Fin n, (L_n.toEuclideanLin.singularValues i) ^ 2 ≤
      (((i.val : ℝ) + 1) ^ (-β)) * (L_n.toEuclideanLin.singularValues 0) ^ 2) :
    let Pbar := expectedGaussianProj k n L_n
    let σ : Fin n → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
    let j_last : Fin n := ⟨n - 1, by omega⟩
    0 < polyDecayRateConst β ∧
    polyDecayRateConst β * ((k : ℝ) ^ β * (σ j_last) ^ 2 / ‖L_n‖ ^ 2) ≤ Pbar.minPosSingularValue ∧
    (∀ {η : ℝ}, 0 < η → (∀ v : EuclideanSpace ℝ (Fin n), ∫ Z₁ : Matrix (Fin k) (Fin n) ℝ,
      ‖v - (η / (k : ℝ)) • (Z₁ * L_nᵀ)ᵀ.toEuclideanLin ((Z₁ * L_nᵀ).toEuclideanLin v)‖ ^ 2
      ∂(stdGaussianMatrix k n) ≤ ‖v‖ ^ 2 - η * ⟪v, (topLeftBlock Q).toEuclideanLin v⟫_ℝ) →
      (η • topLeftBlock Q).PosDef ∧ (η • topLeftBlock Q) ≤ 1 ∧
      (η • topLeftBlock Q).minPosSingularValue ≤ (k : ℝ) * (σ j_last) ^ 2 / ‖L_n‖ ^ 2) := by
  have hLn_unit : IsUnit L_n := hQn.isUnit_of_eq_mul_transpose_self hLn_eq
  refine ⟨polyDecayRateConst_pos hβ, rbk_gaussian_polyDecay_rate_ge hk h2kn hLn_unit hβ hdecay,
    fun hη hc ↦ by rw [hLn_eq] at hc ⊢; exact msgd_spectral_rate_le hk (by omega) hLn_unit hη hc⟩

/-- Concrete intended-domain non-vacuity witness (`n = 12`, `k = 6`, `β = 2`): constructs a
genuinely inconsistent, polynomially decaying Gaussian least-squares system (`x^* ≠ 0`,
`gaussianStatRisk Q x^* = 1 > 0`) together with its i.i.d. Gaussian block stream `D_seq`, and
simultaneously verifies `thm:rbk_gaussian` (`eq:alpha-bound`, `eq:variance-gauss`) and
`coro:gauss`. -/
theorem rbk_gaussian_witness :
    let L : Matrix (Fin 13) (Fin 13) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = Fin.last 12 then 1 else ((i.val : ℝ) + 1)⁻¹)
      else if i = Fin.last 12 ∧ j = 0 then 1 else 0
    let Q : Matrix (Fin 13) (Fin 13) ℝ := L * Lᵀ
    let L_n : Matrix (Fin 12) (Fin 12) ℝ := L.submatrix Fin.castSucc Fin.castSucc
    let Ω := ℕ → Matrix (Fin 6) (Fin 13) ℝ
    let μ : Measure Ω := Measure.infinitePi (fun _ ↦ stdGaussianMatrix 6 13)
    let D_seq : ℕ → Ω → Matrix (Fin 6) (Fin 12) ℝ × EuclideanSpace ℝ (Fin 6) :=
      fun t ω ↦ splitGaussianData (ω t * Lᵀ)
    let xStar := gaussianStatLSSol Q; let Pbar := expectedGaussianProj 6 12 L_n
    let α := Pbar.minPosSingularValue; let V := gaussianRBKStepVariance 6 Q
    let σ : Fin 12 → ℝ := fun i ↦ L_n.toEuclideanLin.singularValues i
    Q.PosSemidef ∧ (topLeftBlock Q).PosDef ∧ xStar ≠ 0 ∧ gaussianStatRisk Q xStar = 1 ∧
      Pbar.PosDef ∧ Pbar ≤ 1 ∧ 0 < α ∧ V ≤ (200 / (σ ⟨11, by decide⟩) ^ 2) *
      gaussianStatRisk Q xStar ∧ polyDecayRateConst 2 * ((6 : ℝ) ^ (2 : ℝ) *
      (σ ⟨11, by decide⟩) ^ 2 / ‖L_n‖ ^ 2) ≤ α ∧ (∀ (x₀ : EuclideanSpace ℝ (Fin 12)) (T : ℕ),
      ‖(∫ ω, randBlockIterate (rbkMassMatrix 6 12) D_seq x₀ T ω ∂μ) - xStar‖ ≤
        (1 - α) ^ T * ‖x₀ - xStar‖) := by
  intro L
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.ofDual_lt_ofDual.mp hij
    dsimp only [L]; rw [of_apply, ite_eq_right (ne_of_lt hij'), ite_eq_right fun h ↦
      (lt_of_lt_of_le hij' (Fin.le_last j)).ne h.1]
  have hLn_diag : L.submatrix Fin.castSucc Fin.castSucc =
      diagonal (fun i : Fin 12 ↦ ((i.val : ℝ) + 1)⁻¹) := by
    ext i j; dsimp only [L]; rw [submatrix_apply, of_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Fin.castSucc_ne_last i)]; rfl
    · rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.castSucc_inj.mp h),
        ite_eq_right fun h ↦ Fin.castSucc_ne_last i h.1]
  intro Q L_n Ω μ D_seq xStar Pbar α V σ; let d : Fin 12 → ℝ := fun i ↦ ((i.val : ℝ) + 1)⁻¹
  have hd_pos (i : Fin 12) : 0 < d i := by dsimp [d]; positivity
  have hQ_psd : Q.PosSemidef := by
    simpa only [Q, conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L
  have hLn_eq : topLeftBlock Q = L_n * L_nᵀ := posDef_topLeft_mul_transpose hL_tri rfl
  have hQn_pd : (topLeftBlock Q).PosDef := by
    dsimp only [L_n] at hLn_eq ⊢; rw [hLn_eq, hLn_diag, diagonal_transpose, diagonal_mul_diagonal,
      posDef_diagonal_iff]; exact fun i ↦ mul_self_pos.mpr (hd_pos i).ne'
  have hσ_eq (i : Fin 12) : σ i = d i := by
    have hd_anti : Antitone fun j : Fin 12 ↦ ‖d ((Equiv.refl (Fin 12)) j)‖ := fun a b hab ↦ by
      simpa only [Equiv.refl_apply, Real.norm_of_nonneg (hd_pos a).le,
        Real.norm_of_nonneg (hd_pos b).le, d] using inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Fin.val_le_of_le hab) : (a.val : ℝ) + 1 ≤ b.val + 1)
    dsimp only [σ, L_n]; rw [hLn_diag]
    simpa [Real.norm_of_nonneg (hd_pos i).le, ← toEuclideanLin_eq_toLin_orthonormal] using
      singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 12) ℝ) d (Equiv.refl (Fin 12))
        hd_anti i
  have hdecay (i : Fin 12) : σ i ^ 2 ≤ (((i.val : ℝ) + 1) ^ (-(2 : ℝ))) * σ 0 ^ 2 := by
    rw [hσ_eq i, hσ_eq 0, Real.rpow_neg (by positivity)]; norm_num [d]
  have hrisk : gaussianStatRisk Q xStar = 1 := by
    have h := statResidual_props hQ_psd hL_tri rfl hQn_pd; rw [← h.2.2.2, h.2.1]; simp [L]
  have hx_ne : xStar ≠ 0 := fun hx0 ↦ by
    let ℓ_head : Vec 12 := WithLp.toLp 2 (fun i : Fin 12 ↦ L (Fin.last 12) i.castSucc)
    have hmul : (L_nᵀ *ᵥ xStar.ofLp) 0 = ℓ_head 0 := by
      dsimp only [xStar]; rw [gaussianStatLSSol_eq_inv_transpose_mulVec hL_tri (Q := Q) rfl hQn_pd]
      change (L_nᵀ *ᵥ (L_nᵀ⁻¹ *ᵥ ℓ_head.ofLp)) 0 = ℓ_head 0; rw [mulVec_mulVec, mul_nonsing_inv _
        (det_transpose_isUnit (hQn_pd.isUnit_of_eq_mul_transpose_self hLn_eq)), one_mulVec]
    rw [hx0] at hmul; simp [ℓ_head, L] at hmul
  have hcoro := coro_gauss (by decide : 1 ≤ 6) (by decide : 2 * 6 ≤ 12) hQn_pd hLn_eq
    (by norm_num : (1 : ℝ) < 2) hdecay
  have hthm := rbk_gaussian_theorem (by decide : 6 ≤ 6) (by decide : 2 * 6 ≤ 12) hQ_psd hQn_pd
    hLn_eq ((iIndepFun_infinitePi (fun _ ↦ measurable_id)).comp
      (fun _ Z ↦ splitGaussianData (Z * Lᵀ)) (fun _ ↦ measurable_splitMul 6 L))
    (fun _ ↦ (measurable_splitMul 6 L).comp (measurable_pi_apply _)) fun t ↦
      hasLaw_splitMul rfl (measurable_pi_apply t) ⟨(measurable_pi_apply t).aemeasurable,
        Measure.infinitePi_map_eval _ t⟩
  exact ⟨hQ_psd, hQn_pd, hx_ne, hrisk, (hthm 0).1, (hthm 0).2.1, (hthm 0).2.2.1,
    (hthm 0).2.2.2.2.2.2.2.2.2.2, hcoro.2.1, fun x₀ T ↦ (hthm x₀).2.2.2.2.1 T⟩

end CorollaryGauss

end Papers.arxiv_2502_00882
