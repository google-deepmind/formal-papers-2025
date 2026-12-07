module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.GeneralHorizonLp

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# General-Horizon Closed-Loop Bellman Tail Reduction (`T ≥ 2`)

General-horizon ($T = k + 2 \ge 2$) closed-loop stochastic dynamic programming tail reduction
for `IsGaussianLDSBORealization`, supporting the general-$T$ closed-loop proof of Theorem 1
(`newfile.tex:1337-1339`, Section 4.1 `newfile.tex:1403-1495`):

1. **Stage-`(T - 2)` closed-loop tail reduction (`expectedFiniteHorizonCost_tail_eq_and_ge`)**:
   disintegrates the final two stages $(k, k + 1, k + 2)$ via
   `map_ldsboHistory_ldsboState_eq_compProd` and independence of the noise shocks $(w_{k+1}, z_k)$,
   yielding the lower bound $\mathbb{E}[\mathrm{bellmanTwoStepObj}_{T}(\hat{x}_{k|k-1},
   \Sigma_{k|k-1}, u_k)]$ with equality when stage $k + 1$ applies $u_{k+1}^{\mathrm{LQG}}$.
2. **Strict cost improvement (`expectedFiniteHorizonCost_tailLQGStagePolicy_lt_of_Bellman`)**:
   if $u_k \in L^2(P)$ achieves pointwise no-worse and strictly smaller stage-$k$ Bellman
   cost-to-go on a set of positive $P$-measure, then `tailLQGStagePolicy ... u_k` is finite-cost
   and strictly improves `expectedFiniteHorizonCost`.

## Main declarations

- `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_tail_eq_and_ge`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost_tailLQGStagePolicy_lt_of_Bellman`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Eq. `(3.3)` / Sec. 4.4 (`newfile.tex:1324, 1577-1624`, $T \ge 2$ stage `T - 2`):
  `expectedFiniteHorizonCost_tail_eq_and_ge`,
  `expectedFiniteHorizonCost_tailLQGStagePolicy_lt_of_Bellman`.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_11555

section GeneralHorizonBellman

private lemma integral_lastStageValue_step_eq {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {covX : Matrix n n ℝ}
    (_hCovW : covW.PosSemidef) (hCovZ : covZ.PosDef) (hCovX : covX.PosSemidef)
    (k : ℕ) (xhat : n → ℝ) (u : p → ℝ) :
    let covNext := bilinearKalmanCovStep A C₀ C covW covZ covX u
    let ν_x := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX
    let ν_z := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ m) covZ
    ∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m,
        (q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp) + u ⬝ᵥ (R *ᵥ u) +
          lastStageValue A B Q Q_T R covW (k + 2)
            (bilinearKalmanStateStep A B C₀ C covZ xhat covX u
              (bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp + q.2.ofLp))
            covNext) ∂(ν_x.prod ν_z) =
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) xhat covX u := by
  intro covNext ν_x ν_z
  have hLp_x : ∀ i : n, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp i)
      2 (ν_x.prod ν_z) := fun i ↦
    (memLp_ofLp_multivariateGaussian_gh xhat covX i).comp_measurePreserving measurePreserving_fst
  have hLp_z : ∀ j : m, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.2.ofLp j)
      2 (ν_x.prod ν_z) := fun j ↦ by
    have hmem : MemLp (fun y : EuclideanSpace ℝ m ↦ y.ofLp j) 2 ν_z := by
      dsimp only [ν_z]; rw [show (0 : EuclideanSpace ℝ m) = WithLp.toLp 2 (0 : m → ℝ) from rfl]
      exact memLp_ofLp_multivariateGaussian_gh (0 : m → ℝ) covZ j
    exact hmem.comp_measurePreserving measurePreserving_snd
  have hmean_x : ProbabilityTheory.vecMean (ν_x.prod ν_z)
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp) = xhat := by
    ext i; rw [ProbabilityTheory.vecMean_apply]
    let proj_i : StrongDual ℝ (EuclideanSpace ℝ n) :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
    have hf : (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp i) =
        fun q ↦ proj_i q.1 := rfl
    rw [hf, ← integral_map measurable_fst.aemeasurable proj_i.continuous.aestronglyMeasurable,
      (measurePreserving_fst (μ := ν_x) (ν := ν_z)).map_eq]
    simpa [proj_i, ν_x, ProbabilityTheory.integral_id_multivariateGaussian] using
      proj_i.integral_comp_comm ((IsGaussian.memLp_id ν_x 1 (by simp)).integrable le_rfl)
  have hmean_z : ProbabilityTheory.vecMean (ν_x.prod ν_z)
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.2.ofLp) = 0 := by
    ext j; rw [ProbabilityTheory.vecMean_apply]
    let proj_j : StrongDual ℝ (EuclideanSpace ℝ m) :=
      (ContinuousLinearMap.proj j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).toContinuousLinearMap
    have hf : (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.2.ofLp j) =
        fun q ↦ proj_j q.2 := rfl
    rw [hf, ← integral_map measurable_snd.aemeasurable proj_j.continuous.aestronglyMeasurable,
      (measurePreserving_snd (μ := ν_x) (ν := ν_z)).map_eq]
    simpa [proj_j, ν_z, ProbabilityTheory.integral_id_multivariateGaussian] using
      proj_j.integral_comp_comm ((IsGaussian.memLp_id ν_z 1 (by simp)).integrable le_rfl)
  have hLaw_fst : HasLaw (Prod.fst : EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ n)
      ν_x (ν_x.prod ν_z) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := ν_x) (ν := ν_z)).map_eq⟩
  have hLaw_snd : HasLaw (Prod.snd : EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ m)
      ν_z (ν_x.prod ν_z) :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := ν_x) (ν := ν_z)).map_eq⟩
  have hcov_x : ProbabilityTheory.vecCov (ν_x.prod ν_z)
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp) = covX := by
    ext i j; rw [ProbabilityTheory.vecCov_apply]
    have hm : ∀ k : n, AEMeasurable (fun y : EuclideanSpace ℝ n ↦ y.ofLp k) ν_x := fun k ↦
      ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ))).aemeasurable
    rw [hLaw_fst.covariance_fun_comp (hm i) (hm j)]
    exact ProbabilityTheory.covariance_eval_multivariateGaussian hCovX i j
  have hcov_z : ProbabilityTheory.vecCov (ν_x.prod ν_z)
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.2.ofLp) = covZ := by
    ext i j; rw [ProbabilityTheory.vecCov_apply]
    have hm : ∀ k : m, AEMeasurable (fun y : EuclideanSpace ℝ m ↦ y.ofLp k) ν_z := fun k ↦
      ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ))).aemeasurable
    rw [hLaw_snd.covariance_fun_comp (hm i) (hm j)]
    dsimp only [ν_z]; rw [show (0 : EuclideanSpace ℝ m) = WithLp.toLp 2 (0 : m → ℝ) from rfl]
    exact ProbabilityTheory.covariance_eval_multivariateGaussian hCovZ.posSemidef i j
  let H := bilinearObsMatrix C₀ C u
  let L := bilinearKalmanGain A C₀ C covZ covX u
  let inn (q : EuclideanSpace ℝ n × EuclideanSpace ℝ m) : m → ℝ :=
    H *ᵥ (q.1.ofLp - xhat) + q.2.ofLp
  let xhat1 (q : EuclideanSpace ℝ n × EuclideanSpace ℝ m) : n → ℝ :=
    bilinearKalmanStateStep A B C₀ C covZ xhat covX u (H *ᵥ q.1.ofLp + q.2.ofLp)
  have hxhat1_eq : ∀ q, xhat1 q = (A *ᵥ xhat + B *ᵥ u) + (-L) *ᵥ inn q := fun q ↦ by
    dsimp only [xhat1, inn, L, H]
    rw [bilinearKalmanStateStep_def, sub_eq_add_neg, Matrix.neg_mulVec,
      Matrix.mulVec_sub (bilinearObsMatrix C₀ C u)]
    rw [show bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp + q.2.ofLp -
        bilinearObsMatrix C₀ C u *ᵥ xhat =
      bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp -
        bilinearObsMatrix C₀ C u *ᵥ xhat + q.2.ofLp by abel]
  have hx_sub_Lp : ∀ j : n,
      MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ (q.1.ofLp - xhat) j)
        2 (ν_x.prod ν_z) := fun j ↦ (hLp_x j).sub (memLp_const (xhat j))
  have hinn_Lp : ∀ j : m, MemLp (fun q ↦ inn q j) 2 (ν_x.prod ν_z) := fun j ↦ by
    simp only [inn, Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec H hx_sub_Lp j).add (hLp_z j)
  have hxhat1_Lp : ∀ i : n, MemLp (fun q ↦ xhat1 q i) 2 (ν_x.prod ν_z) := fun i ↦ by
    simp_rw [hxhat1_eq, Pi.add_apply]
    exact (memLp_const ((A *ᵥ xhat + B *ᵥ u) i)).add
      (ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i)
  have hind_inn :
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ H *ᵥ (q.1.ofLp - xhat))
        ⟂ᵢ[ν_x.prod ν_z] (fun q ↦ q.2.ofLp) := by
    have hfst_snd : (Prod.fst : EuclideanSpace ℝ n × EuclideanSpace ℝ m → _) ⟂ᵢ[ν_x.prod ν_z]
        Prod.snd :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mpr (by simp [Measure.map_fst_prod, Measure.map_snd_prod])
    exact hfst_snd.comp
      ((measurable_mulVec_const H).comp
        (((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable).sub measurable_const))
      (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable
  have hinn_mean : ProbabilityTheory.vecMean (ν_x.prod ν_z) inn = 0 := by
    simp only [inn]
    rw [ProbabilityTheory.vecMean_add
        (fun j ↦ (ProbabilityTheory.memLp_mulVec H hx_sub_Lp j).integrable one_le_two)
        (fun j ↦ (hLp_z j).integrable one_le_two),
      ProbabilityTheory.vecMean_mulVec H (fun j ↦ (hx_sub_Lp j).integrable one_le_two),
      vecMean_sub_const_gh (fun j ↦ (hLp_x j).integrable one_le_two) xhat,
      hmean_x, sub_self, Matrix.mulVec_zero, hmean_z, zero_add]
  have hinn_cov : ProbabilityTheory.vecCov (ν_x.prod ν_z) inn =
      ProbabilityTheory.kalmanInnovCov H covZ covX := by
    simp only [inn]
    rw [vecCov_add_of_indepFun_gh (fun j ↦ ProbabilityTheory.memLp_mulVec H hx_sub_Lp j)
        hLp_z hind_inn,
      ProbabilityTheory.vecCov_mulVec H hx_sub_Lp,
      ProbabilityTheory.vecCov_sub_const
        (fun j ↦ (hLp_x j).integrable one_le_two) xhat,
      hcov_x, hcov_z, ProbabilityTheory.kalmanInnovCov_def]
  have hxhat1_mean : ProbabilityTheory.vecMean (ν_x.prod ν_z) xhat1 = A *ᵥ xhat + B *ᵥ u := by
    ext i; simp only [ProbabilityTheory.vecMean_apply, hxhat1_eq, Pi.add_apply]
    rw [integral_add (integrable_const _)
        ((ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i).integrable one_le_two),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    have h0 : ∫ q, (-L *ᵥ inn q) i ∂(ν_x.prod ν_z) = 0 := by
      have h := congrFun (ProbabilityTheory.vecMean_mulVec (-L)
        (fun j ↦ (hinn_Lp j).integrable one_le_two)) i
      simpa only [ProbabilityTheory.vecMean_apply, hinn_mean, Matrix.mulVec_zero, Pi.zero_apply]
        using h
    rw [h0, add_zero]
  have hxhat1_cov :
      ProbabilityTheory.vecCov (ν_x.prod ν_z) xhat1 = A * covX * Aᵀ + covW - covNext := by
    have hK_eq : -L = ProbabilityTheory.predictorKalmanGain A H covZ covX := by
      dsimp only [L]
      rw [bilinearKalmanGain_def, ProbabilityTheory.predictorKalmanGain_def,
        ProbabilityTheory.kalmanFilterGain_def]
      ext i j; simp [H, Matrix.mul_assoc]
    have hS_unit : IsUnit (ProbabilityTheory.kalmanInnovCov H covZ covX) :=
      ProbabilityTheory.isUnit_kalmanInnovCov H hCovX hCovZ
    have hK_tr : (ProbabilityTheory.predictorKalmanGain A H covZ covX)ᵀ =
        (ProbabilityTheory.kalmanInnovCov H covZ covX)⁻¹ * H * covX * Aᵀ := by
      rw [ProbabilityTheory.predictorKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.isHermitian_iff_isSymm.mp hCovX.isHermitian,
        Matrix.isHermitian_iff_isSymm.mp hCovZ.posSemidef.isHermitian,
        ← Matrix.mul_assoc H covX Hᵀ, ← ProbabilityTheory.kalmanInnovCov_def,
        ← Matrix.mul_assoc ((ProbabilityTheory.kalmanInnovCov H covZ covX)⁻¹) H covX]
    have hGain_prod :
        ProbabilityTheory.predictorKalmanGain A H covZ covX *
          ProbabilityTheory.kalmanInnovCov H covZ covX *
          (ProbabilityTheory.predictorKalmanGain A H covZ covX)ᵀ =
        A * covX * Aᵀ + covW - covNext := by
      rw [ProbabilityTheory.predictorKalmanGain_mul_kalmanInnovCov A H hS_unit, hK_tr,
        ← Matrix.mul_assoc (A * covX * Hᵀ), ← Matrix.mul_assoc (A * covX * Hᵀ),
        ← Matrix.mul_assoc (A * covX * Hᵀ), Matrix.mul_assoc A covX Hᵀ,
        Matrix.mul_assoc A (covX * Hᵀ) _, ProbabilityTheory.kalmanInnovCov_def,
        ← ProbabilityTheory.kalmanFilterGain_def, ← ProbabilityTheory.predictorKalmanGain_def,
        show covNext = ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX from
          bilinearKalmanCovStep_def A C₀ C covW covZ covX u,
        ProbabilityTheory.kalmanCovarianceStep_eq_sub_predictorKalmanGain]
      abel
    have hxhat1_eq'' : xhat1 = fun q ↦ (-L *ᵥ inn q) + (A *ᵥ xhat + B *ᵥ u) :=
      funext fun q ↦ by rw [hxhat1_eq, add_comm]
    rw [hxhat1_eq'', ProbabilityTheory.vecCov_add_const
        (fun i ↦ (ProbabilityTheory.memLp_mulVec (-L) hinn_Lp i).integrable one_le_two),
      ProbabilityTheory.vecCov_mulVec (-L) hinn_Lp, hinn_cov, hK_eq, hGain_prod]
  set K := lqgRiccatiK A B Q Q_T R (k + 2) (k + 2 - 1)
  set P1 := lqgRiccatiP A B Q Q_T R (k + 2) (k + 2 - 1)
  have hQ_int : Integrable
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp))
      (ν_x.prod ν_z) := integrable_quad_of_memLp_gh Q hLp_x
  have hK_int : Integrable (fun q ↦ xhat1 q ⬝ᵥ (K *ᵥ xhat1 q)) (ν_x.prod ν_z) :=
    integrable_quad_of_memLp_gh K hxhat1_Lp
  have hQ_exp :
      ∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m, q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp) ∂(ν_x.prod ν_z) =
        (Q * covX).trace + xhat ⬝ᵥ (Q *ᵥ xhat) := by
    simpa only [hmean_x, hcov_x] using
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add Q hLp_x
  have hlast_exp :
      ∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m,
          lastStageValue A B Q Q_T R covW (k + 2) (xhat1 q) covNext ∂(ν_x.prod ν_z) =
        (K * ProbabilityTheory.secondMomentMatrix (A *ᵥ xhat + B *ᵥ u)
          (A * covX * Aᵀ + covW - covNext)).trace +
        (Q_T * covW).trace + ((K + P1) * covNext).trace := by
    simp_rw [lastStageValue_def]
    have h1 : Integrable (fun q ↦ xhat1 q ⬝ᵥ (K *ᵥ xhat1 q) + (Q_T * covW).trace)
        (ν_x.prod ν_z) := hK_int.add (integrable_const _)
    rw [integral_add h1 (integrable_const _), integral_add hK_int (integrable_const _)]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add K hxhat1_Lp,
      hxhat1_mean, hxhat1_cov, ProbabilityTheory.trace_mul_secondMomentMatrix]
  have h_top_int : Integrable
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp) + u ⬝ᵥ (R *ᵥ u)) (ν_x.prod ν_z) :=
    hQ_int.add (integrable_const _)
  have h_bot_int : Integrable
      (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        lastStageValue A B Q Q_T R covW (k + 2) (xhat1 q) covNext) (ν_x.prod ν_z) := by
    simp_rw [lastStageValue_def]
    exact (hK_int.add (integrable_const _)).add (integrable_const _)
  change ∫ q, (q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp) + u ⬝ᵥ (R *ᵥ u) +
    lastStageValue A B Q Q_T R covW (k + 2) (xhat1 q) covNext) ∂(ν_x.prod ν_z) = _
  rw [integral_add h_top_int h_bot_int, integral_add hQ_int (integrable_const _),
    hQ_exp, hlast_exp, bellmanTwoStepObj_def, ProbabilityTheory.trace_mul_secondMomentMatrix,
    ProbabilityTheory.trace_mul_secondMomentMatrix]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp only [K, P1, covNext]
  ring

private lemma integrable_lastStageValue_step_prod_gh {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) {covZ : Matrix m m ℝ}
    (k : ℕ) (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    let ν_x := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX
    let ν_z := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ m) covZ
    Integrable (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
      q.1.ofLp ⬝ᵥ (Q *ᵥ q.1.ofLp) + u ⬝ᵥ (R *ᵥ u) +
        lastStageValue A B Q Q_T R covW (k + 2)
          (bilinearKalmanStateStep A B C₀ C covZ xhat covX u
            (bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp + q.2.ofLp))
          (bilinearKalmanCovStep A C₀ C covW covZ covX u)) (ν_x.prod ν_z) := by
  intro ν_x ν_z
  have hLp_1 : ∀ i : n, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.1.ofLp i)
      2 (ν_x.prod ν_z) := fun i ↦
    (memLp_ofLp_multivariateGaussian_gh xhat covX i).comp_measurePreserving measurePreserving_fst
  have hLp_2 : ∀ j : m, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ q.2.ofLp j)
      2 (ν_x.prod ν_z) := fun j ↦ by
    have hmem : MemLp (fun y : EuclideanSpace ℝ m ↦ y.ofLp j) 2 ν_z := by
      dsimp only [ν_z]; rw [show (0 : EuclideanSpace ℝ m) = WithLp.toLp 2 (0 : m → ℝ) from rfl]
      exact memLp_ofLp_multivariateGaussian_gh (0 : m → ℝ) covZ j
    exact hmem.comp_measurePreserving measurePreserving_snd
  have hx_sub : ∀ i : n, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
      (q.1.ofLp - xhat) i) 2 (ν_x.prod ν_z) := fun i ↦ (hLp_1 i).sub (memLp_const _)
  have hinn : ∀ j : m, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
      (bilinearObsMatrix C₀ C u *ᵥ (q.1.ofLp - xhat) + q.2.ofLp) j) 2 (ν_x.prod ν_z) :=
    fun j ↦ (ProbabilityTheory.memLp_mulVec _ hx_sub j).add (hLp_2 j)
  have hxh1 : ∀ i : n, MemLp (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
      bilinearKalmanStateStep A B C₀ C covZ xhat covX u
        (bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp + q.2.ofLp) i) 2 (ν_x.prod ν_z) := by
    intro i
    have heq' : (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        bilinearKalmanStateStep A B C₀ C covZ xhat covX u
          (bilinearObsMatrix C₀ C u *ᵥ q.1.ofLp + q.2.ofLp) i) = fun q ↦
        (A *ᵥ xhat + B *ᵥ u) i +
          ((-bilinearKalmanGain A C₀ C covZ covX u) *ᵥ
            (bilinearObsMatrix C₀ C u *ᵥ (q.1.ofLp - xhat) + q.2.ofLp)) i := by
      funext q
      rw [bilinearKalmanStateStep_def, sub_eq_add_neg, Matrix.neg_mulVec,
        Matrix.mulVec_sub (bilinearObsMatrix C₀ C u)]
      simp only [Pi.add_apply]
      abel_nf
    rw [heq']
    exact (memLp_const _).add (ProbabilityTheory.memLp_mulVec _ hinn i)
  simp_rw [lastStageValue_def]
  exact ((integrable_quad_of_memLp_gh Q hLp_1).add (integrable_const _)).add
    (((integrable_quad_of_memLp_gh _ hxh1).add (integrable_const _)).add (integrable_const _))

private lemma measurable_lastStageValue_step_gh {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq p] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ)
    (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ)
    (k : ℕ) {ν : AdmissiblePolicy p m} (hν : IsMeasurableAdmissiblePolicy ν) :
    let qk : (InfoHistory p m k × EuclideanSpace ℝ n) × EuclideanSpace ℝ m → ℝ := fun q ↦
      let h := q.1.1
      let xh := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero h.1) (extendFinSeqZero h.2) k
      let ch := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k
      let uk := ν k h
      q.1.2.ofLp ⬝ᵥ (Q *ᵥ q.1.2.ofLp) + uk ⬝ᵥ (R *ᵥ uk) +
        lastStageValue A B Q Q_T R covW (k + 2)
          (bilinearKalmanStateStep A B C₀ C covZ xh ch uk
            (bilinearObsMatrix C₀ C uk *ᵥ q.1.2.ofLp + q.2.ofLp))
          (bilinearKalmanCovStep A C₀ C covW covZ ch uk)
    Measurable qk := by
  intro qk
  have h_ext : Measurable (fun h : InfoHistory p m k ↦
      (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
    ((measurable_extendFinSeqZero k).comp measurable_fst).prodMk
      ((measurable_extendFinSeqZero k).comp measurable_snd)
  have hxh_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero q.1.1.1) (extendFinSeqZero q.1.1.2) k) :=
    (measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ k).comp
      (h_ext.comp (measurable_fst.comp measurable_fst))
  have hch_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k) :=
    (measurable_bilinearKalmanCov A C₀ C covW covZ cov₀ k).comp
      ((measurable_extendFinSeqZero k).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have huk_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦ ν k q.1.1) :=
    ((isMeasurableAdmissiblePolicy_iff ν).mp hν k).comp (measurable_fst.comp measurable_fst)
  have hx2_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦ q.1.2.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp (measurable_snd.comp measurable_fst)
  have hz2_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦ q.2.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable.comp measurable_snd
  have hC_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦ bilinearObsMatrix C₀ C (ν k q.1.1)) :=
    (measurable_bilinearObsMatrix C₀ C).comp huk_meas
  have hCT_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦ (bilinearObsMatrix C₀ C (ν k q.1.1))ᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ hC_meas.eval_matrix
  have hY_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearObsMatrix C₀ C (ν k q.1.1) *ᵥ q.1.2.ofLp + q.2.ofLp) :=
    (measurable_matVec_pair.comp (hC_meas.prodMk hx2_meas)).add hz2_meas
  have hS_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearObsMatrix C₀ C (ν k q.1.1) *
        bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k *
        (bilinearObsMatrix C₀ C (ν k q.1.1))ᵀ + covZ) := by
    have h1 := measurable_matrix_mul.comp (hC_meas.prodMk hch_meas)
    have h2 := measurable_matrix_mul.comp (h1.prodMk hCT_meas)
    exact Measurable.of_eval_matrix _ fun _ _ ↦ h2.eval_matrix.add measurable_const
  have hgain_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearKalmanGain A C₀ C covZ
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k) (ν k q.1.1)) := by
    have heq : (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) × EuclideanSpace ℝ m ↦
        bilinearKalmanGain A C₀ C covZ
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
          (ν k q.1.1)) = fun q ↦
        -(A * bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k *
            (bilinearObsMatrix C₀ C (ν k q.1.1))ᵀ *
          (bilinearObsMatrix C₀ C (ν k q.1.1) *
            bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k *
            (bilinearObsMatrix C₀ C (ν k q.1.1))ᵀ + covZ)⁻¹) := by
      funext q; rw [bilinearKalmanGain_def, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
    rw [heq]
    refine Measurable.neg ?_
    have hnum := measurable_matrix_mul.comp
      ((measurable_matrix_mul.comp
        ((measurable_const : Measurable fun _ : (InfoHistory p m k × EuclideanSpace ℝ n) ×
          EuclideanSpace ℝ m ↦ A).prodMk hch_meas)).prodMk hCT_meas)
    exact measurable_matrix_mul.comp (hnum.prodMk (measurable_matrix_inv.comp hS_meas))
  have hxhat1_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearKalmanStateStep A B C₀ C covZ
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero q.1.1.1) (extendFinSeqZero q.1.1.2) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
        (ν k q.1.1)
        (bilinearObsMatrix C₀ C (ν k q.1.1) *ᵥ q.1.2.ofLp + q.2.ofLp)) := by
    simp only [bilinearKalmanStateStep_def]
    exact (((measurable_mulVec_const A).comp hxh_meas).add
      ((measurable_mulVec_const B).comp huk_meas)).sub
      (measurable_matVec_pair.comp (hgain_meas.prodMk
        (hY_meas.sub (measurable_matVec_pair.comp (hC_meas.prodMk hxh_meas)))))
  have hcov1_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      bilinearKalmanCovStep A C₀ C covW covZ
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k) (ν k q.1.1)) := by
    have heq : (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) × EuclideanSpace ℝ m ↦
        bilinearKalmanCovStep A C₀ C covW covZ
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
          (ν k q.1.1)) = fun q ↦
        A * bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k * Aᵀ +
          bilinearKalmanGain A C₀ C covZ
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
            (ν k q.1.1) *
            bilinearObsMatrix C₀ C (ν k q.1.1) *
            bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k * Aᵀ +
          covW := by
      funext q; rw [bilinearKalmanCovStep_eq_add_gain]
    rw [heq]
    have hA_c : Measurable (fun _ : (InfoHistory p m k × EuclideanSpace ℝ n) ×
        EuclideanSpace ℝ m ↦ A) := measurable_const
    have hAT_c : Measurable (fun _ : (InfoHistory p m k × EuclideanSpace ℝ n) ×
        EuclideanSpace ℝ m ↦ Aᵀ) := measurable_const
    have h1 := measurable_matrix_mul.comp
      ((measurable_matrix_mul.comp (hA_c.prodMk hch_meas)).prodMk hAT_c)
    have h2 := measurable_matrix_mul.comp
      ((measurable_matrix_mul.comp
        ((measurable_matrix_mul.comp (hgain_meas.prodMk hC_meas)).prodMk hch_meas)).prodMk hAT_c)
    exact Measurable.of_eval_matrix _ fun _ _ ↦
      (h1.eval_matrix.add h2.eval_matrix).add measurable_const
  have hlast_meas : Measurable (fun q : (InfoHistory p m k × EuclideanSpace ℝ n) ×
      EuclideanSpace ℝ m ↦
      lastStageValue A B Q Q_T R covW (k + 2)
        (bilinearKalmanStateStep A B C₀ C covZ
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero q.1.1.1) (extendFinSeqZero q.1.1.2) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
          (ν k q.1.1)
          (bilinearObsMatrix C₀ C (ν k q.1.1) *ᵥ q.1.2.ofLp + q.2.ofLp))
        (bilinearKalmanCovStep A C₀ C covW covZ
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
          (ν k q.1.1))) := by
    simp_rw [lastStageValue_def]
    refine ((measurable_dotProduct_mulVec_gh _ hxhat1_meas).add measurable_const).add ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul ?_
    exact hcov1_meas.eval_matrix
  exact ((measurable_dotProduct_mulVec_gh Q hx2_meas).add
    (measurable_dotProduct_mulVec_gh R huk_meas)).add hlast_meas

private lemma measurable_integral_prod_kernel_gh {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    (μ : Measure γ) [IsFiniteMeasure μ]
    (f : (α × β) × γ → ℝ) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ a, Integrable (fun q : β × γ ↦ f ((a, q.1), q.2)) ((κ a).prod μ)) :
    Measurable (fun a ↦ ∫ q : β × γ, f ((a, q.1), q.2) ∂((κ a).prod μ)) := by
  have h1 : Measurable (fun q : (α × β) × γ ↦ ENNReal.ofReal (f q)) := hf_meas.ennreal_ofReal
  have h2 : Measurable (fun ab : α × β ↦ ∫⁻ c : γ, ENNReal.ofReal (f (ab, c)) ∂μ) :=
    h1.lintegral_prod_right'
  have h3 : Measurable (fun a : α ↦
      ∫⁻ b : β, (∫⁻ c : γ, ENNReal.ofReal (f ((a, b), c)) ∂μ) ∂(κ a)) :=
    h2.lintegral_kernel_prod_right' (κ := κ)
  have h4 : (fun a : α ↦ ∫ q : β × γ, f ((a, q.1), q.2) ∂((κ a).prod μ)) =
      fun a ↦ (∫⁻ b : β, (∫⁻ c : γ, ENNReal.ofReal (f ((a, b), c)) ∂μ) ∂(κ a)).toReal := by
    funext a
    have hcomp : Measurable (fun q : β × γ ↦ f ((a, q.1), q.2)) :=
      hf_meas.comp (((measurable_const : Measurable fun _ : β × γ ↦ a).prodMk
        measurable_fst).prodMk measurable_snd)
    have h_ae : ∀ᵐ q : β × γ ∂((κ a).prod μ), 0 ≤ f ((a, q.1), q.2) :=
      Eventually.of_forall fun q ↦ hf_nn ((a, q.1), q.2)
    have h_eq1 :
        ∫ q : β × γ, f ((a, q.1), q.2) ∂((κ a).prod μ) =
          (∫⁻ q : β × γ, ENNReal.ofReal (f ((a, q.1), q.2)) ∂((κ a).prod μ)).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae h_ae (hf_int a).aestronglyMeasurable
    rw [h_eq1, MeasureTheory.lintegral_prod
      (fun q : β × γ ↦ ENNReal.ofReal (f ((a, q.1), q.2))) hcomp.ennreal_ofReal.aemeasurable]
  rw [h4]
  exact h3.ennreal_toReal

/-- General-horizon ($T = k + 2 \ge 2$) closed-loop Bellman tail reduction: for any finite-cost
measurable admissible policy `ν`, the prefix cost (`t < k`) and stage-`k` Bellman expectation
are integrable, the stage-`k` Bellman expectation lower-bounds the expected two-stage tail cost
`(k, k + 1, k + 2)`, and equality holds whenever `ν` applies `lqgPolicyInput` at stage `k + 1`. -/
theorem expectedFiniteHorizonCost_tail_eq_and_ge.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (k : ℕ) {ν : AdmissiblePolicy p m}
    (hFin : IsFiniteCostPolicy A B C₀ C Q Q_T R (k + 2) P x₀ w z ν) :
    let x := fun ω t ↦ ldsboState A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν t
    let u := fun ω t ↦ ldsboControl A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν t
    let y := fun ω t ↦ ldsboOutput A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν t
    let xhatk (ω : Ω) := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (u ω) (y ω) k
    let covk (ω : Ω) := bilinearKalmanCov A C₀ C covW covZ cov₀ (u ω) k
    let xhatk1 (ω : Ω) := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (u ω) (y ω) (k + 1)
    Integrable (fun ω ↦ ∑ t ∈ Finset.range k,
        (x ω t ⬝ᵥ (Q *ᵥ x ω t) + u ω t ⬝ᵥ (R *ᵥ u ω t))) P ∧
      Integrable (fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (xhatk ω) (covk ω) (u ω k)) P ∧
      (∫ ω, bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) (xhatk ω) (covk ω) (u ω k) ∂P ≤
        ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
          x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) ∂P) ∧
      ((∀ ω, u ω (k + 1) = lqgPolicyInput A B Q Q_T R (k + 2) (k + 1) (xhatk1 ω)) →
        ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
          x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) ∂P =
        ∫ ω, bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (xhatk ω) (covk ω) (u ω k) ∂P) := by
  intro x u y xhatk covk xhatk1
  obtain ⟨hν, _⟩ := (isFiniteCostPolicy_iff A B C₀ C Q Q_T R (k + 2) P x₀ w z ν).mp hFin
  obtain ⟨hQT, hQ, hR⟩ := isWellPosedCostMatrices_iff.mp hCost
  obtain ⟨hcov₀_psd, hcovW_psd, hcovZ_pd⟩ := isWellPosedNoiseCov_iff.mp hCov
  have hQT_symm : Q_T.IsSymm := hQT.isHermitian.isSymm
  have hXk_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin k
    (by omega)).1
  have hUk_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin k
    (by omega)).2 (by omega)
  have hXk1_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin (k + 1)
    (by omega)).1
  have hUk1_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin (k + 1)
    (by omega)).2 (by omega)
  have hPref_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range k,
      (x ω t ⬝ᵥ (Q *ᵥ x ω t) + u ω t ⬝ᵥ (R *ᵥ u ω t))) P := by
    refine integrable_finsetSum (Finset.range k) fun t ht ↦ ?_
    have htk : t < k := Finset.mem_range.mp ht
    have ht_lp := memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin t
      (by omega)
    exact (integrable_quad_of_memLp_gh Q ht_lp.1).add
      (integrable_quad_of_memLp_gh R (ht_lp.2 (by omega)))
  have hXk_int : Integrable (fun ω ↦ x ω k ⬝ᵥ (Q *ᵥ x ω k)) P :=
    integrable_quad_of_memLp_gh Q hXk_Lp
  have hUk_int : Integrable (fun ω ↦ u ω k ⬝ᵥ (R *ᵥ u ω k)) P :=
    integrable_quad_of_memLp_gh R hUk_Lp
  have hXk1_int : Integrable (fun ω ↦ x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1))) P :=
    integrable_quad_of_memLp_gh Q hXk1_Lp
  have hUk1_int : Integrable (fun ω ↦ u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1))) P :=
    integrable_quad_of_memLp_gh R hUk1_Lp
  let Yk1 (ω : Ω) : n → ℝ := A *ᵥ x ω (k + 1) + B *ᵥ u ω (k + 1)
  have hYk1_Lp : ∀ i : n, MemLp (fun ω ↦ Yk1 ω i) 2 P := fun i ↦ by
    simp only [Yk1, Pi.add_apply]
    exact (ProbabilityTheory.memLp_mulVec A hXk1_Lp i).add
      (ProbabilityTheory.memLp_mulVec B hUk1_Lp i)
  have hWk1_Lp : ∀ i : n, MemLp (fun ω ↦ w (k + 1) ω i) 2 P := hReal.memLp_w (k + 1)
  have hXk2_eq : ∀ ω, x ω (k + 2) = Yk1 ω + w (k + 1) ω := fun ω ↦
    ldsboState_succ A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν (k + 1)
  have hYk1_quad_int : Integrable (fun ω ↦ Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω)) P :=
    integrable_quad_of_memLp_gh Q_T hYk1_Lp
  have hWk1_quad_int : Integrable (fun ω ↦ w (k + 1) ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω)) P :=
    integrable_quad_of_memLp_gh Q_T hWk1_Lp
  have hCross_int : Integrable (fun ω ↦ 2 * (Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω))) P := by
    refine Integrable.const_mul ?_ 2
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hYk1_Lp i).integrable_mul (hWk1_Lp j)).const_mul (Q_T i j)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hXk2_quad_eq : (fun ω ↦ x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) =
      fun ω ↦ Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω) + 2 * (Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω)) +
        w (k + 1) ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω) := by
    funext ω; rw [hXk2_eq, dotProduct_mulVec_add_symm_gh hQT_symm]
  obtain ⟨_, _, _, _, hW_mean, _, _, hW_cov, _⟩ :=
    (ProbabilityTheory.isSecondOrderRealization_iff _ _ _ _ _ _ _ _).mp
      (hReal.isSecondOrderRealization hCov)
  have hWk1_exp : ∫ ω, w (k + 1) ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω) ∂P = (Q_T * covW).trace := by
    have h := ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add Q_T hWk1_Lp
    simpa only [hW_mean (k + 1), hW_cov (k + 1), Matrix.mulVec_zero, dotProduct_zero, add_zero]
      using h
  have hind_wk1 : (w (k + 1)) ⟂ᵢ[P] Yk1 := by
    obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hν (k + 1)
    let g : (n → ℝ) × (Fin (k + 1) → (n → ℝ) × (m → ℝ)) → n → ℝ := fun q ↦
      A *ᵥ (F q).2 + B *ᵥ ν (k + 1) (F q).1
    have hg_meas : Measurable g :=
      ((measurable_mulVec_const A).comp (measurable_snd.comp hF_meas)).add
        ((measurable_mulVec_const B).comp (((isMeasurableAdmissiblePolicy_iff ν).mp hν (k + 1)).comp
          (measurable_fst.comp hF_meas)))
    have hYk1_eq : Yk1 = g ∘ fun ω ↦ (x₀ ω, fun s : Fin (k + 1) ↦ (w s ω, z s ω)) := by
      funext ω; dsimp only [Yk1, x, u, Function.comp_apply, g]
      rw [ldsboControl_def, ldsboState_def, ldsboHistory_def, hF_eq]
    rw [hYk1_eq]
    exact (hReal.indepFun_noise_history (k + 1)).comp measurable_fst hg_meas
  have hCross_zero : ∫ ω, 2 * (Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω)) ∂P = 0 := by
    rw [integral_const_mul]
    have hdot : ∫ ω, Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω) ∂P =
        ∑ i : n, ∫ ω, Yk1 ω i * (Q_T *ᵥ w (k + 1) ω) i ∂P := by
      simp only [dotProduct]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (hYk1_Lp i).integrable_mul (ProbabilityTheory.memLp_mulVec Q_T hWk1_Lp i)
    rw [hdot, Finset.sum_eq_zero, mul_zero]
    intro i _
    have hind_i : (fun ω ↦ Yk1 ω i) ⟂ᵢ[P] (fun ω ↦ (Q_T *ᵥ w (k + 1) ω) i) :=
      hind_wk1.symm.comp (measurable_pi_apply i)
        ((measurable_pi_apply i).comp (measurable_mulVec_const Q_T))
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_i
      ((hYk1_Lp i).integrable one_le_two).aestronglyMeasurable
      ((ProbabilityTheory.memLp_mulVec Q_T hWk1_Lp i).integrable one_le_two).aestronglyMeasurable]
    have hQw : ∫ ω, (Q_T *ᵥ w (k + 1) ω) i ∂P = 0 := by
      have hvec : ProbabilityTheory.vecMean P (fun ω ↦ Q_T *ᵥ w (k + 1) ω) = 0 := by
        rw [ProbabilityTheory.vecMean_mulVec Q_T (fun j ↦ (hWk1_Lp j).integrable one_le_two),
          hW_mean (k + 1), Matrix.mulVec_zero]
      simpa only [ProbabilityTheory.vecMean_apply, Pi.zero_apply] using congrFun hvec i
    rw [hQw, mul_zero]
  let covk1 (ω : Ω) := bilinearKalmanCov A C₀ C covW covZ cov₀ (u ω) (k + 1)
  let Ik1 (ω : Ω) := ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν (k + 1)
  let Xtk1 (ω : Ω) : EuclideanSpace ℝ n := WithLp.toLp 2 (x ω (k + 1))
  let κk1 := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ (k + 1)
  have hIk1_meas : Measurable Ik1 :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν
      (k + 1)
  have hXtk1_meas : Measurable Xtk1 :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν
        (k + 1))
  let qk1 : InfoHistory p m (k + 1) × EuclideanSpace ℝ n → ℝ := fun q ↦
    q.2.ofLp ⬝ᵥ (Q *ᵥ q.2.ofLp) +
      (A *ᵥ q.2.ofLp + B *ᵥ ν (k + 1) q.1) ⬝ᵥ
        (Q_T *ᵥ (A *ᵥ q.2.ofLp + B *ᵥ ν (k + 1) q.1))
  have hqk1_meas : Measurable qk1 := by
    have h_q2 : Measurable (fun q : InfoHistory p m (k + 1) × EuclideanSpace ℝ n ↦ q.2.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_snd
    have h1 := measurable_dotProduct_mulVec_gh Q h_q2
    have h_vec : Measurable (fun q : InfoHistory p m (k + 1) × EuclideanSpace ℝ n ↦
        A *ᵥ q.2.ofLp + B *ᵥ ν (k + 1) q.1) :=
      ((measurable_mulVec_const A).comp h_q2).add
        ((measurable_mulVec_const B).comp
          (((isMeasurableAdmissiblePolicy_iff ν).mp hν (k + 1)).comp measurable_fst))
    exact h1.add (measurable_dotProduct_mulVec_gh Q_T h_vec)
  have hqk1_P_eq : (fun ω ↦ x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω)) =
      fun ω ↦ qk1 (Ik1 ω, Xtk1 ω) := by
    funext ω; dsimp only [qk1, Yk1, x, u, Ik1, Xtk1]; rw [ldsboControl_def]
  have hqk1_comp_int : Integrable qk1 ((P.map Ik1) ⊗ₘ κk1) := by
    rw [← map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hν (k + 1)]
    refine (integrable_map_measure hqk1_meas.aestronglyMeasurable
      (hIk1_meas.prodMk hXtk1_meas).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ qk1 (Ik1 ω, Xtk1 ω)) P
    rw [← hqk1_P_eq]
    exact hXk1_int.add hYk1_quad_int
  have hk1_inner_eval : ∀ h : InfoHistory p m (k + 1),
      (∫ y, qk1 (h, y) ∂(κk1 h)) =
        (Q * bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) (k + 1)).trace +
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) (k + 1) ⬝ᵥ
          (Q *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) (k + 1)) +
        ((Q_T * (A * bilinearKalmanCov A C₀ C covW covZ cov₀
            (extendFinSeqZero h.1) (k + 1) * Aᵀ)).trace +
          (A *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) (k + 1) + B *ᵥ ν (k + 1) h) ⬝ᵥ
            (Q_T *ᵥ (A *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) (k + 1) + B *ᵥ ν (k + 1) h))) := by
    intro h
    let xhat_h := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) (k + 1)
    let covX_h := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) (k + 1)
    have hcovX_psd : covX_h.PosSemidef :=
      posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) (k + 1)
    let νh := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat_h) covX_h
    have hLp_y : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ y.ofLp i) 2 νh :=
      memLp_ofLp_multivariateGaussian_gh xhat_h covX_h
    let Yh : EuclideanSpace ℝ n → n → ℝ := fun y ↦ A *ᵥ y.ofLp + B *ᵥ ν (k + 1) h
    have hYh_Lp : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ Yh y i) 2 νh := fun i ↦ by
      simp only [Yh, Pi.add_apply]
      exact (ProbabilityTheory.memLp_mulVec A hLp_y i).add (memLp_const ((B *ᵥ ν (k + 1) h) i))
    have hYh_mean : ProbabilityTheory.vecMean νh Yh = A *ᵥ xhat_h + B *ᵥ ν (k + 1) h := by
      simp only [Yh]
      rw [ProbabilityTheory.vecMean_add
          (X := fun y : EuclideanSpace ℝ n ↦ A *ᵥ y.ofLp)
          (Y := fun _ : EuclideanSpace ℝ n ↦ B *ᵥ ν (k + 1) h)
          (fun i ↦ (ProbabilityTheory.memLp_mulVec A hLp_y i).integrable one_le_two)
          (fun i ↦ integrable_const _),
        ProbabilityTheory.vecMean_mulVec A (fun i ↦ (hLp_y i).integrable one_le_two),
        vecMean_ofLp_multivariateGaussian_gh, ProbabilityTheory.vecMean_const]
    have hYh_cov : ProbabilityTheory.vecCov νh Yh = A * covX_h * Aᵀ := by
      simp only [Yh]
      rw [ProbabilityTheory.vecCov_add_const
          (fun i ↦ (ProbabilityTheory.memLp_mulVec A hLp_y i).integrable one_le_two),
        ProbabilityTheory.vecCov_mulVec A hLp_y, vecCov_ofLp_multivariateGaussian_gh _ hcovX_psd]
    simp only [qk1, κk1, kalmanPosteriorKernel_apply]
    change ∫ y, (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) + Yh y ⬝ᵥ (Q_T *ᵥ Yh y)) ∂νh = _
    rw [integral_add (integrable_quad_of_memLp_gh Q hLp_y) (integrable_quad_of_memLp_gh Q_T hYh_Lp),
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (P := νh) Q hLp_y,
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (P := νh) Q_T hYh_Lp,
      vecMean_ofLp_multivariateGaussian_gh, vecCov_ofLp_multivariateGaussian_gh _ hcovX_psd,
      hYh_mean, hYh_cov]
  have hk1_int_eq :
      ∫ ω, (x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω)) ∂P =
        ∫ ω, ((Q * covk1 ω).trace + xhatk1 ω ⬝ᵥ (Q *ᵥ xhatk1 ω) +
          ((Q_T * (A * covk1 ω * Aᵀ)).trace +
            (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1)) ⬝ᵥ
              (Q_T *ᵥ (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1))))) ∂P := by
    have h_pull : (∫ a, ∫ b, qk1 (a, b) ∂(κk1 a) ∂(P.map Ik1)) =
        ∫ ω, ∫ b, qk1 (Ik1 ω, b) ∂(κk1 (Ik1 ω)) ∂P :=
      integral_map hIk1_meas.aemeasurable hqk1_comp_int.integral_compProd.aestronglyMeasurable
    rw [hqk1_P_eq,
      ← integral_map (hIk1_meas.prodMk hXtk1_meas).aemeasurable hqk1_meas.aestronglyMeasurable,
      map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hν (k + 1),
      Measure.integral_compProd hqk1_comp_int, h_pull]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [hk1_inner_eval (Ik1 ω)]
    dsimp only [Ik1, covk1, xhatk1, u]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory, ldsboControl_def]
  have hk1_sum_int : Integrable (fun ω ↦
      (Q * covk1 ω).trace + xhatk1 ω ⬝ᵥ (Q *ᵥ xhatk1 ω) +
        ((Q_T * (A * covk1 ω * Aᵀ)).trace +
          (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1)) ⬝ᵥ
            (Q_T *ᵥ (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1))))) P := by
    have h1 : Integrable (fun ω ↦ ∫ b, qk1 (Ik1 ω, b) ∂(κk1 (Ik1 ω))) P :=
      (integrable_map_measure hqk1_comp_int.integral_compProd.aestronglyMeasurable
        hIk1_meas.aemeasurable).mp hqk1_comp_int.integral_compProd
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [hk1_inner_eval (Ik1 ω)]
    dsimp only [Ik1, covk1, xhatk1, u]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory, ldsboControl_def]
  have hStepVal_eq :
      (fun ω ↦ lastStageStepValue A B Q Q_T R covW (xhatk1 ω) (covk1 ω) (u ω (k + 1))) =
        fun ω ↦ ((Q * covk1 ω).trace + xhatk1 ω ⬝ᵥ (Q *ᵥ xhatk1 ω) +
          ((Q_T * (A * covk1 ω * Aᵀ)).trace +
            (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1)) ⬝ᵥ
              (Q_T *ᵥ (A *ᵥ xhatk1 ω + B *ᵥ u ω (k + 1))))) +
          u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) + (Q_T * covW).trace := by
    funext ω; rw [lastStageStepValue_def, ProbabilityTheory.trace_mul_secondMomentMatrix]; ring
  have hStepVal_int : Integrable (fun ω ↦
      lastStageStepValue A B Q Q_T R covW (xhatk1 ω) (covk1 ω) (u ω (k + 1))) P := by
    rw [hStepVal_eq]; exact (hk1_sum_int.add hUk1_int).add (integrable_const _)
  have hStepVal_exp :
      ∫ ω, (x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
          x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) ∂P =
        ∫ ω, lastStageStepValue A B Q Q_T R covW (xhatk1 ω) (covk1 ω) (u ω (k + 1)) ∂P := by
    have hsplit : (fun ω ↦ x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) +
        u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) + x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) =
        fun ω ↦ (x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω)) +
          (u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
            (2 * (Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω)) + w (k + 1) ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω))) := by
      funext ω; rw [congrFun hXk2_quad_eq ω]; ring
    have hI1 := integral_add (hXk1_int.add hYk1_quad_int)
      (hUk1_int.add (hCross_int.add hWk1_quad_int))
    have hI2 := integral_add hUk1_int (hCross_int.add hWk1_quad_int)
    have hI3 := integral_add hCross_int hWk1_quad_int
    have hI4 := integral_add (hk1_sum_int.add hUk1_int) (integrable_const ((Q_T * covW).trace))
    have hI5 := integral_add hk1_sum_int hUk1_int
    dsimp only [Pi.add_apply] at hI1 hI2 hI3 hI4 hI5
    rw [hsplit, hI1, hI2, hI3, hk1_int_eq, hCross_zero, hWk1_exp, zero_add, hStepVal_eq,
      hI4, hI5]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hcovk1_meas : Measurable covk1 := by
    refine (measurable_bilinearKalmanCov A C₀ C covW covZ cov₀ (k + 1)).comp
      (measurable_pi_iff.mpr fun s ↦ ?_)
    exact measurable_ldsboControl A B C₀ C hReal.measurable_x₀ hReal.measurable_w
      hReal.measurable_z hν s
  have hxhatk1_meas : Measurable xhatk1 := by
    refine (measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (k + 1)).comp
      (Measurable.prodMk (measurable_pi_iff.mpr fun s ↦ ?_)
        (measurable_pi_iff.mpr fun s ↦ ?_))
    · exact measurable_ldsboControl A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hν s
    · exact measurable_ldsboOutput A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hν s
  have hLastVal_meas : Measurable (fun ω ↦
      lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) := by
    simp_rw [lastStageValue_def]
    refine ((measurable_dotProduct_mulVec_gh _ hxhatk1_meas).add measurable_const).add ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul ?_
    exact hcovk1_meas.eval_matrix
  have hLastVal_nn_gen : ∀ (xh : n → ℝ) (S : Matrix n n ℝ), S.PosSemidef →
      0 ≤ lastStageValue A B Q Q_T R covW (k + 2) xh S := by
    intro xh S hS
    rw [lastStageValue_def]
    set K := lqgRiccatiK A B Q Q_T R (k + 2) (k + 2 - 1)
    set P1 := lqgRiccatiP A B Q Q_T R (k + 2) (k + 2 - 1)
    have hK_psd : K.PosSemidef := posSemidef_lqgRiccatiK A B hCost (k + 2) (k + 2 - 1)
    have hK_1 : lqgRiccatiK A B Q Q_T R (k + 2) (k + 2 - 1 + 1) = Q_T := by
      rw [show k + 2 - 1 + 1 = k + 2 by omega, lqgRiccatiK_self]
    have hP1_psd : P1.PosSemidef := by
      dsimp only [P1]
      rw [lqgRiccatiP_def, hK_1]
      have hS_inv : (Matrix.lqrControlHessian B R Q_T)⁻¹.PosDef :=
        (Matrix.posDef_lqrControlHessian B hR hQT.posSemidef).inv
      have hBQT_tr : (Bᵀ * Q_T * A)ᵀ = Aᵀ * Q_T * B := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.isHermitian_iff_isSymm.mp hQT.isHermitian, Matrix.mul_assoc]
      have hmat : Aᵀ * Q_T * B * (Matrix.lqrControlHessian B R Q_T)⁻¹ * (Bᵀ * Q_T * A) =
          (Bᵀ * Q_T * A)ᵀ * (Matrix.lqrControlHessian B R Q_T)⁻¹ * (Bᵀ * Q_T * A) := by
        rw [hBQT_tr]
      rw [hmat]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_inv.posSemidef.conjTranspose_mul_mul_same (Bᵀ * Q_T * A)
    have h1 := hK_psd.dotProduct_mulVec_nonneg xh
    have h2 := trace_mul_nonneg_of_posSemidef_gh hQT.posSemidef hcovW_psd
    have h3 := trace_mul_nonneg_of_posSemidef_gh (hK_psd.add hP1_psd) hS
    exact add_nonneg (add_nonneg h1 h2) h3
  have hLastVal_int : Integrable (fun ω ↦
      lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) P := by
    refine hStepVal_int.mono' hLastVal_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hLastVal_nn_gen _ _ (posSemidef_bilinearKalmanCov A C₀ C hCov _ _))]
    exact lastStageValue_le_lastStageStepValue A B hCost covW (by omega : 1 ≤ k + 2)
      (xhatk1 ω) (covk1 ω) (u ω (k + 1))
  let Ik (ω : Ω) := ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν k
  let Xtk (ω : Ω) : EuclideanSpace ℝ n := WithLp.toLp 2 (x ω k)
  let Ztk (ω : Ω) : EuclideanSpace ℝ m := WithLp.toLp 2 (z k ω)
  let κk := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ k
  let μZ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ m) covZ
  have hIk_meas : Measurable Ik :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν k
  have hXtk_meas : Measurable Xtk :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w hReal.measurable_z hν
        k)
  have hZtk_meas : Measurable Ztk :=
    (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable.comp (hReal.measurable_z k)
  have hind_zk : (fun ω ↦ (Ik ω, Xtk ω)) ⟂ᵢ[P] Ztk := by
    obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hν k
    let g1 : (n → ℝ) × (Fin k → (n → ℝ) × (m → ℝ)) → InfoHistory p m k × EuclideanSpace ℝ n :=
      fun q ↦ ((F q).1, WithLp.toLp 2 (F q).2)
    have hg1_meas : Measurable g1 :=
      (measurable_fst.comp hF_meas).prodMk
        ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp (measurable_snd.comp hF_meas))
    have h_eq1 : (fun ω ↦ (Ik ω, Xtk ω)) =
        g1 ∘ fun ω ↦ (x₀ ω, fun s : Fin k ↦ (w s ω, z s ω)) := by
      funext ω; dsimp only [g1, Function.comp_apply, Ik, Xtk, x]
      rw [ldsboHistory_def, ldsboState_def, hF_eq]
    have h_eq2 : Ztk = (fun q : (n → ℝ) × (m → ℝ) ↦ WithLp.toLp 2 q.2) ∘
        fun ω ↦ (w k ω, z k ω) := rfl
    rw [h_eq1, h_eq2]
    exact (hReal.indepFun_noise_history k).symm.comp hg1_meas
      ((PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable.comp measurable_snd)
  have hmap_joint : P.map (fun ω ↦ ((Ik ω, Xtk ω), Ztk ω)) =
      ((P.map Ik) ⊗ₘ κk).prod μZ := by
    have h1 : P.map (fun ω ↦ ((Ik ω, Xtk ω), Ztk ω)) =
        (P.map (fun ω ↦ (Ik ω, Xtk ω))).prod (P.map Ztk) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hIk_meas.prodMk hXtk_meas).aemeasurable
        hZtk_meas.aemeasurable).mp hind_zk
    rw [h1, map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hν k]
    congr 1; exact hReal.map_z k
  let qk : (InfoHistory p m k × EuclideanSpace ℝ n) × EuclideanSpace ℝ m → ℝ := fun q ↦
    let h := q.1.1
    let xh := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) k
    let ch := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k
    let uk := ν k h
    q.1.2.ofLp ⬝ᵥ (Q *ᵥ q.1.2.ofLp) + uk ⬝ᵥ (R *ᵥ uk) +
      lastStageValue A B Q Q_T R covW (k + 2)
        (bilinearKalmanStateStep A B C₀ C covZ xh ch uk
          (bilinearObsMatrix C₀ C uk *ᵥ q.1.2.ofLp + q.2.ofLp))
        (bilinearKalmanCovStep A C₀ C covW covZ ch uk)
  have hqk_meas : Measurable qk :=
    measurable_lastStageValue_step_gh A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k hν
  have hqk_nn : ∀ q, 0 ≤ qk q := fun q ↦ by
    dsimp only [qk]
    have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg q.1.2.ofLp
    have h2 := hR.posSemidef.dotProduct_mulVec_nonneg (ν k q.1.1)
    simp only [star_trivial] at h1 h2
    have hS_psd : (bilinearKalmanCovStep A C₀ C covW covZ
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero q.1.1.1) k)
        (ν k q.1.1)).PosSemidef := by
      have hcov_k := posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero q.1.1.1) k
      rw [bilinearKalmanCovStep_def]
      exact ProbabilityTheory.posSemidef_kalmanCovarianceStep A
        (bilinearObsMatrix C₀ C (ν k q.1.1)) hcov_k hcovW_psd hcovZ_pd
    exact add_nonneg (add_nonneg h1 h2) (hLastVal_nn_gen _ _ hS_psd)
  have hqk_P_eq : (fun ω ↦ x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
        lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) =
      fun ω ↦ qk ((Ik ω, Xtk ω), Ztk ω) := by
    funext ω; dsimp only [qk, Ik, Xtk, Ztk, x, u, xhatk1, covk1]
    have hcov_eq := bilinearKalmanCov_extendFinSeqZero_ldsboHistory A B C₀ C covW covZ cov₀
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν k
    have hxhat_eq := bilinearKalmanState_extendFinSeqZero_ldsboHistory A B C₀ C covW covZ xhat₀ cov₀
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν k
    have hxhat1_eq : xhatk1 ω = bilinearKalmanStateStep A B C₀ C covZ (xhatk ω) (covk ω)
        (ν k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν k))
        (bilinearObsMatrix C₀ C (ν k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω)
          (fun s ↦ z s ω) ν k)) *ᵥ x ω k + z k ω) := by
      dsimp only [xhatk1, xhatk, covk, u, y]
      rw [bilinearKalmanState_succ, ldsboOutput_def, ldsboControl_def]
    have hcov1_eq : covk1 ω = bilinearKalmanCovStep A C₀ C covW covZ (covk ω)
        (ν k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ν k)) := by
      dsimp only [covk1, covk, u]; rw [bilinearKalmanCov_succ, ldsboControl_def]
    dsimp only [covk, xhatk, u] at hcov_eq hxhat_eq hxhat1_eq hcov1_eq
    rw [hcov_eq, hxhat_eq, ← hxhat1_eq, ← hcov1_eq, ldsboControl_def]
  have hqk_P_int : Integrable (fun ω ↦ qk ((Ik ω, Xtk ω), Ztk ω)) P := by
    rw [← hqk_P_eq]; exact (hXk_int.add hUk_int).add hLastVal_int
  have hint_h : ∀ h : InfoHistory p m k,
      Integrable (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ qk ((h, q.1), q.2))
        ((κk h).prod μZ) := fun h ↦ by
    simpa only [qk, κk, kalmanPosteriorKernel_apply, μZ] using
      integrable_lastStageValue_step_prod_gh A B C₀ C Q Q_T R covW k _ _ (ν k h)
  have hBell_meas : Measurable (fun h : InfoHistory p m k ↦
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k)
        (ν k h)) := by
    have heq : (fun h : InfoHistory p m k ↦
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k)
          (ν k h)) = fun h ↦
        ∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m, qk ((h, q.1), q.2) ∂((κk h).prod μZ) := by
      funext h; dsimp only [qk, κk, μZ]; rw [kalmanPosteriorKernel_apply]
      exact (integral_lastStageValue_step_eq A B C₀ C Q Q_T R hcovW_psd hcovZ_pd
        (posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) k) k _ _).symm
    rw [heq]
    exact measurable_integral_prod_kernel_gh κk μZ qk hqk_meas hqk_nn hint_h
  have hBell_nn : ∀ h : InfoHistory p m k,
      0 ≤ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k)
        (ν k h) := fun h ↦ by
    rw [← integral_lastStageValue_step_eq A B C₀ C Q Q_T R hcovW_psd hcovZ_pd
      (posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) k) k _ _]
    exact integral_nonneg fun q ↦ hqk_nn ((h, q.1), q.2)
  have hBell_P_eq :
      (fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (xhatk ω) (covk ω) (u ω k)) =
      fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero (Ik ω).1) (extendFinSeqZero (Ik ω).2) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero (Ik ω).1) k)
        (ν k (Ik ω)) := by
    funext ω; dsimp only [Ik, xhatk, covk, u]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory, ldsboControl_def]
  have hBell_P_meas : Measurable (fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
      (xhatk ω) (covk ω) (u ω k)) := by
    rw [hBell_P_eq]; exact hBell_meas.comp hIk_meas
  have hBell_P_nn : ∀ ω, 0 ≤ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
      (xhatk ω) (covk ω) (u ω k) := fun ω ↦ by
    rw [congrFun hBell_P_eq ω]; exact hBell_nn (Ik ω)
  have hlint_eq :
      ∫⁻ ω, ENNReal.ofReal (bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (xhatk ω) (covk ω) (u ω k)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (qk ((Ik ω, Xtk ω), Ztk ω)) ∂P := by
    have h_lhs :
        ∫⁻ ω, ENNReal.ofReal (bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
            (xhatk ω) (covk ω) (u ω k)) ∂P =
          ∫⁻ h, ENNReal.ofReal (bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
            (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) k)
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k)
            (ν k h)) ∂(P.map Ik) := by
      rw [lintegral_map hBell_meas.ennreal_ofReal hIk_meas]
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [congrFun hBell_P_eq ω]
    have h_rhs :
        ∫⁻ ω, ENNReal.ofReal (qk ((Ik ω, Xtk ω), Ztk ω)) ∂P =
          ∫⁻ p, ENNReal.ofReal (qk p) ∂(((P.map Ik) ⊗ₘ κk).prod μZ) := by
      rw [← hmap_joint, lintegral_map hqk_meas.ennreal_ofReal
        ((hIk_meas.prodMk hXtk_meas).prodMk hZtk_meas)]
    rw [h_lhs, h_rhs, lintegral_prod _ hqk_meas.ennreal_ofReal.aemeasurable,
      Measure.lintegral_compProd (hqk_meas.ennreal_ofReal.lintegral_prod_right')]
    refine lintegral_congr_ae (Eventually.of_forall fun h ↦ ?_)
    have h_prod_symm :
        ∫⁻ y : EuclideanSpace ℝ n,
            (∫⁻ z : EuclideanSpace ℝ m, ENNReal.ofReal (qk ((h, y), z)) ∂μZ) ∂(κk h) =
          ∫⁻ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m, ENNReal.ofReal (qk ((h, q.1), q.2))
            ∂((κk h).prod μZ) := by
      have hcomp : Measurable (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
          ENNReal.ofReal (qk ((h, q.1), q.2))) :=
        hqk_meas.ennreal_ofReal.comp
          (((measurable_const : Measurable fun _ : EuclideanSpace ℝ n ×
            EuclideanSpace ℝ m ↦ h).prodMk measurable_fst).prodMk measurable_snd)
      exact (lintegral_prod (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        ENNReal.ofReal (qk ((h, q.1), q.2))) hcomp.aemeasurable).symm
    have h_eq_eval :
        (∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m, qk ((h, q.1), q.2) ∂((κk h).prod μZ)) =
          bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
            (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (extendFinSeqZero h.1) (extendFinSeqZero h.2) k)
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) k) (ν k h) := by
      dsimp only [qk, κk, μZ]; rw [kalmanPosteriorKernel_apply]
      exact integral_lastStageValue_step_eq A B C₀ C Q Q_T R hcovW_psd hcovZ_pd
        (posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) k) k _ _
    dsimp only
    rw [h_prod_symm,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_h h)
        (Eventually.of_forall fun q ↦ hqk_nn ((h, q.1), q.2)),
      h_eq_eval]
  have hBell_P_int : Integrable (fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
      (xhatk ω) (covk ω) (u ω k)) P := by
    refine ⟨hBell_P_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (xhatk ω) (covk ω) (u ω k)‖ₑ ∂P < ∞
    have heq1 : (fun ω ↦ ‖bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (xhatk ω) (covk ω) (u ω k)‖ₑ) = fun ω ↦
        ENNReal.ofReal (bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (xhatk ω) (covk ω) (u ω k)) := funext fun ω ↦ by
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hBell_P_nn ω)]
    have heq2 : (fun ω ↦ ENNReal.ofReal (qk ((Ik ω, Xtk ω), Ztk ω))) =
        fun ω ↦ ‖qk ((Ik ω, Xtk ω), Ztk ω)‖ₑ := funext fun ω ↦ by
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hqk_nn _)]
    rw [heq1, hlint_eq, heq2]
    exact hqk_P_int.hasFiniteIntegral
  have hBell_eq_qk :
      ∫ ω, bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (xhatk ω) (covk ω) (u ω k) ∂P =
        ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) ∂P := by
    have hqk_P_nn : ∀ ω, 0 ≤ x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
        lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω) := fun ω ↦ by
      rw [congrFun hqk_P_eq ω]; exact hqk_nn _
    have hqk_lint_eq :
        ∫⁻ ω, ENNReal.ofReal (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) ∂P =
          ∫⁻ ω, ENNReal.ofReal (qk ((Ik ω, Xtk ω), Ztk ω)) ∂P :=
      lintegral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [congrFun hqk_P_eq ω])
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hBell_P_nn) hBell_P_int.aestronglyMeasurable,
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hqk_P_nn)
        ((hXk_int.add hUk_int).add hLastVal_int).aestronglyMeasurable,
      hqk_lint_eq, hlint_eq]
  have hTail_eq :
      ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
          x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) ∂P =
        ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k)) ∂P +
          ∫ ω, lastStageStepValue A B Q Q_T R covW (xhatk1 ω) (covk1 ω) (u ω (k + 1)) ∂P := by
    have hsplit : (fun ω ↦ x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
        x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
        x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) = fun ω ↦
        (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k)) +
          (x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
          x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) := by
      funext ω; ring
    have htail_int : Integrable (fun ω ↦ x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) +
        u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) + x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) P := by
      have heq : (fun ω ↦ x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) +
          u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) + x ω (k + 2) ⬝ᵥ (Q_T *ᵥ x ω (k + 2))) =
          fun ω ↦ (x ω (k + 1) ⬝ᵥ (Q *ᵥ x ω (k + 1)) + Yk1 ω ⬝ᵥ (Q_T *ᵥ Yk1 ω)) +
            (u ω (k + 1) ⬝ᵥ (R *ᵥ u ω (k + 1)) +
              (2 * (Yk1 ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω)) + w (k + 1) ω ⬝ᵥ (Q_T *ᵥ w (k + 1) ω))) := by
        funext ω; rw [funext_iff.mp hXk2_quad_eq]; ring
      rw [heq]
      exact (hXk1_int.add hYk1_quad_int).add (hUk1_int.add (hCross_int.add hWk1_quad_int))
    rw [hsplit, integral_add (f := fun ω ↦ x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k))
      (hXk_int.add hUk_int) htail_int, hStepVal_exp]
  have hsplit_qk :
      ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k) +
          lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω)) ∂P =
        ∫ ω, (x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k)) ∂P +
          ∫ ω, lastStageValue A B Q Q_T R covW (k + 2) (xhatk1 ω) (covk1 ω) ∂P :=
    integral_add (f := fun ω ↦ x ω k ⬝ᵥ (Q *ᵥ x ω k) + u ω k ⬝ᵥ (R *ᵥ u ω k))
      (hXk_int.add hUk_int) hLastVal_int
  refine ⟨hPref_int, hBell_P_int, ?_, ?_⟩
  · rw [hBell_eq_qk, hTail_eq, hsplit_qk]
    refine add_le_add le_rfl (integral_mono hLastVal_int hStepVal_int fun ω ↦ ?_)
    exact lastStageValue_le_lastStageStepValue A B hCost covW (by omega : 1 ≤ k + 2)
      (xhatk1 ω) (covk1 ω) (u ω (k + 1))
  · intro hu_lqg
    rw [hBell_eq_qk, hTail_eq, hsplit_qk]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact ((lastStageStepValue_eq_lastStageValue_iff A B hCost covW (by omega : 1 ≤ k + 2)
      (xhatk1 ω) (covk1 ω) (u ω (k + 1))).mpr (hu_lqg ω))

/-- General-horizon ($T = k + 2 \ge 2$) Bellman improvement criterion: replacing `μ` from stage `k`
onward by `tailLQGStagePolicy ... u_k` preserves finite cost whenever `u_k (ldsboHistory ... μ k)`
is in $L^2(P)$, and strictly decreases `expectedFiniteHorizonCost` whenever `u_k` achieves pointwise
no-worse and strictly lower stage-`k` Bellman objective `bellmanTwoStepObj` on a set of positive
$P$-measure. -/
theorem expectedFiniteHorizonCost_tailLQGStagePolicy_lt_of_Bellman.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq p] [DecidableEq m]
    [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (xhat₀ : n → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    (k : ℕ) {μ : AdmissiblePolicy p m}
    (hFin : IsFiniteCostPolicy A B C₀ C Q Q_T R (k + 2) P x₀ w z μ)
    {u_k : InfoHistory p m k → (p → ℝ)} (hu_k : Measurable u_k)
    (hUk_star_Lp : ∀ j : p, MemLp (fun ω ↦
      u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k) j) 2 P)
    (hBell_le : ∀ ω,
      let u := fun t ↦ ldsboControl A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
      let y := fun t ↦ ldsboOutput A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
      let xhatk := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y k
      let covk := bilinearKalmanCov A C₀ C covW covZ cov₀ u k
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) xhatk covk
          (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) ≤
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) xhatk covk (u k))
    (hBell_lt_pos : 0 < P {ω |
      let u := fun t ↦ ldsboControl A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
      let y := fun t ↦ ldsboOutput A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
      let xhatk := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y k
      let covk := bilinearKalmanCov A C₀ C covW covZ cov₀ u k
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) xhatk covk
          (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) <
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2) xhatk covk (u k)}) :
    let μstar := tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
    IsFiniteCostPolicy A B C₀ C Q Q_T R (k + 2) P x₀ w z μstar ∧
      expectedFiniteHorizonCost A B C₀ C Q Q_T R (k + 2) P x₀ w z μstar <
        expectedFiniteHorizonCost A B C₀ C Q Q_T R (k + 2) P x₀ w z μ := by
  intro μstar
  obtain ⟨hμ, _⟩ := (isFiniteCostPolicy_iff A B C₀ C Q Q_T R (k + 2) P x₀ w z μ).mp hFin
  have hμstar_meas : IsMeasurableAdmissiblePolicy μstar :=
    measurable_tailLQGStagePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k hμ hu_k
  let xμ := fun ω t ↦ ldsboState A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
  let uμ := fun ω t ↦ ldsboControl A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
  let yμ := fun ω t ↦ ldsboOutput A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ t
  let xstar := fun ω t ↦ ldsboState A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μstar t
  let ustar := fun ω t ↦ ldsboControl A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μstar t
  let ystar := fun ω t ↦ ldsboOutput A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μstar t
  have hxstar_eq : ∀ {t : ℕ}, t ≤ k → ∀ ω, xstar ω t = xμ ω t := fun ht ω ↦
    ldsboState_tailLQGStagePolicy_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ht
  have hustar_lt_eq : ∀ {t : ℕ}, t < k → ∀ ω, ustar ω t = uμ ω t := fun ht ω ↦
    ldsboControl_tailLQGStagePolicy_lt_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
      (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) ht
  have hustar_self_eq : ∀ ω,
      ustar ω k = u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k) :=
    fun ω ↦ ldsboControl_tailLQGStagePolicy_self_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀
      k μ u_k (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω)
  have hXk_star_Lp : ∀ i : n, MemLp (fun ω ↦ xstar ω k i) 2 P := by
    have h := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin k
      (by omega)).1
    simpa only [xstar, hxstar_eq le_rfl] using h
  have hUk_star_Lp' : ∀ j : p, MemLp (fun ω ↦ ustar ω k j) 2 P := by
    simpa only [ustar, hustar_self_eq] using hUk_star_Lp
  have hXk1_star_Lp : ∀ i : n, MemLp (fun ω ↦ xstar ω (k + 1) i) 2 P := fun i ↦ by
    have heq : (fun ω ↦ xstar ω (k + 1) i) = fun ω ↦
        (A *ᵥ xstar ω k + B *ᵥ ustar ω k) i + w k ω i := funext fun ω ↦ by
      dsimp only [xstar, ustar]
      rw [ldsboState_succ]; rfl
    rw [heq]
    exact ((ProbabilityTheory.memLp_mulVec A hXk_star_Lp i).add
      (ProbabilityTheory.memLp_mulVec B hUk_star_Lp' i)).add (hReal.memLp_w k i)
  have hxhatk1_star_Lp : ∀ i : n, MemLp (fun ω ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) (k + 1) i) 2 P :=
    memLp_bilinearKalmanState_of_memLp_ldsboState A B C₀ C hCov xhat₀ hReal hμstar_meas (k + 1)
      hXk1_star_Lp
  have hUk1_star_Lp : ∀ j : p, MemLp (fun ω ↦ ustar ω (k + 1) j) 2 P := by
    have heq : (fun ω ↦ ustar ω (k + 1)) = fun ω ↦
        lqgGain A B Q Q_T R (k + 2) (k + 1) *ᵥ
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) (k + 1) :=
      funext fun ω ↦ by
        dsimp only [ustar, ystar]
        rw [ldsboControl_tailLQGStagePolicy_succ_eq, lqgPolicyInput_def]
    intro j
    have heqj : (fun ω ↦ ustar ω (k + 1) j) = fun ω ↦
        (lqgGain A B Q Q_T R (k + 2) (k + 1) *ᵥ
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) (k + 1)) j :=
      funext fun ω ↦ congrFun (congrFun heq ω) j
    rw [heqj]
    exact ProbabilityTheory.memLp_mulVec _ hxhatk1_star_Lp j
  have hXk2_star_Lp : ∀ i : n, MemLp (fun ω ↦ xstar ω (k + 2) i) 2 P := fun i ↦ by
    have heq : (fun ω ↦ xstar ω (k + 2) i) = fun ω ↦
        (A *ᵥ xstar ω (k + 1) + B *ᵥ ustar ω (k + 1)) i + w (k + 1) ω i := funext fun ω ↦ by
      dsimp only [xstar, ustar]
      rw [ldsboState_succ]; rfl
    rw [heq]
    exact ((ProbabilityTheory.memLp_mulVec A hXk1_star_Lp i).add
      (ProbabilityTheory.memLp_mulVec B hUk1_star_Lp i)).add (hReal.memLp_w (k + 1) i)
  obtain ⟨hPref_μ_int, hBell_μ_int, hBell_μ_le, _⟩ :=
    expectedFiniteHorizonCost_tail_eq_and_ge A B C₀ C hCost hCov xhat₀ hReal k hFin
  have hCost_split : ∀ (x' : Ω → ℕ → n → ℝ) (u' : Ω → ℕ → p → ℝ) (ω : Ω),
      finiteHorizonQuadraticCost Q Q_T R (k + 2) (x' ω) (u' ω) =
        (∑ t ∈ Finset.range k, (x' ω t ⬝ᵥ (Q *ᵥ x' ω t) + u' ω t ⬝ᵥ (R *ᵥ u' ω t))) +
        (x' ω k ⬝ᵥ (Q *ᵥ x' ω k) + u' ω k ⬝ᵥ (R *ᵥ u' ω k) +
          x' ω (k + 1) ⬝ᵥ (Q *ᵥ x' ω (k + 1)) + u' ω (k + 1) ⬝ᵥ (R *ᵥ u' ω (k + 1)) +
          x' ω (k + 2) ⬝ᵥ (Q_T *ᵥ x' ω (k + 2))) := by
    intro x' u' ω
    rw [finiteHorizonQuadraticCost_def, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  have hPref_star_eq : (fun ω ↦ ∑ t ∈ Finset.range k,
      (xstar ω t ⬝ᵥ (Q *ᵥ xstar ω t) + ustar ω t ⬝ᵥ (R *ᵥ ustar ω t))) =
      fun ω ↦ ∑ t ∈ Finset.range k,
        (xμ ω t ⬝ᵥ (Q *ᵥ xμ ω t) + uμ ω t ⬝ᵥ (R *ᵥ uμ ω t)) := by
    funext ω
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htk := Finset.mem_range.mp ht
    rw [hxstar_eq htk.le, hustar_lt_eq htk]
  have hTail_star_int : Integrable (fun ω ↦
      xstar ω k ⬝ᵥ (Q *ᵥ xstar ω k) + ustar ω k ⬝ᵥ (R *ᵥ ustar ω k) +
        xstar ω (k + 1) ⬝ᵥ (Q *ᵥ xstar ω (k + 1)) + ustar ω (k + 1) ⬝ᵥ (R *ᵥ ustar ω (k + 1)) +
        xstar ω (k + 2) ⬝ᵥ (Q_T *ᵥ xstar ω (k + 2))) P :=
    ((((integrable_quad_of_memLp_gh Q hXk_star_Lp).add
      (integrable_quad_of_memLp_gh R hUk_star_Lp')).add
      (integrable_quad_of_memLp_gh Q hXk1_star_Lp)).add
      (integrable_quad_of_memLp_gh R hUk1_star_Lp)).add
      (integrable_quad_of_memLp_gh Q_T hXk2_star_Lp)
  have hFin_star : IsFiniteCostPolicy A B C₀ C Q Q_T R (k + 2) P x₀ w z μstar := by
    refine (isFiniteCostPolicy_iff A B C₀ C Q Q_T R (k + 2) P x₀ w z μstar).mpr ⟨hμstar_meas, ?_⟩
    have heq : (fun ω ↦ finiteHorizonQuadraticCost Q Q_T R (k + 2) (xstar ω) (ustar ω)) =
        fun ω ↦ (∑ t ∈ Finset.range k,
          (xμ ω t ⬝ᵥ (Q *ᵥ xμ ω t) + uμ ω t ⬝ᵥ (R *ᵥ uμ ω t))) +
        (xstar ω k ⬝ᵥ (Q *ᵥ xstar ω k) + ustar ω k ⬝ᵥ (R *ᵥ ustar ω k) +
          xstar ω (k + 1) ⬝ᵥ (Q *ᵥ xstar ω (k + 1)) + ustar ω (k + 1) ⬝ᵥ (R *ᵥ ustar ω (k + 1)) +
          xstar ω (k + 2) ⬝ᵥ (Q_T *ᵥ xstar ω (k + 2))) := by
      funext ω; rw [hCost_split xstar ustar ω, ← congrFun hPref_star_eq ω]
    rw [heq]; exact hPref_μ_int.add hTail_star_int
  refine ⟨hFin_star, ?_⟩
  obtain ⟨_, hBell_star_int, _, hBell_star_eq⟩ :=
    expectedFiniteHorizonCost_tail_eq_and_ge A B C₀ C hCost hCov xhat₀ hReal k hFin_star
  have h_star_lqg : ∀ ω, ustar ω (k + 1) =
      lqgPolicyInput A B Q Q_T R (k + 2) (k + 1)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) (k + 1)) :=
    fun ω ↦ ldsboControl_tailLQGStagePolicy_succ_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀
      k μ u_k (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω)
  have hBell_star_exp := hBell_star_eq h_star_lqg
  have hxhatk_star_eq : ∀ ω,
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) k =
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k := fun ω ↦ by
    dsimp only [ustar, ystar, uμ, yμ]
    rw [← bilinearKalmanState_extendFinSeqZero_ldsboHistory,
      ← bilinearKalmanState_extendFinSeqZero_ldsboHistory,
      ldsboHistory_tailLQGStagePolicy_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
        (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) le_rfl]
  have hcovk_star_eq : ∀ ω,
      bilinearKalmanCov A C₀ C covW covZ cov₀ (ustar ω) k =
        bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k := fun ω ↦ by
    dsimp only [ustar, uμ]
    rw [← bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      ← bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      ldsboHistory_tailLQGStagePolicy_eq A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ k μ u_k
        (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) le_rfl]
  have hBell_star_rewrite :
      (fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (ustar ω) (ystar ω) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (ustar ω) k) (ustar ω k)) =
      fun ω ↦ bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
        (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) := by
    funext ω; rw [hxhatk_star_eq, hcovk_star_eq, hustar_self_eq]
  rw [hBell_star_rewrite] at hBell_star_int hBell_star_exp
  have hDiff_int : Integrable (fun ω ↦
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k) (uμ ω k) -
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
          (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k))) P :=
    hBell_μ_int.sub hBell_star_int
  have hDiff_nn : ∀ ω, 0 ≤
      bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k) (uμ ω k) -
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
          (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) :=
    fun ω ↦ sub_nonneg.mpr (hBell_le ω)
  have hDiff_pos : 0 < ∫ ω,
      (bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k) (uμ ω k) -
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
          (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
          (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
          (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k))) ∂P := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hDiff_nn) hDiff_int]
    have hsub : {ω |
        bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
            (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
            (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) <
          bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
            (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k) (uμ ω k)} ⊆
        Function.support fun ω ↦
          bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
              (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
              (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k) (uμ ω k) -
            bellmanTwoStepObj A B C₀ C Q Q_T R covW covZ (k + 2)
              (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ (uμ ω) (yμ ω) k)
              (bilinearKalmanCov A C₀ C covW covZ cov₀ (uμ ω) k)
              (u_k (ldsboHistory A B C₀ C (x₀ ω) (fun s ↦ w s ω) (fun s ↦ z s ω) μ k)) := by
      intro ω hlt
      exact ne_of_gt (sub_pos.mpr hlt)
    exact lt_of_lt_of_le hBell_lt_pos (measure_mono hsub)
  rw [integral_sub hBell_μ_int hBell_star_int, sub_pos] at hDiff_pos
  have hTail_μ_int : Integrable (fun ω ↦
      xμ ω k ⬝ᵥ (Q *ᵥ xμ ω k) + uμ ω k ⬝ᵥ (R *ᵥ uμ ω k) +
        xμ ω (k + 1) ⬝ᵥ (Q *ᵥ xμ ω (k + 1)) + uμ ω (k + 1) ⬝ᵥ (R *ᵥ uμ ω (k + 1)) +
        xμ ω (k + 2) ⬝ᵥ (Q_T *ᵥ xμ ω (k + 2))) P := by
    have hXk_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin k
      (by omega)).1
    have hUk_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin k
      (by omega)).2 (by omega)
    have hXk1_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin (k + 1)
      (by omega)).1
    have hUk1_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin (k + 1)
      (by omega)).2 (by omega)
    have hXk2_Lp := (memLp_ldsbo_of_finiteCost A B C₀ C Q Q_T R hCost hCov xhat₀ hReal hFin (k + 2)
      le_rfl).1
    exact ((((integrable_quad_of_memLp_gh Q hXk_Lp).add
      (integrable_quad_of_memLp_gh R hUk_Lp)).add
      (integrable_quad_of_memLp_gh Q hXk1_Lp)).add
      (integrable_quad_of_memLp_gh R hUk1_Lp)).add
      (integrable_quad_of_memLp_gh Q_T hXk2_Lp)
  rw [expectedFiniteHorizonCost_def, expectedFiniteHorizonCost_def]
  change ∫ ω, finiteHorizonQuadraticCost Q Q_T R (k + 2) (xstar ω) (ustar ω) ∂P <
    ∫ ω, finiteHorizonQuadraticCost Q Q_T R (k + 2) (xμ ω) (uμ ω) ∂P
  simp_rw [hCost_split xstar ustar, hCost_split xμ uμ]
  rw [integral_add (by rw [hPref_star_eq]; exact hPref_μ_int) hTail_star_int,
    integral_add hPref_μ_int hTail_μ_int, hPref_star_eq, hBell_star_exp]
  linarith

end GeneralHorizonBellman

end Papers.arxiv_2504_11555
