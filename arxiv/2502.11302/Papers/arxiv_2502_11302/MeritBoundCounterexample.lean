module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.MeritDecrease
public import Papers.arxiv_2502_11302.NoiseLevel

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Merit-Error and Reciprocal Step-Bound Counterexamples (`arXiv:2502.11302v1`)

Constructs an explicit `Fin 1` infinite non-terminating `IsAlgoRun` under standard Lean axioms for
Curtis, Dezfulian, and Wächter (`arXiv:2502.11302v1`) satisfying all convergence assumptions that
refutes both: (1) bounding `|ε_k^τ|` by `τ_0` and setting `c_2^{m,2} = τ_0 g_sup` in `calEkmTwo`
when `τ̄_0 > 2 τ_0` (`τ_k = 4/79`, `τ̄_k = 1`); and (2) the intermediate reciprocal step bound
`(α_k^{max})⁻¹ ≤ η_s⁻¹ ‖d_k^s‖` when `α_k^{max} = 1` and `d_k^s = 0` for all `k ≥ 1`.

## Main declarations

- `erratum6_cor_m1_m2_tau0_counterexample`
- `erratum7_inv_alphaMax_zero_ds_counterexample`

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`): `body.tex:905-914`
  (`Corollary 4.3`) and `body.tex:1043` (reciprocal step-size bound).

## Formalization notes

Provides the compiling counterexamples recorded in `README.md#formalization-notes` justifying
`max τ_0 τ̄_0 · g_sup` in `c_2^{m,2}` and `max 1 (η_s⁻¹ ‖d_k^s‖)` in `exists_inv_alphaMaxSeq_le`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

private lemma ce_norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs])

private lemma ce_fin1_toLp_abs (a : ℝ) : ‖WithLp.toLp 2 ![a]‖ = |a| := by
  simpa using ce_norm_fin1_eq_abs (WithLp.toLp 2 ![a])

private lemma ce_fin1_ball_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |x 0| < 1 := by
  simp [Metric.mem_ball, dist_zero_right, ce_norm_fin1_eq_abs]

private lemma ce_one_eq_hessianBlock :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      hessianBlock (1 : Matrix (Fin 1) (Fin 1) ℝ) (diagMat (onesVec 1)) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [hessianBlock_def, diagMat_def, onesVec_def]

private lemma ce_one_toEuclideanLin_id (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma ce_diag_onesVec_lin (y : EuclideanSpace ℝ (Fin 1)) :
    (diagMat (onesVec 1)).toEuclideanLin y = y := by
  ext i; simp [diagMat_toEuclideanLin_apply, onesVec_apply]

private lemma ce_combinedJac_zero_mulVec (a b : EuclideanSpace ℝ (Fin 1)) :
    (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1)).toEuclideanLin (mkPrimal a b) = b := by
  rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, map_zero,
    LinearMap.zero_apply, zero_add, ce_diag_onesVec_lin]

private lemma ce_combinedJac_zero_transpose_mulVec (c : EuclideanSpace ℝ (Fin 1)) :
    (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))ᵀ.toEuclideanLin c = mkPrimal 0 c := by
  rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
    ce_diag_onesVec_lin]

private lemma ce_combinedJac_zero_mul_transpose :
    combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1) *
      (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))ᵀ = 1 := by
  rw [combinedJac_mul_transpose]; ext i j; fin_cases i; fin_cases j; simp [onesVec_apply]

private lemma ce_l2_opNorm_one_fin1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) (by simp)

private lemma ce_l2_opNorm_combinedJac_zero :
    ‖combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1)‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self
    (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))ᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    ce_combinedJac_zero_mul_transpose, ce_l2_opNorm_one_fin1,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, ← sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.symm.trans (one_pow 2).symm)

private lemma ce_newton_sol_mu (μ gx dx cVal yVal : ℝ) (hdx : dx = -gx) (hy : yVal = μ - cVal) :
    IsPerturbedNewtonSol (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (combinedJac 0 (onesVec 1)) (combinedGrad (WithLp.toLp 2 ![gx]) μ)
      (mkPrimal 0 (WithLp.toLp 2 ![cVal]))
      (mkPrimal (WithLp.toLp 2 ![dx]) (WithLp.toLp 2 ![cVal])) (WithLp.toLp 2 ![yVal]) := by
  rw [isPerturbedNewtonSol_def, ce_one_toEuclideanLin_id, ce_combinedJac_zero_transpose_mulVec,
    combinedGrad_def, ← mkPrimal_add, ← mkPrimal_neg, primal_ext_iff,
    ce_combinedJac_zero_mulVec, ce_combinedJac_zero_mulVec]
  exact ⟨⟨by ext i; fin_cases i; simp [hdx], by ext i; fin_cases i; simp [onesVec_apply, hy]⟩, rfl⟩

private lemma ce_normal_unit_neg (cVal : ℝ) :
    IsNormalTRStep (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))
      (WithLp.toLp 2 ![cVal]) 1 (mkPrimal 0 (WithLp.toLp 2 ![-cVal])) := by
  rw [isNormalTRStep_def, ce_combinedJac_zero_transpose_mulVec]
  refine ⟨⟨WithLp.toLp 2 ![-cVal], by rw [ce_combinedJac_zero_transpose_mulVec]⟩,
    ?_, fun w _ _ ↦ ?_⟩
  · rw [one_mul, norm_mkPrimal_zero_left, norm_mkPrimal_zero_left, ce_fin1_toLp_abs,
      ce_fin1_toLp_abs, abs_neg]
  · rw [ce_combinedJac_zero_mulVec, show WithLp.toLp 2 ![cVal] + WithLp.toLp 2 ![-cVal] = 0 by
      ext i; fin_cases i; simp, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

private lemma ce_tauStep_top {g v u d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    {c : EuclideanSpace ℝ (Fin 1)} {J : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {W : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} {δτ τPrev : ℝ}
    (hdenom : ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ ≤ 0) :
    tauStep (1 / 2) δτ τPrev g c J W v u d = τPrev := by
  have ht : tauTrialVal (1 / 2) g c J W v u d = ⊤ := by
    rw [tauTrialVal_def]; dsimp only; split_ifs; rfl
  rw [tauStep_def, ht]; simp only [le_top, ↓reduceIte]

private def err6P : NlpProblem 1 1 := ⟨fun x ↦ (x 0 - 1 / 2) ^ 2 / 4, fun _ ↦ WithLp.toLp 2 ![-1]⟩
private def err6O : NoisyOracle 1 1 :=
  ⟨err6P.fBar0, err6P.trueGrad0, fun x ↦ if x 0 = -1 / 2 then 0 else WithLp.toLp 2 ![-1], fun _ ↦ 0⟩
private def err6X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
private def err6Eps : NoiseBounds := ⟨1, 1, 1, 1 / 4⟩
private def err6DxSeq (k : ℕ) : ℝ := if k = 0 then 1 / 2 else (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)
private def err6AlphaMaxSeq (k : ℕ) : ℝ := if k = 0 then 1 / 2 else 1
private def err6XSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k = 0 then WithLp.toLp 2 ![-1 / 2]
  else WithLp.toLp 2 ![1 / 2 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)]
private def err6ZSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := mkPrimal (err6XSeq k) (onesVec 1)
private def err6VSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  if k = 0 then mkPrimal 0 (WithLp.toLp 2 ![-1]) else 0
private def err6DSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  if k = 0 then mkPrimal (WithLp.toLp 2 ![1 / 2]) (WithLp.toLp 2 ![-1])
  else mkPrimal (WithLp.toLp 2 ![err6DxSeq k]) 0
private def err6DBarSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  mkPrimal (WithLp.toLp 2 ![err6DxSeq k]) 0
private def err6YSeq (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k = 1 then WithLp.toLp 2 ![11] else WithLp.toLp 2 ![10]

private lemma err6_grad_eq (x : EuclideanSpace ℝ (Fin 1)) :
    err6P.trueGrad0 x = WithLp.toLp 2 ![(x 0 - 1 / 2) / 2] := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (y 0 - 1 / 2) ^ 2 / 4
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 / 2) p0 x :=
    p0.hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hf : HasFDerivAt f (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) x := by
    simpa [f, div_eq_inv_mul, mul_smul] using (hlin.pow 2).const_mul (4 : ℝ)⁻¹
  have hd : (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) =
      InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 ![(x 0 - 1 / 2) / 2]) := by
    ext h; simp [p0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]; ring
  rw [hd] at hf; rw [NlpProblem.trueGrad0_def]; simpa [f, err6P] using hf.hasGradientAt.gradient

private lemma err6_jac_eq (x : EuclideanSpace ℝ (Fin 1)) : err6P.trueJacI x = 0 := by
  have hc : HasFDerivAt err6P.cBarI
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) x := hasFDerivAt_const _ x
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]; simp

private lemma err6_true_grad_jac (k : ℕ) :
    err6P.trueBarrierGrad 10 (err6ZSeq k) = combinedGrad (WithLp.toLp 2 ![-err6DxSeq k]) 10 ∧
    err6P.trueBarrierJac (err6ZSeq k) = combinedJac 0 (onesVec 1) := by
  refine ⟨?_, by rw [NlpProblem.trueBarrierJac_def, err6ZSeq, primalX_mkPrimal, primalS_mkPrimal,
    err6_jac_eq]⟩
  rw [NlpProblem.trueBarrierGrad_def, err6ZSeq, primalX_mkPrimal, err6_grad_eq]
  refine congrArg (combinedGrad · 10) ?_
  ext i; fin_cases i; by_cases hk : k = 0 <;> simp [err6XSeq, err6DxSeq, hk] <;> ring

private lemma err6_valid :
    AssumptionErr0 err6P err6O err6Eps err6X (fun k ↦ primalX (err6ZSeq k)) ∧
    TrialSegInDomain err6X err6ZSeq err6DSeq err6AlphaMaxSeq ∧
    AssumptionBounded err6P err6O 10 err6ZSeq err6VSeq (fun _ ↦ 0) (fun _ ↦ 1) ∧
    AssumptionSBounded err6ZSeq ∧
    AssumptionSigmaJ err6O err6Eps err6ZSeq ∧
    AssumptionNoiseLevel err6P err6O err6Eps err6ZSeq (fun _ ↦ 1) 0 0 ∧
    IsAlgoRun err6P err6O err6Eps AlgoParams.standard 10 (WithLp.toLp 2 ![10]) err6ZSeq err6VSeq
      (fun _ ↦ 1) err6DSeq err6YSeq (fun _ ↦ 4 / 79) err6AlphaMaxSeq err6AlphaMaxSeq (fun _ ↦ 0)
      err6DBarSeq err6DBarSeq (fun _ ↦ WithLp.toLp 2 ![10]) (fun _ ↦ 1) := by
  let p := AlgoParams.standard
  let W1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  have hx_lt1 : ∀ k, k ≠ 0 → 1 / 2 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) > -1 / 2 ∧
      1 / 2 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) < 1 / 2 := fun k _ ↦ by
    have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1) := by positivity
    have hp1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith
  have hx_ne : ∀ k, k ≠ 0 → err6XSeq k 0 ≠ -1 / 2 := fun k hk h ↦ by
    simp only [err6XSeq, hk, ↓reduceIte, Matrix.cons_val_zero] at h; linarith [(hx_lt1 k hk).1]
  have hx_mem : ∀ k, err6XSeq k ∈ err6X := fun k ↦ by
    rw [err6X, ce_fin1_ball_iff, abs_lt]; by_cases hk : k = 0
    · simp [err6XSeq, hk]; norm_num
    · simp only [err6XSeq, hk, ↓reduceIte, Matrix.cons_val_zero]
      constructor <;> linarith [(hx_lt1 k hk).1, (hx_lt1 k hk).2]
  have hpow_pred : ∀ k, k ≠ 0 → (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) :=
    fun k hk ↦ by rw [← mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  have hErr : AssumptionErr0 err6P err6O err6Eps err6X (fun k ↦ primalX (err6ZSeq k)) :=
    { iter_mem := fun k ↦ by simp only [err6ZSeq, primalX_mkPrimal]; exact hx_mem k
      isOpen_X := Metric.isOpen_ball, convex_X := convex_ball 0 1
      contDiff_fBar0 := (((ContinuousLinearMap.contDiff (EuclideanSpace.proj 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).sub contDiff_const).pow 2).div_const 4 |>.contDiffOn
      contDiff_cBarI := contDiffOn_const
      bddBelow_fBar0 := ⟨0, fun _ _ ↦ by dsimp only [err6P]; positivity⟩
      bdd_cBarI := ⟨1, zero_lt_one, fun _ _ ↦ by simp [err6P, ce_fin1_toLp_abs]⟩
      bdd_trueGrad0 := ⟨1, zero_lt_one, fun x hx ↦ by
        rw [err6_grad_eq, ce_fin1_toLp_abs, abs_le]
        have hx0 := abs_lt.mp ((ce_fin1_ball_iff x).mp hx); constructor <;> linarith⟩
      bdd_trueJacI := ⟨1 / 100, by norm_num, fun x _ ↦ by rw [err6_jac_eq, norm_zero]; norm_num⟩
      lipschitz_trueGrad0 := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [err6_grad_eq, err6_grad_eq, one_mul, ce_norm_fin1_eq_abs, ce_norm_fin1_eq_abs]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero]
        rw [show (x 0 - 1 / 2) / 2 - (y 0 - 1 / 2) / 2 = (1 / 2 : ℝ) * (x 0 - y 0) by ring,
          abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)⟩
      lipschitz_trueJacI := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [err6_jac_eq, err6_jac_eq, sub_self, norm_zero]; positivity⟩
      pos_noise := ⟨by norm_num [err6Eps], by norm_num [err6Eps], by norm_num [err6Eps],
        by norm_num [err6Eps]⟩
      err_f0 := fun _ _ ↦ by simp [err6O, err6Eps]
      err_g0 := fun _ _ ↦ by simp [err6O, err6Eps]
      err_cI := fun x _ ↦ by
        dsimp only [err6P, err6O]; split_ifs
        · simp [ce_fin1_toLp_abs, err6Eps]
        · rw [sub_self, norm_zero]; norm_num [err6Eps]
      err_JI := fun x _ ↦ by rw [err6_jac_eq]; simp [err6O, err6Eps] }
  have hs_pos : ∀ k i, 0 < primalS (err6ZSeq k) i := fun _ _ ↦ by simp [err6ZSeq, onesVec_apply]
  have hspd : ∀ q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), q ≠ 0 → 0 < ⟪q, W1.toEuclideanLin q⟫_ℝ :=
    fun q hq ↦ by rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq]; positivity
  have hBnd : AssumptionBounded err6P err6O 10 err6ZSeq err6VSeq (fun _ ↦ 0) (fun _ ↦ W1) :=
    { block_form := fun _ ↦ ⟨1, onesVec 1, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply],
        ce_one_eq_hessianBlock⟩
      unique_sol_noisy := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
        (by rw [NoisyOracle.barrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hs_pos k))
        (fun q _ ↦ hspd q)).2 _ _
      unique_sol_true := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
        (by rw [NlpProblem.trueBarrierJac_def]
            exact hasFullRowRank_combinedJac_of_pos _ (hs_pos k)) (fun q _ ↦ hspd q)).2 _ _
      posDef_null := ⟨1, zero_lt_one, fun _ q _ ↦ by
        rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq, one_mul]⟩
      bdd_norm := ⟨‖W1‖ + 1, by positivity, fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }
  have hS : AssumptionSBounded err6ZSeq := ⟨1, zero_lt_one, fun _ ↦ by
    dsimp only [err6ZSeq]; rw [primalS_mkPrimal, norm_onesVec]; norm_num⟩
  have hjac_n : ∀ k, err6O.barrierJac (err6ZSeq k) = combinedJac 0 (onesVec 1) := fun _ ↦ by
    rw [NoisyOracle.barrierJac_def, err6ZSeq, primalS_mkPrimal]; rfl
  have hSig : AssumptionSigmaJ err6O err6Eps err6ZSeq := by
    refine ⟨0, 1 / 2, by norm_num [err6Eps], fun k _ ↦ ?_⟩
    rw [hjac_n k]; refine le_minRowSingularValue_of_forall zero_lt_one _ fun y ↦ ?_
    rw [ce_combinedJac_zero_transpose_mulVec, norm_mkPrimal_zero_left]
    exact mul_le_of_le_one_left (norm_nonneg y) (by norm_num)
  have hNL : AssumptionNoiseLevel err6P err6O err6Eps err6ZSeq (fun _ ↦ W1) 0 0 := fun k _ ↦ by
    have hΓ : gammaMat W1 0 (combinedJac 0 (onesVec 1)) = 1 := by
      rw [gammaMat_def, zero_smul, add_zero]
    have hT : ‖W1⁻¹ * (combinedJac 0 (onesVec 1))ᵀ‖ = 1 := by
      dsimp only [W1]
      rw [inv_one, Matrix.one_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.l2_opNorm_conjTranspose, ce_l2_opNorm_combinedJac_zero]
    rw [hjac_n k, (err6_true_grad_jac k).2, hΓ, sub_self, norm_zero, mul_zero, zero_add, zero_mul,
      add_zero, hT, inv_one, Matrix.mul_one, ce_combinedJac_zero_mul_transpose, inv_one,
      ce_l2_opNorm_one_fin1, one_mul, one_mul]
    norm_num [err6Eps]
  have hcon_n : ∀ k, err6O.barrierCon (err6ZSeq k) = if k = 0 then onesVec 1 else 0 := fun k ↦ by
    rw [NoisyOracle.barrierCon_def, err6ZSeq, primalX_mkPrimal, primalS_mkPrimal]
    by_cases hk : k = 0
    · simp [hk, err6O, err6XSeq]
    · simp only [hk, ↓reduceIte, err6O, hx_ne k hk]; ext i; fin_cases i; simp [onesVec_apply]
  have hcon_t : ∀ k, err6P.trueBarrierCon (err6ZSeq k) = 0 := fun _ ↦ by
    rw [NlpProblem.trueBarrierCon_def, err6ZSeq, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err6P, onesVec_apply]
  have hgrad_n : ∀ k, err6O.barrierGrad 10 (err6ZSeq k) =
      combinedGrad (WithLp.toLp 2 ![-err6DxSeq k]) 10 := fun k ↦ by
    simpa [NoisyOracle.barrierGrad_def, NlpProblem.trueBarrierGrad_def, err6O] using
      (err6_true_grad_jac k).1
  have hjt0 : (err6O.barrierJac (err6ZSeq 0))ᵀ.toEuclideanLin (err6O.barrierCon (err6ZSeq 0)) ≠
      0 := fun hjt ↦ by
    rw [hjac_n 0, hcon_n 0] at hjt
    simp only [↓reduceIte, ce_combinedJac_zero_transpose_mulVec] at hjt
    have hs0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ primalS z 0) hjt
    simp [onesVec_apply] at hs0
  have hrun : IsAlgoRun err6P err6O err6Eps p 10 (WithLp.toLp 2 ![10]) err6ZSeq err6VSeq
      (fun _ ↦ W1) err6DSeq err6YSeq (fun _ ↦ 4 / 79) err6AlphaMaxSeq err6AlphaMaxSeq (fun _ ↦ 0)
      err6DBarSeq err6DBarSeq (fun _ ↦ WithLp.toLp 2 ![10]) (fun _ ↦ 1) :=
    { params_inRange := AlgoParams.standard_inRange, noise_pos := hErr.pos_noise
      mu_pos := by norm_num, init_s_pos := hs_pos 0
      init_c_nonneg := fun i ↦ by rw [hcon_n 0]; simp [onesVec_apply]
      init_y := rfl
      no_tm1 := fun k ⟨hjt, hc⟩ ↦ if hk : k = 0 then hjt0 (hk ▸ hjt)
        else hc fun i ↦ by simp [err6ZSeq, err6O, hx_ne k hk]
      normal_step := fun k ↦ by
        rw [hjac_n k, hcon_n k]; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, err6VSeq, show p.omega = 1 from rfl]
          nth_rw 2 [show onesVec 1 = WithLp.toLp 2 ![1] by ext i; fin_cases i; simp [onesVec_apply]]
          exact ce_normal_unit_neg 1
        · simp only [hk, ↓reduceIte, err6VSeq]
          rw [isNormalTRStep_zero_iff AlgoParams.standard_inRange.omega_pos, map_zero]
      newton_step := fun k ↦ by
        rw [hjac_n k, hgrad_n k]; by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte, err6VSeq, err6DSeq, err6YSeq, Nat.zero_add, err6DxSeq]
          exact ce_newton_sol_mu 10 (-(1 / 2)) (1 / 2) (-1) 11 (by norm_num) (by norm_num)
        · simp only [hk, ↓reduceIte, show k + 1 ≠ 1 by omega, err6VSeq, err6DSeq, err6YSeq]
          simpa only [show (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) = 0 by
            ext i; fin_cases i; simp, mkPrimal_zero] using
            ce_newton_sol_mu 10 (-err6DxSeq k) (err6DxSeq k) 0 10 (neg_neg _).symm (by ring)
      no_tm2 := fun k ⟨hjt, h0⟩ ↦ by
        by_cases hk : k = 0
        · exact hjt0 (hk ▸ hjt)
        · have hx0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ primalX z 0) h0
          rw [primalX_add, primalX_zero, hgrad_n k, primalX_combinedGrad, hjac_n k,
            ce_combinedJac_zero_transpose_mulVec, primalX_mkPrimal, add_zero] at hx0
          have hdx_pos : 0 < err6DxSeq k := by
            dsimp only [err6DxSeq]; simp only [hk, ↓reduceIte]; positivity
          simp at hx0; linarith
      tau_step := fun k ↦ by
        rw [hgrad_n k, hcon_n k, hjac_n k]; by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte, err6VSeq, err6DSeq, err6DxSeq]
          have hu0 : tangStep (mkPrimal (WithLp.toLp 2 ![1 / 2]) (WithLp.toLp 2 ![-1]))
              (mkPrimal 0 (WithLp.toLp 2 ![-1])) = mkPrimal (WithLp.toLp 2 ![1 / 2]) 0 := by
            rw [tangStep_def, primal_ext_iff]; simp
          have hdenom : ⟪combinedGrad (WithLp.toLp 2 ![-(1 / 2 : ℝ)]) 10,
                mkPrimal (WithLp.toLp 2 ![1 / 2]) (WithLp.toLp 2 ![-1])⟫_ℝ +
              (1 / 2 : ℝ) * ⟪mkPrimal (WithLp.toLp 2 ![1 / 2]) 0,
                W1.toEuclideanLin (mkPrimal (WithLp.toLp 2 ![1 / 2]) 0)⟫_ℝ = 79 / 8 := by
            rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq, combinedGrad_def,
              inner_mkPrimal, norm_mkPrimal_zero_right, ce_fin1_toLp_abs]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]; norm_num
          have hprog : ‖onesVec 1‖ - ‖onesVec 1 +
              (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1)).toEuclideanLin
                (mkPrimal 0 (WithLp.toLp 2 ![-1]))‖ = 1 := by
            rw [ce_combinedJac_zero_mulVec, show onesVec 1 + WithLp.toLp 2 ![-1] = 0 by
              ext i; fin_cases i; simp [onesVec_apply], norm_zero, sub_zero, norm_onesVec]; norm_num
          rw [tauStep_def, tauTrialVal_def, hu0, hdenom, hprog, show p.tauNegOne = 1 from rfl,
            show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h : (79 / 8 : ℝ) ≤ 0 ↦ by norm_num at h),
            ite_eq_right_iff.mpr (fun h : ((1 : ℝ) : WithTop ℝ) ≤
              (((1 - 1 / 2 : ℝ) * 1 / (79 / 8 : ℝ) : ℝ) : WithTop ℝ) ↦ by
                rw [WithTop.coe_le_coe] at h; norm_num at h)]
          norm_num
        · simp only [hk, ↓reduceIte, err6VSeq, err6DSeq, tangStep_def, sub_zero]
          refine (ce_tauStep_top ?_).symm
          rw [ce_one_toEuclideanLin_id, combinedGrad_def, inner_mkPrimal, inner_zero_right,
            add_zero, real_inner_self_eq_norm_sq, norm_mkPrimal_zero_right, ce_fin1_toLp_abs,
            sq_abs]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          nlinarith [sq_nonneg (err6DxSeq k)]
      alpha_max_spec := fun k ↦ by
        rw [isFracToBoundary_iff AlgoParams.standard_inRange.etaS_pos (hs_pos k)
          (primalS (err6DSeq k)), fracToBoundaryBound_def, Finset.univ_unique,
          Finset.fold_singleton, show p.etaS = 1 / 2 from rfl]
        by_cases hk : k = 0 <;> simp [err6DSeq, hk, err6AlphaMaxSeq]; norm_num
      alpha_step := fun k ↦ by
        refine ⟨0, by simp, ?_, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩
        rw [satisfiesArmijo_def, show p.etaPhi = 1 / 2 from rfl, show p.zeta = 1 / 10 from rfl,
          show err6Eps.epsF = 1 from rfl, show err6Eps.epsC = 1 from rfl]
        by_cases hk : k = 0
        · subst hk; simp only [err6AlphaMaxSeq, ↓reduceIte]
          have hstep : err6ZSeq 0 + (1 / 2 : ℝ) • unscaleDir (primalS (err6ZSeq 0))
              (err6DSeq 0) = mkPrimal (err6XSeq 1) (WithLp.toLp 2 ![1 / 2]) := by
            rw [primal_ext_iff]; simp only [err6ZSeq, err6DSeq, primalX_add, primalX_smul,
              primalX_unscaleDir, primalX_mkPrimal, primalS_add, primalS_smul, primalS_unscaleDir,
              primalS_mkPrimal, ce_diag_onesVec_lin]
            exact ⟨by ext i; fin_cases i; simp [err6XSeq]; norm_num,
              by ext i; fin_cases i; simp [onesVec_apply]; norm_num⟩
          have hlog : -Real.log (1 / 2 : ℝ) ≤ 1 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
            linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hm1 : err6O.merit 10 (4 / 79) (mkPrimal (err6XSeq 1) (WithLp.toLp 2 ![1 / 2])) ≤
              (4 / 79 : ℝ) * (9 / 64 + 10) + 1 / 2 := by
            rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, NoisyOracle.barrierCon_def,
              primalX_mkPrimal, primalS_mkPrimal]
            have hcon1 : err6O.cI (err6XSeq 1) + WithLp.toLp 2 ![1 / 2] =
                WithLp.toLp 2 ![-1 / 2] := by
              ext i; fin_cases i; simp [err6O, hx_ne 1 one_ne_zero]; norm_num
            have hf1 : err6O.f0 (err6XSeq 1) = 9 / 64 := by simp [err6O, err6P, err6XSeq]; norm_num
            rw [hcon1, hf1, ce_fin1_toLp_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              Matrix.cons_val_zero]; nlinarith [hlog]
          have hm0 : err6O.merit 10 (4 / 79) (err6ZSeq 0) = 1 + 4 / 79 * (1 / 4) := by
            rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, hcon_n 0]
            simp [err6ZSeq, err6O, err6P, err6XSeq, onesVec_apply, norm_onesVec]; norm_num
          have hmod0 : modelRed (err6O.barrierGrad 10 (err6ZSeq 0))
              (err6O.barrierCon (err6ZSeq 0)) (err6O.barrierJac (err6ZSeq 0)) (err6DSeq 0)
              (4 / 79) = 1 - (4 / 79 : ℝ) * (39 / 4) := by
            rw [modelRed_def, hgrad_n 0, hcon_n 0, hjac_n 0]
            simp only [↓reduceIte, norm_onesVec, err6DSeq, err6DxSeq, ce_combinedJac_zero_mulVec]
            rw [show onesVec 1 + WithLp.toLp 2 ![-1] = 0 by
              ext i; fin_cases i; simp [onesVec_apply], norm_zero, sub_zero, combinedGrad_def,
              inner_mkPrimal]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]; norm_num
          rw [hstep, hm0, hmod0]; linarith only [hm1]
        · have hstep : err6ZSeq k + err6AlphaMaxSeq k • unscaleDir (primalS (err6ZSeq k))
              (err6DSeq k) = err6ZSeq (k + 1) := by
            rw [primal_ext_iff]; simp only [err6ZSeq, err6DSeq, err6AlphaMaxSeq, hk, ↓reduceIte,
              one_smul, primalX_add, primalX_unscaleDir, primalX_mkPrimal, primalS_add,
              primalS_unscaleDir, primalS_mkPrimal, map_zero, add_zero]
            refine ⟨by ext i; fin_cases i; simp only [err6XSeq, err6DxSeq, hk, ↓reduceIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one, PiLp.add_apply,
              Matrix.cons_val_fin_one, hpow_pred k hk]; ring, trivial⟩
          have hf_dec : err6P.fBar0 (err6XSeq (k + 1)) ≤ err6P.fBar0 (err6XSeq k) := by
            simp only [err6P, err6XSeq, hk, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.add_one_sub_one, Matrix.cons_val_zero, hpow_pred k hk]
            nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (k - 1))]
          have hm : ∀ j, j ≠ 0 → err6O.merit 10 (4 / 79) (err6ZSeq j) =
              (4 / 79 : ℝ) * err6P.fBar0 (err6XSeq j) := fun j hj ↦ by
            rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, hcon_n j]
            simp [hj, err6ZSeq, err6O, onesVec_apply]
          have hmod : modelRed (err6O.barrierGrad 10 (err6ZSeq k)) (err6O.barrierCon (err6ZSeq k))
              (err6O.barrierJac (err6ZSeq k)) (err6DSeq k) (4 / 79) =
              (4 / 79 : ℝ) * err6DxSeq k ^ 2 := by
            rw [modelRed_def, hgrad_n k, hcon_n k, hjac_n k]
            simp only [err6DSeq, hk, ↓reduceIte, norm_zero, ce_combinedJac_zero_mulVec,
              add_zero, sub_zero, combinedGrad_def, inner_mkPrimal, inner_zero_right]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
          have hdx_le : err6DxSeq k ^ 2 ≤ 9 / 64 := by
            have h0 : 0 ≤ err6DxSeq k := by dsimp only [err6DxSeq]; simp [hk]
            have h1 : err6DxSeq k ≤ 3 / 8 := by
              dsimp only [err6DxSeq]; simp only [hk, ↓reduceIte]
              exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
            nlinarith
          rw [hstep, hm (k + 1) (Nat.succ_ne_zero k), hm k hk, hmod,
            show err6AlphaMaxSeq k = 1 by simp [err6AlphaMaxSeq, hk]]
          nlinarith only [hf_dec, hdx_le]
      x_next := fun k ↦ by
        simp only [err6ZSeq, primalX_mkPrimal]; by_cases hk : k = 0
        · subst hk; ext i; fin_cases i; simp [err6XSeq, err6AlphaMaxSeq, err6DSeq]; norm_num
        · ext i; fin_cases i
          simp only [err6XSeq, err6AlphaMaxSeq, err6DSeq, err6DxSeq, hk, ↓reduceIte, one_smul,
            PiLp.add_apply, primalX_mkPrimal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_one_sub_one, Matrix.cons_val_fin_one, hpow_pred k hk]; ring
      s_next := fun k ↦ by
        simp only [err6ZSeq, primalS_mkPrimal]; ext i
        rw [slackReset_apply, primalX_mkPrimal, ce_diag_onesVec_lin]
        have hci : -err6O.cI (err6XSeq (k + 1)) i = 1 := by
          simp [err6O, hx_ne (k + 1) (Nat.succ_ne_zero k)]
        rw [hci]; by_cases hk : k = 0 <;> fin_cases i <;>
          simp [hk, err6AlphaMaxSeq, err6DSeq, onesVec_apply]
      normal_step_true := fun k ↦ by
        rw [(err6_true_grad_jac k).2, hcon_t k,
          isNormalTRStep_zero_iff AlgoParams.standard_inRange.omega_pos, map_zero]
      newton_step_true := fun k ↦ by
        rw [(err6_true_grad_jac k).2, (err6_true_grad_jac k).1]
        dsimp only [err6DBarSeq]
        simpa only [show (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) = 0 by
          ext i; fin_cases i; simp, mkPrimal_zero] using
          ce_newton_sol_mu 10 (-err6DxSeq k) (err6DxSeq k) 0 10 (neg_neg _).symm (by ring)
      u_bar_eq := fun _ ↦ by rw [tangStep_def, sub_zero]
      tau_bar_step := fun k ↦ by
        rw [(err6_true_grad_jac k).1, hcon_t k, (err6_true_grad_jac k).2,
          show (if k = 0 then p.tauNegOne else (1 : ℝ)) = 1 by split_ifs <;> rfl]
        refine (ce_tauStep_top ?_).symm
        rw [err6DBarSeq, ce_one_toEuclideanLin_id, combinedGrad_def, inner_mkPrimal,
          inner_zero_right, add_zero, real_inner_self_eq_norm_sq, norm_mkPrimal_zero_right,
          ce_fin1_toLp_abs, sq_abs]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        nlinarith [sq_nonneg (err6DxSeq k)] }
  have hTrial : TrialSegInDomain err6X err6ZSeq err6DSeq err6AlphaMaxSeq := fun k α hα ↦ by
    rw [err6X, ce_fin1_ball_iff, abs_lt]; by_cases hk : k = 0
    · simp only [err6ZSeq, err6DSeq, err6AlphaMaxSeq, hk, ↓reduceIte, primalX_mkPrimal, err6XSeq,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hα ⊢
      constructor <;> linarith [hα.1, hα.2]
    · simp only [err6ZSeq, err6DSeq, err6AlphaMaxSeq, hk, ↓reduceIte, primalX_mkPrimal, err6XSeq,
        err6DxSeq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hα ⊢
      have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1) := by positivity
      have hp1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      constructor <;> nlinarith [hα.1, hα.2]
  exact ⟨hErr, hTrial, hBnd, hS, hSig, hNL, hrun⟩

/-- Exhibits an infinite `Fin 1` `IsAlgoRun` satisfying `AssumptionErr0`, `TrialSegInDomain`,
`AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, and `AssumptionNoiseLevel`, together
with positive uniform bounds `gSup` and `JSup` on `‖P.trueBarrierGrad μ (zSeq k)‖` and
`‖P.trueBarrierJac (zSeq k)‖`, where `tauSeq k = 4 / 79` and `tauBarSeq k = 1` for all `k`, so
`|epsktau tauSeq tauBarSeq k| > tauSeq 0`, `‖dBarSeq k - dSeq k‖ ≤ 1` for all `k` with
`(tauSeq 0 * gSup + JSup) * 1 + (tauSeq 0 * gSup) * ‖dBarSeq 0‖ <
calEkmTwo P μ 1 zSeq dBarSeq tauSeq tauBarSeq 0`, and for every `k ≥ 1`, `dBarSeq k = dSeq k` with
`(tauSeq 0 * gSup + JSup) * 0 + (tauSeq 0 * gSup) * ‖dBarSeq k‖ <
calEkmTwo P μ 0 zSeq dBarSeq tauSeq tauBarSeq k`. -/
theorem erratum6_cor_m1_m2_tau0_counterexample :
    ∃ (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 1)) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (WSeq : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
      (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (yBarSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauBarSeq : ℕ → ℝ) (gSup JSup : ℝ)
      (kJ : ℕ) (lam : ℝ),
      p.InRange ∧ ε.IsPos ∧ 0 < μ ∧ AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      TrialSegInDomain X zSeq dSeq alphaMaxSeq ∧ AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧ AssumptionSigmaJ O ε zSeq ∧
      AssumptionNoiseLevel P O ε zSeq WSeq kJ lam ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      0 < gSup ∧ 0 < JSup ∧
      (∀ k, ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup ∧ ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) ∧
      (∀ k, tauSeq k = 4 / 79 ∧ tauBarSeq k = 1 ∧ |epsktau tauSeq tauBarSeq k| > tauSeq 0) ∧
      ((∀ k, ‖dBarSeq k - dSeq k‖ ≤ 1) ∧
        (tauSeq 0 * gSup + JSup) * 1 + (tauSeq 0 * gSup) * ‖dBarSeq 0‖ <
          calEkmTwo P μ 1 zSeq dBarSeq tauSeq tauBarSeq 0) ∧
      (∀ k, 1 ≤ k → dBarSeq k = dSeq k ∧
        (tauSeq 0 * gSup + JSup) * 0 + (tauSeq 0 * gSup) * ‖dBarSeq k‖ <
          calEkmTwo P μ 0 zSeq dBarSeq tauSeq tauBarSeq k) := by
  obtain ⟨hErr, hTrial, hBnd, hS, hSig, hNL, hrun⟩ := err6_valid
  have hbnd_gJ : ∀ k, ‖err6P.trueBarrierGrad 10 (err6ZSeq k)‖ ≤ (11 : ℝ) ∧
      ‖err6P.trueBarrierJac (err6ZSeq k)‖ ≤ (101 / 100 : ℝ) := fun k ↦ by
    refine ⟨?_, by rw [(err6_true_grad_jac k).2, ce_l2_opNorm_combinedJac_zero]; norm_num⟩
    rw [(err6_true_grad_jac k).1, combinedGrad_def]
    refine (norm_mkPrimal_le _ _).trans ?_
    rw [ce_fin1_toLp_abs, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
      norm_onesVec, Nat.cast_one, Real.sqrt_one, mul_one, abs_neg]
    have hdx_abs : |err6DxSeq k| ≤ 1 / 2 := by
      by_cases hk : k = 0
      · simp [err6DxSeq, hk]
      · simp only [err6DxSeq, hk, ↓reduceIte, abs_of_nonneg (by positivity :
          (0 : ℝ) ≤ 3 / 8 * (1 / 2 : ℝ) ^ (k - 1))]
        nlinarith [pow_le_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := k - 1)]
    linarith only [hdx_abs]
  have hgbar_ge : ∀ k, (10 : ℝ) ≤ ‖err6P.trueBarrierGrad 10 (err6ZSeq k)‖ := fun k ↦ by
    rw [(err6_true_grad_jac k).1, combinedGrad_def, ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_mkPrimal]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), norm_onesVec,
      Nat.cast_one, Real.sqrt_one, mul_one]
    nlinarith [sq_nonneg ‖WithLp.toLp 2 ![-err6DxSeq k]‖]
  have hdbar_pos : ∀ k, 0 < ‖err6DBarSeq k‖ := fun k ↦ by
    rw [err6DBarSeq, norm_mkPrimal_zero_right, ce_fin1_toLp_abs, abs_pos, err6DxSeq]
    split_ifs <;> positivity
  refine ⟨err6P, err6O, err6Eps, AlgoParams.standard, 10, WithLp.toLp 2 ![10], err6X, err6ZSeq,
    err6VSeq, (fun _ ↦ 1), err6DSeq, err6YSeq, (fun _ ↦ 4 / 79), err6AlphaMaxSeq, err6AlphaMaxSeq,
    (fun _ ↦ 0), err6DBarSeq, err6DBarSeq, (fun _ ↦ WithLp.toLp 2 ![10]), (fun _ ↦ 1), 11,
    101 / 100, 0, 0, AlgoParams.standard_inRange, hErr.pos_noise, by norm_num, hErr, hTrial, hBnd,
    hS, hSig, hNL, hrun, by norm_num, by norm_num, hbnd_gJ,
    fun k ↦ ⟨rfl, rfl, by rw [epsktau_def]; norm_num⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k; by_cases hk : k = 0
    · subst hk; simp only [err6DBarSeq, err6DSeq, err6DxSeq, ↓reduceIte]
      rw [← mkPrimal_sub, sub_self, zero_sub, norm_mkPrimal_zero_left, norm_neg, ce_fin1_toLp_abs,
        abs_neg, abs_one]
    · simp [err6DBarSeq, err6DSeq, hk]
  · have hd0 : ‖err6DBarSeq 0‖ = 1 / 2 := by
      rw [err6DBarSeq, norm_mkPrimal_zero_right, ce_fin1_toLp_abs]; simp [err6DxSeq]
    rw [calEkmTwo_def, epsktau_def, show (1 : ℝ) + (4 / 79 - 1) = 4 / 79 by norm_num,
      show |(4 / 79 : ℝ) - 1| = 75 / 79 by norm_num, (err6_true_grad_jac 0).2,
      ce_l2_opNorm_combinedJac_zero]
    dsimp only; nlinarith only [hgbar_ge 0, (hbnd_gJ 0).1, hd0]
  · intro k hk; refine ⟨by simp [err6DBarSeq, err6DSeq, show k ≠ 0 by omega], ?_⟩
    rw [calEkmTwo_def, epsktau_def, show |(4 / 79 : ℝ) - 1| = 75 / 79 by norm_num]
    dsimp only; nlinarith only [hgbar_ge k, hdbar_pos k]

/-- Exhibits an infinite `Fin 1` `IsAlgoRun` satisfying `AssumptionErr0`, `TrialSegInDomain`,
`AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, and `AssumptionNoiseLevel` such that
for every `k ≥ 1`, the fraction-to-the-boundary step bound satisfies `alphaMaxSeq k = 1` while the
slack search direction component satisfies `primalS (dSeq k) = 0`, whence `(alphaMaxSeq k)⁻¹ = 1`,
`p.etaS⁻¹ * ‖primalS (dSeq k)‖ = 0`, and `p.etaS⁻¹ * ‖primalS (dSeq k)‖ < (alphaMaxSeq k)⁻¹`. -/
theorem erratum7_inv_alphaMax_zero_ds_counterexample :
    ∃ (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 1)) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (WSeq : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
      (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (yBarSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauBarSeq : ℕ → ℝ) (kJ : ℕ) (lam : ℝ),
      p.InRange ∧ ε.IsPos ∧ 0 < μ ∧ AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      TrialSegInDomain X zSeq dSeq alphaMaxSeq ∧ AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧ AssumptionSigmaJ O ε zSeq ∧
      AssumptionNoiseLevel P O ε zSeq WSeq kJ lam ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      (∀ k, 1 ≤ k →
        alphaMaxSeq k = 1 ∧ primalS (dSeq k) = 0 ∧
        (alphaMaxSeq k)⁻¹ = 1 ∧ p.etaS⁻¹ * ‖primalS (dSeq k)‖ = 0 ∧
        p.etaS⁻¹ * ‖primalS (dSeq k)‖ < (alphaMaxSeq k)⁻¹) := by
  obtain ⟨hErr, hTrial, hBnd, hS, hSig, hNL, hrun⟩ := err6_valid
  refine ⟨err6P, err6O, err6Eps, AlgoParams.standard, 10, WithLp.toLp 2 ![10], err6X, err6ZSeq,
    err6VSeq, (fun _ ↦ 1), err6DSeq, err6YSeq, (fun _ ↦ 4 / 79), err6AlphaMaxSeq, err6AlphaMaxSeq,
    (fun _ ↦ 0), err6DBarSeq, err6DBarSeq, (fun _ ↦ WithLp.toLp 2 ![10]), (fun _ ↦ 1), 0, 0,
    AlgoParams.standard_inRange, hErr.pos_noise, by norm_num, hErr, hTrial, hBnd, hS, hSig, hNL,
    hrun, fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  simp [err6AlphaMaxSeq, err6DSeq, hk0]

end

end Papers.arxiv_2502_11302
