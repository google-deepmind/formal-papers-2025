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

public import Papers.arxiv_2502_11302.ModelReductionErrors

/-!
# Concrete `Fin 2` Witness for `Remark 4.1` (`arxiv-2502.11302`)

Constructs an active `Fin 2` `IsAlgoRun` satisfying `AssumptionErr0`, `AssumptionBounded`, and
`AssumptionSBounded` where all step-1 evaluation errors vanish and `E_1^{m,1} = 0`, yet
`ε_1^τ ≠ 0` and `E_1^{m,2} ≠ 0` due to step-0 merit-parameter divergence.

## Main declarations

- `exists_rem_ugly_witness_fin2`.

## Source correspondence

* `body.tex`, `Remark 4.1`
  (`body.tex:748-750`).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section ModelReductionWitnessSection

private def remPFin2 : NlpProblem 2 2 where
  fBar0 x := (x 0 - 1 / 2) ^ 2 / 4; cBarI _ := WithLp.toLp 2 ![-1, -1]

private def remOFin2 : NoisyOracle 2 2 where
  f0 := remPFin2.fBar0
  g0 x := if x = 0 then WithLp.toLp 2 ![-1 / 2, 0] else remPFin2.trueGrad0 x
  cI x := if x = 0 then WithLp.toLp 2 ![0, -1] else remPFin2.cBarI x; JI _ := 0

private lemma remPFin2_trueGrad0 (x : EuclideanSpace ℝ (Fin 2)) :
    remPFin2.trueGrad0 x = WithLp.toLp 2 ![(x 0 - 1 / 2) / 2, 0] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 1 / 2) p0 x :=
    p0.hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hf : HasFDerivAt remPFin2.fBar0
      (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) x := by
    simpa [remPFin2, div_eq_inv_mul, mul_smul] using (hlin.pow 2).const_mul (4 : ℝ)⁻¹
  have hd : (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![(x 0 - 1 / 2) / 2, 0]) := by
    ext h; simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, p0, PiLp.proj_apply]; ring
  rw [hd] at hf; rw [NlpProblem.trueGrad0_def]; simpa using hf.hasGradientAt.gradient

private lemma remPFin2_trueJacI (x : EuclideanSpace ℝ (Fin 2)) : remPFin2.trueJacI x = 0 := by
  have hc : HasFDerivAt remPFin2.cBarI
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := hasFDerivAt_const _ x
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]; simp

private lemma rem_one_eq_hessianBlock :
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      hessianBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) (diagMat (onesVec 2)) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [hessianBlock_def, diagMat_def, onesVec_def]

private lemma rem_one_toEuclideanLin_id (v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2; exact Matrix.one_mulVec v.ofLp

private lemma rem_tauStep_top_eq {g v u d : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {J : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    {W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {tauPrev : ℝ}
    (hdenom : ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ ≤ 0) :
    tauStep (1 / 2) (1 / 2) tauPrev g c J W v u d = tauPrev := by
  have ht : tauTrialVal (1 / 2) g c J W v u d = ⊤ := by rw [tauTrialVal_def]; dsimp; split_ifs; rfl
  rw [tauStep_def, ht]; simp only [le_top, ↓reduceIte]

private lemma rem_norm_fin2_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma rem_norm_fin2_left (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [rem_norm_fin2_sq]; simp [sq_abs])

private lemma rem_denom_nonpos (a : ℝ) :
    ⟪combinedGrad (WithLp.toLp 2 ![-a, 0]) (1 : ℝ),
        mkPrimal (WithLp.toLp 2 ![a, 0]) (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ +
      (1 / 2 : ℝ) * ⟪mkPrimal (WithLp.toLp 2 ![a, 0]) (0 : EuclideanSpace ℝ (Fin 2)),
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin
          (mkPrimal (WithLp.toLp 2 ![a, 0]) (0 : EuclideanSpace ℝ (Fin 2)))⟫_ℝ ≤ 0 := by
  rw [rem_one_toEuclideanLin_id, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, norm_mkPrimal_zero_right, rem_norm_fin2_sq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; nlinarith [sq_nonneg a]

private lemma rem_newton_zero_step (a : ℝ) :
    IsPerturbedNewtonSol (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))
      (combinedGrad (WithLp.toLp 2 ![-a, 0]) (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (mkPrimal (WithLp.toLp 2 ![a, 0]) (0 : EuclideanSpace ℝ (Fin 2))) (onesVec 2) := by
  rw [isPerturbedNewtonSol_def, rem_one_toEuclideanLin_id, transpose_combinedJac_toEuclideanLin,
    Matrix.transpose_zero, map_zero, LinearMap.zero_apply, combinedGrad_def, ← mkPrimal_add,
    ← mkPrimal_neg, primal_ext_iff]
  refine ⟨⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;>
    simp [diagMat_toEuclideanLin_apply, onesVec_apply]⟩,
    by simp [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal]⟩

private lemma rem_merit_eval (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
    remOFin2.merit 1 (1 / 2) (mkPrimal x (onesVec 2)) = (1 / 2 : ℝ) * ((x 0 - 1 / 2) ^ 2 / 4) := by
  rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, NoisyOracle.barrierCon_def,
    primalX_mkPrimal, primalS_mkPrimal, show ‖remOFin2.cI x + onesVec 2‖ = 0 by
      rw [norm_eq_zero]; ext i; fin_cases i <;> simp [remOFin2, hx, remPFin2, onesVec_apply],
    add_zero]
  simp [remOFin2, remPFin2, onesVec_apply]

/-- `Remark 4.1` (second part): concrete `Fin 2` `IsAlgoRun`
witness (also satisfying `AssumptionErr0`, `AssumptionBounded`, `AssumptionSBounded`) where at
`k = 1`, all four step-1 evaluation errors (`epskf`, `epskc`, `epskg`, `epskJ`) vanish and
`EkmOne ... 1 = 0`, yet `epsktau tauSeq tauBarSeq 1 ≠ 0` and `EkmTwo ... 1 ≠ 0` due to the
step-0 merit-parameter divergence. -/
theorem exists_rem_ugly_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 2)) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (dSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 2)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
      (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (yBarSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (tauBarSeq : ℕ → ℝ),
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧ AssumptionSBounded zSeq ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      epskf P O μ zSeq 1 = 0 ∧ epskc P O zSeq 1 = 0 ∧
      epskg P O μ zSeq 1 = 0 ∧ epskJ P O zSeq 1 = 0 ∧
      EkmOne P O μ zSeq dSeq tauSeq 1 = 0 ∧
      epsktau tauSeq tauBarSeq 1 ≠ 0 ∧ EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq 1 ≠ 0 := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let ε : NoiseBounds := ⟨1, 1, 1, 1⟩; let p : AlgoParams := AlgoParams.standard
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![1 / 2 - (1 / 2 : ℝ) ^ (k + 1), 0]
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun k ↦ mkPrimal (xSeq k) (onesVec 2)
  let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun k ↦ if k = 0 then mkPrimal 0 (-c0) else 0
  let dSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun k ↦
    if k = 0 then mkPrimal (WithLp.toLp 2 ![1 / 2, 0]) (-c0)
    else mkPrimal (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 2), 0]) 0
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 1 then WithLp.toLp 2 ![2, 1] else onesVec 2
  let alphaMaxSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1
  let dBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun k ↦ mkPrimal (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 2), 0]) 0
  have hx0 : xSeq 0 = 0 := by ext i; fin_cases i <;> simp [xSeq]
  have hx_ne0 : ∀ k, k ≠ 0 → xSeq k ≠ 0 := fun k hk h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [xSeq, Matrix.cons_val_zero, PiLp.zero_apply] at h00
    linarith [(pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 1)).trans
      (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4)]
  have hx_mem : ∀ k, xSeq k ∈ X := fun k ↦ by
    rw [show xSeq k ∈ X ↔ ‖xSeq k‖ < 1 by simp [X, Metric.mem_ball, dist_zero_right],
      rem_norm_fin2_left, abs_lt]
    have h1 : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans
      (by norm_num : (1 / 2 : ℝ) ^ 1 ≤ 1 / 2)
    constructor <;> linarith
  have hx_ball_lt : ∀ x ∈ X, |x 0| < 1 := fun x hx ↦ by
    have hsq := (sq_lt_one_iff₀ (norm_nonneg x)).mpr
      (by simpa [X, Metric.mem_ball, dist_zero_right] using hx)
    rw [rem_norm_fin2_sq] at hsq
    exact (sq_lt_one_iff₀ (abs_nonneg (x 0))).mp (by rw [sq_abs]; linarith [sq_nonneg (x 1)])
  have hErr : AssumptionErr0 remPFin2 remOFin2 ε X (fun k ↦ primalX (zSeq k)) :=
    { iter_mem := fun k ↦ by simp only [zSeq, primalX_mkPrimal]; exact hx_mem k
      isOpen_X := Metric.isOpen_ball, convex_X := convex_ball 0 1
      contDiff_fBar0 := (((ContinuousLinearMap.contDiff (EuclideanSpace.proj 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).sub contDiff_const).pow 2).div_const 4 |>.contDiffOn
      contDiff_cBarI := contDiffOn_const
      bddBelow_fBar0 := ⟨0, fun _ _ ↦ by dsimp only [remPFin2]; positivity⟩
      bdd_cBarI := ⟨2, by norm_num, fun _ _ ↦ (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
        rw [rem_norm_fin2_sq]; simp [remPFin2]; norm_num)⟩
      bdd_trueGrad0 := ⟨1, zero_lt_one, fun x hx ↦ by
        rw [remPFin2_trueGrad0, rem_norm_fin2_left, abs_le]
        have hx0 := abs_lt.mp (hx_ball_lt x hx); constructor <;> linarith⟩
      bdd_trueJacI := ⟨1, zero_lt_one, fun _ _ ↦ by rw [remPFin2_trueJacI, norm_zero]; norm_num⟩
      lipschitz_trueGrad0 := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [remPFin2_trueGrad0, remPFin2_trueGrad0, show WithLp.toLp 2 ![(x 0 - 1 / 2) / 2, 0] -
            WithLp.toLp 2 ![(y 0 - 1 / 2) / 2, 0] = WithLp.toLp 2 ![(x 0 - y 0) / 2, 0] by
          ext i; fin_cases i <;> simp; ring, rem_norm_fin2_left]
        refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
        rw [sq_abs, one_mul, rem_norm_fin2_sq]; simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]⟩
      lipschitz_trueJacI := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [remPFin2_trueJacI, remPFin2_trueJacI, sub_self, norm_zero]; positivity⟩
      pos_noise := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      err_f0 := fun _ _ ↦ by simp [remOFin2, ε]
      err_g0 := fun x _ ↦ by
        dsimp only [remOFin2]; split_ifs with hz
        · rw [hz, remPFin2_trueGrad0]; refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
          rw [rem_norm_fin2_sq]; simp [ε]; norm_num
        · rw [sub_self, norm_zero]; simp [ε]
      err_cI := fun x _ ↦ by
        dsimp only [remOFin2]; split_ifs with hz
        · rw [show remPFin2.cBarI x - WithLp.toLp 2 ![0, -1] = WithLp.toLp 2 ![-1, 0] by
            ext i; fin_cases i <;> simp [remPFin2], rem_norm_fin2_left]; simp [ε]
        · rw [sub_self, norm_zero]; simp [ε]
      err_JI := fun x _ ↦ by rw [remPFin2_trueJacI]; simp [remOFin2, ε] }
  have hspd : ∀ q : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), q ≠ 0 →
      0 < ⟪q, (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin q⟫_ℝ :=
    fun q hq ↦ by rw [rem_one_toEuclideanLin_id, real_inner_self_eq_norm_sq]; positivity
  have hrank : (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2)).HasFullRowRank :=
    hasFullRowRank_combinedJac_of_pos _ fun _ ↦ by simp [onesVec_apply]
  have hBnd : AssumptionBounded remPFin2 remOFin2 1 zSeq vSeq (fun _ ↦ 0) (fun _ ↦ 1) :=
    { block_form := fun _ ↦ ⟨1, onesVec 2, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply],
        rem_one_eq_hessianBlock⟩
      unique_sol_noisy := fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null (by
        rw [NoisyOracle.barrierJac_def, primalS_mkPrimal]; exact hrank) (fun q _ ↦ hspd q)).2 _ _
      unique_sol_true := fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null (by
        rw [NlpProblem.trueBarrierJac_def, primalS_mkPrimal, remPFin2_trueJacI]
        exact hrank) (fun q _ ↦ hspd q)).2 _ _
      posDef_null := ⟨1, zero_lt_one, fun _ q _ ↦ by
        rw [rem_one_toEuclideanLin_id, real_inner_self_eq_norm_sq, one_mul]⟩
      bdd_norm := ⟨‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)‖ + 1, by positivity,
        fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }
  have hS : AssumptionSBounded zSeq := ⟨‖onesVec 2‖ + 1, by positivity, fun _ ↦ by simp [zSeq]⟩
  have hones_lin : ∀ w : EuclideanSpace ℝ (Fin 2), (diagMat (onesVec 2)).toEuclideanLin w = w :=
    fun w ↦ by ext i; simp [diagMat_toEuclideanLin_apply, onesVec_apply]
  have hcon_true : ∀ k, remPFin2.trueBarrierCon (zSeq k) = 0 := fun k ↦ by
    rw [NlpProblem.trueBarrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i <;> simp [remPFin2, onesVec_apply]
  have hcon_noisy : ∀ k, remOFin2.barrierCon (zSeq k) = if k = 0 then c0 else 0 := fun k ↦ by
    rw [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal]; by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, hx0, remOFin2]; ext i; fin_cases i <;> simp [c0, onesVec_apply]
    · simp only [hk, ↓reduceIte, remOFin2, hx_ne0 k hk]; ext i
      fin_cases i <;> simp [remPFin2, onesVec_apply]
  have hjac_noisy : ∀ k, remOFin2.barrierJac (zSeq k) = combinedJac 0 (onesVec 2) := fun k ↦ by
    rw [NoisyOracle.barrierJac_def, primalX_mkPrimal, primalS_mkPrimal]; rfl
  have hjac_true : ∀ k, remPFin2.trueBarrierJac (zSeq k) = combinedJac 0 (onesVec 2) := fun k ↦ by
    rw [NlpProblem.trueBarrierJac_def, primalX_mkPrimal, primalS_mkPrimal, remPFin2_trueJacI]
  have hg0_true : ∀ k, remPFin2.trueGrad0 (xSeq k) =
      WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), 0] := fun k ↦ by
    rw [remPFin2_trueGrad0]; ext i; fin_cases i
    · simp only [xSeq, Matrix.cons_val_zero]
      have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) / 2 := by
        rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring
      change (1 / 2 - (1 / 2 : ℝ) ^ (k + 1) - 1 / 2) / 2 = -(1 / 2 : ℝ) ^ (k + 2); rw [hpow]; ring
    · simp
  have hgrad_true : ∀ k, remPFin2.trueBarrierGrad 1 (zSeq k) =
      combinedGrad (WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), 0]) 1 := fun k ↦ by
    rw [NlpProblem.trueBarrierGrad_def, primalX_mkPrimal, hg0_true k]
  have hgrad_noisy : ∀ k, remOFin2.barrierGrad 1 (zSeq k) =
      combinedGrad (if k = 0 then WithLp.toLp 2 ![-1 / 2, 0]
        else WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (k + 2), 0]) 1 := fun k ↦ by
    rw [NoisyOracle.barrierGrad_def, primalX_mkPrimal]; by_cases hk : k = 0
    · simp [hk, hx0, remOFin2]
    · simp [hk, remOFin2, hx_ne0 k hk, hg0_true k]
  have hjt0 : (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ.toEuclideanLin c0 ≠ 0 := by
    intro hjt; rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero,
      LinearMap.zero_apply, hones_lin] at hjt
    exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalS z 0) hjt)
      (by simp [c0])
  have hrun : IsAlgoRun remPFin2 remOFin2 ε p 1 (onesVec 2) zSeq vSeq (fun _ ↦ 1) dSeq
      ySeq (fun _ ↦ 1 / 2) alphaMaxSeq alphaMaxSeq (fun _ ↦ 0) dBarSeq dBarSeq
      (fun _ ↦ onesVec 2) (fun _ ↦ 1) :=
    { params_inRange := AlgoParams.standard_inRange, noise_pos := hErr.pos_noise
      mu_pos := zero_lt_one
      init_s_pos := fun _ ↦ by simp [zSeq, onesVec_apply]
      init_c_nonneg := fun i ↦ by rw [hcon_noisy 0]; fin_cases i <;> simp [c0]
      init_y := rfl
      no_tm1 := fun k ⟨hjt, hci⟩ ↦ by
        by_cases hk : k = 0
        · subst hk; rw [hjac_noisy 0, hcon_noisy 0] at hjt; exact hjt0 (by simpa using hjt)
        · apply hci; intro i; simp only [zSeq, primalX_mkPrimal, remOFin2, hx_ne0 k hk, ↓reduceIte]
          fin_cases i <;> simp [remPFin2]
      normal_step := fun k ↦ by
        rw [hjac_noisy k, hcon_noisy k]; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, vSeq]
          have hJt : (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ.toEuclideanLin c0 =
              mkPrimal 0 c0 := by
            rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero,
              LinearMap.zero_apply, hones_lin]
          refine ⟨⟨-c0, by rw [map_neg, hJt, ← mkPrimal_neg, neg_zero]⟩, ?_, fun _ _ _ ↦ ?_⟩
          · rw [hJt, show p.omega = 1 from rfl, one_mul,
              ← norm_neg (mkPrimal (0 : EuclideanSpace ℝ (Fin 2)) c0), ← mkPrimal_neg, neg_zero]
          · rw [show c0 + (combinedJac 0 (onesVec 2)).toEuclideanLin (mkPrimal 0 (-c0)) = 0 by
              rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, map_zero,
                zero_add, hones_lin, add_neg_cancel], norm_zero]; norm_num
        · simp only [hk, ↓reduceIte, vSeq]
          exact (isNormalTRStep_zero_iff AlgoParams.standard_inRange.omega_pos).mpr (by simp)
      newton_step := fun k ↦ by
        rw [hjac_noisy k, hgrad_noisy k]; by_cases hk : k = 0
        · subst hk; rw [isPerturbedNewtonSol_def, rem_one_toEuclideanLin_id]
          simp only [↓reduceIte, vSeq, dSeq, ySeq, Nat.zero_add]
          refine ⟨?_, by simp [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal]⟩
          rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero,
            LinearMap.zero_apply, hones_lin, combinedGrad_def, ← mkPrimal_add, ← mkPrimal_neg,
            primal_ext_iff]
          exact ⟨by ext i; fin_cases i <;> simp; norm_num,
            by ext i; fin_cases i <;> simp [c0, onesVec_apply]; norm_num⟩
        · simp only [hk, ↓reduceIte, show k + 1 ≠ 1 by omega, vSeq, dSeq, ySeq]
          exact rem_newton_zero_step ((1 / 2 : ℝ) ^ (k + 2))
      no_tm2 := fun k ⟨hjt, _⟩ ↦ by
        by_cases hk : k = 0
        · subst hk; rw [hjac_noisy 0, hcon_noisy 0] at hjt; exact hjt0 (by simpa using hjt)
        · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalX z 0) ‹_›
          rw [primalX_add, primalX_zero, hgrad_noisy k, primalX_combinedGrad, hjac_noisy k,
            transpose_combinedJac_toEuclideanLin, primalX_mkPrimal, Matrix.transpose_zero,
            map_zero, LinearMap.zero_apply, add_zero, ite_eq_right (fun h ↦ absurd h hk)] at h0
          simp at h0
      tau_step := fun k ↦ by
        rw [hgrad_noisy k, hcon_noisy k, hjac_noisy k]; by_cases hk : k = 0
        · subst hk
          have hu0 : tangStep (dSeq 0) (vSeq 0) = mkPrimal (WithLp.toLp 2 ![1 / 2, 0]) 0 := by
            rw [tangStep_def, primal_ext_iff]; simp [dSeq, vSeq]
          have hg0 : ⟪combinedGrad (WithLp.toLp 2 ![-1 / 2, 0]) 1, dSeq 0⟫_ℝ = 3 / 4 := by
            simp [dSeq, combinedGrad_def, mkPrimal_def, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, c0]; norm_num
          have hW0 : ⟪tangStep (dSeq 0) (vSeq 0),
              (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin
                (tangStep (dSeq 0) (vSeq 0))⟫_ℝ = 1 / 4 := by
            rw [rem_one_toEuclideanLin_id, hu0, real_inner_self_eq_norm_sq,
              norm_mkPrimal_zero_right, rem_norm_fin2_sq]; simp; norm_num
          have hprog : ‖c0‖ - ‖c0 + (combinedJac 0 (onesVec 2)).toEuclideanLin (vSeq 0)‖ = 1 := by
            rw [show c0 + (combinedJac 0 (onesVec 2)).toEuclideanLin (vSeq 0) = 0 by
              simp [vSeq, combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal,
                hones_lin], norm_zero, sub_zero, rem_norm_fin2_left]; norm_num
          have hdenom : ⟪combinedGrad (WithLp.toLp 2 ![-1 / 2, 0]) 1, dSeq 0⟫_ℝ +
              (1 / 2 : ℝ) * ⟪tangStep (dSeq 0) (vSeq 0),
                (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin
                  (tangStep (dSeq 0) (vSeq 0))⟫_ℝ = 7 / 8 := by rw [hg0, hW0]; norm_num
          rw [tauStep_def, tauTrialVal_def]; simp only [↓reduceIte]
          rw [hdenom, hprog, show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl,
            show p.tauNegOne = 1 from rfl,
            ite_eq_right (fun h : (7 / 8 : ℝ) ≤ 0 ↦ by norm_num at h),
            ite_eq_right (fun h : ((1 : ℝ) : WithTop ℝ) ≤ ↑((1 - 1 / 2 : ℝ) * 1 / (7 / 8 : ℝ)) ↦
              by rw [WithTop.coe_le_coe] at h; norm_num at h)]
          norm_num
        · simp only [hk, ↓reduceIte, vSeq, dSeq, tangStep_def, sub_zero,
            show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl]
          exact (rem_tauStep_top_eq (rem_denom_nonpos ((1 / 2 : ℝ) ^ (k + 2)))).symm
      alpha_max_spec := fun k ↦ by
        rw [isFracToBoundary_def, show p.etaS = 1 / 2 from rfl]; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, alphaMaxSeq, zSeq, dSeq, primalS_mkPrimal, hones_lin]
          refine ⟨⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩, fun _ hα ↦ ?_⟩
          · fin_cases i <;> simp [c0, onesVec_apply]
          · have h0 := hα.2 0; simp [c0, onesVec_apply] at h0; linarith
        · simp only [hk, ↓reduceIte, alphaMaxSeq, zSeq, dSeq, primalS_mkPrimal, hones_lin]
          exact ⟨⟨⟨zero_lt_one, le_rfl⟩, fun _ ↦ by simp⟩, fun _ hα ↦ hα.1.2⟩
      alpha_step := fun k ↦ by
        refine ⟨0, by simp, ?_, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩
        rw [satisfiesArmijo_def, show p.etaPhi = 1 / 2 from rfl, show p.zeta = 1 / 10 from rfl]
        by_cases hk : k = 0
        · subst hk
          have hz_step : zSeq 0 + (1 / 2 : ℝ) • unscaleDir (primalS (zSeq 0)) (dSeq 0) =
              mkPrimal (xSeq 1) (WithLp.toLp 2 ![1 / 2, 1]) := by
            rw [primal_ext_iff]; simp only [zSeq, dSeq, primalX_add, primalX_smul,
              primalX_unscaleDir, primalX_mkPrimal, primalS_add, primalS_smul, primalS_unscaleDir,
              primalS_mkPrimal, hones_lin, ↓reduceIte]
            exact ⟨by ext i; fin_cases i <;> simp [xSeq]; norm_num,
              by ext i; fin_cases i <;> simp [c0, onesVec_apply]; norm_num⟩
          have hlog_ub : -Real.log (1 / 2 : ℝ) ≤ 1 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
            linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hm1 : remOFin2.merit 1 (1 / 2) (mkPrimal (xSeq 1) (WithLp.toLp 2 ![1 / 2, 1])) ≤
              1 / 128 + 1 / 2 + 1 / 2 := by
            have hcon1 : remOFin2.cI (xSeq 1) + WithLp.toLp 2 ![1 / 2, 1] =
                WithLp.toLp 2 ![-1 / 2, 0] := by
              ext i; fin_cases i <;> simp [remOFin2, hx_ne0 1 one_ne_zero, remPFin2]; norm_num
            rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, NoisyOracle.barrierCon_def,
              primalX_mkPrimal, primalS_mkPrimal, hcon1, rem_norm_fin2_left,
              show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
            simp only [remOFin2, remPFin2, xSeq, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.log_one, add_zero, one_mul]
            linarith only [hlog_ub, show ((1 / 2 - (1 / 2 : ℝ) ^ (1 + 1)) - 1 / 2) ^ 2 / 4 =
              1 / 64 by norm_num]
          have hm0 : remOFin2.merit 1 (1 / 2) (zSeq 0) = 33 / 32 := by
            rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, NoisyOracle.barrierCon_def]
            dsimp only [zSeq]; rw [primalX_mkPrimal, primalS_mkPrimal,
              show remOFin2.cI (xSeq 0) + onesVec 2 = WithLp.toLp 2 ![1, 0] by
                ext i; fin_cases i <;> simp [remOFin2, hx0, onesVec_apply], rem_norm_fin2_left]
            simp [remOFin2, remPFin2, hx0, onesVec_apply]; norm_num
          have hmod0 : modelRed (remOFin2.barrierGrad 1 (zSeq 0)) (remOFin2.barrierCon (zSeq 0))
              (remOFin2.barrierJac (zSeq 0)) (dSeq 0) (1 / 2) = 5 / 8 := by
            rw [modelRed_def, hgrad_noisy 0, hcon_noisy 0, hjac_noisy 0]
            simp only [↓reduceIte, dSeq, combinedGrad_def, combinedJac_toEuclideanLin,
              primalX_mkPrimal, primalS_mkPrimal, map_zero, hones_lin]
            rw [show c0 = WithLp.toLp 2 ![1, 0] from rfl, rem_norm_fin2_left]
            simp [mkPrimal_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
          rw [show alphaMaxSeq 0 = 1 / 2 from rfl, hz_step, hm0, hmod0,
            show ε.epsF = 1 from rfl, show ε.epsC = 1 from rfl]; linarith only [hm1]
        · have hz_step : zSeq k + alphaMaxSeq k • unscaleDir (primalS (zSeq k)) (dSeq k) =
              mkPrimal (xSeq (k + 1)) (onesVec 2) := by
            rw [primal_ext_iff]; simp only [zSeq, alphaMaxSeq, hk, ↓reduceIte, one_smul,
              primalX_add, primalX_unscaleDir, primalX_mkPrimal, primalS_add, primalS_unscaleDir,
              primalS_mkPrimal, hones_lin, dSeq]
            exact ⟨by ext i; fin_cases i <;> simp [xSeq, pow_succ]; ring, by simp⟩
          have hm1 := rem_merit_eval (xSeq (k + 1)) (hx_ne0 (k + 1) (Nat.succ_ne_zero k))
          have hm0 : remOFin2.merit 1 (1 / 2) (zSeq k) =
              (1 / 2 : ℝ) * ((xSeq k 0 - 1 / 2) ^ 2 / 4) := rem_merit_eval (xSeq k) (hx_ne0 k hk)
          have hmod : modelRed (remOFin2.barrierGrad 1 (zSeq k)) (remOFin2.barrierCon (zSeq k))
              (remOFin2.barrierJac (zSeq k)) (dSeq k) (1 / 2) =
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
            rw [modelRed_def, hgrad_noisy k, hcon_noisy k, hjac_noisy k]; dsimp only [dSeq]
            simp only [hk, ↓reduceIte]
            rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, map_zero,
              LinearMap.zero_apply, hones_lin, zero_add, add_zero, norm_zero, sub_zero,
              add_zero, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, mul_zero, add_zero]
            ring
          have hpow : ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring
          rw [hz_step, hm1, hm0, hmod, show alphaMaxSeq k = 1 from by simp [alphaMaxSeq, hk],
            show ε.epsF = 1 from rfl, show ε.epsC = 1 from rfl]
          simp only [xSeq, Matrix.cons_val_zero]
          have hsq1 : (1 / 2 - (1 / 2 : ℝ) ^ (k + 1 + 1) - 1 / 2) ^ 2 =
              (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [show 1 / 2 - (1 / 2 : ℝ) ^ (k + 1 + 1) - 1 / 2 = -((1 / 2 : ℝ) ^ (k + 2)) by ring,
              neg_sq, hpow]
          rw [hsq1, show (1 / 2 - (1 / 2 : ℝ) ^ (k + 1) - 1 / 2) ^ 2 =
              ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 by ring, hpow]
          nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]
      x_next := fun k ↦ by
        simp only [zSeq, primalX_mkPrimal]; by_cases hk : k = 0
        · subst hk; ext i; fin_cases i <;> simp [xSeq, alphaMaxSeq, dSeq]; norm_num
        · ext i; fin_cases i <;> simp [xSeq, alphaMaxSeq, dSeq, hk, pow_succ]; ring
      s_next := fun k ↦ by
        simp only [zSeq, primalS_mkPrimal]; ext i; rw [slackReset_apply, primalX_mkPrimal]
        have hci : -remOFin2.cI (xSeq (k + 1)) i = 1 := by
          simp only [remOFin2, hx_ne0 (k + 1) (Nat.succ_ne_zero k), ↓reduceIte, remPFin2]
          fin_cases i <;> norm_num
        rw [hci, hones_lin]; by_cases hk : k = 0
        · fin_cases i <;> simp [hk, alphaMaxSeq, dSeq, c0, onesVec_apply]
        · fin_cases i <;> simp [hk, alphaMaxSeq, dSeq, onesVec_apply]
      normal_step_true := fun k ↦ (isNormalTRStep_zero_iff
        AlgoParams.standard_inRange.omega_pos).mpr (by rw [hcon_true k, map_zero])
      newton_step_true := fun k ↦ by
        rw [hjac_true k, hgrad_true k]; exact rem_newton_zero_step ((1 / 2 : ℝ) ^ (k + 2))
      u_bar_eq := fun _ ↦ by rw [tangStep_def, sub_zero]
      tau_bar_step := fun k ↦ by
        rw [hgrad_true k, hcon_true k, hjac_true k,
          show (if k = 0 then p.tauNegOne else (1 : ℝ)) = 1 by split_ifs <;> rfl,
          show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl]
        exact (rem_tauStep_top_eq (rem_denom_nonpos ((1 / 2 : ℝ) ^ (k + 2)))).symm }
  have hec1 : epskc remPFin2 remOFin2 zSeq 1 = 0 := by simp [epskc_def,
    NlpProblem.trueBarrierCon_def, NoisyOracle.barrierCon_def, zSeq, hx_ne0 1 one_ne_zero, remOFin2]
  have heg1 : epskg remPFin2 remOFin2 1 zSeq 1 = 0 := by simp [epskg_def,
    NlpProblem.trueBarrierGrad_def, NoisyOracle.barrierGrad_def, zSeq, hx_ne0 1 one_ne_zero,
    remOFin2]
  have heJ1 : epskJ remPFin2 remOFin2 zSeq 1 = 0 := by simp [epskJ_def,
    NlpProblem.trueBarrierJac_def, NoisyOracle.barrierJac_def, zSeq, remOFin2, remPFin2_trueJacI]
  refine ⟨remPFin2, remOFin2, ε, p, 1, onesVec 2, X, zSeq, vSeq, (fun _ ↦ 1), dSeq, ySeq,
    (fun _ ↦ 1 / 2), alphaMaxSeq, alphaMaxSeq, (fun _ ↦ 0), dBarSeq, dBarSeq,
    (fun _ ↦ onesVec 2), (fun _ ↦ 1), hErr, hBnd, hS, hrun, by simp [epskf_def,
      NlpProblem.trueBarrierObj_def, NoisyOracle.barrierObj_def, zSeq, remOFin2], hec1, heg1, heJ1,
    ekmOne_eq_zero_of_errors_zero hec1 heg1 heJ1, by simp [epsktau_def]; norm_num, ?_⟩
  rw [ekmTwo_eq_expanded, show epskd dSeq dBarSeq 1 = 0 by simp [epskd_def, dSeq, dBarSeq]]
  simp only [inner_zero_right, map_zero, add_zero, mul_zero, zero_sub, hgrad_true 1]
  simp [dBarSeq, epsktau_def, combinedGrad_def, mkPrimal_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num


end ModelReductionWitnessSection

end

end Papers.arxiv_2502_11302
