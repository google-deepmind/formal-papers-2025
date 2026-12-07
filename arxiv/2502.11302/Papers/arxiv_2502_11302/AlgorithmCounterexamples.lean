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

public import Papers.arxiv_2502_11302.Algorithm

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Trial-Segment Domain and Barrier Multiplier Counterexamples (`arXiv:2502.11302v1`)

Compiling counterexamples for `README.md#formalization-notes` items on trial-segment exit from an
open convex domain
`X` along an `IsAlgoRun` and `IsBarrierKKT` holding at the noiseless multiplier `ȳ_{k+1}` while
failing at the noisy multiplier `y_{k+1}`, plus a coordinatewise benchmark for `-η_s ≤ α * d_k^s i`.

## Main declarations

- `erratum4_trial_segment_domain_counterexample`
- `componentwise_slack_step_bound_benchmark`
- `erratum5a_noisy_multiplier_kkt_counterexample`

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`):
  - Trial-segment domain containment (`body.tex:55, 765`).
  - Noiseless vs noisy multiplier in `Lemma 4.10` (`body.tex:667`).

## Formalization notes

Provides compiling counterexamples referenced in `README.md#formalization-notes`, together with a
coordinatewise slack-step benchmark.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### Shared `Fin 1` Helpers -/

section Helpers

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs])

private lemma fin1_toLp_abs (a : ℝ) : ‖WithLp.toLp 2 ![a]‖ = |a| := by
  simpa using norm_fin1_eq_abs (WithLp.toLp 2 ![a])

private lemma fin1_ball_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |x 0| < 1 := by
  simp [Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs]

private lemma one_eq_hessianBlock :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      hessianBlock (1 : Matrix (Fin 1) (Fin 1) ℝ) (diagMat (onesVec 1)) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [hessianBlock_def, diagMat_def, onesVec_def]

private lemma one_toEuclideanLin_id (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ v.ofLp = v.ofLp
  exact Matrix.one_mulVec v.ofLp

private lemma err_assumptionBounded_one (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (μ : ℝ)
    (zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hs : ∀ k i, 0 < primalS (zSeq k) i) :
    AssumptionBounded P O μ zSeq vSeq vBarSeq
      (fun _ ↦ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
  have hspd : ∀ q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), q ≠ 0 →
      0 < ⟪q, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin q⟫_ℝ :=
    fun q hq ↦ by rw [one_toEuclideanLin_id, real_inner_self_eq_norm_sq]; positivity
  { block_form := fun _ ↦ ⟨1, onesVec 1, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply],
      one_eq_hessianBlock⟩
    unique_sol_noisy := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
      (by rw [NoisyOracle.barrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hs k))
      (fun q _ ↦ hspd q)).2 _ _
    unique_sol_true := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
      (by rw [NlpProblem.trueBarrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hs k))
      (fun q _ ↦ hspd q)).2 _ _
    posDef_null := ⟨1, zero_lt_one, fun _ q _ ↦ by
      rw [one_toEuclideanLin_id, real_inner_self_eq_norm_sq, one_mul]⟩
    bdd_norm := ⟨‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)‖ + 1, by positivity,
      fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }

private lemma err_tauStep_eq_one_of_denom_nonpos {g v u d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    {c : EuclideanSpace ℝ (Fin 1)} {J : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {W : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hdenom : ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪u, W.toEuclideanLin u⟫_ℝ ≤ 0) :
    tauStep (1 / 2) (1 / 2) 1 g c J W v u d = 1 := by
  have htrial : tauTrialVal (1 / 2) g c J W v u d = ⊤ := by
    rw [tauTrialVal_def]; dsimp only; split_ifs; rfl
  rw [tauStep_def, htrial]; simp only [le_top, ↓reduceIte]

private lemma err_isNormalTRStep_zero_of_con_zero {J : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {c : EuclideanSpace ℝ (Fin 1)} (hc : c = 0) :
    IsNormalTRStep J c AlgoParams.standard.omega 0 := by
  rw [hc]; exact (isNormalTRStep_zero_iff AlgoParams.standard_inRange.omega_pos).mpr (by simp)

end Helpers

/-! ### Formalization Note 5: Trial-Segment Domain Failure & Componentwise `α d_k^s ≥ -η_s` -/

section Erratum4

private def err4P : NlpProblem 1 1 where
  fBar0 x := if ‖x‖ < 1 then (x 0 - 1 / 2) ^ 2 / 2 else 1000
  cBarI _ := WithLp.toLp 2 ![-1]

private def err4O : NoisyOracle 1 1 where
  f0 := err4P.fBar0
  g0 x := if x 0 < 0 then WithLp.toLp 2 ![-3 / 2] else WithLp.toLp 2 ![3 / 4]
  cI _ := WithLp.toLp 2 ![-1]
  JI _ := 0

private lemma err4P_fBar0_lt {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1) :
    err4P.fBar0 x = (x 0 - 1 / 2) ^ 2 / 2 := by simp only [err4P, hx, ↓reduceIte]

private lemma err4P_fBar0_not_lt {x : EuclideanSpace ℝ (Fin 1)} (hx : ¬ ‖x‖ < 1) :
    err4P.fBar0 x = 1000 := by simp only [err4P, hx, ↓reduceIte]

private lemma err4_trueGrad0_eq {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    err4P.trueGrad0 x = WithLp.toLp 2 ![x 0 - 1 / 2] := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 / 2) p0 x :=
    p0.hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hf := (hlin.mul hlin).const_smul (1 / 2 : ℝ)
  have hfn : (1 / 2 : ℝ) • ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 / 2) *
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 / 2)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 1 / 2) ^ 2 / 2 := by
    ext y; simp [smul_eq_mul]; ring
  have hd_eq : (1 / 2 : ℝ) • ((x 0 - 1 / 2) • p0 + (x 0 - 1 / 2) • p0) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![x 0 - 1 / 2]) := by
    ext h; simp [p0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]; ring
  have heq : err4P.fBar0 =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 1 / 2) ^ 2 / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact err4P_fBar0_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  rw [hfn, hd_eq] at hf; rw [NlpProblem.trueGrad0_def]
  simpa using (hf.congr_of_eventuallyEq heq).hasGradientAt.gradient

private lemma err4_trueJacI_eq (x : EuclideanSpace ℝ (Fin 1)) : err4P.trueJacI x = 0 := by
  have hc : HasFDerivAt err4P.cBarI
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) x := hasFDerivAt_const _ x
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]; simp

private lemma err4_newton_sol (gx dx : ℝ) (hdx : dx = -gx) :
    IsPerturbedNewtonSol (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (combinedJac 0 (onesVec 1)) (combinedGrad (WithLp.toLp 2 ![gx]) 1) 0
      (mkPrimal (WithLp.toLp 2 ![dx]) 0) (onesVec 1) := by
  rw [isPerturbedNewtonSol_def, one_toEuclideanLin_id]
  refine ⟨?_, by rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal]; simp⟩
  rw [transpose_combinedJac_toEuclideanLin, combinedGrad_def, ← mkPrimal_add, ← mkPrimal_neg,
    primal_ext_iff]
  exact ⟨by ext i; fin_cases i; simp [hdx], by ext i; fin_cases i; simp [onesVec_apply]⟩

private lemma err4_tauStep_eq (gx dx : ℝ) (hdx : dx = -gx) :
    tauStep (1 / 2) (1 / 2) 1 (combinedGrad (WithLp.toLp 2 ![gx]) 1) 0
      (combinedJac 0 (onesVec 1)) (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0
      (mkPrimal (WithLp.toLp 2 ![dx]) 0) (mkPrimal (WithLp.toLp 2 ![dx]) 0) = 1 := by
  let g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := combinedGrad (WithLp.toLp 2 ![gx]) 1
  let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := mkPrimal (WithLp.toLp 2 ![dx]) 0
  have hinner_g : ⟪g, d⟫_ℝ = -dx ^ 2 := by
    simp only [g, d, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hdx, sq]
  have hinner_W :
      ⟪d, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin d⟫_ℝ = dx ^ 2 := by
    rw [one_toEuclideanLin_id, real_inner_self_eq_norm_sq, norm_mkPrimal_zero_right,
      fin1_toLp_abs, sq_abs]
  exact err_tauStep_eq_one_of_denom_nonpos (by rw [hinner_g, hinner_W]; nlinarith [sq_nonneg dx])

/-- Counterexample for Formalization Note 5a: constructs an explicit `NlpProblem`, `NoisyOracle`,
`NoiseBounds`, `AlgoParams`, `μ = 1`, open convex domain `X = Metric.ball 0 1`, and a genuine
infinite non-terminating sequence satisfying `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, and `IsAlgoRun`, yet `TrialSegInDomain X zSeq dSeq alphaMaxSeq` fails and
the quadratic merit-decrease inequality of `Lemma 4.14` is violated on
`Set.Ioc 0 (alphaMaxSeq 0)`. -/
theorem erratum4_trial_segment_domain_counterexample :
    ∃ (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 1)) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (WSeq : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
      (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (yBarSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauBarSeq : ℕ → ℝ) (Lg LJ : ℝ),
      X = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      0 < Lg ∧ (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      0 < LJ ∧ (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) ∧
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      ¬ TrialSegInDomain X zSeq dSeq alphaMaxSeq ∧
      let xiTwo := max ((1 / 2) * (tauSeq 0 * Lg + LJ)) (tauSeq 0 * μ / (1 - p.etaS))
      ∃ α ∈ Set.Ioc 0 (alphaMaxSeq 0),
        (∀ i, -p.etaS ≤ α * primalS (dSeq 0) i) ∧
        P.trueMerit μ (tauSeq 0)
            (zSeq 0 + α • unscaleDir (primalS (zSeq 0)) (dSeq 0)) -
          P.trueMerit μ (tauSeq 0) (zSeq 0) >
          -α * modelRed (P.trueBarrierGrad μ (zSeq 0)) (P.trueBarrierCon (zSeq 0))
              (P.trueBarrierJac (zSeq 0)) (dSeq 0) (tauSeq 0) +
            xiTwo * α ^ 2 * ‖dSeq 0‖ ^ 2 := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let ε : NoiseBounds := ⟨1, 2, 1, 1⟩
  let p : AlgoParams := AlgoParams.standard
  let xEven : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  let xOdd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if Even k then xEven else xOdd
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun k ↦ mkPrimal (xSeq k) (onesVec 1)
  let dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun k ↦ mkPrimal (WithLp.toLp 2 ![if Even k then 3 / 2 else -3 / 4]) 0
  let alphaSeq : ℕ → ℝ := fun k ↦ if Even k then 1 / 2 else 1
  let uBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun k ↦ mkPrimal (WithLp.toLp 2 ![if Even k then 1 else 1 / 4]) 0
  have hxSeq_mem : ∀ k, xSeq k ∈ X := fun k ↦ by
    rw [fin1_ball_iff]; by_cases hk : Even k <;> simp [xSeq, xEven, xOdd, hk] <;> norm_num
  have hLipG : ∀ x ∈ X, ∀ y ∈ X, ‖err4P.trueGrad0 x - err4P.trueGrad0 y‖ ≤ 1 * ‖x - y‖ :=
    fun x hx y hy ↦ by
      rw [err4_trueGrad0_eq hx, err4_trueGrad0_eq hy, one_mul, norm_fin1_eq_abs, norm_fin1_eq_abs]
      simp
  have hLipJ : ∀ x ∈ X, ∀ y ∈ X, ‖err4P.trueJacI x - err4P.trueJacI y‖ ≤ 1 * ‖x - y‖ :=
    fun x _ y _ ↦ by
      rw [err4_trueJacI_eq x, err4_trueJacI_eq y, sub_self, norm_zero, one_mul]; positivity
  have hErr : AssumptionErr0 err4P err4O ε X (fun k ↦ primalX (zSeq k)) :=
    { iter_mem := fun k ↦ by simp only [zSeq, primalX_mkPrimal]; exact hxSeq_mem k
      isOpen_X := Metric.isOpen_ball
      convex_X := convex_ball 0 1
      contDiff_fBar0 := by
        have hp : ContDiff ℝ 1 (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
          ContinuousLinearMap.contDiff _
        exact (((hp.sub contDiff_const).pow 2).div_const 2).contDiffOn.congr fun x hx ↦
          err4P_fBar0_lt (by simpa [X, Metric.mem_ball, dist_zero_right] using hx)
      contDiff_cBarI := contDiffOn_const
      bddBelow_fBar0 := ⟨0, fun x hx ↦ by
        rw [err4P_fBar0_lt (by simpa [X, Metric.mem_ball, dist_zero_right] using hx)]; positivity⟩
      bdd_cBarI := ⟨1, zero_lt_one, fun _ _ ↦ by simp [err4P, fin1_toLp_abs]⟩
      bdd_trueGrad0 := ⟨2, by norm_num, fun x hx ↦ by
        rw [err4_trueGrad0_eq hx, fin1_toLp_abs]
        have hx_lt := abs_lt.mp ((fin1_ball_iff x).mp hx); rw [abs_le]; constructor <;> linarith⟩
      bdd_trueJacI := ⟨1, zero_lt_one, fun x _ ↦ by rw [err4_trueJacI_eq x, norm_zero]; simp⟩
      lipschitz_trueGrad0 := ⟨1, zero_lt_one, hLipG⟩
      lipschitz_trueJacI := ⟨1, zero_lt_one, hLipJ⟩
      pos_noise := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      err_f0 := fun _ _ ↦ by simp [err4O]; norm_num [ε]
      err_g0 := fun x hx ↦ by
        rw [err4_trueGrad0_eq hx, norm_fin1_eq_abs]
        have hx_lt := abs_lt.mp ((fin1_ball_iff x).mp hx)
        dsimp only [err4O]; split_ifs <;> simp only [PiLp.sub_apply, Matrix.cons_val_zero] <;>
          rw [abs_le] <;> constructor <;> linarith
      err_cI := fun _ _ ↦ by simp [err4P, err4O]; norm_num [ε]
      err_JI := fun x _ ↦ by rw [err4_trueJacI_eq x]; simp [err4O]; norm_num [ε] }
  have hBnd := err_assumptionBounded_one err4P err4O 1 zSeq (fun _ ↦ 0) (fun _ ↦ 0)
    fun _ _ ↦ by simp [zSeq, onesVec_apply]
  have hS : AssumptionSBounded zSeq := ⟨1, zero_lt_one, fun k ↦ by
    rw [show primalS (zSeq k) = onesVec 1 from primalS_mkPrimal _ _, norm_onesVec]; norm_num⟩
  have hcon_noisy : ∀ k, err4O.barrierCon (zSeq k) = 0 := fun k ↦ by
    rw [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err4O, onesVec_apply]
  have hcon_true : ∀ k, err4P.trueBarrierCon (zSeq k) = 0 := fun k ↦ by
    rw [NlpProblem.trueBarrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err4P, onesVec_apply]
  have hgrad_noisy : ∀ k, err4O.barrierGrad 1 (zSeq k) =
      combinedGrad (WithLp.toLp 2 ![if Even k then -3 / 2 else 3 / 4]) 1 := fun k ↦ by
    rw [NoisyOracle.barrierGrad_def, primalX_mkPrimal]
    by_cases hk : Even k <;> simp [xSeq, xEven, xOdd, err4O, hk] <;> norm_num
  have hgrad_true : ∀ k, err4P.trueBarrierGrad 1 (zSeq k) =
      combinedGrad (WithLp.toLp 2 ![if Even k then -1 else -1 / 4]) 1 := fun k ↦ by
    rw [NlpProblem.trueBarrierGrad_def, primalX_mkPrimal, err4_trueGrad0_eq (hxSeq_mem k)]
    by_cases hk : Even k <;> simp [xSeq, xEven, xOdd, hk] <;> norm_num
  have hjac_noisy : ∀ k, err4O.barrierJac (zSeq k) = combinedJac 0 (onesVec 1) := fun k ↦ by
    rw [NoisyOracle.barrierJac_def, primalX_mkPrimal, primalS_mkPrimal]; rfl
  have hjac_true : ∀ k, err4P.trueBarrierJac (zSeq k) = combinedJac 0 (onesVec 1) := fun k ↦ by
    rw [NlpProblem.trueBarrierJac_def, primalX_mkPrimal, primalS_mkPrimal, err4_trueJacI_eq]
  have hmerit_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      err4O.merit 1 1 (mkPrimal x (onesVec 1)) = err4P.fBar0 x := fun x ↦ by
    rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, NoisyOracle.barrierCon_def,
      primalX_mkPrimal, primalS_mkPrimal, show err4O.cI x + onesVec 1 = 0 from by
        ext i; fin_cases i; simp [err4O, onesVec_apply], norm_zero, add_zero]
    simp [err4O, onesVec_apply]
  have htrueMerit_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      err4P.trueMerit 1 1 (mkPrimal x (onesVec 1)) = err4P.fBar0 x := fun x ↦ by
    rw [NlpProblem.trueMerit_def, NlpProblem.trueBarrierObj_def, NlpProblem.trueBarrierCon_def,
      primalX_mkPrimal, primalS_mkPrimal, show err4P.cBarI x + onesVec 1 = 0 from by
        ext i; fin_cases i; simp [err4P, onesVec_apply], norm_zero, add_zero]
    simp [err4P, onesVec_apply]
  have hunscale : ∀ k, unscaleDir (primalS (zSeq k)) (dSeq k) = dSeq k := fun k ↦ by
    rw [primal_ext_iff, primalX_unscaleDir, primalS_unscaleDir]
    exact ⟨rfl, by ext i; rw [diagMat_toEuclideanLin_apply]; simp [dSeq]⟩
  have hz_step : ∀ k (α : ℝ), zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k) =
      mkPrimal (xSeq k + α • primalX (dSeq k)) (onesVec 1) := fun k α ↦ by
    rw [hunscale k, primal_ext_iff]; simp [zSeq, dSeq]
  have hmodel_noisy : ∀ k,
      modelRed (err4O.barrierGrad 1 (zSeq k)) (err4O.barrierCon (zSeq k))
        (err4O.barrierJac (zSeq k)) (dSeq k) 1 = if Even k then 9 / 4 else 9 / 16 := fun k ↦ by
    rw [modelRed_def, hcon_noisy k, hjac_noisy k, hgrad_noisy k, combinedJac_toEuclideanLin,
      primalX_mkPrimal, primalS_mkPrimal]
    simp only [dSeq, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
      map_zero, LinearMap.zero_apply, norm_zero, sub_zero]
    by_cases hk : Even k <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hk] <;>
      norm_num
  have hf_even : err4P.fBar0 xEven = 1 / 2 := by
    rw [err4P_fBar0_lt (by rw [norm_fin1_eq_abs]; simp [xEven]; norm_num)]; simp [xEven]; norm_num
  have hf_odd : err4P.fBar0 xOdd = 1 / 32 := by
    rw [err4P_fBar0_lt (by rw [norm_fin1_eq_abs]; simp [xOdd]; norm_num)]; simp [xOdd]; norm_num
  have hrun : IsAlgoRun err4P err4O ε p 1 (onesVec 1) zSeq (fun _ ↦ 0) (fun _ ↦ 1) dSeq
      (fun _ ↦ onesVec 1) (fun _ ↦ 1) (fun _ ↦ 1) alphaSeq (fun _ ↦ 0) uBarSeq uBarSeq
      (fun _ ↦ onesVec 1) (fun _ ↦ 1) :=
    { params_inRange := AlgoParams.standard_inRange
      noise_pos := hErr.pos_noise
      mu_pos := zero_lt_one
      init_s_pos := fun _ ↦ by simp [zSeq, onesVec_apply]
      init_c_nonneg := fun i ↦ by rw [hcon_noisy 0]; simp
      init_y := rfl
      no_tm1 := fun k ⟨_, hnot⟩ ↦ hnot fun i ↦ by fin_cases i; simp [err4O]
      normal_step := fun k ↦ err_isNormalTRStep_zero_of_con_zero (hcon_noisy k)
      newton_step := fun k ↦ by
        rw [hjac_noisy k, hgrad_noisy k]
        refine err4_newton_sol _ _ ?_; by_cases hk : Even k <;> simp [hk] <;> norm_num
      no_tm2 := fun k ⟨_, hzero⟩ ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ primalX v 0) hzero
        rw [primalX_add, primalX_zero, hgrad_noisy k, primalX_combinedGrad, hjac_noisy k,
          transpose_combinedJac_toEuclideanLin, primalX_mkPrimal] at h0
        by_cases hk : Even k <;> simp [hk] at h0
      tau_step := fun k ↦ by
        rw [hgrad_noisy k, hcon_noisy k, hjac_noisy k,
          show (if k = 0 then p.tauNegOne else (1 : ℝ)) = 1 by split_ifs <;> rfl,
          show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl, tangStep_def, sub_zero]
        refine (err4_tauStep_eq _ _ ?_).symm; by_cases hk : Even k <;> simp [hk] <;> norm_num
      alpha_max_spec := fun k ↦ by
        rw [isFracToBoundary_iff AlgoParams.standard_inRange.etaS_pos
          (fun _ ↦ by simp [zSeq, onesVec_apply]) (primalS (dSeq k)),
          fracToBoundaryBound_def, primalS_mkPrimal, Finset.univ_unique, Finset.fold_singleton]
        simp
      alpha_step := fun k ↦ by
        have hηφ : p.etaPhi = 1 / 2 := rfl
        have hζ : p.zeta = 1 / 10 := rfl
        by_cases hk : Even k
        · refine ⟨1, by simp [alphaSeq, hk], ?_, fun j' hj' ↦ ?_⟩
          · rw [satisfiesArmijo_def, hz_step k, hmerit_eval, hmerit_eval, hmodel_noisy k, hηφ, hζ]
            simp only [alphaSeq, xSeq, hk, ↓reduceIte]
            have hx_eq : xEven + (1 / 2 : ℝ) • primalX (dSeq k) = xOdd := by
              ext i; fin_cases i; simp [xEven, xOdd, dSeq, hk]; norm_num
            rw [hx_eq, hf_odd, hf_even]; simp [ε]; norm_num
          · obtain rfl : j' = 0 := Nat.lt_one_iff.mp hj'
            rw [satisfiesArmijo_def, hz_step k, hmerit_eval, hmerit_eval, hmodel_noisy k, hηφ, hζ]
            simp only [xSeq, hk, ↓reduceIte]
            have hx_eq : xEven + ((1 / 2 : ℝ) ^ 0 * 1) • primalX (dSeq k) =
                WithLp.toLp 2 ![1] := by
              ext i; fin_cases i; simp [xEven, dSeq, hk]; norm_num
            rw [hx_eq, err4P_fBar0_not_lt (by rw [fin1_toLp_abs]; norm_num), hf_even]
            simp [ε]; norm_num
        · refine ⟨0, by simp [alphaSeq, hk], ?_, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩
          rw [satisfiesArmijo_def, hz_step k, hmerit_eval, hmerit_eval, hmodel_noisy k, hηφ, hζ]
          simp only [alphaSeq, xSeq, hk, ↓reduceIte]
          have hx_eq : xOdd + (1 : ℝ) • primalX (dSeq k) = xEven := by
            ext i; fin_cases i; simp [xEven, xOdd, dSeq, hk]; norm_num
          rw [hx_eq, hf_even, hf_odd]; simp [ε]; norm_num
      x_next := fun k ↦ by
        simp only [zSeq, primalX_mkPrimal]; ext i; fin_cases i
        by_cases hk : Even k <;>
          simp [xSeq, xEven, xOdd, alphaSeq, dSeq, hk, Nat.even_add_one] <;> norm_num
      s_next := fun k ↦ by
        simp only [zSeq, primalS_mkPrimal]; ext i; fin_cases i
        rw [slackReset_apply]; simp [onesVec_apply, err4O, dSeq]
      normal_step_true := fun k ↦ err_isNormalTRStep_zero_of_con_zero (hcon_true k)
      newton_step_true := fun k ↦ by
        rw [hjac_true k, hgrad_true k]
        refine err4_newton_sol _ _ ?_; by_cases hk : Even k <;> simp [hk]; norm_num
      u_bar_eq := fun _ ↦ by rw [tangStep_def, sub_zero]
      tau_bar_step := fun k ↦ by
        rw [hgrad_true k, hcon_true k, hjac_true k,
          show (if k = 0 then p.tauNegOne else (1 : ℝ)) = 1 by split_ifs <;> rfl,
          show p.sigma = 1 / 2 from rfl, show p.deltaTau = 1 / 2 from rfl]
        refine (err4_tauStep_eq _ _ ?_).symm; by_cases hk : Even k <;> simp [hk]; norm_num }
  refine ⟨err4P, err4O, ε, p, 1, onesVec 1, X, zSeq, (fun _ ↦ 0), (fun _ ↦ 1), dSeq,
    (fun _ ↦ onesVec 1), (fun _ ↦ 1), (fun _ ↦ 1), alphaSeq, (fun _ ↦ 0), uBarSeq, uBarSeq,
    (fun _ ↦ onesVec 1), (fun _ ↦ 1), 1, 1, rfl, hErr, zero_lt_one, hLipG, zero_lt_one, hLipJ,
    hBnd, hS, hrun, ?_, ?_⟩
  · intro hseg
    have hmem := hseg 0 1 ⟨zero_le_one, le_rfl⟩
    rw [fin1_ball_iff] at hmem; simp [zSeq, xSeq, xEven, dSeq] at hmem; norm_num at hmem
  · dsimp only
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩,
      fun i ↦ by fin_cases i; rw [show p.etaS = 1 / 2 from rfl]; simp [dSeq], ?_⟩
    have hmerit_out :
        err4P.trueMerit 1 1 (zSeq 0 + (1 : ℝ) • unscaleDir (primalS (zSeq 0)) (dSeq 0)) = 1000 := by
      rw [hz_step 0 1, htrueMerit_eval,
        show xSeq 0 + (1 : ℝ) • primalX (dSeq 0) = WithLp.toLp 2 ![1] from by
          ext i; fin_cases i; simp [xSeq, xEven, dSeq]; norm_num,
        err4P_fBar0_not_lt (by rw [fin1_toLp_abs]; norm_num)]
    have hmerit_in : err4P.trueMerit 1 1 (zSeq 0) = 1 / 2 := by
      rw [show zSeq 0 = mkPrimal xEven (onesVec 1) from rfl, htrueMerit_eval, hf_even]
    have hmodel_true0 :
        modelRed (err4P.trueBarrierGrad 1 (zSeq 0)) (err4P.trueBarrierCon (zSeq 0))
          (err4P.trueBarrierJac (zSeq 0)) (dSeq 0) 1 = 3 / 2 := by
      rw [modelRed_def, hcon_true 0, hjac_true 0, hgrad_true 0, combinedJac_toEuclideanLin,
        primalX_mkPrimal, primalS_mkPrimal]
      simp only [dSeq, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
        map_zero, LinearMap.zero_apply, norm_zero, sub_zero]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hd0_sq : ‖dSeq 0‖ ^ 2 = 9 / 4 := by
      simp only [dSeq, norm_mkPrimal_zero_right, fin1_toLp_abs, sq_abs]; norm_num
    have hxi : max ((1 / 2 : ℝ) * (1 * 1 + 1)) (1 * 1 / (1 - p.etaS)) = 2 := by
      rw [show p.etaS = 1 / 2 from rfl]; norm_num
    rw [hmerit_out, hmerit_in, hmodel_true0, hd0_sq, hxi]; norm_num

/-- Coordinatewise slack-step benchmark: for `ds = [1, -2]`, `α = 1`, and `η_s = 1 / 2`, the
inequality `-η_s ≤ α * ds i` holds at coordinate `0` while failing at coordinate `1`. -/
theorem componentwise_slack_step_bound_benchmark :
    let ds : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let α : ℝ := 1
    let ηs : ℝ := 1 / 2
    ¬ (∀ i, -ηs ≤ α * ds i) ∧ ∃ i, -ηs ≤ α * ds i := by
  intro ds α ηs
  refine ⟨fun h ↦ ?_, ⟨0, by simp [ds, α, ηs]; norm_num⟩⟩
  have h1 := h 1; simp [ds, α, ηs] at h1; norm_num at h1

end Erratum4

/-! ### Noiseless vs Noisy Multiplier in Barrier KKT Stationarity -/

section Erratum5a

private def err5P : NlpProblem 1 1 where
  fBar0 x := -x 0
  cBarI x := WithLp.toLp 2 ![x 0 - 1]

private def err5O : NoisyOracle 1 1 where
  f0 := err5P.fBar0
  g0 _ := WithLp.toLp 2 ![-3 / 2]
  cI := err5P.cBarI
  JI _ := 1

private lemma err5_trueGrad0_eq (x : EuclideanSpace ℝ (Fin 1)) :
    err5P.trueGrad0 x = WithLp.toLp 2 ![-1] := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : HasFDerivAt err5P.fBar0 (-p0) x := p0.hasFDerivAt.neg
  have hd_eq : -p0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![-1]) := by
    ext h; simp [p0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  rw [hd_eq] at hf; rw [NlpProblem.trueGrad0_def]; simpa using hf.hasGradientAt.gradient

private lemma err5_trueJacI_eq (x : EuclideanSpace ℝ (Fin 1)) : err5P.trueJacI x = 1 := by
  have hc_eq : err5P.cBarI = fun y ↦ y + WithLp.toLp 2 ![-1] := by
    ext y i; fin_cases i; simp [err5P]; ring
  have hc : HasFDerivAt err5P.cBarI (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    rw [hc_eq]; exact (ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const (WithLp.toLp 2 ![-1])
  ext i j; fin_cases i; fin_cases j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]; simp

/-- Constructs `P, O, ε, p, μ` and an iteration `k = 0` satisfying `AssumptionErr0`,
`AssumptionBounded`, `∀ i, 0 < s0 i`, `W0 = 1`, `v̄_0 = 0`, `ū_0 = 0`, `d̄_0 = 0`, `0 < τ̄_0`,
`Δm̄_0(d̄_0, τ̄_0) = 0`, and `¬ P.IsStrictInfeasStationary x0`, where `(x0, s0, yBar1)` satisfies
`P.IsBarrierKKT` yet the noisy multiplier `y1` fails `P.IsBarrierKKT`. -/
theorem erratum5a_noisy_multiplier_kkt_counterexample :
    ∃ (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (X : Set (EuclideanSpace ℝ (Fin 1))) (x0 : EuclideanSpace ℝ (Fin 1))
      (s0 y1 yBar1 : EuclideanSpace ℝ (Fin 1))
      (W0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (v0 d0 vBar0 uBar0 dBar0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (tauBar0 : ℝ),
      p.InRange ∧ ε.IsPos ∧ 0 < μ ∧
      AssumptionErr0 P O ε X (fun _ ↦ x0) ∧
      AssumptionBounded P O μ (fun _ ↦ mkPrimal x0 s0) (fun _ ↦ v0) (fun _ ↦ vBar0)
        (fun _ ↦ W0) ∧
      (∀ i, 0 < s0 i) ∧ W0 = 1 ∧
      IsNormalTRStep (O.barrierJac (mkPrimal x0 s0)) (O.barrierCon (mkPrimal x0 s0)) p.omega v0 ∧
      IsPerturbedNewtonSol W0 (O.barrierJac (mkPrimal x0 s0)) (O.barrierGrad μ (mkPrimal x0 s0))
        v0 d0 y1 ∧
      IsNormalTRStep (P.trueBarrierJac (mkPrimal x0 s0)) (P.trueBarrierCon (mkPrimal x0 s0))
        p.omega vBar0 ∧
      IsPerturbedNewtonSol W0 (P.trueBarrierJac (mkPrimal x0 s0))
        (P.trueBarrierGrad μ (mkPrimal x0 s0)) vBar0 dBar0 yBar1 ∧
      uBar0 = tangStep dBar0 vBar0 ∧
      tauBar0 = tauStep p.sigma p.deltaTau p.tauNegOne (P.trueBarrierGrad μ (mkPrimal x0 s0))
        (P.trueBarrierCon (mkPrimal x0 s0)) (P.trueBarrierJac (mkPrimal x0 s0))
        W0 vBar0 uBar0 dBar0 ∧
      vBar0 = 0 ∧ uBar0 = 0 ∧ dBar0 = 0 ∧ 0 < tauBar0 ∧
      modelRed (P.trueBarrierGrad μ (mkPrimal x0 s0)) (P.trueBarrierCon (mkPrimal x0 s0))
        (P.trueBarrierJac (mkPrimal x0 s0)) dBar0 tauBar0 = 0 ∧
      ¬ P.IsStrictInfeasStationary x0 ∧
      P.IsBarrierKKT μ x0 s0 yBar1 ∧
      ¬ P.IsBarrierKKT μ x0 s0 y1 := by
  let ε : NoiseBounds := ⟨1, 1, 1, 1⟩
  let p : AlgoParams := AlgoParams.standard
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let s0 : EuclideanSpace ℝ (Fin 1) := onesVec 1
  let y1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![5 / 4]
  let d0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    mkPrimal (WithLp.toLp 2 ![1 / 4]) (WithLp.toLp 2 ![-1 / 4])
  have hc_eq : err5P.cBarI = fun y ↦ y + WithLp.toLp 2 ![-1] := by
    ext y i; fin_cases i; simp [err5P]; ring
  have hErr : AssumptionErr0 err5P err5O ε X (fun _ ↦ 0) :=
    { iter_mem := fun _ ↦ by simp [X]
      isOpen_X := Metric.isOpen_ball
      convex_X := convex_ball 0 1
      contDiff_fBar0 := (ContinuousLinearMap.contDiff
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).neg.contDiffOn
      contDiff_cBarI := by rw [hc_eq]; exact (contDiff_id.add contDiff_const).contDiffOn
      bddBelow_fBar0 := ⟨-1, fun x hx ↦ by
        have hx_lt := abs_lt.mp ((fin1_ball_iff x).mp hx); dsimp only [err5P]; linarith⟩
      bdd_cBarI := ⟨2, by norm_num, fun x hx ↦ by
        have hx_lt := abs_lt.mp ((fin1_ball_iff x).mp hx)
        rw [norm_fin1_eq_abs]; simp only [err5P, Matrix.cons_val_zero]
        rw [abs_le]; constructor <;> linarith⟩
      bdd_trueGrad0 := ⟨1, zero_lt_one, fun x _ ↦ by
        rw [err5_trueGrad0_eq x, fin1_toLp_abs]; norm_num⟩
      bdd_trueJacI := ⟨1, zero_lt_one, fun x _ ↦ by
        rw [err5_trueJacI_eq x, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp⟩
      lipschitz_trueGrad0 := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [err5_trueGrad0_eq x, err5_trueGrad0_eq y, sub_self, norm_zero, one_mul]; positivity⟩
      lipschitz_trueJacI := ⟨1, zero_lt_one, fun x _ y _ ↦ by
        rw [err5_trueJacI_eq x, err5_trueJacI_eq y, sub_self, norm_zero, one_mul]; positivity⟩
      pos_noise := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      err_f0 := fun _ _ ↦ by simp [err5O]; norm_num [ε]
      err_g0 := fun x _ ↦ by rw [err5_trueGrad0_eq x, norm_fin1_eq_abs]; simp [err5O, ε]; norm_num
      err_cI := fun _ _ ↦ by simp [err5O]; norm_num [ε]
      err_JI := fun x _ ↦ by rw [err5_trueJacI_eq x]; simp [err5O]; norm_num [ε] }
  have hs0 : ∀ i, 0 < s0 i := fun _ ↦ by simp [s0, onesVec_apply]
  have hBnd := err_assumptionBounded_one err5P err5O 1 (fun _ ↦ mkPrimal 0 s0)
    (fun _ ↦ 0) (fun _ ↦ 0) fun _ _ ↦ by simp [s0, onesVec_apply]
  have hcon_noisy : err5O.barrierCon (mkPrimal 0 s0) = 0 := by
    rw [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err5O, err5P, s0, onesVec_apply]
  have hcon_true : err5P.trueBarrierCon (mkPrimal 0 s0) = 0 := by
    rw [NlpProblem.trueBarrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err5P, s0, onesVec_apply]
  have hsol_noisy : IsPerturbedNewtonSol (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (err5O.barrierJac (mkPrimal 0 s0)) (err5O.barrierGrad 1 (mkPrimal 0 s0)) 0 d0 y1 := by
    rw [isPerturbedNewtonSol_def, one_toEuclideanLin_id, NoisyOracle.barrierJac_def,
      NoisyOracle.barrierGrad_def, primalX_mkPrimal, primalS_mkPrimal,
      transpose_combinedJac_toEuclideanLin, combinedGrad_def,
      show d0 = mkPrimal (WithLp.toLp 2 ![1 / 4]) (WithLp.toLp 2 ![-1 / 4]) from rfl,
      ← mkPrimal_add, ← mkPrimal_neg, primal_ext_iff, primalX_mkPrimal, primalS_mkPrimal]
    refine ⟨⟨by ext i; fin_cases i; simp [err5O, y1]; norm_num,
      by ext i; fin_cases i; simp [s0, y1, diagMat_def, onesVec_def]; norm_num⟩, ?_⟩
    rw [combinedJac_toEuclideanLin, combinedJac_toEuclideanLin, primalX_mkPrimal,
      primalS_mkPrimal, primalX_zero, primalS_zero, map_zero, map_zero, add_zero]
    ext i; fin_cases i; simp [err5O, s0, diagMat_def, onesVec_def]; norm_num
  have hsol_true : IsPerturbedNewtonSol (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (err5P.trueBarrierJac (mkPrimal 0 s0)) (err5P.trueBarrierGrad 1 (mkPrimal 0 s0)) 0 0
      (onesVec 1) := by
    rw [isPerturbedNewtonSol_def, one_toEuclideanLin_id, NlpProblem.trueBarrierJac_def,
      NlpProblem.trueBarrierGrad_def, primalX_mkPrimal, primalS_mkPrimal, err5_trueGrad0_eq 0,
      err5_trueJacI_eq 0, zero_add, transpose_combinedJac_toEuclideanLin, combinedGrad_def,
      ← mkPrimal_neg, primal_ext_iff, primalX_mkPrimal, primalS_mkPrimal]
    refine ⟨⟨by ext i; fin_cases i; simp [onesVec_apply],
      by ext i; fin_cases i; simp [s0, onesVec_apply]⟩, by simp⟩
  have hkkt_true : err5P.IsBarrierKKT 1 0 s0 (onesVec 1) :=
    ⟨(hErr.contDiff_fBar0.differentiableOn one_ne_zero 0 (hErr.iter_mem 0)).differentiableAt
      (hErr.isOpen_X.mem_nhds (hErr.iter_mem 0)),
     (hErr.contDiff_cBarI.differentiableOn one_ne_zero 0 (hErr.iter_mem 0)).differentiableAt
      (hErr.isOpen_X.mem_nhds (hErr.iter_mem 0)),
     by ext i; fin_cases i; rw [err5_trueGrad0_eq 0, err5_trueJacI_eq 0]; simp [onesVec_apply],
     fun i ↦ by fin_cases i; simp [s0, onesVec_apply],
     by ext i; fin_cases i; simp [err5P, s0, onesVec_apply], hs0⟩
  have hnot_kkt_noisy : ¬ err5P.IsBarrierKKT 1 0 s0 y1 := fun h ↦ by
    have h0 := h.2.2.2.1 0; simp [s0, y1, onesVec_apply] at h0; norm_num at h0
  exact ⟨err5P, err5O, ε, p, 1, X, 0, s0, y1, onesVec 1, 1, 0, d0, 0, 0, 0, 1,
    AlgoParams.standard_inRange, hErr.pos_noise, zero_lt_one, hErr, hBnd, hs0, rfl,
    err_isNormalTRStep_zero_of_con_zero hcon_noisy, hsol_noisy,
    err_isNormalTRStep_zero_of_con_zero hcon_true, hsol_true,
    by rw [tangStep_def, sub_zero], (err_tauStep_eq_one_of_denom_nonpos (by simp)).symm, rfl, rfl,
    rfl, zero_lt_one, by rw [modelRed_def]; simp,
    fun h ↦ h.2 fun i ↦ by fin_cases i; simp [err5P], hkkt_true, hnot_kkt_noisy⟩

end Erratum5a

end

end Papers.arxiv_2502_11302
