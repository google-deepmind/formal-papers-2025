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
# Step-Size Threshold Merit-Parameter Counterexample (`arXiv:2502.11302v1`)

Constructs an explicit `Fin 1` infinite non-terminating `IsAlgoRun` under standard Lean axioms for
Curtis, Dezfulian, and Wächter (`arXiv:2502.11302v1`) satisfying `AssumptionErr0`,
`TrialSegInDomain`, `AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, and
`AssumptionNoiseLevel` where `τ_k = 1 > 1/4 = τ̄_k` for all `k ≥ 0`, so `ξ₂(τ̄) < ξ₂(τ_k)` and
evaluating `ρ_{k,3}` at `ξ₂(τ̄)` strictly underestimates `4(4 + 2ζ)ε_k / (ᾱ_k η_φ)`.

## Main declarations

- `erratum5b_thm_main1_xiTwo_tauBar_counterexample`

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`), `body.tex:997`
  (`Theorem 1`, `(51)`).

## Formalization notes

Provides the compiling counterexample recorded in `README.md#formalization-notes` showing that
`ρ_{k,3}` must evaluate
`ξ₂` at `τ_k` (or `τ_0`) rather than `τ̄` when `τ_k > τ̄`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### Local `Fin 1` Helpers -/

section Helpers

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
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ v.ofLp = v.ofLp
  exact Matrix.one_mulVec v.ofLp

private lemma ce_diag_onesVec_lin (y : EuclideanSpace ℝ (Fin 1)) :
    (diagMat (onesVec 1)).toEuclideanLin y = y := by
  ext i; simp [diagMat_toEuclideanLin_apply, onesVec_apply]

private lemma ce_combinedJac_zero_mulVec (a b : EuclideanSpace ℝ (Fin 1)) :
    (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1)).toEuclideanLin (mkPrimal a b) = b := by
  rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, map_zero,
    LinearMap.zero_apply, zero_add, ce_diag_onesVec_lin]

private lemma ce_combinedJac_zero_transpose_mulVec (c : EuclideanSpace ℝ (Fin 1)) :
    (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))ᵀ.toEuclideanLin c =
      mkPrimal 0 c := by
  rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
    ce_diag_onesVec_lin]

private lemma ce_combinedJac_zero_mul_transpose :
    combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1) *
      (combinedJac (0 : Matrix (Fin 1) (Fin 1) ℝ) (onesVec 1))ᵀ =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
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

private lemma ce_sigmaJ_zero (O : NoisyOracle 1 1) {ε : NoiseBounds}
    (hJI : ∀ x, O.JI x = 0) (heps : ε.epsJ = 1 / 4)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hs : ∀ k, primalS (zSeq k) = onesVec 1) : AssumptionSigmaJ O ε zSeq := by
  refine ⟨0, 1 / 2, by rw [heps]; norm_num, fun k _ ↦ ?_⟩
  rw [NoisyOracle.barrierJac_def, hJI, hs k]
  refine le_minRowSingularValue_of_forall zero_lt_one _ fun y ↦ ?_
  rw [ce_combinedJac_zero_transpose_mulVec, norm_mkPrimal_zero_left]
  exact mul_le_of_le_one_left (norm_nonneg y) (by norm_num)

private lemma ce_noiseLevel_zero (P : NlpProblem 1 1) (O : NoisyOracle 1 1) {ε : NoiseBounds}
    (hJBar : ∀ x, P.trueJacI x = 0) (hJI : ∀ x, O.JI x = 0) (heps : ε.epsJ = 1 / 4)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (hs : ∀ k, primalS (zSeq k) = onesVec 1) :
    AssumptionNoiseLevel P O ε zSeq
      (fun _ ↦ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) 0 0 := by
  intro k _
  have hJb : P.trueBarrierJac (zSeq k) = combinedJac 0 (onesVec 1) := by
    rw [NlpProblem.trueBarrierJac_def, hJBar, hs k]
  have hJn : O.barrierJac (zSeq k) = combinedJac 0 (onesVec 1) := by
    rw [NoisyOracle.barrierJac_def, hJI, hs k]
  have hΓ : gammaMat (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0
      (combinedJac 0 (onesVec 1)) = 1 := by rw [gammaMat_def, zero_smul, add_zero]
  have hT : ‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)⁻¹ *
      (combinedJac 0 (onesVec 1))ᵀ‖ = 1 := by
    rw [inv_one, Matrix.one_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose, ce_l2_opNorm_combinedJac_zero]
  rw [hJn, hJb, hΓ, sub_self, norm_zero, mul_zero, zero_add, zero_mul, add_zero, hT,
    inv_one, Matrix.mul_one, ce_combinedJac_zero_mul_transpose, inv_one, ce_l2_opNorm_one_fin1,
    one_mul, one_mul, heps]
  norm_num

private lemma ce_assumptionBounded_one (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (μ : ℝ)
    (zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hs : ∀ k i, 0 < primalS (zSeq k) i) :
    AssumptionBounded P O μ zSeq vSeq vBarSeq
      (fun _ ↦ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
  have hspd : ∀ q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), q ≠ 0 →
      0 < ⟪q, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin q⟫_ℝ :=
    fun q hq ↦ by rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq]; positivity
  { block_form := fun _ ↦ ⟨1, onesVec 1, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply],
      ce_one_eq_hessianBlock⟩
    unique_sol_noisy := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
      (by rw [NoisyOracle.barrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hs k))
      (fun q _ ↦ hspd q)).2 _ _
    unique_sol_true := fun k ↦ (existsUnique_perturbedNewtonSol_of_spd_null
      (by rw [NlpProblem.trueBarrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (hs k))
      (fun q _ ↦ hspd q)).2 _ _
    posDef_null := ⟨1, zero_lt_one, fun _ q _ ↦ by
      rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq, one_mul]⟩
    bdd_norm := ⟨‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)‖ + 1, by positivity,
      fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }

private lemma ce_newton_sol_mu (μ gx dx cVal yVal : ℝ) (hdx : dx = -gx) (hy : yVal = μ - cVal) :
    IsPerturbedNewtonSol (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (combinedJac 0 (onesVec 1)) (combinedGrad (WithLp.toLp 2 ![gx]) μ)
      (mkPrimal 0 (WithLp.toLp 2 ![cVal]))
      (mkPrimal (WithLp.toLp 2 ![dx]) (WithLp.toLp 2 ![cVal]))
      (WithLp.toLp 2 ![yVal]) := by
  rw [isPerturbedNewtonSol_def, ce_one_toEuclideanLin_id, ce_combinedJac_zero_transpose_mulVec,
    combinedGrad_def, ← mkPrimal_add, ← mkPrimal_neg, primal_ext_iff,
    ce_combinedJac_zero_mulVec, ce_combinedJac_zero_mulVec]
  exact ⟨⟨by ext i; fin_cases i; simp [hdx], by ext i; fin_cases i; simp [onesVec_apply, hy]⟩,
    rfl⟩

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

end Helpers

/-! ### Step-Size Threshold Counterexample (`ξ₂(τ̄)` vs `ξ₂(τ_k)`) -/

section StepThreshold

private def err5bP : NlpProblem 1 1 where
  fBar0 x := (x 0 - 1 / 2) ^ 2 / 4
  cBarI _ := 0

private def err5bO : NoisyOracle 1 1 where
  f0 := err5bP.fBar0
  g0 x := err5bP.trueGrad0 x
  cI _ := WithLp.toLp 2 ![-1]
  JI _ := 0

private lemma err5b_grad_eq (x : EuclideanSpace ℝ (Fin 1)) :
    err5bP.trueGrad0 x = WithLp.toLp 2 ![(x 0 - 1 / 2) / 2] := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (y 0 - 1 / 2) ^ 2 / 4
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 / 2) p0 x :=
    p0.hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hf : HasFDerivAt f (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) x := by
    simpa [f, div_eq_inv_mul, mul_smul] using (hlin.pow 2).const_mul (4 : ℝ)⁻¹
  have hd : (((2 • (x 0 - 1 / 2) ^ (2 - 1)) / (4 : ℝ)) • p0) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ![(x 0 - 1 / 2) / 2]) := by
    ext h; simp [p0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]; ring
  rw [hd] at hf; rw [NlpProblem.trueGrad0_def]; simpa [f, err5bP] using hf.hasGradientAt.gradient

private lemma err5b_jac_eq (x : EuclideanSpace ℝ (Fin 1)) :
    err5bP.trueJacI x = 0 := by
  have hc : HasFDerivAt err5bP.cBarI
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) x := hasFDerivAt_const _ x
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]; simp

/-- Exhibits an infinite `Fin 1` `IsAlgoRun` satisfying `AssumptionErr0`, `TrialSegInDomain`,
`AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, and `AssumptionNoiseLevel`, with
`Lg`- and `LJ`-Lipschitz `P.trueGrad0` and `P.trueJacI` on `X`, where `tauSeq k = 1` and
`tauBarSeq k = 1 / 4` (`= tauBar` from `kTau` onward) for all `k`, so
`xiTwo Lg LJ μ p.etaS tauBar < xiTwo Lg LJ μ p.etaS (tauSeq 0)`, and for every `(xiD, epsD)` with
`0 < xiD`, `0 ≤ epsD`, and `xiD * ‖dBarSeq k‖ ^ 2 ≤ Δm̄_k(d̄_k, τ̄_k)` and every `k ≥ kTau`, the
step-size threshold `alphaBar` using `xiTwo Lg LJ μ p.etaS (tauSeq k)` satisfies
`0 < alphaBar < alphaMaxSeq k` while the expression `rho3Source` formed with
`xiTwo Lg LJ μ p.etaS tauBar` is strictly smaller than
`4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / (alphaBar * p.etaPhi)`. -/
theorem erratum5b_thm_main1_xiTwo_tauBar_counterexample :
    ∃ (P : NlpProblem 1 1) (O : NoisyOracle 1 1) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 1)) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (WSeq : ℕ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
      (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (yBarSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (tauBarSeq : ℕ → ℝ)
      (Lg LJ tauBar : ℝ) (kTau kJ : ℕ) (lam : ℝ),
      p.InRange ∧ ε.IsPos ∧ 0 < μ ∧
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      TrialSegInDomain X zSeq dSeq alphaMaxSeq ∧
      0 < Lg ∧ (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
      0 < LJ ∧ (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) ∧
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧
      AssumptionSigmaJ O ε zSeq ∧
      AssumptionNoiseLevel P O ε zSeq WSeq kJ lam ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      0 < tauBar ∧ (∀ k, kTau ≤ k → tauBarSeq k = tauBar) ∧
      (∀ k, tauSeq k = 1 ∧ tauBarSeq k = 1 / 4) ∧
      xiTwo Lg LJ μ p.etaS tauBar < xiTwo Lg LJ μ p.etaS (tauSeq 0) ∧
      ∀ (xiD epsD : ℝ), 0 < xiD → 0 ≤ epsD →
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) →
        ∀ k, kTau ≤ k →
          let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
            (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
          let alphaBar := min
            ((1 - p.etaPhi) * xiD * dm /
              (4 * xiTwo Lg LJ μ p.etaS (tauSeq k) * (dm + xiD * epsD ^ 2)))
            (alphaMaxSeq k)
          let rho3Source := 4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / p.etaPhi *
            max (4 * xiTwo Lg LJ μ p.etaS tauBar * (dm + xiD * epsD ^ 2) /
              ((1 - p.etaPhi) * xiD * dm)) (alphaMaxSeq k)⁻¹
          0 < dm ∧ 0 < alphaBar ∧ alphaBar < alphaMaxSeq k ∧
            rho3Source < 4 * (4 + 2 * p.zeta) * epsk ε tauSeq k / (alphaBar * p.etaPhi) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let ε : NoiseBounds := ⟨1, 1, 1, 1 / 4⟩
  let p : AlgoParams := ⟨1, 1, 1 / 2, 3 / 4, 1 / 2, 1 / 2, 1 / 10⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 ![1 / 2 - (1 / 2 : ℝ) ^ (k + 1)]
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun k ↦ mkPrimal (xSeq k) (onesVec 1)
  let dxSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  let dSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun k ↦ mkPrimal (WithLp.toLp 2 ![dxSeq k]) 0
  let vBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun _ ↦ mkPrimal 0 (WithLp.toLp 2 ![-1])
  let uBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := dSeq
  let dBarSeq : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun k ↦ mkPrimal (WithLp.toLp 2 ![dxSeq k]) (WithLp.toLp 2 ![-1])
  have hp_in : p.InRange := by rw [AlgoParams.inRange_iff]; norm_num [p]
  have hx_mem : ∀ k, xSeq k ∈ X := fun k ↦ by
    rw [ce_fin1_ball_iff, abs_lt]
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans (by norm_num)
    simp only [xSeq, Matrix.cons_val_zero]; constructor <;> linarith
  have hLipG : ∀ x ∈ X, ∀ y ∈ X, ‖err5bP.trueGrad0 x - err5bP.trueGrad0 y‖ ≤
      (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [err5b_grad_eq, err5b_grad_eq, ce_norm_fin1_eq_abs, ce_norm_fin1_eq_abs]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero]; rw [show (x 0 - 1 / 2) / 2 -
      (y 0 - 1 / 2) / 2 = (1 / 2 : ℝ) * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by norm_num)]
  have hLipJ : ∀ x ∈ X, ∀ y ∈ X, ‖err5bP.trueJacI x - err5bP.trueJacI y‖ ≤
      (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [err5b_jac_eq, err5b_jac_eq, sub_self, norm_zero]; positivity
  have hErr : AssumptionErr0 err5bP err5bO ε X (fun k ↦ primalX (zSeq k)) :=
    { iter_mem := fun k ↦ by simp only [zSeq, primalX_mkPrimal]; exact hx_mem k
      isOpen_X := Metric.isOpen_ball, convex_X := convex_ball 0 1
      contDiff_fBar0 := (((ContinuousLinearMap.contDiff (EuclideanSpace.proj 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).sub contDiff_const).pow 2).div_const 4 |>.contDiffOn
      contDiff_cBarI := contDiffOn_const
      bddBelow_fBar0 := ⟨0, fun _ _ ↦ by dsimp only [err5bP]; positivity⟩
      bdd_cBarI := ⟨1, zero_lt_one, fun _ _ ↦ by simp [err5bP]⟩
      bdd_trueGrad0 := ⟨1, zero_lt_one, fun x hx ↦ by
        rw [err5b_grad_eq, ce_fin1_toLp_abs, abs_le]
        have hx0 := abs_lt.mp ((ce_fin1_ball_iff x).mp hx); constructor <;> linarith⟩
      bdd_trueJacI := ⟨1, zero_lt_one, fun x _ ↦ by rw [err5b_jac_eq, norm_zero]; norm_num⟩
      lipschitz_trueGrad0 := ⟨1 / 2, by norm_num, hLipG⟩
      lipschitz_trueJacI := ⟨1 / 2, by norm_num, hLipJ⟩
      pos_noise := ⟨by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε]⟩
      err_f0 := fun _ _ ↦ by simp [err5bO, ε]
      err_g0 := fun _ _ ↦ by simp [err5bO, ε]
      err_cI := fun _ _ ↦ by simp [err5bP, err5bO, ce_fin1_toLp_abs, ε]
      err_JI := fun x _ ↦ by rw [err5b_jac_eq]; simp [err5bO, ε] }
  have hBnd := ce_assumptionBounded_one err5bP err5bO 1 zSeq (fun _ ↦ 0) vBarSeq
    fun _ _ ↦ by simp [zSeq, onesVec_apply]
  have hS : AssumptionSBounded zSeq := ⟨1, zero_lt_one, fun _ ↦ by
    dsimp only [zSeq]; rw [primalS_mkPrimal, norm_onesVec]; norm_num⟩
  have hSig := ce_sigmaJ_zero err5bO (ε := ε) (fun _ ↦ rfl) rfl zSeq fun _ ↦ primalS_mkPrimal _ _
  have hNL := ce_noiseLevel_zero err5bP err5bO (ε := ε) err5b_jac_eq (fun _ ↦ rfl) rfl zSeq
    fun _ ↦ primalS_mkPrimal _ _
  have hg0_val : ∀ k, err5bP.trueGrad0 (xSeq k) = WithLp.toLp 2 ![-dxSeq k] := fun k ↦ by
    rw [err5b_grad_eq]; ext i; fin_cases i; simp [xSeq, dxSeq, pow_succ]; ring
  have hcon_n : ∀ k, err5bO.barrierCon (zSeq k) = 0 := fun _ ↦ by
    rw [NoisyOracle.barrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
    ext i; fin_cases i; simp [err5bO, onesVec_apply]
  have hcon_t : ∀ k, err5bP.trueBarrierCon (zSeq k) = onesVec 1 := fun _ ↦ by
    rw [NlpProblem.trueBarrierCon_def, primalX_mkPrimal, primalS_mkPrimal]; simp [err5bP]
  have hgrad_n : ∀ k, err5bO.barrierGrad 1 (zSeq k) =
      combinedGrad (WithLp.toLp 2 ![-dxSeq k]) 1 := fun k ↦ by
    rw [NoisyOracle.barrierGrad_def, primalX_mkPrimal]
    exact congrArg (combinedGrad · 1) (hg0_val k)
  have hgrad_t : ∀ k, err5bP.trueBarrierGrad 1 (zSeq k) =
      combinedGrad (WithLp.toLp 2 ![-dxSeq k]) 1 := fun k ↦ by
    rw [NlpProblem.trueBarrierGrad_def, primalX_mkPrimal]
    exact congrArg (combinedGrad · 1) (hg0_val k)
  have hjac_n : ∀ k, err5bO.barrierJac (zSeq k) = combinedJac 0 (onesVec 1) := fun _ ↦ by
    rw [NoisyOracle.barrierJac_def, primalS_mkPrimal]; rfl
  have hjac_t : ∀ k, err5bP.trueBarrierJac (zSeq k) = combinedJac 0 (onesVec 1) := fun k ↦ by
    rw [NlpProblem.trueBarrierJac_def, primalX_mkPrimal, primalS_mkPrimal, err5b_jac_eq]
  have hf_val : ∀ k, err5bP.fBar0 (xSeq k) = (1 / 2 : ℝ) ^ (2 * k + 2) / 4 := fun k ↦ by
    simp only [err5bP, xSeq, Matrix.cons_val_zero]
    rw [show 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) - 1 / 2 = -((1 / 2 : ℝ) ^ (k + 1)) by ring, neg_sq,
      ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
  have hrun : IsAlgoRun err5bP err5bO ε p 1 (onesVec 1) zSeq (fun _ ↦ 0) (fun _ ↦ 1) dSeq
      (fun _ ↦ onesVec 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) vBarSeq uBarSeq dBarSeq
      (fun _ ↦ WithLp.toLp 2 ![2]) (fun _ ↦ 1 / 4) :=
    { params_inRange := hp_in, noise_pos := hErr.pos_noise, mu_pos := zero_lt_one
      init_s_pos := fun _ ↦ by simp [zSeq, onesVec_apply]
      init_c_nonneg := fun i ↦ by rw [hcon_n 0]; simp
      init_y := rfl
      no_tm1 := fun k ⟨_, hc⟩ ↦ hc fun i ↦ by simp [err5bO]
      normal_step := fun k ↦ by
        rw [hjac_n k, hcon_n k, isNormalTRStep_zero_iff hp_in.omega_pos, map_zero]
      newton_step := fun k ↦ by
        rw [hjac_n k, hgrad_n k, isPerturbedNewtonSol_def, ce_one_toEuclideanLin_id,
          ce_combinedJac_zero_transpose_mulVec, combinedGrad_def, ← mkPrimal_add, ← mkPrimal_neg,
          primal_ext_iff]
        exact ⟨⟨by ext i; fin_cases i; simp, by ext i; fin_cases i; simp [onesVec_apply]⟩,
          by simp [ce_combinedJac_zero_mulVec, dSeq]⟩
      no_tm2 := fun k ⟨_, h0⟩ ↦ by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ primalX z 0) h0
        rw [primalX_add, primalX_zero, hgrad_n k, primalX_combinedGrad, hjac_n k,
          ce_combinedJac_zero_transpose_mulVec, primalX_mkPrimal, add_zero] at h
        have hdx_pos : 0 < dxSeq k := by dsimp only [dxSeq]; positivity
        simp at h; linarith
      tau_step := fun k ↦ by
        rw [hgrad_n k, hcon_n k, hjac_n k,
          show (if k = 0 then p.tauNegOne else (1 : ℝ)) = 1 by split_ifs <;> rfl,
          show p.sigma = 1 / 2 from rfl, tangStep_def, sub_zero]
        refine (ce_tauStep_top ?_).symm
        rw [ce_one_toEuclideanLin_id, combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
          real_inner_self_eq_norm_sq, norm_mkPrimal_zero_right, ce_fin1_toLp_abs, sq_abs]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        nlinarith [sq_nonneg (dxSeq k)]
      alpha_max_spec := fun k ↦ by
        rw [isFracToBoundary_iff hp_in.etaS_pos (fun _ ↦ by simp [zSeq, onesVec_apply])
          (primalS (dSeq k)), fracToBoundaryBound_def, primalS_mkPrimal, Finset.univ_unique,
          Finset.fold_singleton]
        simp
      alpha_step := fun k ↦ by
        refine ⟨0, by simp, ?_, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩
        rw [satisfiesArmijo_def, show p.etaPhi = 1 / 2 from rfl, show p.zeta = 1 / 10 from rfl]
        have hx1 : zSeq k + (1 : ℝ) • unscaleDir (primalS (zSeq k)) (dSeq k) = zSeq (k + 1) := by
          rw [primal_ext_iff]; simp only [zSeq, dSeq, one_smul, primalX_add, primalX_unscaleDir,
            primalX_mkPrimal, primalS_add, primalS_unscaleDir, primalS_mkPrimal, map_zero, add_zero]
          refine ⟨?_, trivial⟩
          ext i; fin_cases i
          simp [xSeq, dxSeq, show k + 1 + 1 = k + 2 from rfl, pow_succ]; ring
        have hm : ∀ j, err5bO.merit 1 1 (zSeq j) = (1 / 2 : ℝ) ^ (2 * j + 2) / 4 := fun j ↦ by
          rw [NoisyOracle.merit_def, NoisyOracle.barrierObj_def, hcon_n j, norm_zero, add_zero,
            primalX_mkPrimal, primalS_mkPrimal]
          simp [err5bO, onesVec_apply, hf_val j]
        have hmod : modelRed (err5bO.barrierGrad 1 (zSeq k)) (err5bO.barrierCon (zSeq k))
            (err5bO.barrierJac (zSeq k)) (dSeq k) 1 = dxSeq k ^ 2 := by
          rw [modelRed_def, hgrad_n k, hcon_n k, hjac_n k, norm_zero]
          dsimp only [dSeq]
          rw [ce_combinedJac_zero_mulVec, zero_add, norm_zero, sub_zero, add_zero,
            combinedGrad_def, inner_mkPrimal, inner_zero_right, add_zero,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp; ring
        have hdx_le : dxSeq k ^ 2 ≤ 1 / 16 := by
          have h1 : dxSeq k ≤ 1 / 4 := (pow_le_pow_of_le_one (a := (1 / 2 : ℝ))
            (by norm_num) (by norm_num) (by omega : 2 ≤ k + 2)).trans_eq (by norm_num)
          have h0 : 0 ≤ dxSeq k := by dsimp only [dxSeq]; positivity
          nlinarith
        rw [hx1, hm (k + 1), hm k, hmod, show ε.epsF = 1 from rfl, show ε.epsC = 1 from rfl]
        have hpow_le : (1 / 2 : ℝ) ^ (2 * (k + 1) + 2) / 4 ≤ (1 / 2 : ℝ) ^ (2 * k + 2) / 4 := by
          have hpow := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 2)
          linarith only [hpow]
        linarith only [hpow_le, hdx_le]
      x_next := fun k ↦ by
        simp only [zSeq, primalX_mkPrimal]; ext i; fin_cases i
        simp [xSeq, dSeq, dxSeq, show k + 1 + 1 = k + 2 from rfl, pow_succ]; ring
      s_next := fun k ↦ by
        simp only [zSeq, primalS_mkPrimal]; ext i
        rw [slackReset_apply, ce_diag_onesVec_lin]; simp [dSeq, err5bO, onesVec_apply]
      normal_step_true := fun k ↦ by
        rw [hjac_t k, hcon_t k, show p.omega = 1 from rfl]
        nth_rw 2 [show onesVec 1 = WithLp.toLp 2 ![1] by ext i; fin_cases i; simp [onesVec_apply]]
        exact ce_normal_unit_neg 1
      newton_step_true := fun k ↦ by
        rw [hjac_t k, hgrad_t k]
        exact ce_newton_sol_mu 1 (-dxSeq k) (dxSeq k) (-1) 2 (neg_neg _).symm (by ring)
      u_bar_eq := fun k ↦ by
        rw [tangStep_def, primal_ext_iff]; simp [dBarSeq, vBarSeq, uBarSeq, dSeq]
      tau_bar_step := fun k ↦ by
        rw [hgrad_t k, hcon_t k, hjac_t k]
        have hdenom : ⟪combinedGrad (WithLp.toLp 2 ![-dxSeq k]) 1, dBarSeq k⟫_ℝ +
            (1 / 2 : ℝ) * ⟪uBarSeq k,
              (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toEuclideanLin (uBarSeq k)⟫_ℝ =
            1 - (1 / 2 : ℝ) * dxSeq k ^ 2 := by
          dsimp only [dBarSeq, uBarSeq, dSeq]
          rw [ce_one_toEuclideanLin_id, real_inner_self_eq_norm_sq, combinedGrad_def,
            inner_mkPrimal, norm_mkPrimal_zero_right, ce_fin1_toLp_abs, sq_abs]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]; ring
        have hprog : ‖onesVec 1‖ - ‖onesVec 1 +
            (combinedJac 0 (onesVec 1)).toEuclideanLin (vBarSeq k)‖ = 1 := by
          dsimp only [vBarSeq]
          rw [ce_combinedJac_zero_mulVec, show onesVec 1 + WithLp.toLp 2 ![-1] = 0 by
            ext i; fin_cases i; simp [onesVec_apply], norm_zero, sub_zero, norm_onesVec]; norm_num
        have hdx_sq : dxSeq k ^ 2 ≤ 1 / 16 := by
          have h1 : dxSeq k ≤ 1 / 4 := (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num) (by omega : 2 ≤ k + 2)).trans (by norm_num)
          have h0 : 0 ≤ dxSeq k := by dsimp only [dxSeq]; positivity
          nlinarith
        have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * dxSeq k ^ 2 := by linarith only [hdx_sq]
        have htrial : tauTrialVal p.sigma (combinedGrad (WithLp.toLp 2 ![-dxSeq k]) 1) (onesVec 1)
            (combinedJac 0 (onesVec 1)) 1 (vBarSeq k) (uBarSeq k) (dBarSeq k) =
            (((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * dxSeq k ^ 2) : ℝ) : WithTop ℝ) := by
          rw [tauTrialVal_def, hdenom, hprog, show p.sigma = 1 / 2 from rfl]
          dsimp only; split_ifs with hdn
          · exact False.elim (hdn.not_gt hdenom_pos)
          · exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by ring)
        rw [tauStep_def, htrial, hdenom, hprog, show p.sigma = 1 / 2 from rfl,
          show p.deltaTau = 3 / 4 from rfl]
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, show p.tauNegOne = 1 from rfl]
          have hfrac_lt : (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * dxSeq 0 ^ 2) < 1 := by
            rw [div_lt_one (by simpa only [hk] using hdenom_pos)]
            have hsq : dxSeq 0 ^ 2 ≤ 1 / 16 := by subst hk; exact hdx_sq
            linarith only [hsq]
          have hnt : ¬ ((1 : ℝ) : WithTop ℝ) ≤
              (((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * dxSeq 0 ^ 2) : ℝ) : WithTop ℝ) := fun h ↦ by
            rw [WithTop.coe_le_coe] at h; linarith only [h, hfrac_lt]
          simp only [hnt, ↓reduceIte]
          have hq : 1 / 4 ≤ (1 / 2 : ℝ) * 1 / (1 - (1 / 2 : ℝ) * dxSeq 0 ^ 2) := by
            rw [le_div_iff₀ (by simpa only [hk] using hdenom_pos)]; nlinarith [sq_nonneg (dxSeq 0)]
          rw [min_eq_left (by linarith only [hq])]; norm_num
        · simp only [hk, ↓reduceIte]
          have hle_wt : ((1 / 4 : ℝ) : WithTop ℝ) ≤
              (((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * dxSeq k ^ 2) : ℝ) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (by rw [le_div_iff₀ hdenom_pos]; nlinarith [sq_nonneg (dxSeq k)])
          simp only [hle_wt, ↓reduceIte] }
  have hTrial : TrialSegInDomain X zSeq dSeq (fun _ ↦ 1) := fun k α hα ↦ by
    rw [ce_fin1_ball_iff, abs_lt]
    simp only [zSeq, dSeq, primalX_mkPrimal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xSeq,
      dxSeq, Matrix.cons_val_zero]
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans (by norm_num)
    have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring
    constructor <;> nlinarith [hα.1, hα.2]
  refine ⟨err5bP, err5bO, ε, p, 1, onesVec 1, X, zSeq, (fun _ ↦ 0), (fun _ ↦ 1), dSeq,
    (fun _ ↦ onesVec 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), vBarSeq, uBarSeq, dBarSeq,
    (fun _ ↦ WithLp.toLp 2 ![2]), (fun _ ↦ 1 / 4), 1 / 2, 1 / 2, 1 / 4, 0, 0, 0, hp_in,
    hErr.pos_noise, zero_lt_one, hErr, hTrial, by norm_num, hLipG, by norm_num, hLipJ, hBnd, hS,
    hSig, hNL, hrun, by norm_num, fun _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [xiTwo_def, xiTwo_def, show p.etaS = 1 / 2 from rfl]; norm_num
  · intro xiD epsD hxiD hepsD hdm k _
    have hdm_val : modelRed (err5bP.trueBarrierGrad 1 (zSeq k)) (err5bP.trueBarrierCon (zSeq k))
        (err5bP.trueBarrierJac (zSeq k)) (dBarSeq k) (1 / 4) =
        3 / 4 + (1 / 4 : ℝ) * dxSeq k ^ 2 := by
      dsimp only [dBarSeq]
      rw [modelRed_def, hgrad_t k, hcon_t k, hjac_t k, ce_combinedJac_zero_mulVec,
        show onesVec 1 + WithLp.toLp 2 ![-1] = 0 by ext i; fin_cases i; simp [onesVec_apply],
        norm_zero, sub_zero, norm_onesVec, combinedGrad_def, inner_mkPrimal]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply, sq]; ring
    have hdBar_sq : ‖dBarSeq k‖ ^ 2 = 1 + dxSeq k ^ 2 := by
      dsimp only [dBarSeq]
      rw [norm_sq_mkPrimal, ce_fin1_toLp_abs, ce_fin1_toLp_abs, sq_abs, sq_abs]; ring
    have hxiD_lt : xiD < 1 := by
      have h1 := hdm k
      rw [hdm_val, hdBar_sq] at h1
      have hdx_sq : dxSeq k ^ 2 ≤ 1 / 16 := by
        have hpow : dxSeq k ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : 2 ≤ k + 2)).trans (by norm_num)
        have hp0 : 0 ≤ dxSeq k := by dsimp only [dxSeq]; positivity
        nlinarith
      nlinarith [sq_nonneg (dxSeq k)]
    have hxi1 : xiTwo (1 / 2) (1 / 2) 1 p.etaS 1 = 2 := by
      rw [xiTwo_def, show p.etaS = 1 / 2 from rfl]; norm_num
    have hxiBar : xiTwo (1 / 2) (1 / 2) 1 p.etaS (1 / 4) = 1 / 2 := by
      rw [xiTwo_def, show p.etaS = 1 / 2 from rfl]; norm_num
    have hdm_pos : 0 < modelRed (err5bP.trueBarrierGrad 1 (zSeq k)) (err5bP.trueBarrierCon (zSeq k))
        (err5bP.trueBarrierJac (zSeq k)) (dBarSeq k) (1 / 4) := by
      rw [hdm_val]; positivity
    set dm := modelRed (err5bP.trueBarrierGrad 1 (zSeq k)) (err5bP.trueBarrierCon (zSeq k))
      (err5bP.trueBarrierJac (zSeq k)) (dBarSeq k) (1 / 4)
    have hbranch1 : (1 - p.etaPhi) * xiD * dm /
        (4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS 1 * (dm + xiD * epsD ^ 2)) < 1 := by
      rw [hxi1, show p.etaPhi = 1 / 2 from rfl]
      rw [div_lt_one (by positivity)]; nlinarith [hdm_pos, mul_nonneg hxiD.le (sq_nonneg epsD)]
    have halphaBar : min ((1 - p.etaPhi) * xiD * dm /
        (4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS 1 * (dm + xiD * epsD ^ 2))) 1 =
        (1 - p.etaPhi) * xiD * dm /
        (4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS 1 * (dm + xiD * epsD ^ 2)) := min_eq_left hbranch1.le
    have halphaBar_pos : 0 < (1 - p.etaPhi) * xiD * dm /
        (4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS 1 * (dm + xiD * epsD ^ 2)) := by
      rw [hxi1, show p.etaPhi = 1 / 2 from rfl]; positivity
    have hmax_src : 1 < 4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS (1 / 4) * (dm + xiD * epsD ^ 2) /
        ((1 - p.etaPhi) * xiD * dm) := by
      rw [hxiBar, show p.etaPhi = 1 / 2 from rfl]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hdm_pos, hxiD_lt, mul_nonneg hxiD.le (sq_nonneg epsD)]
    have hrho_eq : max (4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS (1 / 4) * (dm + xiD * epsD ^ 2) /
        ((1 - p.etaPhi) * xiD * dm)) (1 : ℝ)⁻¹ =
        4 * xiTwo (1 / 2) (1 / 2) 1 p.etaS (1 / 4) * (dm + xiD * epsD ^ 2) /
        ((1 - p.etaPhi) * xiD * dm) := by
      rw [inv_one]; exact max_eq_left hmax_src.le
    refine ⟨hdm_pos, by dsimp only; rw [halphaBar]; exact halphaBar_pos,
      by dsimp only; rw [halphaBar]; exact hbranch1, ?_⟩
    dsimp only
    rw [halphaBar, hrho_eq, hxi1, hxiBar, epsk_def, show p.etaPhi = 1 / 2 from rfl,
      show p.zeta = 1 / 10 from rfl, show ε.epsF = 1 from rfl, show ε.epsC = 1 from rfl]
    have hsrc_pos : 0 < 4 * (4 + 2 * (1 / 10 : ℝ)) * (1 * 1 + 1) / (1 / 2 : ℝ) *
        (4 * (1 / 2 : ℝ) * (dm + xiD * epsD ^ 2) / ((1 - 1 / 2 : ℝ) * xiD * dm)) := by
      positivity
    have h4 : 4 * (4 + 2 * (1 / 10 : ℝ)) * (1 * 1 + 1) /
        (((1 - 1 / 2 : ℝ) * xiD * dm / (4 * 2 * (dm + xiD * epsD ^ 2))) * (1 / 2 : ℝ)) =
        4 * (4 * (4 + 2 * (1 / 10 : ℝ)) * (1 * 1 + 1) / (1 / 2 : ℝ) *
          (4 * (1 / 2 : ℝ) * (dm + xiD * epsD ^ 2) / ((1 - 1 / 2 : ℝ) * xiD * dm))) := by
      field_simp; ring
    rw [h4]; linarith only [hsrc_pos]

end StepThreshold

end

end Papers.arxiv_2502_11302
