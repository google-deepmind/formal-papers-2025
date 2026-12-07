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

public import Papers.arxiv_2502_11302.MainConvergence

/-!
# Asymptotic KKT Residual Link and Post-Theorem Consequences (`arXiv:2502.11302v1`)

Formalizes the asymptotic KKT residual relation `(22)` (`body.tex:254-258`) and the
three post-`Theorem 1` stationarity observations (`body.tex:1034-1044`):
iteration-independent square-root bounds when `Δm̄_k(d̄_k, τ̄_k) ≤ max(ρ_{k,1}, ρ_{k,2})`,
uniform norm boundedness of `{d_k}`, and uniform reciprocal step-size control on `(α_k^{max})⁻¹`.

## Main declarations

- Asymptotic KKT residual link (`(22)`): `tendsto_jt_con_zero_of_delta_m`,
  `kkt_residual_sq_le_delta_m`, `tendsto_kkt_residual_zero_of_delta_m`.
- Post-theorem consequences (`body.tex:1034-1044`): `sqrt_le_of_le_add_mul_sqrt`,
  `delta_m_sqrt_le_of_le_max_rhoOne_rhoTwo`, `exists_dSeq_norm_le`,
  `exists_inv_alphaMaxSeq_le`.

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`), `body.tex:254-258`
  (`(22)`) and `body.tex:1034-1044` (post-`Theorem 1` consequences).

## Formalization notes

* Reciprocal fraction-to-the-boundary bound (`body.tex:1043`, `README.md#formalization-notes`):
  `(alphaMaxSeq k)⁻¹ ≤ max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖)` accounts for the `α_k^{max} = 1`
  branch when `‖d_k^s‖` is small.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Asymptotic Stationarity Link (`(22)`) -/

section AimConsequences

variable {n q : ℕ} {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams}
  {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- Without singular-value lower bounds, vanishing true model reduction `Δm̄_k(d̄_k, τ̄_k) → 0`
implies vanishing gradient-infeasibility norm `‖J̄_kᵀ c̄_k‖ → 0`. -/
theorem tendsto_jt_con_zero_of_delta_m
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hlim : Tendsto (fun k ↦ modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖) atTop (𝓝 0) := by
  obtain ⟨xiThree, _, h3, _, hdm⟩ := delta_m_1 hErr hBnd hS hRun
  have hsq : Tendsto (fun k ↦
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hlim.const_mul xiThree⁻¹)
    have h1 := (hdm k).1
    have hu_nn : 0 ≤ tauBarSeq k * ‖uBarSeq k‖ ^ 2 :=
      mul_nonneg (hRun.tauBarSeq_nonneg k) (sq_nonneg _)
    have h2 : xiThree *
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
      nlinarith only [h1, hu_nn, h3]
    exact (le_inv_mul_iff₀ h3).mpr h2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Eventual linear control of the squared barrier KKT residual
`‖ḡ_k + J̄_kᵀ ȳ_{k+1}‖^2 + ‖c̄_k‖^2` by the true model reduction `Δm̄_k(d̄_k, τ̄_k)`. -/
theorem kkt_residual_sq_le_delta_m
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (C : ℝ), 0 < C ∧ ∀ k, kJ ≤ k →
      ‖P.trueBarrierGrad μ (zSeq k) +
          (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ^ 2 +
        ‖P.trueBarrierCon (zSeq k)‖ ^ 2 ≤
      C * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
  obtain ⟨κW, hκW, hW⟩ := hBnd.bdd_norm
  obtain ⟨xiD, hxiD, hdBar⟩ := dBar_sq_le_delta_m hErr hBnd hS hSig hRun
  obtain ⟨xiThree, _, h3, _, hdm⟩ := delta_m_1 hErr hBnd hS hRun
  obtain ⟨hq, kJ, γ, _, _, hγ_gt, _, _, hkJ⟩ := sigmaJ_bounds_of_assumptionSigmaJ hErr hSig
  let γBar := γ - ε.epsJ
  have hγBar : 0 < γBar := sub_pos.mpr hγ_gt
  let C := κW ^ 2 * xiD⁻¹ + (γBar ^ 2 * xiThree)⁻¹
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨kJ, C, hC, fun k hk ↦ ?_⟩
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  have hdual_eq : P.trueBarrierGrad μ (zSeq k) +
      (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1)) =
      -(WSeq k).toEuclideanLin (dBarSeq k) := by
    have h1 := (hRun.newton_step_true k).1
    calc P.trueBarrierGrad μ (zSeq k) +
          (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))
        = P.trueBarrierGrad μ (zSeq k) + ((WSeq k).toEuclideanLin (dBarSeq k) +
            (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))) -
            (WSeq k).toEuclideanLin (dBarSeq k) := by abel
      _ = P.trueBarrierGrad μ (zSeq k) + (-P.trueBarrierGrad μ (zSeq k)) -
            (WSeq k).toEuclideanLin (dBarSeq k) := by rw [h1]
      _ = -(WSeq k).toEuclideanLin (dBarSeq k) := by abel
  have hdual_le : ‖P.trueBarrierGrad μ (zSeq k) +
      (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ^ 2 ≤
      (κW ^ 2 * xiD⁻¹) * dm := by
    have hn : ‖P.trueBarrierGrad μ (zSeq k) +
        (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ≤ κW * ‖dBarSeq k‖ := by
      rw [hdual_eq, norm_neg]
      exact (Matrix.l2_opNorm_mulVec (WSeq k) (dBarSeq k)).trans
        (mul_le_mul_of_nonneg_right (hW k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hd_le : ‖dBarSeq k‖ ^ 2 ≤ xiD⁻¹ * dm := (le_inv_mul_iff₀ hxiD).mpr (hdBar k)
    calc ‖P.trueBarrierGrad μ (zSeq k) +
            (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ^ 2
        ≤ (κW * ‖dBarSeq k‖) ^ 2 := hsq
      _ = κW ^ 2 * ‖dBarSeq k‖ ^ 2 := mul_pow _ _ 2
      _ ≤ κW ^ 2 * (xiD⁻¹ * dm) := mul_le_mul_of_nonneg_left hd_le (sq_nonneg _)
      _ = (κW ^ 2 * xiD⁻¹) * dm := by ring
  have hcon_le : ‖P.trueBarrierCon (zSeq k)‖ ^ 2 ≤ (γBar ^ 2 * xiThree)⁻¹ * dm := by
    have hsing : γBar * ‖P.trueBarrierCon (zSeq k)‖ ≤
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ :=
      (mul_le_mul_of_nonneg_right (hkJ k hk).2.1 (norm_nonneg _)).trans
        (minRowSingularValue_mul_norm_le_norm_transpose_apply hq (P.trueBarrierJac (zSeq k))
          (P.trueBarrierCon (zSeq k)))
    have hsq := pow_le_pow_left₀ (mul_nonneg hγBar.le (norm_nonneg _)) hsing 2
    have hu_nn : 0 ≤ tauBarSeq k * ‖uBarSeq k‖ ^ 2 :=
      mul_nonneg (hRun.tauBarSeq_nonneg k) (sq_nonneg _)
    have hjt : xiThree *
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤ dm := by
      have h1 := (hdm k).1; dsimp only [dm]; nlinarith only [h1, hu_nn, h3]
    have hprod : (γBar ^ 2 * xiThree) * ‖P.trueBarrierCon (zSeq k)‖ ^ 2 ≤ dm := by
      calc (γBar ^ 2 * xiThree) * ‖P.trueBarrierCon (zSeq k)‖ ^ 2
          = xiThree * (γBar * ‖P.trueBarrierCon (zSeq k)‖) ^ 2 := by ring
        _ ≤ xiThree *
              ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq h3.le
        _ ≤ dm := hjt
    exact (le_inv_mul_iff₀ (mul_pos (sq_pos_of_pos hγBar) h3)).mpr hprod
  dsimp only [C, dm] at *
  linarith only [hdual_le, hcon_le]

/-- Under `AssumptionErr0`, `AssumptionBounded`, `AssumptionSBounded`, `AssumptionSigmaJ`, and
`IsAlgoRun`, vanishing true model reduction `Δm̄_k(d̄_k, τ̄_k) → 0` implies vanishing Euclidean norm
of the stacked true barrier KKT residual `[ḡ_k + J̄_kᵀ ȳ_{k+1}; c̄_k]`. -/
theorem tendsto_kkt_residual_zero_of_delta_m
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hlim : Tendsto (fun k ↦ modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Real.sqrt (‖P.trueBarrierGrad μ (zSeq k) +
        (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ^ 2 +
      ‖P.trueBarrierCon (zSeq k)‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨kJ, C, _, hC⟩ := kkt_residual_sq_le_delta_m hErr hBnd hS hSig hRun
  have hsq : Tendsto (fun k ↦ ‖P.trueBarrierGrad μ (zSeq k) +
        (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))‖ ^ 2 +
      ‖P.trueBarrierCon (zSeq k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.mpr ⟨kJ, hC⟩) (by simpa using hlim.const_mul C)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq

end AimConsequences

/-! ### 2. Post-Theorem Stationarity Consequences (`body.tex:1034-1044`) -/

section PostTheoremConsequences

private lemma le_fold_max_init (m : ℕ) (B : ℝ) (f : ℕ → ℝ) :
    B ≤ (Finset.range m).fold max B f := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.range_add_one, Finset.fold_insert (by simp)]
      exact le_max_of_le_right ih

private lemma le_fold_max_of_lt (m : ℕ) (B : ℝ) (f : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    f j ≤ (Finset.range m).fold max B f := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
      rw [Finset.range_add_one, Finset.fold_insert (by simp)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (ih hlt).trans (le_max_right _ _)
      · exact le_max_left _ _

variable {n q : ℕ} {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams}
  {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- Explicit quadratic-root bound: if `0 ≤ dm`, `0 ≤ c1`, and `dm ≤ c1 + c2 * √dm`, then
`√dm ≤ (c2 + √(c2^2 + 4 c1)) / 2`. -/
theorem sqrt_le_of_le_add_mul_sqrt {dm c1 c2 : ℝ} (hdm : 0 ≤ dm) (hc1 : 0 ≤ c1)
    (h : dm ≤ c1 + c2 * Real.sqrt dm) :
    Real.sqrt dm ≤ (c2 + Real.sqrt (c2 ^ 2 + 4 * c1)) / 2 := by
  have hdisc : 0 ≤ c2 ^ 2 + 4 * c1 := by positivity
  have hsq : (Real.sqrt dm - c2 / 2) ^ 2 ≤ (Real.sqrt (c2 ^ 2 + 4 * c1) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hdisc]
    have h1 : (Real.sqrt dm) ^ 2 = dm := Real.sq_sqrt hdm
    nlinarith only [h, h1]
  have habs : |Real.sqrt dm - c2 / 2| ≤ Real.sqrt (c2 ^ 2 + 4 * c1) / 2 :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity))
  linarith [(abs_le.mp habs).2]

/-- Iteration-independent bound on `√(Δm̄_k(d̄_k, τ̄_k))` whenever
`Δm̄_k(d̄_k, τ̄_k) ≤ max(ρ_{k,1}, ρ_{k,2})`. -/
theorem delta_m_sqrt_le_of_le_max_rhoOne_rhoTwo
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    {xiD epsD gSup JSup : ℝ} (hxiD : 0 < xiD) (hepsD : 0 < epsD) (hgSup : 0 < gSup)
    (hJSup : 0 < JSup) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ k : ℕ,
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
        max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
          (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k) →
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
        c1 + c2 * Real.sqrt (modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) ∧
      Real.sqrt (modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) ≤
        (c2 + Real.sqrt (c2 ^ 2 + 4 * c1)) / 2 := by
  have hp := hRun.params_inRange
  have h1 : 0 < 1 - p.etaPhi := sub_pos.mpr hp.etaPhi_lt_one
  have htau0 : 0 < tauSeq 0 := hRun.tauSeq_pos hBnd 0
  let r := max (p.etaPhi / (1 - p.etaPhi)) 1
  have hr : 0 < r := lt_max_of_lt_right zero_lt_one
  let em11 := emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC
  let em12 := emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ
  let em21 := emTwoOneFormula (tauSeq 0) gSup JSup epsD
  let em22 := emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup
  have hem11 : 0 < em11 := by
    dsimp only [em11]; rw [emOneOneFormula_def]
    have hε := hErr.pos_noise
    positivity [htau0, hε.2.1, hε.2.2.1, hε.2.2.2]
  have hem21 : 0 < em21 := by
    dsimp only [em21]; rw [emTwoOneFormula_def]; positivity
  have hem12 : 0 < em12 := by
    dsimp only [em12]; rw [emOneTwoFormula_def]
    have hε := hErr.pos_noise
    positivity [htau0, hε.2.1, hε.2.2.2]
  have hem22 : 0 < em22 := by
    dsimp only [em22]; rw [emTwoTwoFormula_def]
    exact mul_pos (lt_max_of_lt_left htau0) hgSup
  let c1 := 2 * (r * em11 + em21)
  let c2 := 2 * (Real.sqrt xiD)⁻¹ * (r * em12 + em22)
  refine ⟨c1, c2, by dsimp only [c1]; positivity, by dsimp only [c2]; positivity, fun k hle ↦ ?_⟩
  let dm := modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
    (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)
  have hdm_nn : 0 ≤ dm := dm_true_nonneg hBnd hRun k
  have hr1 : rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k ≤
      c1 + c2 * Real.sqrt dm := by
    rw [rhoOneFormula_def]; dsimp only [c1, c2, em11, em12, em21, em22]
    have hm1 := mul_le_mul_of_nonneg_right (le_max_left (p.etaPhi / (1 - p.etaPhi)) 1) hem11.le
    have hm2 := mul_le_mul_of_nonneg_right (le_max_left (p.etaPhi / (1 - p.etaPhi)) 1) hem12.le
    have hm3 := mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr (Real.sqrt_nonneg xiD))
    have hm4 := mul_le_mul_of_nonneg_right hm3 (Real.sqrt_nonneg dm)
    change 2 * ((p.etaPhi / (1 - p.etaPhi)) * em11 + em21 +
      (Real.sqrt xiD)⁻¹ * ((p.etaPhi / (1 - p.etaPhi)) * em12 + em22) * Real.sqrt dm) ≤
      2 * (r * em11 + em21) + 2 * (Real.sqrt xiD)⁻¹ * (r * em12 + em22) * Real.sqrt dm
    nlinarith only [hm1, hm4, Real.sqrt_nonneg xiD, Real.sqrt_nonneg dm]
  have hr2 : rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k ≤
      c1 + c2 * Real.sqrt dm := by
    rw [rhoTwoFormula_def]; dsimp only [c1, c2, em11, em12, em21, em22]
    have hm1 := mul_le_mul_of_nonneg_right (le_max_right (p.etaPhi / (1 - p.etaPhi)) 1) hem11.le
    have hm2 := mul_le_mul_of_nonneg_right (le_max_right (p.etaPhi / (1 - p.etaPhi)) 1) hem12.le
    have hm3 := mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr (Real.sqrt_nonneg xiD))
    have hm4 := mul_le_mul_of_nonneg_right hm3 (Real.sqrt_nonneg dm)
    change 2 * (em11 + em21 + (Real.sqrt xiD)⁻¹ * (em12 + em22) * Real.sqrt dm) ≤
      2 * (r * em11 + em21) + 2 * (Real.sqrt xiD)⁻¹ * (r * em12 + em22) * Real.sqrt dm
    nlinarith only [hm1, hm4, Real.sqrt_nonneg xiD, Real.sqrt_nonneg dm]
  have hlin : dm ≤ c1 + c2 * Real.sqrt dm := hle.trans (max_le hr1 hr2)
  exact ⟨hlin, sqrt_le_of_le_add_mul_sqrt hdm_nn (by dsimp only [c1]; positivity) hlin⟩

/-- Uniform norm boundedness of the noisy search directions `{d_k}` and slack components `{d_k^s}`
for all `k ∈ ℕ` under `AssumptionErr0`, `AssumptionBounded`, `AssumptionSBounded`,
`AssumptionSigmaJ`, and `IsAlgoRun`. -/
theorem exists_dSeq_norm_le
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ dSup : ℝ, 0 < dSup ∧ ∀ k : ℕ, ‖dSeq k‖ ≤ dSup ∧ ‖primalS (dSeq k)‖ ≤ dSup := by
  obtain ⟨cISup, sSup, JSup, hcI, hs, hJ, hv⟩ := vBar_bnd_uniform hErr hS hRun
  obtain ⟨σW, gSup, κW, JSup2, cISup2, sSup2, hσW, hg, hκW, hJ2, hcI2, hs2, hu⟩ :=
    uBar_bnd hErr hBnd hS hRun
  obtain ⟨kJ, epsD, hepsD, hd⟩ := exists_pos_ub_epskd hErr hBnd hS hSig hRun
  let Btail := p.omega * JSup * (cISup + sSup) +
    uBarBoundFormula σW gSup κW p.omega JSup2 cISup2 sSup2 + epsD
  have hBtail_pos : 0 < Btail := by
    have hu_nn := uBarBoundFormula_nonneg hσW.le hg.le hκW.le hRun.params_inRange.omega_pos.le
      hJ2.le hcI2.le hs2.le
    have hv_pos : 0 < p.omega * JSup * (cISup + sSup) := by
      positivity [hRun.params_inRange.omega_pos]
    dsimp only [Btail]; linarith only [hv_pos, hu_nn, hepsD]
  let dSup := (Finset.range kJ).fold max Btail (fun j ↦ ‖dSeq j‖)
  have hB_le : Btail ≤ dSup := le_fold_max_init kJ Btail (fun j ↦ ‖dSeq j‖)
  refine ⟨dSup, hBtail_pos.trans_le hB_le, fun k ↦ ?_⟩
  have hdk : ‖dSeq k‖ ≤ dSup := by
    rcases lt_or_ge k kJ with hlt | hge
    · exact le_fold_max_of_lt kJ Btail (fun j ↦ ‖dSeq j‖) hlt
    · have hdBar_eq : dBarSeq k = vBarSeq k + uBarSeq k := by
        rw [hRun.u_bar_eq k, tangStep_def]; abel
      have hdBar_le : ‖dBarSeq k‖ ≤ p.omega * JSup * (cISup + sSup) +
          uBarBoundFormula σW gSup κW p.omega JSup2 cISup2 sSup2 := by
        rw [hdBar_eq]; exact (norm_add_le _ _).trans (add_le_add (hv k) (hu k))
      have hd_le : ‖dSeq k‖ ≤ ‖dBarSeq k‖ + epsD := by
        have htri := norm_sub_le (dBarSeq k) (dBarSeq k - dSeq k)
        rw [sub_sub_cancel] at htri
        exact htri.trans (add_le_add le_rfl (hd k hge))
      exact (hd_le.trans (by dsimp only [Btail]; linarith only [hdBar_le])).trans hB_le
  have hps : ‖primalS (dSeq k)‖ ≤ ‖dSeq k‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_primal (dSeq k)]; linarith [sq_nonneg ‖primalX (dSeq k)‖]
  exact ⟨hdk, hps.trans hdk⟩

/-- Uniform reciprocal step-size bound `(α_k^{max})⁻¹ ≤ max 1 (η_s⁻¹ ‖d_k^s‖) ≤ max 1 (η_s⁻¹ dSupS)`
for all `k ∈ ℕ` under `AssumptionErr0`, `AssumptionBounded`, `AssumptionSBounded`,
`AssumptionSigmaJ`, and `IsAlgoRun`. -/
theorem exists_inv_alphaMaxSeq_le
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ dSupS : ℝ, 0 < dSupS ∧ ∀ k : ℕ,
      (alphaMaxSeq k)⁻¹ ≤ max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖) ∧
      max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖) ≤ max 1 (p.etaS⁻¹ * dSupS) := by
  obtain ⟨dSup, hdSup, hd⟩ := exists_dSeq_norm_le hErr hBnd hS hSig hRun
  have hp := hRun.params_inRange
  refine ⟨dSup, hdSup, fun k ↦ ?_⟩
  have hmax_eq := (isFracToBoundary_iff hp.etaS_pos (hRun.s_pos k) (primalS (dSeq k))
    (alphaMaxSeq k)).mp (hRun.alpha_max_spec k)
  have hinv : (alphaMaxSeq k)⁻¹ ≤ max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖) := by
    rw [hmax_eq]
    simpa [div_eq_inv_mul] using inv_fracToBoundaryBound_le hp.etaS_pos (primalS (dSeq k))
  exact ⟨hinv, max_le_max_left 1
    (mul_le_mul_of_nonneg_left (hd k).2 (inv_nonneg.mpr hp.etaS_pos.le))⟩

end PostTheoremConsequences

end

end Papers.arxiv_2502_11302
