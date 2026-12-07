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

public import Papers.arxiv_2502_11302.NormalStepEstimates

/-!
# Uniform Normal-Step Perturbation Bound, Zero-Noise Limits, and `Fin 2` Witness

Formalizes the uniform tail bound `norm_vBar_sub_v_le` / `exists_ub_epskv`
(`Lemma 4.5`), zero-noise limit theorems (`tendsto_epsVFormula_zero*`), and an
active `Fin 2` `IsAlgoRun` witness (`exists_normalStep_witness_fin2`).

## Main declarations

- `norm_vBar_sub_v_le`, `exists_ub_epskv`.
- `tendsto_epsVFormula_zero`, `tendsto_epsVFormula_zero_within`.
- `exists_normalStep_witness_fin2`.

## Source correspondence

* `body.tex`, `Lemma 4.5` (`body.tex:409-513`).

## Formalization notes

* `Assumption 4.1` is stated in `body.tex:409`, yet
  `Lemma 4.5` does not depend on `W_k`, `d_k`, or `u_k`; we generalize away
  unused `AssumptionBounded`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section NormalStepTail

variable {n q : ℕ}

/-- **Uniform normal-step perturbation bound**: under `AssumptionErr0`, `AssumptionSBounded`,
`AssumptionSigmaJ`, and `IsAlgoRun`, for all sufficiently large iterations `k ≥ k_J`,
`‖v̄_k - v_k‖ ≤ epsVFormula ω cISup sSup JSup σ̄_J σ_J ε_c ε_J`. -/
theorem norm_vBar_sub_v_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
    {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq) (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (cISup sSup JSup σBarJ σJ : ℝ),
      0 < cISup ∧ 0 < sSup ∧ 0 < JSup ∧ 0 < σBarJ ∧ 0 < σJ ∧
      ∀ k, kJ ≤ k → ‖vBarSeq k - vSeq k‖ ≤
        epsVFormula p.omega cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ := by
  obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨_, JSup, _, hJ_pos, hBnd⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  obtain ⟨_, kJ, _, σBarJ, σJ, _, hσBar_pos, hσ_pos, hkJ⟩ :=
    sigmaJ_bounds_of_assumptionSigmaJ hErr hSig
  refine ⟨kJ, cISup, sSup, JSup, σBarJ, σJ, hcI_pos, hs_pos, hJ_pos, hσBar_pos, hσ_pos,
    fun k hk ↦ ?_⟩
  obtain ⟨_, _, hGBar_pd, hG_pd, hGBar_inv, hG_inv⟩ := hkJ k hk
  exact norm_vBar_sub_v_le_of_bounds hErr hRun.params_inRange.omega_pos hcI hs
    (fun j ↦ (hBnd j).2) (hErr.iter_mem k) (hRun.normal_step k) (hRun.normal_step_true k)
    hG_pd hGBar_pd hG_inv hGBar_inv

/-- Existential tail bound `∃ k_J, ∃ ε_v ≥ 0, ∀ k ≥ k_J, ‖v̄_k - v_k‖ ≤ ε_v`. -/
theorem exists_ub_epskv {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
    {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq) (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsV : ℝ), 0 ≤ epsV ∧ ∀ k, kJ ≤ k → ‖vBarSeq k - vSeq k‖ ≤ epsV := by
  obtain ⟨kJ, cISup, sSup, JSup, σBarJ, σJ, hcI, hs, hJ, _, _, hbound⟩ :=
    norm_vBar_sub_v_le hErr hS hSig hRun
  exact ⟨kJ, epsVFormula p.omega cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ,
    epsVFormula_nonneg hRun.params_inRange.omega_pos.le hcI.le hs.le hJ.le
      hErr.pos_noise.2.2.1.le hErr.pos_noise.2.2.2.le, hbound⟩

private lemma cAt_const (a : ℝ) : ContinuousAt (fun _ : ℝ × ℝ ↦ a) (0, 0) := continuousAt_const
private lemma cAt_add {f g : ℝ × ℝ → ℝ} (hf : ContinuousAt f (0, 0))
    (hg : ContinuousAt g (0, 0)) : ContinuousAt (fun e ↦ f e + g e) (0, 0) := hf.add hg
private lemma cAt_mul {f g : ℝ × ℝ → ℝ} (hf : ContinuousAt f (0, 0))
    (hg : ContinuousAt g (0, 0)) : ContinuousAt (fun e ↦ f e * g e) (0, 0) := hf.mul hg
private lemma cAt_max {f g : ℝ × ℝ → ℝ} (hf : ContinuousAt f (0, 0))
    (hg : ContinuousAt g (0, 0)) : ContinuousAt (fun e ↦ max (f e) (g e)) (0, 0) := hf.max hg

/-- Zero-noise limit `epsVFormula → 0` as `(ε_c, ε_J) → (0, 0)` for fixed `0 < γ`. -/
theorem tendsto_epsVFormula_zero {ω cISup sSup JSup γ : ℝ} (hγ : 0 < γ) :
    Tendsto
      (fun e : ℝ × ℝ ↦ epsVFormula ω cISup sSup JSup (((γ - e.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2)
      (𝓝 (0, 0)) (𝓝 0) := by
  have h1 : ContinuousAt (fun e : ℝ × ℝ ↦ e.1) (0, 0) := continuousAt_fst
  have h2 : ContinuousAt (fun e : ℝ × ℝ ↦ e.2) (0, 0) := continuousAt_snd
  have hne : ((fun e : ℝ × ℝ ↦ (γ - e.2) ^ 2) (0, 0)) ≠ 0 := by
    simpa only [sub_zero] using pow_ne_zero 2 hγ.ne'
  have hσ : ContinuousAt (fun e : ℝ × ℝ ↦ ((γ - e.2) ^ 2)⁻¹) (0, 0) :=
    ((continuousAt_const.sub h2).pow 2).inv₀ hne
  have hgram := cAt_mul h2 (cAt_add h2 (cAt_const (2 * JSup)))
  have hgErr := cAt_add (cAt_mul (cAt_const JSup) h1)
    (cAt_mul (cAt_add (cAt_const (cISup + sSup)) h1) h2)
  have hT1 := cAt_mul (cAt_mul (cAt_const ((γ ^ 2)⁻¹ ^ 2)) (cAt_add (cAt_const JSup) h2))
    (cAt_add (cAt_add (cAt_add (cAt_mul (cAt_mul (cAt_mul (cAt_const ω)
      (cAt_add (cAt_const JSup) h2)) (cAt_add (cAt_const (cISup + sSup)) h1)) hgram)
      (cAt_mul (cAt_const (2 * JSup)) h1))
      (cAt_mul (cAt_add (cAt_const (cISup + sSup)) h1) h2))
      (cAt_mul (cAt_add (cAt_const (cISup + sSup)) h1) hgram.sqrt))
  have hT2 := cAt_mul (cAt_mul (cAt_const ω) hσ.sqrt) (cAt_add hgErr
    (cAt_mul (cAt_mul (cAt_add (cAt_const (JSup * (cISup + sSup))) hgErr)
      (cAt_const (Real.sqrt (γ ^ 2)⁻¹))) hgram.sqrt))
  have hmax : ContinuousAt (fun e : ℝ × ℝ ↦
      epsVFormula ω cISup sSup JSup (((γ - e.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2) (0, 0) := by
    simpa only [epsVFormula_def] using cAt_max
      (cAt_add (cAt_mul (cAt_mul (cAt_mul h2 (cAt_const ω)) hσ.sqrt)
        (cAt_const (JSup * (cISup + sSup))))
        (cAt_mul (cAt_add (cAt_const JSup) h2) (cAt_add hT1 hT2)))
      (cAt_mul (cAt_const ω) hgErr)
  simpa only [epsVFormula_def, mul_zero, add_zero, zero_mul, Real.sqrt_zero, max_self] using
    hmax.tendsto

/-- Restricted zero-noise limit `epsVFormula → 0` as `(ε_c, ε_J) ↘ (0, 0)` on
`(0, ∞) × (0, ∞)`. -/
theorem tendsto_epsVFormula_zero_within {ω cISup sSup JSup γ : ℝ} (hγ : 0 < γ) :
    Tendsto
      (fun e : ℝ × ℝ ↦ epsVFormula ω cISup sSup JSup (((γ - e.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2)
      (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, 0)) (𝓝 0) :=
  (tendsto_epsVFormula_zero hγ).mono_left nhdsWithin_le_nhds

end NormalStepTail

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix m m ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]

/-! ### 3. Concrete `Fin 2` Witness -/

section Witnesses

private def wProblem : NlpProblem 2 2 := { fBar0 := fun _ ↦ 0, cBarI := fun _ ↦ 0 }
private def wOracle : NoisyOracle 2 2 :=
  { f0 := fun _ ↦ 0, g0 := fun _ ↦ 0, cI := fun _ ↦ 0, JI := fun _ ↦ 1 }
private def wNoise : NoiseBounds := ⟨1, 1, 1, 9 / 8⟩
private def wParams : AlgoParams := ⟨1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 10⟩
private def wZSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  fun k ↦ mkPrimal (-(k : ℝ) • onesVec 2) (onesVec 2)
private def wVSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  fun _ ↦ mkPrimal (-(1 / 2 : ℝ) • onesVec 2) (-(1 / 2 : ℝ) • onesVec 2)
private def wW0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  hessianBlock 1 (diagMat (onesVec 2))
private def wDSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun _ ↦ mkPrimal (-onesVec 2) 0
private def wVBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun _ ↦ mkPrimal 0 (-onesVec 2)
private def wTauBarSeq : ℕ → ℝ := Nat.rec
  (tauStep wParams.sigma wParams.deltaTau wParams.tauNegOne (wProblem.trueBarrierGrad 1 (wZSeq 0))
    (wProblem.trueBarrierCon (wZSeq 0)) (wProblem.trueBarrierJac (wZSeq 0)) wW0 (wVBarSeq 0) 0
    (wVBarSeq 0))
  (fun k prev ↦ tauStep wParams.sigma wParams.deltaTau prev
    (wProblem.trueBarrierGrad 1 (wZSeq (k + 1))) (wProblem.trueBarrierCon (wZSeq (k + 1)))
    (wProblem.trueBarrierJac (wZSeq (k + 1))) wW0 (wVBarSeq (k + 1)) 0 (wVBarSeq (k + 1)))

private lemma w_trueGrad0 (x : EuclideanSpace ℝ (Fin 2)) : wProblem.trueGrad0 x = 0 := by
  rw [NlpProblem.trueGrad0_def]; exact (hasGradientAt_const x (0 : ℝ)).gradient
private lemma w_trueJacI (x : EuclideanSpace ℝ (Fin 2)) : wProblem.trueJacI x = 0 := by
  have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x = 0 :=
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x).fderiv
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply]
  change (fderiv ℝ wProblem.cBarI x (EuclideanSpace.single j (1 : ℝ))).ofLp i = 0
  rw [show wProblem.cBarI = fun _ ↦ 0 from rfl, hfd]; rfl
private lemma w_norm_ones : ‖onesVec 2‖ = Real.sqrt 2 := by simpa using norm_onesVec 2
private lemma w_W0_apply (w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : wW0.toEuclideanLin w = w := by
  ext (i | i)
  · change (hessianBlock 1 (diagMat (onesVec 2)) *ᵥ w.ofLp) (Sum.inl i) = w.ofLp (Sum.inl i)
    rw [hessianBlock_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
    rfl
  · change (hessianBlock 1 (diagMat (onesVec 2)) *ᵥ w.ofLp) (Sum.inr i) = w.ofLp (Sum.inr i)
    simp [hessianBlock_def, Matrix.fromBlocks_mulVec, diagMat_def, Matrix.mulVec_diagonal]
private lemma w_diag_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (diagMat (onesVec 2)).toEuclideanLin v = v := by ext i; simp [diagMat_toEuclideanLin_apply]
private lemma w_J_eq (k : ℕ) : wOracle.barrierJac (wZSeq k) = combinedJac 1 (onesVec 2) := by
  rw [NoisyOracle.barrierJac_def, wZSeq, primalS_mkPrimal]; rfl
private lemma w_JBar_eq (k : ℕ) :
    wProblem.trueBarrierJac (wZSeq k) = combinedJac 0 (onesVec 2) := by
  rw [NlpProblem.trueBarrierJac_def, wZSeq, primalX_mkPrimal, primalS_mkPrimal, w_trueJacI]
private lemma w_c_eq (k : ℕ) : wOracle.barrierCon (wZSeq k) = onesVec 2 := by
  rw [NoisyOracle.barrierCon_def]; simp [wOracle, wZSeq]
private lemma w_cBar_eq (k : ℕ) : wProblem.trueBarrierCon (wZSeq k) = onesVec 2 := by
  rw [NlpProblem.trueBarrierCon_def]; simp [wProblem, wZSeq]
private lemma w_Jt_e : (combinedJac 1 (onesVec 2))ᵀ.toEuclideanLin (onesVec 2) =
    mkPrimal (onesVec 2) (onesVec 2) := by
  rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_one, toEuclideanLin_one_apply,
    w_diag_apply]
private lemma w_J_app (a b : EuclideanSpace ℝ (Fin 2)) :
    (combinedJac 1 (onesVec 2)).toEuclideanLin (mkPrimal a b) = a + b := by
  rw [combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, toEuclideanLin_one_apply,
    w_diag_apply]
private lemma w_JtBar_e : (combinedJac 0 (onesVec 2))ᵀ.toEuclideanLin (onesVec 2) =
    mkPrimal (0 : EuclideanSpace ℝ (Fin 2)) (onesVec 2) := by
  rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
    w_diag_apply]

private lemma w_err0 :
    AssumptionErr0 wProblem wOracle wNoise Set.univ (fun k ↦ primalX (wZSeq k)) :=
  { iter_mem := fun _ ↦ trivial, isOpen_X := isOpen_univ, convex_X := convex_univ,
    contDiff_fBar0 := contDiffOn_const, contDiff_cBarI := contDiffOn_const,
    bddBelow_fBar0 := ⟨0, fun _ _ ↦ le_rfl⟩,
    bdd_cBarI := ⟨1, one_pos, fun _ _ ↦ by simp [wProblem]⟩,
    bdd_trueGrad0 := ⟨1, one_pos, fun x _ ↦ by rw [w_trueGrad0 x, norm_zero]; exact zero_le_one⟩,
    bdd_trueJacI := ⟨1, one_pos, fun x _ ↦ by rw [w_trueJacI x, norm_zero]; exact zero_le_one⟩,
    lipschitz_trueGrad0 := ⟨1, one_pos, fun x _ y _ ↦ by
      rw [w_trueGrad0 x, w_trueGrad0 y, sub_self, norm_zero]; positivity⟩,
    lipschitz_trueJacI := ⟨1, one_pos, fun x _ y _ ↦ by
      rw [w_trueJacI x, w_trueJacI y, sub_self, norm_zero]; positivity⟩,
    pos_noise := ⟨by norm_num [wNoise], by norm_num [wNoise], by norm_num [wNoise],
      by norm_num [wNoise]⟩,
    err_f0 := fun _ _ ↦ by simp [wProblem, wOracle, wNoise],
    err_g0 := fun x _ ↦ by rw [w_trueGrad0 x]; simp [wOracle, wNoise],
    err_cI := fun _ _ ↦ by simp [wProblem, wOracle, wNoise],
    err_JI := fun x _ ↦ by
      rw [w_trueJacI x, zero_sub, norm_neg]
      change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ wNoise.epsJ
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; norm_num [wNoise] }

private lemma w_normal_noisy (k : ℕ) :
    IsNormalTRStep (wOracle.barrierJac (wZSeq k)) (wOracle.barrierCon (wZSeq k)) wParams.omega
      (wVSeq k) := by
  rw [w_J_eq k, w_c_eq k, isNormalTRStep_def]
  refine ⟨⟨-(1 / 2 : ℝ) • onesVec 2, by rw [map_smul, w_Jt_e, ← mkPrimal_smul]; rfl⟩, ?_,
    fun w _ _ ↦ ?_⟩
  · rw [w_Jt_e, show wParams.omega = 1 from rfl, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [wVSeq, norm_sq_mkPrimal, norm_sq_mkPrimal, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith only [sq_nonneg ‖onesVec 2‖]
  · have hc0 : onesVec 2 + (combinedJac 1 (onesVec 2)).toEuclideanLin (wVSeq k) = 0 := by
      rw [wVSeq, w_J_app, ← two_smul ℝ (-(1 / 2 : ℝ) • onesVec 2), smul_smul]; norm_num
    rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

private lemma w_normal_true (k : ℕ) :
    IsNormalTRStep (wProblem.trueBarrierJac (wZSeq k)) (wProblem.trueBarrierCon (wZSeq k))
      wParams.omega (wVBarSeq k) := by
  rw [w_JBar_eq k, w_cBar_eq k, isNormalTRStep_def]
  refine ⟨⟨-onesVec 2, by rw [map_neg, w_JtBar_e, ← mkPrimal_neg, neg_zero]; rfl⟩, ?_,
    fun w _ _ ↦ ?_⟩
  · rw [w_JtBar_e, show wParams.omega = 1 from rfl, one_mul, wVBarSeq,
      ← norm_neg (mkPrimal (0 : EuclideanSpace ℝ (Fin 2)) (onesVec 2)), ← mkPrimal_neg, neg_zero]
  · have hc0 : onesVec 2 + (combinedJac 0 (onesVec 2)).toEuclideanLin (wVBarSeq k) = 0 := by
      rw [wVBarSeq, combinedJac_toEuclideanLin, primalX_mkPrimal, primalS_mkPrimal, map_zero,
        zero_add, w_diag_apply, add_neg_cancel]
    rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

private lemma w_isAlgoRun :
    IsAlgoRun wProblem wOracle wNoise wParams 1 (onesVec 2) wZSeq wVSeq (fun _ ↦ wW0) wDSeq
      (fun _ ↦ onesVec 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) wVBarSeq (fun _ ↦ 0) wVBarSeq
      (fun _ ↦ (2 : ℝ) • onesVec 2) wTauBarSeq := by
  have hp_in : wParams.InRange := by rw [AlgoParams.inRange_iff]; norm_num [wParams]
  have hg_eq : ∀ k, wOracle.barrierGrad 1 (wZSeq k) = mkPrimal 0 (-onesVec 2) := fun k ↦ by
    rw [NoisyOracle.barrierGrad_def, combinedGrad_def]; simp [wOracle]
  have hgBar_eq : ∀ k, wProblem.trueBarrierGrad 1 (wZSeq k) = mkPrimal 0 (-onesVec 2) :=
    fun k ↦ by
      rw [NlpProblem.trueBarrierGrad_def, wZSeq, primalX_mkPrimal, w_trueGrad0, combinedGrad_def]
      simp
  refine
    { params_inRange := hp_in, noise_pos := w_err0.pos_noise, mu_pos := one_pos,
      init_s_pos := fun _ ↦ by rw [wZSeq, primalS_mkPrimal]; simp [onesVec_apply],
      init_c_nonneg := fun _ ↦ by rw [w_c_eq 0]; simp [onesVec_apply], init_y := rfl,
      no_tm1 := fun k ⟨ht0, _⟩ ↦ by
        rw [w_J_eq k, w_c_eq k, w_Jt_e] at ht0
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalS z 0) ht0
        simp at h0,
      normal_step := w_normal_noisy,
      newton_step := fun k ↦ by
        rw [isPerturbedNewtonSol_def, w_J_eq k, hg_eq k]; refine ⟨?_, ?_⟩
        · rw [w_W0_apply, w_Jt_e, wDSeq, ← mkPrimal_add, neg_add_cancel, zero_add,
            ← mkPrimal_neg, neg_zero, neg_neg]
        · rw [wDSeq, w_J_app, add_zero, wVSeq, w_J_app, ← two_smul ℝ (-(1 / 2 : ℝ) • onesVec 2),
            smul_smul]; norm_num,
      no_tm2 := fun k ⟨ht0, _⟩ ↦ by
        rw [w_J_eq k, w_c_eq k, w_Jt_e] at ht0
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalS z 0) ht0
        simp at h0,
      tau_step := fun k ↦ by
        rw [tauStep_def, tauTrialVal_def, w_J_eq k, w_c_eq k, hg_eq k]
        have hu_eq : tangStep (wDSeq k) (wVSeq k) =
            mkPrimal (-(1 / 2 : ℝ) • onesVec 2) ((1 / 2 : ℝ) • onesVec 2) := by
          rw [tangStep_def, wDSeq, wVSeq, ← mkPrimal_sub, zero_sub, neg_smul, neg_neg]
          congr 1; ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hgd : ⟪mkPrimal 0 (-onesVec 2), wDSeq k⟫_ℝ = 0 := by
          rw [wDSeq, inner_mkPrimal, inner_zero_left, inner_zero_right, add_zero]
        have hW : ⟪tangStep (wDSeq k) (wVSeq k),
            wW0.toEuclideanLin (tangStep (wDSeq k) (wVSeq k))⟫_ℝ = 1 := by
          rw [w_W0_apply, real_inner_self_eq_norm_sq, hu_eq, norm_sq_mkPrimal, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          simp only [mul_pow, w_norm_ones, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hprog : ‖onesVec 2‖ -
            ‖onesVec 2 + (combinedJac 1 (onesVec 2)).toEuclideanLin (wVSeq k)‖ = Real.sqrt 2 := by
          have hc0 : onesVec 2 + (combinedJac 1 (onesVec 2)).toEuclideanLin (wVSeq k) = 0 := by
            rw [wVSeq, w_J_app, ← two_smul ℝ (-(1 / 2 : ℝ) • onesVec 2), smul_smul]; norm_num
          rw [hc0, norm_zero, sub_zero, w_norm_ones]
        have hprev : (if k = 0 then wParams.tauNegOne else (1 : ℝ)) = 1 := by cases k <;> rfl
        rw [hprev]; dsimp only
        rw [hgd, hW, show (0 : ℝ) + 1 / 2 * 1 = 1 / 2 by ring, hprog]
        have hdn : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
        have hle : (1 : ℝ) ≤ (1 - wParams.sigma) * Real.sqrt 2 / (1 / 2) := by
          rw [show wParams.sigma = 1 / 2 from rfl]
          linarith only [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
        simp only [hdn, ↓reduceIte, WithTop.coe_le_coe.mpr hle],
      alpha_max_spec := fun k ↦ by
        rw [wZSeq, wDSeq, primalS_mkPrimal, primalS_mkPrimal,
          isFracToBoundary_iff hp_in.etaS_pos (fun _ ↦ by simp [onesVec_apply]) 0]
        refine le_antisymm ?_ (fracToBoundaryBound_le_one _ _)
        rw [fracToBoundaryBound_def]
        have hfold : ∀ S : Finset (Fin 2), (1 : ℝ) ≤ S.fold min 1
            fun i ↦ if (0 : EuclideanSpace ℝ (Fin 2)) i < 0 then -wParams.etaS / 0 else 1 := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_min (by simp) ih
        exact hfold Finset.univ,
      alpha_step := fun k ↦ ⟨0, by simp, ?_, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩,
      x_next := fun k ↦ by
        rw [wZSeq, wZSeq, wDSeq, primalX_mkPrimal, primalX_mkPrimal, primalX_mkPrimal, one_smul]
        ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring,
      s_next := fun k ↦ by
        rw [wZSeq, wZSeq, wDSeq, primalS_mkPrimal, primalS_mkPrimal, primalS_mkPrimal, map_zero,
          smul_zero, add_zero]
        ext i; simp [slackReset_apply, wOracle],
      normal_step_true := w_normal_true,
      newton_step_true := fun k ↦ by
        rw [isPerturbedNewtonSol_def, w_JBar_eq k, hgBar_eq k]; refine ⟨?_, rfl⟩
        rw [w_W0_apply, map_smul, w_JtBar_e, wVBarSeq, ← mkPrimal_smul, smul_zero,
          ← mkPrimal_add, zero_add, ← mkPrimal_neg, neg_zero]
        congr 1; ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring,
      u_bar_eq := fun k ↦ by rw [tangStep_def, sub_self],
      tau_bar_step := fun k ↦ by cases k <;> rfl }
  rw [satisfiesArmijo_def, NoisyOracle.merit_def, NoisyOracle.merit_def, modelRed_def]
  have hstep_s : primalS (wZSeq k + (1 : ℝ) • unscaleDir (primalS (wZSeq k)) (wDSeq k)) =
      onesVec 2 := by
    rw [primalS_add, primalS_smul, primalS_unscaleDir, wZSeq, wDSeq, primalS_mkPrimal,
      primalS_mkPrimal, map_zero, smul_zero, add_zero]
  have hobj1 : wOracle.barrierObj 1 (wZSeq k + (1 : ℝ) • unscaleDir (primalS (wZSeq k)) (wDSeq k)) =
      0 := by rw [NoisyOracle.barrierObj_def, hstep_s]; simp [wOracle]
  have hobj0 : wOracle.barrierObj 1 (wZSeq k) = 0 := by
    rw [NoisyOracle.barrierObj_def, wZSeq, primalS_mkPrimal]; simp [wOracle]
  have hcon1 : ‖wOracle.barrierCon (wZSeq k + (1 : ℝ) • unscaleDir (primalS (wZSeq k)) (wDSeq k))‖ =
      Real.sqrt 2 := by rw [NoisyOracle.barrierCon_def, hstep_s]; simp [wOracle, w_norm_ones]
  have hcon0 : ‖wOracle.barrierCon (wZSeq k)‖ = Real.sqrt 2 := by rw [w_c_eq k, w_norm_ones]
  have hgd : ⟪wOracle.barrierGrad 1 (wZSeq k), wDSeq k⟫_ℝ = 0 := by
    rw [hg_eq k, wDSeq, inner_mkPrimal, inner_zero_left, inner_zero_right, add_zero]
  have hJd :
      ‖wOracle.barrierCon (wZSeq k) + (wOracle.barrierJac (wZSeq k)).toEuclideanLin (wDSeq k)‖ =
      0 := by rw [w_c_eq k, w_J_eq k, wDSeq, w_J_app, add_zero, add_neg_cancel, norm_zero]
  rw [hobj1, hobj0, hcon1, hcon0, hgd, hJd]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [wParams, wNoise]; linarith only [hsqrt2]

/-- Concrete `Fin 2` witness satisfying `AssumptionErr0`, `AssumptionBounded`,
`AssumptionSBounded`, `AssumptionSigmaJ`, and `IsAlgoRun`, with `v̄_0 ≠ v_0`, verifying the
Gram/gradient perturbation bounds, `prelim_cauchy_det`, and `norm_vBar_sub_v_le` with
`0 < epsVFormula`. -/
theorem exists_normalStep_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds) (p : AlgoParams)
      (μ : ℝ) (y0 : EuclideanSpace ℝ (Fin 2)) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ),
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧ AssumptionSigmaJ O ε zSeq ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      vBarSeq 0 ≠ vSeq 0 ∧
      ‖(O.barrierJac (zSeq 0))ᵀ * O.barrierJac (zSeq 0) -
          (P.trueBarrierJac (zSeq 0))ᵀ * P.trueBarrierJac (zSeq 0)‖ ≤
        ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq 0)‖) ∧
      ‖O.barrierJac (zSeq 0) * (O.barrierJac (zSeq 0))ᵀ -
          P.trueBarrierJac (zSeq 0) * (P.trueBarrierJac (zSeq 0))ᵀ‖ ≤
        ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq 0)‖) ∧
      ‖CFC.sqrt (O.barrierJac (zSeq 0) * (O.barrierJac (zSeq 0))ᵀ) -
          CFC.sqrt (P.trueBarrierJac (zSeq 0) * (P.trueBarrierJac (zSeq 0))ᵀ)‖ ≤
        Real.sqrt (ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq 0)‖)) ∧
      ‖(P.trueBarrierJac (zSeq 0))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq 0)) -
          (O.barrierJac (zSeq 0))ᵀ.toEuclideanLin (O.barrierCon (zSeq 0))‖ ≤
        ‖P.trueBarrierJac (zSeq 0)‖ * ε.epsC +
          (‖P.trueBarrierCon (zSeq 0)‖ + ε.epsC) * ε.epsJ ∧
      (0 < xiOne (P.trueBarrierJac (zSeq 0)) p.omega 1 *
          ‖(P.trueBarrierJac (zSeq 0))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq 0))‖ ^ 2 ∧
        xiOne (P.trueBarrierJac (zSeq 0)) p.omega 1 *
          ‖(P.trueBarrierJac (zSeq 0))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq 0))‖ ^ 2 ≤
          ‖P.trueBarrierCon (zSeq 0)‖ *
            (‖P.trueBarrierCon (zSeq 0)‖ - ‖P.trueBarrierCon (zSeq 0) +
              (P.trueBarrierJac (zSeq 0)).toEuclideanLin (vBarSeq 0)‖)) ∧
      ∃ (kJ : ℕ) (cISup sSup JSup σBarJ σJ : ℝ),
        0 < cISup ∧ 0 < sSup ∧ 0 < JSup ∧ 0 < σBarJ ∧ 0 < σJ ∧
        0 < epsVFormula p.omega cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ ∧
        ∀ k, kJ ≤ k → ‖vBarSeq k - vSeq k‖ ≤
          epsVFormula p.omega cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ := by
  have hW_spd : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), w ≠ 0 → 0 < ⟪w, wW0.toEuclideanLin w⟫_ℝ :=
    fun w hw ↦ by
      rw [w_W0_apply, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hBnd : AssumptionBounded wProblem wOracle 1 wZSeq wVSeq wVBarSeq (fun _ ↦ wW0) :=
    { block_form := fun _ ↦ ⟨1, onesVec 2, Matrix.isSymm_one,
        fun _ ↦ by simp [onesVec_apply], rfl⟩,
      unique_sol_noisy := fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null
        (by rw [NoisyOracle.barrierJac_def]
            exact hasFullRowRank_combinedJac_of_pos _
              (fun _ ↦ by simp [wZSeq, primalS_mkPrimal, onesVec_apply]))
        (fun w _ ↦ hW_spd w)).2 _ _,
      unique_sol_true := fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null
        (by rw [NlpProblem.trueBarrierJac_def]
            exact hasFullRowRank_combinedJac_of_pos _
              (fun _ ↦ by simp [wZSeq, primalS_mkPrimal, onesVec_apply]))
        (fun w _ ↦ hW_spd w)).2 _ _,
      posDef_null := ⟨1, one_pos, fun _ w _ ↦ by
        rw [w_W0_apply, real_inner_self_eq_norm_sq, one_mul]⟩,
      bdd_norm := ⟨‖wW0‖ + 1, by positivity, fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }
  have hS : AssumptionSBounded wZSeq := by
    rw [AssumptionSBounded.def]
    exact ⟨2, by norm_num, fun _ ↦ by
      rw [wZSeq, primalS_mkPrimal, w_norm_ones]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have hSig : AssumptionSigmaJ wOracle wNoise wZSeq := by
    refine ⟨0, 5 / 4, by norm_num [wNoise], fun k _ ↦ ?_⟩
    rw [w_J_eq k]
    refine le_minRowSingularValue_of_forall (by simp) _ fun y ↦ ?_
    have hsq : ‖(combinedJac (1 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ.toEuclideanLin y‖ ^ 2 =
        2 * ‖y‖ ^ 2 := by
      rw [transpose_combinedJac_toEuclideanLin, Matrix.transpose_one, toEuclideanLin_one_apply,
        w_diag_apply, norm_sq_mkPrimal]; ring
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, hsq]; nlinarith only [sq_nonneg ‖y‖]
  have hv_ne : wVBarSeq 0 ≠ wVSeq 0 := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalX z 0) heq
    simp [wVBarSeq, wVSeq] at h0
  obtain ⟨kJ, cISup, sSup, JSup, σBarJ, σJ, hcI_p, hs_p, hJ_p, hσBar_p, hσ_p, hv_bound⟩ :=
    norm_vBar_sub_v_le w_err0 hS hSig w_isAlgoRun
  have hω_pos : 0 < wParams.omega := by norm_num [wParams]
  have hepsV_pos : 0 < epsVFormula wParams.omega cISup sSup JSup σBarJ σJ wNoise.epsC wNoise.epsJ :=
    epsVFormula_pos hω_pos hcI_p.le hs_p.le hJ_p (by norm_num [wNoise]) (by norm_num [wNoise])
  have hxi_pos : 0 < xiOne (wProblem.trueBarrierJac (wZSeq 0)) wParams.omega 1 *
      ‖(wProblem.trueBarrierJac (wZSeq 0))ᵀ.toEuclideanLin
        (wProblem.trueBarrierCon (wZSeq 0))‖ ^ 2 := by
    have hJ0_ne : wProblem.trueBarrierJac (wZSeq 0) ≠ 0 := fun h0 ↦ by
      rw [w_JBar_eq 0] at h0
      have h00 := congrFun (congrFun h0 0) (Sum.inr 0)
      simp [combinedJac_def, diagMat_def] at h00
    have hxi := xiOne_pos_of_ne_zero hJ0_ne hω_pos zero_lt_one
    have hg0_ne : (wProblem.trueBarrierJac (wZSeq 0))ᵀ.toEuclideanLin
        (wProblem.trueBarrierCon (wZSeq 0)) ≠ 0 := by
      rw [w_JBar_eq 0, w_cBar_eq 0, w_JtBar_e]
      intro h0
      have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalS z 0) h0
      simp at h00
    exact mul_pos hxi (sq_pos_of_pos (norm_pos_iff.mpr hg0_ne))
  exact ⟨wProblem, wOracle, wNoise, wParams, 1, onesVec 2, Set.univ, wZSeq, wVSeq, wDSeq,
    wVBarSeq, (fun _ ↦ 0), wVBarSeq, (fun _ ↦ wW0), (fun _ ↦ onesVec 2),
    (fun _ ↦ (2 : ℝ) • onesVec 2), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), wTauBarSeq,
    w_err0, hBnd, hS, hSig, w_isAlgoRun, hv_ne,
    l2_opNorm_barrierJac_transpose_mul_sub_le w_err0 trivial,
    l2_opNorm_barrierJac_mul_transpose_sub_le w_err0 trivial,
    l2_opNorm_cfcSqrt_barrierJac_mul_transpose_sub_le w_err0 trivial,
    norm_barrierJac_transpose_barrierCon_sub_le w_err0 trivial,
    ⟨hxi_pos, prelim_cauchy_det_one hω_pos (w_isAlgoRun.normal_step_true 0)⟩,
    ⟨kJ, cISup, sSup, JSup, σBarJ, σJ, hcI_p, hs_p, hJ_p, hσBar_p, hσ_p, hepsV_pos, hv_bound⟩⟩

end Witnesses

end

end Papers.arxiv_2502_11302
