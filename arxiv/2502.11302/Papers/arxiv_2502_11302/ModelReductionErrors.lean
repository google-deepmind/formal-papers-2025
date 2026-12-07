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

public import Papers.arxiv_2502_11302.ErrorBounds

/-!
# Stationarity Measure, Well-Definedness, and Model-Reduction Discrepancies (`arxiv-2502.11302`)

Formalizes `Lemma 4.10`, `Lemma 4.11`,
`Lemma 4.12`, `Lemma 4.13`, first part of
`Remark 4.1`, and `Corollary 4.2` (`(43)`).

## Main declarations

- Stationarity & well-definedness: `delta_m_stat_meas_cases`, `delta_m_stat_meas_iff`,
  `delta_m_stat_meas`, `well_defined_run`.
- Discrepancies & bounds: `EkmOne`, `calEkmOne`, `EkmTwo`, `calEkmTwo`, `Ekm`, `calEkm`,
  `ekmOne_eq_expanded`, `modelRed_noisy_eq_true_add_ekmOne`, `ekmTwo_eq_expanded`,
  `modelRed_true_eq_trueBar_add_ekmTwo`, `ekm_eq_add`, `modelRed_noisy_eq_trueBar_add_ekm`,
  `abs_ekmOne_le`, `abs_ekmTwo_le`, `abs_ekm_le`, `abs_ekmOne_le_tail`, `abs_ekmTwo_le_tail`,
  `abs_ekm_le_tail`, `ekmOne_eq_zero_of_errors_zero`.

## Source correspondence

* `body.tex`, `body.tex:660-760`.

## Formalization notes

* Multiplier in stationarity (`body.tex:667`): `delta_m_stat_meas_iff` characterizes
  `P.IsBarrierKKT μ (primalX z) (primalS z) yBarNext` at `ȳ_{k+1}` (not noisy `y_{k+1}`), and
  `0 < primalS z i` directly rules out Case (a).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Stationarity Measure and Well-Definedness -/

section StationarityAndWellDefined

variable {n q : ℕ}

/-- Single-step trichotomy for `Lemma 4.10` (`body.tex:660-675`):
given positive `τ̄_{k-1}`, normal step `v̄`, perturbed Newton solution `(d̄, ȳ_{k+1})`, tangential
step `ū = d̄ - v̄`, merit parameter `τ̄`, and null-space positive definiteness of `W`, one of
infeasible stationarity, barrier stationarity, or strictly positive model reduction holds. -/
theorem delta_m_stat_meas_cases {σ δτ ω tauBarPrev tauBar : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hδ : δτ < 1) (hω : 0 < ω) (htauPrev : 0 < tauBarPrev)
    {gBar vBar uBar dBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {cBar cI yBarNext : EuclideanSpace ℝ (Fin q)}
    {JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hv : IsNormalTRStep JBar cBar ω vBar)
    (hsol : IsPerturbedNewtonSol W JBar gBar vBar dBar yBarNext)
    (hu : uBar = tangStep dBar vBar)
    (htau : tauBar = tauStep σ δτ tauBarPrev gBar cBar JBar W vBar uBar dBar)
    (hspd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      JBar.toEuclideanLin p = 0 → p ≠ 0 → 0 < ⟪p, W.toEuclideanLin p⟫_ℝ) :
    (JBarᵀ.toEuclideanLin cBar = 0 ∧ ¬ ∀ i, cI i ≤ 0) ∨
      (JBarᵀ.toEuclideanLin cBar = 0 ∧ (∀ i, cI i ≤ 0) ∧
        gBar + JBarᵀ.toEuclideanLin yBarNext = 0) ∨
      (0 < tauBar ∧ ModelRedCond σ gBar W cBar JBar vBar uBar dBar tauBar ∧
        0 < (1 / 2 : ℝ) * tauBar * ⟪uBar, W.toEuclideanLin uBar⟫_ℝ +
          σ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin vBar‖) ∧
        0 < modelRed gBar cBar JBar dBar tauBar) := by
  have hpsd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      JBar.toEuclideanLin p = 0 → 0 ≤ ⟪p, W.toEuclideanLin p⟫_ℝ := fun p hp ↦ by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (hspd p hp hp0).le
  have htau_pos : 0 < tauBar :=
    htau ▸ tauStep_pos_of_pos hσ1 hδ htauPrev hω hv hsol hu hpsd
  have hprog_nn : 0 ≤ ‖cBar‖ - ‖cBar + JBar.toEuclideanLin vBar‖ :=
    hv.progress_nonneg hω.le
  have hmrc : ModelRedCond σ gBar W cBar JBar vBar uBar dBar tauBar :=
    htau ▸ modelRedCond_tauStep hσ1.le hδ.le htauPrev.le gBar cBar JBar W hsol.2 hprog_nn
  have hJu : JBar.toEuclideanLin uBar = 0 := hu ▸ hsol.J_tangStep_eq_zero
  by_cases hc : JBarᵀ.toEuclideanLin cBar = 0
  · by_cases hci : ∀ i, cI i ≤ 0
    · by_cases hdual : gBar + JBarᵀ.toEuclideanLin yBarNext = 0
      · exact Or.inr (Or.inl ⟨hc, hci, hdual⟩)
      · right; right
        have hv0 : vBar = 0 := hv.eq_zero_of_transpose_mulVec_eq_zero hc
        have hu_ne : uBar ≠ 0 := by
          rw [hu, hv0, ne_eq, ((hv0 ▸ hsol : IsPerturbedNewtonSol W JBar gBar 0 dBar
            yBarNext).tangStep_eq_zero_iff hspd).1]
          exact hdual
        have hrhs : 0 < (1 / 2 : ℝ) * tauBar * ⟪uBar, W.toEuclideanLin uBar⟫_ℝ +
            σ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin vBar‖) :=
          add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by positivity) htau_pos)
            (hspd uBar hJu hu_ne)) (mul_nonneg hσ0.le hprog_nn)
        exact ⟨htau_pos, hmrc, hrhs, hrhs.trans_le hmrc⟩
    · exact Or.inl ⟨hc, hci⟩
  · right; right
    have hrhs : 0 < (1 / 2 : ℝ) * tauBar * ⟪uBar, W.toEuclideanLin uBar⟫_ℝ +
        σ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin vBar‖) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (by positivity) htau_pos.le) (hpsd uBar hJu))
        (mul_pos hσ0 ((hv.progress_pos_iff hω).mpr hc))
    exact ⟨htau_pos, hmrc, hrhs, hrhs.trans_le hmrc⟩

/-- Single-step stationarity characterization (`Lemma 4.10`, Formalization Note 6):
under differentiability at `primalX z` and strict slack positivity `0 < s`, `Δm̄(d̄, τ̄) = 0`
holds if and only if `(x, s, ȳ_{k+1})` satisfies the true barrier KKT conditions
`P.IsBarrierKKT μ (primalX z) (primalS z) yBarNext`. -/
theorem delta_m_stat_meas_iff {P : NlpProblem n q} {μ : ℝ}
    {σ δτ ω tauBarPrev tauBar : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hδ : δτ < 1) (hω : 0 < ω) (htauPrev : 0 < tauBarPrev)
    {z vBar uBar dBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {yBarNext : EuclideanSpace ℝ (Fin q)}
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hf : DifferentiableAt ℝ P.fBar0 (primalX z))
    (hc : DifferentiableAt ℝ P.cBarI (primalX z))
    (hs : ∀ i, 0 < primalS z i)
    (hv : IsNormalTRStep (P.trueBarrierJac z) (P.trueBarrierCon z) ω vBar)
    (hsol : IsPerturbedNewtonSol W (P.trueBarrierJac z) (P.trueBarrierGrad μ z)
      vBar dBar yBarNext)
    (hu : uBar = tangStep dBar vBar)
    (htau : tauBar = tauStep σ δτ tauBarPrev (P.trueBarrierGrad μ z) (P.trueBarrierCon z)
      (P.trueBarrierJac z) W vBar uBar dBar)
    (hspd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      (P.trueBarrierJac z).toEuclideanLin p = 0 → p ≠ 0 → 0 < ⟪p, W.toEuclideanLin p⟫_ℝ) :
    modelRed (P.trueBarrierGrad μ z) (P.trueBarrierCon z) (P.trueBarrierJac z)
      dBar tauBar = 0 ↔ P.IsBarrierKKT μ (primalX z) (primalS z) yBarNext := by
  have hcon_of_jt : (P.trueBarrierJac z)ᵀ.toEuclideanLin (P.trueBarrierCon z) = 0 →
      P.trueBarrierCon z = 0 := fun hjt ↦ by
    rw [NlpProblem.trueBarrierJac_def, transpose_combinedJac_toEuclideanLin] at hjt
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦ primalS w i) hjt
    simp only [primalS_mkPrimal, diagMat_toEuclideanLin_apply, primalS_zero, PiLp.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hs i).ne'
  have hz : mkPrimal (primalX z) (primalS z) = z := mkPrimal_primalX_primalS z
  constructor
  · intro hm0
    rcases delta_m_stat_meas_cases hσ0 hσ1 hδ hω htauPrev (cI := P.cBarI (primalX z))
        hv hsol hu htau hspd with ⟨hjt, hci⟩ | ⟨hjt, _, hdual⟩ | ⟨_, _, _, hm_pos⟩
    · exfalso; apply hci; intro i
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin q) ↦ w i) (hcon_of_jt hjt)
      simp only [NlpProblem.trueBarrierCon_def, PiLp.add_apply, PiLp.zero_apply] at hi
      linarith [hs i]
    · rw [P.isBarrierKKT_iff_scaled, hz]
      refine ⟨hf, hc, ?_, hcon_of_jt hjt, hs⟩
      ext (i | i) <;>
        simpa using congrArg (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦ w.ofLp _) hdual
    · exact False.elim (hm_pos.ne' hm0)
  · intro hkkt
    rw [P.isBarrierKKT_iff_scaled, hz] at hkkt; rcases hkkt with ⟨_, _, hgrad, hc0, _⟩
    have hv0 : vBar = 0 := hv.eq_zero_of_transpose_mulVec_eq_zero (by rw [hc0, map_zero])
    have hJd : (P.trueBarrierJac z).toEuclideanLin dBar = 0 := by simpa [hv0] using hsol.2
    have hdual : P.trueBarrierGrad μ z + (P.trueBarrierJac z)ᵀ.toEuclideanLin yBarNext = 0 :=
      WithLp.ofLp_injective 2 (by simpa using hgrad)
    have hWd : W.toEuclideanLin dBar = 0 := by
      have h1 := hsol.1; rw [eq_neg_of_add_eq_zero_right hdual] at h1
      exact add_right_cancel (h1.trans (zero_add _).symm)
    have hd0 : dBar = 0 := by
      by_contra hd_ne; exact lt_irrefl 0 (by simpa [hWd] using hspd dBar hJd hd_ne)
    rw [modelRed_def, hd0, hc0]; simp

section RunStationarity

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- `Lemma 4.10` (`body.tex:660-675`, Formalization Note 6) along an algorithm
run under `AssumptionErr0` and `AssumptionBounded`. -/
theorem delta_m_stat_meas {X : Set (EuclideanSpace ℝ (Fin n))}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    (((P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k)) = 0 ∧
        ¬ ∀ i, P.cBarI (primalX (zSeq k)) i ≤ 0) ∨
      ((P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k)) = 0 ∧
        (∀ i, P.cBarI (primalX (zSeq k)) i ≤ 0) ∧
        P.trueBarrierGrad μ (zSeq k) +
          (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1)) = 0) ∨
      (0 < tauBarSeq k ∧
        ModelRedCond p.sigma (P.trueBarrierGrad μ (zSeq k)) (WSeq k) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (vBarSeq k) (uBarSeq k) (dBarSeq k) (tauBarSeq k) ∧
        0 < (1 / 2 : ℝ) * tauBarSeq k * ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ +
          p.sigma * (‖P.trueBarrierCon (zSeq k)‖ -
            ‖P.trueBarrierCon (zSeq k) +
              (P.trueBarrierJac (zSeq k)).toEuclideanLin (vBarSeq k)‖) ∧
        0 < modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k))) ∧
    (modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) = 0 ↔
      P.IsBarrierKKT μ (primalX (zSeq k)) (primalS (zSeq k)) (yBarSeq (k + 1))) := by
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null; have hp := hRun.params_inRange
  have hf : DifferentiableAt ℝ P.fBar0 (primalX (zSeq k)) :=
    (hErr.contDiff_fBar0.differentiableOn one_ne_zero _ (hErr.iter_mem k)).differentiableAt
      (hErr.isOpen_X.mem_nhds (hErr.iter_mem k))
  have hc : DifferentiableAt ℝ P.cBarI (primalX (zSeq k)) :=
    (hErr.contDiff_cBarI.differentiableOn one_ne_zero _ (hErr.iter_mem k)).differentiableAt
      (hErr.isOpen_X.mem_nhds (hErr.iter_mem k))
  have hspd : ∀ w, (P.trueBarrierJac (zSeq k)).toEuclideanLin w = 0 → w ≠ 0 →
      0 < ⟪w, (WSeq k).toEuclideanLin w⟫_ℝ := fun w hw hne ↦
    (mul_pos hσW (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le (hnull k w (Or.inr hw))
  have htauPrev : 0 < if k = 0 then p.tauNegOne else tauBarSeq (k - 1) := by
    split_ifs; exacts [hp.tauNegOne_pos, hRun.tauBarSeq_pos hBnd (k - 1)]
  exact ⟨delta_m_stat_meas_cases hp.sigma_pos hp.sigma_lt_one hp.deltaTau_lt_one hp.omega_pos
      htauPrev (hRun.normal_step_true k) (hRun.newton_step_true k) (hRun.u_bar_eq k)
      (hRun.tau_bar_step k) hspd,
    delta_m_stat_meas_iff hp.sigma_pos hp.sigma_lt_one hp.deltaTau_lt_one hp.omega_pos htauPrev
      hf hc (hRun.s_pos k) (hRun.normal_step_true k) (hRun.newton_step_true k) (hRun.u_bar_eq k)
      (hRun.tau_bar_step k) hspd⟩

/-- `Lemma 4.11` (`body.tex:679-684`): along a non-terminating run under
`AssumptionBounded`, `0 < tauSeq k`, `ModelRedCond`, and `0 < modelRed` hold at every step `k`. -/
theorem well_defined_run (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    0 < tauSeq k ∧
      ModelRedCond p.sigma (O.barrierGrad μ (zSeq k)) (WSeq k) (O.barrierCon (zSeq k))
        (O.barrierJac (zSeq k)) (vSeq k) (tangStep (dSeq k) (vSeq k)) (dSeq k) (tauSeq k) ∧
      0 < modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
        (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) := by
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null; have hp := hRun.params_inRange
  have hspd : ∀ w, (O.barrierJac (zSeq k)).toEuclideanLin w = 0 → w ≠ 0 →
      0 < ⟪w, (WSeq k).toEuclideanLin w⟫_ℝ := fun w hw hne ↦
    (mul_pos hσW (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le (hnull k w (Or.inl hw))
  have htauPrev : 0 < if k = 0 then p.tauNegOne else tauSeq (k - 1) := by
    split_ifs; exacts [hp.tauNegOne_pos, hRun.tauSeq_pos hBnd (k - 1)]
  rcases delta_m_stat_meas_cases hp.sigma_pos hp.sigma_lt_one hp.deltaTau_lt_one hp.omega_pos
      htauPrev (cI := O.cI (primalX (zSeq k))) (hRun.normal_step k) (hRun.newton_step k) rfl
      (hRun.tau_step k) hspd with htm1 | ⟨hjt, _, hdual⟩ | ⟨htau, hmrc, _, hm_pos⟩
  · exact False.elim (hRun.no_tm1 k htm1)
  · exact False.elim (hRun.no_tm2 k ⟨hjt, hdual⟩)
  · exact ⟨htau, hmrc, hm_pos⟩

end RunStationarity

end StationarityAndWellDefined

/-! ### 2. Noisy-vs-True Model-Reduction Discrepancies (`Lemma 4.12`–`Corollary 4.2`) -/

section ModelReductionErrors

variable {n q : ℕ}

/-- First model-reduction discrepancy `E_k^{m,1} = Δm_k(d_k, τ_k) - Δm̄_k(d_k, τ_k)`
(`Lemma 4.12`). -/
def EkmOne (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
      (dSeq k) (tauSeq k) -
    modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k)

theorem EkmOne_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ) (k : ℕ) :
    EkmOne P O μ zSeq dSeq tauSeq k = modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k))
        (O.barrierJac (zSeq k)) (dSeq k) (tauSeq k) -
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) := by rfl

/-- Upper bound `calEkmOne` on `|E_k^{m,1}|` (`Lemma 4.12`). -/
def calEkmOne (ε : NoiseBounds) (epsD : ℝ) (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG * epsD + 2 * ε.epsC + ε.epsJ * epsD +
    ((tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG + ε.epsJ) * ‖dBarSeq k‖

theorem calEkmOne_def (ε : NoiseBounds) (epsD : ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k =
      (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG * epsD + 2 * ε.epsC + ε.epsJ * epsD +
        ((tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG + ε.epsJ) * ‖dBarSeq k‖ := by rfl

/-- Second model-reduction discrepancy `E_k^{m,2} = Δm̄_k(d_k, τ_k) - Δm̄_k(d̄_k, τ̄_k)`
(`Lemma 4.13`). -/
def EkmTwo (P : NlpProblem n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) -
    modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)

theorem EkmTwo_def (P : NlpProblem n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k = modelRed (P.trueBarrierGrad μ (zSeq k))
        (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) -
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by rfl

/-- Upper bound `calEkmTwo` on `|E_k^{m,2}|` (`Lemma 4.13`). -/
def calEkmTwo (P : NlpProblem n q) (μ epsD : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ‖P.trueBarrierGrad μ (zSeq k)‖ * epsD +
    |epsktau tauSeq tauBarSeq k| * ‖P.trueBarrierGrad μ (zSeq k)‖ * ‖dBarSeq k‖ +
    ‖P.trueBarrierJac (zSeq k)‖ * epsD

theorem calEkmTwo_def (P : NlpProblem n q) (μ epsD : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k =
      (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ‖P.trueBarrierGrad μ (zSeq k)‖ * epsD +
        |epsktau tauSeq tauBarSeq k| * ‖P.trueBarrierGrad μ (zSeq k)‖ * ‖dBarSeq k‖ +
        ‖P.trueBarrierJac (zSeq k)‖ * epsD := by rfl

/-- Total model-reduction discrepancy `E_k^m = E_k^{m,1} + E_k^{m,2}` (`Corollary 4.2`). -/
def Ekm (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ :=
  EkmOne P O μ zSeq dSeq tauSeq k + EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k

theorem Ekm_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k =
      EkmOne P O μ zSeq dSeq tauSeq k + EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by rfl

/-- Combined upper bound `calEkm = calEkmOne + calEkmTwo` (`(43)`). -/
def calEkm (P : NlpProblem n q) (ε : NoiseBounds) (μ epsD : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k + calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k

theorem calEkm_def (P : NlpProblem n q) (ε : NoiseBounds) (μ epsD : ℝ)
    (zSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) : calEkm P ε μ epsD zSeq dBarSeq tauSeq tauBarSeq k =
      calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k +
        calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k := by rfl

/-- Exact error-expanded identity for `E_k^{m,1}` (`body.tex:690-693`). -/
theorem ekmOne_eq_expanded (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq tauBarSeq : ℕ → ℝ)
    (k : ℕ) :
    let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
    let dBar := dBarSeq k; let ed := epskd dSeq dBarSeq k; let ec := epskc P O zSeq k
    let eg := epskg P O μ zSeq k; let eJ := epskJ P O zSeq k
    EkmOne P O μ zSeq dSeq tauSeq k =
      -(tauBarSeq k + epsktau tauSeq tauBarSeq k) * ⟪eg, dBar + ed⟫_ℝ +
        ‖cBar + ec‖ - ‖cBar‖ -
        (‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
            eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed‖ -
          ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖) := by
  intro cBar JBar dBar ed ec eg eJ
  rw [EkmOne_def, modelRed_def, modelRed_def,
    show tauSeq k = tauBarSeq k + epsktau tauSeq tauBarSeq k by rw [epsktau_def]; ring,
    show O.barrierGrad μ (zSeq k) = P.trueBarrierGrad μ (zSeq k) + eg by
      dsimp only [eg]; rw [epskg_def]; abel,
    show O.barrierCon (zSeq k) = cBar + ec by dsimp only [cBar, ec]; rw [epskc_def]; abel,
    show O.barrierJac (zSeq k) = JBar + eJ by dsimp only [JBar, eJ]; rw [epskJ_def]; abel,
    show dSeq k = dBar + ed by dsimp only [dBar, ed]; rw [epskd_def]; abel]
  simp only [inner_add_left, map_add, LinearMap.add_apply]
  rw [show cBar + ec + ((JBar.toEuclideanLin dBar + eJ.toEuclideanLin dBar) +
      (JBar.toEuclideanLin ed + eJ.toEuclideanLin ed)) =
      cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
        eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed from by abel,
    show P.trueBarrierCon (zSeq k) + ((P.trueBarrierJac (zSeq k)).toEuclideanLin dBar +
      (P.trueBarrierJac (zSeq k)).toEuclideanLin ed) =
      cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed from by
        dsimp only [cBar, JBar]; abel]
  ring

/-- Decomposition `Δm_k(d_k, τ_k) = Δm̄_k(d_k, τ_k) + E_k^{m,1}`. -/
theorem modelRed_noisy_eq_true_add_ekmOne (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ) (k : ℕ) :
    modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
        (dSeq k) (tauSeq k) =
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) +
      EkmOne P O μ zSeq dSeq tauSeq k := by rw [EkmOne_def P O]; ring

/-- Exact error-expanded identity for `E_k^{m,2}` (`body.tex:723`). -/
theorem ekmTwo_eq_expanded (P : NlpProblem n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    let gBar := P.trueBarrierGrad μ (zSeq k); let cBar := P.trueBarrierCon (zSeq k)
    let JBar := P.trueBarrierJac (zSeq k); let dBar := dBarSeq k
    let ed := epskd dSeq dBarSeq k; let etau := epsktau tauSeq tauBarSeq k
    EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k =
      -tauBarSeq k * ⟪gBar, ed⟫_ℝ - etau * ⟪gBar, dBar⟫_ℝ - etau * ⟪gBar, ed⟫_ℝ +
        ‖cBar + JBar.toEuclideanLin dBar‖ -
        ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖ := by
  intro gBar cBar JBar dBar ed etau
  rw [EkmTwo_def, modelRed_def, modelRed_def,
    show tauSeq k = tauBarSeq k + etau by dsimp only [etau]; rw [epsktau_def]; ring,
    show dSeq k = dBar + ed by dsimp only [dBar, ed]; rw [epskd_def]; abel]
  simp only [inner_add_right, map_add]
  change -(tauBarSeq k + etau) * (⟪gBar, dBar⟫_ℝ + ⟪gBar, ed⟫_ℝ) + ‖cBar‖ -
      ‖cBar + (JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed)‖ -
      (-tauBarSeq k * ⟪gBar, dBar⟫_ℝ + ‖cBar‖ - ‖cBar + JBar.toEuclideanLin dBar‖) = _
  rw [show cBar + (JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed) =
    cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed by abel]; ring

/-- Decomposition `Δm̄_k(d_k, τ_k) = Δm̄_k(d̄_k, τ̄_k) + E_k^{m,2}`. -/
theorem modelRed_true_eq_trueBar_add_ekmTwo (P : NlpProblem n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) =
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) +
      EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by rw [EkmTwo_def P]; ring

/-- Additive decomposition `E_k^m = E_k^{m,1} + E_k^{m,2}` (`Corollary 4.2`). -/
theorem ekm_eq_add (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k =
      EkmOne P O μ zSeq dSeq tauSeq k + EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by rfl

/-- Decomposition `Δm_k(d_k, τ_k) = Δm̄_k(d̄_k, τ̄_k) + E_k^m` (`Corollary 4.2`). -/
theorem modelRed_noisy_eq_trueBar_add_ekm (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauSeq : ℕ → ℝ)
    (dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (tauBarSeq : ℕ → ℝ) (k : ℕ) :
    modelRed (O.barrierGrad μ (zSeq k)) (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k))
        (dSeq k) (tauSeq k) =
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) +
      Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k := by
  rw [Ekm_def P O, EkmOne_def P O, EkmTwo_def P]; ring

private lemma abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) (-c)).trans (add_le_add (abs_add_le a b) (abs_neg c).le)

/-- Pointwise upper bound `|E_k^{m,1}| ≤ calEkmOne` (`Lemma 4.12`). -/
theorem abs_ekmOne_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {tauSeq tauBarSeq : ℕ → ℝ}
    {k : ℕ} {epsD : ℝ} (hτ : 0 ≤ tauSeq k) (hx : primalX (zSeq k) ∈ X)
    (hd : ‖epskd dSeq dBarSeq k‖ ≤ epsD) :
    |EkmOne P O μ zSeq dSeq tauSeq k| ≤ calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k := by
  let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  let dBar := dBarSeq k; let ed := epskd dSeq dBarSeq k; let ec := epskc P O zSeq k
  let eg := epskg P O μ zSeq k; let eJ := epskJ P O zSeq k
  have heg := norm_epskg_le hErr μ hx; have hec := norm_epskc_le hErr hx
  have heJ := l2_opNorm_epskJ_le hErr hx
  have htau_eq : tauBarSeq k + epsktau tauSeq tauBarSeq k = tauSeq k := by rw [epsktau_def]; ring
  have h1 : |-(tauSeq k) * ⟪eg, dBar + ed⟫_ℝ| ≤
      tauSeq k * ε.epsG * ‖dBar‖ + tauSeq k * ε.epsG * epsD := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ, inner_add_right]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le ⟪eg, dBar⟫_ℝ ⟪eg, ed⟫_ℝ).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right heg (norm_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul heg hd (norm_nonneg _) hErr.pos_noise.2.1.le)))) hτ).trans_eq (by ring)
  have h2 : |‖cBar + ec‖ - ‖cBar‖| ≤ ε.epsC :=
    (abs_norm_sub_norm_le _ _).trans (by rw [show cBar + ec - cBar = ec from by abel]; exact hec)
  have h3 : |‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
        eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed‖ -
      ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖| ≤
      ε.epsC + ε.epsJ * ‖dBar‖ + ε.epsJ * epsD := by
    let u := cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show u + ec + eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed - u =
      ec + eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed from by abel]
    have htri := (norm_add_le (ec + eJ.toEuclideanLin dBar) (eJ.toEuclideanLin ed)).trans
      (add_le_add (norm_add_le ec (eJ.toEuclideanLin dBar)) le_rfl)
    have hJd : ‖eJ.toEuclideanLin dBar‖ ≤ ε.epsJ * ‖dBar‖ :=
      (Matrix.l2_opNorm_mulVec eJ dBar).trans (mul_le_mul_of_nonneg_right heJ (norm_nonneg _))
    have hJed : ‖eJ.toEuclideanLin ed‖ ≤ ε.epsJ * epsD :=
      (Matrix.l2_opNorm_mulVec eJ ed).trans
        (mul_le_mul heJ hd (norm_nonneg _) hErr.pos_noise.2.2.2.le)
    linarith only [htri, hec, hJd, hJed]
  rw [ekmOne_eq_expanded P O μ zSeq dSeq dBarSeq tauSeq tauBarSeq k, calEkmOne_def, htau_eq]
  change |-(tauSeq k) * ⟪eg, dBar + ed⟫_ℝ + ‖cBar + ec‖ - ‖cBar‖ -
      (‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
          eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed‖ -
        ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖)| ≤ _
  rw [show -(tauSeq k) * ⟪eg, dBar + ed⟫_ℝ + ‖cBar + ec‖ - ‖cBar‖ -
      (‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
          eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed‖ -
        ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖) =
      (-(tauSeq k) * ⟪eg, dBar + ed⟫_ℝ) + (‖cBar + ec‖ - ‖cBar‖) -
        (‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed + ec +
            eJ.toEuclideanLin dBar + eJ.toEuclideanLin ed‖ -
          ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖) from by ring]
  exact (abs_add_sub_le _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

/-- Pointwise upper bound `|E_k^{m,2}| ≤ calEkmTwo` (`Lemma 4.13`; unused
`AssumptionErr0` is omitted). -/
theorem abs_ekmTwo_le (P : NlpProblem n q) (μ : ℝ)
    {zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {tauSeq tauBarSeq : ℕ → ℝ}
    {k : ℕ} {epsD : ℝ} (hτ : 0 ≤ tauSeq k) (hd : ‖epskd dSeq dBarSeq k‖ ≤ epsD) :
    |EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k| ≤
      calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k := by
  let gBar := P.trueBarrierGrad μ (zSeq k); let cBar := P.trueBarrierCon (zSeq k)
  let JBar := P.trueBarrierJac (zSeq k); let dBar := dBarSeq k
  let ed := epskd dSeq dBarSeq k; let etau := epsktau tauSeq tauBarSeq k
  have htau_eq : tauBarSeq k + etau = tauSeq k := by dsimp only [etau]; rw [epsktau_def]; ring
  have h1 : |-tauSeq k * ⟪gBar, ed⟫_ℝ| ≤ tauSeq k * ‖gBar‖ * epsD := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ]
    exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hτ).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) hτ)).trans_eq
      (by ring)
  have h2 : |-etau * ⟪gBar, dBar⟫_ℝ| ≤ |etau| * ‖gBar‖ * ‖dBar‖ := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq (by ring)
  have h3 : |‖cBar + JBar.toEuclideanLin dBar‖ -
      ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖| ≤ ‖JBar‖ * epsD := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show cBar + JBar.toEuclideanLin dBar - (cBar + JBar.toEuclideanLin dBar +
      JBar.toEuclideanLin ed) = -JBar.toEuclideanLin ed from by abel, norm_neg]
    exact (Matrix.l2_opNorm_mulVec JBar ed).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [ekmTwo_eq_expanded, calEkmTwo_def, htau_eq]
  change |-tauBarSeq k * ⟪gBar, ed⟫_ℝ - etau * ⟪gBar, dBar⟫_ℝ - etau * ⟪gBar, ed⟫_ℝ +
      ‖cBar + JBar.toEuclideanLin dBar‖ -
      ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖| ≤ _
  rw [show -tauBarSeq k * ⟪gBar, ed⟫_ℝ - etau * ⟪gBar, dBar⟫_ℝ - etau * ⟪gBar, ed⟫_ℝ +
      ‖cBar + JBar.toEuclideanLin dBar‖ -
      ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖ =
      (-tauSeq k * ⟪gBar, ed⟫_ℝ) + (-etau * ⟪gBar, dBar⟫_ℝ) -
        (-(‖cBar + JBar.toEuclideanLin dBar‖ -
          ‖cBar + JBar.toEuclideanLin dBar + JBar.toEuclideanLin ed‖)) from by
      rw [← htau_eq]; ring]
  have htri := abs_add_sub_le (-tauSeq k * ⟪gBar, ed⟫_ℝ) (-etau * ⟪gBar, dBar⟫_ℝ)
    (-(‖cBar + JBar.toEuclideanLin dBar‖ - ‖cBar + JBar.toEuclideanLin dBar +
      JBar.toEuclideanLin ed‖))
  rw [abs_neg] at htri; linarith only [htri, h1, h2, h3]

/-- Pointwise upper bound `|E_k^m| ≤ calEkm` (`Corollary 4.2`). -/
theorem abs_ekm_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {zSeq dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {tauSeq tauBarSeq : ℕ → ℝ}
    {k : ℕ} {epsD : ℝ} (hτ : 0 ≤ tauSeq k) (hx : primalX (zSeq k) ∈ X)
    (hd : ‖epskd dSeq dBarSeq k‖ ≤ epsD) :
    |Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k| ≤
      calEkm P ε μ epsD zSeq dBarSeq tauSeq tauBarSeq k :=
  (abs_add_le _ _).trans (add_le_add (abs_ekmOne_le hErr μ hτ hx hd) (abs_ekmTwo_le P μ hτ hd))

section TailErrorBounds

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- Tail bound on `|E_k^{m,1}|` along an `IsAlgoRun` (`Lemma 4.12`). -/
theorem abs_ekmOne_le_tail {X : Set (EuclideanSpace ℝ (Fin n))}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (kJ : ℕ) (epsD : ℝ)
    (hd : ∀ k, kJ ≤ k → ‖epskd dSeq dBarSeq k‖ ≤ epsD) {k : ℕ} (hk : kJ ≤ k) :
    |EkmOne P O μ zSeq dSeq tauSeq k| ≤ calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k :=
  abs_ekmOne_le hErr μ (hRun.tauSeq_nonneg k) (hErr.iter_mem k) (hd k hk)

/-- Tail bound on `|E_k^{m,2}|` along an `IsAlgoRun` (`Lemma 4.13`). -/
theorem abs_ekmTwo_le_tail
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (kJ : ℕ) (epsD : ℝ)
    (hd : ∀ k, kJ ≤ k → ‖epskd dSeq dBarSeq k‖ ≤ epsD) {k : ℕ} (hk : kJ ≤ k) :
    |EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k| ≤
      calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k :=
  abs_ekmTwo_le P μ (hRun.tauSeq_nonneg k) (hd k hk)

/-- Tail bound on `|E_k^m|` along an `IsAlgoRun` (`Corollary 4.2`). -/
theorem abs_ekm_le_tail {X : Set (EuclideanSpace ℝ (Fin n))}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (kJ : ℕ) (epsD : ℝ)
    (hd : ∀ k, kJ ≤ k → ‖epskd dSeq dBarSeq k‖ ≤ epsD) {k : ℕ} (hk : kJ ≤ k) :
    |Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k| ≤
      calEkm P ε μ epsD zSeq dBarSeq tauSeq tauBarSeq k :=
  abs_ekm_le hErr μ (hRun.tauSeq_nonneg k) (hErr.iter_mem k) (hd k hk)

end TailErrorBounds

/-- `Remark 4.1` (first part): vanishing constraint, gradient, and
Jacobian errors at step `k` force `E_k^{m,1} = 0` (unused `epskf = 0` is omitted). -/
theorem ekmOne_eq_zero_of_errors_zero {P : NlpProblem n q} {O : NoisyOracle n q} {μ : ℝ}
    {zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {tauSeq : ℕ → ℝ} {k : ℕ}
    (hc : epskc P O zSeq k = 0) (hg : epskg P O μ zSeq k = 0) (hJ : epskJ P O zSeq k = 0) :
    EkmOne P O μ zSeq dSeq tauSeq k = 0 := by
  rw [ekmOne_eq_expanded P O μ zSeq dSeq dSeq tauSeq tauSeq k, hc, hg, hJ]; simp

end ModelReductionErrors

end

end Papers.arxiv_2502_11302
