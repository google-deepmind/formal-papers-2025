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

public import Papers.arxiv_2502_11302.AlgorithmSteps

/-!
# Boundedness Assumptions, Algorithm Run Predicate, and Well-Posedness (`arxiv-2502.11302`)

Formalizes `AssumptionBounded`, `AssumptionSBounded`, uniform true-gradient/Jacobian bounds,
the coupled noisy/noiseless `IsAlgoRun` predicate with run invariants, the Well-Posedness Lemma
(`body.tex:320`), and concrete `Fin 2` witnesses.

## Main declarations

- Boundedness assumptions & corollaries: `AssumptionBounded`, `AssumptionSBounded`,
  `trueBarrierObj_bddBelow_of_assumptionSBounded`, `trueMerit_bddBelow_of_assumptionSBounded`,
  `trueGrad_trueJac_bdd_of_assumptionSBounded`.
- Run predicate & invariants: `IsAlgoRun`, `IsAlgoRun.s_pos`, `IsAlgoRun.tauSeq_le_tau0`,
  `IsAlgoRun.tauBarSeq_antitone`, `IsAlgoRun.modelRedCond_true`.
- Well-posedness & witnesses: `hasFullRowRank_combinedJac_of_pos`,
  `existsUnique_perturbedNewtonSol_of_spd_null`, `wellPosed_algo_step`,
  `witness_isNormalTRStep_fin2`, `witness_isFracToBoundary_fin2`,
  `witness_assumptionBounded_fin2`, `witness_assumptionSBounded_fin2`.

## Source correspondence

* `body.tex`, Sections 3 and
  4.2: `Algorithm 1`, `Assumption 4.1`, `Assumption 4.2`,
  `Eq. (23)`, and Well-Posedness Lemma (`body.tex:319-324`).

## Formalization notes

* Slack positivity (`body.tex:215, 320`): requires `0 < primalS (zSeq 0) i` so slacks remain
  strictly positive and `combinedJac` retains full row rank.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

private lemma inner_eq_transpose_toEuclideanLin {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ p) : ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_left, real_inner_comm]

private lemma le_fold_min_iff {ι : Type*} (S : Finset ι) (b : ℝ) (f : ι → ℝ) {c : ℝ} :
    c ≤ S.fold min b f ↔ c ≤ b ∧ ∀ x ∈ S, c ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha, le_min_iff, ih, Finset.forall_mem_insert]; tauto

/-! ### 6. Boundedness Assumptions, Algorithm Run, and Invariants -/

section AssumptionsAndRun

variable {n q : ℕ}

/-- Uniform boundedness and null-space positive definiteness of `W_k`
(`Assumption 4.1`). -/
structure AssumptionBounded (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) : Prop where
  /-- Block form `W_k = [[H_k, 0], [0, Σ_k]]` with `H_k` symmetric and `Σ_k` diagonal `> 0`. -/
  block_form : ∀ k, ∃ (H : Matrix (Fin n) (Fin n) ℝ) (σDiag : EuclideanSpace ℝ (Fin q)),
    H.IsSymm ∧ (∀ i, 0 < σDiag i) ∧ WSeq k = hessianBlock H (diagMat σDiag)
  /-- Unique solution of the noisy perturbed Newton system `(14)`. -/
  unique_sol_noisy : ∀ k, ∃! p : EuclideanSpace ℝ (Fin n ⊕ Fin q) × EuclideanSpace ℝ (Fin q),
    IsPerturbedNewtonSol (WSeq k) (O.barrierJac (zSeq k)) (O.barrierGrad μ (zSeq k))
      (vSeq k) p.1 p.2
  /-- Unique solution of the noiseless perturbed Newton system. -/
  unique_sol_true : ∀ k, ∃! p : EuclideanSpace ℝ (Fin n ⊕ Fin q) × EuclideanSpace ℝ (Fin q),
    IsPerturbedNewtonSol (WSeq k) (P.trueBarrierJac (zSeq k)) (P.trueBarrierGrad μ (zSeq k))
      (vBarSeq k) p.1 p.2
  /-- Uniform coercivity `⟨p, W_k p⟩ ≥ σ_W ‖p‖^2` on `null(J_k) ∪ null(J̄_k)`. -/
  posDef_null : ∃ σW : ℝ, 0 < σW ∧ ∀ k (p : EuclideanSpace ℝ (Fin n ⊕ Fin q)),
    ((O.barrierJac (zSeq k)).toEuclideanLin p = 0 ∨
        (P.trueBarrierJac (zSeq k)).toEuclideanLin p = 0) →
      σW * ‖p‖ ^ 2 ≤ ⟪p, (WSeq k).toEuclideanLin p⟫_ℝ
  /-- Uniform operator-norm bound `‖W_k‖ ≤ κ_W`. -/
  bdd_norm : ∃ κW : ℝ, 0 < κW ∧ ∀ k, ‖WSeq k‖ ≤ κW

private lemma kkt_unique_of_sol {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {g v : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (huniq : ∃! p : EuclideanSpace ℝ (Fin n ⊕ Fin q) × EuclideanSpace ℝ (Fin q),
      IsPerturbedNewtonSol W J g v p.1 p.2) : IsUnit (kktMatrix W J) ∧ J.HasFullRowRank := by
  obtain ⟨⟨d₀, y₀⟩, hsol₀, huniq₀⟩ := huniq
  refine hasFullRowRank_of_existsUnique_kkt (b := Sum.elim (-g).ofLp (J.toEuclideanLin v).ofLp)
    ⟨Sum.elim d₀.ofLp y₀.ofLp, (isPerturbedNewtonSol_iff_kktMatrix_mulVec W J g v d₀ y₀).mp hsol₀,
      fun p hp ↦ ?_⟩
  let d : EuclideanSpace ℝ (Fin n ⊕ Fin q) := WithLp.toLp 2 (p ∘ Sum.inl)
  let y : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (p ∘ Sum.inr)
  have hp_eq : Sum.elim d.ofLp y.ofLp = p := by ext (i | j) <;> rfl
  have heq := huniq₀ (d, y)
    ((isPerturbedNewtonSol_iff_kktMatrix_mulVec W J g v d y).mpr (hp_eq ▸ hp))
  rcases Prod.ext_iff.mp heq with ⟨hd, hy⟩; dsimp only at hd hy; rw [← hp_eq, hd, hy]

section AssumptionBoundedLemmas

variable {P : NlpProblem n q} {O : NoisyOracle n q} {μ : ℝ}
  {zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}

theorem AssumptionBounded.isSymm (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (k : ℕ) :
    (WSeq k).IsSymm := by
  obtain ⟨H, σDiag, hH, _, hW⟩ := hBnd.block_form k
  rw [hW]; exact isSymm_hessianBlock hH (diagMat_transpose σDiag)

theorem AssumptionBounded.isUnit_kktMatrix_noisy (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq
    WSeq) (k : ℕ) : IsUnit (kktMatrix (WSeq k) (O.barrierJac (zSeq k))) :=
  (kkt_unique_of_sol (hBnd.unique_sol_noisy k)).1

theorem AssumptionBounded.isUnit_kktMatrix_true (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq
    WSeq) (k : ℕ) : IsUnit (kktMatrix (WSeq k) (P.trueBarrierJac (zSeq k))) :=
  (kkt_unique_of_sol (hBnd.unique_sol_true k)).1

theorem AssumptionBounded.hasFullRowRank_noisy (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq
    WSeq) (k : ℕ) : (O.barrierJac (zSeq k)).HasFullRowRank :=
  (kkt_unique_of_sol (hBnd.unique_sol_noisy k)).2

theorem AssumptionBounded.hasFullRowRank_true (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq
    WSeq) (k : ℕ) : (P.trueBarrierJac (zSeq k)).HasFullRowRank :=
  (kkt_unique_of_sol (hBnd.unique_sol_true k)).2

end AssumptionBoundedLemmas

/-- Uniform boundedness of slack variables `‖s_k‖ ≤ s_sup`
(`Assumption 4.2`). -/
@[expose] def AssumptionSBounded (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Prop :=
  ∃ sSup : ℝ, 0 < sSup ∧ ∀ k, ‖primalS (zSeq k)‖ ≤ sSup

theorem AssumptionSBounded.def (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    AssumptionSBounded zSeq ↔ ∃ sSup : ℝ, 0 < sSup ∧ ∀ k, ‖primalS (zSeq k)‖ ≤ sSup := by rfl

theorem trueBarrierObj_bddBelow_of_assumptionSBounded {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k))) (hS : AssumptionSBounded zSeq)
    {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ k i, 0 < primalS (zSeq k) i) :
    ∃ fBarInf : ℝ, ∀ k, fBarInf ≤ P.trueBarrierObj μ (zSeq k) := by
  obtain ⟨fInf, hfInf⟩ := hErr.bddBelow_fBar0; obtain ⟨sSup, _, hsSup⟩ := hS
  refine ⟨fInf - μ * ((q : ℝ) * Real.log sSup), fun k ↦ ?_⟩; rw [NlpProblem.trueBarrierObj_def]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin q) _ ↦ Real.log_le_log (hs k i)
    ((le_abs_self _).trans ((PiLp.norm_apply_le (primalS (zSeq k)) i).trans (hsSup k)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith [hfInf (primalX (zSeq k)) (hErr.iter_mem k)]

theorem trueMerit_bddBelow_of_assumptionSBounded {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {tauSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq) {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ k i, 0 < primalS (zSeq k) i)
    (htau_nn : ∀ k, 0 ≤ tauSeq k) (htau_le : ∃ tau0 : ℝ, ∀ k, tauSeq k ≤ tau0) :
    ∃ mInf : ℝ, ∀ k, mInf ≤ P.trueMerit μ (tauSeq k) (zSeq k) := by
  obtain ⟨fBarInf, hf⟩ := trueBarrierObj_bddBelow_of_assumptionSBounded hErr hS hμ hs
  obtain ⟨tau0, htau0⟩ := htau_le; refine ⟨min (tau0 * fBarInf) 0, fun k ↦ ?_⟩
  rw [NlpProblem.trueMerit_def]; have hmul := mul_le_mul_of_nonneg_left (hf k) (htau_nn k)
  rcases le_or_gt 0 fBarInf with hf0 | hf0
  exacts [by linarith [min_le_right (tau0 * fBarInf) 0, mul_nonneg (htau_nn k) hf0,
      norm_nonneg (P.trueBarrierCon (zSeq k))],
    by linarith [min_le_left (tau0 * fBarInf) 0, mul_le_mul_of_nonpos_right (htau0 k) hf0.le,
      norm_nonneg (P.trueBarrierCon (zSeq k))]]

theorem trueGrad_trueJac_bdd_of_assumptionSBounded {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k))) (hS : AssumptionSBounded zSeq)
    (μ : ℝ) : ∃ gSup JSup : ℝ, 0 < gSup ∧ 0 < JSup ∧ ∀ k,
      ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup ∧ ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup := by
  obtain ⟨g0Sup, _, hg0⟩ := hErr.bdd_trueGrad0
  obtain ⟨J0Sup, hJ0_pos, hJ0⟩ := hErr.bdd_trueJacI; obtain ⟨sSup, hsSup_pos, hsSup⟩ := hS
  refine ⟨g0Sup + |μ| * Real.sqrt q, J0Sup + sSup, by positivity, add_pos hJ0_pos hsSup_pos,
    fun k ↦ ?_⟩
  rw [NlpProblem.trueBarrierGrad_def, NlpProblem.trueBarrierJac_def]
  exact ⟨(norm_combinedGrad_le _ _).trans (add_le_add (hg0 _ (hErr.iter_mem k)) le_rfl),
    (l2_opNorm_combinedJac_le _ _).trans (add_le_add (hJ0 _ (hErr.iter_mem k)) (hsSup k))⟩

/-- Non-terminating run of `Algorithm 1` along with its noiseless shadow
sequences (`vBarSeq`, `uBarSeq`, `dBarSeq`, `yBarSeq`, `tauBarSeq`). -/
structure IsAlgoRun (P : NlpProblem n q) (O : NoisyOracle n q) (ε : NoiseBounds) (p : AlgoParams)
    (μ : ℝ) (y0 : EuclideanSpace ℝ (Fin q))
    (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (ySeq : ℕ → EuclideanSpace ℝ (Fin q)) (tauSeq alphaMaxSeq alphaSeq : ℕ → ℝ)
    (vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)) (tauBarSeq : ℕ → ℝ) : Prop where
  params_inRange : p.InRange
  noise_pos : ε.IsPos
  mu_pos : 0 < μ
  init_s_pos : ∀ i, 0 < primalS (zSeq 0) i
  init_c_nonneg : ∀ i, 0 ≤ O.barrierCon (zSeq 0) i
  init_y : ySeq 0 = y0
  no_tm1 : ∀ k, ¬ ((O.barrierJac (zSeq k))ᵀ.toEuclideanLin (O.barrierCon (zSeq k)) = 0 ∧
    ¬ ∀ i, O.cI (primalX (zSeq k)) i ≤ 0)
  normal_step : ∀ k, IsNormalTRStep (O.barrierJac (zSeq k)) (O.barrierCon (zSeq k)) p.omega (vSeq k)
  newton_step : ∀ k, IsPerturbedNewtonSol (WSeq k) (O.barrierJac (zSeq k))
    (O.barrierGrad μ (zSeq k)) (vSeq k) (dSeq k) (ySeq (k + 1))
  no_tm2 : ∀ k, ¬ ((O.barrierJac (zSeq k))ᵀ.toEuclideanLin (O.barrierCon (zSeq k)) = 0 ∧
    O.barrierGrad μ (zSeq k) + (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (ySeq (k + 1)) = 0)
  tau_step : ∀ k, tauSeq k = tauStep p.sigma p.deltaTau
    (if k = 0 then p.tauNegOne else tauSeq (k - 1)) (O.barrierGrad μ (zSeq k))
    (O.barrierCon (zSeq k)) (O.barrierJac (zSeq k)) (WSeq k) (vSeq k) (tangStep (dSeq k) (vSeq k))
    (dSeq k)
  alpha_max_spec : ∀ k,
    IsFracToBoundary p.etaS (primalS (zSeq k)) (primalS (dSeq k)) (alphaMaxSeq k)
  alpha_step : ∀ k, ∃ j : ℕ, alphaSeq k = (1 / 2 : ℝ) ^ j * alphaMaxSeq k ∧
    SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) (alphaSeq k) (zSeq k) (dSeq k) ∧
    ∀ j' < j, ¬ SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k)
      ((1 / 2 : ℝ) ^ j' * alphaMaxSeq k) (zSeq k) (dSeq k)
  x_next : ∀ k, primalX (zSeq (k + 1)) = primalX (zSeq k) + alphaSeq k • primalX (dSeq k)
  s_next : ∀ k, primalS (zSeq (k + 1)) = slackReset O (primalX (zSeq (k + 1)))
    (primalS (zSeq k) + alphaSeq k • (diagMat (primalS (zSeq k))).toEuclideanLin (primalS (dSeq k)))
  normal_step_true : ∀ k,
    IsNormalTRStep (P.trueBarrierJac (zSeq k)) (P.trueBarrierCon (zSeq k)) p.omega (vBarSeq k)
  newton_step_true : ∀ k, IsPerturbedNewtonSol (WSeq k) (P.trueBarrierJac (zSeq k))
    (P.trueBarrierGrad μ (zSeq k)) (vBarSeq k) (dBarSeq k) (yBarSeq (k + 1))
  u_bar_eq : ∀ k, uBarSeq k = tangStep (dBarSeq k) (vBarSeq k)
  tau_bar_step : ∀ k,
    tauBarSeq k = tauStep p.sigma p.deltaTau (if k = 0 then p.tauNegOne else tauBarSeq (k - 1))
      (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k))
      (WSeq k) (vBarSeq k) (uBarSeq k) (dBarSeq k)

section RunInvariants

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
  {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

theorem IsAlgoRun.s_pos (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∀ k i, 0 < primalS (zSeq k) i := by
  intro k; induction k with
  | zero => exact h.init_s_pos
  | succ k ih =>
      intro i; rw [h.s_next k]; refine pos_slackReset O _ (fun m ↦ ?_) i
      have hmax := (isFracToBoundary_iff h.params_inRange.etaS_pos ih (primalS (dSeq k))
        (alphaMaxSeq k)).mp (h.alpha_max_spec k)
      obtain ⟨j, hj_eq, _, _⟩ := h.alpha_step k
      have hb_pos := fracToBoundaryBound_pos h.params_inRange.etaS_pos (primalS (dSeq k))
      have hα_pos : 0 < alphaSeq k := by rw [hj_eq, hmax]; positivity
      have hα_le : alphaSeq k ≤ fracToBoundaryBound p.etaS (primalS (dSeq k)) := by
        rw [hj_eq, hmax]
        exact mul_le_of_le_one_left hb_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hcomp := neg_etaS_le_mul_of_le_fracToBoundaryBound h.params_inRange.etaS_pos.le
        hα_pos.le hα_le m
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat_toEuclideanLin_apply]
      linarith [mul_pos (sub_pos.mpr h.params_inRange.etaS_lt_one) (ih m),
        mul_le_mul_of_nonneg_right hcomp (ih m).le]

theorem IsAlgoRun.barrierCon_nonneg (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) (i : Fin q) :
    0 ≤ O.barrierCon (zSeq k) i := by
  cases k with
  | zero => exact h.init_c_nonneg i
  | succ k =>
      have hcon := barrierCon_slackReset_nonneg O (primalX (zSeq (k + 1)))
        (primalS (zSeq k) + alphaSeq k • (diagMat (primalS (zSeq k))).toEuclideanLin
          (primalS (dSeq k))) i
      rwa [← h.s_next k, mkPrimal_primalX_primalS] at hcon

theorem IsAlgoRun.alphaMaxSeq_pos (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    0 < alphaMaxSeq k := (h.alpha_max_spec k).1.1.1
theorem IsAlgoRun.alphaMaxSeq_le_one (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    alphaMaxSeq k ≤ 1 := (h.alpha_max_spec k).1.1.2
theorem IsAlgoRun.alphaSeq_pos (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) : 0 < alphaSeq k :=
  let ⟨j, hj, _⟩ := h.alpha_step k; hj ▸ mul_pos (pow_pos (by norm_num) j) (h.alphaMaxSeq_pos k)
theorem IsAlgoRun.alphaSeq_le_alphaMaxSeq (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    alphaSeq k ≤ alphaMaxSeq k :=
  let ⟨_, hj, _⟩ := h.alpha_step k
  hj ▸ mul_le_of_le_one_left (h.alphaMaxSeq_pos k).le (pow_le_one₀ (by norm_num) (by norm_num))
theorem IsAlgoRun.alphaSeq_armijo (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta (tauSeq k) (alphaSeq k) (zSeq k) (dSeq k) :=
  (h.alpha_step k).choose_spec.2.1

private lemma tauSeq_nonneg_aux {p : AlgoParams} (hp : p.InRange) {tauSeq : ℕ → ℝ}
    {g v u d : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {c : ℕ → EuclideanSpace ℝ (Fin q)}
    {J : ℕ → Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {W : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hstep : ∀ k, tauSeq k = tauStep p.sigma p.deltaTau
      (if k = 0 then p.tauNegOne else tauSeq (k - 1)) (g k) (c k) (J k) (W k) (v k) (u k) (d k))
    (hprog : ∀ k, 0 ≤ ‖c k‖ - ‖c k + (J k).toEuclideanLin (v k)‖) : ∀ k, 0 ≤ tauSeq k := by
  intro k; induction k with
  | zero =>
      exact (hstep 0).symm ▸ tauStep_nonneg hp.sigma_lt_one.le hp.deltaTau_lt_one.le
        hp.tauNegOne_pos.le _ _ _ _ _ _ _ (hprog 0)
  | succ k ih =>
      exact (hstep (k + 1)).symm ▸ tauStep_nonneg hp.sigma_lt_one.le
        hp.deltaTau_lt_one.le ih _ _ _ _ _ _ _ (hprog (k + 1))

private lemma tauSeq_antitone_aux {p : AlgoParams} (hp : p.InRange) {tauSeq : ℕ → ℝ}
    {g v u d : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {c : ℕ → EuclideanSpace ℝ (Fin q)}
    {J : ℕ → Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {W : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hnn : ∀ k, 0 ≤ tauSeq k)
    (hstep : ∀ k, tauSeq k = tauStep p.sigma p.deltaTau
      (if k = 0 then p.tauNegOne else tauSeq (k - 1)) (g k) (c k) (J k) (W k) (v k) (u k) (d k)) :
    Antitone tauSeq := antitone_nat_of_succ_le fun k ↦ by
  rw [hstep (k + 1)]; exact tauStep_le p.sigma p.deltaTau hp.deltaTau_pos.le (hnn k) _ _ _ _ _ _ _

private lemma tauSeq_pos_aux {p : AlgoParams} (hp : p.InRange) {tauSeq : ℕ → ℝ}
    {g v u d : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {c : ℕ → EuclideanSpace ℝ (Fin q)}
    {y : ℕ → EuclideanSpace ℝ (Fin q)} {J : ℕ → Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {W : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hstep : ∀ k, tauSeq k = tauStep p.sigma p.deltaTau
      (if k = 0 then p.tauNegOne else tauSeq (k - 1)) (g k) (c k) (J k) (W k) (v k) (u k) (d k))
    (hv : ∀ k, IsNormalTRStep (J k) (c k) p.omega (v k))
    (hsol : ∀ k, IsPerturbedNewtonSol (W k) (J k) (g k) (v k) (d k) (y (k + 1)))
    (hu : ∀ k, u k = tangStep (d k) (v k))
    (hpsd : ∀ k q, (J k).toEuclideanLin q = 0 → 0 ≤ ⟪q, (W k).toEuclideanLin q⟫_ℝ) :
    ∀ k, 0 < tauSeq k := by
  intro k; induction k with
  | zero =>
      exact (hstep 0).symm ▸ tauStep_pos_of_pos hp.sigma_lt_one hp.deltaTau_lt_one
        hp.tauNegOne_pos hp.omega_pos (hv 0) (hsol 0) (hu 0) (hpsd 0)
  | succ k ih =>
      exact (hstep (k + 1)).symm ▸ tauStep_pos_of_pos hp.sigma_lt_one hp.deltaTau_lt_one
        ih hp.omega_pos (hv (k + 1)) (hsol (k + 1)) (hu (k + 1)) (hpsd (k + 1))

theorem IsAlgoRun.tauSeq_nonneg (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) : 0 ≤ tauSeq k :=
  tauSeq_nonneg_aux h.params_inRange h.tau_step
    (fun j ↦ (h.normal_step j).progress_nonneg h.params_inRange.omega_pos.le) k
theorem IsAlgoRun.tauSeq_antitone (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) : Antitone tauSeq :=
  tauSeq_antitone_aux h.params_inRange h.tauSeq_nonneg h.tau_step
theorem IsAlgoRun.tauSeq_le_tau0 (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    tauSeq k ≤ tauSeq 0 := h.tauSeq_antitone (Nat.zero_le k)
theorem IsAlgoRun.tauSeq_le_tauNegOne (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    tauSeq k ≤ p.tauNegOne := by
  refine (h.tauSeq_le_tau0 k).trans ?_; rw [h.tau_step 0]; simp only [↓reduceIte]
  exact tauStep_le _ _ h.params_inRange.deltaTau_pos.le
    h.params_inRange.tauNegOne_pos.le _ _ _ _ _ _ _
theorem IsAlgoRun.tauSeq_pos (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (k : ℕ) : 0 < tauSeq k :=
  let ⟨_, hσW, hpsd⟩ := hBnd.posDef_null
  tauSeq_pos_aux h.params_inRange h.tau_step h.normal_step h.newton_step (fun _ ↦ rfl)
    (fun k q hq ↦ (mul_nonneg hσW.le (sq_nonneg ‖q‖)).trans (hpsd k q (Or.inl hq))) k

theorem IsAlgoRun.tauBarSeq_nonneg (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    0 ≤ tauBarSeq k :=
  tauSeq_nonneg_aux h.params_inRange h.tau_bar_step
    (fun j ↦ (h.normal_step_true j).progress_nonneg h.params_inRange.omega_pos.le) k
theorem IsAlgoRun.tauBarSeq_antitone (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) : Antitone tauBarSeq :=
  tauSeq_antitone_aux h.params_inRange h.tauBarSeq_nonneg h.tau_bar_step
theorem IsAlgoRun.tauBarSeq_le_tau0 (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    tauBarSeq k ≤ tauBarSeq 0 := h.tauBarSeq_antitone (Nat.zero_le k)
theorem IsAlgoRun.tauBarSeq_le_tauNegOne (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    tauBarSeq k ≤ p.tauNegOne := by
  refine (h.tauBarSeq_le_tau0 k).trans ?_; rw [h.tau_bar_step 0]; simp only [↓reduceIte]
  exact tauStep_le _ _ h.params_inRange.deltaTau_pos.le
    h.params_inRange.tauNegOne_pos.le _ _ _ _ _ _ _
theorem IsAlgoRun.tauBarSeq_pos (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq
    alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (k : ℕ) : 0 < tauBarSeq k :=
  let ⟨_, hσW, hpsd⟩ := hBnd.posDef_null
  tauSeq_pos_aux h.params_inRange h.tau_bar_step h.normal_step_true h.newton_step_true
    h.u_bar_eq (fun k q hq ↦ (mul_nonneg hσW.le (sq_nonneg ‖q‖)).trans (hpsd k q (Or.inr hq))) k

theorem IsAlgoRun.modelRedCond_noisy (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    ModelRedCond p.sigma (O.barrierGrad μ (zSeq k)) (WSeq k) (O.barrierCon (zSeq k))
      (O.barrierJac (zSeq k)) (vSeq k) (tangStep (dSeq k) (vSeq k)) (dSeq k) (tauSeq k) := by
  rw [h.tau_step k]
  refine modelRedCond_tauStep h.params_inRange.sigma_lt_one.le h.params_inRange.deltaTau_lt_one.le
    ?_ _ _ _ _ (h.newton_step k).2 ((h.normal_step k).progress_nonneg h.params_inRange.omega_pos.le)
  split_ifs; exacts [h.params_inRange.tauNegOne_pos.le, h.tauSeq_nonneg (k - 1)]

theorem IsAlgoRun.modelRedCond_true (h : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
    tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    ModelRedCond p.sigma (P.trueBarrierGrad μ (zSeq k)) (WSeq k) (P.trueBarrierCon (zSeq k))
      (P.trueBarrierJac (zSeq k)) (vBarSeq k) (uBarSeq k) (dBarSeq k) (tauBarSeq k) := by
  rw [h.tau_bar_step k]
  refine modelRedCond_tauStep h.params_inRange.sigma_lt_one.le h.params_inRange.deltaTau_lt_one.le
    ?_ _ _ _ _ (h.newton_step_true k).2
    ((h.normal_step_true k).progress_nonneg h.params_inRange.omega_pos.le)
  split_ifs; exacts [h.params_inRange.tauNegOne_pos.le, h.tauBarSeq_nonneg (k - 1)]

end RunInvariants

end AssumptionsAndRun

/-! ### 7. Well-Posedness Lemma (`body.tex:320`) and Concrete `Fin 2` Witnesses -/

section WellPosednessAndWitnesses

variable {n q : ℕ}

theorem hasFullRowRank_combinedJac_of_pos (J0 : Matrix (Fin q) (Fin n) ℝ)
    {s : EuclideanSpace ℝ (Fin q)} (hs : ∀ i, 0 < s i) : (combinedJac J0 s).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]; intro y₁ y₂ hy
  have hmul : (combinedJac J0 s)ᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  have hsub : (combinedJac J0 s)ᵀ.toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
    ext (i | j); exacts [congrFun hmul (Sum.inl i), congrFun hmul (Sum.inr j)]
  rw [transpose_combinedJac_toEuclideanLin] at hsub; ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin q) ↦ primalS z i) hsub
  simp only [primalS_mkPrimal, diagMat_toEuclideanLin_apply, primalS_zero, PiLp.zero_apply] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hs i).ne')

theorem existsUnique_perturbedNewtonSol_of_spd_null
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    (hJ : J.HasFullRowRank)
    (hspd : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      J.toEuclideanLin p = 0 → p ≠ 0 → 0 < ⟪p, W.toEuclideanLin p⟫_ℝ) :
    IsUnit (kktMatrix W J) ∧ ∀ g v : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      ∃! p : EuclideanSpace ℝ (Fin n ⊕ Fin q) × EuclideanSpace ℝ (Fin q),
        IsPerturbedNewtonSol W J g v p.1 p.2 := by
  have hinj : Function.Injective (kktMatrix W J).mulVec := by
    intro p₁ p₂ hp
    have hdiff : kktMatrix W J *ᵥ (p₁ - p₂) = 0 := by rw [Matrix.mulVec_sub, hp, sub_self]
    let d : EuclideanSpace ℝ (Fin n ⊕ Fin q) := WithLp.toLp 2 ((p₁ - p₂) ∘ Sum.inl)
    let y : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 ((p₁ - p₂) ∘ Sum.inr)
    have hsol : IsPerturbedNewtonSol W J 0 0 d y :=
      (isPerturbedNewtonSol_iff_kktMatrix_mulVec W J 0 0 d y).mpr (by
        rw [show Sum.elim d.ofLp y.ofLp = p₁ - p₂ from by ext (i | j) <;> rfl, hdiff]
        ext (i | j) <;> simp)
    have hJd : J.toEuclideanLin d = 0 := by simpa only [map_zero] using hsol.2
    have hinner : ⟪d, W.toEuclideanLin d⟫_ℝ = 0 := by
      have hWd : W.toEuclideanLin d = -Jᵀ.toEuclideanLin y :=
        eq_neg_of_add_eq_zero_left (by simpa only [neg_zero] using hsol.1)
      rw [hWd, inner_neg_right, inner_eq_transpose_toEuclideanLin, Matrix.transpose_transpose,
        hJd, inner_zero_left, neg_zero]
    have hd0 : d = 0 := by by_contra hne; exact lt_irrefl 0 (hinner ▸ hspd d hJd hne)
    have hJy : Jᵀ.toEuclideanLin y = 0 := by
      have h := hsol.1; rwa [hd0, map_zero, zero_add, neg_zero] at h
    have hy0 : y = 0 := WithLp.ofLp_injective 2 <|
      (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hJ)
        (by simpa [Matrix.mulVec_zero] using congrArg WithLp.ofLp hJy)
    exact sub_eq_zero.mp (funext fun x ↦ by
      rcases x with i | j
      exacts [congrFun (congrArg WithLp.ofLp hd0) i, congrFun (congrArg WithLp.ofLp hy0) j])
  have hunit := Matrix.mulVec_injective_iff_isUnit.mp hinj; refine ⟨hunit, fun g v ↦ ?_⟩
  obtain ⟨p₀, hp₀, hp_uniq⟩ := (isUnit_kktMatrix_iff_existsUnique_sol W J).mp hunit
    (Sum.elim (-g).ofLp (J.toEuclideanLin v).ofLp)
  have hp₀_eq : Sum.elim (WithLp.toLp 2 (p₀ ∘ Sum.inl)).ofLp
      (WithLp.toLp 2 (p₀ ∘ Sum.inr)).ofLp = p₀ := by ext (i | j) <;> rfl
  refine ⟨(WithLp.toLp 2 (p₀ ∘ Sum.inl), WithLp.toLp 2 (p₀ ∘ Sum.inr)),
    (isPerturbedNewtonSol_iff_kktMatrix_mulVec W J g v _ _).mpr (hp₀_eq ▸ hp₀), fun ⟨d, y⟩ hs ↦ ?_⟩
  have heq := hp_uniq _ ((isPerturbedNewtonSol_iff_kktMatrix_mulVec W J g v d y).mp hs)
  ext x <;> [exact congrFun heq (Sum.inl x); exact congrFun heq (Sum.inr x)]

private lemma diagMat_onesVec_toEuclideanLin (x : EuclideanSpace ℝ (Fin q)) :
    (diagMat (onesVec q)).toEuclideanLin x = x := by
  ext i; simp [diagMat_toEuclideanLin_apply, onesVec_apply]

private lemma hessianBlock_one_ones_toEuclideanLin (p : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    (hessianBlock (1 : Matrix (Fin n) (Fin n) ℝ) (diagMat (onesVec q))).toEuclideanLin p = p := by
  apply WithLp.ofLp_injective 2; change hessianBlock 1 (diagMat (onesVec q)) *ᵥ p.ofLp = p.ofLp
  simp only [hessianBlock_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.one_mulVec]
  ext (i | j)
  exacts [rfl, congrFun (congrArg WithLp.ofLp
    (diagMat_onesVec_toEuclideanLin (WithLp.toLp 2 (p.ofLp ∘ Sum.inr)))) j]

/-- Well-Posedness Lemma (`body.tex:320`, repaired with `0 < s_k` per Formalization Note 2). -/
theorem wellPosed_algo_step {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) {p : AlgoParams} (hp : p.InRange) {μ tauPrev : ℝ}
    (htauPrev : 0 < tauPrev) {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X)
    (hs : ∀ i, 0 < primalS z i) (W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ)
    (hW_block : ∃ (H : Matrix (Fin n) (Fin n) ℝ) (σDiag : EuclideanSpace ℝ (Fin q)),
      H.IsSymm ∧ (∀ i, 0 < σDiag i) ∧ W = hessianBlock H (diagMat σDiag))
    (hW_spd : ∀ w : EuclideanSpace ℝ (Fin n ⊕ Fin q),
      (O.barrierJac z).toEuclideanLin w = 0 → w ≠ 0 → 0 < ⟪w, W.toEuclideanLin w⟫_ℝ) :
    ((O.barrierJac z)ᵀ.toEuclideanLin (O.barrierCon z) = 0 ∧
        ¬ ∀ i, O.cI (primalX z) i ≤ 0) ∨
      ∃ (v d : EuclideanSpace ℝ (Fin n ⊕ Fin q)) (yNext : EuclideanSpace ℝ (Fin q)),
        IsNormalTRStep (O.barrierJac z) (O.barrierCon z) p.omega v ∧
        IsPerturbedNewtonSol W (O.barrierJac z) (O.barrierGrad μ z) v d yNext ∧
        (∀ d' y', IsPerturbedNewtonSol W (O.barrierJac z) (O.barrierGrad μ z) v d' y' →
          d' = d ∧ y' = yNext) ∧
        (((O.barrierJac z)ᵀ.toEuclideanLin (O.barrierCon z) = 0 ∧
            O.barrierGrad μ z + (O.barrierJac z)ᵀ.toEuclideanLin yNext = 0) ∨
          ∃ (τ αMax α : ℝ) (j : ℕ) (zNext : EuclideanSpace ℝ (Fin n ⊕ Fin q)),
            τ = tauStep p.sigma p.deltaTau tauPrev (O.barrierGrad μ z) (O.barrierCon z)
              (O.barrierJac z) W v (tangStep d v) d ∧
            0 < τ ∧ τ ≤ tauPrev ∧
            ModelRedCond p.sigma (O.barrierGrad μ z) W (O.barrierCon z) (O.barrierJac z)
              v (tangStep d v) d τ ∧
            IsFracToBoundary p.etaS (primalS z) (primalS d) αMax ∧
            0 < αMax ∧ αMax ≤ 1 ∧ α = (1 / 2 : ℝ) ^ j * αMax ∧ 0 < α ∧ α ≤ αMax ∧
            SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta τ α z d ∧
            (∀ j' < j, ¬ SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta τ
              ((1 / 2 : ℝ) ^ j' * αMax) z d) ∧
            primalX zNext = primalX z + α • primalX d ∧
            primalS zNext = slackReset O (primalX zNext)
              (primalS z + α • (diagMat (primalS z)).toEuclideanLin (primalS d)) ∧
            (∀ i, 0 < primalS zNext i) ∧ (∀ i, 0 ≤ O.barrierCon zNext i)) := by
  rcases hW_block with ⟨_, _, _, _, _⟩
  by_cases htm1 : (O.barrierJac z)ᵀ.toEuclideanLin (O.barrierCon z) = 0 ∧
      ¬ ∀ i, O.cI (primalX z) i ≤ 0
  · exact Or.inl htm1
  · right; let v := normalTRStep (O.barrierJac z) (O.barrierCon z) p.omega
    have hv := normalTRStep_spec (O.barrierJac z) (O.barrierCon z) hp.omega_pos.le
    have hJ_rank : (O.barrierJac z).HasFullRowRank :=
      NoisyOracle.barrierJac_def O z ▸ hasFullRowRank_combinedJac_of_pos _ hs
    obtain ⟨⟨d, yNext⟩, hsol, huniq⟩ :=
      (existsUnique_perturbedNewtonSol_of_spd_null hJ_rank hW_spd).2 (O.barrierGrad μ z) v
    have huniq' : ∀ d' y', IsPerturbedNewtonSol W (O.barrierJac z) (O.barrierGrad μ z) v d' y' →
        d' = d ∧ y' = yNext := fun d' y' h' ↦
      Prod.ext_iff.mp (huniq (d', y') h')
    refine ⟨v, d, yNext, hv, hsol, huniq', ?_⟩
    by_cases htm2 : (O.barrierJac z)ᵀ.toEuclideanLin (O.barrierCon z) = 0 ∧
        O.barrierGrad μ z + (O.barrierJac z)ᵀ.toEuclideanLin yNext = 0
    · exact Or.inl htm2
    · right; let u := tangStep d v
      let τ := tauStep p.sigma p.deltaTau tauPrev (O.barrierGrad μ z) (O.barrierCon z)
        (O.barrierJac z) W v u d
      have hτ_pos := tauStep_pos_of_pos hp.sigma_lt_one hp.deltaTau_lt_one htauPrev hp.omega_pos
        hv hsol rfl (fun w hw ↦ by
          by_cases hw0 : w = 0
          · simp [hw0]
          · exact (hW_spd w hw hw0).le)
      have hτ_le := tauStep_le p.sigma p.deltaTau hp.deltaTau_pos.le htauPrev.le
        (O.barrierGrad μ z) (O.barrierCon z) (O.barrierJac z) W v u d
      have hmrc := modelRedCond_tauStep hp.sigma_lt_one.le hp.deltaTau_lt_one.le htauPrev.le
        (O.barrierGrad μ z) (O.barrierCon z) (O.barrierJac z) W (u := u) hsol.2
        (hv.progress_nonneg hp.omega_pos.le)
      let αMax := fracToBoundaryBound p.etaS (primalS d)
      have hαMax := isFracToBoundary_fracToBoundaryBound hp.etaS_pos hs (primalS d)
      have hArm_exists : ∃ j : ℕ,
          SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta τ ((1 / 2 : ℝ) ^ j * αMax) z d :=
        let ⟨j, _, hArm, _⟩ := exists_armijo_pow_two hErr μ p.etaPhi hp.zeta_pos
          hτ_pos.le hαMax.1.1.1 hx hs
        ⟨j, hArm⟩
      classical
      let j := Nat.find hArm_exists
      have hArm : SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta τ
          ((1 / 2 : ℝ) ^ j * αMax) z d := Nat.find_spec hArm_exists
      have hj_min : ∀ j' < j, ¬ SatisfiesArmijo O μ ε.epsF ε.epsC p.etaPhi p.zeta τ
          ((1 / 2 : ℝ) ^ j' * αMax) z d := fun j' hj' ↦ Nat.find_min hArm_exists hj'
      let α := (1 / 2 : ℝ) ^ j * αMax
      have hα_pos : 0 < α := mul_pos (pow_pos (by norm_num) j) hαMax.1.1.1
      have hα_le : α ≤ αMax :=
        mul_le_of_le_one_left hαMax.1.1.1.le (pow_le_one₀ (by norm_num) (by norm_num))
      let xNext := primalX z + α • primalX d
      let sTrial := primalS z + α • (diagMat (primalS z)).toEuclideanLin (primalS d)
      let sNext := slackReset O xNext sTrial; let zNext := mkPrimal xNext sNext
      have hsTrial_pos : ∀ i, 0 < sTrial i := fun i ↦ by
        have hcomp := neg_etaS_le_mul_of_le_fracToBoundaryBound hp.etaS_pos.le hα_pos.le hα_le i
        simp only [sTrial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          diagMat_toEuclideanLin_apply]
        linarith [mul_pos (sub_pos.mpr hp.etaS_lt_one) (hs i),
          mul_le_mul_of_nonneg_right hcomp (hs i).le]
      refine ⟨τ, αMax, α, j, zNext, rfl, hτ_pos, hτ_le, hmrc, hαMax, hαMax.1.1.1, hαMax.1.1.2,
        rfl, hα_pos, hα_le, hArm, hj_min, by rw [primalX_mkPrimal],
        by rw [primalS_mkPrimal, primalX_mkPrimal],
        fun i ↦ by simpa [zNext, sNext] using pos_slackReset O xNext hsTrial_pos i,
        fun i ↦ by simpa [zNext, sNext] using barrierCon_slackReset_nonneg O xNext sTrial i⟩

/-- Concrete `Fin 2` witnesses confirming non-vacuity and non-tautology. -/
theorem witness_isNormalTRStep_fin2 :
    let J : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := combinedJac 0 (onesVec 2)
    let c : EuclideanSpace ℝ (Fin 2) := onesVec 2
    IsNormalTRStep J c 1 (mkPrimal 0 (-c)) ∧ ¬ IsNormalTRStep J c 1 0 := by
  intro J c
  have hJt : Jᵀ.toEuclideanLin c = mkPrimal 0 c := by
    rw [show J = combinedJac 0 (onesVec 2) from rfl, transpose_combinedJac_toEuclideanLin,
      Matrix.transpose_zero, map_zero, LinearMap.zero_apply, diagMat_onesVec_toEuclideanLin]
  have hc_ne : Jᵀ.toEuclideanLin c ≠ 0 := fun h0 ↦ by
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalS z 0) h0
    rw [hJt, primalS_mkPrimal] at hi; simp [c, onesVec_apply] at hi
  refine ⟨⟨⟨-c, by rw [map_neg, hJt, ← mkPrimal_neg, neg_zero]⟩, ?_, fun w _ _ ↦ ?_⟩,
    (isNormalTRStep_zero_iff zero_lt_one).not.mpr hc_ne⟩
  · rw [hJt, one_mul, ← norm_neg (mkPrimal (0 : EuclideanSpace ℝ (Fin 2)) c), ← mkPrimal_neg,
      neg_zero]
  · rw [show c + J.toEuclideanLin (mkPrimal 0 (-c)) = 0 by
      rw [show J = combinedJac 0 (onesVec 2) from rfl, combinedJac_toEuclideanLin, primalX_mkPrimal,
        primalS_mkPrimal, map_zero, zero_add, diagMat_onesVec_toEuclideanLin, add_neg_cancel],
      norm_zero]; norm_num

theorem witness_isFracToBoundary_fin2 :
    let s : EuclideanSpace ℝ (Fin 2) := onesVec 2
    let ds : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ -1
    IsFracToBoundary (1 / 2) s ds (1 / 2) ∧ ¬ IsFracToBoundary (1 / 2) s ds 1 := by
  intro s ds; have hs : ∀ i : Fin 2, 0 < s i := fun _ ↦ by simp [s, onesVec_apply]
  have hbound : fracToBoundaryBound (1 / 2) ds = 1 / 2 := le_antisymm
    (by have h0 := fracToBoundaryBound_le_entry (1 / 2) ds 0; norm_num [ds] at h0; exact h0)
    (by rw [fracToBoundaryBound_def, le_fold_min_iff]
        exact ⟨by norm_num, fun i _ ↦ by fin_cases i <;> norm_num [ds]⟩)
  rw [isFracToBoundary_iff (by norm_num) hs ds, isFracToBoundary_iff (by norm_num) hs ds, hbound]
  constructor <;> norm_num

theorem witness_assumptionBounded_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (μ : ℝ)
      (zSeq vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq := by
  let P : NlpProblem 2 2 := { fBar0 := fun _ ↦ 0, cBarI := fun _ ↦ 0 }
  let O : NoisyOracle 2 2 := { f0 := fun _ ↦ 0, g0 := fun _ ↦ 0, cI := fun _ ↦ 0, JI := fun _ ↦ 0 }
  let W0 := hessianBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) (diagMat (onesVec 2))
  have hW_spd : ∀ p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), p ≠ 0 → 0 < ⟪p, W0.toEuclideanLin p⟫_ℝ :=
    fun p hp ↦ by rw [hessianBlock_one_ones_toEuclideanLin, real_inner_self_eq_norm_sq]; positivity
  have hJ_rank : ∀ J0 : Matrix (Fin 2) (Fin 2) ℝ, (combinedJac J0 (onesVec 2)).HasFullRowRank :=
    fun J0 ↦ hasFullRowRank_combinedJac_of_pos J0 (fun _ ↦ by simp [onesVec_apply])
  refine ⟨P, O, 1, fun _ ↦ mkPrimal 0 (onesVec 2), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ W0,
    ⟨fun _ ↦ ⟨1, onesVec 2, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply], rfl⟩,
     fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null
       (by rw [NoisyOracle.barrierJac_def, primalS_mkPrimal]; exact hJ_rank _)
       (fun p _ ↦ hW_spd p)).2 _ _,
     fun _ ↦ (existsUnique_perturbedNewtonSol_of_spd_null
       (by rw [NlpProblem.trueBarrierJac_def, primalS_mkPrimal]; exact hJ_rank _)
       (fun p _ ↦ hW_spd p)).2 _ _,
     ⟨1, zero_lt_one, fun _ p _ ↦ by
       rw [hessianBlock_one_ones_toEuclideanLin, real_inner_self_eq_norm_sq, one_mul]⟩,
     ⟨‖W0‖ + 1, by positivity, fun _ ↦ le_add_of_nonneg_right zero_le_one⟩⟩⟩

theorem witness_assumptionSBounded_fin2 :
    (∃ zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), AssumptionSBounded zSeq) ∧
      (∃ zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), ¬ AssumptionSBounded zSeq) := by
  refine ⟨⟨fun _ ↦ mkPrimal 0 (onesVec 2), ‖onesVec 2‖ + 1, by positivity, fun _ ↦ by simp⟩,
    ⟨fun k ↦ mkPrimal (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ (k + 1 : ℝ))), fun ⟨sSup, _, hs⟩ ↦ ?_⟩⟩
  let k := ⌈sSup⌉₊ + 1
  have hnorm : (k + 1 : ℝ) ≤ ‖primalS (mkPrimal (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ (k + 1 : ℝ))))‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)] using
      PiLp.norm_apply_le (WithLp.toLp 2 fun _ : Fin 2 ↦ (k + 1 : ℝ)) 0
  linarith [Nat.le_ceil sSup, hs k, show (⌈sSup⌉₊ : ℝ) < k + 1 by
    exact_mod_cast Nat.lt_add_of_pos_right (by omega : 0 < 2)]

end WellPosednessAndWitnesses

end

end Papers.arxiv_2502_11302
