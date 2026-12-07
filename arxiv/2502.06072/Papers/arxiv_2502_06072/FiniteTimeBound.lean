module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.OptimalityGap

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Time Bound, Vacuous-Budget Exact Optimality, and Constant Growth

This module builds on `OptimalityGap` to formalize the remaining main analytical conclusions of
Section 4 and Appendices H–I of `arXiv:2502.06072v6`:

* **Proposition 1 (`prop:finite-time-bound`)**: finite-time optimality gap
  $R^*(N, \bm{S}_0) - \frac{1}{T N}\sum_{t=0}^{T-1}\sum_{i=1}^N \mathbb{E}[r_i(S_{i,t}^\pi,
  A_{i,t}^\pi)] \le C_{\mathrm{ID}} / \sqrt{N} + C_{\mathrm{finite}} / T$ for all $T \ge 1$.
* **Vacuous-budget exact optimality (`Appendix.tex`)**: when $c_{\max} \le \alpha_{\min}$
  (in particular $c_{\max} < \alpha_{\min}$), all arms execute their ideal actions without
  truncation and $R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) = 0$.
* **Explicit polynomial bound on $C_{\mathrm{ID}}$ (`main.tex`, `Appendix.tex`)**:
  $C_{\mathrm{ID}} \le 10^{11} K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4 / \alpha_{\min}^6$
  under $\alpha_{\min} \le c_{\max}$ and $\tau \ge 1$, together with bounds on each intermediate
  constant $L_h, C_h, (1 - \gamma)^{-1}, \eta_c^{-1}, K_{\mathrm{conf}}, K_{\mathrm{mono}},
  K_{\mathrm{cov}}$.

## Main declarations

* `WCMDP.finiteTime_lpObj_sub_idPolicyWithReassignment_le`,
  `WCMDP.idPolicyWithReassignment_finiteTime_optimalityGap_le`:
  Proposition 1.
* `WCMDP.avgReward_idPolicyWithReassignment_eq_lpObj_of_cMax_le_alphaMin`,
  `WCMDP.idPolicyWithReassignment_optimalityGap_eq_zero_of_cMax_lt_alphaMin`:
  exact zero optimality gap when $c_{\max} \le \alpha_{\min}$.
* `WCMDP.idGapConst_le_poly`: explicit polynomial upper bound
  $O(K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4 / \alpha_{\min}^6)$ on $C_{\mathrm{ID}}$.

## Source correspondence

Corresponds to Section 4 (`\label{prop:finite-time-bound}`, inline bound on $C_{\mathrm{ID}}$)
and Appendices H–I of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Proposition 1 (`prop:finite-time-bound`, Finite-Time Optimality Gap) -/

section FiniteTimeBound

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Finite-time optimality gap relative to `M.lpObj y` for any LP-feasible solution `y`
satisfying Assumption 1 and any horizon `T ≥ 1`. -/
theorem finiteTime_lpObj_sub_idPolicyWithReassignment_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s₀ : Fin N → S) {T : ℕ} (hT : 1 ≤ T) :
    M.lpObj y - M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T ≤
      M.idGapConst τ / Real.sqrt N + M.finiteTimeGapConst τ / T := by
  by_cases hLh : 0 < M.lyapunovLipschitzConst τ
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hρ : 0 < M.rhoV τ := M.rhoV_pos hAss.tau_pos
    have h1 := M.finiteHorizon_lpObj_sub_idPolicyWithReassignment_le hAss s₀ hT
    have h2 := M.finiteHorizon_cesaro_mainLyapunov_le hAss s₀ hT
    have hV0 := M.reassignedMainLyapunov_le hAss (fun i ↦ s₀ (M.reassignPerm y hy i))
    have hV0_div : M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
        (M.rhoV τ * T) ≤ (M.lyapunovLipschitzConst τ * (N : ℝ)) / (M.rhoV τ * T) :=
      div_le_div_of_nonneg_right hV0 (mul_pos hρ hTpos).le
    have hcoeff_nn : 0 ≤ (2 * M.rMax + M.lyapunovLipschitzConst τ) /
        (M.lyapunovLipschitzConst τ * N) := by
      have hr := M.rMax_nonneg
      positivity
    have h3 : ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) ≤
        ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ((M.lyapunovLipschitzConst τ * (N : ℝ)) / (M.rhoV τ * T) +
            M.kV τ * Real.sqrt N / M.rhoV τ) :=
      mul_le_mul_of_nonneg_left (h2.trans (add_le_add hV0_div le_rfl)) hcoeff_nn
    have hfin_eq : ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ((M.lyapunovLipschitzConst τ * (N : ℝ)) / (M.rhoV τ * T)) =
        M.finiteTimeGapConst τ / T := by
      rw [M.finiteTimeGapConst_eq_of_pos hLh]
      field_simp [hLh.ne', hNpos.ne', hρ.ne', hTpos.ne']
    have h4 := M.coeff_mul_kV_div_rhoV_add_le_idGapConst hAss.tau_pos hLh
    rw [mul_add, hfin_eq] at h3
    linarith
  · have hLh_eq : M.lyapunovLipschitzConst τ = 0 :=
      le_antisymm (not_lt.mp hLh) (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)
    obtain ⟨hr0, _⟩ := M.rMax_eq_zero_of_lyapunovLipschitzConst_eq_zero hAss.tau_pos hLh_eq
    have hzero := M.lpObj_sub_avgReward_eq_zero_of_rMax_eq_zero
      (M.idPolicyWithReassignment y hy).toHistoryPolicy y hy s₀ hr0
    rw [hzero.1, hzero.2.2 T, sub_zero]
    exact add_nonneg (div_nonneg (M.idGapConst_pos hAss.tau_pos).le (Real.sqrt_nonneg N))
      (div_nonneg (M.finiteTimeGapConst_pos hAss.tau_pos).le (Nat.cast_nonneg T))

/-- **Proposition 1 (`\label{prop:finite-time-bound}`, finite-time optimality gap)**:
Under Assumption 1 (`IsUniformlyMixingUnichain`) for an optimal LP solution `y`, for any horizon
`T ≥ 1` the ID policy with reassignment satisfies
$$R^*(N, \bm{S}_0) - \frac{1}{T N} \sum_{t=0}^{T-1} \sum_{i=1}^N
\mathbb{E}[r_i(S_{i,t}^\pi, A_{i,t}^\pi)] \le \frac{C_{\mathrm{ID}}}{\sqrt{N}} +
\frac{C_{\mathrm{finite}}}{T},$$
where $C_{\mathrm{ID}}, C_{\mathrm{finite}} > 0$ are independent of $N$ and $T$. -/
theorem idPolicyWithReassignment_finiteTime_optimalityGap_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} (hy : M.IsOptimalLPSolution y) {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy.1 τ) (s₀ : Fin N → S) {T : ℕ} (hT : 1 ≤ T) :
    M.optimalAvgReward s₀ -
        M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ T ≤
      M.idGapConst τ / Real.sqrt N + M.finiteTimeGapConst τ / T := by
  have hopt : M.optimalAvgReward s₀ ≤ M.lpObj y :=
    (M.optimalAvgReward_le_lpOptimalValue s₀).trans_eq hy.lpObj_eq.symm
  exact (sub_le_sub_right hopt _).trans
    (M.finiteTime_lpObj_sub_idPolicyWithReassignment_le hAss s₀ hT)

end FiniteTimeBound

/-! ### 2. Exact Optimality Under Vacuous Budgets ($c_{\max} \le \alpha_{\min}$) -/

section VacuousBudget

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

private lemma isConformingPrefix_univ_of_cMax_le_alphaMin (M : WCMDP S A N K)
    (hc : M.cMax ≤ M.αMin) (s : Fin N → S) (aHat : Fin N → A) :
    M.IsConformingPrefix s aHat N := by
  rw [isConformingPrefix_iff, prefixSet_self]
  intro k
  calc
    ∑ i : Fin N, M.cost k i (s i) (aHat i)
        ≤ ∑ _i : Fin N, M.cMax := Finset.sum_le_sum fun i _ ↦ M.cost_le_cMax k i (s i) (aHat i)
    _ = (N : ℝ) * M.cMax := by simp
    _ ≤ (N : ℝ) * M.budget k :=
        mul_le_mul_of_nonneg_left (hc.trans (M.αMin_le_budget k)) (Nat.cast_nonneg N)
    _ = M.budget k * N := mul_comm _ _

private lemma conformingCount_eq_self_of_cMax_le_alphaMin (M : WCMDP S A N K)
    (hc : M.cMax ≤ M.αMin) (s : Fin N → S) (aHat : Fin N → A) :
    M.conformingCount s aHat = N :=
  le_antisymm (M.conformingCount_le s aHat)
    ((M.le_conformingCount_iff s aHat le_rfl).mpr
      (M.isConformingPrefix_univ_of_cMax_le_alphaMin hc s aHat))

private lemma idTruncate_eq_self_of_cMax_le_alphaMin (M : WCMDP S A N K)
    (hc : M.cMax ≤ M.αMin) (s : Fin N → S) (aHat : Fin N → A) :
    M.idTruncate s aHat = aHat := by
  funext i
  rw [idTruncate_apply, M.conformingCount_eq_self_of_cMax_le_alphaMin hc s aHat,
    ite_eq_left_iff]
  exact fun h ↦ absurd i.isLt h

private lemma idPolicy_actionPMF_eq_idealActionPMF_of_cMax_le_alphaMin (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (hc : M.cMax ≤ M.αMin)
    (s : Fin N → S) :
    (M.idPolicy y hy).actionPMF s = M.idealActionPMF y hy s := by
  rw [idPolicy_actionPMF]
  have hfun : M.idTruncate s = id := funext (M.idTruncate_eq_self_of_cMax_le_alphaMin hc s)
  rw [hfun, PMF.map_id]

section PathLawVacuous

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

private lemma pathLaw_idPolicy_joint_prob_of_cMax_le_alphaMin (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (hc : M.cMax ≤ M.αMin)
    (s₀ : Fin N → S) (t : ℕ) (i : Fin N) (s' : S) (a' : A) :
    (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real
        {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'} =
      (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real {ω | (ω t).1 i = s'} *
        (M.singleArmPolicy y hy i s' a').toReal := by
  let P := M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀
  let E : Set (ℕ → (Fin N → S) × (Fin N → A)) := {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'}
  let E₁ : Set (ℕ → (Fin N → S) × (Fin N → A)) := {ω | (ω t).1 i = s'}
  have hEm : MeasurableSet E :=
    ((measurableSet_singleton s').preimage
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t)))).inter
      ((measurableSet_singleton a').preimage
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))))
  have hE₁m : MeasurableSet E₁ :=
    (measurableSet_singleton s').preimage
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t)))
  let ψ : (Fin N → S) → (Fin N → A) → ℝ := fun u a ↦ if u i = s' ∧ a i = a' then 1 else 0
  have hP_E : P.real E = ∫ ω, ψ (ω t).1 (ω t).2 ∂P := by
    have hind : (fun ω ↦ ψ (ω t).1 (ω t).2) = E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [ψ, E, Set.indicator_apply]
    rw [hind, integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real]
  have hP_E₁ : P.real E₁ * (M.singleArmPolicy y hy i s' a').toReal =
      ∫ ω, (if (ω t).1 i = s' then (M.singleArmPolicy y hy i s' a').toReal else 0) ∂P := by
    have hind : (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
          if (ω t).1 i = s' then (M.singleArmPolicy y hy i s' a').toReal else 0) =
        E₁.indicator (fun _ ↦ (M.singleArmPolicy y hy i s' a').toReal) := by
      ext ω
      simp [E₁, Set.indicator_apply]
    rw [hind, integral_indicator_const _ hE₁m, smul_eq_mul, Measure.real]
  rw [hP_E, hP_E₁, ← integral_condExp (stateSigma_le t)]
  refine integral_congr_ae ?_
  filter_upwards [M.condExp_stationary_action (M.idPolicy y hy) s₀ t ψ] with ω hω
  rw [hω]
  dsimp only [ψ]
  rw [M.idPolicy_actionPMF_eq_idealActionPMF_of_cMax_le_alphaMin y hy hc]
  by_cases hs : (ω t).1 i = s'
  · simp only [hs, true_and, ↓reduceIte]
    have hsum := M.sum_idealActionPMF_eval y hy (ω t).1 i
      (fun a : A ↦ if a = a' then (1 : ℝ) else 0)
    rw [hs] at hsum
    have hrhs : (∑ a : A, (M.singleArmPolicy y hy i s' a).toReal *
        if a = a' then (1 : ℝ) else 0) = (M.singleArmPolicy y hy i s' a').toReal := by
      rw [Finset.sum_eq_single a']
      · simp
      · intro a _ ha; simp [ha]
      · intro hmem; exact absurd (Finset.mem_univ a') hmem
    exact hsum.trans hrhs
  · simp [hs]

private lemma pathLaw_idPolicy_arm_marginal_eq_pow (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (hc : M.cMax ≤ M.αMin)
    (s₀ : Fin N → S) (t : ℕ) (i : Fin N) (s : S) :
    (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real {ω | (ω t).1 i = s} =
      ((M.armTransitionMatrix y hy i ^ t) (s₀ i) s) := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    let P := M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀
    let E : Set (ℕ → (Fin N → S) × (Fin N → A)) := {ω | (ω 0).1 i = s}
    have hEm : MeasurableSet E :=
      (measurableSet_singleton s).preimage
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply 0)))
    have hind : P.real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real]
    have hcongr : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[P]
        fun _ ↦ if s₀ i = s then (1 : ℝ) else 0 := by
      filter_upwards [M.pathLaw_ae_eval_zero (M.idPolicy y hy).toHistoryPolicy s₀] with ω hω
      simp [E, Set.indicator_apply, hω]
    exact hind.trans ((integral_congr_ae hcongr).trans (by simp [P]))
  | succ t ih =>
    rw [M.pathLaw_arm_marginal_succ _ s₀ t i s, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hjoint := fun a' : A ↦
      M.pathLaw_idPolicy_joint_prob_of_cMax_le_alphaMin y hy hc s₀ t i s' a'
    calc
      (∑ a' : A, M.kernel i s' a' s *
          (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real
            {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'})
          = ∑ a' : A, M.kernel i s' a' s *
              ((M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real {ω | (ω t).1 i = s'} *
                (M.singleArmPolicy y hy i s' a').toReal) :=
            Finset.sum_congr rfl fun a' _ ↦ by rw [hjoint a']
      _ = (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).real {ω | (ω t).1 i = s'} *
            ∑ a' : A, M.kernel i s' a' s * (M.singleArmPolicy y hy i s' a').toReal := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a' _ ↦ by ring
      _ = ((M.armTransitionMatrix y hy i ^ t) (s₀ i) s') *
            M.armTransitionMatrix y hy i s' s := by
          rw [ih s', ← armTransitionMatrix_apply]

private lemma integral_idPolicy_arm_reward_eq_pow (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (hc : M.cMax ≤ M.αMin)
    (s₀ : Fin N → S) (t : ℕ) (i : Fin N) :
    (∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
        ∂M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀) =
      ∑ s : S, ((M.armTransitionMatrix y hy i ^ t) (s₀ i) s) * M.armReward y hy i s := by
  let P := M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀
  rw [← integral_condExp (stateSigma_le t)]
  have hcongr : P[fun ω ↦ M.reward i ((ω t).1 i) ((ω t).2 i) | stateSigma S A t] =ᵐ[P]
      fun ω ↦ M.armReward y hy i ((ω t).1 i) := by
    filter_upwards [M.condExp_stationary_action (M.idPolicy y hy) s₀ t
        (fun u a ↦ M.reward i (u i) (a i))] with ω hω
    rw [hω, M.idPolicy_actionPMF_eq_idealActionPMF_of_cMax_le_alphaMin y hy hc]
    exact M.sum_idealActionPMF_eval y hy (ω t).1 i (fun a ↦ M.reward i ((ω t).1 i) a)
  rw [integral_congr_ae hcongr]
  have hcomp := integral_comp_fintype (μ := P)
    (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1 i)
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t)))
    (fun s : S ↦ M.armReward y hy i s)
  rw [hcomp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.pathLaw_idPolicy_arm_marginal_eq_pow y hy hc s₀ t i s]

/-- Under vacuous budgets ($c_{\max} \le \alpha_{\min}$), whenever the induced single-armed
chains $P_i$ are unichain, the ID policy with reassignment achieves the LP objective value
$R(\pi, \bm{S}_0) = R_N^{\mathrm{rel}}(y)$. -/
theorem avgReward_idPolicyWithReassignment_eq_lpObj_of_cMax_le_alphaMin (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y) (hc : M.cMax ≤ M.αMin)
    (hu : ∀ i : Fin N, (M.armTransitionMatrix y hy i).IsUnichain) (s₀ : Fin N → S) :
    M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ = M.lpObj y := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  set s₀' := fun i ↦ s₀ (M.reassignPerm y hy i)
  have hc' : M'.cMax ≤ M'.αMin := by
    simpa [M', reindex_cMax, reindex_αMin] using hc
  have hu' : ∀ i : Fin N, (M'.armTransitionMatrix y' hy' i).IsUnichain := fun i ↦ by
    rw [M.armTransitionMatrix_reindex y hy (M.reassignPerm y hy) i]
    exact hu (M.reassignPerm y hy i)
  have hrew_fh : ∀ T : ℕ,
      M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S,
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ((M'.armTransitionMatrix y' hy' i ^ t) (s₀' i) s)) *
            M'.armReward y' hy' i s := fun T ↦ by
    rw [M.finiteHorizonAvgReward_idPolicyWithReassignment y hy s₀ T, finiteHorizonAvgReward_def]
    have hsum_t : (∑ t ∈ Finset.range T, (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, M'.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M'.pathLaw (M'.idPolicy y' hy').toHistoryPolicy s₀') =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S,
          (∑ t ∈ Finset.range T, ((M'.armTransitionMatrix y' hy' i ^ t) (s₀' i) s)) *
            M'.armReward y' hy' i s := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ t ∈ Finset.range T,
          (∫ ω, M'.reward i ((ω t).1 i) ((ω t).2 i)
              ∂M'.pathLaw (M'.idPolicy y' hy').toHistoryPolicy s₀') =
            ∑ s : S, ((M'.armTransitionMatrix y' hy' i ^ t) (s₀' i) s) *
              M'.armReward y' hy' i s := fun t _ ↦
        M'.integral_idPolicy_arm_reward_eq_pow y' hy' hc' s₀' t i
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hsum_t, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc]
  have hlim : Tendsto
      (M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀)
      atTop (𝓝 (M.lpObj y)) := by
    have hlp_eq : M.lpObj y = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S,
        armStationaryDist y' i s * M'.armReward y' hy' i s := by
      rw [← M.lpObj_reindex y (M.reassignPerm y hy), lpObj_def]
      refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact (M'.sum_armStationaryDist_mul_armReward y' hy' i).symm
    rw [hlp_eq]
    refine Filter.Tendsto.congr (fun T ↦ (hrew_fh T).symm) ?_
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun s _ ↦ ?_)
    have hpow_lim := (hu' i).tendsto_cesaro_pow (s₀' i) s
    have hstat_eq : (hu' i).stationary = armStationaryDist y' i :=
      ((hu' i).eq_stationary (isProbDist_armStationaryDist M' y' hy' i)
        (M'.isStationaryMeasure_armTransitionMatrix y' hy' i)).symm
    rw [hstat_eq] at hpow_lim
    exact hpow_lim.mul_const _
  exact hlim.limUnder_eq

/-- Under vacuous budgets ($c_{\max} \le \alpha_{\min}$, in particular $c_{\max} < \alpha_{\min}$),
for an optimal LP solution `y` whose single-armed chains are unichain, the ID policy with
reassignment has zero optimality gap: $R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) = 0$. -/
theorem idPolicyWithReassignment_optimalityGap_eq_zero_of_cMax_le_alphaMin (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} (hy : M.IsOptimalLPSolution y) (hc : M.cMax ≤ M.αMin)
    (hu : ∀ i : Fin N, (M.armTransitionMatrix y hy.1 i).IsUnichain) (s₀ : Fin N → S) :
    M.optimalAvgReward s₀ -
        M.avgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ = 0 := by
  have hhas := M.stationaryPolicy_hasAvgReward (M.idPolicyWithReassignment y hy.1) s₀
  have havg : M.avgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ = M.lpObj y :=
    M.avgReward_idPolicyWithReassignment_eq_lpObj_of_cMax_le_alphaMin hy.1 hc hu s₀
  have hopt_le : M.optimalAvgReward s₀ ≤ M.lpObj y :=
    (M.optimalAvgReward_le_lpOptimalValue s₀).trans_eq hy.lpObj_eq.symm
  have hopt_ge : M.lpObj y ≤ M.optimalAvgReward s₀ := by
    rw [← havg, hhas.avgReward_eq_liminf]
    exact M.liminfAvgReward_le_optimalAvgReward _ s₀
  linarith

/-- Strict-inequality corollary (`Appendix.tex`): if $c_{\max} < \alpha_{\min}$ and Assumption 1
holds, then $R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) = 0$. -/
theorem idPolicyWithReassignment_optimalityGap_eq_zero_of_cMax_lt_alphaMin (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} (hy : M.IsOptimalLPSolution y) {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy.1 τ) (hc : M.cMax < M.αMin) (s₀ : Fin N → S) :
    M.optimalAvgReward s₀ -
        M.avgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ = 0 :=
  M.idPolicyWithReassignment_optimalityGap_eq_zero_of_cMax_le_alphaMin hy hc.le hAss.unichain s₀

end PathLawVacuous

end VacuousBudget

/-! ### 3. Polynomial Dependence of Constants on $(K, r_{\max}, c_{\max}, \alpha_{\min}, \tau)$ -/

section PolynomialBounds

private lemma one_sub_inv_sqrt_exp_gt_one_third :
    (1 / 3 : ℝ) < 1 - 1 / Real.sqrt (Real.exp 1) := by
  have hexp_gt : (9 / 4 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt (Real.exp 1) := by
    calc
      (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
        norm_num
      _ < Real.sqrt (Real.exp 1) := Real.sqrt_lt_sqrt (by norm_num) hexp_gt
  have hinv_lt : 1 / Real.sqrt (Real.exp 1) < (2 / 3 : ℝ) := by
    rw [one_div_lt (by positivity) (by norm_num)]
    linarith
  linarith

lemma four_mul_le_cTau (τ : ℕ) : 4 * (τ : ℝ) ≤ cTau τ := by
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hden_pos : 0 < 1 - 1 / Real.sqrt (Real.exp 1) := by
    linarith [one_sub_inv_sqrt_exp_gt_one_third]
  have hden_lt : 1 - 1 / Real.sqrt (Real.exp 1) < 1 := by
    have : 0 < 1 / Real.sqrt (Real.exp 1) := by positivity
    linarith
  have hfrac : 4 ≤ 4 * Real.exp 1 / (1 - 1 / Real.sqrt (Real.exp 1)) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  rw [cTau_def]
  exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg τ)

lemma cTau_le_36_mul (τ : ℕ) : cTau τ ≤ 36 * (τ : ℝ) := by
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hden_gt : (1 / 3 : ℝ) < 1 - 1 / Real.sqrt (Real.exp 1) :=
    one_sub_inv_sqrt_exp_gt_one_third
  have hfrac : 4 * Real.exp 1 / (1 - 1 / Real.sqrt (Real.exp 1)) ≤ 36 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [cTau_def]
  exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg τ)

lemma one_div_one_sub_gammaMix_le {τ : ℕ} (hτ : 1 ≤ τ) :
    1 / (1 - gammaMix τ) ≤ 6 * (τ : ℝ) := by
  have hτpos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ1 : (1 : ℝ) ≤ τ := Nat.one_le_cast.mpr hτ
  set a : ℝ := 1 / (2 * (τ : ℝ))
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
    (show (0 : ℝ) ≤ 1 - 2 * a by linarith) (show (0 : ℝ) ≤ 2 * a by linarith) (by ring)
  have harg : (1 - 2 * a) * (0 : ℝ) + (2 * a) * (-(1 / 2 : ℝ)) = -a := by ring
  have hsqrt : Real.exp (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.exp 1) := by
    rw [eq_comm, one_div, Real.exp_neg, inv_inj,
      Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos 1).le (Real.exp_pos _).le, ← Real.exp_add]
    norm_num
  simp only [smul_eq_mul, Real.exp_zero, mul_one, hsqrt] at hconv
  rw [harg] at hconv
  have hgam_eq : gammaMix τ = Real.exp (-a) := by rw [gammaMix_def, neg_div]
  have hlin_id : 1 - 2 * a + 2 * a * (1 / Real.sqrt (Real.exp 1)) =
      1 - 2 * a * (1 - 1 / Real.sqrt (Real.exp 1)) := by ring
  have hpos_diff : 0 ≤ 1 - 1 / Real.sqrt (Real.exp 1) :=
    one_sub_inv_sqrt_exp_gt_one_third.le.trans' (by norm_num)
  have hgam_le : gammaMix τ ≤ 1 - a * (1 - 1 / Real.sqrt (Real.exp 1)) := by
    rw [hgam_eq]
    have ha_mul : 0 ≤ a * (1 - 1 / Real.sqrt (Real.exp 1)) := mul_nonneg ha0 hpos_diff
    linarith [hconv, hlin_id]
  have hsub_ge : 1 / (6 * (τ : ℝ)) ≤ 1 - gammaMix τ := by
    have h1 : 1 / (6 * (τ : ℝ)) = a * (1 / 3 : ℝ) := by dsimp [a]; ring
    have h2 : a * (1 / 3 : ℝ) ≤ a * (1 - 1 / Real.sqrt (Real.exp 1)) :=
      mul_le_mul_of_nonneg_left one_sub_inv_sqrt_exp_gt_one_third.le ha0
    linarith
  rw [div_le_iff₀ (sub_pos.mpr (gammaMix_lt_one hτ))]
  have hmul := mul_le_mul_of_nonneg_right hsub_ge (by positivity : (0 : ℝ) ≤ 6 * (τ : ℝ))
  have hid : (1 / (6 * (τ : ℝ))) * (6 * (τ : ℝ)) = 1 := by field_simp [hτpos.ne']
  linarith

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

lemma lyapunovLipschitzConst_le (M : WCMDP S A N K) (τ : ℕ) :
    M.lyapunovLipschitzConst τ ≤ 72 * max M.rMax M.cMax * (τ : ℝ) := by
  rw [lyapunovLipschitzConst_def, max_comm M.cMax M.rMax]
  have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
  calc
    2 * max M.rMax M.cMax * cTau τ ≤ 2 * max M.rMax M.cMax * (36 * (τ : ℝ)) :=
      mul_le_mul_of_nonneg_left (cTau_le_36_mul τ) (by positivity)
    _ = 72 * max M.rMax M.cMax * (τ : ℝ) := by ring

lemma lyapunovDriftConst_le (M : WCMDP S A N K) (τ : ℕ) :
    M.lyapunovDriftConst τ ≤ 144 * (K : ℝ) * max M.rMax M.cMax * (τ : ℝ) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
  have hsum : (K : ℝ) * M.cMax + M.rMax ≤ 2 * (K : ℝ) * max M.rMax M.cMax := by
    have h1 : M.cMax ≤ max M.rMax M.cMax := le_max_right _ _
    have h2 : M.rMax ≤ (K : ℝ) * max M.rMax M.cMax :=
      (le_max_left M.rMax M.cMax).trans (le_mul_of_one_le_left hR hK1)
    nlinarith
  rw [lyapunovDriftConst_def]
  calc
    2 * ((K : ℝ) * M.cMax + M.rMax) * cTau τ
        ≤ 2 * (2 * (K : ℝ) * max M.rMax M.cMax) * (36 * (τ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) (cTau_le_36_mul τ)
            (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
              (by linarith [one_sub_inv_sqrt_exp_gt_one_third])) (Nat.cast_nonneg τ))
            (by positivity)
    _ = 144 * (K : ℝ) * max M.rMax M.cMax * (τ : ℝ) := by ring

lemma reassignGroupSize_le (M : WCMDP S A N K) (hc : M.αMin ≤ M.cMax) :
    (M.reassignGroupSize : ℝ) ≤ 4 * (K : ℝ) * M.cMax / M.αMin := by
  have hα := M.αMin_pos
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hratio_ge : 4 ≤ 4 * (K : ℝ) * M.cMax / M.αMin := by
    rw [le_div_iff₀ hα]
    have hKm : M.αMin ≤ (K : ℝ) * M.cMax := hc.trans (le_mul_of_one_le_left M.cMax_nonneg hK1)
    linarith
  let x : ℝ := ((M.cMax - M.reassignCostThreshold) * K) /
    (M.αMin / 2 - M.reassignCostThreshold)
  have hx_nn : 0 ≤ x := by
    dsimp [x]; rw [reassignCostThreshold_def]
    have hnum : 0 ≤ M.cMax - M.αMin / 4 := by linarith
    have hden : 0 < M.αMin / 2 - M.αMin / 4 := by linarith
    positivity
  have hx_eq : x = 4 * (K : ℝ) * M.cMax / M.αMin - K := by
    dsimp [x]; rw [reassignCostThreshold_def]; field_simp [hα.ne']; ring
  have hceil : (Nat.ceil x : ℝ) ≤ 4 * (K : ℝ) * M.cMax / M.αMin := by
    have hlt := Nat.ceil_lt_add_one hx_nn
    linarith
  rw [reassignGroupSize_def]
  push_cast
  exact max_le (by linarith) hceil

lemma one_div_reassignSlope_le (M : WCMDP S A N K) (hc : M.αMin ≤ M.cMax) :
    1 / M.reassignSlope ≤ 16 * (K : ℝ) * M.cMax / M.αMin ^ 2 := by
  have hα := M.αMin_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hcpos : 0 < M.cMax := lt_of_lt_of_le hα hc
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hL_le := M.reassignGroupSize_le hc
  have hL_pos : (0 : ℝ) < M.reassignGroupSize := Nat.cast_pos.mpr M.reassignGroupSize_pos
  have h1 : M.αMin ^ 2 / (16 * (K : ℝ) * M.cMax) ≤ M.αMin / 3 := by
    have hden_pos : 0 < 16 * (K : ℝ) * M.cMax := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hKm : M.αMin ≤ (K : ℝ) * M.cMax := hc.trans (le_mul_of_one_le_left M.cMax_nonneg hK1)
    nlinarith
  have h2 : M.αMin ^ 2 / (16 * (K : ℝ) * M.cMax) ≤
      M.reassignCostThreshold / (M.reassignGroupSize : ℝ) := by
    rw [reassignCostThreshold_def, le_div_iff₀ hL_pos]
    have hmul := mul_le_mul_of_nonneg_left hL_le
      (div_nonneg (sq_nonneg M.αMin) (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ) * M.cMax))
    have hcancel : M.αMin ^ 2 / (16 * (K : ℝ) * M.cMax) *
        (4 * (K : ℝ) * M.cMax / M.αMin) = M.αMin / 4 := by
      field_simp [hα.ne', hKpos.ne', hcpos.ne']
      ring
    linarith
  have hslp_ge : M.αMin ^ 2 / (16 * (K : ℝ) * M.cMax) ≤ M.reassignSlope := by
    rw [reassignSlope_def]; exact le_min h1 h2
  rw [div_le_iff₀ M.reassignSlope_pos]
  have hmul := mul_le_mul_of_nonneg_right hslp_ge
    (div_nonneg (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ) * M.cMax) (sq_nonneg M.αMin))
  have hid : M.αMin ^ 2 / (16 * (K : ℝ) * M.cMax) * (16 * (K : ℝ) * M.cMax / M.αMin ^ 2) = 1 := by
    field_simp [hα.ne', hKpos.ne', hcpos.ne']
  linarith

lemma kConf_le (M : WCMDP S A N K) (hc : M.αMin ≤ M.cMax) :
    M.kConf ≤ 40 * (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2 := by
  have hα := M.αMin_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hcpos : 0 < M.cMax := lt_of_lt_of_le hα hc
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hslp := M.one_div_reassignSlope_le hc
  have hint_eq : M.reassignIntercept = M.αMin / 2 := by
    rw [reassignIntercept_def, reassignCostThreshold_def]; ring
  have hnum : 2 * (K : ℝ) * M.cMax + M.reassignIntercept ≤ (5 / 2 : ℝ) * (K : ℝ) * M.cMax := by
    have hKm : M.αMin ≤ (K : ℝ) * M.cMax := hc.trans (le_mul_of_one_le_left M.cMax_nonneg hK1)
    linarith
  rw [kConf_def, div_eq_mul_one_div]
  calc
    (2 * (K : ℝ) * M.cMax + M.reassignIntercept) * (1 / M.reassignSlope)
        ≤ ((5 / 2 : ℝ) * (K : ℝ) * M.cMax) * (16 * (K : ℝ) * M.cMax / M.αMin ^ 2) :=
          mul_le_mul hnum hslp (one_div_nonneg.mpr M.reassignSlope_pos.le) (by positivity)
    _ = 40 * (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2 := by ring

lemma kMono_le (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) (hc : M.αMin ≤ M.cMax) :
    M.kMono τ ≤ 96800 * (K : ℝ) ^ 4 * M.cMax ^ 3 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 4 := by
  have hα := M.αMin_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hcpos : 0 < M.cMax := lt_of_lt_of_le hα hc
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hR_ge : M.αMin ≤ max M.rMax M.cMax := hc.trans (le_max_right _ _)
  have hR_pos : 0 < max M.rMax M.cMax := lt_of_lt_of_le hα hR_ge
  have hKc := M.kConf_le hc
  have hCh := M.lyapunovDriftConst_le τ
  have hslp := M.one_div_reassignSlope_le hc
  have h2Kc : 2 + M.kConf ≤ 42 * (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2 := by
    have h1 : 1 ≤ (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hα)]
      have hKm : M.αMin ≤ (K : ℝ) * M.cMax := hc.trans (le_mul_of_one_le_left M.cMax_nonneg hK1)
      nlinarith
    have hsum : 2 + M.kConf ≤
        2 * ((K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2) + 40 * (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2 :=
      add_le_add (by linarith) hKc
    exact hsum.trans_eq (by ring)
  have hMc_le : M.reassignIntercept ≤
      (K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2 := by
    rw [reassignIntercept_def, reassignCostThreshold_def, le_div_iff₀ (sq_pos_of_pos hα)]
    have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
    have hc2 : M.αMin ^ 2 ≤ M.cMax ^ 2 := by nlinarith
    have h1 : M.αMin ^ 3 ≤ M.cMax ^ 2 * max M.rMax M.cMax := by
      have := mul_le_mul hc2 hR_ge hα.le (sq_nonneg M.cMax)
      linarith [pow_succ M.αMin 2]
    have h2 : M.αMin ^ 3 ≤ (K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) := by
      calc
        M.αMin ^ 3 ≤ M.cMax ^ 2 * max M.rMax M.cMax := h1
        _ ≤ (K : ℝ) ^ 3 * (M.cMax ^ 2 * max M.rMax M.cMax) :=
            le_mul_of_one_le_left (by positivity) hK3
        _ ≤ (K : ℝ) ^ 3 * (M.cMax ^ 2 * max M.rMax M.cMax) * (τ : ℝ) :=
            le_mul_of_one_le_right (by positivity) hτ1
        _ = (K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) := by ring
    nlinarith
  have hnum : (2 + M.kConf) * M.lyapunovDriftConst τ + M.reassignIntercept ≤
      6050 * (K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2 := by
    have hprod : (2 + M.kConf) * M.lyapunovDriftConst τ ≤
        (42 * (K : ℝ) ^ 2 * M.cMax ^ 2 / M.αMin ^ 2) *
          (144 * (K : ℝ) * max M.rMax M.cMax * (τ : ℝ)) :=
      mul_le_mul h2Kc hCh (M.lyapunovDriftConst_nonneg hτ) (by positivity)
    have hadd : (2 + M.kConf) * M.lyapunovDriftConst τ + M.reassignIntercept ≤
        6049 * ((K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2) :=
      (add_le_add hprod hMc_le).trans_eq (by ring)
    have hcoeff : (6049 : ℝ) ≤ 6050 := by norm_num
    exact hadd.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring))
  rw [kMono_def, div_eq_mul_one_div]
  calc
    ((2 + M.kConf) * M.lyapunovDriftConst τ + M.reassignIntercept) * (1 / M.reassignSlope)
        ≤ (6050 * (K : ℝ) ^ 3 * M.cMax ^ 2 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2) *
            (16 * (K : ℝ) * M.cMax / M.αMin ^ 2) :=
          mul_le_mul hnum hslp (one_div_nonneg.mpr M.reassignSlope_pos.le) (by positivity)
    _ = 96800 * (K : ℝ) ^ 4 * M.cMax ^ 3 * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 4 := by ring

lemma kCov_le (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) (hc : M.αMin ≤ M.cMax) :
    M.kCov τ ≤ 1168 * (K : ℝ) * M.cMax * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2 := by
  have hα := M.αMin_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hcpos : 0 < M.cMax := lt_of_lt_of_le hα hc
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hR_ge : M.αMin ≤ max M.rMax M.cMax := hc.trans (le_max_right _ _)
  have hR_pos : 0 < max M.rMax M.cMax := lt_of_lt_of_le hα hR_ge
  have hLh := M.lyapunovLipschitzConst_le τ
  have hslp := M.one_div_reassignSlope_le hc
  have hslp_le : M.reassignSlope ≤ M.αMin / 3 := by
    rw [reassignSlope_def]; exact min_le_left _ _
  have hint_eq : M.reassignIntercept = M.αMin / 2 := by
    rw [reassignIntercept_def, reassignCostThreshold_def]; ring
  have hnum : M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ ≤
      73 * max M.rMax M.cMax * (τ : ℝ) := by
    have hα_le_Rτ : M.αMin ≤ max M.rMax M.cMax * (τ : ℝ) :=
      hR_ge.trans (le_mul_of_one_le_right hR_pos.le hτ1)
    linarith
  rw [kCov_def, div_eq_mul_one_div]
  calc
    (M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ) * (1 / M.reassignSlope)
        ≤ (73 * max M.rMax M.cMax * (τ : ℝ)) * (16 * (K : ℝ) * M.cMax / M.αMin ^ 2) :=
          mul_le_mul hnum hslp (one_div_nonneg.mpr M.reassignSlope_pos.le) (by positivity)
    _ = 1168 * (K : ℝ) * M.cMax * max M.rMax M.cMax * (τ : ℝ) / M.αMin ^ 2 := by ring

private lemma two_rMax_add_lyapunovLipschitzConst_le (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) :
    2 * M.rMax + M.lyapunovLipschitzConst τ ≤ 74 * max M.rMax M.cMax * (τ : ℝ) := by
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hLh_ub := M.lyapunovLipschitzConst_le τ
  have h2r : 2 * M.rMax ≤ 2 * max M.rMax M.cMax * (τ : ℝ) := by
    have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
    have hmul : max M.rMax M.cMax ≤ max M.rMax M.cMax * (τ : ℝ) :=
      le_mul_of_one_le_right hR hτ1
    linarith [le_max_left M.rMax M.cMax]
  linarith

private lemma kConf_le_R (M : WCMDP S A N K) (hc : M.αMin ≤ M.cMax) :
    M.kConf ≤ 40 * (K : ℝ) ^ 2 * (max M.rMax M.cMax) ^ 2 / M.αMin ^ 2 :=
  (M.kConf_le hc).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.cMax_nonneg (le_max_right _ _) 2)
      (by positivity))
    (sq_nonneg M.αMin))

private lemma kMono_le_R (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) (hc : M.αMin ≤ M.cMax) :
    M.kMono τ ≤ 96800 * (K : ℝ) ^ 4 * (max M.rMax M.cMax) ^ 4 * (τ : ℝ) / M.αMin ^ 4 := by
  refine (M.kMono_le hτ hc).trans ?_
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg M.αMin_pos.le 4)
  have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
  have hc3 := pow_le_pow_left₀ M.cMax_nonneg (le_max_right M.rMax M.cMax) 3
  have h1 : 96800 * (K : ℝ) ^ 4 * M.cMax ^ 3 * max M.rMax M.cMax * (τ : ℝ) ≤
      96800 * (K : ℝ) ^ 4 * (max M.rMax M.cMax) ^ 3 * max M.rMax M.cMax * (τ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc3 (by positivity)) hR) (by positivity)
  exact h1.trans_eq (by ring)

private lemma kCov_le_R (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) (hc : M.αMin ≤ M.cMax) :
    M.kCov τ ≤ 1168 * (K : ℝ) * (max M.rMax M.cMax) ^ 2 * (τ : ℝ) / M.αMin ^ 2 := by
  refine (M.kCov_le hτ hc).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg M.αMin)
  have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
  have h1 : 1168 * (K : ℝ) * M.cMax * max M.rMax M.cMax * (τ : ℝ) ≤
      1168 * (K : ℝ) * max M.rMax M.cMax * max M.rMax M.cMax * (τ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hR) (by positivity)
  exact h1.trans_eq (by ring)

private lemma eight_mul_R_mul_tau_le_lyapunovLipschitzConst (M : WCMDP S A N K) (τ : ℕ) :
    8 * max M.rMax M.cMax * (τ : ℝ) ≤ M.lyapunovLipschitzConst τ := by
  rw [lyapunovLipschitzConst_def, max_comm M.cMax M.rMax]
  have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
  have hmul := mul_le_mul_of_nonneg_left (four_mul_le_cTau τ) (mul_nonneg zero_le_two hR)
  linarith

private lemma idGapConst_factor1_le (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hc : M.αMin ≤ M.cMax) :
    (2 * M.rMax + M.lyapunovLipschitzConst τ) *
        (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) / (1 - gammaMix τ) ≤
      7116 * (K : ℝ) * (max M.rMax M.cMax) ^ 2 * (τ : ℝ) ^ 2 / M.αMin ^ 2 := by
  set R : ℝ := max M.rMax M.cMax
  have hα := M.αMin_pos
  have hα_le_R : M.αMin ≤ R := hc.trans (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le hα hα_le_R
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hLh_lb := M.eight_mul_R_mul_tau_le_lyapunovLipschitzConst τ
  have hLh_pos : 0 < M.lyapunovLipschitzConst τ := lt_of_lt_of_le (by positivity) hLh_lb
  have hratio_L : (2 * M.rMax + M.lyapunovLipschitzConst τ) / M.lyapunovLipschitzConst τ ≤ 2 := by
    rw [div_le_iff₀ hLh_pos]
    have h2r : 2 * M.rMax ≤ M.lyapunovLipschitzConst τ := by
      have : 2 * R ≤ 8 * R * (τ : ℝ) := by nlinarith
      linarith [le_max_left M.rMax M.cMax]
    linarith
  have hratio_unit : 1 ≤ (K : ℝ) * R ^ 2 * (τ : ℝ) / M.αMin ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hα)]
    have hR2 : M.αMin ^ 2 ≤ R ^ 2 := by nlinarith
    calc
      M.αMin ^ 2 ≤ R ^ 2 := hR2
      _ ≤ (K : ℝ) * R ^ 2 := le_mul_of_one_le_left (sq_nonneg R) hK1
      _ ≤ (K : ℝ) * R ^ 2 * (τ : ℝ) := le_mul_of_one_le_right (by positivity) hτ1
  have hslp_ub : 1 / M.reassignSlope ≤ 16 * (K : ℝ) * R / M.αMin ^ 2 :=
    (M.one_div_reassignSlope_le hc).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (sq_nonneg M.αMin))
  have hfac1_mul : (2 * M.rMax + M.lyapunovLipschitzConst τ) *
      (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) ≤
      1186 * (K : ℝ) * R ^ 2 * (τ : ℝ) / M.αMin ^ 2 := by
    have hsplit : (2 * M.rMax + M.lyapunovLipschitzConst τ) *
        (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) =
        (2 * M.rMax + M.lyapunovLipschitzConst τ) / M.lyapunovLipschitzConst τ +
          (2 * M.rMax + M.lyapunovLipschitzConst τ) * (1 / M.reassignSlope) := by ring
    have hprod2 : (2 * M.rMax + M.lyapunovLipschitzConst τ) * (1 / M.reassignSlope) ≤
        (74 * R * (τ : ℝ)) * (16 * (K : ℝ) * R / M.αMin ^ 2) :=
      mul_le_mul (M.two_rMax_add_lyapunovLipschitzConst_le hτ) hslp_ub
        (one_div_nonneg.mpr M.reassignSlope_pos.le) (by positivity)
    rw [hsplit]
    have h1 : (2 * M.rMax + M.lyapunovLipschitzConst τ) / M.lyapunovLipschitzConst τ ≤
        2 * ((K : ℝ) * R ^ 2 * (τ : ℝ) / M.αMin ^ 2) := hratio_L.trans (by linarith)
    exact (add_le_add h1 hprod2).trans_eq (by ring)
  rw [div_eq_mul_one_div]
  calc
    ((2 * M.rMax + M.lyapunovLipschitzConst τ) *
        (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope)) * (1 / (1 - gammaMix τ))
        ≤ (1186 * (K : ℝ) * R ^ 2 * (τ : ℝ) / M.αMin ^ 2) * (6 * (τ : ℝ)) :=
          mul_le_mul hfac1_mul (one_div_one_sub_gammaMix_le hτ)
            (one_div_nonneg.mpr (sub_pos.mpr (gammaMix_lt_one hτ)).le) (by positivity)
    _ = 7116 * (K : ℝ) * R ^ 2 * (τ : ℝ) ^ 2 / M.αMin ^ 2 := by ring

private lemma idGapConst_factor2_le (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hc : M.αMin ≤ M.cMax) :
    2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
        2 * M.lyapunovLipschitzConst τ * M.kMono τ ≤
      13945248 * (K : ℝ) ^ 4 * (max M.rMax M.cMax) ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
  set R : ℝ := max M.rMax M.cMax
  have hα := M.αMin_pos
  have hα_le_R : M.αMin ≤ R := hc.trans (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le hα hα_le_R
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hCh_ub := M.lyapunovDriftConst_le τ
  have hCh_scale : (K : ℝ) * R * (τ : ℝ) ≤ (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
    rw [le_div_iff₀ (pow_pos hα 4)]
    have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 4 by omega)
    have hτ_pow : (τ : ℝ) ≤ (τ : ℝ) ^ 2 := by nlinarith
    have hR_pow : R * M.αMin ^ 4 ≤ R ^ 5 := by
      have := pow_le_pow_left₀ hα.le hα_le_R 4
      calc
        R * M.αMin ^ 4 ≤ R * R ^ 4 := mul_le_mul_of_nonneg_left this hR_pos.le
        _ = R ^ 5 := by ring
    calc
      (K : ℝ) * R * (τ : ℝ) * M.αMin ^ 4 = (K : ℝ) * (R * M.αMin ^ 4) * (τ : ℝ) := by ring
      _ ≤ (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 := by gcongr
  have hCh_lift : 2 * M.lyapunovDriftConst τ ≤
      288 * (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hCh_ub zero_le_two
    have h2 := mul_le_mul_of_nonneg_left hCh_scale (by norm_num : (0 : ℝ) ≤ 288)
    exact h1.trans ((by ring : 2 * (144 * (K : ℝ) * R * (τ : ℝ)) =
      288 * ((K : ℝ) * R * (τ : ℝ))) ▸ h2.trans_eq (by ring))
  have hChKc_lift : M.lyapunovDriftConst τ * M.kConf ≤
      5760 * (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
    have hprod : M.lyapunovDriftConst τ * M.kConf ≤
        5760 * ((K : ℝ) ^ 3 * R ^ 3 * (τ : ℝ) / M.αMin ^ 2) :=
      (mul_le_mul hCh_ub (M.kConf_le_R hc) M.kConf_pos.le (by positivity)).trans_eq (by ring)
    have hscale : (K : ℝ) ^ 3 * R ^ 3 * (τ : ℝ) / M.αMin ^ 2 ≤
        (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hα 2) (pow_pos hα 4)]
      have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 4 by omega)
      have hK3_pow : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hK1 (show 3 ≤ 4 by omega)
      have hτ_pow : (τ : ℝ) ≤ (τ : ℝ) ^ 2 := by nlinarith
      have hR_pow : M.αMin ^ 2 ≤ R ^ 2 := by nlinarith
      calc
        (K : ℝ) ^ 3 * R ^ 3 * (τ : ℝ) * M.αMin ^ 4
            = (K : ℝ) ^ 3 * (R ^ 3 * M.αMin ^ 2) * (τ : ℝ) * M.αMin ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 4 * (R ^ 3 * R ^ 2) * (τ : ℝ) ^ 2 * M.αMin ^ 2 := by
          have := hK3_pow; gcongr
        _ = (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 * M.αMin ^ 2 := by ring
    exact hprod.trans ((mul_le_mul_of_nonneg_left hscale (by norm_num)).trans_eq (by ring))
  have hLhKm_ub : 2 * M.lyapunovLipschitzConst τ * M.kMono τ ≤
      13939200 * (K : ℝ) ^ 4 * R ^ 5 * (τ : ℝ) ^ 2 / M.αMin ^ 4 := by
    have h2L : 2 * M.lyapunovLipschitzConst τ ≤ 2 * (72 * R * (τ : ℝ)) :=
      mul_le_mul_of_nonneg_left (M.lyapunovLipschitzConst_le τ) zero_le_two
    exact (mul_le_mul h2L (M.kMono_le_R hτ hc) (M.kMono_pos hτ).le (by positivity)).trans_eq
      (by ring)
  exact (add_le_add (add_le_add hCh_lift hChKc_lift) hLhKm_ub).trans_eq (by ring)

/-- Explicit polynomial bound (`main.tex` eq. after Theorem 1, `Appendix.tex`):
whenever $\alpha_{\min} \le c_{\max}$ and $\tau \ge 1$,
$$C_{\mathrm{ID}} \le 10^{11} \frac{K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4}{\alpha_{\min}^6}.$$ -/
theorem idGapConst_le_poly (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) (hc : M.αMin ≤ M.cMax) :
    M.idGapConst τ ≤
      (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
  set R : ℝ := max M.rMax M.cMax
  have hα := M.αMin_pos
  have hα_le_R : M.αMin ≤ R := hc.trans (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le hα hα_le_R
  have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hLh_pos : 0 < M.lyapunovLipschitzConst τ :=
    lt_of_lt_of_le (by positivity) (M.eight_mul_R_mul_tau_le_lyapunovLipschitzConst τ)
  have hterm1 :
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) *
          (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) / (1 - gammaMix τ)) *
        (2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
          2 * M.lyapunovLipschitzConst τ * M.kMono τ) ≤
        99234384768 * (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
    have hnn2 : 0 ≤ 2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
        2 * M.lyapunovLipschitzConst τ * M.kMono τ := by
      have h1 := M.lyapunovDriftConst_nonneg hτ
      have h2 := M.kConf_pos.le
      have h3 := (M.kMono_pos hτ).le
      positivity
    exact (mul_le_mul (M.idGapConst_factor1_le hτ hc) (M.idGapConst_factor2_le hτ hc)
      hnn2 (by positivity)).trans_eq (by ring)
  have hterm2 : (2 * M.rMax + M.lyapunovLipschitzConst τ) * M.kCov τ ≤
      86432 * (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
    have hprod : (2 * M.rMax + M.lyapunovLipschitzConst τ) * M.kCov τ ≤
        86432 * ((K : ℝ) * R ^ 3 * (τ : ℝ) ^ 2 / M.αMin ^ 2) :=
      (mul_le_mul (M.two_rMax_add_lyapunovLipschitzConst_le hτ) (M.kCov_le_R hτ hc)
        (M.kCov_pos hτ).le (by positivity)).trans_eq (by ring)
    have hscale : (K : ℝ) * R ^ 3 * (τ : ℝ) ^ 2 / M.αMin ^ 2 ≤
        (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
      rw [div_le_div_iff₀ (pow_pos hα 2) (pow_pos hα 6)]
      have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ 5 := by
        simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 5 by omega)
      have hτ_pow : (τ : ℝ) ^ 2 ≤ (τ : ℝ) ^ 4 := by
        simpa using pow_le_pow_right₀ hτ1 (show 2 ≤ 4 by omega)
      have hR_pow : M.αMin ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hα.le hα_le_R 4
      calc
        (K : ℝ) * R ^ 3 * (τ : ℝ) ^ 2 * M.αMin ^ 6
            = (K : ℝ) * (R ^ 3 * M.αMin ^ 4) * (τ : ℝ) ^ 2 * M.αMin ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 5 * (R ^ 3 * R ^ 4) * (τ : ℝ) ^ 4 * M.αMin ^ 2 := by gcongr
        _ = (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 * M.αMin ^ 2 := by ring
    exact hprod.trans ((mul_le_mul_of_nonneg_left hscale (by norm_num)).trans_eq (by ring))
  have hterm3 : 2 * M.rMax * M.kConf ≤
      80 * (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
    have h2r : 2 * M.rMax ≤ 2 * R := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
    have hprod : 2 * M.rMax * M.kConf ≤ 80 * ((K : ℝ) ^ 2 * R ^ 3 / M.αMin ^ 2) :=
      (mul_le_mul h2r (M.kConf_le_R hc) M.kConf_pos.le (by positivity)).trans_eq (by ring)
    have hscale : (K : ℝ) ^ 2 * R ^ 3 / M.αMin ^ 2 ≤
        (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
      rw [div_le_div_iff₀ (pow_pos hα 2) (pow_pos hα 6)]
      have hK_pow : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 5 := by
        simpa using pow_le_pow_right₀ hK1 (show 2 ≤ 5 by omega)
      have hτ_pow : (1 : ℝ) ≤ (τ : ℝ) ^ 4 := one_le_pow₀ hτ1
      have hR_pow : M.αMin ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hα.le hα_le_R 4
      calc
        (K : ℝ) ^ 2 * R ^ 3 * M.αMin ^ 6
            = (K : ℝ) ^ 2 * (R ^ 3 * M.αMin ^ 4) * 1 * M.αMin ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 5 * (R ^ 3 * R ^ 4) * (τ : ℝ) ^ 4 * M.αMin ^ 2 := by gcongr
        _ = (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 * M.αMin ^ 2 := by ring
    exact hprod.trans ((mul_le_mul_of_nonneg_left hscale (by norm_num)).trans_eq (by ring))
  rw [M.idGapConst_eq_of_pos hLh_pos]
  have htot := add_le_add (add_le_add hterm1 hterm2) hterm3
  have hcoeff : (99234384768 : ℝ) + 86432 + 80 ≤ 10 ^ 11 := by norm_num
  have hunit_nn : 0 ≤ (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by positivity
  calc
    ((2 * M.rMax + M.lyapunovLipschitzConst τ) *
          (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) / (1 - gammaMix τ)) *
        (2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
          2 * M.lyapunovLipschitzConst τ * M.kMono τ) +
        (2 * M.rMax + M.lyapunovLipschitzConst τ) * M.kCov τ +
        2 * M.rMax * M.kConf
        ≤ (99234384768 + 86432 + 80 : ℝ) *
            ((K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6) := htot.trans_eq (by ring)
    _ ≤ (10 ^ 11 : ℝ) * ((K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6) :=
        mul_le_mul_of_nonneg_right hcoeff hunit_nn
    _ = (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * R ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by ring

end PolynomialBounds

end WCMDP

end Papers.arxiv_2502_06072
