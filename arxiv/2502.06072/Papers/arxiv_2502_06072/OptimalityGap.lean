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

public import Papers.arxiv_2502_06072.MainLyapunov

/-!
# Optimality Gap Lemmas, Lyapunov Drift, and Theorem 1

This module builds on `MainLyapunov` to formalize the optimality-gap analysis and Theorem 1 of
`arXiv:2502.06072v6`:

* Lemma `lem:optimality gap`: bounding $R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0)$ by the long-run
  average of $\mathbb{E}[V(\bm{X}_t)]$ plus $2 r_{\max} K_{\mathrm{conf}} / \sqrt{N}$ (together
  with its finite-horizon step-$t$ decomposition).
* Lemma `lem:drift-V`: conditional drift $\mathbb{E}[V(\bm{X}_{t+1}) - V(\bm{X}_t) \mid \bm{X}_t]
  \le -\rho_V V(\bm{X}_t) + K_V \sqrt{N}$, unrolled finite-time averages, and long-run Cesàro
  bound $\lim_{T\to\infty} \frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[V(\bm{X}_t)] \le K_V \sqrt{N} /
  \rho_V$.
* Theorem 1 (`thm:opt-gap-bound`): $R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) \le C_{\mathrm{ID}} /
  \sqrt{N}$ for the ID policy with reassignment, with $C_{\mathrm{ID}} > 0$ independent of $N$.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.step_lpObj_sub_idPolicyWithReassignment_le`,
  `Papers.arxiv_2502_06072.WCMDP.finiteHorizon_lpObj_sub_idPolicyWithReassignment_le`,
  `Papers.arxiv_2502_06072.WCMDP.optimality_gap_by_mainLyapunov`: finite-horizon step-$t$
  decompositions and Lemma `lem:optimality gap`.
* `Papers.arxiv_2502_06072.WCMDP.mainLyapunov_condExp_drift`,
  `Papers.arxiv_2502_06072.WCMDP.finiteHorizon_cesaro_mainLyapunov_le`,
  `Papers.arxiv_2502_06072.WCMDP.cesaro_mainLyapunov_le`: Lemma `lem:drift-V`.
* `Papers.arxiv_2502_06072.WCMDP.lpObj_sub_avgReward_idPolicyWithReassignment_le`,
  `Papers.arxiv_2502_06072.WCMDP.idPolicyWithReassignment_optimalityGap_le`,
  `Papers.arxiv_2502_06072.WCMDP.idPolicyWithReassignment_liminf_optimalityGap_le`: Theorem 1
  (`thm:opt-gap-bound`).

## Source correspondence

Corresponds to Section 4, Appendix E, and Appendix H of
`arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Lemma `lem:optimality gap` -/

section OptimalityGapLemma

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] in
private lemma reward_diff_idTruncate_le (M : WCMDP S A N K) (s : Fin N → S)
    (aHat : Fin N → A) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
        (M.reward i (s i) (aHat i) - M.reward i (s i) (M.idTruncate s aHat i)) ≤
      2 * M.rMax * (1 - (M.conformingCount s aHat : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm : ∀ i : Fin N,
      M.reward i (s i) (aHat i) - M.reward i (s i) (M.idTruncate s aHat i) ≤
        if i.1 < M.conformingCount s aHat then 0 else 2 * M.rMax := fun i ↦ by
    rw [idTruncate_apply]
    split_ifs
    · rw [sub_self]
    · have h1 := (abs_le.mp (M.abs_reward_le_rMax i (s i) (aHat i))).2
      have h2 := (abs_le.mp (M.abs_reward_le_rMax i (s i) M.zeroAction)).1
      linarith
  have hsum_ite :
      (∑ i : Fin N, if i.1 < M.conformingCount s aHat then (0 : ℝ) else 2 * M.rMax) =
        ((N : ℝ) - M.conformingCount s aHat) * (2 * M.rMax) := by
    have hsplit : (Finset.univ : Finset (Fin N)) =
        prefixSet N (M.conformingCount s aHat) ∪
          (Finset.univ \ prefixSet N (M.conformingCount s aHat)) := by
      ext i; simp
    have hdisj : Disjoint (prefixSet N (M.conformingCount s aHat))
        (Finset.univ \ prefixSet N (M.conformingCount s aHat)) := disjoint_sdiff_self_right
    have hcard_sdiff : ((Finset.univ \ prefixSet N (M.conformingCount s aHat)).card : ℝ) =
        (N : ℝ) - M.conformingCount s aHat := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_prefixSet (M.conformingCount_le s aHat),
        Nat.cast_sub (M.conformingCount_le s aHat)]
    calc
      (∑ i : Fin N, if i.1 < M.conformingCount s aHat then (0 : ℝ) else 2 * M.rMax)
          = (∑ i ∈ prefixSet N (M.conformingCount s aHat),
              if i.1 < M.conformingCount s aHat then (0 : ℝ) else 2 * M.rMax) +
            ∑ i ∈ Finset.univ \ prefixSet N (M.conformingCount s aHat),
              if i.1 < M.conformingCount s aHat then (0 : ℝ) else 2 * M.rMax := by
              conv_lhs => rw [hsplit, Finset.sum_union hdisj]
      _ = 0 + ∑ i ∈ Finset.univ \ prefixSet N (M.conformingCount s aHat), 2 * M.rMax := by
            congr 1
            · exact Finset.sum_eq_zero fun i hi ↦ by simp [mem_prefixSet.mp hi]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hnot : ¬ i.1 < M.conformingCount s aHat := by
                have := (Finset.mem_sdiff.mp hi).2; simpa [mem_prefixSet] using this
              simp [hnot]
      _ = ((N : ℝ) - M.conformingCount s aHat) * (2 * M.rMax) := by
            rw [zero_add, Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N,
        (M.reward i (s i) (aHat i) - M.reward i (s i) (M.idTruncate s aHat i))
        ≤ (1 / (N : ℝ)) *
            ∑ i : Fin N, if i.1 < M.conformingCount s aHat then (0 : ℝ) else 2 * M.rMax :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (one_div_nonneg.mpr hNpos.le)
    _ = 2 * M.rMax * (1 - (M.conformingCount s aHat : ℝ) / N) := by
          rw [hsum_ite]; field_simp [hNpos.ne']

/-- Step-$t$ expected optimality-gap decomposition before passing from $h_{\mathrm{ID}}$ and
$1 - m$ to $V$ (`Appendix.tex`, eq. (56)). -/
theorem step_lpObj_sub_idPolicyWithReassignment_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s₀ : Fin N → S) (t : ℕ) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    M.lpObj y - (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ ≤
      (1 / (N : ℝ)) *
          ∫ ω, M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1
            ∂M.reassignedExecLaw y hy s₀ +
        2 * M.rMax * ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1))
            ∂M.reassignedExecLaw y hy s₀ +
        2 * M.rMax * M.kConf / Real.sqrt N := by
  intro M' y' hy'
  rw [reassignedExecLaw_def]
  let s₀' := fun i ↦ s₀ (M.reassignPerm y hy i)
  let μ := M'.idExecLaw y' hy' s₀'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  have hlp_eq : M.lpObj y = M'.lpObj y' := (lpObj_reindex M y (M.reassignPerm y hy)).symm
  have hrew_eq : (∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
      ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀) =
      ∑ i : Fin N, ∫ ω, M'.reward i ((ω t).1 i) (M'.idTruncate (ω t).1 (ω t).2 i) ∂μ := by
    rw [← Equiv.sum_comp (M.reassignPerm y hy) fun j ↦ ∫ ω, M.reward j ((ω t).1 j) ((ω t).2 j)
      ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀]
    have hpath_map : (M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀).map
        (pathReindex (S := S) (A := A) (M.reassignPerm y hy)) =
        M'.pathLaw (M'.idPolicy y' hy').toHistoryPolicy s₀' := by
      rw [idPolicyWithReassignment_def, StationaryPolicy.unreindex_toHistoryPolicy]
      exact M.pathLaw_unreindex (M.reassignPerm y hy) _ s₀
    have hm_path : Measurable (pathReindex (S := S) (A := A) (M.reassignPerm y hy)) :=
      Measurable.of_eval fun k ↦
        (permPairEquiv_measurable (M.reassignPerm y hy)).comp (measurable_pi_apply k)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ((ω t).1 i, (ω t).2 i)) :=
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t)))
    have hm_rew : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        M'.reward i ((ω t).1 i) ((ω t).2 i)) :=
      (measurable_of_countable (fun p : S × A ↦ M'.reward i p.1 p.2)).comp hcoord
    have hint_path : (∫ ω, M.reward (M.reassignPerm y hy i) ((ω t).1 (M.reassignPerm y hy i))
          ((ω t).2 (M.reassignPerm y hy i))
          ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀) =
        ∫ ω, M'.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M'.pathLaw (M'.idPolicy y' hy').toHistoryPolicy s₀' := by
      rw [← hpath_map, integral_map hm_path.aemeasurable hm_rew.aestronglyMeasurable]
      rfl
    exact hint_path.trans
      ((M'.integral_idExecLaw_state_action y' hy' s₀' t
        (fun s a ↦ M'.reward i (s i) (a i))).symm)
  rw [hlp_eq, hrew_eq]
  let fIdeal : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i ((ω t).1 i) ((ω t).2 i)
  let fActual : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i ((ω t).1 i) (M'.idTruncate (ω t).1 (ω t).2 i)
  have hfIdeal_int : Integrable fIdeal μ :=
    show Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i ((ω t).1 i) ((ω t).2 i)) μ from
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ω t)
        (measurable_pi_apply t)
        (fun p : (Fin N → S) × (Fin N → A) ↦
          (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i (p.1 i) (p.2 i))
  have hfActual_int : Integrable fActual μ :=
    show Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i ((ω t).1 i) (M'.idTruncate (ω t).1 (ω t).2 i))
        μ from
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ω t)
        (measurable_pi_apply t)
        (fun p : (Fin N → S) × (Fin N → A) ↦
          (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i (p.1 i) (M'.idTruncate p.1 p.2 i))
  have hf_rew : (1 / (N : ℝ)) * ∑ i : Fin N,
      ∫ ω, M'.reward i ((ω t).1 i) (M'.idTruncate (ω t).1 (ω t).2 i) ∂μ =
      ∫ ω, fActual ω ∂μ := by
    rw [← integral_finsetSum _ (fun i _ ↦
        integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ω t)
          (measurable_pi_apply t)
          (fun p : (Fin N → S) × (Fin N → A) ↦ M'.reward i (p.1 i) (M'.idTruncate p.1 p.2 i))),
      ← integral_const_mul]
  rw [hf_rew]
  have hcond_ideal := M'.condExp_idExecLaw_ideal y' hy' s₀' t
    (fun s aHat ↦ (1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i (s i) (aHat i))
  have hcond_eval : ∀ s : Fin N → S,
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ((1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i (s i) (aHat i))) =
      (1 / (N : ℝ)) * ∑ i : Fin N, vecDot (stateIndicator s i) (M'.armReward y' hy' i) := by
    intro s
    simp_rw [mul_left_comm _ (1 / (N : ℝ))]
    rw [← Finset.mul_sum]
    refine congrArg ((1 / (N : ℝ)) * ·) ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [M'.sum_idealActionPMF_eval y' hy' s i (fun a ↦ M'.reward i (s i) a)]
    change M'.armReward y' hy' i (s i) = vecDot (stateIndicator s i) (M'.armReward y' hy' i)
    simp [vecDot_def, stateIndicator_apply]
  have hint_ideal_eq : (∫ ω, fIdeal ω ∂μ) =
      ∫ ω, (1 / (N : ℝ)) * ∑ i : Fin N,
        vecDot (stateIndicator (ω t).1 i) (M'.armReward y' hy' i) ∂μ := by
    rw [← integral_condExp (stateSigma_le t)]
    refine integral_congr_ae ?_
    filter_upwards [hcond_ideal] with ω hω
    change μ[fIdeal | stateSigma S A t] ω =
      ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' (ω t).1 aHat).toReal *
        ((1 / (N : ℝ)) * ∑ i : Fin N, M'.reward i ((ω t).1 i) (aHat i)) at hω
    rw [hω, hcond_eval (ω t).1]
  have hlp_vec : M'.lpObj y' =
      (1 / (N : ℝ)) * ∑ i : Fin N, vecDot (armStationaryDist y' i) (M'.armReward y' hy' i) := by
    rw [lpObj_def]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← M'.sum_armStationaryDist_mul_armReward y' hy' i]
    rfl
  have h1_bound : M'.lpObj y' - ∫ ω, fIdeal ω ∂μ ≤
      (1 / (N : ℝ)) * ∫ ω, M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1 ∂μ := by
    have hstate_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N,
          vecDot (stateIndicator (ω t).1 i) (M'.armReward y' hy' i)) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, vecDot (stateIndicator s i) (M'.armReward y' hy' i))
    have hhid_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (1 / (N : ℝ)) * M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ (1 / (N : ℝ)) * M'.idSubsetLyapunov y' hy' τ (stateIndicator s) 1)
    have hconst_int : ∫ _ω, M'.lpObj y' ∂μ = M'.lpObj y' := by simp [μ]
    rw [hint_ideal_eq, ← hconst_int, hlp_vec, ← integral_sub (integrable_const _) hstate_int,
      ← integral_const_mul]
    refine integral_mono_ae ((integrable_const _).sub hstate_int) hhid_int (.of_forall fun ω ↦ ?_)
    dsimp only
    have hdiff : (1 / (N : ℝ)) *
        (∑ i : Fin N, vecDot (armStationaryDist y' i) (M'.armReward y' hy' i)) -
        (1 / (N : ℝ)) *
          (∑ i : Fin N, vecDot (stateIndicator (ω t).1 i) (M'.armReward y' hy' i)) =
        (1 / (N : ℝ)) * ∑ i : Fin N,
          vecDot (armStationaryDist y' i - stateIndicator (ω t).1 i) (M'.armReward y' hy' i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [vecDot_def, sub_mul, Finset.sum_sub_distrib]
    have hid1 : M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1 =
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1) N := by
      rw [show (1 : ℝ) = (N : ℝ) / N from (div_self hNpos.ne').symm,
        M'.idSubsetLyapunov_div_natCast]
    rw [hdiff, hid1]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (M'.abs_sum_armStationaryDist_sub_mul_armReward_le hAss'
        (isSystemStateDist_stateIndicator (ω t).1)))
      (one_div_nonneg.mpr hNpos.le)
  have h2_bound : (∫ ω, fIdeal ω ∂μ) - ∫ ω, fActual ω ∂μ ≤
      2 * M.rMax * ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ +
      2 * M.rMax * M.kConf / Real.sqrt N := by
    have hm_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ 1 - M'.focusFrac y' hy' τ (stateIndicator s))
    have hconf_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
          M'.conformingCount (ω t).1 (ω t).2) 0) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ω t)
        (measurable_pi_apply t)
        (fun p ↦ (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator p.1) : ℝ) -
          M'.conformingCount p.1 p.2) 0)
    have hrhs_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        2 * M.rMax * ((1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) +
          (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
            M'.conformingCount (ω t).1 (ω t).2) 0)) μ :=
      (hm_int.add hconf_int).const_mul (2 * M.rMax)
    have hpoint : ∀ ω : ℕ → (Fin N → S) × (Fin N → A),
        fIdeal ω - fActual ω ≤
          2 * M.rMax * ((1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) +
            (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
              M'.conformingCount (ω t).1 (ω t).2) 0) := fun ω ↦ by
      have hrew_diff : fIdeal ω - fActual ω = (1 / (N : ℝ)) * ∑ i : Fin N,
          (M'.reward i ((ω t).1 i) ((ω t).2 i) -
            M'.reward i ((ω t).1 i) (M'.idTruncate (ω t).1 (ω t).2 i)) := by
        simp only [fIdeal, fActual, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew_diff]
      have hstep := (M'.reward_diff_idTruncate_le (ω t).1 (ω t).2).trans_eq (by
        rw [reindex_rMax])
      have hfrac_split : 1 - (M'.conformingCount (ω t).1 (ω t).2 : ℝ) / N ≤
          (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) +
          (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
            M'.conformingCount (ω t).1 (ω t).2) 0 := by
        rw [focusFrac_def]
        have hle := le_max_left ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
          M'.conformingCount (ω t).1 (ω t).2) 0
        have h1 : (1 / (N : ℝ)) * ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
            M'.conformingCount (ω t).1 (ω t).2) ≤
            (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
              M'.conformingCount (ω t).1 (ω t).2) 0 :=
          mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hNpos.le)
        have h2 : 1 - (M'.conformingCount (ω t).1 (ω t).2 : ℝ) / N =
            (1 - (M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) / N) +
              (1 / (N : ℝ)) * ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
                M'.conformingCount (ω t).1 (ω t).2) := by
          field_simp [hNpos.ne']; ring
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hfrac_split
        (mul_nonneg zero_le_two M.rMax_nonneg))
    have hconf_exp : (∫ ω, (1 / (N : ℝ)) *
        max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
          M'.conformingCount (ω t).1 (ω t).2) 0 ∂μ) ≤ M.kConf / Real.sqrt N := by
      rw [← integral_condExp (stateSigma_le t)]
      calc
        (∫ ω, μ[fun ω' ↦ (1 / (N : ℝ)) *
            max ((M'.focusCount y' hy' τ (stateIndicator (ω' t).1) : ℝ) -
              M'.conformingCount (ω' t).1 (ω' t).2) 0 | stateSigma S A t] ω ∂μ)
            ≤ ∫ _ω, M.kConf / Real.sqrt N ∂μ :=
              integral_mono_ae integrable_condExp (integrable_const _)
                (M.majority_conformal hAss s₀' t)
        _ = M.kConf / Real.sqrt N := by simp [μ]
    calc
      (∫ ω, fIdeal ω ∂μ) - ∫ ω, fActual ω ∂μ
          = ∫ ω, (fIdeal ω - fActual ω) ∂μ := (integral_sub hfIdeal_int hfActual_int).symm
      _ ≤ ∫ ω, 2 * M.rMax * ((1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) +
            (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
              M'.conformingCount (ω t).1 (ω t).2) 0) ∂μ :=
            integral_mono_ae (hfIdeal_int.sub hfActual_int) hrhs_int (.of_forall hpoint)
      _ = 2 * M.rMax * ((∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ) +
            ∫ ω, (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
              M'.conformingCount (ω t).1 (ω t).2) 0 ∂μ) := by
            rw [integral_const_mul, integral_add hm_int hconf_int]
      _ ≤ 2 * M.rMax * ((∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ) +
            M.kConf / Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hconf_exp)
              (mul_nonneg zero_le_two M.rMax_nonneg)
      _ = 2 * M.rMax * ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ +
            2 * M.rMax * M.kConf / Real.sqrt N := by ring
  linarith

lemma step_lpObj_sub_idPolicyWithReassignment_le_mainLyapunov (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s₀ : Fin N → S) (t : ℕ) :
    M.lpObj y - (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ ≤
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀ +
        2 * M.rMax * M.kConf / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  by_cases hLh : 0 < M.lyapunovLipschitzConst τ
  · have hstep := M.step_lpObj_sub_idPolicyWithReassignment_le hAss s₀ t
    rw [reassignedExecLaw_def]
    simp_rw [reassignedMainLyapunov_def]
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    let μ := M'.idExecLaw y' hy' (fun i ↦ s₀ (M.reassignPerm y hy i))
    have hV_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1)) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ M'.mainLyapunov y' hy' τ (stateIndicator s))
    have h1_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ M'.idSubsetLyapunov y' hy' τ (stateIndicator s) 1)
    have hm_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) μ :=
      integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
        (measurable_fst.comp (measurable_pi_apply t))
        (fun s ↦ 1 - M'.focusFrac y' hy' τ (stateIndicator s))
    have h1 : (∫ ω, M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1 ∂μ) ≤
        ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ :=
      integral_mono_ae h1_int hV_int (.of_forall fun ω ↦
        M'.idSubsetLyapunov_one_le_mainLyapunov hAss' (isSystemStateDist_stateIndicator (ω t).1))
    have h2 : (∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ) ≤
        (1 / (M.lyapunovLipschitzConst τ * N)) *
          ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ := by
      have hLh_eq : M'.lyapunovLipschitzConst τ = M.lyapunovLipschitzConst τ :=
        M.reindex_lyapunovLipschitzConst _ τ
      have hden_pos : 0 < M.lyapunovLipschitzConst τ * N := mul_pos hLh hNpos
      have hlhs_le : (M.lyapunovLipschitzConst τ * N) *
          ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ ≤
          ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hm_int.const_mul _) hV_int (.of_forall fun ω ↦ ?_)
        have hpt := M'.lyapunovLipschitzConst_mul_one_sub_focusFrac_le_mainLyapunov y' hy' τ
          (stateIndicator (ω t).1)
        simpa [hLh_eq, mul_assoc] using hpt
      have hmul := mul_le_mul_of_nonneg_left hlhs_le (one_div_nonneg.mpr hden_pos.le)
      calc
        ∫ ω, 1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1) ∂μ
            = (1 / (M.lyapunovLipschitzConst τ * N)) * ((M.lyapunovLipschitzConst τ * N) *
                ∫ ω, 1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1) ∂μ) := by
              rw [← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]
        _ ≤ (1 / (M.lyapunovLipschitzConst τ * N)) *
              ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ := hmul
    have hcomb : (1 / (N : ℝ)) *
          (∫ ω, M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1 ∂μ) +
        2 * M.rMax * ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ ≤
        ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ := by
      have ha := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hNpos.le)
      have hb := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two M.rMax_nonneg)
      calc
        (1 / (N : ℝ)) *
            (∫ ω, M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1) 1 ∂μ) +
            2 * M.rMax * ∫ ω, (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) ∂μ
            ≤ (1 / (N : ℝ)) * ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ +
                2 * M.rMax * ((1 / (M.lyapunovLipschitzConst τ * N)) *
                  ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ) := add_le_add ha hb
        _ = ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
              ∫ ω, M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ∂μ := by
              field_simp [hLh.ne', hNpos.ne']; ring
    rw [reassignedExecLaw_def] at hstep
    linarith
  · have hLh_eq : M.lyapunovLipschitzConst τ = 0 :=
      le_antisymm (not_lt.mp hLh) (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)
    obtain ⟨hr0, _⟩ := M.rMax_eq_zero_of_lyapunovLipschitzConst_eq_zero hAss.tau_pos hLh_eq
    have hlp0 : M.lpObj y = 0 :=
      (M.lpObj_sub_avgReward_eq_zero_of_rMax_eq_zero
        (M.idPolicyWithReassignment y hy).toHistoryPolicy y hy s₀ hr0).1
    have hint0 : ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
        ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
      have h1 := M.abs_reward_le_rMax i ((ω t).1 i) ((ω t).2 i)
      rw [hr0] at h1
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    rw [hlp0, hint0, mul_zero, sub_zero, hr0, hLh_eq]
    simp

/-- Finite-horizon optimality-gap bound in terms of the time-averaged Lyapunov function
(`Appendix.tex`, eq. (67)). -/
theorem finiteHorizon_lpObj_sub_idPolicyWithReassignment_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s₀ : Fin N → S) {T : ℕ} (hT : 1 ≤ T) :
    M.lpObj y - M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T ≤
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) +
        2 * M.rMax * M.kConf / Real.sqrt N := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiff : M.lpObj y -
      M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (M.lpObj y - (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀) := by
    rw [finiteHorizonAvgReward_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hTpos.ne', one_mul]
  have havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (M.lpObj y - (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M.pathLaw (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀ +
        2 * M.rMax * M.kConf / Real.sqrt N) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      M.step_lpObj_sub_idPolicyWithReassignment_le_mainLyapunov hAss s₀ t)
      (one_div_nonneg.mpr hTpos.le)
  have hsplit : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀ +
        2 * M.rMax * M.kConf / Real.sqrt N) =
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) +
        2 * M.rMax * M.kConf / Real.sqrt N := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_add, ← mul_assoc (1 / (T : ℝ)) (T : ℝ) _, one_div,
      inv_mul_cancel₀ hTpos.ne', one_mul]
    ring
  linarith

/-- **Lemma `lem:optimality gap` (`Appendix.tex`, LP-feasible form)**:
For any LP-feasible solution `y` satisfying Assumption 1,
$$R_N^{\mathrm{rel}}(y) - R(\pi, \bm{S}_0) \le \frac{2 r_{\max} + L_h}{L_h N}
\lim_{T\to\infty} \frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[V(\bm{X}_t)] +
\frac{2 r_{\max} K_{\mathrm{conf}}}{\sqrt{N}}.$$ -/
theorem optimality_gap_by_mainLyapunov_lp (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) :
    M.lpObj y - M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ ≤
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          Filter.limUnder Filter.atTop (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) +
        2 * M.rMax * M.kConf / Real.sqrt N := by
  obtain ⟨L_V, hL_V⟩ := M.exists_tendsto_cesaro_mainLyapunov y hy τ s₀
  have hlim_V : Filter.limUnder Filter.atTop (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) = L_V :=
    hL_V.limUnder_eq
  rw [hlim_V]
  have hhasAvg := M.stationaryPolicy_hasAvgReward (M.idPolicyWithReassignment y hy) s₀
  have hlim_R : Tendsto
      (M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀)
      atTop (𝓝 (M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀)) :=
    hhasAvg.avgReward_eq_limsup ▸ tendsto_of_liminf_eq_limsup hhasAvg.symm rfl
      (M.finiteHorizonAvgReward_isBoundedUnder _ s₀).1
      (M.finiteHorizonAvgReward_isBoundedUnder _ s₀).2
  have hLHS_lim : Tendsto (fun T : ℕ ↦ M.lpObj y -
      M.finiteHorizonAvgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ T)
      atTop (𝓝 (M.lpObj y -
        M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀)) :=
    tendsto_const_nhds.sub hlim_R
  have hRHS_lim : Tendsto (fun T : ℕ ↦
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) +
        2 * M.rMax * M.kConf / Real.sqrt N)
      atTop (𝓝 (((2 * M.rMax + M.lyapunovLipschitzConst τ) /
          (M.lyapunovLipschitzConst τ * N)) * L_V + 2 * M.rMax * M.kConf / Real.sqrt N)) :=
    (tendsto_const_nhds.mul hL_V).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    (eventually_atTop.mpr ⟨1, fun _ hT ↦
      M.finiteHorizon_lpObj_sub_idPolicyWithReassignment_le hAss s₀ hT⟩)

/-- **Lemma `lem:optimality gap` (`Appendix.tex`)**:
For an optimal LP solution `y` satisfying Assumption 1,
$$R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) \le \frac{2 r_{\max} + L_h}{L_h N}
\lim_{T\to\infty} \frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[V(\bm{X}_t)] +
\frac{2 r_{\max} K_{\mathrm{conf}}}{\sqrt{N}}.$$ -/
theorem optimality_gap_by_mainLyapunov (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy.1 τ)
    (s₀ : Fin N → S) :
    M.optimalAvgReward s₀ - M.avgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ ≤
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
          Filter.limUnder Filter.atTop (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, M.reassignedMainLyapunov y hy.1 τ (ω t).1 ∂M.reassignedExecLaw y hy.1 s₀) +
        2 * M.rMax * M.kConf / Real.sqrt N := by
  have hopt : M.optimalAvgReward s₀ ≤ M.lpObj y :=
    (M.optimalAvgReward_le_lpOptimalValue s₀).trans_eq hy.lpObj_eq.symm
  exact (sub_le_sub_right hopt _).trans (M.optimality_gap_by_mainLyapunov_lp hAss s₀)

end OptimalityGapLemma

/-! ### 2. Lemma `lem:drift-V` (Drift Condition, Unrolling, and Cesàro Bound on $V$) -/

section DriftV

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

private lemma condExp_idExecLaw_state_fn (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ) (φ : (Fin N → S) → ℝ) :
    (M.idExecLaw y hy s₀)[fun ω ↦ φ (ω t).1 | stateSigma S A t] =ᵐ[M.idExecLaw y hy s₀]
      fun ω ↦ φ (ω t).1 := by
  refine (M.condExp_idExecLaw_ideal y hy s₀ t (fun s _ ↦ φ s)).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, M.sum_idealActionPMF_one y hy (ω t).1, one_mul]

/-- **Lemma `lem:drift-V` (Part 1, conditional drift of $V$)**:
$$\mathbb{E}\big[V(\bm{X}_{t+1}) - V(\bm{X}_t) \mid \sigma(\bm{X}_t)\big] \le
-\rho_V V(\bm{X}_t) + K_V \sqrt{N} \quad \text{a.s.}$$ -/
theorem mainLyapunov_condExp_drift (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) (t : ℕ) :
    (M.reassignedExecLaw y hy s₀)[fun ω ↦
        M.reassignedMainLyapunov y hy τ (ω (t + 1)).1 -
          M.reassignedMainLyapunov y hy τ (ω t).1 | stateSigma S A t]
      ≤ᵐ[M.reassignedExecLaw y hy s₀] fun ω ↦
        -M.rhoV τ * M.reassignedMainLyapunov y hy τ (ω t).1 +
          M.kV τ * Real.sqrt N := by
  rw [reassignedExecLaw_def]
  simp_rw [reassignedMainLyapunov_def]
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  set s₀' := fun i ↦ s₀ (M.reassignPerm y hy i)
  set μ := M'.idExecLaw y' hy' s₀'
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLh_eq : M'.lyapunovLipschitzConst τ = M.lyapunovLipschitzConst τ :=
    M.reindex_lyapunovLipschitzConst _ τ
  let f₁ : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω (t + 1)).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) -
        gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1))) 0
  let f₂ : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    max (M'.focusFrac y' hy' τ (stateIndicator (ω t).1) -
      M'.focusFrac y' hy' τ (stateIndicator (ω (t + 1)).1)) 0
  let f₃ : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    (1 - gammaMix τ) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
      (M'.focusCount y' hy' τ (stateIndicator (ω t).1))
  let lhs : (ℕ → (Fin N → S) × (Fin N → A)) → ℝ := fun ω ↦
    M'.mainLyapunov y' hy' τ (stateIndicator (ω (t + 1)).1) -
      M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1)
  have hpairm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      ((ω t).1, (ω (t + 1)).1)) :=
    (measurable_fst.comp (measurable_pi_apply t)).prodMk
      (measurable_fst.comp (measurable_pi_apply (t + 1)))
  have htm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hlhs_int : Integrable lhs μ :=
    integrable_comp_fintype hpairm (fun p ↦
      M'.mainLyapunov y' hy' τ (stateIndicator p.2) -
        M'.mainLyapunov y' hy' τ (stateIndicator p.1))
  have hf₁_int : Integrable f₁ μ :=
    integrable_comp_fintype hpairm (fun p ↦
      max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator p.2)
            (M'.focusCount y' hy' τ (stateIndicator p.1)) -
          gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator p.1)
            (M'.focusCount y' hy' τ (stateIndicator p.1))) 0)
  have hf₂_int : Integrable f₂ μ :=
    integrable_comp_fintype hpairm (fun p ↦
      max (M'.focusFrac y' hy' τ (stateIndicator p.1) -
        M'.focusFrac y' hy' τ (stateIndicator p.2)) 0)
  have hf₃_int : Integrable f₃ μ :=
    integrable_comp_fintype htm (fun s ↦
      (1 - gammaMix τ) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s)
        (M'.focusCount y' hy' τ (stateIndicator s)))
  have hpoint : ∀ ω : ℕ → (Fin N → S) × (Fin N → A),
      lhs ω ≤ f₁ ω + (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * f₂ ω - f₃ ω := fun ω ↦ by
    have hstep := M'.mainLyapunov_stateIndicator_step_le hAss' (ω t).1 (ω (t + 1)).1
    rw [hLh_eq] at hstep
    have hV_eq : M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) =
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
          M.lyapunovLipschitzConst τ * (N : ℝ) *
            (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) := by
      rw [mainLyapunov_def, M'.idSubsetLyapunov_focusFrac_eq, hLh_eq]
    have hmax1 : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω (t + 1)).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) -
        gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) ≤ f₁ ω := le_max_left _ _
    dsimp only [lhs, f₂, f₃] at hstep hV_eq hmax1 ⊢
    linarith
  have hm := stateSigma_le (S := S) (A := A) (N := N) t
  have hmono : μ[lhs | stateSigma S A t] ≤ᵐ[μ]
      μ[fun ω ↦ f₁ ω + (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * f₂ ω - f₃ ω |
        stateSigma S A t] :=
    condExp_mono hlhs_int ((hf₁_int.add (hf₂_int.const_mul _)).sub hf₃_int)
      (.of_forall hpoint)
  have hlin : μ[fun ω ↦ f₁ ω + (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * f₂ ω - f₃ ω |
        stateSigma S A t] =ᵐ[μ]
      fun ω ↦ μ[f₁ | stateSigma S A t] ω +
        (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * μ[f₂ | stateSigma S A t] ω -
        μ[f₃ | stateSigma S A t] ω := by
    have h1 := condExp_sub (hf₁_int.add (hf₂_int.const_mul
      (2 * M.lyapunovLipschitzConst τ * (N : ℝ)))) hf₃_int (stateSigma S A t)
    have h2 := condExp_add hf₁_int (hf₂_int.const_mul
      (2 * M.lyapunovLipschitzConst τ * (N : ℝ))) (stateSigma S A t)
    have h3 := condExp_smul (μ := μ) (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) f₂
      (stateSigma S A t)
    have heq12 : (f₁ + fun x ↦ 2 * M.lyapunovLipschitzConst τ * (N : ℝ) * f₂ x) - f₃ =
        fun ω ↦ f₁ ω + 2 * M.lyapunovLipschitzConst τ * (N : ℝ) * f₂ ω - f₃ ω := by
      funext ω; simp only [Pi.sub_apply, Pi.add_apply]
    have heq2 : (f₁ + fun x ↦ 2 * M.lyapunovLipschitzConst τ * (N : ℝ) * f₂ x) =
        fun ω ↦ f₁ ω + 2 * M.lyapunovLipschitzConst τ * (N : ℝ) * f₂ ω := by
      funext ω; simp only [Pi.add_apply]
    have heq3 : (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) • f₂ =
        fun ω ↦ 2 * M.lyapunovLipschitzConst τ * (N : ℝ) * f₂ ω := by
      funext ω; simp only [Pi.smul_apply, smul_eq_mul]
    rw [heq12, heq2] at h1
    rw [heq2, ← heq3] at h2
    filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1ω h2ω h3ω
    rw [h1ω, h2ω, h3ω]
  have hf₁_bd' : μ[f₁ | stateSigma S A t] ≤ᵐ[μ]
      fun _ ↦ (2 + M.kConf) * M.lyapunovDriftConst τ * Real.sqrt N := by
    have hf₁_eq : (fun ω ↦ max (M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω (t + 1)).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) -
        gammaMix τ * M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1))) 0) = f₁ := by
      funext ω
      dsimp only [f₁]
      rw [M'.idSubsetLyapunov_focusFrac_eq, M'.idSubsetLyapunov_focusFrac_eq]
    have hbd := M.focus_set_drift hAss s₀' t
    change μ[fun ω ↦ max (M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω (t + 1)).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) -
        gammaMix τ * M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1))) 0 | stateSigma S A t] ≤ᵐ[μ] _
      at hbd
    rwa [hf₁_eq] at hbd
  have hf₂_bd := M.non_shrinking hAss s₀' t
  have hf₃_eq := M'.condExp_idExecLaw_state_fn y' hy' s₀' t
    (fun s ↦ (1 - gammaMix τ) *
      M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s)
        (M'.focusCount y' hy' τ (stateIndicator s)))
  have hcov' : ∀ᵐ ω ∂μ, 1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1) ≤
      (1 / (M.reassignSlope * N)) *
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) + M.kCov τ / N := by
    filter_upwards [M.coverage hAss s₀' t] with ω hcω
    change 1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1) ≤
      (1 / (M.reassignSlope * N)) *
        M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) + M.kCov τ / N at hcω
    rwa [M'.idSubsetLyapunov_focusFrac_eq] at hcω
  filter_upwards [hmono, hlin, hf₁_bd', hf₂_bd, hf₃_eq, hcov'] with
    ω hmω hlω h1ω' h2ω' h3ω hcω'
  have hV_cov : M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ≤
      (1 + M.lyapunovLipschitzConst τ / M.reassignSlope) *
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
        M.lyapunovLipschitzConst τ * M.kCov τ := by
    have hmul := mul_le_mul_of_nonneg_left hcω'
      (mul_nonneg (M.lyapunovLipschitzConst_nonneg hAss.tau_pos) hNpos.le)
    have hlhs : M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) =
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
          M.lyapunovLipschitzConst τ * (N : ℝ) *
            (1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) := by
      rw [mainLyapunov_def, M'.idSubsetLyapunov_focusFrac_eq, hLh_eq]
    have hrhs_eq1 : M.lyapunovLipschitzConst τ * (N : ℝ) *
        ((1 / (M.reassignSlope * N)) *
          M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
            (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) + M.kCov τ / N) =
        (M.lyapunovLipschitzConst τ / M.reassignSlope) *
          M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
            (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
          M.lyapunovLipschitzConst τ * M.kCov τ := by
      field_simp [M.reassignSlope_pos.ne', hNpos.ne']
    linarith
  have hρ_pos : 0 < M.rhoV τ := M.rhoV_pos hAss.tau_pos
  have hden_pos : 0 < 1 + M.lyapunovLipschitzConst τ / M.reassignSlope := by
    have := div_nonneg (M.lyapunovLipschitzConst_nonneg hAss.tau_pos) M.reassignSlope_pos.le
    linarith
  have hV_rho : M.rhoV τ * M'.mainLyapunov y' hy' τ (stateIndicator (ω t).1) ≤
      (1 - gammaMix τ) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
        (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
        M.rhoV τ * M.lyapunovLipschitzConst τ * M.kCov τ := by
    have hmul := mul_le_mul_of_nonneg_left hV_cov hρ_pos.le
    have hcoeff : M.rhoV τ * (1 + M.lyapunovLipschitzConst τ / M.reassignSlope) =
        1 - gammaMix τ := by
      rw [rhoV_def, div_mul_cancel₀ _ hden_pos.ne']
    have h1 : M.rhoV τ * ((1 + M.lyapunovLipschitzConst τ / M.reassignSlope) *
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
        M.lyapunovLipschitzConst τ * M.kCov τ) =
        (1 - gammaMix τ) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
          (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) +
        M.rhoV τ * M.lyapunovLipschitzConst τ * M.kCov τ := by
      rw [mul_add, ← mul_assoc, hcoeff]; ring
    linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hN_div_sqrt : (N : ℝ) / Real.sqrt N = Real.sqrt N := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hNpos.le]
  have hf₂_term : (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * μ[f₂ | stateSigma S A t] ω ≤
      2 * M.lyapunovLipschitzConst τ * M.kMono τ * Real.sqrt N := by
    have hm2 := mul_le_mul_of_nonneg_left h2ω'
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)) hNpos.le)
    calc
      (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * μ[f₂ | stateSigma S A t] ω
          ≤ (2 * M.lyapunovLipschitzConst τ * (N : ℝ)) * (M.kMono τ / Real.sqrt N) := hm2
      _ = 2 * M.lyapunovLipschitzConst τ * M.kMono τ * ((N : ℝ) / Real.sqrt N) := by ring
      _ = 2 * M.lyapunovLipschitzConst τ * M.kMono τ * Real.sqrt N := by rw [hN_div_sqrt]
  have hkV_mul : M.kV τ * Real.sqrt N =
      (2 + M.kConf) * M.lyapunovDriftConst τ * Real.sqrt N +
        2 * M.lyapunovLipschitzConst τ * M.kMono τ * Real.sqrt N +
        M.rhoV τ * M.lyapunovLipschitzConst τ * M.kCov τ := by
    rw [kV_def, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hsqrt_pos.ne']
    ring
  have hf₃_val : μ[f₃ | stateSigma S A t] ω =
      (1 - gammaMix τ) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator (ω t).1)
        (M'.focusCount y' hy' τ (stateIndicator (ω t).1)) := h3ω
  linarith

lemma mainLyapunov_expectation_drift (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) (t : ℕ) :
    (∫ ω, M.reassignedMainLyapunov y hy τ (ω (t + 1)).1 ∂M.reassignedExecLaw y hy s₀) ≤
      (1 - M.rhoV τ) *
          (∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) +
        M.kV τ * Real.sqrt N := by
  let μ := M.reassignedExecLaw y hy s₀
  have htm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have htm1 : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω (t + 1)).1) :=
    measurable_fst.comp (measurable_pi_apply (t + 1))
  have hVt_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      M.reassignedMainLyapunov y hy τ (ω t).1) μ :=
    integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) htm
      (M.reassignedMainLyapunov y hy τ)
  have hVt1_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      M.reassignedMainLyapunov y hy τ (ω (t + 1)).1) μ :=
    integrable_comp_fintype (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω (t + 1)).1) htm1
      (M.reassignedMainLyapunov y hy τ)
  have hrhs_int : Integrable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      -M.rhoV τ * M.reassignedMainLyapunov y hy τ (ω t).1 + M.kV τ * Real.sqrt N) μ :=
    (hVt_int.const_mul _).add (integrable_const _)
  have hint := integral_mono_ae integrable_condExp hrhs_int (M.mainLyapunov_condExp_drift hAss s₀ t)
  rw [integral_condExp (stateSigma_le t), integral_sub hVt1_int hVt_int,
    integral_add (hVt_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_const] at hint
  simp only [μ, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  linarith

lemma mainLyapunov_expectation_zero (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (s₀ : Fin N → S) :
    (∫ ω, M.reassignedMainLyapunov y hy τ (ω 0).1 ∂M.reassignedExecLaw y hy s₀) =
      M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) := by
  let s₀' := fun i ↦ s₀ (M.reassignPerm y hy i)
  rw [reassignedExecLaw_def,
    (M.reassigned y hy).integral_idExecLaw_state_eq_pathLaw (M.reassignedLPSol y hy)
      (M.isLPFeasible_reassignedLPSol y hy) s₀' 0 (M.reassignedMainLyapunov y hy τ)]
  have hae := (M.reassigned y hy).pathLaw_ae_eval_zero
    ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
      (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy s₀'
  have hint : (∫ ω, M.reassignedMainLyapunov y hy τ (ω 0).1
        ∂(M.reassigned y hy).pathLaw ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy s₀') =
      ∫ _ω, M.reassignedMainLyapunov y hy τ s₀'
        ∂(M.reassigned y hy).pathLaw ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy s₀' := by
    refine integral_congr_ae ?_; filter_upwards [hae] with ω hω; rw [hω]
  exact hint.trans (by simp [s₀'])

private lemma unroll_contraction_pointwise {e : ℕ → ℝ} {r B : ℝ} (hB : 0 ≤ B)
    (hr0 : 0 ≤ 1 - r) (hr_pos : 0 < r)
    (hstep : ∀ t : ℕ, e (t + 1) ≤ (1 - r) * e t + B) :
    ∀ t : ℕ, e t ≤ (1 - r) ^ t * e 0 + B / r
  | 0 => by simp [div_nonneg hB hr_pos.le]
  | t + 1 => by
      have ih := unroll_contraction_pointwise hB hr0 hr_pos hstep t
      have h1 := (hstep t).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl)
      have hid : (1 - r) * ((1 - r) ^ t * e 0 + B / r) + B =
          (1 - r) ^ (t + 1) * e 0 + B / r := by
        rw [pow_succ']; field_simp [hr_pos.ne']; ring
      linarith

private lemma unroll_contraction_cesaro {e : ℕ → ℝ} (he_nn : ∀ t : ℕ, 0 ≤ e t)
    {r B : ℝ} (hr_pos : 0 < r)
    (hstep : ∀ t : ℕ, e (t + 1) ≤ (1 - r) * e t + B) {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t ≤ e 0 / (r * T) + B / r := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm : ∀ t : ℕ, r * e t ≤ (e t - e (t + 1)) + B := fun t ↦ by linarith [hstep t]
  have hsum : r * ∑ t ∈ Finset.range T, e t ≤ e 0 + (T : ℝ) * B := by
    calc
      r * ∑ t ∈ Finset.range T, e t
          = ∑ t ∈ Finset.range T, r * e t := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T, ((e t - e (t + 1)) + B) :=
            Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (∑ t ∈ Finset.range T, (e t - e (t + 1))) + (T : ℝ) * B := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (e 0 - e T) + (T : ℝ) * B := by rw [Finset.sum_range_sub']
      _ ≤ e 0 + (T : ℝ) * B := by linarith [he_nn T]
  have hrT_pos : 0 < r * (T : ℝ) := mul_pos hr_pos hTpos
  calc
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, e t
        = (r * ∑ t ∈ Finset.range T, e t) / (r * T) := by
          field_simp [hr_pos.ne', hTpos.ne']
    _ ≤ (e 0 + (T : ℝ) * B) / (r * T) := div_le_div_of_nonneg_right hsum hrT_pos.le
    _ = e 0 / (r * T) + B / r := by field_simp [hr_pos.ne', hTpos.ne']

/-- Pointwise expectation bound from unrolling Lemma `lem:drift-V`
(`Appendix.tex`, unnumbered display in proof of Lemma `lem:drift-V`):
$$\mathbb{E}[V(\bm{X}_t)] \le (1 - \rho_V)^t V(\bm{X}_0) + \frac{K_V \sqrt{N}}{\rho_V}.$$ -/
theorem mainLyapunov_expectation_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) (t : ℕ) :
    (∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) ≤
      (1 - M.rhoV τ) ^ t *
          M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) +
        M.kV τ * Real.sqrt N / M.rhoV τ := by
  have hB : 0 ≤ M.kV τ * Real.sqrt N :=
    mul_nonneg (M.kV_nonneg hAss.tau_pos) (Real.sqrt_nonneg N)
  have hr0 : 0 ≤ 1 - M.rhoV τ := sub_nonneg.mpr (M.rhoV_lt_one hAss.tau_pos).le
  rw [← M.mainLyapunov_expectation_zero y hy τ s₀]
  exact unroll_contraction_pointwise (e := fun k ↦
      ∫ ω, M.reassignedMainLyapunov y hy τ (ω k).1 ∂M.reassignedExecLaw y hy s₀)
    hB hr0 (M.rhoV_pos hAss.tau_pos) (M.mainLyapunov_expectation_drift hAss s₀) t

/-- Finite-horizon time-averaged Lyapunov bound (`Appendix.tex`, eq. (64)):
$$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[V(\bm{X}_t)] \le
\frac{V(\bm{X}_0)}{\rho_V T} + \frac{K_V \sqrt{N}}{\rho_V}.$$ -/
theorem finiteHorizon_cesaro_mainLyapunov_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀ ≤
      M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
          (M.rhoV τ * T) +
        M.kV τ * Real.sqrt N / M.rhoV τ := by
  have he_nn : ∀ t : ℕ,
      0 ≤ ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀ :=
    fun t ↦ integral_nonneg fun ω ↦ M.reassignedMainLyapunov_nonneg y hy hAss.tau_pos _
  rw [← M.mainLyapunov_expectation_zero y hy τ s₀]
  exact unroll_contraction_cesaro he_nn (M.rhoV_pos hAss.tau_pos)
    (M.mainLyapunov_expectation_drift hAss s₀) hT

/-- **Lemma `lem:drift-V` (Part 2, long-run average Lyapunov bound, `Appendix.tex`, eq. (65))**:
$$\lim_{T\to\infty} \frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[V(\bm{X}_t)] \le
\frac{K_V \sqrt{N}}{\rho_V}.$$ -/
theorem cesaro_mainLyapunov_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s₀ : Fin N → S) :
    Filter.limUnder Filter.atTop (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀) ≤
      M.kV τ * Real.sqrt N / M.rhoV τ := by
  obtain ⟨L_V, hL_V⟩ := M.exists_tendsto_cesaro_mainLyapunov y hy τ s₀
  rw [hL_V.limUnder_eq]
  have hlim_rhs : Tendsto (fun T : ℕ ↦
      M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
          (M.rhoV τ * T) +
        M.kV τ * Real.sqrt N / M.rhoV τ)
      atTop (𝓝 (M.kV τ * Real.sqrt N / M.rhoV τ)) := by
    have h0 : Tendsto (fun T : ℕ ↦
        (M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
          M.rhoV τ) / (T : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hrew : (fun T : ℕ ↦
        M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
            (M.rhoV τ * T) +
          M.kV τ * Real.sqrt N / M.rhoV τ) =
        fun T : ℕ ↦
          (M.reassignedMainLyapunov y hy τ (fun i ↦ s₀ (M.reassignPerm y hy i)) /
            M.rhoV τ) / (T : ℝ) +
            M.kV τ * Real.sqrt N / M.rhoV τ := by
      funext T; rw [div_div]
    rw [hrew]
    simpa using h0.add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hL_V hlim_rhs
    (eventually_atTop.mpr ⟨1, fun _ hT ↦ M.finiteHorizon_cesaro_mainLyapunov_le hAss s₀ hT⟩)

end DriftV

/-! ### 3. Main Optimality Gap Theorem (Theorem 1, `thm:opt-gap-bound`) -/

section MainTheorem

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] in
lemma coeff_mul_kV_div_rhoV_add_le_idGapConst (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hLh : 0 < M.lyapunovLipschitzConst τ) :
    ((2 * M.rMax + M.lyapunovLipschitzConst τ) / (M.lyapunovLipschitzConst τ * N)) *
        (M.kV τ * Real.sqrt N / M.rhoV τ) +
      2 * M.rMax * M.kConf / Real.sqrt N ≤
      M.idGapConst τ / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hsqrt_le_N : Real.sqrt N ≤ N := by
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    nlinarith
  have hη : 0 < M.reassignSlope := M.reassignSlope_pos
  have hγ : 0 < 1 - gammaMix τ := sub_pos.mpr (gammaMix_lt_one hτ)
  have hρ : 0 < M.rhoV τ := M.rhoV_pos hτ
  have hden_pos : 0 < 1 + M.lyapunovLipschitzConst τ / M.reassignSlope := by positivity
  set L := M.lyapunovLipschitzConst τ
  set η := M.reassignSlope
  set C := M.lyapunovDriftConst τ
  set Kc := M.kConf
  set Km := M.kMono τ
  set Kv := M.kCov τ
  set B : ℝ := 2 * C + C * Kc + 2 * L * Km
  have hkV_split : M.kV τ = B + M.rhoV τ * L * Kv / Real.sqrt N := by
    rw [kV_def]
  have hterm1 : ((2 * M.rMax + L) / (L * N)) * (B * Real.sqrt N / M.rhoV τ) =
      (((2 * M.rMax + L) * (1 / L + 1 / η) / (1 - gammaMix τ)) * B) / Real.sqrt N := by
    have hsqrt_div : Real.sqrt N / N = 1 / Real.sqrt N := by
      rw [div_eq_div_iff hNpos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hNpos.le]
    have h1 : ((2 * M.rMax + L) / (L * N)) * (B * Real.sqrt N / M.rhoV τ) =
        ((2 * M.rMax + L) * (1 + L / η) / (L * (1 - gammaMix τ))) * B *
          (Real.sqrt N / N) := by
      rw [rhoV_def]
      dsimp only [L, η]
      field_simp [hLh.ne', hη.ne', hγ.ne', hNpos.ne']
    rw [h1, hsqrt_div]
    field_simp [hLh.ne', hη.ne', hγ.ne', hsqrt_pos.ne']
  have hterm2 : ((2 * M.rMax + L) / (L * N)) *
      ((M.rhoV τ * L * Kv / Real.sqrt N) * Real.sqrt N / M.rhoV τ) =
      (2 * M.rMax + L) * Kv / N := by
    field_simp [hLh.ne', hNpos.ne', hρ.ne', hsqrt_pos.ne']
  have hterm2_le : (2 * M.rMax + L) * Kv / N ≤ (2 * M.rMax + L) * Kv / Real.sqrt N := by
    have hnn : 0 ≤ (2 * M.rMax + L) * Kv :=
      mul_nonneg (by linarith [M.rMax_nonneg]) (M.kCov_pos hτ).le
    exact div_le_div_of_nonneg_left hnn hsqrt_pos hsqrt_le_N
  have hsplit : ((2 * M.rMax + L) / (L * N)) * (M.kV τ * Real.sqrt N / M.rhoV τ) =
      ((2 * M.rMax + L) / (L * N)) * (B * Real.sqrt N / M.rhoV τ) +
        ((2 * M.rMax + L) / (L * N)) *
          ((M.rhoV τ * L * Kv / Real.sqrt N) * Real.sqrt N / M.rhoV τ) := by
    rw [hkV_split]; ring
  rw [M.idGapConst_eq_of_pos hLh, hsplit, hterm1, hterm2]
  have hadd_div :
      (((2 * M.rMax + L) * (1 / L + 1 / η) / (1 - gammaMix τ)) * B) / Real.sqrt N +
        (2 * M.rMax + L) * Kv / Real.sqrt N + 2 * M.rMax * Kc / Real.sqrt N =
      (((2 * M.rMax + L) * (1 / L + 1 / η) / (1 - gammaMix τ)) * B +
        (2 * M.rMax + L) * Kv + 2 * M.rMax * Kc) / Real.sqrt N := by
    simp_rw [add_div]
  linarith

/-- Optimality-gap bound relative to `M.lpObj y` for any LP-feasible solution `y` satisfying
Assumption 1. Used both for Theorem 1 (`idPolicyWithReassignment_optimalityGap_le`) and for the
sub-system reduction in Remark 1. -/
theorem lpObj_sub_avgReward_idPolicyWithReassignment_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s₀ : Fin N → S) :
    M.lpObj y - M.avgReward (M.idPolicyWithReassignment y hy).toHistoryPolicy s₀ ≤
      M.idGapConst τ / Real.sqrt N := by
  by_cases hLh : 0 < M.lyapunovLipschitzConst τ
  · have h1 := M.optimality_gap_by_mainLyapunov_lp hAss s₀
    have h2 := M.cesaro_mainLyapunov_le hAss s₀
    have hcoeff_nn : 0 ≤ (2 * M.rMax + M.lyapunovLipschitzConst τ) /
        (M.lyapunovLipschitzConst τ * N) := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hr := M.rMax_nonneg
      positivity
    have h3 := add_le_add (mul_le_mul_of_nonneg_left h2 hcoeff_nn)
      (le_rfl : 2 * M.rMax * M.kConf / Real.sqrt N ≤ 2 * M.rMax * M.kConf / Real.sqrt N)
    have h4 := M.coeff_mul_kV_div_rhoV_add_le_idGapConst hAss.tau_pos hLh
    exact h1.trans (h3.trans h4)
  · have hLh_eq : M.lyapunovLipschitzConst τ = 0 :=
      le_antisymm (not_lt.mp hLh) (M.lyapunovLipschitzConst_nonneg hAss.tau_pos)
    obtain ⟨hr0, _⟩ := M.rMax_eq_zero_of_lyapunovLipschitzConst_eq_zero hAss.tau_pos hLh_eq
    have hzero := M.lpObj_sub_avgReward_eq_zero_of_rMax_eq_zero
      (M.idPolicyWithReassignment y hy).toHistoryPolicy y hy s₀ hr0
    rw [hzero.1, hzero.2.1, sub_zero]
    exact div_nonneg (M.idGapConst_pos hAss.tau_pos).le (Real.sqrt_nonneg N)

/-- **Theorem 1 (`\label{thm:opt-gap-bound}`, optimality gap of ID policy with reassignment)**:
Under Assumption 1 (`IsUniformlyMixingUnichain`) for an optimal LP solution `y`, the long-run
average reward $R(\pi, \bm{S}_0)$ of Algorithm 2 (`idPolicyWithReassignment`) exists and satisfies
$$R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) \le \frac{C_{\mathrm{ID}}}{\sqrt{N}},$$
where $C_{\mathrm{ID}} = \mathrm{idGapConst}(M, \tau) > 0$ depends only on $(K, r_{\max},
c_{\max}, \alpha_{\min}, \tau)$ and is independent of $N$. -/
theorem idPolicyWithReassignment_optimalityGap_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy.1 τ)
    (s₀ : Fin N → S) :
    M.HasAvgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ ∧
      M.optimalAvgReward s₀ -
          M.avgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ ≤
        M.idGapConst τ / Real.sqrt N := by
  refine ⟨M.stationaryPolicy_hasAvgReward (M.idPolicyWithReassignment y hy.1) s₀, ?_⟩
  have hopt : M.optimalAvgReward s₀ ≤ M.lpObj y :=
    (M.optimalAvgReward_le_lpOptimalValue s₀).trans_eq hy.lpObj_eq.symm
  exact (sub_le_sub_right hopt _).trans
    (M.lpObj_sub_avgReward_idPolicyWithReassignment_le hAss s₀)

/-- Liminf optimality-gap formulation $R^*(N, \bm{S}_0) - R^-(\pi, \bm{S}_0) \le
C_{\mathrm{ID}} / \sqrt{N}$ from `sec:background` and Theorem 1. -/
theorem idPolicyWithReassignment_liminf_optimalityGap_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} (hy : M.IsOptimalLPSolution y) {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy.1 τ) (s₀ : Fin N → S) :
    M.optimalAvgReward s₀ -
        M.liminfAvgReward (M.idPolicyWithReassignment y hy.1).toHistoryPolicy s₀ ≤
      M.idGapConst τ / Real.sqrt N := by
  have h := M.idPolicyWithReassignment_optimalityGap_le hy hAss s₀
  rw [← h.1.avgReward_eq_liminf]
  exact h.2

end MainTheorem

end WCMDP

end Papers.arxiv_2502_06072

