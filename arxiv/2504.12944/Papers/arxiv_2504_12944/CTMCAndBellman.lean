module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleAction
public import PaperLib.Probability.Decision.MarkovDecisionProcess.RelativeValueIteration
public import Papers.arxiv_2504_12944.WeaklyCommunicating
public import Papers.arxiv_2504_12944.FullyActiveBridge
public import Papers.arxiv_2504_12944.APPFramework

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CTMC Finite-Horizon Convergence, Unichainness of Fully Active Policy, and Weakly Accessible
Bellman Optimality

Connects the continuous-time Markov chain (CTMC) and Markov decision process (MDP) foundations of
`arXiv:2504.12944v2` (`main_short.tex`, Sections 2.1 and 3.3): unichainness and stationary
uniqueness of `fullyActivePolicy`, convergence of `T⁻¹ * ctmcHorizonCost` to `BO-DOP` objectives,
weak accessibility of the uniformized DMP, and constant-gain Bellman optimality
(`IsFeasibleAvgBellmanSol`). Relies only on standard Lean axioms.
-/

public section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2504_12944

/-! ### 1. Unichainness and Stationary Uniqueness Under Fully Active Maintenance -/

private lemma reaches_repairStep_postDecision {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s : DMPState P.copies) (i : Fin N) (h : 0 < (postDecision s (μ s) i).repairing) :
    (dmpKernel P μ).Reaches s (repairStep (postDecision s (μ s)) i h) := by
  apply Kernel.reaches_of_pos
  rw [dmpKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos,
    ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_apply (isStochasticMatrix_dmpUniformized P μ),
    dmpUniformized_of_ne P μ (repairStep_postDecision_ne_self s (μ s) i h).symm, dmpRate_repairStep]
  have hs : 0 < (s i).repairing + (μ s).start i := by rwa [postDecision_repairing] at h
  exact mul_pos (inv_pos.mpr (dmpUniformizationRate_pos P))
    (mul_pos (Nat.cast_pos.mpr hs) (P.repairRate_pos i))

private def fullyActiveRepairLoad {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) : ℕ :=
  ∑ i : Fin N, (postDecision s (FeasibleAction.fullyActive s) i).repairing

private lemma eq_allHealthyState_of_fullyActiveRepairLoad_eq_zero {N : ℕ} {M : Fin N → ℕ}
    {s : DMPState M} (h0 : fullyActiveRepairLoad s = 0) : s = allHealthyState M := by
  have hall : ∀ i : Fin N, (postDecision s (FeasibleAction.fullyActive s) i).repairing = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 i (Finset.mem_univ i)
  funext i; have hi := hall i
  simp only [postDecision_repairing, FeasibleAction.fullyActive_start] at hi
  ext <;> simp only [allHealthyState_apply, CompState.allHealthy_repairing,
    CompState.allHealthy_damaged] <;> omega

private lemma reaches_allHealthyState_fullyActive_aux {N : ℕ} (P : DMPParams N) :
    ∀ (k : ℕ) (s : DMPState P.copies), fullyActiveRepairLoad s ≤ k →
      (dmpKernel P (fullyActivePolicy P.copies)).Reaches s (allHealthyState P.copies)
  | 0, s, hk => (eq_allHealthyState_of_fullyActiveRepairLoad_eq_zero (Nat.eq_zero_of_le_zero hk)) ▸
      Kernel.Reaches.refl _
  | k + 1, s, hk => by
      by_cases hs : fullyActiveRepairLoad s = 0
      · exact reaches_allHealthyState_fullyActive_aux P 0 s (by omega)
      · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        have h' : 0 < (postDecision s (fullyActivePolicy P.copies s) i).repairing := by
          simpa only [fullyActivePolicy_apply] using Nat.pos_of_ne_zero hi
        set u := repairStep (postDecision s (fullyActivePolicy P.copies s)) i h'
        have hu_load : fullyActiveRepairLoad u < fullyActiveRepairLoad s := by
          dsimp only [fullyActiveRepairLoad]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _
            (fun j ↦ (postDecision s (FeasibleAction.fullyActive s) j).repairing)
            (Finset.mem_univ i)]
          have herase : (∑ j ∈ Finset.univ.erase i,
              (postDecision u (FeasibleAction.fullyActive u) j).repairing) =
              ∑ j ∈ Finset.univ.erase i,
                (postDecision s (FeasibleAction.fullyActive s) j).repairing :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp only [postDecision_repairing, FeasibleAction.fullyActive_start, u,
                repairStep_ne _ _ (Finset.ne_of_mem_erase hj), postDecision_damaged,
                Nat.sub_self, add_zero, fullyActivePolicy_apply]
          have hi_u : (postDecision u (FeasibleAction.fullyActive u) i).repairing =
              (postDecision s (FeasibleAction.fullyActive s) i).repairing - 1 := by
            simp only [postDecision_repairing, FeasibleAction.fullyActive_start, u,
              repairStep_same, CompState.completeRepair_repairing,
              CompState.completeRepair_damaged, postDecision_damaged, Nat.sub_self, add_zero,
              fullyActivePolicy_apply]
          rw [herase, hi_u]; omega
        exact (reaches_repairStep_postDecision P (fullyActivePolicy P.copies) s i h').trans
          (reaches_allHealthyState_fullyActive_aux P k u (by omega))

/-- Under `fullyActivePolicy P.copies`, every state reaches `allHealthyState P.copies`. -/
theorem reaches_allHealthyState_fullyActive {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) :
    (dmpKernel P (fullyActivePolicy P.copies)).Reaches s (allHealthyState P.copies) :=
  reaches_allHealthyState_fullyActive_aux P (fullyActiveRepairLoad s) s le_rfl

/-- The uniformized Markov kernel under `fullyActivePolicy P.copies` is unichain. -/
theorem isUnichain_dmpKernel_fullyActive {N : ℕ} (P : DMPParams N) :
    (dmpKernel P (fullyActivePolicy P.copies)).IsUnichain :=
  (Kernel.isUnichain_iff_exists_forall_reaches _).mpr
    ⟨allHealthyState P.copies, reaches_allHealthyState_fullyActive P⟩

/-- The uniformized transition matrix under `fullyActivePolicy P.copies` is unichain. -/
theorem isUnichain_dmpUniformized_fullyActive {N : ℕ} (P : DMPParams N) :
    (dmpUniformized P (fullyActivePolicy P.copies)).IsUnichain :=
  (isUnichain_dmpUniformized_iff P (fullyActivePolicy P.copies)).mpr
    (isUnichain_dmpKernel_fullyActive P)

/-- Any CTMC global-balance weight for `dmpGenerator P μ` is a stationary probability
distribution for `dmpUniformized P μ`. -/
lemma isStationaryMeasure_dmpUniformized_of_isCTMCGlobalBalance {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) {w : DMPState P.copies → ℝ}
    (hbal : IsCTMCGlobalBalance (dmpGenerator P μ) w) :
    IsProbDist w ∧ IsStationaryMeasure (dmpUniformized P μ) w := by
  have hdtmc := (isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance (dmpGenerator P μ)
    (dmpUniformizationRate_pos P).ne' w).mpr hbal
  rw [← (isMarkovGenerator_dmpGenerator P μ).uniformizedChain_eq_uniformizedMatrix
    (dmpUniformizationRate P)] at hdtmc
  have hdtmc' := (isDTMCStationary_iff _ w).mp hdtmc
  refine ⟨isProbDist_iff.mpr ((isProbWeight_iff w).mp hdtmc'.1), ?_⟩
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext t; simpa only [dmpUniformized_def, Matrix.vecMul, dotProduct] using hdtmc'.2 t

/-- The unique stationary distribution of `dmpUniformized P (fullyActivePolicy P.copies)` equals
`fullyActiveStatDist P`. -/
theorem stationary_dmpUniformized_fullyActive {N : ℕ} (P : DMPParams N) :
    (isUnichain_dmpUniformized_fullyActive P).stationary = fullyActiveStatDist P := by
  have hstat := isStationaryMeasure_dmpUniformized_of_isCTMCGlobalBalance P
    (fullyActivePolicy P.copies) (isCTMCGlobalBalance_fullyActiveStatDist P)
  exact ((isUnichain_dmpUniformized_fullyActive P).eq_stationary hstat.1 hstat.2).symm

/-- `fullyActiveStatDist P` is the unique CTMC global-balance distribution for
`dmpGenerator P (fullyActivePolicy P.copies)`. -/
theorem eq_fullyActiveStatDist_of_isCTMCGlobalBalance {N : ℕ} (P : DMPParams N)
    {w : DMPState P.copies → ℝ}
    (hbal : IsCTMCGlobalBalance (dmpGenerator P (fullyActivePolicy P.copies)) w) :
    w = fullyActiveStatDist P := by
  have hstat := isStationaryMeasure_dmpUniformized_of_isCTMCGlobalBalance P
    (fullyActivePolicy P.copies) hbal
  exact ((isUnichain_dmpUniformized_fullyActive P).eq_stationary hstat.1 hstat.2).trans
    (stationary_dmpUniformized_fullyActive P)

/-! ### 2. Continuous-Time Finite-Horizon Cost and Long-Run Average Cost Limit -/

/-- Continuous-time `T`-horizon expected cost `∫_0^T (exp (t Q) c)(s) dt` from initial state `s`
for a generator matrix `Q` and state cost rate vector `c`. -/
noncomputable def ctmcHorizonCost {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (c : S → ℝ) (T : ℝ) (s : S) : ℝ :=
  ∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • Q) *ᵥ c) s

lemma ctmcHorizonCost_def {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (c : S → ℝ) (T : ℝ) (s : S) :
    ctmcHorizonCost Q c T s = ∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • Q) *ᵥ c) s := by rfl

private lemma continuous_exp_smul_mulVec_apply {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (c : S → ℝ) (s : S) :
    Continuous fun t : ℝ ↦ (NormedSpace.exp (t • Q) *ᵥ c) s :=
  continuous_finsetSum _ fun j _ ↦
    ((continuous_apply_apply s j).comp (Matrix.continuous_exp_smul Q)).mul continuous_const

private lemma continuous_exp_smul_mul_mulVec_apply {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (h : S → ℝ) (s : S) :
    Continuous fun t : ℝ ↦ ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s :=
  continuous_finsetSum _ fun j _ ↦ ((continuous_apply_apply s j).comp
    ((Matrix.continuous_exp_smul Q).matrix_mul continuous_const)).mul continuous_const

private lemma ctmcHorizonCost_add_exp_mulVec_sub {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (c h : S → ℝ) (T : ℝ) (s : S) :
    ctmcHorizonCost Q c T s + ((NormedSpace.exp (T • Q) *ᵥ h) s - h s) =
      ∫ t in (0 : ℝ)..T,
        ((NormedSpace.exp (t • Q) *ᵥ c) s + ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s) := by
  have h_int_Qh : (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s) =
      (NormedSpace.exp (T • Q) *ᵥ h) s - h s := by
    have h1s := congrFun (congrArg (· *ᵥ h)
      (Matrix.exp_smul_sub_eq_matrixIntervalIntegral Q 0 T)) s
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply] at h1s
    rw [h1s]; simp only [Matrix.mulVec, dotProduct, Matrix.matrixIntervalIntegral_apply]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (Matrix.intervalIntegrable_apply_of_continuous
        ((Matrix.continuous_exp_smul Q).matrix_mul continuous_const) 0 T s j).mul_const (h j)]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const (h j) _
  rw [ctmcHorizonCost_def, ← h_int_Qh, ← intervalIntegral.integral_add
    ((continuous_exp_smul_mulVec_apply Q c s).intervalIntegrable 0 T)
    ((continuous_exp_smul_mul_mulVec_apply Q h s).intervalIntegrable 0 T)]

private lemma exp_smul_mulVec_add_mul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (c h : S → ℝ) (t : ℝ) (s : S) :
    (NormedSpace.exp (t • Q) *ᵥ c) s + ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s =
      ∑ j : S, NormedSpace.exp (t • Q) s j * (c j + (Q *ᵥ h) j) := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- Continuous-time average-cost convergence from any solution `(g, h)` of the continuous-time
Poisson equation `c + Q *ᵥ h = g`. -/
theorem tendsto_ctmcHorizonCost_div_of_poisson {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (c : S → ℝ) {g : ℝ} {h : S → ℝ}
    (hPoiss : ∀ u : S, c u + (Q *ᵥ h) u = g) (s : S) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost Q c T s) atTop (𝓝 g) := by
  have hid_eq (T : ℝ) :
      ctmcHorizonCost Q c T s + ((NormedSpace.exp (T • Q) *ᵥ h) s - h s) = T * g := by
    rw [ctmcHorizonCost_add_exp_mulVec_sub]
    have hpt : ∀ t : ℝ, (NormedSpace.exp (t • Q) *ᵥ c) s +
        ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s = g := fun t ↦ by
      rw [exp_smul_mulVec_add_mul_mulVec]
      simp_rw [hPoiss, ← Finset.sum_mul, Matrix.sum_exp_smul_row_eq_one hQ.row_sum t s, one_mul]
    simp_rw [hpt]; simp [intervalIntegral.integral_const, smul_eq_mul]
  have hbound_err : ∀ᶠ T : ℝ in atTop,
      ‖T⁻¹ * ctmcHorizonCost Q c T s - g‖ ≤ T⁻¹ * (2 * ‖h‖) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hdiff : T⁻¹ * ctmcHorizonCost Q c T s - g =
        T⁻¹ * (h s - (NormedSpace.exp (T • Q) *ᵥ h) s) := by
      have hT0 : T ≠ 0 := hT.ne'; have he := hid_eq T; field_simp [hT0]; linarith
    have h1 : |h s| ≤ ‖h‖ := Real.norm_eq_abs (h s) ▸ norm_le_pi_norm h s
    have h2 : |(NormedSpace.exp (T • Q) *ᵥ h) s| ≤ ‖h‖ :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (NormedSpace.exp (T • Q) *ᵥ h) s).trans
        (Matrix.norm_exp_smul_mulVec_le hQ hT.le h)
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (inv_nonneg.mpr hT.le)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_err
    (by simpa using tendsto_inv_atTop_zero.mul_const (2 * ‖h‖)))

/-- Continuous-time `liminf` lower bound from any super-Poisson inequality
`g ≤ c u + (Q *ᵥ h) u`. -/
theorem le_liminf_ctmcHorizonCost_div_of_superPoisson {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (c : S → ℝ) {g : ℝ} {h : S → ℝ}
    (hSub : ∀ u : S, g ≤ c u + (Q *ᵥ h) u) (s : S) :
    g ≤ Filter.liminf (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost Q c T s) atTop := by
  have hBdd : IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost Q c T s) := by
    refine ⟨‖c‖, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)⟩
    have hint : ctmcHorizonCost Q c T s ≤ ∫ _ in (0 : ℝ)..T, ‖c‖ := by
      rw [ctmcHorizonCost_def]
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_exp_smul_mulVec_apply Q c s).intervalIntegrable 0 T)
        intervalIntegrable_const fun t ht ↦ ?_
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (NormedSpace.exp (t • Q) *ᵥ c) s).trans
          (Matrix.norm_exp_smul_mulVec_le hQ ht.1 c))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] using hmul
  refine le_of_forall_lt fun b hb ↦ ?_
  have hlow : ∀ᶠ T : ℝ in atTop, g - T⁻¹ * (2 * ‖h‖) ≤ T⁻¹ * ctmcHorizonCost Q c T s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hint_ge : ∫ _ in (0 : ℝ)..T, g ≤ ∫ t in (0 : ℝ)..T,
        ((NormedSpace.exp (t • Q) *ᵥ c) s + ((NormedSpace.exp (t • Q) * Q) *ᵥ h) s) := by
      refine intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        (((continuous_exp_smul_mulVec_apply Q c s).add
          (continuous_exp_smul_mul_mulVec_apply Q h s)).intervalIntegrable 0 T) fun t ht ↦ ?_
      rw [exp_smul_mulVec_add_mul_mulVec]
      have hsto := Matrix.isStochasticMatrix_exp_smul hQ ht.1
      have hsum1 : ∑ j : S, NormedSpace.exp (t • Q) s j * g = g := by
        rw [← Finset.sum_mul, Matrix.sum_exp_smul_row_eq_one hQ.row_sum t s, one_mul]
      rw [← hsum1]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hSub j) (hsto.nonneg s j)
    rw [← ctmcHorizonCost_add_exp_mulVec_sub] at hint_ge
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    have h1 : |h s| ≤ ‖h‖ := Real.norm_eq_abs (h s) ▸ norm_le_pi_norm h s
    have h2 : |(NormedSpace.exp (T • Q) *ᵥ h) s| ≤ ‖h‖ :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (NormedSpace.exp (T • Q) *ᵥ h) s).trans
        (Matrix.norm_exp_smul_mulVec_le hQ hT.le h)
    have herr : (NormedSpace.exp (T • Q) *ᵥ h) s - h s ≤ 2 * ‖h‖ := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    have hmul := mul_le_mul_of_nonneg_left (show T * g - 2 * ‖h‖ ≤ ctmcHorizonCost Q c T s by
      linarith) (inv_nonneg.mpr hT.le)
    have hT0 : T ≠ 0 := hT.ne'
    have hrew : T⁻¹ * (T * g - 2 * ‖h‖) = g - T⁻¹ * (2 * ‖h‖) := by
      field_simp [hT0]
    linarith
  have hlim : Tendsto (fun T : ℝ ↦ g - T⁻¹ * (2 * ‖h‖)) atTop (𝓝 g) := by
    simpa only [zero_mul, sub_zero] using (tendsto_const_nhds (x := g)).sub
      (tendsto_inv_atTop_zero.mul_const (2 * ‖h‖))
  have hb_ev : ∀ᶠ T : ℝ in atTop, g - (g - b) / 2 ≤ T⁻¹ * ctmcHorizonCost Q c T s := by
    have hlt : g - (g - b) / 2 < g := by linarith
    filter_upwards [hlim.eventually (eventually_gt_nhds hlt), hlow] with T hT1 hT2
    exact hT1.le.trans hT2
  exact lt_of_lt_of_le (by linarith : b < g - (g - b) / 2)
    (Filter.le_liminf_of_le hBdd.isCoboundedUnder_ge hb_ev)

/-- For any finite-state Markov generator `Q` whose uniformized chain `Q.uniformizedChain Λ`
(`Λ > 0`) is unichain, `T⁻¹ * ctmcHorizonCost Q c T s` converges as `T → ∞` to
`stationaryAverageCost hU.stationary c` for every initial state `s`. -/
theorem tendsto_ctmcHorizonCost_div_of_isUnichain {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hU : (Q.uniformizedChain Λ).IsUnichain) (c : S → ℝ) (s : S) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost Q c T s) atTop
      (𝓝 (stationaryAverageCost hU.stationary c)) := by
  let P_tr : S → Unit → S → ℝ := fun u _ v ↦ Q.uniformizedChain Λ u v
  let cost_tr : S → Unit → ℝ := fun u _ ↦ Λ⁻¹ * c u
  let π : Matrix S Unit ℝ := deterministicPolicyMatrix (fun _ : S ↦ ())
  have hMat : mdpPolicyTransitionMatrix P_tr π = Q.uniformizedChain Λ := by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq]; ext u v; rfl
  have hPπ : (mdpPolicyTransitionMatrix P_tr π).IsUnichain := hMat ▸ hU
  let g := policyAverageCost cost_tr hPπ; let h := policyBias cost_tr hPπ
  have hstat_eq : policyStationary hPπ = hU.stationary := by
    have hsm := isStationaryMeasure_policyStationary hPπ
    rw [hMat] at hsm; exact hU.eq_stationary (isProbDist_policyStationary hPπ) hsm
  let gAvg := stationaryAverageCost hU.stationary c
  have hg_eq : Λ * g = gAvg := by
    have hg0 : g = Λ⁻¹ * gAvg := by
      dsimp only [g, gAvg]; rw [policyAverageCost_def, hstat_eq, stationaryAverageCost_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [π]; rw [mdpPolicyCost_deterministicPolicyMatrix]; dsimp only [cost_tr]; ring
    rw [hg0, mul_inv_cancel_left₀ hΛ.ne']
  have hPoisson_ctmc : ∀ u : S, c u + (Q *ᵥ h) u = gAvg := fun u ↦ by
    have hu := isPolicyPoisson_policyAverageCost_policyBias cost_tr hPπ u; dsimp only [g, h,
      π] at hu
    rw [mdpPolicyCost_deterministicPolicyMatrix, hMat, Matrix.uniformizedChain_def,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hu
    simp only [cost_tr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu
    have hmul := congrArg (Λ * ·) hu
    have hlhs : Λ * (g + h u) = gAvg + Λ * h u := by rw [mul_add, hg_eq]
    have hrhs : Λ * (Λ⁻¹ * c u + (h u + Λ⁻¹ * (Q *ᵥ h) u)) = c u + Λ * h u + (Q *ᵥ h) u := by
      rw [mul_add, mul_add, mul_inv_cancel_left₀ hΛ.ne', mul_inv_cancel_left₀ hΛ.ne']; ring
    change Λ * (g + h u) = Λ * (Λ⁻¹ * c u + (h u + Λ⁻¹ * (Q *ᵥ h) u)) at hmul; linarith
  exact tendsto_ctmcHorizonCost_div_of_poisson hQ c hPoisson_ctmc s

private lemma tendsto_ctmcHorizonCost_fullyActive_aux {N : ℕ} (P : DMPParams N)
    (c : DMPState P.copies → ℝ) (s : DMPState P.copies) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (fullyActivePolicy P.copies))
      c T s) atTop (𝓝 (stationaryAverageCost (fullyActiveStatDist P) c)) := by
  have hU : ((dmpGenerator P (fullyActivePolicy P.copies)).uniformizedChain
      (dmpUniformizationRate P)).IsUnichain := by
    rw [← dmpUniformized_def]; exact isUnichain_dmpUniformized_fullyActive P
  have hlim := tendsto_ctmcHorizonCost_div_of_isUnichain
    (isMarkovGenerator_dmpGenerator P (fullyActivePolicy P.copies)) (dmpUniformizationRate_pos P)
    hU c s
  have hsm : IsStationaryMeasure (dmpUniformized P (fullyActivePolicy P.copies)) hU.stationary := by
    simpa only [dmpUniformized_def] using hU.isStationaryMeasure_stationary
  rwa [((isUnichain_dmpUniformized_fullyActive P).eq_stationary
    hU.isProbDist_stationary hsm).trans (stationary_dmpUniformized_fullyActive P)] at hlim

/-- For every initial state `s`, the long-run continuous-time average operational cost under
`fullyActivePolicy P.copies` converges to `bodopOpObjInt P P.copies` when `Monotone P.usageCost`.
-/
theorem tendsto_ctmcHorizonCost_fullyActive_op {N : ℕ} (P : DMPParams N)
    (hc : Monotone P.usageCost) (s : DMPState P.copies) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (fullyActivePolicy P.copies))
      (fun u ↦ opCostRate P u (fullyActivePolicy P.copies u)) T s) atTop
      (𝓝 (bodopOpObjInt P P.copies)) := by
  simpa only [fullyActivePolicy_apply, stationaryAverageCost_fullyActive_op P hc] using
    tendsto_ctmcHorizonCost_fullyActive_aux P
      (fun u ↦ opCostRate P u (fullyActivePolicy P.copies u)) s

/-- For every initial state `s`, the long-run continuous-time average failure cost under
`fullyActivePolicy P.copies` converges to `bodopFailObjInt P P.copies`. -/
theorem tendsto_ctmcHorizonCost_fullyActive_fail {N : ℕ} (P : DMPParams N)
    (s : DMPState P.copies) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (fullyActivePolicy P.copies))
      (fun u ↦ failCostRate P u (fullyActivePolicy P.copies u)) T s) atTop
      (𝓝 (bodopFailObjInt P P.copies)) := by
  simpa only [fullyActivePolicy_apply, stationaryAverageCost_fullyActive_fail P] using
    tendsto_ctmcHorizonCost_fullyActive_aux P
      (fun u ↦ failCostRate P u (fullyActivePolicy P.copies u)) s

/-! ### 3. Weakly Accessible Uniformized MDP and Constant-Gain Bellman Optimality -/

/-- Ambient finite action space `(i : Fin N) → Fin (M i + 1)` containing all feasible repair
actions at every state. -/
abbrev DMPActionVec {N : ℕ} (M : Fin N → ℕ) := (i : Fin N) → Fin (M i + 1)

/-- Clamp an ambient action vector `a : DMPActionVec M` to a feasible action at state `s`. -/
def dmpClampAction {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : DMPActionVec M) : FeasibleAction s :=
  ⟨fun i ↦ min (a i).val (s i).damaged, fun _ ↦ min_le_right _ _⟩

@[simp] lemma dmpClampAction_start {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : DMPActionVec M) (i : Fin N) :
    (dmpClampAction s a).start i = min (a i).val (s i).damaged := by rfl

/-- Embed a feasible action `a : FeasibleAction s` into the ambient type `DMPActionVec M`. -/
def dmpToActionVec {N : ℕ} {M : Fin N → ℕ} {s : DMPState M}
    (a : FeasibleAction s) : DMPActionVec M :=
  fun i ↦ ⟨a.start i, Nat.lt_succ_of_le ((a.start_le i).trans (CompState.damaged_le (s i)))⟩

@[simp] lemma dmpToActionVec_val {N : ℕ} {M : Fin N → ℕ} {s : DMPState M}
    (a : FeasibleAction s) (i : Fin N) : (dmpToActionVec a i).val = a.start i := by rfl

@[simp] lemma dmpClampAction_dmpToActionVec {N : ℕ} {M : Fin N → ℕ} {s : DMPState M}
    (a : FeasibleAction s) : dmpClampAction s (dmpToActionVec a) = a := by
  ext i; simp only [dmpClampAction_start, dmpToActionVec_val]; exact min_eq_left (a.start_le i)

/-- Finset of feasible actions `a : DMPActionVec M` at state `s`, consisting of all vectors
satisfying `(a i).val ≤ (s i).damaged` for all `i`. -/
def dmpActionFinset {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) : Finset (DMPActionVec M) :=
  Finset.univ.filter fun a ↦ ∀ i : Fin N, (a i).val ≤ (s i).damaged

lemma dmpActionFinset_def {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) :
    dmpActionFinset s = Finset.univ.filter fun a ↦ ∀ i : Fin N, (a i).val ≤ (s i).damaged := by rfl

@[simp] lemma mem_dmpActionFinset_iff {N : ℕ} {M : Fin N → ℕ} {s : DMPState M}
    {a : DMPActionVec M} : a ∈ dmpActionFinset s ↔ ∀ i : Fin N, (a i).val ≤ (s i).damaged := by
  simp [dmpActionFinset_def]

lemma dmpToActionVec_mem_dmpActionFinset {N : ℕ} {M : Fin N → ℕ} {s : DMPState M}
    (a : FeasibleAction s) : dmpToActionVec a ∈ dmpActionFinset s :=
  mem_dmpActionFinset_iff.mpr fun i ↦ a.start_le i

/-- Every state admits at least the zero action in `dmpActionFinset s`. -/
lemma dmpActionFinset_nonempty {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) :
    (dmpActionFinset s).Nonempty := ⟨fun _ ↦ 0, mem_dmpActionFinset_iff.mpr fun _ ↦ by simp⟩

/-- Uniformized transition kernel over the ambient action space `DMPActionVec P.copies`, defined
using the clamped feasible action `dmpClampAction` and `Matrix.uniformizedChain`. -/
noncomputable def dmpUniformizedKernelRaw {N : ℕ} (P : DMPParams N)
    (s : DMPState P.copies) (a : DMPActionVec P.copies) (s' : DMPState P.copies) : ℝ :=
  Matrix.uniformizedChain (dmpGenerator P (fun u ↦ dmpClampAction u a))
    (dmpUniformizationRate P) s s'

lemma dmpUniformizedKernelRaw_def {N : ℕ} (P : DMPParams N)
    (s : DMPState P.copies) (a : DMPActionVec P.copies) (s' : DMPState P.copies) :
    dmpUniformizedKernelRaw P s a s' = Matrix.uniformizedChain
      (dmpGenerator P (fun u ↦ dmpClampAction u a)) (dmpUniformizationRate P) s s' := by rfl

lemma dmpUniformizedKernelRaw_eq_dmpUniformized {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) {s : DMPState P.copies} {a : DMPActionVec P.copies}
    (ha : dmpClampAction s a = μ s) (s' : DMPState P.copies) :
    dmpUniformizedKernelRaw P s a s' = dmpUniformized P μ s s' := by
  rw [dmpUniformizedKernelRaw_def, dmpUniformized_def, Matrix.uniformizedChain_apply,
    Matrix.uniformizedChain_apply, dmpGenerator_apply, dmpGenerator_apply, ha]

/-- `dmpUniformizedKernelRaw P` is a total-action `IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_dmpUniformizedKernelRaw {N : ℕ} (P : DMPParams N) :
    IsMDPTransitionKernel (dmpUniformizedKernelRaw P) := by
  rw [isMDPTransitionKernel_iff]; intro a
  have hStoch := isStochasticMatrix_dmpUniformized P (fun u ↦ dmpClampAction u a)
  simp_rw [dmpUniformizedKernelRaw_eq_dmpUniformized P (fun u ↦ dmpClampAction u a) rfl]
  exact ⟨fun s s' ↦ hStoch.nonneg s s', fun s ↦ hStoch.row_sum s⟩

/-- `dmpUniformizedKernelRaw P` is a feasible MDP kernel for `dmpActionFinset`. -/
theorem isFeasibleMDPKernel_dmpUniformizedKernelRaw {N : ℕ} (P : DMPParams N) :
    IsFeasibleMDPKernel (dmpActionFinset (M := P.copies)) (dmpUniformizedKernelRaw P) :=
  (isMDPTransitionKernel_dmpUniformizedKernelRaw P).isFeasibleMDPKernel _

private lemma dmpKernel_pow_pos_iff {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (n : ℕ) (s s' : DMPState P.copies) :
    0 < ((dmpKernel P μ) ^ n) s {s'} ↔ 0 < (dmpUniformized P μ ^ n) s s' := by
  rw [dmpKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_pos,
    ← NNReal.coe_pos, IsStochasticMatrix.coe_toRowStochastic_pow_apply]

private lemma notMem_closedCommClass_allRepairingState {N : ℕ} (P : DMPParams N)
    {i₀ : Fin N} (hi₀ : 0 < P.copies i₀) (π : Matrix (DMPState P.copies) (DMPActionVec P.copies) ℝ)
    (hπ : IsStochasticMatrix π) (C : Set (DMPState P.copies)) :
    let K := feasibleKernel (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies)
      (dmpUniformizedKernelRaw P)
    let M := mdpPolicyTransitionMatrix K π
    ((∃ y, C = {z | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)}) ∧
      ∀ x ∈ C, ∀ z ∉ C, M x z = 0) → allRepairingState P.copies ∉ C := by
  intro K M hC hmem; set s₂ := allRepairingState P.copies
  have hK : IsMDPTransitionKernel K := isMDPTransitionKernel_feasibleKernel
    (dmpActionFinset_nonempty P.copies) (isFeasibleMDPKernel_dmpUniformizedKernelRaw P)
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hK hπ
  have h_no1 : ∀ x, x ≠ s₂ → M x s₂ = 0 := fun x hx ↦ Finset.sum_eq_zero fun a _ ↦ by
    have ha : K x a s₂ = 0 := by
      dsimp only [K]; rw [feasibleKernel_apply]
      let μ : DSPolicy P.copies := fun u ↦ dmpClampAction u
        (actionProjection (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) x a)
      rw [dmpUniformizedKernelRaw_eq_dmpUniformized P μ rfl, dmpUniformized_of_ne P μ hx,
        dmpRate_allRepairingState_eq_zero P (μ x) hx, mul_zero]
    rw [ha, zero_mul]
  have h_no : ∀ n, 1 ≤ n → ∀ x, x ≠ s₂ → (M ^ n) x s₂ = 0 := fun n ↦ by
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
      intro _ x hx
      by_cases hn0 : n = 0
      · subst hn0; simpa using h_no1 x hx
      · rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z = s₂
        · subst hz; rw [ih (Nat.pos_of_ne_zero hn0) x hx, zero_mul]
        · rw [h_no1 z hz, mul_zero]
  have hK_lt : ∀ a : DMPActionVec P.copies, K s₂ a s₂ < 1 := fun a ↦ by
    dsimp only [K]; rw [feasibleKernel_apply]
    let μ₀ : DSPolicy P.copies := fun u ↦ dmpClampAction u (actionProjection
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) s₂ a)
    rw [dmpUniformizedKernelRaw_eq_dmpUniformized P μ₀ rfl, dmpUniformized_def,
      Matrix.uniformizedChain_diag, dmpGenerator_apply, dmpRate_self, dmpTotalExitRate_def]
    let w := postDecision (allRepairingState P.copies) (μ₀ (allRepairingState P.copies))
    have hpos_rep : 0 < (w i₀).repairing := by
      simp only [w, postDecision_repairing, allRepairingState_apply,
        CompState.allRepairing_repairing]; omega
    have hterm : 0 < ((w i₀).healthy : ℝ) * P.failRate i₀ +
        ((w i₀).repairing : ℝ) * P.repairRate i₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (P.failRate_pos i₀).le)
        (mul_pos (Nat.cast_pos.mpr hpos_rep) (P.repairRate_pos i₀))
    have hsum : 0 < ∑ i : Fin N,
        (((w i).healthy : ℝ) * P.failRate i + ((w i).repairing : ℝ) * P.repairRate i) :=
      lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ ↦ add_nonneg
        (mul_nonneg (Nat.cast_nonneg (w i).healthy) (P.failRate_pos i).le)
        (mul_nonneg (Nat.cast_nonneg (w i).repairing) (P.repairRate_pos i).le))
        (Finset.mem_univ i₀))
    linarith [mul_pos (inv_pos.mpr (dmpUniformizationRate_pos P)) hsum]
  have hM_lt : M s₂ s₂ < 1 := by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hπ.row_sum s₂ ▸ one_ne_zero)
    simpa [M, mdpPolicyTransitionMatrix_apply, hπ.row_sum s₂] using
      Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_right (hK_lt a).le (hπ.nonneg s₂ a))
        ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_right (hK_lt a₀)
          (lt_of_le_of_ne (hπ.nonneg s₂ a₀) (Ne.symm ha₀))⟩
  have hex_u : ∃ u, u ≠ s₂ ∧ 0 < M s₂ u := by
    by_contra hno; push Not at hno
    have hsum1 : ∑ u : DMPState P.copies, M s₂ u = M s₂ s₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₂), Finset.sum_eq_zero fun u hu ↦
        le_antisymm (hno u (Finset.ne_of_mem_erase hu)) (hM.nonneg s₂ u), add_zero]
    linarith [hM.row_sum s₂]
  obtain ⟨u, hu_ne, _⟩ := hex_u; obtain ⟨⟨y, rfl⟩, hC_closed⟩ := hC
  have huC : u ∈ {z | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)} := by
    by_contra hu_not; linarith [hC_closed s₂ hmem u hu_not]
  obtain ⟨⟨m₁, hm₁⟩, _⟩ := hmem; obtain ⟨_, ⟨k₂, hk₂⟩⟩ := huC
  have hpow_pos : 0 < (M ^ (k₂ + m₁)) u s₂ := by
    rw [pow_add, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hk₂ hm₁) (Finset.single_le_sum (fun w _ ↦ mul_nonneg
      ((hM.pow k₂).nonneg u w) ((hM.pow m₁).nonneg w s₂)) (Finset.mem_univ y))
  have hmk_pos : 1 ≤ k₂ + m₁ := by
    by_contra h0; have heq0 : k₂ + m₁ = 0 := by omega
    rw [heq0, pow_zero, Matrix.one_apply_ne hu_ne] at hpow_pos; exact lt_irrefl 0 hpow_pos
  linarith [h_no (k₂ + m₁) hmk_pos u hu_ne]

/-- The uniformized DMP feasible transition kernel satisfies
`ProbabilityTheory.IsWeaklyAccessibleMDP`. -/
theorem isWeaklyAccessibleMDP_dmpUniformizedKernel {N : ℕ} (P : DMPParams N) :
    IsWeaklyAccessibleMDP
      (feasibleKernel (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies)
        (dmpUniformizedKernelRaw P)) := by
  let K := feasibleKernel (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies)
    (dmpUniformizedKernelRaw P)
  have hK : IsMDPTransitionKernel K := isMDPTransitionKernel_feasibleKernel
    (dmpActionFinset_nonempty P.copies) (isFeasibleMDPKernel_dmpUniformizedKernelRaw P)
  rw [isWeaklyAccessibleMDP_iff]; refine ⟨hK, ?_⟩
  by_cases hM : ∃ i₀ : Fin N, 0 < P.copies i₀
  · obtain ⟨i₀, hi₀⟩ := hM; set s₂ := allRepairingState P.copies
    refine ⟨{s₂}ᶜ, {s₂}, Set.compl_union_self {s₂}, disjoint_compl_left, ?_,
      fun s hs π hπ C hC ↦ Set.mem_singleton_iff.mp hs ▸
        notMem_closedCommClass_allRepairingState P hi₀ π hπ C hC⟩
    intro s _ s' hs'
    obtain ⟨μ, hreach⟩ := exists_policy_forall_reaches_of_ne_allRepairingState P hs'
    let d : DMPState P.copies → DMPActionVec P.copies := fun u ↦ dmpToActionVec (μ u)
    have hd_feas : IsFeasibleRule (dmpActionFinset (M := P.copies)) d :=
      fun u ↦ dmpToActionVec_mem_dmpActionFinset (μ u)
    have hMat : mdpPolicyTransitionMatrix K (deterministicPolicyMatrix d) = dmpUniformized P μ := by
      rw [mdpPolicyTransitionMatrix_feasibleKernel_deterministic _ _ _ hd_feas]
      ext u v; rw [Matrix.of_apply]
      exact dmpUniformizedKernelRaw_eq_dmpUniformized P μ (dmpClampAction_dmpToActionVec (μ u)) v
    obtain ⟨n, hn⟩ := (Kernel.reaches_def s s').mp (hreach s); rw [dmpKernel_pow_pos_iff] at hn
    have hStoch := isStochasticMatrix_dmpUniformized P μ
    refine ⟨deterministicPolicyMatrix d, isStochasticMatrix_deterministicPolicyMatrix d,
      n + 1, by omega, ?_⟩
    rw [hMat, pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hn (dmpUniformized_diag_pos P μ s'))
      (Finset.single_le_sum (fun u _ ↦ mul_nonneg ((hStoch.pow n).nonneg s u)
        (hStoch.nonneg u s')) (Finset.mem_univ s'))
  · push Not at hM
    have hall : ∀ s : DMPState P.copies, s = allHealthyState P.copies := fun s ↦ by
      funext i; have hi : P.copies i = 0 := Nat.eq_zero_of_le_zero (hM i); have hle := (s i).sum_le
      ext <;> simp only [allHealthyState_apply, CompState.allHealthy_repairing,
        CompState.allHealthy_damaged] <;> omega
    refine ⟨Set.univ, ∅, Set.union_empty _, Set.disjoint_empty _, ?_, fun _ hs ↦ hs.elim⟩
    intro s _ s' _; have hss' : s = s' := (hall s).trans (hall s').symm; subst hss'
    let d : DMPState P.copies → DMPActionVec P.copies := fun _ ↦ 0
    have hd_feas : IsFeasibleRule (dmpActionFinset (M := P.copies)) d :=
      fun _ ↦ mem_dmpActionFinset_iff.mpr fun _ ↦ by simp [d]
    refine ⟨deterministicPolicyMatrix d, isStochasticMatrix_deterministicPolicyMatrix d, 1,
      le_rfl, ?_⟩
    rw [pow_one, mdpPolicyTransitionMatrix_feasibleKernel_deterministic _ _ _ hd_feas,
      Matrix.of_apply]
    have hclamp : dmpClampAction s (d s) = zeroPolicy P.copies s := by ext i; simp [d]
    rw [dmpUniformizedKernelRaw_eq_dmpUniformized P (zeroPolicy P.copies) hclamp s]
    exact dmpUniformized_diag_pos P (zeroPolicy P.copies) s

/-- Existence of a state-independent constant-gain Bellman optimality solution `(g, h)` for any
action-dependent cost rate on the uniformized DMP. -/
theorem exists_constantGain_avgBellmanSol_dmp {N : ℕ} (P : DMPParams N)
    (cost : DMPState P.copies → DMPActionVec P.copies → ℝ) :
    ∃ (g : ℝ) (h : DMPState P.copies → ℝ),
      IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P) cost (dmpActionFinset (M := P.copies))
        (dmpActionFinset_nonempty P.copies) g h := by
  obtain ⟨g, h, hsol⟩ := (isWeaklyAccessibleMDP_dmpUniformizedKernel P).exists_isAvgBellmanSol
    (feasibleCost (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) cost)
  exact ⟨g, h, (isFeasibleAvgBellmanSol_iff_isAvgBellmanSol _ _ _ _ g h).mpr hsol⟩

/-- Any two constant-gain Bellman optimality solutions for the uniformized DMP share the exact same
optimal gain `g₁ = g₂`. -/
theorem eq_of_isFeasibleAvgBellmanSol_dmp {N : ℕ} (P : DMPParams N)
    (cost : DMPState P.copies → DMPActionVec P.copies → ℝ)
    {g₁ g₂ : ℝ} {h₁ h₂ : DMPState P.copies → ℝ}
    (hsol₁ : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g₁ h₁)
    (hsol₂ : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g₂ h₂) :
    g₁ = g₂ :=
  eq_of_isAvgBellmanSol (isMDPTransitionKernel_feasibleKernel (dmpActionFinset_nonempty P.copies)
      (isFeasibleMDPKernel_dmpUniformizedKernelRaw P))
    ((isFeasibleAvgBellmanSol_iff_isAvgBellmanSol _ _ _ _ g₁ h₁).mp hsol₁)
    ((isFeasibleAvgBellmanSol_iff_isAvgBellmanSol _ _ _ _ g₂ h₂).mp hsol₂)

private lemma mdpStrategyTransitionOp_feasibleKernel_eq {N : ℕ} (P : DMPParams N)
    {σ : ℕ → Matrix (DMPState P.copies) (DMPActionVec P.copies) ℝ}
    (hσ : ∀ t, IsFeasibleStochasticPolicy (dmpActionFinset (M := P.copies)) (σ t)) :
    ∀ (t : ℕ) (f : DMPState P.copies → ℝ),
      mdpStrategyTransitionOp (feasibleKernel (dmpActionFinset (M := P.copies))
        (dmpActionFinset_nonempty P.copies) (dmpUniformizedKernelRaw P)) σ t f =
        mdpStrategyTransitionOp (dmpUniformizedKernelRaw P) σ t f
  | 0, _ => rfl
  | t + 1, f => by
    simp only [mdpStrategyTransitionOp_succ]
    rw [mdpPolicyTransitionMatrix_feasibleKernel_eq _ _ _ (hσ t)]
    exact mdpStrategyTransitionOp_feasibleKernel_eq P hσ t _

/-- Every feasible Markov strategy has Cesàro `liminf` average cost at least `g` from every
initial state `s₀`. -/
theorem le_liminf_cesaro_feasible_dmp {N : ℕ} (P : DMPParams N)
    {cost : DMPState P.copies → DMPActionVec P.copies → ℝ} {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    {σ : ℕ → Matrix (DMPState P.copies) (DMPActionVec P.copies) ℝ}
    (hσ : ∀ t, IsFeasibleStochasticPolicy (dmpActionFinset (M := P.copies)) (σ t))
    (s₀ : DMPState P.copies) :
    g ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      mdpStrategyTransitionOp (dmpUniformizedKernelRaw P) σ t (mdpPolicyCost cost (σ t)) s₀)
      atTop := by
  have hK := isMDPTransitionKernel_feasibleKernel (dmpActionFinset_nonempty P.copies)
    (isFeasibleMDPKernel_dmpUniformizedKernelRaw P)
  have hlim := le_liminf_cesaro_mdpStrategy_of_isAvgBellmanSol hK
    ((isFeasibleAvgBellmanSol_iff_isAvgBellmanSol _ _ _ _ g h).mp hsol)
    (fun t ↦ (hσ t).isStochasticMatrix) s₀
  refine hlim.trans_eq (congrArg (Filter.liminf · atTop) (funext fun T ↦ congrArg _
    (Finset.sum_congr rfl fun t _ ↦ ?_)))
  rw [mdpPolicyCost_feasibleCost_eq _ _ _ (hσ t), mdpStrategyTransitionOp_feasibleKernel_eq P hσ t]

/-- The Bellman-greedy feasible rule attains Cesàro average cost converging to the constant gain
`g` from every initial state `s₀`. -/
theorem tendsto_cesaro_feasibleGreedy_dmp {N : ℕ} (P : DMPParams N)
    (cost : DMPState P.copies → DMPActionVec P.copies → ℝ) {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    (s₀ : DMPState P.copies) :
    let d := feasibleGreedyRule (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h
    IsFeasibleRule (dmpActionFinset (M := P.copies)) d ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        mdpStrategyTransitionOp (dmpUniformizedKernelRaw P) (fun _ ↦ deterministicPolicyMatrix d) t
          (mdpPolicyCost cost (deterministicPolicyMatrix d)) s₀) atTop (𝓝 g) := by
  intro d; have hd : IsFeasibleRule (dmpActionFinset (M := P.copies)) d :=
    isFeasibleRule_feasibleGreedyRule _ _ _ _ 1 h
  refine ⟨hd, ?_⟩
  have hK := isMDPTransitionKernel_feasibleKernel (dmpActionFinset_nonempty P.copies)
    (isFeasibleMDPKernel_dmpUniformizedKernelRaw P)
  have hsol' := (isFeasibleAvgBellmanSol_iff_isAvgBellmanSol _ _ _ _ g h).mp hsol
  refine (tendsto_cesaro_deterministic_of_isAvgBellmanSol hK hsol' (fun s ↦ by
    rw [← hsol' s, feasibleCost_of_mem _ _ _ (hd s)]
    simp_rw [feasibleKernel_of_mem _ _ _ (hd s)]
    have hgs := feasibleGreedyRule_spec (dmpUniformizedKernelRaw P) cost
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h s
    rw [feasibleBellmanOp_apply] at hgs; simp_rw [one_mul] at hgs
    exact hgs.trans (hsol s).symm) s₀).congr fun T ↦
    congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [mdpPolicyCost_feasibleCost_eq _ _ _ hd.isFeasibleStochasticPolicy,
    mdpStrategyTransitionOp_feasibleKernel_eq P (fun _ ↦ hd.isFeasibleStochasticPolicy) t]

/-- Existence of a constant-gain Bellman optimality solution for the `p`-DMP scalarized cost rate
`pCostRate P p`. -/
theorem exists_constantGain_avgBellmanSol_pDMP {N : ℕ} (P : DMPParams N) (p : ℝ) :
    ∃ (g : ℝ) (h : DMPState P.copies → ℝ),
      IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
        (fun s a ↦ pCostRate P p s (dmpClampAction s a))
        (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h :=
  exists_constantGain_avgBellmanSol_dmp P (fun s a ↦ pCostRate P p s (dmpClampAction s a))

/-! ### 4. Stationary Distribution Existence for Finite Stochastic Matrices -/

/-- Every finite row-stochastic matrix on a nonempty finite state space admits at least one
stationary probability distribution. -/
lemma exists_isStationaryMeasure_of_isStochasticMatrix {S : Type*} [Fintype S]
    [Nonempty S] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    ∃ w : S → ℝ, IsProbDist w ∧ IsStationaryMeasure M w := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  classical
  set κ := Matrix.rowStochastic.toKernel hM.toRowStochastic
  obtain ⟨z, hz⟩ := κ.exists_isRecurrent
  set C : Set S := κ.communicatingClass z
  have hC_closed : κ.IsClosedSet C := hz.isClosedSet_communicatingClass
  have hz_mem : z ∈ C := (Kernel.mem_communicatingClass_iff z z).mpr (Kernel.Communicates.refl z)
  have _ : Nonempty C := ⟨⟨z, hz_mem⟩⟩
  have hM_closed : ∀ a ∈ C, ∀ b ∉ C, M a b = 0 := fun a ha b hb ↦ by
    have hnull := (MeasureTheory.measure_null_iff_singleton (Set.to_countable Cᶜ)).mp
      (((Kernel.isClosedSet_def κ C).mp hC_closed) a ha) b hb
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hM] at hnull
    exact hnull
  let MC : Matrix C C ℝ := Matrix.of fun x y ↦ M x.1 y.1
  have hMC_stoch : IsStochasticMatrix MC := by
    refine ⟨fun x y ↦ hM.nonneg x.1 y.1, fun x ↦ ?_⟩
    have hsplit : (∑ b : S, M x.1 b) =
        (∑ b ∈ Finset.univ.filter (· ∈ C), M x.1 b) +
          (∑ b ∈ Finset.univ.filter (· ∉ C), M x.1 b) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C) (fun b ↦ M x.1 b)).symm
    have hzero : (∑ b ∈ Finset.univ.filter (· ∉ C), M x.1 b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ hM_closed x.1 x.2 b (Finset.mem_filter.mp hb).2
    have hsub : (∑ y : C, MC x y) = ∑ b ∈ Finset.univ.filter (· ∈ C), M x.1 b := by
      refine (Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ y.1, y.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl)
    rw [hsub, ← add_zero (∑ b ∈ Finset.univ.filter (· ∈ C), M x.1 b), ← hzero, ← hsplit,
      hM.row_sum x.1]
  have hpow_closed : ∀ (n : ℕ) {a b : S}, a ∈ C → b ∉ C → (M ^ n) a b = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro a b ha hb
      have hne : a ≠ b := fun heq ↦ hb (heq ▸ ha)
      simp [hne]
    | succ n ih =>
      intro a b ha hb
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ C
      · rw [hM_closed k hk b hb, mul_zero]
      · rw [ih ha hk, zero_mul]
  have hMC_pow : ∀ (n : ℕ) (x y : C), (M ^ n) x.1 y.1 = (MC ^ n) x y := fun n ↦ by
    induction n with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hsplit : (∑ k : S, (M ^ n) x.1 k * M k y.1) =
          (∑ k ∈ Finset.univ.filter (· ∈ C), (M ^ n) x.1 k * M k y.1) +
            (∑ k ∈ Finset.univ.filter (· ∉ C), (M ^ n) x.1 k * M k y.1) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)
          (fun k ↦ (M ^ n) x.1 k * M k y.1)).symm
      have hzero : (∑ k ∈ Finset.univ.filter (· ∉ C), (M ^ n) x.1 k * M k y.1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hpow_closed n x.2 (Finset.mem_filter.mp hk).2, zero_mul]
      rw [hsplit, hzero, add_zero]
      symm
      exact Finset.sum_bij (fun k _ ↦ k.1)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        fun k _ ↦ by dsimp only [MC]; rw [Matrix.of_apply, ih x k]
  have hUC : MC.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hMC_stoch]
    refine ⟨⟨z, hz_mem⟩, fun x ↦ ?_⟩
    have hcomm : κ.Communicates z x.1 := (Kernel.mem_communicatingClass_iff z x.1).mp x.2
    have hreach : κ.Reaches x.1 z := (Kernel.communicates_def z x.1).mp hcomm |>.2
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x.1 z).mp hreach
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply hM] at hn
    exact ⟨n, (hMC_pow n x ⟨z, hz_mem⟩) ▸ hn⟩
  let wC := hUC.stationary
  let w : S → ℝ := fun s ↦ if hs : s ∈ C then wC ⟨s, hs⟩ else 0
  have hw_mem : ∀ {s : S} (hs : s ∈ C), w s = wC ⟨s, hs⟩ := fun hs ↦ dite_eq_left hs
  have hw_not : ∀ {s : S}, s ∉ C → w s = 0 := fun hs ↦ dite_eq_right hs
  refine ⟨w, isProbDist_iff.mpr ⟨fun s ↦ ?_, ?_⟩, ?_⟩
  · by_cases hs : s ∈ C
    · rw [hw_mem hs]; exact hUC.isProbDist_stationary.nonneg _
    · rw [hw_not hs]
  · have hsplit : (∑ s : S, w s) =
        (∑ s ∈ Finset.univ.filter (· ∈ C), w s) +
          (∑ s ∈ Finset.univ.filter (· ∉ C), w s) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C) w).symm
    have hzero : (∑ s ∈ Finset.univ.filter (· ∉ C), w s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ hw_not (Finset.mem_filter.mp hs).2
    have hsub : (∑ s : C, wC s) = ∑ s ∈ Finset.univ.filter (· ∈ C), w s :=
      Finset.sum_bij (fun s _ ↦ s.1)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, s.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
        fun s _ ↦ (hw_mem s.2).symm
    rw [hsplit, hzero, add_zero, ← hsub]
    exact hUC.isProbDist_stationary.sum_eq_one
  · rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext t
    simp only [Matrix.vecMul, dotProduct]
    have hsplit : (∑ s : S, w s * M s t) =
        (∑ s ∈ Finset.univ.filter (· ∈ C), w s * M s t) +
          (∑ s ∈ Finset.univ.filter (· ∉ C), w s * M s t) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C) (fun s ↦ w s * M s t)).symm
    have hzero : (∑ s ∈ Finset.univ.filter (· ∉ C), w s * M s t) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [hw_not (Finset.mem_filter.mp hs).2, zero_mul]
    rw [hsplit, hzero, add_zero]
    by_cases ht : t ∈ C
    · have hsub : (∑ s : C, wC s * MC s ⟨t, ht⟩) =
          ∑ s ∈ Finset.univ.filter (· ∈ C), w s * M s t :=
        Finset.sum_bij (fun s _ ↦ s.1)
          (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, s.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
          fun s _ ↦ by
            have hws := hw_mem s.2
            dsimp only [MC]
            rw [Matrix.of_apply, hws]
      rw [← hsub]
      have hstat := congrFun hUC.isStationaryMeasure_stationary ⟨t, ht⟩
      simp only [Matrix.vecMul, dotProduct] at hstat
      rw [hstat, hw_mem ht]
    · have hzeroC : (∑ s ∈ Finset.univ.filter (· ∈ C), w s * M s t) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [hM_closed s (Finset.mem_filter.mp hs).2 t ht, mul_zero]
      rw [hzeroC, hw_not ht]

/-! ### 5. Weakly Accessible CTMDP – Uniformized Bellman – `p-DMP` LP Optimality Bridge -/

private lemma sum_dmpUniformized_mul_eq {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (h : DMPState P.copies → ℝ) (s : DMPState P.copies) :
    ∑ s' : DMPState P.copies, dmpUniformized P μ s s' * h s' =
      h s + (dmpGenerator P μ *ᵥ ((dmpUniformizationRate P)⁻¹ • h)) s := by
  have hm := congrFun (congrArg (· *ᵥ h) (dmpUniformized_def P μ)) s
  rw [Matrix.uniformizedChain_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_smul] at hm
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply] using hm

private lemma le_pCostRate_add_dmpRate_of_isFeasibleAvgBellmanSol {N : ℕ} (P : DMPParams N)
    (p : ℝ) {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    (s : DMPState P.copies) (a : FeasibleAction s) :
    g ≤ pCostRate P p s a +
      (fun s' ↦ dmpRate P s a s') ⬝ᵥ ((dmpUniformizationRate P)⁻¹ • h) := by
  have hle := hsol.le_action (dmpToActionVec_mem_dmpActionFinset a)
  rw [dmpClampAction_dmpToActionVec] at hle
  let μa : DSPolicy P.copies := fun u ↦ dmpClampAction u (dmpToActionVec a)
  have hμa_s : μa s = a := dmpClampAction_dmpToActionVec a
  have hker : (∑ s' : DMPState P.copies, dmpUniformizedKernelRaw P s (dmpToActionVec a) s' * h s') =
      h s + (fun s' ↦ dmpRate P s a s') ⬝ᵥ ((dmpUniformizationRate P)⁻¹ • h) := by
    simp_rw [dmpUniformizedKernelRaw_eq_dmpUniformized P μa rfl]
    rw [sum_dmpUniformized_mul_eq P μa h s]
    congr 1
    simp only [Matrix.mulVec, dotProduct, dmpGenerator_apply, hμa_s]
  linarith

/-- Weak duality / LP lower bound: for any constant-gain Bellman solution `(g, h)` of `p`-DMP
and every feasible state-action frequency `π`, `g ≤ pdmpObj P p π`. -/
theorem le_pdmpObj_of_isFeasibleAvgBellmanSol {N : ℕ} (P : DMPParams N) (p : ℝ) {g : ℝ}
    {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    {π : StateActionFreq P} (hπ : IsDMPFeasible P π) :
    g ≤ pdmpObj P p π := by
  have hsum_le :
      (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, g * π s a) ≤
        ∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
          (pCostRate P p s a +
            (fun s' ↦ dmpRate P s a s') ⬝ᵥ ((dmpUniformizationRate P)⁻¹ • h)) * π s a :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
      (le_pCostRate_add_dmpRate_of_isFeasibleAvgBellmanSol P p hsol s a) (hπ.nonneg s a)
  have hlhs : (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, g * π s a) = g := by
    simp_rw [← Finset.mul_sum, hπ.sum_eq_one, mul_one]
  have hrhs :
      (∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
        (pCostRate P p s a +
          (fun s' ↦ dmpRate P s a s') ⬝ᵥ ((dmpUniformizationRate P)⁻¹ • h)) * π s a) =
        pdmpObj P p π := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← pdmpObj_def]
    have hzero : (∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
        ((fun s' ↦ dmpRate P s a s') ⬝ᵥ ((dmpUniformizationRate P)⁻¹ • h)) * π s a) = 0 := by
      simp_rw [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hfac : (∑ s : DMPState P.copies, ∑ a : FeasibleAction s,
          dmpRate P s a s' * ((dmpUniformizationRate P)⁻¹ * h s') * π s a) =
          ((dmpUniformizationRate P)⁻¹ * h s') *
            (∑ s : DMPState P.copies, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hfac, hπ.balance s', mul_zero]
    rw [hzero, add_zero]
  linarith

/-- Every deterministic stationary policy `μ` has continuous-time finite-horizon `liminf` average
`p`-DMP cost at least the Bellman gain `g` from every initial state `s₀`. -/
theorem le_liminf_ctmcHorizonCost_of_isFeasibleAvgBellmanSol {N : ℕ} (P : DMPParams N) (p : ℝ)
    {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    (μ : DSPolicy P.copies) (s₀ : DMPState P.copies) :
    g ≤ Filter.liminf (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P μ)
      (fun s ↦ pCostRate P p s (μ s)) T s₀) atTop := by
  refine le_liminf_ctmcHorizonCost_div_of_superPoisson (isMarkovGenerator_dmpGenerator P μ)
    (fun s ↦ pCostRate P p s (μ s)) (h := (dmpUniformizationRate P)⁻¹ • h) (fun u ↦ ?_) s₀
  simpa only [Matrix.mulVec, dotProduct, dmpGenerator_apply] using
    le_pCostRate_add_dmpRate_of_isFeasibleAvgBellmanSol P p hsol u (μ u)

/-- Bellman-greedy deterministic stationary policy extracted from a relative value function `h`
for `p`-DMP. -/
noncomputable def greedyDSPolicy {N : ℕ} (P : DMPParams N) (p : ℝ)
    (h : DMPState P.copies → ℝ) : DSPolicy P.copies :=
  fun s ↦ dmpClampAction s (feasibleGreedyRule (dmpUniformizedKernelRaw P)
    (fun u a ↦ pCostRate P p u (dmpClampAction u a))
    (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h s)

/-- Definitional equality for `greedyDSPolicy`. -/
lemma greedyDSPolicy_def {N : ℕ} (P : DMPParams N) (p : ℝ) (h : DMPState P.copies → ℝ) :
    greedyDSPolicy P p h = fun s ↦ dmpClampAction s (feasibleGreedyRule
      (dmpUniformizedKernelRaw P) (fun u a ↦ pCostRate P p u (dmpClampAction u a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h s) := by rfl

/-- Pointwise evaluation of `greedyDSPolicy`. -/
@[simp] lemma greedyDSPolicy_apply {N : ℕ} (P : DMPParams N) (p : ℝ) (h : DMPState P.copies → ℝ)
    (s : DMPState P.copies) :
    greedyDSPolicy P p h s = dmpClampAction s (feasibleGreedyRule
      (dmpUniformizedKernelRaw P) (fun u a ↦ pCostRate P p u (dmpClampAction u a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h s) := by rfl

private lemma greedyDSPolicy_poisson {N : ℕ} (P : DMPParams N) (p : ℝ) {g : ℝ}
    {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    (u : DMPState P.copies) :
    pCostRate P p u (greedyDSPolicy P p h u) +
      (dmpGenerator P (greedyDSPolicy P p h) *ᵥ ((dmpUniformizationRate P)⁻¹ • h)) u = g := by
  let d := feasibleGreedyRule (dmpUniformizedKernelRaw P)
    (fun s a ↦ pCostRate P p s (dmpClampAction s a))
    (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h
  have hgs := feasibleGreedyRule_spec (dmpUniformizedKernelRaw P)
    (fun s a ↦ pCostRate P p s (dmpClampAction s a))
    (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) 1 h u
  rw [feasibleBellmanOp_apply] at hgs
  simp_rw [one_mul] at hgs
  have heq : pCostRate P p u (dmpClampAction u (d u)) +
      ∑ s' : DMPState P.copies, dmpUniformizedKernelRaw P u (d u) s' * h s' = g + h u :=
    hgs.trans (hsol u).symm
  have hclamp : dmpClampAction u (d u) = greedyDSPolicy P p h u := rfl
  have hker : (∑ s' : DMPState P.copies, dmpUniformizedKernelRaw P u (d u) s' * h s') =
      h u + (dmpGenerator P (greedyDSPolicy P p h) *ᵥ ((dmpUniformizationRate P)⁻¹ • h)) u := by
    simp_rw [dmpUniformizedKernelRaw_eq_dmpUniformized P (greedyDSPolicy P p h) hclamp]
    exact sum_dmpUniformized_mul_eq P (greedyDSPolicy P p h) h u
  rw [hclamp, hker] at heq
  linarith

/-- For **every** initial state `s₀`, the continuous-time finite-horizon average `p`-DMP cost of
`greedyDSPolicy P p h` converges to `g`. -/
theorem tendsto_ctmcHorizonCost_greedy_of_isFeasibleAvgBellmanSol {N : ℕ} (P : DMPParams N)
    (p : ℝ) {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h)
    (s₀ : DMPState P.copies) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (greedyDSPolicy P p h))
      (fun s ↦ pCostRate P p s (greedyDSPolicy P p h s)) T s₀) atTop (𝓝 g) :=
  tendsto_ctmcHorizonCost_div_of_poisson (isMarkovGenerator_dmpGenerator P (greedyDSPolicy P p h))
    (fun s ↦ pCostRate P p s (greedyDSPolicy P p h s)) (greedyDSPolicy_poisson P p hsol) s₀

/-- **CTMDP–Bellman–LP Optimality Bridge**: from any constant-gain Bellman solution `(g, h)` of
`p`-DMP, the greedy deterministic stationary policy `μStar = greedyDSPolicy P p h` and a
stationary probability distribution `w` of its uniformized chain induce a global-balance CTMC
solution and an LP-optimal `p`-DMP frequency with value `g`, achieving continuous-time average
cost `g` from every initial state `s₀`, and Pareto-efficient for `BO-DMP` when `0 < p`. -/
theorem exists_dsPolicy_eq_avgBellmanGain_and_pdmpOpt {N : ℕ} (P : DMPParams N) (p : ℝ)
    {g : ℝ} {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h) :
    ∃ (μStar : DSPolicy P.copies) (w : DMPState P.copies → ℝ),
      IsCTMCGlobalBalance (dmpGenerator P μStar) w ∧
      IsDMPFeasible P (policyStateActionFreq μStar w) ∧
      pdmpObj P p (policyStateActionFreq μStar w) = g ∧
      IsMinOn (pdmpObj P p) {π | IsDMPFeasible P π} (policyStateActionFreq μStar w) ∧
      (∀ s₀ : DMPState P.copies,
        Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P μStar)
          (fun s ↦ pCostRate P p s (μStar s)) T s₀) atTop (𝓝 g)) ∧
      (0 < p → Multiobjective.IsEfficient {π | IsDMPFeasible P π} (bodmpBiObj P)
        (policyStateActionFreq μStar w)) := by
  let μStar : DSPolicy P.copies := greedyDSPolicy P p h
  have _ : Nonempty (DMPState P.copies) := ⟨allHealthyState P.copies⟩
  obtain ⟨w, hw_prob, hw_stat⟩ :=
    exists_isStationaryMeasure_of_isStochasticMatrix (isStochasticMatrix_dmpUniformized P μStar)
  have hbal : IsCTMCGlobalBalance (dmpGenerator P μStar) w := by
    have hdtmc : IsDTMCStationary
        (uniformizedMatrix (dmpGenerator P μStar) (dmpUniformizationRate P)) w := by
      rw [isDTMCStationary_iff, isProbWeight_iff]
      refine ⟨⟨hw_prob.nonneg, hw_prob.sum_eq_one⟩, fun t ↦ ?_⟩
      simp_rw [← (isMarkovGenerator_dmpGenerator P μStar).uniformizedChain_eq_uniformizedMatrix
        (dmpUniformizationRate P), ← dmpUniformized_def]
      have ht := congrFun (isStationaryMeasure_iff _ w |>.mp hw_stat) t
      simpa only [Matrix.vecMul, dotProduct] using ht
    exact (isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance (dmpGenerator P μStar)
      (dmpUniformizationRate_pos P).ne' w).mp hdtmc
  have hfeas : IsDMPFeasible P (policyStateActionFreq μStar w) :=
    (isCTMCGlobalBalance_dmpGenerator_iff P μStar w).mp hbal
  have hobj : pdmpObj P p (policyStateActionFreq μStar w) = g := by
    have hpdmp : pdmpObj P p (policyStateActionFreq μStar w) =
        ∑ s : DMPState P.copies, w s * pCostRate P p s (μStar s) := by
      rw [pdmpObj_eq, bodmpOpObj_policyStateActionFreq, bodmpFailObj_policyStateActionFreq,
        stationaryAverageCost_def, stationaryAverageCost_def, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pCostRate_def]; ring
    have hsum_g : (∑ u : DMPState P.copies, w u * (pCostRate P p u (μStar u) +
        (dmpGenerator P μStar *ᵥ ((dmpUniformizationRate P)⁻¹ • h)) u)) = g := by
      dsimp only [μStar]
      simp_rw [greedyDSPolicy_poisson P p hsol, ← Finset.sum_mul, hw_prob.sum_eq_one, one_mul]
    have hsum_zero : (∑ u : DMPState P.copies,
        w u * (dmpGenerator P μStar *ᵥ ((dmpUniformizationRate P)⁻¹ • h)) u) = 0 := by
      simp_rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hfac : (∑ u : DMPState P.copies,
          w u * (dmpGenerator P μStar u v * ((dmpUniformizationRate P)⁻¹ * h v))) =
          (∑ u : DMPState P.copies, ∑ a : FeasibleAction u,
            dmpRate P u a v * policyStateActionFreq μStar w u a) *
            ((dmpUniformizationRate P)⁻¹ * h v) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [policyStateActionFreq_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, dmpGenerator_apply]
        ring
      rw [hfac, hfeas.balance v, zero_mul]
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_g
    linarith
  have hmin : IsMinOn (pdmpObj P p) {π | IsDMPFeasible P π} (policyStateActionFreq μStar w) := by
    rw [isMinOn_iff]
    intro π hπ
    rw [hobj]
    exact le_pdmpObj_of_isFeasibleAvgBellmanSol P p hsol hπ
  refine ⟨μStar, w, hbal, hfeas, hobj, hmin,
    tendsto_ctmcHorizonCost_greedy_of_isFeasibleAvgBellmanSol P p hsol,
    fun hp ↦ pdmp_optimal_isEfficient P hp hfeas hmin⟩

/-- Every constant-gain Bellman solution value `g` for `p`-DMP equals the optimal `p`-DMP LP
objective `pdmpObj P p (pdmpOptFreq P p)`. -/
theorem avgBellmanGain_eq_pdmpOpt {N : ℕ} (P : DMPParams N) (p : ℝ) {g : ℝ}
    {h : DMPState P.copies → ℝ}
    (hsol : IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
      (fun s a ↦ pCostRate P p s (dmpClampAction s a))
      (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h) :
    g = pdmpObj P p (pdmpOptFreq P p) := by
  obtain ⟨μStar, w, _, hfeas, hobj, _, _, _⟩ :=
    exists_dsPolicy_eq_avgBellmanGain_and_pdmpOpt P p hsol
  exact le_antisymm (le_pdmpObj_of_isFeasibleAvgBellmanSol P p hsol (pdmpOptFreq_spec P p).1)
    (hobj ▸ (pdmpOptFreq_spec P p).2 hfeas)

/-! ### 6. Concrete Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on an `N = 2` non-degenerate configuration (`copies = (1, 1)`,
`usageCost = (1 / 4, 1 / 2)`, `repairCost = (1 / 4, 1 / 4)`, `failRate = (1, 1)`,
`repairRate = (1, 1)`, `p = 1`) exhibiting weak accessibility, continuous-time horizon
convergence under `fullyActivePolicy`, existence of a constant-gain Bellman solution for `1`-DMP,
and attainment of the optimal `1`-DMP LP objective and `BO-DMP` Pareto efficiency by a greedy
deterministic stationary policy. -/
theorem witness_ctmc_and_bellman :
    let P : DMPParams 2 :=
      { copies := ![1, 1]
        failRate := ![1, 1]
        repairRate := ![1, 1]
        usageCost := ![1 / 4, 1 / 2]
        repairCost := ![1 / 4, 1 / 4]
        failRate_pos := fun i ↦ by fin_cases i <;> norm_num
        repairRate_pos := fun i ↦ by fin_cases i <;> norm_num }
    let s₀ : DMPState P.copies := allHealthyState P.copies
    0 < P.copies 0 ∧ P.usageCost 0 < P.usageCost 1 ∧
      IsWeaklyAccessibleMDP
        (feasibleKernel (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies)
          (dmpUniformizedKernelRaw P)) ∧
      Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (fullyActivePolicy P.copies))
        (fun u ↦ opCostRate P u (fullyActivePolicy P.copies u)) T s₀) atTop
        (𝓝 (bodopOpObjInt P P.copies)) ∧
      Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P (fullyActivePolicy P.copies))
        (fun u ↦ failCostRate P u (fullyActivePolicy P.copies u)) T s₀) atTop
        (𝓝 (bodopFailObjInt P P.copies)) ∧
      ∃ (g : ℝ) (h : DMPState P.copies → ℝ),
        IsFeasibleAvgBellmanSol (dmpUniformizedKernelRaw P)
          (fun s a ↦ pCostRate P 1 s (dmpClampAction s a))
          (dmpActionFinset (M := P.copies)) (dmpActionFinset_nonempty P.copies) g h ∧
        ∃ (μStar : DSPolicy P.copies) (w : DMPState P.copies → ℝ),
          IsCTMCGlobalBalance (dmpGenerator P μStar) w ∧
          IsDMPFeasible P (policyStateActionFreq μStar w) ∧
          pdmpObj P 1 (policyStateActionFreq μStar w) = g ∧
          IsMinOn (pdmpObj P 1) {π | IsDMPFeasible P π} (policyStateActionFreq μStar w) ∧
          (∀ s : DMPState P.copies,
            Tendsto (fun T : ℝ ↦ T⁻¹ * ctmcHorizonCost (dmpGenerator P μStar)
              (fun u ↦ pCostRate P 1 u (μStar u)) T s) atTop (𝓝 g)) ∧
          Multiobjective.IsEfficient {π | IsDMPFeasible P π} (bodmpBiObj P)
            (policyStateActionFreq μStar w) := by
  intro P s₀
  have hmono : Monotone P.usageCost := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [P]; norm_num
  refine ⟨by decide, by norm_num [P], isWeaklyAccessibleMDP_dmpUniformizedKernel P,
    tendsto_ctmcHorizonCost_fullyActive_op P hmono s₀,
    tendsto_ctmcHorizonCost_fullyActive_fail P s₀, ?_⟩
  obtain ⟨g, h, hsol⟩ := exists_constantGain_avgBellmanSol_pDMP P 1
  obtain ⟨μStar, w, hbal, hfeas, hobj, hmin, hlim, heff⟩ :=
    exists_dsPolicy_eq_avgBellmanGain_and_pdmpOpt P 1 hsol
  exact ⟨g, h, hsol, μStar, w, hbal, hfeas, hobj, hmin, hlim, heff zero_lt_one⟩

end Papers.arxiv_2504_12944
