module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Kosut, Daniel A. Lidar, Herschel
   Rabitz, "A Fundamental Bound for Robust Quantum Gate Control", arXiv:2507.01215 (v2),
   https://arxiv.org/abs/2507.01215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01215.AveragingBound
public import Papers.arxiv_2507_01215.FidelityDistance
public import Papers.arxiv_2507_01215.RobustOptimization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Robust Performance Limit Fidelity Lower Bound, Inversions, and Bath Perturbations

Universal robust quantum gate performance limit (interaction-picture and open bipartite system-bath
forms), operator/Frobenius error-to-fidelity inversions, the physical radian threshold
`2 √(ln(1 + √2)) ≈ 1.8776`, cumulative-bound inversions and rank-scaling ordering reversal, ideal
minimum time-bandwidth uncertainty, Duhamel bath perturbation bounds, and an 8-dimensional
two-qubit-bath gate realization under standard Lean axioms.

## Source correspondence & formalization notes

Corresponds to `arXiv:2507.01215v2` (`final.tex`): Section 4
(`\label{sec:main}`: `\label{eq:wcopt}`, Theorem 1 `\label{avgThm}`), Section 5
(`\label{sec:interp}`:
`\label{eq:avgThm TOmunc}`), and
Appendix B (`\label{sec:avgThm}`: `\label{eq:Ebndtwo}`, `\label{eq:expc bnd}`–`\label{eq:TOmeff
uppbnd-F}`, L2756–2758). No
discrepancies originate in this module (see `Papers/arxiv_2507_01215/README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealPerf {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Direct worst-case error objective and distance-to-fidelity inversions -/
section DirectErrorOptimization
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Worst-case final-time interaction-picture operator-norm error over an uncertainty set. -/
def worstCaseInteractionError (H_unc_set : Set (ℝ → Matrix n n ℂ))
    (U_final : (ℝ → Matrix n n ℂ) → Matrix n n ℂ) : ℝ :=
  sSup ((fun H_tilde ↦ ‖U_final H_tilde - 1‖) '' H_unc_set)
theorem worstCaseInteractionError_def (H_unc_set : Set (ℝ → Matrix n n ℂ))
    (U_final : (ℝ → Matrix n n ℂ) → Matrix n n ℂ) :
    worstCaseInteractionError H_unc_set U_final =
      sSup ((fun H_tilde ↦ ‖U_final H_tilde - 1‖) '' H_unc_set) := by rfl
/-- Operator-norm error-to-fidelity inversion for a unitary `U` and `F_w ∈ [0, 1]`. -/
theorem lower_bound_of_opNorm_sub_one_le [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {F_w : ℝ} (hFw : F_w ∈ Icc 0 1)
    (herr : ‖U - 1‖ ≤ Real.sqrt (2 * (1 - F_w))) :
    F_w ≤ wcFidelityLowerBound U ∧ wcFidelityLowerBound U ≤ worstCaseFidelity U ∧
      ∀ ψ : sphere (0 : EuclideanSpace ℂ n) 1, F_w ≤ gateStateFidelity U ψ := by
  have hsq : ‖U - 1‖ ^ 2 ≤ 2 * (1 - F_w) :=
    Real.sq_sqrt (by linarith [hFw.2] : 0 ≤ 2 * (1 - F_w)) ▸
      pow_le_pow_left₀ (norm_nonneg (U - 1)) herr 2
  have hflb : F_w ≤ wcFidelityLowerBound U := wcFidelityLowerBound_def U ▸
    (show F_w ≤ 1 - ‖U - 1‖ ^ 2 / 2 by linarith).trans (le_max_left _ _)
  exact ⟨hflb, (wcFidelityLowerBound_le_worstCaseFidelity hU).1,
    fun ψ ↦ hflb.trans (wcFidelityLowerBound_le_gateStateFidelity hU ψ)⟩
/-- Uniform worst-case fidelity guarantee when `worstCaseInteractionError ≤ √(2 (1 - F_w))`. -/
theorem lower_bound_of_worstCaseInteractionError_le [Nonempty n]
    {H_unc_set : Set (ℝ → Matrix n n ℂ)} {U_final : (ℝ → Matrix n n ℂ) → Matrix n n ℂ}
    (hbdd : BddAbove ((fun H_tilde ↦ ‖U_final H_tilde - 1‖) '' H_unc_set)) {F_w : ℝ}
    (hFw : F_w ∈ Icc 0 1)
    (herr : worstCaseInteractionError H_unc_set U_final ≤ Real.sqrt (2 * (1 - F_w)))
    {H_tilde : ℝ → Matrix n n ℂ} (hmem : H_tilde ∈ H_unc_set)
    (hU : U_final H_tilde ∈ Matrix.unitaryGroup n ℂ) :
    F_w ≤ wcFidelityLowerBound (U_final H_tilde) ∧
      wcFidelityLowerBound (U_final H_tilde) ≤ worstCaseFidelity (U_final H_tilde) := by
  have h := lower_bound_of_opNorm_sub_one_le hU hFw
    ((le_csSup hbdd ⟨H_tilde, hmem, rfl⟩).trans (worstCaseInteractionError_def H_unc_set U_final ▸
      herr))
  exact ⟨h.1, h.2.1⟩
/-- Frobenius-norm error-to-fidelity inversion for a unitary `U` and `F_a ∈ [0, 1]`. -/
theorem lower_bound_of_frobeniusNorm_sub_one_le [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {F_a : ℝ} (hFa : F_a ∈ Icc 0 1)
    (herr : frobeniusNorm (U - 1) ≤ Real.sqrt (2 * (Fintype.card n : ℝ) * (1 - F_a))) :
    F_a ≤ avgFidelityLowerBound U ∧ avgFidelityLowerBound U ≤ averageFidelity U := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : frobeniusNorm (U - 1) ^ 2 ≤ 2 * (Fintype.card n : ℝ) * (1 - F_a) := by
    have hp := pow_le_pow_left₀ (frobeniusNorm_nonneg (U - 1)) herr 2
    rwa [Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hFa.2))] at hp
  have hdiv : frobeniusNorm (U - 1) ^ 2 / (2 * (Fintype.card n : ℝ)) ≤ 1 - F_a :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨?_, (avgFidelityLowerBound_le_averageFidelity hU).2.1⟩
  rw [avgFidelityLowerBound_def]; exact (by linarith : F_a ≤ 1 - _).trans (le_max_left _ _)
end DirectErrorOptimization

/-! ### 2. Universal robust performance limit fidelity lower bound -/
section RobustPerformanceLimit
private theorem isBoundedBilinearMap_kronecker_perf {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m m ℂ × Matrix n n ℂ ↦ p.1 ⊗ₖ p.2) :=
  { add_left := Matrix.add_kronecker, smul_left := Matrix.smul_kronecker
    add_right := Matrix.kronecker_add, smul_right := Matrix.kronecker_smul
    bound := ⟨1, zero_lt_one, fun A B ↦ by simpa only [one_mul] using l2_opNorm_kronecker_le A B⟩ }
private theorem continuousOn_conj_mul_perf {m : Type*} [Fintype m]
    {U M : ℝ → Matrix m m ℂ} {s : Set ℝ} (hU : ContinuousOn U s) (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ (U t)ᴴ * M t * U t) s := by
  classical
  exact (((show (fun t ↦ (U t)ᴴ) = conjTransposeCLM m ∘ U from
    funext fun t ↦ (conjTransposeCLM_apply (U t)).symm) ▸
    (conjTransposeCLM m).continuous.comp_continuousOn hU).mul hM).mul hU
private theorem continuousOn_interactionUncertaintyHam {nS nB α : Type*} [Fintype nS]
    [Fintype nB] [DecidableEq nB] [Fintype α] {U_S H_Scoh : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) {s : Set ℝ}
    (hUS : ContinuousOn U_S s) (hHcoh : ContinuousOn H_Scoh s) (hUB : ContinuousOn U_B s) :
    ContinuousOn (interactionUncertaintyHam U_S H_Scoh U_B S B) s := by
  classical
  have hcoh := funext (interactionCoherentHam_apply U_S H_Scoh) ▸
    continuousOn_conj_mul_perf hUS hHcoh
  have hterm : ∀ a : α, ContinuousOn
      (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t) s := fun a ↦
    isBoundedBilinearMap_kronecker_perf.continuous.comp_continuousOn
      ((funext (interactionSysOp_apply U_S (S a)) ▸
          continuousOn_conj_mul_perf hUS continuousOn_const).prodMk
        (funext (interactionBathOp_apply U_B (B a)) ▸
          continuousOn_conj_mul_perf hUB continuousOn_const))
  rw [funext (interactionUncertaintyHam_apply U_S H_Scoh U_B S B),
    funext (interactionCouplingHam_apply U_S U_B S B)]
  exact (isBoundedBilinearMap_kronecker_perf.continuous.comp_continuousOn
    (hcoh.prodMk continuousOn_const)).add (continuousOn_finsetSum Finset.univ fun a _ ↦ hterm a)
/-- General interaction-picture robust performance limit lower-bounding pure-state, worst-case,
and Haar-averaged gate fidelities of `U_tilde T`. -/
theorem robust_performance_limit_interaction {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {T Om_unc Om_avg Om_dev : ℝ} {H_tilde U_tilde : ℝ → Matrix n n ℂ}
    (hT : 0 < T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) :
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      wcFidelityLowerBound (U_tilde T) ∧
    (∀ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        gateStateFidelity (U_tilde T) ψ) ∧
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      worstCaseFidelity (U_tilde T) ∧
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      averageFidelity (U_tilde T) := by
  have hUT := hU.mem_unitaryGroup hH_herm T ⟨hT.le, le_rfl⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_interactionUnitary_sub_one_le_exp_sub_one hT
    hH_cont hH_herm hU hOm_unc hOm_avg hOm_dev).2 2
  have hflb : performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      wcFidelityLowerBound (U_tilde T) := by
    rw [performanceLimitBound_def, wcFidelityLowerBound_def]; exact max_le_max_right 0 (by linarith)
  have hwc := hflb.trans (wcFidelityLowerBound_le_worstCaseFidelity hUT).1
  exact ⟨hflb, fun ψ ↦ hflb.trans (wcFidelityLowerBound_le_gateStateFidelity hUT ψ), hwc,
    hwc.trans (norm_trace_div_card_le_averageFidelity (U_tilde T)).2⟩
/-- Universal robust performance limit fidelity lower bound for an open bipartite system-bath
quantum gate at unit nominal gate fidelity `nominalFidelity W_S (U_S T) = 1`. -/
theorem robust_performance_limit_fidelity_lower_bound
    {nS nB α : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS] [DecidableEq nB] [Fintype α]
    [Nonempty nS] [Nonempty nB] {T Om_unc Om_avg Om_dev : ℝ}
    {H_S H_Scoh U_S : ℝ → Matrix nS nS ℂ} {H_B : Matrix nB nB ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    {S : α → Matrix nS nS ℂ} {B : α → Matrix nB nB ℂ}
    {U : ℝ → Matrix (nS × nB) (nS × nB) ℂ} {W_S : Matrix nS nS ℂ} (hT : 0 < T)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hHcoh_cont : ContinuousOn H_Scoh (Icc 0 T)) (hHcoh : ∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian)
    (hS : ∀ a, (S a).IsHermitian) (hB : ∀ a, (B a).IsHermitian)
    (hU : IsSchrodingerPropagator
      (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U T)
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hnom : nominalFidelity W_S (U_S T) = 1)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_Scoh t‖ + ∑ a, ‖S a‖ * ‖B a‖ ≤ Om_unc)
    (hOm_avg : ‖timeAvg T (interactionCoherentHam U_S H_Scoh)‖ +
      ∑ a, ‖timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t)‖ ≤
        Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖interactionUncertaintyHam U_S H_Scoh U_B S B t -
      timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B)‖ ≤ Om_dev) :
    (∀ ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1,
      performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
        bipartiteStateFidelity W_S (U_B T) (U T) ψ_in) ∧
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      worstCaseFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) ∧
    performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ≤
      averageFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) ∧
    worstCaseFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) =
      worstCaseFidelity (interactionUnitary U_S U_B U T) ∧
    averageFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) =
      averageFidelity (interactionUnitary U_S U_B U T) := by
  have hUS_u := hUS.mem_unitaryGroup hHS; have hUB_u := hUB.mem_unitaryGroup (fun _ _ ↦ hHB)
  have hUS_c := (isSchrodingerPropagator_iff.mp hUS).1
  have hUB_c := (isSchrodingerPropagator_iff.mp hUB).1
  have hInt := robust_performance_limit_interaction hT
    (continuousOn_interactionUncertaintyHam S B hUS_c hHcoh_cont hUB_c)
    (fun t ht ↦ isHermitian_interactionUncertaintyHam U_S H_Scoh U_B (hHcoh t ht) hS hB)
    (isSchrodingerPropagator_interactionUnitary hUS hHS hUB hHB hU)
    (fun t ht ↦ (interactionUncertaintyHam_norm_le S B (hUS_u t ht) (hUB_u t ht)).trans
      (hOm_unc t ht))
    ((timeAvg_interactionUncertaintyHam_norm_le S B hT hUS_c hHcoh_cont hUB_c).trans hOm_avg)
    hOm_dev
  have hEq := bipartiteStateFidelity_eq_of_nominalFidelity_eq_one U_B U T hW
    (hUS_u T ⟨hT.le, le_rfl⟩) hnom
  exact ⟨fun ψ_in ↦ (hEq.1 ψ_in).symm ▸ hInt.2.1 ψ_in,
    hEq.2.1.symm ▸ hInt.2.2.1, hEq.2.2.symm ▸ hInt.2.2.2, hEq.2.1, hEq.2.2⟩
end RobustPerformanceLimit

/-! ### 3. Radian threshold, logarithmic inversions, and cumulative bound ordering -/
section RadianThresholdAndInversions
private theorem exp_sub_one_sq_le_iff {u M : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) :
    (Real.exp u - 1) ^ 2 ≤ M ↔ u ≤ Real.log (1 + Real.sqrt M) := by
  conv_lhs => rw [← Real.sq_sqrt hM]
  rw [sq_le_sq₀ (sub_nonneg.mpr (Real.one_le_exp hu)) (Real.sqrt_nonneg M),
    sub_le_iff_le_add', (Real.le_log_iff_exp_le (by positivity)).symm]
private theorem exp_sub_one_sq_lt_iff {u M : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) :
    (Real.exp u - 1) ^ 2 < M ↔ u < Real.log (1 + Real.sqrt M) := by
  conv_lhs => rw [← Real.sq_sqrt hM]
  rw [sq_lt_sq₀ (sub_nonneg.mpr (Real.one_le_exp hu)) (Real.sqrt_nonneg M),
    sub_lt_iff_lt_add', (Real.lt_log_iff_exp_lt (by positivity)).symm]
private theorem half_sq_le_iff_abs_le {x L : ℝ} (hL : 0 ≤ L) :
    (x / 2) ^ 2 ≤ L ↔ |x| ≤ 2 * Real.sqrt L := by
  conv_lhs => rw [← sq_abs, ← Real.sq_sqrt hL]
  rw [sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg L), abs_div, abs_of_pos (zero_lt_two' ℝ),
    div_le_iff₀ zero_lt_two, mul_comm]
private theorem half_sq_lt_iff_abs_lt {x L : ℝ} (hL : 0 ≤ L) :
    (x / 2) ^ 2 < L ↔ |x| < 2 * Real.sqrt L := by
  conv_lhs => rw [← sq_abs, ← Real.sq_sqrt hL]
  rw [sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg L), abs_div, abs_of_pos (zero_lt_two' ℝ),
    div_lt_iff₀ zero_lt_two, mul_comm]
/-- Physical time-bandwidth threshold `2 √(ln(1 + √2))` in radians for nontrivial bounds. -/
def radianThreshold : ℝ := 2 * Real.sqrt (Real.log (1 + Real.sqrt 2))
theorem radianThreshold_def : radianThreshold = 2 * Real.sqrt (Real.log (1 + Real.sqrt 2)) := by rfl
/-- Strict positivity of `radianThreshold = 2 √(ln(1 + √2))`. -/
theorem radianThreshold_pos : 0 < radianThreshold := by
  rw [radianThreshold_def]; exact mul_pos zero_lt_two
    (Real.sqrt_pos.mpr (Real.log_pos (by linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)])))
/-- `unclampedPerformanceBound x` lies in `[0, 1]` iff `|x| ≤ radianThreshold`. -/
theorem unclampedPerformanceBound_mem_Icc_iff (x : ℝ) :
    unclampedPerformanceBound x ∈ Icc 0 1 ↔ |x| ≤ radianThreshold := by
  have hub : unclampedPerformanceBound x ≤ 1 := by
    rw [unclampedPerformanceBound_def]
    linarith [div_nonneg (sq_nonneg (Real.exp ((x / 2) ^ 2) - 1)) zero_le_two]
  rw [mem_Icc, and_iff_left hub, unclampedPerformanceBound_def, radianThreshold_def, sub_nonneg,
    div_le_one zero_lt_two, exp_sub_one_sq_le_iff (sq_nonneg _) zero_le_two,
    half_sq_le_iff_abs_le (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2]))]
/-- `performanceLimitBound x` is strictly positive iff `|x| < radianThreshold`. -/
theorem performanceLimitBound_pos_iff (x : ℝ) :
    0 < performanceLimitBound x ↔ |x| < radianThreshold := by
  rw [performanceLimitBound_def, lt_max_iff, or_iff_left (lt_irrefl 0), radianThreshold_def,
    sub_pos, div_lt_one zero_lt_two, exp_sub_one_sq_lt_iff (sq_nonneg _) zero_le_two,
    half_sq_lt_iff_abs_lt (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2]))]
/-- `performanceLimitBound` is antitone on `[0, ∞)`. -/
theorem performanceLimitBound_antitoneOn : AntitoneOn performanceLimitBound (Ici 0) := by
  intro x hx y _ hxy
  have hsq_u := pow_le_pow_left₀ (div_nonneg hx zero_le_two) (by linarith : x / 2 ≤ y / 2) 2
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg (x / 2))))
    (sub_le_sub_right (Real.exp_le_exp.mpr hsq_u) 1) 2
  rw [performanceLimitBound_def, performanceLimitBound_def]; exact max_le_max_right 0 (by linarith)
/-- Tight rational enclosure `1.877 < radianThreshold < 1.878` confirming `1.8776` radians. -/
theorem radianThreshold_bounds :
    (1877 : ℝ) / 1000 < radianThreshold ∧ radianThreshold < (1878 : ℝ) / 1000 := by
  have h1s2 : 0 < 1 + Real.sqrt 2 := by positivity
  have hlog0 := Real.log_nonneg (by linarith [Real.sqrt_nonneg 2] : 1 ≤ 1 + Real.sqrt 2)
  have hs2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs2_hi : Real.sqrt 2 < (14143 : ℝ) / 10000 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  constructor
  · let a : ℝ := ((1877 : ℝ) / 2000) ^ 2
    have hexp_ub := Real.exp_bound' (x := a) (by positivity) (by norm_num [a]) (n := 7) (by decide)
    have hnum : (∑ m ∈ Finset.range 7, a ^ m / (m.factorial : ℝ)) +
        a ^ 7 * ((7 : ℝ) + 1) / ((7 : ℕ).factorial * (7 : ℝ)) < 1 + (14142 : ℝ) / 10000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Nat.factorial]; norm_num [a]
    have hlt_log : a < Real.log (1 + Real.sqrt 2) := Real.exp_lt_exp.mp (by
      rw [Real.exp_log h1s2]
      exact (hexp_ub.trans_lt hnum).trans (by linarith : 1 + (14142 : ℝ) / 10000 < 1 + Real.sqrt 2))
    have hlt_sqrt : (1877 : ℝ) / 2000 < Real.sqrt (Real.log (1 + Real.sqrt 2)) :=
      (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hlog0])
    rw [radianThreshold_def]; linarith
  · let b : ℝ := ((939 : ℝ) / 1000) ^ 2
    have hexp_lb := Real.sum_le_exp_of_nonneg (x := b) (by positivity) 7
    have hnum : 1 + (14143 : ℝ) / 10000 < ∑ i ∈ Finset.range 7, b ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Nat.factorial]; norm_num [b]
    have hgt_log : Real.log (1 + Real.sqrt 2) < b := Real.exp_lt_exp.mp (by
      rw [Real.exp_log h1s2]
      exact (by linarith : 1 + Real.sqrt 2 < 1 + (14143 : ℝ) / 10000).trans (hnum.trans_le hexp_lb))
    have hgt_sqrt : Real.sqrt (Real.log (1 + Real.sqrt 2)) < (939 : ℝ) / 1000 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rwa [Real.sq_sqrt hlog0])
    rw [radianThreshold_def]; linarith
/-- Maximum effective frequency `Ω_bnd` achieving infidelity `1 - F_lb(T Ω_bnd) ≤ ε`. -/
theorem infidelity_bound_le_iff_omega_le {T Om_bnd ε : ℝ} (hT : 0 < T) (hOm : 0 ≤ Om_bnd)
    (hε : ε ∈ Ioo 0 1) :
    1 - performanceLimitBound (T * Om_bnd) ≤ ε ↔
      Om_bnd ≤ (2 / T) * Real.sqrt (Real.log (1 + Real.sqrt (2 * ε))) := by
  have hlog0 := Real.log_nonneg (by linarith [Real.sqrt_nonneg (2 * ε)] : 1 ≤ 1 + Real.sqrt (2 * ε))
  have h1 : 1 - performanceLimitBound (T * Om_bnd) ≤ ε ↔
      (Real.exp ((T * Om_bnd / 2) ^ 2) - 1) ^ 2 ≤ 2 * ε := by
    rw [sub_le_comm, performanceLimitBound_def, le_max_iff, or_iff_left (by linarith [hε.2])]
    constructor <;> intro h <;> linarith
  rw [h1, exp_sub_one_sq_le_iff (sq_nonneg _) (by linarith [hε.1]), half_sq_le_iff_abs_le hlog0,
    abs_of_nonneg (mul_nonneg hT.le hOm), mul_comm T Om_bnd, ← le_div_iff₀ hT,
    div_mul_eq_mul_div, mul_comm]
/-- Worst-case cumulative-error fidelity lower bound `F_lbw(c) = max(1 - (exp c - 1)^2 / 2, 0)`. -/
def wcCumulativeBound (cT : ℝ) : ℝ := max (1 - (Real.exp cT - 1) ^ 2 / 2) 0
theorem wcCumulativeBound_def (cT : ℝ) :
    wcCumulativeBound cT = max (1 - (Real.exp cT - 1) ^ 2 / 2) 0 := by rfl
/-- Average-case cumulative bound `F_lba(d, κ, c) = max(1 - (exp(κ c) - 1)^2 / (2 d), 0)`. -/
def avgCumulativeBound (d : ℕ) (κ cT : ℝ) : ℝ :=
  max (1 - (Real.exp (κ * cT) - 1) ^ 2 / (2 * (d : ℝ))) 0
theorem avgCumulativeBound_def (d : ℕ) (κ cT : ℝ) :
    avgCumulativeBound d κ cT =
      max (1 - (Real.exp (κ * cT) - 1) ^ 2 / (2 * (d : ℝ))) 0 := by rfl
@[simp] theorem wcCumulativeBound_sq_div_four (x : ℝ) :
    wcCumulativeBound ((x / 2) ^ 2) = performanceLimitBound x := by
  rw [wcCumulativeBound_def, performanceLimitBound_def]
/-- Exact logarithmic inversion `c(T) = ln(1 + √(2(1 - F_w)))` for `wcCumulativeBound`. -/
theorem wcCumulativeBound_inversion {F_w cT : ℝ} (hFw : F_w ∈ Icc 0 1)
    (hcT : cT = Real.log (1 + Real.sqrt (2 * (1 - F_w)))) :
    Real.exp cT - 1 = Real.sqrt (2 * (1 - F_w)) ∧
      1 - (Real.exp cT - 1) ^ 2 / 2 = F_w ∧ wcCumulativeBound cT = F_w := by
  have hexp : Real.exp cT - 1 = Real.sqrt (2 * (1 - F_w)) := by
    rw [hcT, Real.exp_log (by positivity)]; ring
  have hval : 1 - (Real.exp cT - 1) ^ 2 / 2 = F_w := by
    rw [hexp, Real.sq_sqrt (by linarith [hFw.2])]; ring
  exact ⟨hexp, hval, by rw [wcCumulativeBound_def, hval, max_eq_left hFw.1]⟩
/-- Exact logarithmic inversion `c(T) = κ⁻¹ ln(1 + √(2 d (1 - F_a)))` for `avgCumulativeBound`. -/
theorem avgCumulativeBound_inversion {d : ℕ} {κ F_a cT : ℝ} (hd : 1 ≤ d) (hκ : 0 < κ)
    (hFa : F_a ∈ Icc 0 1) (hcT : cT = κ⁻¹ * Real.log (1 + Real.sqrt (2 * (d : ℝ) * (1 - F_a)))) :
    Real.exp (κ * cT) - 1 = Real.sqrt (2 * (d : ℝ) * (1 - F_a)) ∧
      1 - (Real.exp (κ * cT) - 1) ^ 2 / (2 * (d : ℝ)) = F_a ∧ avgCumulativeBound d κ cT = F_a := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp (κ * cT) - 1 = Real.sqrt (2 * (d : ℝ) * (1 - F_a)) := by
    rw [hcT, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul, Real.exp_log (by positivity)]; ring
  have hval : 1 - (Real.exp (κ * cT) - 1) ^ 2 / (2 * (d : ℝ)) = F_a := by
    rw [hexp, Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hFa.2))]
    field_simp [hd_pos.ne']; ring
  exact ⟨hexp, hval, by rw [avgCumulativeBound_def, hval, max_eq_left hFa.1]⟩
/-- Nonnegativity threshold `|x| ≤ 2 √(κ⁻¹ ln(1 + √(2 d)))` of the Frobenius average bound. -/
theorem avgUnclampedBound_nonneg_iff {d : ℕ} {κ x : ℝ} (hd : 1 ≤ d) (hκ : 0 < κ) :
    0 ≤ 1 - (Real.exp (κ * (x / 2) ^ 2) - 1) ^ 2 / (2 * (d : ℝ)) ↔
      |x| ≤ 2 * Real.sqrt (κ⁻¹ * Real.log (1 + Real.sqrt (2 * (d : ℝ)))) := by
  have h2d : 0 < 2 * (d : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega))
  rw [sub_nonneg, div_le_one h2d, exp_sub_one_sq_le_iff (mul_nonneg hκ.le (sq_nonneg _)) h2d.le,
    ← le_inv_mul_iff₀ hκ, half_sq_le_iff_abs_le (mul_nonneg (inv_nonneg.mpr hκ.le)
      (Real.log_nonneg (by linarith [Real.sqrt_nonneg (2 * (d : ℝ))])))]
/-- Frobenius rank-factor average-fidelity lower bound `F_lba ≤ F_avg^low ≤ F_avg`. -/
theorem avgCumulativeBound_le_averageFidelity {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {T Om_unc Om_avg Om_dev κ : ℝ} {H_tilde U_tilde : ℝ → Matrix n n ℂ}
    (hT : 0 < T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev)
    (hκ : ∀ t ∈ Icc 0 T, min (Real.sqrt (((1 + averagingGen T H_tilde t)⁻¹).rank : ℝ))
      (Real.sqrt ((H_tilde t * averagingGen T H_tilde t + timeAvg T H_tilde).rank : ℝ)) ≤ κ) :
    avgCumulativeBound (Fintype.card n) κ
      ((effectiveTimeBandwidth T Om_unc Om_avg Om_dev / 2) ^ 2) ≤
      avgFidelityLowerBound (U_tilde T) ∧
    avgFidelityLowerBound (U_tilde T) ≤ averageFidelity (U_tilde T) := by
  have hOm_unc0 := (norm_nonneg _).trans (hOm_unc 0 ⟨le_rfl, hT.le⟩)
  have hOm_avg0 := (norm_nonneg _).trans hOm_avg
  have hOm_dev0 := (norm_nonneg _).trans (hOm_dev 0 ⟨le_rfl, hT.le⟩)
  have hbw_eq : (effectiveTimeBandwidth T Om_unc Om_avg Om_dev / 2) ^ 2 =
      T * Om_avg + (T * Om_unc) * (T * Om_dev) / 4 := by
    rw [sq_half_effectiveTimeBandwidth_eq_averagingCumulativeBound Om_unc Om_avg Om_dev hT.le
      (by positivity), averagingCumulativeBound_final Om_unc Om_avg Om_dev hT.le]
  have hfrob := hbw_eq.symm ▸ frobeniusNorm_interactionUnitary_sub_one_le_exp_sub_one hT hH_cont
    hH_herm hU hOm_unc hOm_avg hOm_dev hκ
  have hdiv := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (frobeniusNorm_nonneg (U_tilde T - 1)) hfrob 2)
    (by positivity : 0 ≤ 2 * (Fintype.card n : ℝ))
  refine ⟨?_, (avgFidelityLowerBound_le_averageFidelity (hU.mem_unitaryGroup hH_herm T
    ⟨hT.le, le_rfl⟩)).2.1⟩
  rw [avgCumulativeBound_def, avgFidelityLowerBound_def]; exact max_le_max_right 0 (by linarith)
/-- At unit rank factor `κ = 1`, `wcCumulativeBound cT ≤ avgCumulativeBound d 1 cT` for `1 ≤ d`. -/
theorem wcCumulativeBound_le_avgCumulativeBound_of_kappa_one {d : ℕ} (hd : 1 ≤ d) (cT : ℝ) :
    wcCumulativeBound cT ≤ avgCumulativeBound d 1 cT := by
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (Real.exp cT - 1)) zero_lt_two
    (by linarith : (2 : ℝ) ≤ 2 * d)
  rw [wcCumulativeBound_def, avgCumulativeBound_def, one_mul]
  exact max_le_max_right 0 (by linarith)
private theorem mul_exp_sub_one_le_exp_mul_sub_one {r c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) :
    r * (Real.exp c - 1) ≤ Real.exp (r * c) - 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (r * x) - 1 - r * (Real.exp x - 1)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (r * Real.exp (r * x) - r * Real.exp x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r * y) - 1) (r * Real.exp (r * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul r).exp).sub_const (1 : ℝ)
    exact h1.sub (((Real.hasDerivAt_exp x).sub_const 1).const_mul r)
  have h0c : g 0 ≤ g c := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
    (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg_deriv x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left hx.1.le hr)) (zero_le_one.trans hr)))
    ⟨le_rfl, hc⟩ ⟨hc, le_rfl⟩ hc
  simp only [g, mul_zero, Real.exp_zero, sub_self] at h0c; linarith
/-- Ordering reversal for `√d ≤ κ`: `avgCumulativeBound d κ cT ≤ wcCumulativeBound cT`. -/
theorem avgCumulativeBound_le_wcCumulativeBound_of_sqrt_le {d : ℕ} {κ cT : ℝ} (hd : 1 ≤ d)
    (hcT : 0 ≤ cT) (hκ : Real.sqrt (d : ℝ) ≤ κ) :
    avgCumulativeBound d κ cT ≤ wcCumulativeBound cT := by
  set r := Real.sqrt (d : ℝ); have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr1 : 1 ≤ r := (show (1 : ℝ) = Real.sqrt 1 by simp) ▸
    Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
  have hstep1 : r * (Real.exp cT - 1) ≤ Real.exp (κ * cT) - 1 :=
    (mul_exp_sub_one_le_exp_mul_sub_one hr1 hcT).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hcT)) 1)
  have hsq : (d : ℝ) * (Real.exp cT - 1) ^ 2 ≤ (Real.exp (κ * cT) - 1) ^ 2 := by
    have hp := pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hr1) (sub_nonneg.mpr (Real.one_le_exp hcT))) hstep1 2
    rwa [mul_pow, Real.sq_sqrt hd_pos.le] at hp
  have hdiv : (Real.exp cT - 1) ^ 2 / 2 ≤ (Real.exp (κ * cT) - 1) ^ 2 / (2 * (d : ℝ)) := by
    rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
  rw [avgCumulativeBound_def, wcCumulativeBound_def]; exact max_le_max_right 0 (by linarith)
end RadianThresholdAndInversions
/-! ### 4. Ideal minimum uncertainty corollary and Duhamel bath perturbation bounds -/
section MinimumUncertaintyAndBathBounds
variable {nS nB α : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS] [DecidableEq nB]
/-- Ideal minimum time-bandwidth uncertainty corollary when `nominalFidelity W_S (U_S T) = 1`
and all coherent and system-bath interaction-picture time averages vanish. -/
theorem minimum_time_bandwidth_uncertainty [Fintype α] [Nonempty nS] [Nonempty nB]
    {T Om_unc : ℝ} {H_S H_Scoh U_S : ℝ → Matrix nS nS ℂ} {H_B : Matrix nB nB ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} {S : α → Matrix nS nS ℂ} {B : α → Matrix nB nB ℂ}
    {U : ℝ → Matrix (nS × nB) (nS × nB) ℂ} {W_S : Matrix nS nS ℂ} (hT : 0 < T)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hHcoh_cont : ContinuousOn H_Scoh (Icc 0 T)) (hHcoh : ∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian)
    (hS : ∀ a, (S a).IsHermitian) (hB : ∀ a, (B a).IsHermitian)
    (hU : IsSchrodingerPropagator
      (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U T)
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hnom : nominalFidelity W_S (U_S T) = 1)
    (havg_coh : timeAvg T (interactionCoherentHam U_S H_Scoh) = 0)
    (havg_sb : ∀ a,
      timeAvg T (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t) = 0)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_Scoh t‖ + ∑ a, ‖S a‖ * ‖B a‖ ≤ Om_unc) :
    timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B) = 0 ∧
    effectiveTimeBandwidth T Om_unc 0 Om_unc = T * Om_unc ∧
    (∀ t ∈ Icc 0 T, ∑ a, ‖S a‖ * ‖(T : ℂ) • B a‖ + ‖(T : ℂ) • H_Scoh t‖ =
      T * (‖H_Scoh t‖ + ∑ a, ‖S a‖ * ‖B a‖)) ∧
    (performanceLimitBound (T * Om_unc) ≤ worstCaseFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) ∧
      performanceLimitBound (T * Om_unc) ≤ averageFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T)) := by
  have hUS_u := hUS.mem_unitaryGroup hHS; have hUB_u := hUB.mem_unitaryGroup (fun _ _ ↦ hHB)
  have hOm_unc0 : 0 ≤ Om_unc := (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hOm_unc 0 ⟨le_rfl, hT.le⟩)
  have havg_zero : timeAvg T (interactionUncertaintyHam U_S H_Scoh U_B S B) = 0 := by
    have hle := timeAvg_interactionUncertaintyHam_norm_le S B hT
      (isSchrodingerPropagator_iff.mp hUS).1 hHcoh_cont (isSchrodingerPropagator_iff.mp hUB).1
    simp only [havg_coh, havg_sb, norm_zero, Finset.sum_const_zero, add_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hbw : effectiveTimeBandwidth T Om_unc 0 Om_unc = T * Om_unc := by
    rw [effectiveTimeBandwidth_def, mul_zero, add_zero, ← sq, Real.sqrt_sq (by positivity)]
  have hscale : ∀ t ∈ Icc 0 T, ∑ a, ‖S a‖ * ‖(T : ℂ) • B a‖ + ‖(T : ℂ) • H_Scoh t‖ =
      T * (‖H_Scoh t‖ + ∑ a, ‖S a‖ * ‖B a‖) := fun t _ ↦ by
    have hnormT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT.le]
    simp_rw [norm_smul, hnormT, mul_left_comm _ T, ← Finset.mul_sum]; ring
  have hMain := robust_performance_limit_fidelity_lower_bound (Om_avg := 0) (Om_dev := Om_unc)
    hT hUS hHS hUB hHB hHcoh_cont hHcoh hS hB hU hW hnom hOm_unc
    (by simp only [havg_coh, havg_sb, norm_zero, Finset.sum_const_zero, add_zero, le_rfl])
    (fun t ht ↦ by rw [havg_zero, sub_zero]; exact
      (interactionUncertaintyHam_norm_le S B (hUS_u t ht) (hUB_u t ht)).trans (hOm_unc t ht))
  rw [hbw] at hMain; exact ⟨havg_zero, hbw, hscale, hMain.2.1, hMain.2.2.1⟩
/-- Duhamel bath propagator perturbation bound `‖U_B t - U_B_bar t‖ ≤ t * Δ_B` on `[0, T]`. -/
theorem norm_bath_propagator_sub_le {H_B H_B_bar : Matrix nB nB ℂ}
    {U_B U_B_bar : ℝ → Matrix nB nB ℂ} {T Δ_B : ℝ} (hHB : H_B.IsHermitian)
    (hHB_bar : H_B_bar.IsHermitian) (hΔ : ‖H_B - H_B_bar‖ ≤ Δ_B)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T)
    (hUB_bar : IsSchrodingerPropagator (fun _ ↦ H_B_bar) U_B_bar T) :
    ∀ t ∈ Icc 0 T, ‖U_B t - U_B_bar t‖ ≤ t * Δ_B := by
  have hUB_u := hUB.mem_unitaryGroup (fun _ _ ↦ hHB)
  have hUB_bar_u := hUB_bar.mem_unitaryGroup (fun _ _ ↦ hHB_bar)
  rcases isSchrodingerPropagator_iff.mp hUB with ⟨_, hUB0, hUB_d⟩
  rcases isSchrodingerPropagator_iff.mp hUB_bar with ⟨_, hUB_bar0, hUB_bar_d⟩
  let D : ℝ → Matrix nB nB ℂ := fun s ↦ (U_B_bar s)ᴴ * U_B s - 1
  let D' : ℝ → Matrix nB nB ℂ := fun s ↦ -Complex.I • ((U_B_bar s)ᴴ * (H_B - H_B_bar) * U_B s)
  have hD_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt D (D' s) (Icc 0 T) s := fun s hs ↦ by
    have hd_bar : HasDerivWithinAt (fun τ ↦ (U_B_bar τ)ᴴ)
        ((-Complex.I • (H_B_bar * U_B_bar s))ᴴ) (Icc 0 T) s := by
      simpa [Function.comp_def] using
        (conjTransposeCLM nB).hasFDerivAt.comp_hasDerivWithinAt s (hUB_bar_d s hs)
    have halg : ((-Complex.I • (H_B_bar * U_B_bar s))ᴴ) * U_B s +
        (U_B_bar s)ᴴ * (-Complex.I • (H_B * U_B s)) = D' s := by
      rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        conjTranspose_mul, hHB_bar.eq]
      simp only [D', Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_sub,
        Matrix.sub_mul, smul_sub, neg_smul, Matrix.mul_assoc]; abel
    exact halg ▸ (hd_bar.mul (hUB_d s hs)).sub_const (1 : Matrix nB nB ℂ)
  have hD'_norm : ∀ s ∈ Ico 0 T, ‖D' s‖ ≤ Δ_B := fun s hs ↦ by
    have hbar_star : (U_B_bar s)ᴴ ∈ Matrix.unitaryGroup nB ℂ := by
      simpa [star_eq_conjTranspose] using Unitary.star_mem (hUB_bar_u s (Ico_subset_Icc_self hs))
    dsimp only [D']; rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
      l2_opNorm_mul_unitary _ (hUB_u s (Ico_subset_Icc_self hs)), l2_opNorm_unitary_mul hbar_star]
    exact hΔ
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T) hD_deriv hD'_norm
  intro t ht; have hUB_bar_r : U_B_bar t * (U_B_bar t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hUB_bar_u t ht)
  have hrel : U_B t - U_B_bar t = U_B_bar t * D t := by
    dsimp only [D]; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUB_bar_r, one_mul]
  have hDt := hseg t ht
  rw [show D 0 = 0 by simp [D, hUB0, hUB_bar0], sub_zero, sub_zero, mul_comm] at hDt
  rwa [hrel, l2_opNorm_unitary_mul (hUB_bar_u t ht)]
/-- Perturbation bound on the interaction-picture bath operator `B̃_a(t) - B̄̃_a(t)`. -/
theorem norm_interactionBathOp_sub_le {H_B H_B_bar B_a B_bar_a : Matrix nB nB ℂ}
    {U_B U_B_bar : ℝ → Matrix nB nB ℂ} {T δ_B Δ_B : ℝ} (hHB : H_B.IsHermitian)
    (hHB_bar : H_B_bar.IsHermitian) (hδ : ‖B_a - B_bar_a‖ ≤ δ_B) (hΔ : ‖H_B - H_B_bar‖ ≤ Δ_B)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T)
    (hUB_bar : IsSchrodingerPropagator (fun _ ↦ H_B_bar) U_B_bar T) :
    ∀ t ∈ Icc 0 T, ‖interactionBathOp U_B B_a t - interactionBathOp U_B_bar B_bar_a t‖ ≤
      δ_B + 2 * t * Δ_B * ‖B_bar_a‖ := by
  have hUB_u := hUB.mem_unitaryGroup (fun _ _ ↦ hHB)
  have hUB_bar_u := hUB_bar.mem_unitaryGroup (fun _ _ ↦ hHB_bar)
  have hprop := norm_bath_propagator_sub_le hHB hHB_bar hΔ hUB hUB_bar
  intro t ht; have hUstar : (U_B t)ᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem (hUB_u t ht)
  have hUbar_star : (U_B_bar t)ᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem (hUB_bar_u t ht)
  have hsplit : interactionBathOp U_B B_a t - interactionBathOp U_B_bar B_bar_a t =
      (U_B t)ᴴ * (B_a - B_bar_a) * U_B t + (((U_B t - U_B_bar t)ᴴ * B_bar_a) * U_B t +
        (U_B_bar t)ᴴ * (B_bar_a * (U_B t - U_B_bar t))) := by
    simp only [interactionBathOp_apply, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]; abel
  have h1 : ‖(U_B t)ᴴ * (B_a - B_bar_a) * U_B t‖ ≤ δ_B := by
    rw [l2_opNorm_mul_unitary _ (hUB_u t ht), l2_opNorm_unitary_mul hUstar]; exact hδ
  have h2 : ‖((U_B t - U_B_bar t)ᴴ * B_bar_a) * U_B t‖ ≤ (t * Δ_B) * ‖B_bar_a‖ := by
    rw [l2_opNorm_mul_unitary _ (hUB_u t ht)]; exact (l2_opNorm_mul _ _).trans
      (l2_opNorm_conjTranspose (U_B t - U_B_bar t) ▸
        mul_le_mul_of_nonneg_right (hprop t ht) (norm_nonneg B_bar_a))
  have h3 : ‖(U_B_bar t)ᴴ * (B_bar_a * (U_B t - U_B_bar t))‖ ≤ ‖B_bar_a‖ * (t * Δ_B) := by
    rw [l2_opNorm_unitary_mul hUbar_star]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hprop t ht) (norm_nonneg B_bar_a))
  rw [hsplit]; exact ((norm_add_le _ _).trans
    (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))).trans (by linarith)
/-- Explicit upper bound on the time-averaged system-bath coupling norm in terms of an
approximately known nominal bath `(B_bar_a, U_B_bar, δ_B, Δ_B)`. -/
theorem norm_timeAvg_coupling_le_of_approx_bath {H_S U_S : ℝ → Matrix nS nS ℂ}
    {S_a : Matrix nS nS ℂ} {H_B H_B_bar B_a B_bar_a : Matrix nB nB ℂ}
    {U_B U_B_bar : ℝ → Matrix nB nB ℂ} {T δ_B Δ_B : ℝ} (hT : 0 < T)
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hHB : H_B.IsHermitian) (hHB_bar : H_B_bar.IsHermitian)
    (hδ : ‖B_a - B_bar_a‖ ≤ δ_B) (hΔ : ‖H_B - H_B_bar‖ ≤ Δ_B)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T)
    (hUB_bar : IsSchrodingerPropagator (fun _ ↦ H_B_bar) U_B_bar T) :
    ‖timeAvg T (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B B_a t)‖ ≤
      ‖timeAvg T (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B_bar B_bar_a t)‖ +
        ‖S_a‖ * (δ_B + T * Δ_B * ‖B_bar_a‖) := by
  have hUS_u := hUS.mem_unitaryGroup hHS
  have hBath_sub := norm_interactionBathOp_sub_le hHB hHB_bar hδ hΔ hUB hUB_bar
  let F_nom := fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B_bar B_bar_a t
  let F_err := fun t ↦ interactionSysOp U_S S_a t ⊗ₖ
    (interactionBathOp U_B B_a t - interactionBathOp U_B_bar B_bar_a t)
  have hS_cont : ContinuousOn (interactionSysOp U_S S_a) (Icc 0 T) :=
    funext (interactionSysOp_apply U_S S_a) ▸
      continuousOn_conj_mul_perf (isSchrodingerPropagator_iff.mp hUS).1 continuousOn_const
  have hB_cont : ContinuousOn (interactionBathOp U_B B_a) (Icc 0 T) :=
    funext (interactionBathOp_apply U_B B_a) ▸
      continuousOn_conj_mul_perf (isSchrodingerPropagator_iff.mp hUB).1 continuousOn_const
  have hBbar_cont : ContinuousOn (interactionBathOp U_B_bar B_bar_a) (Icc 0 T) :=
    funext (interactionBathOp_apply U_B_bar B_bar_a) ▸
      continuousOn_conj_mul_perf (isSchrodingerPropagator_iff.mp hUB_bar).1 continuousOn_const
  have hFnom_int : IntervalIntegrable F_nom volume 0 T :=
    (isBoundedBilinearMap_kronecker_perf.continuous.comp_continuousOn
      (hS_cont.prodMk hBbar_cont)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hFerr_int : IntervalIntegrable F_err volume 0 T :=
    (isBoundedBilinearMap_kronecker_perf.continuous.comp_continuousOn
      (hS_cont.prodMk (hB_cont.sub hBbar_cont))).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hsum : (fun t ↦ interactionSysOp U_S S_a t ⊗ₖ interactionBathOp U_B B_a t) =
      fun t ↦ F_nom t + F_err t := funext fun _ ↦ by
    dsimp only [F_nom, F_err]; rw [← Matrix.kronecker_add, add_sub_cancel]
  rw [hsum, show timeAvg T (fun t ↦ F_nom t + F_err t) = timeAvg T F_nom + timeAvg T F_err by
    rw [timeAvg_def, intervalIntegral.integral_add hFnom_int hFerr_int, smul_add,
      ← timeAvg_def, ← timeAvg_def]]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  set g : ℝ → ℝ := fun t ↦ ‖S_a‖ * (δ_B + 2 * t * Δ_B * ‖B_bar_a‖)
  let G : ℝ → ℝ := fun t ↦ ‖S_a‖ * (δ_B * t + Δ_B * ‖B_bar_a‖ * t ^ 2)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ δ_B * s) δ_B t := by simpa using (hasDerivAt_id t).const_mul δ_B
    have hd2 : HasDerivAt (fun s : ℝ ↦ Δ_B * ‖B_bar_a‖ * s ^ 2) (Δ_B * ‖B_bar_a‖ * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (Δ_B * ‖B_bar_a‖))
    convert (hd1.add hd2).const_mul ‖S_a‖ using 1; dsimp only [g]; ring
  have hg_int : IntervalIntegrable g volume 0 T :=
    (continuous_const.mul (continuous_const.add (((continuous_const.mul continuous_id).mul
      continuous_const).mul continuous_const))).intervalIntegrable 0 T
  have hint_le : ‖∫ t in (0 : ℝ)..T, F_err t‖ ≤ G T - G 0 :=
    (intervalIntegral.norm_integral_le_of_norm_le hT.le
      (Filter.Eventually.of_forall fun t ht ↦ by
        have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
        have hUstar : (U_S t)ᴴ ∈ Matrix.unitaryGroup nS ℂ := by
          simpa [star_eq_conjTranspose] using Unitary.star_mem (hUS_u t ht')
        have hSnorm : ‖interactionSysOp U_S S_a t‖ = ‖S_a‖ := by
          rw [interactionSysOp_apply, l2_opNorm_mul_unitary _ (hUS_u t ht'),
            l2_opNorm_unitary_mul hUstar]
        exact (l2_opNorm_kronecker_le _ _).trans
          (hSnorm ▸ mul_le_mul_of_nonneg_left (hBath_sub t ht') (norm_nonneg S_a)))
      hg_int).trans_eq (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
        hg_int)
  rw [timeAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)).trans_eq
    (by dsimp only [G]; field_simp [hT.ne']; ring)
end MinimumUncertaintyAndBathBounds
/-! ### 5. Non-degenerate 8-dimensional two-qubit-bath joint instantiation -/
section NondegenerateDomainWitness
/-- Non-degenerate 8-dimensional open quantum gate (`nS = Fin 2`, `nB = Fin 2 → Fin 2`) jointly
satisfying `robust_performance_limit_fidelity_lower_bound` and `minimum_time_bandwidth_uncertainty`
with nonzero bath and coupling, unit nominal fidelity, and nontrivial bound in `(0, 1)`. -/
theorem exists_nondegenerate_two_qubit_bath_performance_limit :
    ∃ (H_S H_Scoh U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (W_S : Matrix (Fin 2) (Fin 2) ℂ)
      (H_B : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
      (U_B : ℝ → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (S : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (B : Unit → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
      (U : ℝ → Matrix (Fin 2 × (Fin 2 → Fin 2)) (Fin 2 × (Fin 2 → Fin 2)) ℂ) (Om_unc : ℝ),
      H_B ≠ 0 ∧ B () ≠ 0 ∧ IsSchrodingerPropagator H_S U_S 1 ∧
      (∀ t ∈ Icc 0 1, (H_S t).IsHermitian) ∧ IsSchrodingerPropagator (fun _ ↦ H_B) U_B 1 ∧
      H_B.IsHermitian ∧ ContinuousOn H_Scoh (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, (H_Scoh t).IsHermitian) ∧
      (∀ a, (S a).IsHermitian) ∧ (∀ a, (B a).IsHermitian) ∧
      IsSchrodingerPropagator
        (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U 1 ∧
      W_S ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ nominalFidelity W_S (U_S 1) = 1 ∧
      timeAvg 1 (interactionCoherentHam U_S H_Scoh) = 0 ∧
      (∀ a, timeAvg 1 (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t) =
        0) ∧ (∀ t ∈ Icc 0 1, ‖H_Scoh t‖ + ∑ a, ‖S a‖ * ‖B a‖ ≤ Om_unc) ∧
      0 < performanceLimitBound Om_unc ∧ performanceLimitBound Om_unc < 1 ∧
      performanceLimitBound Om_unc ≤ worstCaseFidelity ((W_S ⊗ₖ U_B 1)ᴴ * U 1) ∧
      performanceLimitBound Om_unc ≤ averageFidelity ((W_S ⊗ₖ U_B 1)ᴴ * U 1) := by
  let H_S := singleQubitControlHam (fun _ ↦ Real.pi) (fun _ ↦ 0); let U_S := decouplingXPropagator 1
  let W_S : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let H_Scoh : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
  let H_B := spinBathSum 2 1 ![1 / 2, 1 / 3]; let U_B := constPropagator H_B
  let S : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ TauCeti.pauli ![0, 0, 1]
  let B := fun _ : Unit ↦ spinBathSum 2 1 ![1 / 10, 1 / 20]
  let H_tot0 := bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B) 0
  let U := constPropagator H_tot0; let Om_unc : ℝ := ‖B ()‖
  have hdd := decouplingXPropagator_achieves_ideal_decoupling zero_lt_one
  have hUS : IsSchrodingerPropagator H_S U_S 1 :=
    (show singleQubitControlHam (fun _ ↦ Real.pi / 1) (fun _ ↦ 0) = H_S by ext; simp [H_S]) ▸ hdd.1
  have hHS : ∀ t ∈ Icc 0 1, (H_S t).IsHermitian := fun t _ ↦ isHermitian_singleQubitControlHam _ _ t
  have hHB : H_B.IsHermitian := isHermitian_spinBathSum 2 1 _
  have hUB := isSchrodingerPropagator_constPropagator H_B 1
  have hU : IsSchrodingerPropagator _ U 1 :=
    (show bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B) = fun _ ↦ H_tot0 from
      funext fun _ ↦ by simp [H_tot0, H_S, H_Scoh]) ▸ isSchrodingerPropagator_constPropagator _ 1
  have hW : W_S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j; simp [W_S, smul_smul]
  let f₀ : Fin 2 → Fin 2 := fun _ ↦ 0; let g₀ : Fin 2 → Fin 2 := Function.update f₀ 0 1
  have hentry : ∀ c0 c1 : ℝ, spinBathSum 2 1 ![c0, c1] f₀ g₀ = (c0 : ℂ) := fun c0 c1 ↦ by
    simp only [spinBathSum_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      bathSitePauli_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton]; simp [f₀, g₀, TauCeti.pauli_apply]
  have hHB_ne : H_B ≠ 0 := fun h0 ↦ by
    have h := congr_fun₂ h0 f₀ g₀; dsimp only [H_B] at h; rw [hentry] at h; norm_num at h
  have hB_ne : B () ≠ 0 := fun h0 ↦ by
    have h := congr_fun₂ h0 f₀ g₀; dsimp only [B] at h; rw [hentry] at h; norm_num at h
  have havg_coh : timeAvg 1 (interactionCoherentHam U_S H_Scoh) = 0 := by
    rw [show interactionCoherentHam U_S H_Scoh = 0 by ext; simp [H_Scoh], timeAvg_def]; simp
  have hcomm_res := commuting_bath_intrinsic_uncertainty zero_lt_one hHB
    (commute_spinBath_aligned 2 ![1 / 2, 1 / 3] ![1 / 10, 1 / 20]) hUB
    (isSchrodingerPropagator_iff.mp hUS).1 (hUS.mem_unitaryGroup hHS) hdd.2.2.2
  have havg_sb : ∀ a, timeAvg 1 (fun t ↦ interactionSysOp U_S (S a) t ⊗ₖ
      interactionBathOp U_B (B a) t) = 0 := fun _ ↦ hcomm_res.1
  have hOm_unc : ∀ t ∈ Icc 0 1, ‖H_Scoh t‖ + ∑ a : Unit, ‖S a‖ * ‖B a‖ ≤ Om_unc :=
    fun _ _ ↦ by simp [H_Scoh, S, Om_unc]
  have hOm_le : Om_unc ≤ (3 : ℝ) / 20 := by
    dsimp [Om_unc, B]; rw [spinBathSum_def, Fin.sum_univ_two]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, l2_opNorm_of_mem_unitaryGroup (bathSitePauli_mem_unitaryGroup 2 1 0),
      l2_opNorm_of_mem_unitaryGroup (bathSitePauli_mem_unitaryGroup 2 1 1)]; norm_num
  have hflb_pos : 0 < performanceLimitBound Om_unc := by
    rw [performanceLimitBound_pos_iff, abs_of_pos (norm_pos_iff.mpr hB_ne)]
    linarith [radianThreshold_bounds.1]
  have hflb_lt1 : performanceLimitBound Om_unc < 1 := by
    rw [performanceLimitBound_def, max_lt_iff]; have hpos : 0 < Om_unc := norm_pos_iff.mpr hB_ne
    have hexp_gt := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < (Om_unc / 2) ^ 2))
    exact ⟨by linarith [div_pos (sq_pos_of_pos hexp_gt) zero_lt_two], zero_lt_one⟩
  have hMin := minimum_time_bandwidth_uncertainty zero_lt_one hUS hHS hUB hHB
    continuousOn_const (fun _ _ ↦ Matrix.isHermitian_zero)
    (fun _ ↦ TauCeti.isHermitian_pauli _) (fun _ ↦ isHermitian_spinBathSum 2 1 _)
    hU hW hdd.2.2.1 havg_coh havg_sb hOm_unc
  rw [one_mul] at hMin; exact ⟨H_S, H_Scoh, U_S, W_S, H_B, U_B, S, B, U, Om_unc, hHB_ne, hB_ne,
    hUS, hHS, hUB, hHB, continuousOn_const, fun _ _ ↦ Matrix.isHermitian_zero,
    fun _ ↦ TauCeti.isHermitian_pauli _, fun _ ↦ isHermitian_spinBathSum 2 1 _, hU, hW,
    hdd.2.2.1, havg_coh, havg_sb, hOm_unc, hflb_pos, hflb_lt1, hMin.2.2.2.1, hMin.2.2.2.2⟩
end NondegenerateDomainWitness
end Papers.arxiv_2507_01215
