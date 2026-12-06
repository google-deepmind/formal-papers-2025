module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.VerificationAndMain
import Papers.arxiv_2509_00999.ScaleHJB
import Papers.arxiv_2509_00999.SmoothPasteMoll
import PaperLib.Probability.BrownianMotion.LevyCiesielski

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Field

/-!
# Comparative Statics and Boundary Regimes (`arXiv:2509.00999v1`)

Monotonicity, continuity, smooth-paste tangency, and boundary behavior of the optimal downward
barrier $a^*$ and value function $V(x, \overline{x})$ (`arXiv:2509.00999v1`, Section 3; standard
Lean axioms):

* **Optimal barrier monotonicity** (Section 3, Figure 3):
  `optimalBarrier_strictMono_r`, `optimalBarrier_mono_r`, `optimalBarrier_strictAnti_sigma`,
  `optimalBarrier_anti_sigma`, `exp_optimalBarrier_strictMono_r`,
  `exp_optimalBarrier_strictAnti_sigma`.
* **Value-function comparative statics** (Section 3, Figure 4):
  `valueFunction_anti_r`, `valueFunction_mono_sigma`, `valueFunction_mono_c`.
* **Boundary regimes, continuity, and smooth paste** (Section 3, Figures 1–2):
  `valueFunction_eq_payoff_of_le_sub`, `valueFunction_eq_payoff_of_le_optimalBarrier`,
  `valueFunction_eq_zero_of_log_add_le_xbar`, `continuousOn_valueFunction`,
  `hasDerivAt_valueFunction_at_optimalBarrier`.
* **Canonical Wiener-space witness**:
  `exists_wiener_space_comparative_statics_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology

/-! ### 1. Monotonicity of the Optimal Barrier $a^*$ in $r$ and $\sigma$ -/

section OptimalBarrierMonotonicity

private def barrierExp (c α : ℝ) : ℝ := Real.exp (-(α + 1) * c)
private def barrierRatio (c α : ℝ) : ℝ := α * (1 - barrierExp c α) / (α + 1)
private def barrierExponent (c α : ℝ) : ℝ := (1 - barrierExp c α) / (1 + α * barrierExp c α)
private def barrierLogOffset (c α : ℝ) : ℝ := barrierExponent c α * Real.log (barrierRatio c α)

private lemma barrierRatio_pos {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : 0 < barrierRatio c α :=
  div_pos (mul_pos hα (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))) (by linarith)

private lemma optimalBarrier_eq_log_add_barrierLogOffset {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r σ K c = Real.log K + barrierLogOffset c (2 * r / σ ^ 2) := by
  let α : ℝ := 2 * r / σ ^ 2
  have hα : 0 < α := div_pos (by linarith) (sq_pos_of_pos hσ)
  have hγ : scaleGamma r σ = -α := scaleGamma_def r σ
  have hexp_c : Real.exp (scaleGamma r σ * c) = barrierExp c α * Real.exp c := by
    rw [hγ, barrierExp, ← Real.exp_add]; congr 1; ring
  have hbase : (scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
      ((1 - scaleGamma r σ) * Real.exp c) = barrierRatio c α := by
    have h1α : 1 - scaleGamma r σ = α + 1 := by rw [hγ]; ring
    rw [hexp_c, h1α, hγ, barrierRatio, barrierExp]; field (disch := positivity)
  have hexpon : scaleW r σ c / scaleWDeriv r σ c = barrierExponent c α := by
    have hC := scaleConst_pos hr hσ
    have h2α : Real.exp c - -α * (Real.exp (-(α + 1) * c) * Real.exp c) =
        Real.exp c * (1 + α * Real.exp (-(α + 1) * c)) := by ring
    rw [scaleW_def, scaleWDeriv_def, hexp_c, hγ, barrierExponent, barrierExp, h2α]
    field (disch := positivity)
  have hr_pos : 0 < barrierRatio c α := barrierRatio_pos hc hα
  rw [optimalBarrier_def, hbase, hexpon,
    Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr_pos _).ne', Real.log_rpow hr_pos]
  rfl

private lemma differentiableAt_and_deriv_pos_barrierLogOffset {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    DifferentiableAt ℝ (barrierLogOffset c) α ∧ 0 < deriv (barrierLogOffset c) α := by
  set E : ℝ := barrierExp c α
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_lt : E < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1E_pos : 0 < 1 - E := sub_pos.mpr hE_lt
  have hlin : HasDerivAt (fun x : ℝ ↦ -c * x - c) (-c * 1) α :=
    ((hasDerivAt_id α).const_mul (-c)).sub_const c
  have hE : HasDerivAt (barrierExp c) (E * -c) α := by
    have hfn : barrierExp c = fun x ↦ Real.exp (-c * x - c) :=
      funext fun x ↦ by simp only [barrierExp]; ring_nf
    rw [hfn]; convert hlin.exp using 1
    dsimp only [E, barrierExp]; rw [show -(α + 1) * c = -c * α - c by ring, mul_one]
  have h1E := (hasDerivAt_const α 1).sub hE
  have hQ := h1E.div ((hasDerivAt_const α 1).add ((hasDerivAt_id α).mul hE))
    (by change 1 + α * E ≠ 0; positivity)
  have hP := ((hasDerivAt_id α).mul h1E).div
    ((hasDerivAt_id α).add_const 1) (by change α + 1 ≠ 0; positivity)
  have hg := hQ.mul (hP.log (barrierRatio_pos hc hα).ne')
  refine ⟨hg.differentiableAt, ?_⟩
  set u : ℝ := (α + 1) * c
  have hu : 0 < u := mul_pos (by linarith) hc
  have hE_eq : E = Real.exp (-u) := by dsimp only [E, barrierExp, u]; congr 1; ring
  have huE_nonneg : 0 ≤ u + E - 1 := by linarith [Real.add_one_le_exp (-u), hE_eq]
  have hexp_inv : Real.exp u * E = 1 := by
    rw [hE_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog_bd : -Real.log (barrierRatio c α) ≤ 1 / α + E / (1 - E) := by
    have hinv : (barrierRatio c α)⁻¹ = ((α + 1) / α) * (1 / (1 - E)) := by
      rw [barrierRatio]; field (disch := positivity)
    rw [← Real.log_inv, hinv, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (α + 1) / α by positivity),
      Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - E) by positivity),
      show (α + 1) / α - 1 = 1 / α by field (disch := positivity),
      show 1 / (1 - E) - 1 = E / (1 - E) by field (disch := positivity)]
  have hu_bd : (u + E - 1) * E / (1 - E) ≤ u * E := by
    rw [div_le_iff₀ h1E_pos]
    nlinarith [(mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hE_pos.le).trans_eq hexp_inv]
  set M : ℝ := α * (α + 1) * (1 + α * E) ^ 2 / E
  have hM : 0 < M := by positivity
  have hprod_eq : M * deriv (barrierLogOffset c) α =
      (1 + α * E) * (Real.exp u - 1 + α * u) -
        α * (α + 1) * (u + E - 1) * (-Real.log (barrierRatio c α)) := by
    rw [show deriv (barrierLogOffset c) α = _ from hg.deriv]
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, id_eq]
    have hlog_eq : Real.log (α * (1 - barrierExp c α) / (α + 1)) =
        Real.log (barrierRatio c α) := rfl
    rw [hlog_eq]; generalize Real.log (barrierRatio c α) = L
    have hEu : Real.exp u = 1 / E := eq_div_of_mul_eq hE_pos.ne' hexp_inv
    have hc_eq : c = u / (α + 1) := by dsimp only [u]; field (disch := positivity)
    have hE_def : barrierExp c α = E := rfl
    rw [hE_def, hEu, hc_eq]; field (disch := positivity)
  have hmul_log : α * (α + 1) * (u + E - 1) * (-Real.log (barrierRatio c α)) ≤
      (α + 1) * (u + E - 1) + α * (α + 1) * (u * E) := by
    calc α * (α + 1) * (u + E - 1) * (-Real.log (barrierRatio c α))
        ≤ α * (α + 1) * (u + E - 1) * (1 / α + E / (1 - E)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (α + 1) * (u + E - 1) + α * (α + 1) * ((u + E - 1) * E / (1 - E)) := by
          field (disch := positivity)
      _ ≤ (α + 1) * (u + E - 1) + α * (α + 1) * (u * E) := by gcongr
  have hexp_sub : (1 + α * E) * (Real.exp u - 1 + α * u) =
      Real.exp u - 1 + α * u + α * (Real.exp u * E) - α * E + α ^ 2 * u * E := by ring
  have h2uE : (2 + u) * E < 2 := by
    nlinarith [mul_lt_mul_of_pos_right
      (show 2 + u < 2 * Real.exp u by linarith [Real.add_one_le_exp u]) hE_pos]
  exact pos_of_mul_pos_right (by nlinarith [Real.add_one_le_exp u]) hM.le

private lemma optimalBarrier_lt_of_ratio_lt {r₁ σ₁ r₂ σ₂ K c : ℝ}
    (hr₁ : 0 < r₁) (hσ₁ : 0 < σ₁) (hr₂ : 0 < r₂) (hσ₂ : 0 < σ₂)
    (hK : 0 < K) (hc : 0 < c) (h : 2 * r₁ / σ₁ ^ 2 < 2 * r₂ / σ₂ ^ 2) :
    optimalBarrier r₁ σ₁ K c < optimalBarrier r₂ σ₂ K c := by
  have hmono : StrictMonoOn (barrierLogOffset c) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun _ hα ↦
        (differentiableAt_and_deriv_pos_barrierLogOffset hc hα).1.continuousAt.continuousWithinAt)
      (fun α (hα : α ∈ interior (Ioi (0 : ℝ))) ↦
        (differentiableAt_and_deriv_pos_barrierLogOffset hc (by simpa using hα)).2)
  rw [optimalBarrier_eq_log_add_barrierLogOffset hr₁ hσ₁ hK hc,
    optimalBarrier_eq_log_add_barrierLogOffset hr₂ hσ₂ hK hc]
  linarith [hmono (by positivity : 0 < 2 * r₁ / σ₁ ^ 2) (by positivity : 0 < 2 * r₂ / σ₂ ^ 2) h]

/-- Strict monotonicity of $a^*$ with respect to $r$ (`arXiv:2509.00999v1`, Section 3). -/
theorem optimalBarrier_strictMono_r {r₁ r₂ σ K c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r₁ σ K c < optimalBarrier r₂ σ K c :=
  optimalBarrier_lt_of_ratio_lt hr₁ hσ (hr₁.trans hr) hσ hK hc
    (div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hσ))

/-- Monotonicity of $a^*$ with respect to $r$ (`arXiv:2509.00999v1`, Section 3). -/
theorem optimalBarrier_mono_r {r₁ r₂ σ K c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r₁ σ K c ≤ optimalBarrier r₂ σ K c :=
  hr.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (optimalBarrier_strictMono_r hr₁ h hσ hK hc).le)

/-- Strict antitonicity of $a^*$ with respect to $\sigma$ (`arXiv:2509.00999v1`, Section 3). -/
theorem optimalBarrier_strictAnti_sigma {r σ₁ σ₂ K c : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r σ₂ K c < optimalBarrier r σ₁ K c :=
  optimalBarrier_lt_of_ratio_lt hr (hσ₁.trans hσ) hr hσ₁ hK hc
    (div_lt_div_of_pos_left (by linarith) (sq_pos_of_pos hσ₁) (sq_lt_sq' (by linarith) hσ))

/-- Antitonicity of $a^*$ with respect to $\sigma$ (`arXiv:2509.00999v1`, Section 3). -/
theorem optimalBarrier_anti_sigma {r σ₁ σ₂ K c : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hK : 0 < K) (hc : 0 < c) :
    optimalBarrier r σ₂ K c ≤ optimalBarrier r σ₁ K c :=
  hσ.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    (fun h ↦ (optimalBarrier_strictAnti_sigma hr hσ₁ h hK hc).le)

/-- Strict monotonicity of the asset-price barrier $e^{a^*}$ with respect to $r$
(`arXiv:2509.00999v1`, Section 3, Figure 3). -/
theorem exp_optimalBarrier_strictMono_r {r₁ r₂ σ K c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    Real.exp (optimalBarrier r₁ σ K c) < Real.exp (optimalBarrier r₂ σ K c) :=
  Real.exp_lt_exp.mpr (optimalBarrier_strictMono_r hr₁ hr hσ hK hc)

/-- Strict antitonicity of the asset-price barrier $e^{a^*}$ with respect to $\sigma$
(`arXiv:2509.00999v1`, Section 3, Figure 3). -/
theorem exp_optimalBarrier_strictAnti_sigma {r σ₁ σ₂ K c : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (hK : 0 < K) (hc : 0 < c) :
    Real.exp (optimalBarrier r σ₂ K c) < Real.exp (optimalBarrier r σ₁ K c) :=
  Real.exp_lt_exp.mpr (optimalBarrier_strictAnti_sigma hr hσ₁ hσ hK hc)

end OptimalBarrierMonotonicity

/-! ### 2. Comparative Statics and Boundary Regimes of the Value Function -/

section ValueFunctionComparativeStatics

private lemma hittingAfter_le_of_imp {Ω β₁ β₂ : Type*} {u₁ : ℝ≥0 → Ω → β₁} {u₂ : ℝ≥0 → Ω → β₂}
    {s₁ : Set β₁} {s₂ : Set β₂} {ω : Ω} (himp : ∀ j : ℝ≥0, u₂ j ω ∈ s₂ → u₁ j ω ∈ s₁) :
    hittingAfter u₁ s₁ 0 ω ≤ hittingAfter u₂ s₂ 0 ω := by
  rw [hittingAfter_def, hittingAfter_def]; dsimp only
  split_ifs with h1 h2 h2
  · rw [WithTop.coe_le_coe]
    exact le_csInf h2 fun j hj ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hj.1, himp j hj.2⟩
  · exact le_top
  · obtain ⟨j, hj0, hj⟩ := h2; exact absurd ⟨j, hj0, himp j hj⟩ h1
  · exact le_rfl

private lemma drawdownTime_mono_r {Ω : Type*} (x xbar r₁ r₂ σ c : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (B · ω)) (hr : r₁ ≤ r₂) (ω : Ω) :
    drawdownTime x xbar r₁ σ c B ω ≤ drawdownTime x xbar r₂ σ c B ω := by
  rw [drawdownTime_eq_hittingAfter_sub x xbar r₁ σ c hcont,
    drawdownTime_eq_hittingAfter_sub x xbar r₂ σ c hcont]
  refine hittingAfter_le_of_imp fun t ht ↦ Set.mem_Ici.mpr ((Set.mem_Ici.mp ht).trans ?_)
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax
    (continuous_logPrice x r₂ σ (hcont ω)) t
  have ht_le : logPrice x r₁ σ B t ω ≤ logPrice x r₂ σ B t ω := by
    simp only [logPrice_apply]; gcongr
  have hu_le : logPrice x r₂ σ B u ω - logPrice x r₂ σ B t ω ≤
      logPrice x r₁ σ B u ω - logPrice x r₁ σ B t ω := by
    simp only [logPrice_apply]; nlinarith [NNReal.coe_le_coe.mpr hu.2]
  rcases le_total xbar (processRunningMax (logPrice x r₂ σ B) t ω) with h | h
  · rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply, max_eq_right h, ← hu_eq]
    linarith [le_processRunningMax_of_mem_Icc (continuous_logPrice x r₁ σ (hcont ω)) hu,
      le_max_right xbar (processRunningMax (logPrice x r₁ σ B) t ω)]
  · rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply, max_eq_left h]
    linarith [le_max_left xbar (processRunningMax (logPrice x r₁ σ B) t ω)]

private lemma runningMaxLogPrice_mono {Ω : Type*} (x xbar r₁ r₂ σ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hcont : Continuous (B · ω)) (hr : r₁ ≤ r₂) {u v : ℝ≥0} (huv : u ≤ v) :
    runningMaxLogPrice x xbar r₁ σ B u ω ≤ runningMaxLogPrice x xbar r₂ σ B v ω := by
  obtain ⟨s, hs, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax (continuous_logPrice x r₁ σ hcont) u
  have h1 : logPrice x r₁ σ B s ω ≤ logPrice x r₂ σ B s ω := by
    simp only [logPrice_apply]; gcongr
  have h2 := le_processRunningMax_of_mem_Icc (continuous_logPrice x r₂ σ hcont)
    ⟨hs.1, hs.2.trans huv⟩
  rw [runningMaxLogPrice_apply, runningMaxLogPrice_apply]
  exact max_le_max_left xbar (hs_eq.symm.trans_le (h1.trans h2))

private lemma drawdownTime_eq_max {Ω : Type*} (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) :
    drawdownTime x xbar r σ c B ω = drawdownTime x (max x xbar) r σ c B ω := by
  have hiff : ∀ t : ℝ≥0,
      runningMaxAssetPrice x xbar r σ B t ω / assetPrice x r σ B t ω ∈ Set.Ici (Real.exp c) ↔
      runningMaxAssetPrice x (max x xbar) r σ B t ω / assetPrice x r σ B t ω ∈
        Set.Ici (Real.exp c) := fun t ↦ by
    have hx_le : Real.exp x ≤ processRunningMax (assetPrice x r σ B) t ω := by
      simpa [assetPrice_apply, logPrice_apply, hB0] using le_processRunningMax_of_mem_Icc
        (continuous_assetPrice x r σ hcont) ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ t)⟩
    rcases le_total x xbar with h | h
    · simp only [runningMaxAssetPrice_apply, max_eq_right h]
    · simp only [runningMaxAssetPrice_apply, max_eq_left h,
        max_eq_right ((Real.exp_le_exp.mpr h).trans hx_le), max_eq_right hx_le]
  rw [drawdownTime_def, drawdownTime_def]
  exact le_antisymm (hittingAfter_le_of_imp fun j h ↦ (hiff j).mpr h)
    (hittingAfter_le_of_imp fun j h ↦ (hiff j).mp h)

/-- Antitonicity of $V(x, \overline{x})$ with respect to $r$ (`arXiv:2509.00999v1`, Section 3):
$r_1 \le r_2 \implies V(x, \overline{x}; r_2) \le V(x, \overline{x}; r_1)$. -/
theorem valueFunction_anti_r {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r₁ r₂ σ K c x xbar : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hK : 0 < K) :
    valueFunction ℱ B P r₂ σ K c x xbar ≤ valueFunction ℱ B P r₁ σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  refine valueFunction_le_of_forall ℱ B P hr₂ hK σ c x xbar
    (valueFunction ℱ B P r₁ σ K c x xbar) fun τ hτ ↦ ?_
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime x xbar r₁ σ c B ω)
  have hτ' : IsStoppingTime ℱ τ' :=
    hτ.min (isStoppingTime_drawdownTime x xbar r₁ σ c hB.adapted hcont)
  have hae : stoppedPutPayoff x xbar r₂ σ K c B τ ≤ᵐ[P]
      stoppedPutPayoff x xbar r₁ σ K c B τ' := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    have hD_le := drawdownTime_mono_r x xbar r₁ r₂ σ c hcont hr ω
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def]
    cases h2 : min (τ ω) (drawdownTime x xbar r₂ σ c B ω) with
    | top =>
      rw [stoppedValueReal_top _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r₂ σ c B ω')) h2,
        ← stoppedPutPayoff_def]
      exact stoppedPutPayoff_nonneg x xbar r₁ σ K c B τ' ω
    | coe v =>
      have h1_lt : min (τ ω) (drawdownTime x xbar r₁ σ c B ω) < ⊤ :=
        (min_le_min_left _ hD_le).trans_lt (h2 ▸ WithTop.coe_lt_top v)
      obtain ⟨u, h1⟩ := WithTop.ne_top_iff_exists.mp h1_lt.ne
      have h1' : min (τ' ω) (drawdownTime x xbar r₁ σ c B ω) = (u : WithTop ℝ≥0) := by
        dsimp only [τ']; rw [min_assoc, min_self, ← h1]
      have huv : u ≤ v :=
        WithTop.coe_le_coe.mp (h1.trans_le ((min_le_min_left (τ ω) hD_le).trans_eq h2))
      rw [stoppedValueReal_coe _ (fun ω' ↦ min (τ ω') (drawdownTime x xbar r₂ σ c B ω')) h2,
        stoppedValueReal_coe _ (fun ω' ↦ min (τ' ω') (drawdownTime x xbar r₁ σ c B ω')) h1']
      rw [discountedPutPayoff_apply, discountedPutPayoff_apply]
      have hexp_le : Real.exp (-r₂ * (v : ℝ)) ≤ Real.exp (-r₁ * (u : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [u.coe_nonneg, NNReal.coe_le_coe.mpr huv])
      have hlog_le : logPrice x r₁ σ B u ω ≤ logPrice x r₂ σ B v ω := by
        rcases le_or_gt (τ ω) (drawdownTime x xbar r₁ σ c B ω) with hle | hlt
        · obtain rfl : u = v := WithTop.coe_injective (h1.trans
            ((min_eq_left hle).trans ((min_eq_left (hle.trans hD_le)).symm.trans h2)))
          simp only [logPrice_apply]; gcongr
        · let m : ℝ := max x xbar
          have hxm : x ≤ m := le_max_left x xbar
          have hu_m : drawdownTime x m r₁ σ c B ω = (u : WithTop ℝ≥0) :=
            (drawdownTime_eq_max x xbar r₁ σ c (hcont ω) hB0).symm.trans
              ((min_eq_right hlt.le).symm.trans h1.symm)
          have hv_m : (v : WithTop ℝ≥0) ≤ drawdownTime x m r₂ σ c B ω :=
            (drawdownTime_eq_max x xbar r₂ σ c (hcont ω) hB0).symm ▸ (h2 ▸ min_le_right _ _)
          rcases le_or_gt x (m - c) with hm_le | hm_gt
          · obtain rfl : u = 0 := WithTop.coe_injective
              (hu_m.symm.trans (drawdownTime_of_le x m r₁ σ c hB0 hxm hm_le))
            obtain rfl : v = 0 := le_antisymm (WithTop.coe_le_coe.mp
              (hv_m.trans_eq (drawdownTime_of_le x m r₂ σ c hB0 hxm hm_le))) zero_le
            simp only [logPrice_apply, hB0, NNReal.coe_zero, mul_zero, add_zero, le_rfl]
          · have hspec1 := (drawdownTime_spec_of_lt_top x m r₁ σ c (hcont ω) hB0 hxm hm_gt
              (hu_m ▸ WithTop.coe_lt_top u)).1
            have hspec2 := le_logPrice_of_le_drawdownTime x m r₂ σ c (hcont ω) hB0 hxm
              hm_gt.le hv_m
            have huntop : (drawdownTime x m r₁ σ c B ω).untopD 0 = u := by rw [hu_m]; rfl
            rw [huntop] at hspec1
            linarith [runningMaxLogPrice_mono x m r₁ r₂ σ (hcont ω) hr huv]
      have hpay : max (K - assetPrice x r₂ σ B v ω) 0 ≤ max (K - assetPrice x r₁ σ B u ω) 0 := by
        rw [assetPrice_apply, assetPrice_apply]
        exact max_le_max_right 0 (sub_le_sub_left (Real.exp_le_exp.mpr hlog_le) K)
      exact mul_le_mul hexp_le hpay (le_max_right _ _) (Real.exp_pos _).le
  have hint : ∀ (r' : ℝ) (hr' : 0 < r') (σ' : Ω → WithTop ℝ≥0), Measurable σ' →
      Integrable (stoppedPutPayoff x xbar r' σ K c B σ') P := fun r' hr' σ' hσ' ↦
    integrable_stoppedPutPayoff (P := P) x xbar hr' hK σ c
      (fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl) hcont hσ'
  exact (integral_mono_ae (hint r₂ hr₂ τ hτ.measurable') (hint r₁ hr₁ τ' hτ'.measurable') hae).trans
    (valueFunction_ge_expectation ℱ B P hr₁ hK σ c x xbar hτ')

private lemma scaleW_div_scaleW_eq {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y z : ℝ) :
    scaleW r σ y / scaleW r σ z =
      (Real.exp y - Real.exp (scaleGamma r σ * y)) /
        (Real.exp z - Real.exp (scaleGamma r σ * z)) := by
  rw [scaleW_def, scaleW_def]
  exact mul_div_mul_left _ _ (scaleConst_pos hr hσ).ne'

private lemma scaleW_div_scaleWDeriv_eq {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (y : ℝ) :
    scaleW r σ y / scaleWDeriv r σ y =
      (Real.exp y - Real.exp (scaleGamma r σ * y)) /
        (Real.exp y - scaleGamma r σ * Real.exp (scaleGamma r σ * y)) := by
  rw [scaleW_def, scaleWDeriv_def]
  exact mul_div_mul_left _ _ (scaleConst_pos hr hσ).ne'

private lemma scaleLambda_eq_ratio {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (d : ℝ) :
    scaleLambda r σ d =
      (Real.exp d - scaleGamma r σ * Real.exp (scaleGamma r σ * d)) /
        (Real.exp d - Real.exp (scaleGamma r σ * d)) := by
  rw [scaleLambda_def, scaleWDeriv_def, scaleW_def]
  exact mul_div_mul_left _ _ (scaleConst_pos hr hσ).ne'

private lemma scaleDelta_eq_of_scaleGamma_eq {r₁ σ₁ r₂ σ₂ d : ℝ}
    (hr₁ : 0 < r₁) (hσ₁ : 0 < σ₁) (hr₂ : 0 < r₂) (hσ₂ : 0 < σ₂)
    (hγ : scaleGamma r₁ σ₁ = scaleGamma r₂ σ₂) :
    scaleDelta r₁ σ₁ d = scaleDelta r₂ σ₂ d := by
  have hhalfC : ∀ {r σ : ℝ}, 0 < r → 0 < σ →
      (σ ^ 2 / 2) * scaleConst r σ = 1 / (1 - scaleGamma r σ) := fun hr hσ ↦ by
    have hC := scaleConst_mul_one_sub_scaleGamma hr hσ
    have h1g := (one_sub_scaleGamma_pos hr hσ).ne'
    have hσ2 := (sq_pos_of_pos hσ).ne'
    field_simp [h1g, hσ2] at hC ⊢
    linarith
  have hlam : scaleLambda r₁ σ₁ d = scaleLambda r₂ σ₂ d := by
    rw [scaleLambda_eq_ratio hr₁ hσ₁ d, scaleLambda_eq_ratio hr₂ hσ₂ d, hγ]
  have hfac : ∀ r σ : ℝ,
      (σ ^ 2 / 2) * (scaleWDeriv r σ d - (scaleLambda r σ d)⁻¹ * scaleWSecondDeriv r σ d) =
        ((σ ^ 2 / 2) * scaleConst r σ) *
          ((Real.exp d - scaleGamma r σ * Real.exp (scaleGamma r σ * d)) -
            (scaleLambda r σ d)⁻¹ *
              (Real.exp d - scaleGamma r σ ^ 2 * Real.exp (scaleGamma r σ * d))) :=
    fun r σ ↦ by rw [scaleWDeriv_def, scaleWSecondDeriv_def]; ring
  rw [scaleDelta_def, scaleDelta_def, hfac r₁ σ₁, hfac r₂ σ₂,
    hhalfC hr₁ hσ₁, hhalfC hr₂ hσ₂, hlam, hγ]

private lemma candidateValue_eq_of_scaleGamma_eq {r₁ σ₁ r₂ σ₂ : ℝ}
    (hr₁ : 0 < r₁) (hσ₁ : 0 < σ₁) (hr₂ : 0 < r₂) (hσ₂ : 0 < σ₂)
    (hγ : scaleGamma r₁ σ₁ = scaleGamma r₂ σ₂) (K c x xbar : ℝ) :
    candidateValue r₁ σ₁ K c x xbar = candidateValue r₂ σ₂ K c x xbar := by
  have hZ : ∀ y : ℝ, scaleZ r₁ σ₁ y = scaleZ r₂ σ₂ y := fun y ↦ by
    rw [scaleZ_def, scaleZ_def, hγ]
  have hWdiv : ∀ y z : ℝ, scaleW r₁ σ₁ y / scaleW r₁ σ₁ z = scaleW r₂ σ₂ y / scaleW r₂ σ₂ z :=
    fun y z ↦ by rw [scaleW_div_scaleW_eq hr₁ hσ₁, scaleW_div_scaleW_eq hr₂ hσ₂, hγ]
  have hWd : scaleW r₁ σ₁ c / scaleWDeriv r₁ σ₁ c = scaleW r₂ σ₂ c / scaleWDeriv r₂ σ₂ c := by
    rw [scaleW_div_scaleWDeriv_eq hr₁ hσ₁, scaleW_div_scaleWDeriv_eq hr₂ hσ₂, hγ]
  have ha : optimalBarrier r₁ σ₁ K c = optimalBarrier r₂ σ₂ K c := by
    rw [optimalBarrier_def, optimalBarrier_def, hWd, hγ]
  have hlam : scaleLambda r₁ σ₁ c = scaleLambda r₂ σ₂ c := by
    rw [scaleLambda_eq_ratio hr₁ hσ₁, scaleLambda_eq_ratio hr₂ hσ₂, hγ]
  have hdel : scaleDelta r₁ σ₁ c = scaleDelta r₂ σ₂ c :=
    scaleDelta_eq_of_scaleGamma_eq hr₁ hσ₁ hr₂ hσ₂ hγ
  have h1 : valueComp1 r₁ σ₁ K c x xbar = valueComp1 r₂ σ₂ K c x xbar := by
    rw [valueComp1_def, valueComp1_def]
    dsimp only
    rw [ha, hZ, hZ, hWdiv]
  have h2 : valueComp2 r₁ σ₁ K c x xbar = valueComp2 r₂ σ₂ K c x xbar := by
    rw [valueComp2_def, valueComp2_def]
    dsimp only
    rw [ha, hWdiv]
  have h3 : valueComp3 r₁ σ₁ K c xbar = valueComp3 r₂ σ₂ K c xbar := by
    rw [valueComp3_def, valueComp3_def]
    dsimp only
    rw [ha, hZ, hZ, hWdiv]
  have h4 : valueComp4 r₁ σ₁ K c xbar = valueComp4 r₂ σ₂ K c xbar := by
    rw [valueComp4_def, valueComp4_def]
    dsimp only
    rw [ha, hWdiv]
  have h5 : valueComp5 r₁ σ₁ K c = valueComp5 r₂ σ₂ K c := by
    rw [valueComp5_def, valueComp5_def]
    dsimp only
    rw [ha, hlam, hdel]
  have hcase1 : valueCase1 r₁ σ₁ K c x xbar = valueCase1 r₂ σ₂ K c x xbar := by
    rw [valueCase1_def, valueCase1_def, h1, h2, h3, h4, h5]
  have h6 : valueComp6 r₁ σ₁ K c x xbar = valueComp6 r₂ σ₂ K c x xbar := by
    rw [valueComp6_def, valueComp6_def]
    have hmul : ∀ r σ : ℝ,
        (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - xbar) =
          scaleZ r σ c * (scaleW r σ (x + c - xbar) / scaleW r σ c) := fun r σ ↦ by ring
    rw [hmul r₁ σ₁, hmul r₂ σ₂, hZ, hZ, hWdiv]
  have h7 : valueComp7 r₁ σ₁ c x xbar = valueComp7 r₂ σ₂ c x xbar := by
    rw [valueComp7_def, valueComp7_def, hWdiv]
  have h8 : valueComp8 r₁ σ₁ K c xbar = valueComp8 r₂ σ₂ K c xbar := by
    rw [valueComp8_def, valueComp8_def]
    dsimp only
    rw [hlam, hdel]
  have hcase2 : valueCase2 r₁ σ₁ K c x xbar = valueCase2 r₂ σ₂ K c x xbar := by
    rw [valueCase2_def, valueCase2_def, h6, h7, h8]
  rw [candidateValue_def, candidateValue_def, ha, hcase1, hcase2]

private lemma valueFunction_eq_max_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    (r σ K c x xbar : ℝ) :
    valueFunction ℱ B P r σ K c x xbar = valueFunction ℱ B P r σ K c x (max x xbar) := by
  have hae : ∀ τ : Ω → WithTop ℝ≥0,
      stoppedPutPayoff x xbar r σ K c B τ =ᵐ[P]
        stoppedPutPayoff x (max x xbar) r σ K c B τ := fun τ ↦ by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    have hmin : min (τ ω) (drawdownTime x xbar r σ c B ω) =
        min (τ ω) (drawdownTime x (max x xbar) r σ c B ω) := by
      rw [drawdownTime_eq_max x xbar r σ c (hcont ω) hB0]
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def, stoppedValueReal_def, stoppedValueReal_def,
      hmin]
  have hset :
      {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        v = ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P} =
      {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        v = ∫ ω, stoppedPutPayoff x (max x xbar) r σ K c B τ ω ∂P} := by
    ext v
    exact ⟨fun ⟨τ, hτ, hv⟩ ↦ ⟨τ, hτ, hv.trans (integral_congr_ae (hae τ))⟩,
      fun ⟨τ, hτ, hv⟩ ↦ ⟨τ, hτ, hv.trans (integral_congr_ae (hae τ)).symm⟩⟩
  rw [valueFunction_def, valueFunction_def, hset]

/-- Monotonicity of $V(x, \overline{x})$ with respect to $\sigma$
(`arXiv:2509.00999v1`, Section 3, Figure 4):
$\sigma_1 \le \sigma_2 \implies V(x, \overline{x}; \sigma_1) \le V(x, \overline{x}; \sigma_2)$. -/
theorem valueFunction_mono_sigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ₁ σ₂ K c x xbar : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂)
    (hK : 0 < K) (hc : 0 < c) :
    valueFunction ℱ B P r σ₁ K c x xbar ≤ valueFunction ℱ B P r σ₂ K c x xbar := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ
  let r₁ : ℝ := r * (σ₁ / σ₂) ^ 2
  have hr₁ : 0 < r₁ := mul_pos hr (sq_pos_of_pos (div_pos hσ₁ hσ₂))
  have hr₁_le : r₁ ≤ r := by
    have hdiv_le : σ₁ / σ₂ ≤ 1 := (div_le_one hσ₂).mpr hσ
    have hsq_le : (σ₁ / σ₂) ^ 2 ≤ 1 := by nlinarith [div_nonneg hσ₁.le hσ₂.le]
    dsimp only [r₁]
    nlinarith
  have hγ : scaleGamma r₁ σ₁ = scaleGamma r σ₂ := by
    rw [scaleGamma_def, scaleGamma_def]
    dsimp only [r₁]
    field (disch := positivity)
  let m : ℝ := max x xbar
  have hxm : x ≤ m := le_max_left x xbar
  calc valueFunction ℱ B P r σ₁ K c x xbar
      = valueFunction ℱ B P r σ₁ K c x m := valueFunction_eq_max_xbar hB hcont r σ₁ K c x xbar
    _ ≤ valueFunction ℱ B P r₁ σ₁ K c x m := valueFunction_anti_r hB hcont hr₁ hr₁_le hK
    _ = candidateValue r₁ σ₁ K c x m := (main_pricing_theorem hB hcont hr₁ hσ₁ hK hc hxm).1
    _ = candidateValue r σ₂ K c x m := candidateValue_eq_of_scaleGamma_eq hr₁ hσ₁ hr hσ₂ hγ K c x m
    _ = valueFunction ℱ B P r σ₂ K c x m := (main_pricing_theorem hB hcont hr hσ₂ hK hc hxm).1.symm
    _ = valueFunction ℱ B P r σ₂ K c x xbar :=
        (valueFunction_eq_max_xbar hB hcont r σ₂ K c x xbar).symm

/-- Monotonicity of $V(x, \overline{x})$ with respect to $c$ (`arXiv:2509.00999v1`, Section 3):
$c_1 \le c_2 \implies V(x, \overline{x}; c_1) \le V(x, \overline{x}; c_2)$. -/
theorem valueFunction_mono_c {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c₁ c₂ x xbar : ℝ} (hr : 0 < r) (hK : 0 < K) (hc : c₁ ≤ c₂) :
    valueFunction ℱ B P r σ K c₁ x xbar ≤ valueFunction ℱ B P r σ K c₂ x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine valueFunction_le_of_forall ℱ B P hr hK σ c₁ x xbar
    (valueFunction ℱ B P r σ K c₂ x xbar) fun τ hτ ↦ ?_
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime x xbar r σ c₁ B ω)
  have heq : stoppedPutPayoff x xbar r σ K c₁ B τ = stoppedPutPayoff x xbar r σ K c₂ B τ' := by
    ext ω
    have hD_le : drawdownTime x xbar r σ c₁ B ω ≤ drawdownTime x xbar r σ c₂ B ω := by
      rw [drawdownTime_def, drawdownTime_def]
      exact hittingAfter_le_of_imp fun j hj ↦
        Set.mem_Ici.mpr ((Real.exp_le_exp.mpr hc).trans (Set.mem_Ici.mp hj))
    rw [stoppedPutPayoff_def, stoppedPutPayoff_def, stoppedValueReal_def, stoppedValueReal_def,
      show min (τ ω) (drawdownTime x xbar r σ c₁ B ω) =
        min (τ' ω) (drawdownTime x xbar r σ c₂ B ω) from by dsimp only [τ']; rw [min_assoc,
          min_eq_left hD_le]]
  rw [heq]
  exact valueFunction_ge_expectation ℱ B P hr hK σ c₂ x xbar
    (hτ.min (isStoppingTime_drawdownTime x xbar r σ c₁ hB.adapted hcont))

/-- Immediate stopping when $x \le \overline{x} - c$: $V(x, \overline{x}) = (K - e^x)^+$. -/
theorem valueFunction_eq_payoff_of_le_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxc : x ≤ xbar - c) :
    valueFunction ℱ B P r σ K c x xbar = max (K - Real.exp x) 0 := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  split_ifs <;> first | rfl | linarith

/-- Immediate stopping below the optimal downward barrier $a^*$:
when $x \le \overline{x}$ and $x \le a^*$, $V(x, \overline{x}) = (K - e^x)^+$
(`arXiv:2509.00999v1`, Section 3, Figure 2). -/
theorem valueFunction_eq_payoff_of_le_optimalBarrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxx : x ≤ xbar) (hxa : x ≤ optimalBarrier r σ K c) :
    valueFunction ℱ B P r σ K c x xbar = max (K - Real.exp x) 0 := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1,
    candidateValue_eq_payoff_iff hr hσ hK hc hxx, optimalBoundaryFn_def]
  split_ifs
  · exact le_max_of_le_left hxa
  · exact hxx

/-- Vanishing of $V(x, \overline{x})$ when $\log K + c \le \overline{x}$ and
$\log K \le x \le \overline{x}$. -/
theorem valueFunction_eq_zero_of_log_add_le_xbar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (hxbar : Real.log K + c ≤ xbar) (hxk : Real.log K ≤ x) (hxx : x ≤ xbar) :
    valueFunction ℱ B P r σ K c x xbar = 0 := by
  rw [(main_pricing_theorem hB hcont hr hσ hK hc hxx).1, candidateValue_def]
  have hKx : K ≤ Real.exp x := by rw [← Real.exp_log hK, Real.exp_le_exp]; exact hxk
  split_ifs <;>
    first | exact max_eq_right (sub_nonpos.mpr hKx)
          | linarith [optimalBarrier_lt_log hr hσ hK hc]

/-- Global continuity of the value function $V(x, \overline{x})$ on the continuation domain
$\mathcal{D} = \{(x, \overline{x}) \in \mathbb{R}^2 : x \le \overline{x}\}$
(`arXiv:2509.00999v1`, Section 3, Figure 2). -/
theorem continuousOn_valueFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ valueFunction ℱ B P r σ K c p.1 p.2) continuationDomain :=
  (continuousOn_candidateValue hr hσ hK hc).congr fun _ hp ↦
    (main_pricing_theorem hB hcont hr hσ hK hc (mem_continuationDomain.mp hp)).1

/-- Smooth-paste tangency of the value function at the optimal downward barrier $x = a^*$
when $a^* < \overline{x} < a^* + c$:
$\frac{\partial V}{\partial x}(a^*, \overline{x}) = -e^{a^*}$
(`arXiv:2509.00999v1`, Section 3, Figure 1). -/
theorem hasDerivAt_valueFunction_at_optimalBarrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c)
    (ha_lt : optimalBarrier r σ K c < xbar)
    (hxbar : xbar < optimalBarrier r σ K c + c) :
    HasDerivAt (fun x ↦ valueFunction ℱ B P r σ K c x xbar)
      (-Real.exp (optimalBarrier r σ K c)) (optimalBarrier r σ K c) := by
  let a : ℝ := optimalBarrier r σ K c
  have hval_a : valueFunction ℱ B P r σ K c a xbar = K - Real.exp a := by
    rw [valueFunction_eq_payoff_of_le_optimalBarrier hB hcont hr hσ hK hc ha_lt.le le_rfl,
      max_eq_left (sub_nonneg.mpr (exp_optimalBarrier_lt hr hσ hK hc).le)]
  have hleft : HasDerivWithinAt (fun x ↦ valueFunction ℱ B P r σ K c x xbar)
      (-Real.exp a) (Iic a) a := by
    have hd : HasDerivAt (fun x ↦ K - Real.exp x) (-Real.exp a) a := by
      have h1 := (hasDerivAt_const a K).sub (Real.hasDerivAt_exp a)
      rwa [zero_sub] at h1
    refine hd.hasDerivWithinAt.congr (fun x hx ↦ ?_) hval_a
    have hxa : x ≤ a := mem_Iic.mp hx
    rw [valueFunction_eq_payoff_of_le_optimalBarrier hB hcont hr hσ hK hc (hxa.trans ha_lt.le) hxa,
      max_eq_left (sub_nonneg.mpr ((Real.exp_le_exp.mpr hxa).trans
        (exp_optimalBarrier_lt hr hσ hK hc).le))]
  have hright : HasDerivWithinAt (fun x ↦ valueFunction ℱ B P r σ K c x xbar)
      (-Real.exp a) (Ici a) a := by
    have hd : HasDerivWithinAt (fun x ↦ valueCase1 r σ K c x xbar) (-Real.exp a) (Ici a) a :=
      (hasDerivAt_valueCase1_at_optimalBarrier hr hσ hK hc ha_lt.ne').hasDerivWithinAt
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha_lt), self_mem_nhdsWithin] with
        x hx_lt hx_ge
      have hxa : a ≤ x := mem_Ici.mp hx_ge
      have hxx : x ≤ xbar := (mem_Iio.mp hx_lt).le
      rcases hxa.eq_or_lt with rfl | hax
      · rw [hval_a, valueCase1_at_optimalBarrier hr hσ hK hc ha_lt.ne']
      · exact main_pricing_theorem_case1 hB hcont hr hσ hK hc hax hxx hxbar
    · rw [hval_a, valueCase1_at_optimalBarrier hr hσ hK hc ha_lt.ne']
  have hunion := hleft.union hright
  rw [Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

end ValueFunctionComparativeStatics

/-! ### 3. Non-Vacuous Canonical Wiener-Space Witness -/

section Witness

/-- Non-vacuous canonical Wiener-space instantiation of all comparative statics, continuity,
smooth-paste, and boundary theorems on `(gluedWienerProcess, levyCiesielskiStdMeasure)`. -/
theorem exists_wiener_space_comparative_statics_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFilteredPreBrownianReal ℱ B P ∧ (∀ ω, Continuous (B · ω)) ∧
      (∀ {r₁ r₂ σ K c x xbar : ℝ}, 0 < r₁ → r₁ ≤ r₂ → 0 < K →
        valueFunction ℱ B P r₂ σ K c x xbar ≤ valueFunction ℱ B P r₁ σ K c x xbar) ∧
      (∀ {r σ₁ σ₂ K c x xbar : ℝ}, 0 < r → 0 < σ₁ → σ₁ ≤ σ₂ → 0 < K → 0 < c →
        valueFunction ℱ B P r σ₁ K c x xbar ≤ valueFunction ℱ B P r σ₂ K c x xbar) ∧
      (∀ {r σ K c₁ c₂ x xbar : ℝ}, 0 < r → 0 < K → c₁ ≤ c₂ →
        valueFunction ℱ B P r σ K c₁ x xbar ≤ valueFunction ℱ B P r σ K c₂ x xbar) ∧
      (∀ {r σ K c x xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c → x ≤ xbar → x ≤ xbar - c →
        valueFunction ℱ B P r σ K c x xbar = max (K - Real.exp x) 0) ∧
      (∀ {r σ K c x xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        x ≤ xbar → x ≤ optimalBarrier r σ K c →
        valueFunction ℱ B P r σ K c x xbar = max (K - Real.exp x) 0) ∧
      (∀ {r σ K c x xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        Real.log K + c ≤ xbar → Real.log K ≤ x → x ≤ xbar →
        valueFunction ℱ B P r σ K c x xbar = 0) ∧
      (∀ {r σ K c : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        ContinuousOn (fun p : ℝ × ℝ ↦ valueFunction ℱ B P r σ K c p.1 p.2)
          continuationDomain) ∧
      (∀ {r σ K c xbar : ℝ}, 0 < r → 0 < σ → 0 < K → 0 < c →
        optimalBarrier r σ K c < xbar → xbar < optimalBarrier r σ K c + c →
        HasDerivAt (fun x ↦ valueFunction ℱ B P r σ K c x xbar)
          (-Real.exp (optimalBarrier r σ K c)) (optimalBarrier r σ K c)) ∧
      optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) <
        optimalBarrier (1 / 5) (1 / 5) 100 (Real.log (6 / 5)) ∧
      optimalBarrier (1 / 10) (1 / 4) 100 (Real.log (6 / 5)) <
        optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) ∧
      (optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) < Real.log 100 ∧
        Real.log 100 <
          optimalBarrier (1 / 10) (1 / 5) 100 (Real.log (6 / 5)) + Real.log (6 / 5)) := by
  let hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hB :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
      hB_meas
  have hc : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, Filtration.natural gluedWienerProcess hB_meas,
    gluedWienerProcess, levyCiesielskiStdMeasure, hB, continuous_gluedWienerProcess,
    fun hr₁ hr hK ↦ valueFunction_anti_r hB continuous_gluedWienerProcess hr₁ hr hK,
    fun hr hσ₁ hσ hK hc' ↦
      valueFunction_mono_sigma hB continuous_gluedWienerProcess hr hσ₁ hσ hK hc',
    fun hr hK hc' ↦ valueFunction_mono_c hB continuous_gluedWienerProcess hr hK hc',
    fun hr hσ hK hc' hxx hxc ↦
      valueFunction_eq_payoff_of_le_sub hB continuous_gluedWienerProcess hr hσ hK hc' hxx hxc,
    fun hr hσ hK hc' hxx hxa ↦ valueFunction_eq_payoff_of_le_optimalBarrier
      hB continuous_gluedWienerProcess hr hσ hK hc' hxx hxa,
    fun hr hσ hK hc' hxbar hxk hxx ↦ valueFunction_eq_zero_of_log_add_le_xbar
      hB continuous_gluedWienerProcess hr hσ hK hc' hxbar hxk hxx,
    fun hr hσ hK hc' ↦ continuousOn_valueFunction hB continuous_gluedWienerProcess hr hσ hK hc',
    fun hr hσ hK hc' ha_lt hxbar ↦ hasDerivAt_valueFunction_at_optimalBarrier
      hB continuous_gluedWienerProcess hr hσ hK hc' ha_lt hxbar,
    optimalBarrier_strictMono_r (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc,
    optimalBarrier_strictAnti_sigma (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc,
    ⟨optimalBarrier_lt_log (by norm_num) (by norm_num) (by norm_num) hc,
      benchmark_log_100_lt_optimalBarrier_add⟩⟩

end Witness

end Papers.arxiv_2509_00999
