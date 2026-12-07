module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_26303.Defs
public import Papers.arxiv_2510_26303.FixedPoint
public import Papers.arxiv_2510_26303.ApproxAdam
public import Papers.arxiv_2510_26303.AdamProxy
public import Papers.arxiv_2510_26303.Signum

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2510_26303.IncAdamApprox
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Compiling counterexamples on `EuclideanSpace ℝ (Fin d)` for all eight compiled-source discrepancies
in `arXiv:2510.26303v3`, together with joint non-vacuity witnesses (`nonvacuity_sr_dataset`,
`nonvacuity_shiftedDiag_fixed_pt`, `nonvacuity_signum`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Shared Auxiliary Helpers -/

private theorem minMargin_eq_of_le {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {m : ℝ} (i₀ : Fin N) (heq : ⟪u, x i₀⟫_ℝ = m)
    (hle : ∀ i : Fin N, m ≤ ⟪u, x i⟫_ℝ) : minMargin x u = m :=
  minMargin_def x u ▸ le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq heq)
    (Finset.le_inf' _ _ fun i _ ↦ hle i)
private theorem isAdmissibleLR_of_equiv_polyLR {η : ℕ → ℝ} {a cL cU : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hcL : 0 < cL) (hcU : 0 < cU) (hanti : Antitone η)
    (hlo : ∀ t, cL * polyLR a t ≤ η t) (hhi : ∀ t, η t ≤ cU * polyLR a t) :
    IsAdmissibleLR η := by
  obtain ⟨hb_pos, _, hb_div, hb_zero, hb_ema⟩ :=
    (isAdmissibleLR_def (polyLR a)).mp (isAdmissibleLR_polyLR ha0 ha1)
  rw [isAdmissibleLR_def]
  refine ⟨fun t ↦ (mul_pos hcL (hb_pos t)).trans_le (hlo t), hanti,
    tendsto_atTop_mono (fun T ↦ by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hlo t)
      (hb_div.const_mul_atTop hcL),
    squeeze_zero (fun t ↦ (mul_pos hcL (hb_pos t)).le.trans (hlo t)) hhi
      (by simpa using hb_zero.const_mul cU), fun β hβ c₁ hc₁ ↦ ?_⟩
  obtain ⟨t₁, c₂, hc₂, hbd⟩ := hb_ema β hβ (c₁ * cU) (mul_pos hc₁ hcU)
  refine ⟨t₁, c₂ / cL, div_pos hc₂ hcL, fun t ht ↦ ?_⟩
  have hsum : ∑ τ ∈ Finset.range (t + 1),
      β ^ τ * (Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) ≤
      ∑ τ ∈ Finset.range (t + 1),
        β ^ τ * (Real.exp (c₁ * cU * ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ')) - 1) :=
    Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hhi _) hc₁.le).trans_eq
          (by rw [← Finset.mul_sum, mul_assoc])) 1) (pow_nonneg hβ.1.le τ)
  exact (hsum.trans (hbd t ht)).trans <| by
    rw [show c₂ * polyLR a t = (c₂ / cL) * (cL * polyLR a t) by field_simp [hcL.ne']]
    exact mul_le_mul_of_nonneg_left (hlo t) (div_pos hc₂ hcL).le
private theorem tendsto_euclid_of_coord {d : ℕ} {ι : Type*} {l : Filter ι}
    {f : ι → EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin d, Tendsto (fun i ↦ f i k) l (𝓝 (a k))) : Tendsto f l (𝓝 a) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto (WithLp.ofLp a)).comp
    (tendsto_pi_nhds.mpr h)
private theorem inc_eq_det_of_const {N d : ℕ} [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, x i = x 0) (η : ℕ → ℝ) (β₁ β₂ : ℝ) (t : ℕ) :
    incAdamW .exp x η β₁ β₂ 0 t = detAdamW .exp x η β₁ β₂ 0 t ∧
    incAdamM .exp x η β₁ β₂ 0 t = detAdamM .exp x η β₁ β₂ 0 t ∧
    incAdamV .exp x η β₁ β₂ 0 t = detAdamV .exp x η β₁ β₂ 0 t := by
  have hgrad : ∀ (i : Fin N) (w : EuclideanSpace ℝ (Fin d)),
      sampleGrad .exp x i w = empGrad .exp x w := fun i w ↦ by
    rw [empGrad_def]
    simp_rw [show ∀ j : Fin N, sampleGrad .exp x j w = sampleGrad .exp x i w from fun j ↦ by
      ext k; rw [sampleGrad_apply, sampleGrad_apply, hx j, hx i]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_smul]
  induction t with
  | zero => exact ⟨by rw [incAdamW_zero, detAdamW_zero],
      by rw [incAdamM_zero, detAdamM_zero, hgrad], by rw [incAdamV_zero, detAdamV_zero, hgrad]⟩
  | succ t ih =>
    have hw : incAdamW .exp x η β₁ β₂ 0 (t + 1) = detAdamW .exp x η β₁ β₂ 0 (t + 1) := by
      rw [incAdamW_succ, detAdamW_succ, ih.1, ih.2.1, ih.2.2]
    exact ⟨hw, by rw [incAdamM_succ, detAdamM_succ, ih.2.1, hw, hgrad],
      by rw [incAdamV_succ, detAdamV_succ, ih.2.2, hw, hgrad]⟩
private theorem isL2MaxMarginDir_of_bound {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {m : ℝ}
    (hu : ‖u‖ ≤ 1) (hmin : minMargin x u = m)
    (hub : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 → minMargin x v ≤ m) :
    IsL2MaxMarginDir x u := by
  have hmem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hbd : ∀ y ∈ minMargin x '' Metric.closedBall 0 1, y ≤ m := by
    rintro _ ⟨v, hv, rfl⟩; exact hub v (by rwa [Metric.mem_closedBall, dist_zero_right] at hv)
  have hmax : l2MaxMargin x = m := l2MaxMargin_def x ▸
    le_antisymm (csSup_le ⟨m, ⟨u, hmem, hmin⟩⟩ hbd) (le_csSup ⟨m, hbd⟩ ⟨u, hmem, hmin⟩)
  rw [isL2MaxMarginDir_iff]; exact ⟨hu, hmin.trans hmax.symm⟩
private theorem lInfMaxMargin_eq_of_bound {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {m : ℝ}
    (hu : lInfNorm u ≤ 1) (hmin : minMargin x u = m)
    (hub : ∀ v : EuclideanSpace ℝ (Fin d), lInfNorm v ≤ 1 → minMargin x v ≤ m) :
    lInfMaxMargin x = m :=
  lInfMaxMargin_def x ▸ le_antisymm
    (csSup_le ⟨m, ⟨u, hu, hmin⟩⟩ fun _ ⟨v, hv, he⟩ ↦ he ▸ hub v hv)
    (le_csSup ⟨m, fun _ ⟨v, hv, he⟩ ↦ he ▸ hub v hv⟩ ⟨u, hu, hmin⟩)
private theorem tendsto_coord {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d)} (h : Tendsto f atTop (𝓝 a)) (k : Fin d) :
    Tendsto (fun t ↦ f t k) atTop (𝓝 (a k)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto a).comp h

/-! ### 1. Discrepancy 1: Update Bound Requires Strict $\beta_1^2 < \beta_2$ -/

/-- Counterexample dataset $N = d = 1$, $x_0 = (-1)$ for the $\beta_1^2 = \beta_2$ boundary
of the Adam coordinatewise update bound. -/
def updateBoundData : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
/-- Step-size schedule $\eta_t = \sqrt{3} \log 2 / \sqrt{t + 1}$ yielding exact closed-form
Adam iterates at $\beta_1 = 1/2$, $\beta_2 = 1/4$. -/
noncomputable def updateBoundLR (t : ℕ) : ℝ :=
  (Real.sqrt 3 * Real.log 2) / Real.sqrt ((t : ℝ) + 1)
theorem updateBoundLR_def (t : ℕ) :
    updateBoundLR t = (Real.sqrt 3 * Real.log 2) / Real.sqrt ((t : ℝ) + 1) := by rfl
private theorem sqrt_three_fourths_pow (t : ℕ) :
    Real.sqrt ((3 / 4 : ℝ) * ((t : ℝ) + 1) * (4 : ℝ)⁻¹ ^ t) =
      (Real.sqrt 3 / 2) * Real.sqrt ((t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t := by
  rw [show (4 : ℝ)⁻¹ ^ t = ((2 : ℝ)⁻¹ ^ t) ^ 2 by rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq (by positivity)]
private theorem updateBound_det_closed (t : ℕ) :
    let w := detAdamW .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let m := detAdamM .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let v := detAdamV .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    w t 0 = -(t : ℝ) * Real.log 2 ∧ m t 0 = (1 / 2 : ℝ) * ((t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t ∧
    v t 0 = (3 / 4 : ℝ) * ((t : ℝ) + 1) * (4 : ℝ)⁻¹ ^ t := by
  intro w m v
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 1),
      empGrad .exp updateBoundData u 0 = Real.exp (u 0) := fun u ↦ by
    rw [empGrad_def, Fin.sum_univ_one]; simp only [Nat.cast_one, inv_one, one_smul,
      sampleGrad_apply, SurrogateLoss.deriv_exp, inner_eq_sum, Fin.sum_univ_one]
    change -Real.exp (-(u 0 * (-1))) * (-1) = Real.exp (u 0); ring_nf
  induction t with
  | zero => exact ⟨by simp [w],
      by dsimp [m]; rw [detAdamM_zero, PiLp.smul_apply, smul_eq_mul, hgrad]; simp; norm_num,
      by dsimp [v]; rw [detAdamV_zero, PiLp.smul_apply, smul_eq_mul, entrySq_apply, hgrad]
         norm_num⟩
  | succ t ih =>
    have hstep : updateBoundLR t * (m t 0 / Real.sqrt (v t 0)) = Real.log 2 := by
      rw [ih.2.1, ih.2.2, sqrt_three_fourths_pow, updateBoundLR_def]
      field_simp [(by positivity : Real.sqrt 3 ≠ 0),
        (by positivity : Real.sqrt ((t : ℝ) + 1) ≠ 0), (by positivity : (2 : ℝ)⁻¹ ^ t ≠ 0)]
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]
    have hw : w (t + 1) 0 = -((t + 1 : ℕ) : ℝ) * Real.log 2 := by
      dsimp [w]; rw [detAdamW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        entryDivSqrt_apply, hstep, ih.1]; push_cast; ring
    have hg : empGrad .exp updateBoundData (w (t + 1)) 0 = (2 : ℝ)⁻¹ ^ (t + 1) := by
      rw [hgrad, hw, show -((t + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ)⁻¹ ^ (t + 1)) by
        rw [Real.log_pow, Real.log_inv]; ring, Real.exp_log (by positivity)]
    exact ⟨hw,
      by dsimp [m]; rw [detAdamM_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
           smul_eq_mul, smul_eq_mul, ih.2.1, hg, pow_succ]; push_cast; ring,
      by dsimp [v]; rw [detAdamV_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
           smul_eq_mul, smul_eq_mul, entrySq_apply, ih.2.2, hg, pow_succ (4 : ℝ)⁻¹ t,
           show ((2 : ℝ)⁻¹ ^ (t + 1)) ^ 2 = (4 : ℝ)⁻¹ ^ t * (4 : ℝ)⁻¹ by
             rw [← pow_mul, mul_comm (t + 1) 2, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num,
               pow_succ]]; push_cast; ring⟩

/-- At the boundary $\beta_1^2 = \beta_2$ ($\beta_1 = 1/2, \beta_2 = 1/4$), the moment ratio
$m_t[0] / \sqrt{v_t[0]} = \sqrt{t + 1} / \sqrt{3}$ grows without bound for both `Det-Adam` and
`Inc-Adam` under an admissible learning rate schedule on linearly separable nonzero-coordinate
data, refuting a finite uniform upper bound without strict $\beta_1^2 < \beta_2$. -/
theorem erratum_update_bound_counterexample :
    let wD := detAdamW .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let mD := detAdamM .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let vD := detAdamV .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let wI := incAdamW .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let mI := incAdamM .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    let vI := incAdamV .exp updateBoundData updateBoundLR (1 / 2) (1 / 4) 0
    IsLinearlySeparable updateBoundData ∧ HasNonzeroCoords updateBoundData ∧
    IsAdmissibleLR updateBoundLR ∧ HasAsymptoticLRRatio updateBoundLR ∧
    ((1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ)) ∧
    (∀ t : ℕ, wD t 0 = -(t : ℝ) * Real.log 2 ∧
      mD t 0 = (1 / 2 : ℝ) * ((t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t ∧
      vD t 0 = (3 / 4 : ℝ) * ((t : ℝ) + 1) * (4 : ℝ)⁻¹ ^ t ∧
      wI t 0 = wD t 0 ∧ mI t 0 = mD t 0 ∧ vI t 0 = vD t 0) ∧
    (∀ α : ℝ, ∃ t : ℕ, 0 < vD t 0 ∧ α * Real.sqrt (vD t 0) < mD t 0 ∧
      α * Real.sqrt (vI t 0) < mI t 0) := by
  intro wD mD vD wI mI vI
  have hc_pos : 0 < Real.sqrt 3 * Real.log 2 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.log_pos (by norm_num))
  have hpoly : ∀ t : ℕ, polyLR (1 / 2) t = (Real.sqrt ((t : ℝ) + 2))⁻¹ := fun t ↦ by
    rw [polyLR_apply, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hadm : IsAdmissibleLR updateBoundLR := isAdmissibleLR_of_equiv_polyLR (a := 1 / 2)
    (cL := Real.sqrt 3 * Real.log 2) (cU := Real.sqrt 2 * (Real.sqrt 3 * Real.log 2))
    (by norm_num) (by norm_num) hc_pos (by positivity)
    (fun s t hst ↦ div_le_div_of_nonneg_left hc_pos.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hst 1)))
    (fun t ↦ by
      rw [updateBoundLR_def, hpoly, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hc_pos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith)))
    (fun t ↦ by
      rw [updateBoundLR_def, hpoly, mul_comm (Real.sqrt 2), mul_assoc, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) t]))
  have hrat : HasAsymptoticLRRatio updateBoundLR := by
    rw [hasAsymptoticLRRatio_iff]
    have hsq : Tendsto (fun t : ℕ ↦ Real.sqrt (1 - ((t : ℝ) + 2)⁻¹)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp
        (by simpa using tendsto_const_nhds.sub (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          tendsto_const_nhds).inv_tendsto_atTop))
    refine hsq.congr fun t ↦ Eq.symm ?_
    rw [updateBoundLR_def, updateBoundLR_def, div_div_div_eq,
      mul_comm (Real.sqrt (((t + 1 : ℕ) : ℝ) + 1)), mul_div_mul_left _ _ hc_pos.ne',
      ← Real.sqrt_div (by positivity)]
    congr 1; push_cast; field_simp [(by positivity : (t : ℝ) + 2 ≠ 0)]; ring
  have hinc := fun t ↦ inc_eq_det_of_const (x := updateBoundData) (fun _ ↦ rfl) updateBoundLR
    (1 / 2) (1 / 4) t
  refine ⟨(isLinearlySeparable_iff _).mpr ⟨WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)), fun _ ↦ by
      rw [inner_eq_sum, Fin.sum_univ_one]; change (-1 : ℝ) * (-1) > 0; norm_num⟩,
    (hasNonzeroCoords_iff _).mpr fun _ _ ↦ by change (-1 : ℝ) ≠ 0; norm_num,
    hadm, hrat, by norm_num, fun t ↦ ?_, fun α ↦ ?_⟩
  · have hc := updateBound_det_closed t
    exact ⟨hc.1, hc.2.1, hc.2.2, congrArg (· 0) (hinc t).1,
      congrArg (· 0) (hinc t).2.1, congrArg (· 0) (hinc t).2.2⟩
  · let t : ℕ := ⌈3 * (max α 0) ^ 2⌉₊; have hdet := updateBound_det_closed t
    have hlt : α * Real.sqrt (vD t 0) < mD t 0 := by
      rw [hdet.2.1, hdet.2.2, sqrt_three_fourths_pow]
      have hα_lt : α * Real.sqrt 3 < Real.sqrt ((t : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_right (le_max_left α 0) (Real.sqrt_nonneg 3)).trans_lt <|
          (Real.sqrt_sq (mul_nonneg (le_max_right α 0) (Real.sqrt_nonneg 3))).symm ▸
            Real.sqrt_lt_sqrt (sq_nonneg _) (by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
              linarith [(Nat.le_ceil (3 * (max α 0) ^ 2)).trans_lt (lt_add_one (t : ℝ))])
      have hmul := mul_lt_mul_of_pos_right hα_lt
        (show 0 < Real.sqrt ((t : ℝ) + 1) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ t) by positivity)
      rw [show α * (Real.sqrt 3 / 2 * Real.sqrt ((t : ℝ) + 1) * (2 : ℝ)⁻¹ ^ t) =
        α * Real.sqrt 3 * (Real.sqrt ((t : ℝ) + 1) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ t)) by ring]
      exact hmul.trans_eq (by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]; ring)
    refine ⟨t, by rw [hdet.2.2]; positivity, hlt, ?_⟩
    rwa [congrArg (· 0) (hinc t).2.1, congrArg (· 0) (hinc t).2.2]

/-! ### 2. Discrepancy 2: Epoch-Wise `Inc-Adam` Requires $\eta_{t+1} / \eta_t \to 1$ -/

/-- Counterexample dataset $N = 2, d = 1$, $x_0 = x_1 = (1)$ used for step-size ratio and
`AdamProxy` scaling counterexamples. -/
def constOneData2 : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private theorem constOneData2_sep_nz :
    IsLinearlySeparable constOneData2 ∧ HasNonzeroCoords constOneData2 :=
  ⟨(isLinearlySeparable_iff _).mpr ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun _ ↦ by
      rw [inner_eq_sum, Fin.sum_univ_one]; change (1 : ℝ) * 1 > 0; norm_num⟩,
    (hasNonzeroCoords_iff _).mpr fun _ _ ↦ by change (1 : ℝ) ≠ 0; norm_num⟩
/-- Dyadic block endpoints $T_0 = 0$, $T_{m+1} = T_m + 4^m$ (so $3 T_m + 1 = 4^m$). -/
def dyadicT : ℕ → ℕ
  | 0 => 0
  | m + 1 => dyadicT m + 4 ^ m
private theorem dyadicT_formula (m : ℕ) : 3 * dyadicT m + 1 = 4 ^ m := by
  induction m with | zero => simp [dyadicT] | succ m ih => simp only [dyadicT, pow_succ]; omega
private theorem dyadicT_strictMono : StrictMono dyadicT :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have : 0 < 4 ^ m := pow_pos (by norm_num) m; simp only [dyadicT]; omega
private theorem exists_lt_dyadicT (t : ℕ) : ∃ m : ℕ, t < dyadicT (m + 1) :=
  ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (dyadicT_strictMono.id_le (t + 1))⟩
/-- Index of the dyadic block containing step $t$, uniquely satisfying
$T_{\mathrm{idx}(t)} \le t < T_{\mathrm{idx}(t) + 1}$. -/
noncomputable def dyadicIdx (t : ℕ) : ℕ := Nat.find (exists_lt_dyadicT t)
private theorem dyadicIdx_spec (t : ℕ) :
    dyadicT (dyadicIdx t) ≤ t ∧ t < dyadicT (dyadicIdx t + 1) := by
  refine ⟨?_, Nat.find_spec (exists_lt_dyadicT t)⟩
  cases h : dyadicIdx t with
  | zero => simp [dyadicT]
  | succ m =>
    have := Nat.find_min (exists_lt_dyadicT t)
      (show m < Nat.find (exists_lt_dyadicT t) by rw [← dyadicIdx, h]; omega); omega
private theorem dyadicIdx_eq_of_mem {t m : ℕ} (hlo : dyadicT m ≤ t) (hhi : t < dyadicT (m + 1)) :
    dyadicIdx t = m := by
  have ⟨h1, h2⟩ := dyadicIdx_spec t; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := dyadicT_strictMono.monotone (show dyadicIdx t + 1 ≤ m by omega); omega
  · have := dyadicT_strictMono.monotone (show m + 1 ≤ dyadicIdx t by omega); omega
/-- Piecewise-constant dyadic learning rate $\eta_t = 2^{-m}$ for $T_m \le t < T_{m+1}$. -/
noncomputable def dyadicLR (t : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ dyadicIdx t
theorem dyadicLR_def (t : ℕ) : dyadicLR t = (2 : ℝ)⁻¹ ^ dyadicIdx t := by rfl
private theorem dyadicLR_isAdmissible : IsAdmissibleLR dyadicLR := by
  have hanti : Antitone dyadicLR := fun s t hst ↦ by
    rw [dyadicLR_def, dyadicLR_def]
    have ⟨hs1, hs2⟩ := dyadicIdx_spec s; have ⟨ht1, ht2⟩ := dyadicIdx_spec t
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    by_contra hlt; push Not at hlt
    have := dyadicT_strictMono.monotone (show dyadicIdx t + 1 ≤ dyadicIdx s by omega); omega
  have hbounds : ∀ t : ℕ, (1 / Real.sqrt 3) * polyLR (1 / 2) t ≤ dyadicLR t ∧
      dyadicLR t ≤ (2 * Real.sqrt 2) * polyLR (1 / 2) t := fun t ↦ by
    have ⟨hlo, hhi⟩ := dyadicIdx_spec t; set m := dyadicIdx t
    have hsq4 : ∀ n : ℕ, Real.sqrt ((4 : ℝ) ^ n) = (2 : ℝ) ^ n := fun n ↦ by
      rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    have h2lo : (2 : ℝ) ^ m ≤ Real.sqrt (3 * (t : ℝ) + 1) := hsq4 m ▸ Real.sqrt_le_sqrt (by
      exact_mod_cast (dyadicT_formula m ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlo) 1))
    have h2hi : Real.sqrt (3 * (t : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := hsq4 (m + 1) ▸
      Real.sqrt_le_sqrt (by exact_mod_cast (dyadicT_formula (m + 1) ▸
        (by omega : 3 * t + 1 ≤ 3 * dyadicT (m + 1) + 1)))
    rw [dyadicLR_def, polyLR_apply, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_pow]
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_inv, div_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith [(Real.sqrt_le_sqrt (by linarith : 3 * (t : ℝ) + 1 ≤ 3 * ((t : ℝ) + 2))).trans_eq
        (Real.sqrt_mul (by norm_num) _)]
    · rw [← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : Real.sqrt ((t : ℝ) + 2) ≤ Real.sqrt 2 * Real.sqrt (3 * (t : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) t])
      rw [pow_succ'] at h2hi; nlinarith [Real.sqrt_nonneg 2]
  exact isAdmissibleLR_of_equiv_polyLR (a := 1 / 2) (cL := 1 / Real.sqrt 3)
    (cU := 2 * Real.sqrt 2) (by norm_num) (by norm_num) (by positivity) (by positivity) hanti
    (fun t ↦ (hbounds t).1) (fun t ↦ (hbounds t).2)
private def dyadicJumpEpoch (m : ℕ) : ℕ := (dyadicT (m + 1) - 1) / 2
private theorem dyadicJumpEpoch_odd (m : ℕ) : 2 * dyadicJumpEpoch m + 1 = dyadicT (m + 1) := by
  dsimp only [dyadicJumpEpoch]; have := dyadicT_formula (m + 1)
  obtain ⟨q, hq⟩ : 2 ∣ 4 ^ (m + 1) := by rw [pow_succ]; exact dvd_mul_of_dvd_right (by decide) _
  omega
private theorem dyadicJumpEpoch_tendsto : Tendsto dyadicJumpEpoch atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by
    have h4 : ∀ n : ℕ, 6 * n + 4 ≤ 4 ^ (n + 1) := fun n ↦ by
      induction n with | zero => norm_num | succ k ih => rw [pow_succ]; omega
    have := dyadicT_formula (m + 1); have := dyadicJumpEpoch_odd m; have := h4 m; omega⟩
private theorem dyadicLR_jumpEpoch_even (m : ℕ) :
    dyadicLR (dyadicJumpEpoch m * 2) = (2 : ℝ)⁻¹ ^ m := by
  rw [dyadicLR_def]; have := dyadicJumpEpoch_odd m
  have hlt : dyadicT m < dyadicT (m + 1) := dyadicT_strictMono (Nat.lt_succ_self m)
  rw [dyadicIdx_eq_of_mem (m := m) (by omega) (by omega)]
private theorem dyadicLR_jumpEpoch_odd (m : ℕ) :
    dyadicLR (dyadicJumpEpoch m * 2 + 1) = (1 / 2 : ℝ) * dyadicLR (dyadicJumpEpoch m * 2) := by
  rw [dyadicLR_jumpEpoch_even m, dyadicLR_def]; have := dyadicJumpEpoch_odd m
  have hlt : dyadicT (m + 1) < dyadicT (m + 1 + 1) :=
    dyadicT_strictMono (Nat.lt_succ_self (m + 1))
  rw [dyadicIdx_eq_of_mem (m := m + 1) (by omega) (by omega), pow_succ']; norm_num
private theorem constOneData2_dyadic_jump_tendsto {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂)
    (hβ₂1 : β₂ < 1) :
    let w := incAdamW .exp constOneData2 dyadicLR β₁ β₂ 0
    Tendsto (fun m ↦ -(dyadicLR (dyadicJumpEpoch m * 2))⁻¹ *
      (w ((dyadicJumpEpoch m + 1) * 2) 0 - w (dyadicJumpEpoch m * 2) 0))
      atTop (𝓝 (-3 / 2 : ℝ)) := by
  intro w; have ⟨_, hnz⟩ := constOneData2_sep_nz; have hadm := dyadicLR_isAdmissible
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 1),
      empGrad .exp constOneData2 u 0 = -Real.exp (-u 0) := fun u ↦ by
    rw [empGrad_def, Fin.sum_univ_two]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      sampleGrad_apply, SurrogateLoss.deriv_exp, inner_eq_sum, Fin.sum_univ_one, Nat.cast_ofNat]
    change 2⁻¹ * (-Real.exp (-(u 0 * 1)) * 1 + -Real.exp (-(u 0 * 1)) * 1) = _; ring_nf
  have hloss : ∀ u : EuclideanSpace ℝ (Fin 1), empLoss .exp constOneData2 u = Real.exp (-u 0) :=
    fun u ↦ by
      rw [empLoss_def, Fin.sum_univ_two]; simp only [sampleLoss_def, SurrogateLoss.eval_exp,
        inner_eq_sum, Fin.sum_univ_one, Nat.cast_ofNat]
      change 2⁻¹ * (Real.exp (-(u 0 * 1)) + Real.exp (-(u 0 * 1))) = _; ring_nf
  have hsq_lim : Tendsto (fun t ↦ Real.sqrt (dyadicLR t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp ((isAdmissibleLR_def _).mp hadm).2.2.2.1
  obtain ⟨δ, hδ_lim, hδ_eq⟩ := prop_approxDeterAdam .exp hnz hadm hβ₁ h12 hβ₂1 0 0
    (Eventually.of_forall fun t ↦ by rw [hgrad]; exact neg_ne_zero.mpr (Real.exp_pos _).ne')
    (hsq_lim.congr fun t ↦ by
      rw [hloss, hgrad, abs_neg, abs_of_pos (Real.exp_pos _),
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne'])
  have hstep : ∀ t : ℕ, w (t + 1) 0 - w t 0 = -dyadicLR t * (-1 + δ t) := fun t ↦ by
    have h1 := hδ_eq t; rw [hgrad, Real.sign_of_neg (neg_lt_zero.mpr (Real.exp_pos _))] at h1
    have hw := fun s ↦ congrArg (· 0)
      (inc_eq_det_of_const (x := constOneData2) (fun _ ↦ rfl) dyadicLR β₁ β₂ s).1
    have := hw t; have := hw (t + 1); dsimp [w]; linarith
  have hm2 : Tendsto (fun m ↦ dyadicJumpEpoch m * 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp dyadicJumpEpoch_tendsto B
      exact ⟨M, fun m hm ↦ by have := hM m hm; omega⟩
  have hrhs : Tendsto (fun m ↦ (-1 + δ (dyadicJumpEpoch m * 2)) +
      (1 / 2 : ℝ) * (-1 + δ (dyadicJumpEpoch m * 2 + 1))) atTop (𝓝 (-3 / 2 : ℝ)) := by
    simpa [show (-1 : ℝ) + -2⁻¹ = -3 / 2 by norm_num] using
      ((tendsto_const_nhds (x := (-1 : ℝ))).add (hδ_lim.comp hm2)).add
        (((tendsto_const_nhds (x := (-1 : ℝ))).add
          (hδ_lim.comp ((tendsto_add_atTop_nat 1).comp hm2))).const_mul (1 / 2 : ℝ))
  refine hrhs.congr fun m ↦ ?_; set r := dyadicJumpEpoch m
  have htele : w ((r + 1) * 2) 0 - w (r * 2) 0 =
      -dyadicLR (r * 2) * ((-1 + δ (r * 2)) + (1 / 2 : ℝ) * (-1 + δ (r * 2 + 1))) := by
    rw [show (r + 1) * 2 = r * 2 + 2 by omega]
    have hs1 := hstep (r * 2); have hs2 := hstep (r * 2 + 1)
    rw [dyadicLR_jumpEpoch_odd m] at hs2; linarith
  rw [htele]; field_simp [(by rw [dyadicLR_jumpEpoch_even m]; positivity : dyadicLR (r * 2) ≠ 0)]
private theorem constOneData2_epochTerm_eq_neg_two {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (u : EuclideanSpace ℝ (Fin 1)) : incAdamEpochTerm .exp constOneData2 β₁ β₂ u 0 = -2 := by
  have hg : ∀ j : Fin 2, sampleGrad .exp constOneData2 j u 0 = -Real.exp (-u 0) := fun j ↦ by
    rw [sampleGrad_apply, SurrogateLoss.deriv_exp, inner_eq_sum, Fin.sum_univ_one]
    change -Real.exp (-(u 0 * 1)) * 1 = -Real.exp (-u 0); ring_nf
  have he := Real.exp_pos (-u 0); have h1b1 : 0 < 1 + β₁ := by linarith
  have h1b2 : 0 < 1 + β₂ := by linarith
  have hconst : incAdamConst 2 β₁ β₂ = (1 + β₁)⁻¹ * Real.sqrt (1 + β₂) := by
    rw [incAdamConst_def, show 1 - β₁ ^ 2 = (1 - β₁) * (1 + β₁) by ring,
      show 1 - β₂ ^ 2 = (1 - β₂) * (1 + β₂) by ring]
    congr 1; · field_simp [show 1 - β₁ ≠ 0 by linarith, h1b1.ne']
    · congr 1; field_simp [show 1 - β₂ ≠ 0 by linarith]
  have hden : Real.sqrt (Real.exp (-u 0) ^ 2 + β₂ * Real.exp (-u 0) ^ 2) =
      Real.sqrt (1 + β₂) * Real.exp (-u 0) := by
    rw [show Real.exp (-u 0) ^ 2 + β₂ * Real.exp (-u 0) ^ 2 =
        (1 + β₂) * Real.exp (-u 0) ^ 2 by ring, Real.sqrt_mul h1b2.le, Real.sqrt_sq he.le]
  rw [incAdamEpochTerm_apply, hconst, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2,
      (∑ j : Fin 2, β₁ ^ cyclicDiff i j * sampleGrad .exp constOneData2 j u 0) /
        Real.sqrt (∑ j : Fin 2, β₂ ^ cyclicDiff i j * (sampleGrad .exp constOneData2 j u 0) ^ 2) =
      -((1 + β₁) / Real.sqrt (1 + β₂)) := fun i ↦ by
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, hg, cyclicDiff_def, Fin.val_zero, Fin.val_one]; norm_num
      try rw [add_comm (β₂ * _)]
      rw [hden]; field_simp [he.ne', (Real.sqrt_pos.mpr h1b2).ne']; ring
  rw [hterm 0, hterm 1]; field_simp [h1b1.ne', (Real.sqrt_pos.mpr h1b2).ne']; ring

/-- Under the admissible piecewise-constant dyadic schedule `dyadicLR` (which violates
$\eta_{t+1} / \eta_t \to 1$), the epoch-wise `Inc-Adam` update on linearly separable
nonzero-coordinate data fails to have vanishing error relative to `incAdamEpochTerm`. -/
theorem erratum_approxAdam_lr_ratio_counterexample :
    let w := incAdamW .exp constOneData2 dyadicLR (1 / 2) (1 / 2) 0
    IsLinearlySeparable constOneData2 ∧ HasNonzeroCoords constOneData2 ∧
    IsAdmissibleLR dyadicLR ∧
    ¬ ∃ ε : ℕ → EuclideanSpace ℝ (Fin 1), Tendsto ε atTop (𝓝 0) ∧ ∀ r : ℕ,
      w ((r + 1) * 2) - w (r * 2) = -dyadicLR (r * 2) •
        (incAdamEpochTerm .exp constOneData2 (1 / 2) (1 / 2) (w (r * 2)) + ε r) := by
  intro w; have ⟨hsep, hnz⟩ := constOneData2_sep_nz
  refine ⟨hsep, hnz, dyadicLR_isAdmissible, ?_⟩; rintro ⟨ε, hε_lim, hε_eq⟩
  have hlhs : Tendsto (fun m ↦ -2 + ε (dyadicJumpEpoch m) 0) atTop (𝓝 (-2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add
      (tendsto_coord (hε_lim.comp dyadicJumpEpoch_tendsto) 0)
  have huniq := tendsto_nhds_unique (hlhs.congr fun m ↦ by
    set r := dyadicJumpEpoch m; have he := congrArg (· 0) (hε_eq r)
    have hpos : dyadicLR (r * 2) ≠ 0 := by rw [dyadicLR_jumpEpoch_even m]; positivity
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at he
    rw [constOneData2_epochTerm_eq_neg_two (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)] at he
    rw [he, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hpos, one_mul])
    (constOneData2_dyadic_jump_tendsto (by norm_num) le_rfl (by norm_num))
  norm_num at huniq

/-! ### 3. Discrepancy 3: Scaled Rademacher Bias and Proxy Limits Require $\beta_2 > 0$ -/

/-- Two-point 2D Scaled Rademacher dataset $x_0 = (1, 1)$, $x_1 = (2, -2)$. -/
def sr2Data : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![2, -2]
/-- Standard first basis vector $e_0 = (1, 0) \in \mathbb{R}^2$. -/
def sr2BasisZero : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Unique $\ell_2$-max-margin direction $(3 / \sqrt{10}, 1 / \sqrt{10})$ for `sr2Data`. -/
noncomputable def sr2L2MaxMarginDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / Real.sqrt 10, 1 / Real.sqrt 10]
private theorem sr2L2MaxMarginDir_ne_basisZero : sr2L2MaxMarginDir ≠ sr2BasisZero := fun heq ↦ by
  have h1 := congrArg (· 1) heq
  simp only [sr2L2MaxMarginDir, sr2BasisZero, Matrix.cons_val_one] at h1
  exact (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))).ne' h1
private theorem sr2Data_isScaledRademacher : IsScaledRademacher sr2Data :=
  (isScaledRademacher_iff _).mpr
    ⟨fun i k l ↦ by fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [sr2Data],
      (hasNonzeroCoords_iff _).mpr fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [sr2Data],
      (isLinearlySeparable_iff _).mpr ⟨sr2BasisZero, fun i ↦ by
        fin_cases i <;> (rw [inner_eq_sum, Fin.sum_univ_two]; simp [sr2BasisZero, sr2Data])⟩⟩
private theorem sr2Data_isL2MaxMarginDir : IsL2MaxMarginDir sr2Data sr2L2MaxMarginDir := by
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hunorm : ‖sr2L2MaxMarginDir‖ = 1 := by
    have : ‖sr2L2MaxMarginDir‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_two]
      simp only [sr2L2MaxMarginDir, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_pow, hsq10]; norm_num
    nlinarith [norm_nonneg sr2L2MaxMarginDir]
  have h01 : ∀ i : Fin 2, ⟪sr2L2MaxMarginDir, sr2Data i⟫_ℝ = 4 / Real.sqrt 10 := fun i ↦ by
    fin_cases i <;> (rw [inner_eq_sum, Fin.sum_univ_two]; simp only [sr2L2MaxMarginDir, sr2Data,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  refine isL2MaxMarginDir_of_bound hunorm.le
    (minMargin_eq_of_le (0 : Fin 2) (h01 0) fun i ↦ (h01 i).ge) fun v hv ↦ ?_
  have hm0 := minMargin_le sr2Data v 0; have hm1 := minMargin_le sr2Data v 1
  rw [inner_eq_sum, Fin.sum_univ_two] at hm0 hm1
  simp only [sr2Data, Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
  have hcomb : minMargin sr2Data v ≤ ⟪v, (4 / Real.sqrt 10) • sr2L2MaxMarginDir⟫_ℝ := by
    rw [real_inner_smul_right, inner_eq_sum, Fin.sum_univ_two]
    simp only [sr2L2MaxMarginDir, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show (4 / Real.sqrt 10) * (v 0 * (3 / Real.sqrt 10) + v 1 * (1 / Real.sqrt 10)) =
      (4 / 5 : ℝ) * (v 0 * 1 + v 1 * 1) + (1 / 5 : ℝ) * (v 0 * 2 + v 1 * -2) by
        field_simp [hsq10_pos.ne']; rw [hsq10]; ring]
  have hcs := real_inner_le_norm v ((4 / Real.sqrt 10) • sr2L2MaxMarginDir)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hunorm, mul_one] at hcs
  nlinarith [norm_nonneg v, show (0 : ℝ) < 4 / Real.sqrt 10 by positivity]
private theorem sr2_incAdam_zero_coords :
    let w := incAdamW .exp sr2Data (polyLR 1) 0 0 0
    (∀ t : ℕ, w t 0 = ∑ u ∈ Finset.range t, ((u : ℝ) + 2)⁻¹) ∧
    (∀ r : ℕ, w (2 * r) 1 = ∑ s ∈ Finset.range r, ((2 * (s : ℝ) + 2)⁻¹ - (2 * (s : ℝ) + 3)⁻¹) ∧
      w (2 * r + 1) 1 = w (2 * r) 1 + (2 * (r : ℝ) + 2)⁻¹) := by
  intro w
  have hnz :=
    (hasNonzeroCoords_iff _).mp ((isScaledRademacher_iff _).mp sr2Data_isScaledRademacher).2.1
  have hstep : ∀ (t : ℕ) (k : Fin 2),
      incAdamM .exp sr2Data (polyLR 1) 0 0 0 t k /
        Real.sqrt (incAdamV .exp sr2Data (polyLR 1) 0 0 0 t k) =
        -Real.sign (sr2Data (Fin.ofNat 2 t) k) := fun t k ↦ by
    have hm : incAdamM .exp sr2Data (polyLR 1) 0 0 0 t =
        sampleGrad .exp sr2Data (Fin.ofNat 2 t) (w t) := by
      cases t <;> simp [w, incAdamM_zero, incAdamM_succ]
    rw [← incAdamM_abs_eq_sqrt_v_of_zero, hm, sampleGrad_apply, SurrogateLoss.deriv_exp]
    have he := Real.exp_pos (-⟪w t, sr2Data (Fin.ofNat 2 t)⟫_ℝ)
    rcases lt_or_gt_of_ne (hnz (Fin.ofNat 2 t) k) with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr he) hneg),
        div_self (mul_pos_of_neg_of_neg (neg_lt_zero.mpr he) hneg).ne']; norm_num
    · rw [Real.sign_of_pos hpos, abs_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) hpos),
        div_neg, div_self (mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) hpos).ne]
  have hη (t : ℕ) : polyLR 1 t = ((t : ℝ) + 2)⁻¹ := by rw [polyLR_apply, Real.rpow_neg_one]
  have hfe : ∀ k : ℕ, Fin.ofNat 2 (2 * k) = 0 := fun k ↦ by ext; simp
  have hfo : ∀ k : ℕ, Fin.ofNat 2 (2 * k + 1) = 1 := fun k ↦ by ext; simp
  have hc0 : ∀ t : ℕ, w t 0 = ∑ u ∈ Finset.range t, ((u : ℝ) + 2)⁻¹ := fun t ↦ by
    induction t with
    | zero => simp [w]
    | succ t ih =>
      dsimp [w]; rw [incAdamW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        entryDivSqrt_apply, hstep, hη, ih, Finset.sum_range_succ,
        show Real.sign (sr2Data (Fin.ofNat 2 t) 0) = 1 by
          rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
          · rw [hfe]; simp [sr2Data]
          · rw [hfo]; exact Real.sign_of_pos (by simp [sr2Data])]; ring
  have hev : ∀ r : ℕ, w (2 * r + 1) 1 = w (2 * r) 1 + (2 * (r : ℝ) + 2)⁻¹ := fun r ↦ by
    dsimp [w]; rw [incAdamW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      entryDivSqrt_apply, hstep, hη, hfe]; simp [sr2Data]
  have hodd : ∀ r : ℕ, w (2 * r + 2) 1 = w (2 * r + 1) 1 - (2 * (r : ℝ) + 3)⁻¹ := fun r ↦ by
    dsimp [w]; rw [incAdamW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      entryDivSqrt_apply, hstep, hη, hfo,
      Real.sign_of_neg (show sr2Data 1 1 < 0 by simp [sr2Data])]; push_cast; ring
  refine ⟨hc0, fun r ↦ ⟨?_, hev r⟩⟩
  induction r with | zero => simp [w] | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, hodd, hev, ih, Finset.sum_range_succ]; ring
private theorem sr2_no_weighted_gd
    (h1_bd : ∀ t : ℕ, incAdamW .exp sr2Data (polyLR 1) 0 0 0 t 1 ≤ 1)
    (hm_top : Tendsto (fun r ↦ incAdamW .exp sr2Data (polyLR 1) 0 0 0 (r * 2) 0) atTop atTop) :
    let w := incAdamW .exp sr2Data (polyLR 1) 0 0 0
    ¬ ∃ (c₁ c₂ : ℝ) (a : ℕ → Fin 2 → ℝ) (ε : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < c₁ ∧ 0 < c₂ ∧ (∀ r i, c₁ ≤ a r i ∧ a r i ≤ c₂) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ r : ℕ, w ((r + 1) * 2) - w (r * 2) = -polyLR 1 (r * 2) •
        ((∑ i : Fin 2, (a r i / ‖empGrad .exp sr2Data (w (r * 2))‖) •
          sampleGrad .exp sr2Data i (w (r * 2))) + ε r) := by
  intro w; rintro ⟨c₁, c₂, a, ε, hc₁, hc₂, ha_bd, hε_lim, hrec⟩
  have ⟨hc0, hc1⟩ := sr2_incAdam_zero_coords
  set G : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ empGrad .exp sr2Data (w (r * 2))
  set g0 : ℕ → ℝ := fun r ↦ Real.exp (-⟪w (r * 2), sr2Data 0⟫_ℝ)
  set g1 : ℕ → ℝ := fun r ↦ Real.exp (-⟪w (r * 2), sr2Data 1⟫_ℝ)
  have hgrat : Tendsto (fun r ↦ g1 r / g0 r) atTop (𝓝 0) := by
    have hgap : Tendsto (fun r ↦ ⟪w (r * 2), sr2Data 1⟫_ℝ - ⟪w (r * 2), sr2Data 0⟫_ℝ)
        atTop atTop :=
      tendsto_atTop_mono (fun r ↦ by
        rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [sr2Data, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [h1_bd (r * 2)])
        (hm_top.atTop_add (tendsto_const_nhds (x := (-3 : ℝ))))
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)).congr fun r ↦ by
      dsimp [g0, g1]; rw [← Real.exp_sub]; congr 1; ring
  have hgrad_lb : ∀ r : ℕ, (1 / 2 : ℝ) * g0 r ≤ ‖G r‖ := fun r ↦ by
    have h0c : G r 0 = -((1 / 2 : ℝ) * (g0 r + 2 * g1 r)) := by
      dsimp only [G]; rw [empGrad_def, Fin.sum_univ_two]; simp only [PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, sampleGrad_apply, SurrogateLoss.deriv_exp, Nat.cast_ofNat]
      change 2⁻¹ * (-g0 r * 1 + -g1 r * 2) = _; ring
    have hg0 := Real.exp_pos (-⟪w (r * 2), sr2Data 0⟫_ℝ)
    have hg1 := Real.exp_pos (-⟪w (r * 2), sr2Data 1⟫_ℝ)
    exact (show (1 / 2 : ℝ) * g0 r ≤ |G r 0| by
      rw [h0c, abs_neg, abs_of_pos (by positivity)]; linarith).trans
      ((abs_coord_le_lInfNorm _ 0).trans (lInfNorm_le_norm _))
  have hV_lim : Tendsto (fun r ↦ -4 * a r 1 * (g1 r / ‖G r‖)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_) (by simpa using hgrat.const_mul (8 * c₂))
    have hg0p := Real.exp_pos (-⟪w (r * 2), sr2Data 0⟫_ℝ)
    have hg1p := Real.exp_pos (-⟪w (r * 2), sr2Data 1⟫_ℝ)
    have hnp : 0 < ‖G r‖ := lt_of_lt_of_le (by positivity) (hgrad_lb r)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (hc₁.le.trans (ha_bd r 1).1), abs_of_pos (div_pos hg1p hnp)]
    have hdiv : g1 r / ‖G r‖ ≤ 2 * (g1 r / g0 r) := by
      rw [div_le_iff₀ hnp]; nlinarith [div_mul_cancel₀ (g1 r) hg0p.ne', hgrad_lb r]
    nlinarith [(ha_bd r 1).2, div_nonneg hg1p.le hnp.le]
  have hdiff_rhs : Tendsto (fun r ↦
      ((∑ i : Fin 2, (a r i / ‖G r‖) • sampleGrad .exp sr2Data i (w (r * 2))) + ε r) 0 -
      ((∑ i : Fin 2, (a r i / ‖G r‖) • sampleGrad .exp sr2Data i (w (r * 2))) + ε r) 1)
      atTop (𝓝 0) :=
    (show Tendsto (fun r ↦ -4 * a r 1 * (g1 r / ‖G r‖) + (ε r 0 - ε r 1)) atTop (𝓝 0) by
      simpa using hV_lim.add ((tendsto_coord hε_lim 0).sub (tendsto_coord hε_lim 1))).congr
      fun r ↦ by
        rw [Fin.sum_univ_two]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          sampleGrad_apply, SurrogateLoss.deriv_exp]
        change -4 * a r 1 * (g1 r / ‖G r‖) + (ε r 0 - ε r 1) =
          (a r 0 / ‖G r‖ * (-g0 r * 1) + a r 1 / ‖G r‖ * (-g1 r * 2) + ε r 0) -
          (a r 0 / ‖G r‖ * (-g0 r * 1) + a r 1 / ‖G r‖ * (-g1 r * (-2)) + ε r 1); ring
  have hrat2 := (((hasAsymptoticLRRatio_iff _).mp (hasAsymptoticLRRatio_polyLR 1)).comp
    ((tendsto_atTop_atTop (f := fun r : ℕ ↦ r * 2)).mpr fun B ↦
      ⟨B, fun r hr ↦ by omega⟩)).const_mul (-2 : ℝ)
  rw [mul_one] at hrat2
  have hdiff_lhs : Tendsto (fun r ↦
      (-(polyLR 1 (r * 2))⁻¹ • (w ((r + 1) * 2) - w (r * 2))) 0 -
      (-(polyLR 1 (r * 2))⁻¹ • (w ((r + 1) * 2) - w (r * 2))) 1) atTop (𝓝 (-2 : ℝ)) :=
    hrat2.congr fun r ↦ Eq.symm <| by
      have h0 : w ((r + 1) * 2) 0 - w (r * 2) 0 = polyLR 1 (r * 2) + polyLR 1 (r * 2 + 1) := by
        rw [hc0, hc0, show (r + 1) * 2 = r * 2 + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, polyLR_apply, polyLR_apply, Real.rpow_neg_one,
          Real.rpow_neg_one]; push_cast; ring
      have h1 : w ((r + 1) * 2) 1 - w (r * 2) 1 = polyLR 1 (r * 2) - polyLR 1 (r * 2 + 1) := by
        rw [show (r + 1) * 2 = 2 * (r + 1) by omega, show r * 2 = 2 * r by omega,
          (hc1 (r + 1)).1, (hc1 r).1, Finset.sum_range_succ, polyLR_apply, polyLR_apply,
          Real.rpow_neg_one, Real.rpow_neg_one]; push_cast; ring
      simp only [Function.comp_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h0, h1]
      field_simp [(by rw [polyLR_apply]; positivity : polyLR 1 (r * 2) ≠ 0)]; ring
  have huniq := tendsto_nhds_unique (hdiff_lhs.congr fun r ↦ by
    rw [hrec r, smul_smul, neg_mul, mul_neg, neg_neg,
      inv_mul_cancel₀ (by rw [polyLR_apply]; positivity), one_smul]) hdiff_rhs
  norm_num at huniq

/-- On the 2D Scaled Rademacher dataset `sr2Data` at $\beta_1 = \beta_2 = 0$ with
$\eta = \mathrm{polyLR}\,1$, `Inc-Adam` drives the loss to $0$ and converges in direction to
$e_0 = (1, 0)$ (not the unique $\ell_2$-max-margin direction $(3/\sqrt{10}, 1/\sqrt{10})$),
refuting the $\beta_2 = 0$ case of the Scaled Rademacher weighted-GD approximation, directional
convergence theorem, and general-$\beta_2$ directional characterization. -/
theorem erratum_beta2_zero_counterexample :
    let w := incAdamW .exp sr2Data (polyLR 1) 0 0 0
    IsScaledRademacher sr2Data ∧ IsAdmissibleLR (polyLR 1) ∧ HasAsymptoticLRRatio (polyLR 1) ∧
    Tendsto (fun t ↦ empLoss .exp sr2Data (w t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ‖w t‖⁻¹ • w t) atTop (𝓝 sr2BasisZero) ∧
    IsL2MaxMarginDir sr2Data sr2L2MaxMarginDir ∧
    sr2L2MaxMarginDir ≠ sr2BasisZero ∧ ¬ IsL2MaxMarginDir sr2Data sr2BasisZero ∧
    (¬ ∃ (c₁ c₂ : ℝ) (a : ℕ → Fin 2 → ℝ) (ε : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < c₁ ∧ 0 < c₂ ∧ (∀ r i, c₁ ≤ a r i ∧ a r i ≤ c₂) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ r : ℕ, w ((r + 1) * 2) - w (r * 2) = -polyLR 1 (r * 2) •
        ((∑ i : Fin 2, (a r i / ‖empGrad .exp sr2Data (w (r * 2))‖) •
          sampleGrad .exp sr2Data i (w (r * 2))) + ε r)) ∧
    (∃ L : ℝ, 0 < L ∧ L < 1 ∧
      Tendsto (fun r ↦ w (r * 2) - ‖w (r * 2)‖ • sr2BasisZero) atTop
        (𝓝 (WithLp.toLp 2 ![0, L]))) ∧
    (∀ c ∈ Convex.probSimplex (Fin 2),
      (∀ i : Fin 2, ⟪sr2BasisZero, sr2Data i⟫_ℝ ≠ minMargin sr2Data sr2BasisZero → c i = 0) →
      let S := Finset.univ.filter (fun i : Fin 2 ↦
        ⟪sr2BasisZero, sr2Data i⟫_ℝ = minMargin sr2Data sr2BasisZero)
      (∀ i ∈ S, ∀ k : Fin 2,
        0 < ∑ j ∈ S, (0 : ℝ) ^ cyclicDiff i j * (c j) ^ 2 * (sr2Data j k) ^ 2) ∧
      ¬ PosProp sr2BasisZero (WithLp.toLp 2 fun k : Fin 2 ↦
        ∑ i ∈ S, (c i * sr2Data i k) /
          Real.sqrt (∑ j ∈ S, (0 : ℝ) ^ cyclicDiff i j * (c j) ^ 2 * (sr2Data j k) ^ 2))) := by
  intro w; have hsr := sr2Data_isScaledRademacher
  have hadm := isAdmissibleLR_polyLR (a := 1) zero_lt_one le_rfl
  have hrat := hasAsymptoticLRRatio_polyLR 1; have ⟨hc0, hc1⟩ := sr2_incAdam_zero_coords
  have h0_top : Tendsto (fun t ↦ w t 0) atTop atTop :=
    ((isAdmissibleLR_def _).mp hadm).2.2.1.congr fun t ↦
      (Finset.sum_congr rfl fun u _ ↦ by rw [polyLR_apply, Real.rpow_neg_one]).trans (hc0 t).symm
  have h1_mono : Monotone (fun r ↦ w (2 * r) 1) := monotone_nat_of_le_succ fun r ↦ by
    rw [(hc1 r).1, (hc1 (r + 1)).1, Finset.sum_range_succ]
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 2)
      (by linarith : 2 * (r : ℝ) + 2 ≤ 2 * (r : ℝ) + 3)]
  have h1_le_half : ∀ r : ℕ, w (2 * r) 1 ≤ 1 / 2 := fun r ↦ by
    suffices h : w (2 * r) 1 ≤ 1 / 2 - (2 * (r : ℝ) + 2)⁻¹ by
      linarith [show (0 : ℝ) < (2 * (r : ℝ) + 2)⁻¹ by positivity]
    induction r with | zero => rw [(hc1 0).1]; norm_num | succ k ih =>
      rw [(hc1 (k + 1)).1, Finset.sum_range_succ, ← (hc1 k).1]
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 3)
        (by push_cast; linarith : 2 * (k : ℝ) + 3 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 2)]
  have h1_nn : ∀ t : ℕ, 0 ≤ w t 1 ∧ w t 1 ≤ 1 := fun t ↦ by
    have hev : ∀ r : ℕ, 0 ≤ w (2 * r) 1 := fun r ↦ by
      rw [(hc1 r).1]
      exact Finset.sum_nonneg fun s _ ↦ sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
    · exact ⟨hev r, (h1_le_half r).trans (by norm_num)⟩
    · rw [(hc1 r).2]
      have hinv : (2 * (r : ℝ) + 2)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) r])
      exact ⟨by linarith [hev r, show (0 : ℝ) < (2 * (r : ℝ) + 2)⁻¹ by positivity],
        by linarith [h1_le_half r]⟩
  set L : ℝ := ⨆ r : ℕ, w (2 * r) 1
  have hbdd : BddAbove (Set.range fun r : ℕ ↦ w (2 * r) 1) :=
    ⟨1 / 2, Set.forall_mem_range.mpr h1_le_half⟩
  have hL_even : Tendsto (fun r ↦ w (2 * r) 1) atTop (𝓝 L) := tendsto_atTop_ciSup h1_mono hbdd
  have hL_pos : 0 < L := by
    have h1 : w 2 1 = 1 / 6 := by have := (hc1 1).1; norm_num at this; exact this
    linarith [le_ciSup hbdd 1]
  have hL_lt1 : L < 1 := lt_of_le_of_lt (ciSup_le h1_le_half) (by norm_num)
  have hnorm_gap : ∀ t : ℕ, 0 < w t 0 → 0 ≤ ‖w t‖ - w t 0 ∧ ‖w t‖ - w t 0 ≤ (w t 0)⁻¹ :=
    fun t ht ↦ by
      have hnsq : ‖w t‖ ^ 2 = w t 0 ^ 2 + w t 1 ^ 2 := by rw [norm_sq_eq_sum, Fin.sum_univ_two]
      have hge : w t 0 ≤ ‖w t‖ := by nlinarith [norm_nonneg (w t)]
      refine ⟨sub_nonneg.mpr hge, ?_⟩
      rw [inv_eq_one_div, le_div_iff₀ ht]; nlinarith [(h1_nn t).1, (h1_nn t).2]
  have hloss : Tendsto (fun t ↦ empLoss .exp sr2Data (w t)) atTop (𝓝 0) := by
    have hm0 : Tendsto (fun t ↦ ⟪w t, sr2Data 0⟫_ℝ) atTop atTop := tendsto_atTop_mono (fun t ↦ by
      rw [inner_eq_sum, Fin.sum_univ_two]; simp only [sr2Data, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith [(h1_nn t).1]) h0_top
    have hm1 : Tendsto (fun t ↦ ⟪w t, sr2Data 1⟫_ℝ) atTop atTop := tendsto_atTop_mono (fun t ↦ by
      rw [inner_eq_sum, Fin.sum_univ_two]; simp only [sr2Data, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith [(h1_nn t).2])
      ((h0_top.const_mul_atTop zero_lt_two).atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
    have hsum := (((SurrogateLoss.exp.tendsto_eval_atTop).comp hm0).add
      ((SurrogateLoss.exp.tendsto_eval_atTop).comp hm1)).const_mul (2 : ℝ)⁻¹
    simp only [add_zero, mul_zero] at hsum
    exact hsum.congr fun t ↦ by rw [empLoss_def, Fin.sum_univ_two]; simp [sampleLoss_def]
  have hdir : Tendsto (fun t ↦ ‖w t‖⁻¹ • w t) atTop (𝓝 sr2BasisZero) := by
    have hinv0 := tendsto_inv_atTop_zero.comp h0_top; have ev := h0_top.eventually_gt_atTop 0
    refine tendsto_euclid_of_coord fun k ↦ ?_; fin_cases k
    · refine (show Tendsto (fun t ↦ 1 - (‖w t‖ - w t 0) / ‖w t‖) atTop (𝓝 1) by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (squeeze_zero'
          (ev.mono fun t ht ↦ div_nonneg (hnorm_gap t ht).1 (norm_nonneg _))
          (ev.mono fun t ht ↦ (div_le_div₀ (by positivity) (hnorm_gap t ht).2 ht
            (by linarith [(hnorm_gap t ht).1])).trans_eq (div_eq_mul_inv _ _))
          (by simpa using hinv0.mul hinv0))).congr' (ev.mono fun t ht ↦ by
            have hnp : 0 < ‖w t‖ := lt_of_lt_of_le ht (by linarith [(hnorm_gap t ht).1])
            change 1 - (‖w t‖ - w t 0) / ‖w t‖ = ‖w t‖⁻¹ * w t 0; field_simp [hnp.ne']; ring)
    · exact squeeze_zero' (ev.mono fun t _ ↦
          mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h1_nn t).1)
        (ev.mono fun t ht ↦ (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
          (h1_nn t).2).trans (inv_anti₀ ht (by linarith [(hnorm_gap t ht).1]))) hinv0
  have hnot_l2 : ¬ IsL2MaxMarginDir sr2Data sr2BasisZero := fun h0 ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_isL2MaxMarginDir ((isScaledRademacher_iff _).mp hsr).2.2
    exact sr2L2MaxMarginDir_ne_basisZero
      ((huniq sr2L2MaxMarginDir sr2Data_isL2MaxMarginDir).trans (huniq sr2BasisZero h0).symm)
  have hm_top : Tendsto (fun r ↦ w (r * 2) 0) atTop atTop :=
    h0_top.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by omega⟩)
  refine ⟨hsr, hadm, hrat, hloss, hdir, sr2Data_isL2MaxMarginDir, sr2L2MaxMarginDir_ne_basisZero,
    hnot_l2, sr2_no_weighted_gd (fun t ↦ (h1_nn t).2) hm_top, ⟨L, hL_pos, hL_lt1, ?_⟩, ?_⟩
  · refine tendsto_euclid_of_coord fun k ↦ ?_; fin_cases k
    · refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hm_top)
      filter_upwards [hm_top.eventually_gt_atTop 0] with r hr
      change |w (r * 2) 0 - ‖w (r * 2)‖ * 1| ≤ (w (r * 2) 0)⁻¹
      have ⟨h1, h2⟩ := hnorm_gap (r * 2) hr
      rw [mul_one, abs_of_nonpos (by linarith), neg_sub]; exact h2
    · exact hL_even.congr fun r ↦ by simp [sr2BasisZero, mul_comm r 2]
  · intro c hc hsupp S
    have hmin_e0 : minMargin sr2Data sr2BasisZero = 1 := minMargin_eq_of_le (0 : Fin 2)
      (by rw [inner_eq_sum, Fin.sum_univ_two]; simp [sr2BasisZero, sr2Data]) fun i ↦ by
        fin_cases i <;> (rw [inner_eq_sum, Fin.sum_univ_two]; simp [sr2BasisZero, sr2Data])
    have hS_eq : S = {0} := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hmin_e0]
      fin_cases i <;> simp [inner_eq_sum, Fin.sum_univ_two, sr2BasisZero, sr2Data]
    have hc1_zero : c 1 = 0 := hsupp 1 (by
      rw [hmin_e0, inner_eq_sum, Fin.sum_univ_two]; simp [sr2BasisZero, sr2Data])
    have hc0_one : c 0 = 1 := by
      have hsum := (Convex.mem_probSimplex_iff.mp hc).2
      rw [Fin.sum_univ_two, hc1_zero, add_zero] at hsum; exact hsum
    refine ⟨fun i hi k ↦ ?_, ?_⟩
    · rw [hS_eq, Finset.mem_singleton] at hi; subst hi
      rw [hS_eq, Finset.sum_singleton, cyclicDiff_self, pow_zero, hc0_one, one_pow, one_mul,
        one_mul]; fin_cases k <;> simp [sr2Data]
    · rw [posProp_iff]; rintro ⟨α, hα, heq⟩
      have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
      simp only [hS_eq, Finset.sum_singleton, cyclicDiff_self, pow_zero, hc0_one, one_pow,
        one_mul, PiLp.smul_apply, smul_eq_mul, sr2BasisZero, sr2Data, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.sqrt_one, div_one, mul_one] at h0 h1; linarith

/-! ### 4. Discrepancy 4: Missing Factor $N$ and LR-Ratio in `AdamProxy` Approximation -/

private theorem constOneData2_adamProxyUpdate_apply (u : EuclideanSpace ℝ (Fin 1)) :
    adamProxyUpdate .exp constOneData2 u 0 = -(Real.sqrt 2)⁻¹ := by
  have he := Real.exp_pos (-u 0)
  rw [adamProxyUpdate_apply, empGrad_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sampleGrad_apply,
    SurrogateLoss.deriv_exp, inner_eq_sum, Fin.sum_univ_one, Nat.cast_ofNat]
  change 2⁻¹ * (-Real.exp (-(u 0 * 1)) * 1 + -Real.exp (-(u 0 * 1)) * 1) /
    Real.sqrt ((-Real.exp (-(u 0 * 1)) * 1) ^ 2 + (-Real.exp (-(u 0 * 1)) * 1) ^ 2) = _
  rw [show (-Real.exp (-(u 0 * 1)) * 1) ^ 2 + (-Real.exp (-(u 0 * 1)) * 1) ^ 2 =
      2 * Real.exp (-u 0) ^ 2 by ring_nf, Real.sqrt_mul (by norm_num), Real.sqrt_sq he.le,
    show 2⁻¹ * (-Real.exp (-(u 0 * 1)) * 1 + -Real.exp (-(u 0 * 1)) * 1) =
      -Real.exp (-u 0) by ring_nf]
  field_simp [he.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
private theorem lInfNorm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : lInfNorm v = |v 0| :=
  le_antisymm ((lInfNorm_le_iff (abs_nonneg _)).mpr fun k ↦ by rw [Fin.eq_zero k])
    (abs_coord_le_lInfNorm v 0)
private theorem one_sub_sq_div_one_sub {x : ℝ} (hx : x < 1) : (1 - x ^ 2) / (1 - x) = 1 + x := by
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; field_simp [show 1 - x ≠ 0 by linarith]
private theorem exists_near_one_of_tendsto_zero {f : ℝ → ℝ} (hf : Tendsto f (𝓝[<] 1) (𝓝 0))
    {c : ℝ} (hc : 0 < c) : ∃ β₂ : ℝ, 1 / 2 ≤ β₂ ∧ β₂ < 1 ∧ f β₂ < c := by
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    hf.eventually (Iio_mem_nhds hc)
  have h1 : max (1 / 2 : ℝ) (1 - δ / 2) < 1 := max_lt (by norm_num) (by linarith)
  exact ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, h1, hδ_spec (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]) h1⟩

/-- On `constOneData2` ($N = 2, d = 1$) with $\eta = \mathrm{polyLR}\,1$ and $\beta_1 = 0$, the
printed `AdamProxy` epoch-wise formula without the factor $N$ leaves an asymptotic residual of
$2 - \sqrt{(1 + \beta_2)/2} > 1$ for every $\beta_2 \in (0, 1)$, refuting a vanishing bound as
$\beta_2 \to 1^-$. -/
theorem erratum_approxAdamProxy_missing_N_counterexample :
    let w : ℝ → ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun β₂ ↦ incAdamW .exp constOneData2 (polyLR 1) 0 β₂ 0
    IsLinearlySeparable constOneData2 ∧ HasNonzeroCoords constOneData2 ∧
    IsAdmissibleLR (polyLR 1) ∧ HasAsymptoticLRRatio (polyLR 1) ∧
    (∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∀ ε : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ r : ℕ, w β₂ ((r + 1) * 2) - w β₂ (r * 2) = -polyLR 1 (r * 2) •
        (Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂)) •
          adamProxyUpdate .exp constOneData2 (w β₂ (r * 2)) + ε r)) →
      Tendsto (fun r ↦ lInfNorm (ε r)) atTop (𝓝 (2 - Real.sqrt ((1 + β₂) / 2)))) ∧
    ¬ ∃ epsBound : ℝ → ℝ, Tendsto epsBound (𝓝[<] 1) (𝓝 0) ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∃ ε : ℕ → EuclideanSpace ℝ (Fin 1),
        (∀ r : ℕ, w β₂ ((r + 1) * 2) - w β₂ (r * 2) = -polyLR 1 (r * 2) •
          (Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂)) •
            adamProxyUpdate .exp constOneData2 (w β₂ (r * 2)) + ε r)) ∧
        Filter.limsup (fun r ↦ lInfNorm (ε r)) atTop ≤ epsBound β₂ := by
  intro w; have ⟨hsep, hnz⟩ := constOneData2_sep_nz
  have hadm := isAdmissibleLR_polyLR (a := 1) zero_lt_one le_rfl
  have hrat := hasAsymptoticLRRatio_polyLR 1
  have hlim_all : ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∀ ε : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ r : ℕ, w β₂ ((r + 1) * 2) - w β₂ (r * 2) = -polyLR 1 (r * 2) •
        (Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂)) •
          adamProxyUpdate .exp constOneData2 (w β₂ (r * 2)) + ε r)) →
      Tendsto (fun r ↦ lInfNorm (ε r)) atTop (𝓝 (2 - Real.sqrt ((1 + β₂) / 2))) := by
    intro β₂ hβ₂0 hβ₂1 ε hε
    obtain ⟨ε₀, hε₀_lim, hε₀_eq⟩ := prop_approxAdam .exp hnz hadm hrat le_rfl hβ₂0.le hβ₂1 0
    have hε_coord : ∀ r : ℕ, ε r 0 = -(2 - Real.sqrt ((1 + β₂) / 2)) + ε₀ r 0 := fun r ↦ by
      have hc := congrArg (· 0) <| smul_right_injective (EuclideanSpace ℝ (Fin 1))
        (neg_ne_zero.mpr (by rw [polyLR_apply]; positivity)) ((hε₀_eq r).symm.trans (hε r))
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
      rw [constOneData2_epochTerm_eq_neg_two le_rfl zero_lt_one hβ₂0.le hβ₂1,
        constOneData2_adamProxyUpdate_apply, one_sub_sq_div_one_sub hβ₂1,
        show Real.sqrt (1 + β₂) * -(Real.sqrt 2)⁻¹ = -Real.sqrt ((1 + β₂) / 2) by
          rw [Real.sqrt_div (by linarith)]; ring] at hc; linarith
    have hlt1 : Real.sqrt ((1 + β₂) / 2) < 1 :=
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
    have hnorm := ((tendsto_const_nhds (x := -(2 - Real.sqrt ((1 + β₂) / 2)))).add
      (tendsto_coord hε₀_lim 0)).abs
    simp only [PiLp.zero_apply, add_zero, abs_neg,
      abs_of_pos (by linarith : 0 < 2 - Real.sqrt ((1 + β₂) / 2))] at hnorm
    exact hnorm.congr fun r ↦ by
      change |-(2 - Real.sqrt ((1 + β₂) / 2)) + ε₀ r 0| = lInfNorm (ε r)
      rw [← hε_coord r, lInfNorm_fin1]
  refine ⟨hsep, hnz, hadm, hrat, hlim_all, ?_⟩; rintro ⟨epsBound, heps_lim, hbound⟩
  obtain ⟨β₂, hβ₂_ge, hβ₂1, heps_small⟩ :=
    exists_near_one_of_tendsto_zero heps_lim (by norm_num : (0 : ℝ) < 1 / 2)
  have hβ₂0 : 0 < β₂ := by linarith
  obtain ⟨ε, hε_eq, hlimsup⟩ := hbound β₂ hβ₂0 hβ₂1
  rw [(hlim_all β₂ hβ₂0 hβ₂1 ε hε_eq).limsup_eq] at hlimsup
  linarith [(Real.sqrt_le_sqrt (by linarith : (1 + β₂) / 2 ≤ 1)).trans_eq Real.sqrt_one]

/-- Under the admissible piecewise-constant dyadic schedule `dyadicLR` (which violates
$\eta_{t+1} / \eta_t \to 1$), even the repaired `AdamProxy` epoch-wise formula with factor
$N = 2$ restored leaves a non-vanishing residual along the jump epochs
$r_m = (T_{m+1} - 1) / 2$: for $\beta_1 = 0$ and $\beta_2 \in (0, 1)$,
$\|\varepsilon_{r_m}\|_\infty \to |\sqrt{2(1 + \beta_2)} - 3/2|$ (which equals
$\sqrt{2(1 + \beta_2)} - 3/2$ for $\beta_2 > 1/8$ and tends to $1/2$ as $\beta_2 \to 1^-$),
refuting any vanishing $\limsup$ bound as $\beta_2 \to 1^-$. -/
theorem erratum_approxAdamProxy_lr_ratio_counterexample :
    let rSeq : ℕ → ℕ := fun m ↦ (dyadicT (m + 1) - 1) / 2
    let w : ℝ → ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun β₂ ↦ incAdamW .exp constOneData2 dyadicLR 0 β₂ 0
    IsLinearlySeparable constOneData2 ∧ HasNonzeroCoords constOneData2 ∧
    IsAdmissibleLR dyadicLR ∧
    (∀ m : ℕ, dyadicLR (2 * rSeq m + 1) / dyadicLR (2 * rSeq m) = 1 / 2) ∧
    (∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∀ ε : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ r : ℕ, w β₂ ((r + 1) * 2) - w β₂ (r * 2) = -dyadicLR (r * 2) •
        (((2 : ℝ) * Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂))) •
          adamProxyUpdate .exp constOneData2 (w β₂ (r * 2)) + ε r)) →
      Tendsto (fun m ↦ lInfNorm (ε (rSeq m))) atTop
        (𝓝 |Real.sqrt (2 * (1 + β₂)) - 3 / 2|)) ∧
    (∀ β₂ : ℝ, 1 / 8 < β₂ →
      |Real.sqrt (2 * (1 + β₂)) - 3 / 2| = Real.sqrt (2 * (1 + β₂)) - 3 / 2) ∧
    Tendsto (fun β₂ : ℝ ↦ |Real.sqrt (2 * (1 + β₂)) - 3 / 2|) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
    ¬ ∃ epsBound : ℝ → ℝ, Tendsto epsBound (𝓝[<] 1) (𝓝 0) ∧
      ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → β₁ ≤ β₂ → β₂ < 1 → ∃ ε : ℕ → EuclideanSpace ℝ (Fin 1),
        (∀ r : ℕ, incAdamW .exp constOneData2 dyadicLR β₁ β₂ 0 ((r + 1) * 2) -
            incAdamW .exp constOneData2 dyadicLR β₁ β₂ 0 (r * 2) = -dyadicLR (r * 2) •
          (((2 : ℝ) * Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂))) •
            adamProxyUpdate .exp constOneData2
              (incAdamW .exp constOneData2 dyadicLR β₁ β₂ 0 (r * 2)) + ε r)) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun r ↦ lInfNorm (ε r)) ∧
        Filter.limsup (fun r ↦ lInfNorm (ε r)) atTop ≤ epsBound β₂ := by
  intro rSeq w; have ⟨hsep, hnz⟩ := constOneData2_sep_nz
  have hr_eq : ∀ m, rSeq m = dyadicJumpEpoch m := fun _ ↦ rfl
  have hlim_all : ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 → ∀ ε : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ r : ℕ, w β₂ ((r + 1) * 2) - w β₂ (r * 2) = -dyadicLR (r * 2) •
        (((2 : ℝ) * Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂))) •
          adamProxyUpdate .exp constOneData2 (w β₂ (r * 2)) + ε r)) →
      Tendsto (fun m ↦ lInfNorm (ε (rSeq m))) atTop
        (𝓝 |Real.sqrt (2 * (1 + β₂)) - 3 / 2|) := by
    intro β₂ hβ₂0 hβ₂1 ε hε
    have hcoeff : 2 * Real.sqrt ((1 - β₂ ^ 2) / (1 - β₂)) * -(Real.sqrt 2)⁻¹ =
        -Real.sqrt (2 * (1 + β₂)) := by
      have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      rw [one_sub_sq_div_one_sub hβ₂1, Real.sqrt_mul (by norm_num),
        show 2 * Real.sqrt (1 + β₂) * -(Real.sqrt 2)⁻¹ =
          -(2 * (Real.sqrt 2)⁻¹ * Real.sqrt (1 + β₂)) by ring, h2]
    have hlim := ((constOneData2_dyadic_jump_tendsto le_rfl hβ₂0.le hβ₂1).add
      (tendsto_const_nhds (x := Real.sqrt (2 * (1 + β₂))))).abs
    rw [show (-3 / 2 : ℝ) + Real.sqrt (2 * (1 + β₂)) = Real.sqrt (2 * (1 + β₂)) - 3 / 2 by ring]
      at hlim
    refine hlim.congr fun m ↦ ?_; set r := dyadicJumpEpoch m
    have hpos : dyadicLR (r * 2) ≠ 0 := by rw [dyadicLR_jumpEpoch_even m]; positivity
    have he := congrArg (· 0) (hε r)
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      constOneData2_adamProxyUpdate_apply] at he
    have h1 : -(dyadicLR (r * 2))⁻¹ * (w β₂ ((r + 1) * 2) 0 - w β₂ (r * 2) 0) =
        -Real.sqrt (2 * (1 + β₂)) + ε r 0 := by
      rw [he, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hpos, one_mul, hcoeff]
    change |-(dyadicLR (r * 2))⁻¹ * (w β₂ ((r + 1) * 2) 0 - w β₂ (r * 2) 0) +
      Real.sqrt (2 * (1 + β₂))| = lInfNorm (ε (rSeq m))
    rw [hr_eq m, show -(dyadicLR (r * 2))⁻¹ * (w β₂ ((r + 1) * 2) 0 - w β₂ (r * 2) 0) +
      Real.sqrt (2 * (1 + β₂)) = ε r 0 by linarith, lInfNorm_fin1]
  refine ⟨hsep, hnz, dyadicLR_isAdmissible, fun m ↦ by
      rw [hr_eq m, mul_comm 2 (dyadicJumpEpoch m), dyadicLR_jumpEpoch_odd m,
        mul_div_cancel_right₀ _ (by rw [dyadicLR_jumpEpoch_even m]; positivity)],
    hlim_all, fun β₂ hβ₂ ↦ abs_of_pos (sub_pos.mpr <| by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)), ?_, ?_⟩
  · have hcont : Continuous (fun β₂ : ℝ ↦ |Real.sqrt (2 * (1 + β₂)) - 3 / 2|) :=
      (((continuous_const.mul (continuous_const.add continuous_id)).sqrt).sub
        continuous_const).abs
    have hval : |Real.sqrt (2 * (1 + (1 : ℝ))) - 3 / 2| = 1 / 2 := by
      rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    exact (hval ▸ hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · rintro ⟨epsBound, heps_lim, hbound⟩
    obtain ⟨β₂, hβ₂_ge, hβ₂1, heps_small⟩ :=
      exists_near_one_of_tendsto_zero heps_lim (by norm_num : (0 : ℝ) < 1 / 5)
    have hβ₂0 : 0 < β₂ := by linarith
    obtain ⟨ε, hε_eq, hbdd, hlimsup⟩ := hbound 0 β₂ le_rfl hβ₂0.le hβ₂1
    have hL_gt : (1 / 5 : ℝ) < |Real.sqrt (2 * (1 + β₂)) - 3 / 2| := by
      have hsq : (17 / 10 : ℝ) < Real.sqrt (2 * (1 + β₂)) := by
        rw [show (17 / 10 : ℝ) = Real.sqrt ((17 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [abs_of_pos (by linarith)]; linarith
    have hfreq : ∃ᶠ r in atTop, (1 / 5 : ℝ) ≤ lInfNorm (ε r) := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
        ((hlim_all β₂ hβ₂0 hβ₂1 ε hε_eq).eventually (Ioi_mem_nhds hL_gt))
      obtain ⟨M₂, hM₂⟩ := tendsto_atTop_atTop.mp dyadicJumpEpoch_tendsto N
      exact ⟨rSeq (max M₁ M₂), hM₂ _ (le_max_right _ _), (hM₁ _ (le_max_left _ _)).le⟩
    linarith [Filter.le_limsup_of_frequently_le hfreq hbdd]

/-! ### 5. Discrepancy 5: Sign Reversal in `AdamProxy` Steepest-Descent Property -/

/-- Counterexample dataset $N = d = 1$, $x_0 = (1)$ for the steepest-descent sign of
`AdamProxy`. -/
def signOneData : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private theorem signOneData_sep_nz :
    IsLinearlySeparable signOneData ∧ HasNonzeroCoords signOneData :=
  ⟨(isLinearlySeparable_iff _).mpr ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun _ ↦ by
      rw [inner_eq_sum, Fin.sum_univ_one]; change (1 : ℝ) * 1 > 0; norm_num⟩,
    (hasNonzeroCoords_iff _).mpr fun _ _ ↦ by change (1 : ℝ) ≠ 0; norm_num⟩
/-- On `signOneData` at $w = 0$, both $\pm\mathrm{Prx}(0)$ lie on the unit $P(0)$-sphere, yet
$\langle \nabla\mathcal{L}(0), -\mathrm{Prx}(0) \rangle = -1 < 1 =
\langle \nabla\mathcal{L}(0), +\mathrm{Prx}(0) \rangle$, so $-\mathrm{Prx}(w)$ (not
$+\mathrm{Prx}(w)$) minimizes $\langle \nabla\mathcal{L}(w), v \rangle$ on the unit sphere. -/
theorem erratum_AdamProxy_property_sign_counterexample :
    IsLinearlySeparable signOneData ∧ HasNonzeroCoords signOneData ∧
    mahalanobisNorm (adamProxyPDiag .exp signOneData 0)
      (-adamProxyUpdate .exp signOneData 0) = 1 ∧
    mahalanobisNorm (adamProxyPDiag .exp signOneData 0)
      (adamProxyUpdate .exp signOneData 0) = 1 ∧
    ⟪empGrad .exp signOneData 0, -adamProxyUpdate .exp signOneData 0⟫_ℝ <
      ⟪empGrad .exp signOneData 0, adamProxyUpdate .exp signOneData 0⟫_ℝ := by
  have ⟨hsep, hnz⟩ := signOneData_sep_nz; have hprop := lemma_AdamProxy_property_a .exp hsep hnz 0
  have hgrad : empGrad .exp signOneData 0 0 = -1 := by
    rw [empGrad_def, Fin.sum_univ_one]
    simp [sampleGrad_apply, SurrogateLoss.deriv_exp, signOneData]
  have hprx : adamProxyUpdate .exp signOneData 0 0 = -1 := by
    rw [adamProxyUpdate_apply, hgrad, Fin.sum_univ_one]
    simp [sampleGrad_apply, SurrogateLoss.deriv_exp, signOneData]
  refine ⟨hsep, hnz, hprop.1, hprop.2.2.1, ?_⟩
  rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, PiLp.neg_apply, hgrad, hprx]
  norm_num

/-! ### 6. Discrepancy 6: Primal Uniqueness of $P_{\mathrm{Adam}}$ Needs Nonzero Coordinates -/

/-- Counterexample dataset $N = 1, d = 2$, $x_0 = (1, 0)$ satisfying linear separability and LICQ
while violating `HasNonzeroCoords`. -/
def zeroCoordData : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
/-- On $x_0 = (1, 0) \in \mathbb{R}^2$ (which satisfies linear separability and `HasAdamLICQ`),
the parametric program $P_{\mathrm{Adam}}((1))$ has a degenerate Mahalanobis weight
$M_{1,1} = 0$, so both $(1, 0)$ and $(1, 1)$ are global primal minimizers. -/
theorem erratum_fixed_pt_missing_nonzero_counterexample :
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsLinearlySeparable zeroCoordData ∧ HasAdamLICQ zeroCoordData ∧
    c ∈ Convex.probSimplex (Fin 1) ∧ w₁ ∈ adamPrimalSet zeroCoordData c ∧
    w₂ ∈ adamPrimalSet zeroCoordData c ∧ w₁ ≠ w₂ ∧ ¬ ∃! w, w ∈ adamPrimalSet zeroCoordData c := by
  intro c w₁ w₂
  have hfeas : ∀ u : EuclideanSpace ℝ (Fin 2),
      (adamProgram zeroCoordData c).IsFeasible u ↔ 1 ≤ u 0 := fun u ↦ by
    rw [adamProgram_isFeasible_iff]; refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · have h0 := h 0; rw [inner_eq_sum, Fin.sum_univ_two] at h0; simpa [zeroCoordData] using h0
    · rw [Fin.eq_zero i, inner_eq_sum, Fin.sum_univ_two]; simpa [zeroCoordData] using h
  have hobj : ∀ u : EuclideanSpace ℝ (Fin 2),
      (adamProgram zeroCoordData c).obj u = (1 / 2 : ℝ) * (u 0) ^ 2 := fun u ↦ by
    rw [adamProgram_obj, mahalanobisNormSq_def, Fin.sum_univ_two, mahalanobisDiag_def,
      mahalanobisDiag_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [c, zeroCoordData, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 = 1 → w ∈ adamPrimalSet zeroCoordData c :=
    fun w hw0 ↦ (mem_adamPrimalSet_iff _ _ _).mpr ⟨(hfeas w).mpr hw0.ge, fun u hu ↦ by
      have hu0 := (hfeas u).mp hu; rw [hobj w, hobj u, hw0]; nlinarith⟩
  have hw₁ := hmem w₁ (by simp [w₁]); have hw₂ := hmem w₂ (by simp [w₂])
  have hne : w₁ ≠ w₂ := fun heq ↦ by have h1 := congrArg (· 1) heq; simp [w₁, w₂] at h1
  have hlicq : HasAdamLICQ zeroCoordData := by
    rw [hasAdamLICQ_def]; intro _ _ _ _
    have hli : LinearIndependent ℝ zeroCoordData := Fintype.linearIndependent_iff.mpr
      fun g hg i ↦ by
        rw [Fin.eq_zero i]; have h0 := congrArg (· 0) hg
        rw [Fin.sum_univ_one] at h0; simpa [zeroCoordData] using h0
    exact hli.comp Subtype.val Subtype.val_injective
  have hc_mem : c ∈ Convex.probSimplex (Fin 1) := Convex.mem_probSimplex_iff.mpr
    ⟨fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num, by rw [Fin.sum_univ_one]⟩
  refine ⟨(isLinearlySeparable_iff _).mpr ⟨w₁, fun _ ↦ by
      rw [inner_eq_sum, Fin.sum_univ_two]; simp [w₁, zeroCoordData]⟩,
    hlicq, hc_mem, hw₁, hw₂, hne,
    fun ⟨_, _, huniq⟩ ↦ hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)⟩

/-! ### 7. Discrepancy 7: Reversed Sign in `Inc-Signum` Unnormalized Margin Bound -/

/-- On `signOneData` ($N = d = 1, b = 1, \beta = 1/2, \eta = \mathrm{polyLR}\,1, w_0 = 0$),
every `Inc-Signum` iterate has nonnegative minimum margin, so at $t = t_s$ the reversed printed
inequality $\min_i \langle w_t, x_i \rangle \le -2 C_2 \eta_0 / (1 - \beta)$ fails for every
$C_1, C_2 > 0$ and every $t_s \in \mathbb{N}$. -/
theorem erratum_unnormalized_margin_ineq_counterexample :
    let w := incSignumW .exp signOneData (polyLR 1) (1 / 2) 1 0
    IsLinearlySeparable signOneData ∧ IsAdmissibleLR (polyLR 1) ∧
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧ (∀ t : ℕ, 0 ≤ minMargin signOneData (w t)) ∧
    ∀ (C₁ C₂ : ℝ), 0 < C₁ → 0 < C₂ → ∀ t_s : ℕ,
      ¬ (minMargin signOneData (w t_s) ≤
        (lInfMaxMargin signOneData - 2 * signumBiasConst signOneData 1 * (1 - (1 / 2 : ℝ))) *
          (∑ τ ∈ Finset.Ico t_s t_s,
            polyLR 1 τ * (proxyFn .exp signOneData (w τ) / empLoss .exp signOneData (w τ))) -
        (2 * C₁ + signumHessianConst signOneData (polyLR 1)) *
          (∑ τ ∈ Finset.Ico t_s t_s, (polyLR 1 τ) ^ 2) -
        2 * C₂ * polyLR 1 0 / (1 - (1 / 2 : ℝ))) := by
  intro w
  have hbg_neg : ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin 1)),
      incSignumBatchGrad .exp signOneData 1 t u 0 < 0 := fun t u ↦ by
    rw [incSignumBatchGrad_def, incSignumBatch_def]; simp only [Finset.range_one,
      Finset.image_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul,
      sampleGrad_apply, SurrogateLoss.deriv_exp]
    change -Real.exp (-⟪u, signOneData (Fin.ofNat 1 (t * 1 + 0))⟫_ℝ) * 1 < 0
    linarith [Real.exp_pos (-⟪u, signOneData (Fin.ofNat 1 (t * 1 + 0))⟫_ℝ)]
  have hm_neg : ∀ t : ℕ, incSignumM .exp signOneData (polyLR 1) (1 / 2) 1 0 t 0 < 0 := fun t ↦ by
    induction t with
    | zero => rw [incSignumM_zero, PiLp.smul_apply, smul_eq_mul]; linarith [hbg_neg 0 0]
    | succ t ih =>
      rw [incSignumM_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul]; linarith [hbg_neg (t + 1) (w (t + 1))]
  have hw_nn : ∀ t : ℕ, 0 ≤ w t 0 := fun t ↦ by
    induction t with | zero => simp [w] | succ t ih =>
      dsimp [w] at ih ⊢; rw [incSignumW_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        entrySign_apply, Real.sign_of_neg (hm_neg t), polyLR_apply, Real.rpow_neg_one]
      linarith [show (0 : ℝ) < ((t : ℝ) + 2)⁻¹ by positivity]
  have hmargin_nn : ∀ t : ℕ, 0 ≤ minMargin signOneData (w t) := fun t ↦ by
    rw [minMargin_def]; refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [inner_eq_sum, Fin.sum_univ_one]; change 0 ≤ w t 0 * 1; linarith [hw_nn t]
  refine ⟨signOneData_sep_nz.1, isAdmissibleLR_polyLR zero_lt_one le_rfl,
    ⟨by norm_num, by norm_num⟩, hmargin_nn, fun C₁ C₂ _ hC₂ t_s hle ↦ ?_⟩
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_sub, polyLR_apply, Nat.cast_zero,
    zero_add, Real.rpow_neg_one] at hle
  linarith [hmargin_nn t_s, show 2 * C₂ * (2 : ℝ)⁻¹ / (1 - (1 / 2 : ℝ)) = 2 * C₂ by ring]

/-! ### 8. Discrepancy 8: Vanishing Limit Direction Counterexample for General $\beta_2$ -/

/-- Cyclic 3D dataset $X(t)$ with rows $(t, -1, -1)$, $(-1, t, -1)$, $(-1, -1, t)$. -/
def cyclicData3 (t : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 ↦ if k = i then t else -1)
/-- All-ones vector $(1, 1, 1) \in \mathbb{R}^3$. -/
def ones3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))

private noncomputable def cyclicF (t : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + 5 / 16) - 1 / Real.sqrt (t ^ 2 / 4 + 17 / 16) -
    1 / Real.sqrt (t ^ 2 / 16 + 5 / 4)
private theorem div_sqrt_sq_add_lt_one {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    t / Real.sqrt (t ^ 2 + c) < 1 :=
  (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr <|
    (Real.sqrt_sq ht.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
private theorem div_sqrt_ge_of_sq (p q num rad : ℝ) (hq : 0 < q) (hnum : 0 ≤ num)
    (hrad : 0 < rad) (h : p ^ 2 * rad ≤ q ^ 2 * num ^ 2) : p / q ≤ num / Real.sqrt rad := by
  rw [div_le_div_iff₀ hq (Real.sqrt_pos.mpr hrad)]
  nlinarith [mul_nonneg hq.le hnum, show (p * Real.sqrt rad) ^ 2 ≤ (q * num) ^ 2 by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]; exact h]
private theorem div_sqrt_le_of_sq (p q num rad : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hrad : 0 < rad) (h : q ^ 2 * num ^ 2 ≤ p ^ 2 * rad) : num / Real.sqrt rad ≤ p / q := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hrad) hq]
  nlinarith [mul_nonneg hp (Real.sqrt_nonneg rad), show (q * num) ^ 2 ≤ (p * Real.sqrt rad) ^ 2 by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]; exact h]
private theorem div_sqrt_le_div_sqrt_of_sq {a b r₁ r₂ : ℝ} (hb : 0 ≤ b)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : a ^ 2 * r₂ ≤ b ^ 2 * r₁) :
    a / Real.sqrt r₁ ≤ b / Real.sqrt r₂ := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hr₁) (Real.sqrt_pos.mpr hr₂)]
  nlinarith [mul_nonneg hb (Real.sqrt_nonneg r₁),
    show (a * Real.sqrt r₂) ^ 2 ≤ (b * Real.sqrt r₁) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr₂.le, Real.sq_sqrt hr₁.le]; exact h]
private theorem exists_cyclicF_root : ∃ tStar : ℝ, 4 < tStar ∧ tStar < 5 ∧ cyclicF tStar = 0 := by
  have hcont : ContinuousOn cyclicF (Set.Icc 4 5) :=
    (((continuous_id.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
        fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 + 5 / 16)).ne').sub
      ((continuous_const (y := (1 : ℝ))).div
        (Continuous.sqrt (((continuous_pow 2).div_const 4).add continuous_const))
        fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 / 4 + 17 / 16)).ne')).sub
      ((continuous_const (y := (1 : ℝ))).div
        (Continuous.sqrt (((continuous_pow 2).div_const 16).add continuous_const))
        fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 / 16 + 5 / 4)).ne')).continuousOn
  have hF4 : cyclicF 4 < 0 := by
    rw [cyclicF, show (4 : ℝ) ^ 2 / 4 + 17 / 16 = (9 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (4 : ℝ) ^ 2 / 16 + 5 / 4 = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    linarith [div_sqrt_sq_add_lt_one (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5 / 16)]
  have hF5 : 0 < cyclicF 5 := by
    rw [cyclicF]; linarith
      [div_sqrt_ge_of_sq 100 101 5 (5 ^ 2 + 5 / 16) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), div_sqrt_le_of_sq 10 27 1 (5 ^ 2 / 4 + 17 / 16) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), div_sqrt_le_of_sq 40 67 1 (5 ^ 2 / 16 + 5 / 4) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨tStar, hm, hz⟩ :=
    intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5) hcont ⟨hF4.le, hF5.le⟩
  exact ⟨tStar, lt_of_le_of_ne hm.1 (fun h ↦ by rw [← h] at hz; linarith),
    lt_of_le_of_ne hm.2 (fun h ↦ by rw [h] at hz; linarith), hz⟩
private noncomputable def cyclicV0 (t u v : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + u ^ 2 / 16 + v ^ 2 / 4) -
  u / Real.sqrt (t ^ 2 / 4 + u ^ 2 + v ^ 2 / 16) -
  v / Real.sqrt (t ^ 2 / 16 + u ^ 2 / 4 + v ^ 2)
private theorem cyclic_diff_ge_of_bounds {a₁ a₂ b₂ s M₁ M₂ m : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hM₁ : a₁ + 1 ≤ M₁ ^ 2) (hM₂ : a₁ + s ^ 2 ≤ M₂ ^ 2) (hM₁p : 0 < M₁) (hM₂p : 0 < M₂)
    (hm : m ^ 2 ≤ a₂ + b₂) (hmp : 0 < m)
    (hcmp : b₂ * (M₁ * M₂ * (2 * M₁ + M₂)) ≤ a₁ * (2 * m ^ 3)) :
    1 / Real.sqrt (a₁ + 1) + 1 / Real.sqrt (a₂ + b₂) ≤
      s / Real.sqrt (a₁ + s ^ 2) + 1 / Real.sqrt (a₂ + b₂ * s ^ 2) := by
  set u₁ := Real.sqrt (a₁ + 1); set u₂ := Real.sqrt (a₁ + s ^ 2)
  set v₁ := Real.sqrt (a₂ + b₂); set v₂ := Real.sqrt (a₂ + b₂ * s ^ 2)
  have hu₁p : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
  have hu₂p : 0 < u₂ := Real.sqrt_pos.mpr (by positivity)
  have hv₁p : 0 < v₁ := Real.sqrt_pos.mpr (by positivity)
  have hv₂p : 0 < v₂ := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : 0 ≤ s ^ 2 - 1 := by nlinarith
  have hu₁ : u₁ ≤ M₁ := (Real.sqrt_le_sqrt hM₁).trans_eq (Real.sqrt_sq hM₁p.le)
  have hu₂ : u₂ ≤ M₂ := (Real.sqrt_le_sqrt hM₂).trans_eq (Real.sqrt_sq hM₂p.le)
  have hv₁ : m ≤ v₁ := (Real.sqrt_sq hmp.le).symm.trans_le (Real.sqrt_le_sqrt hm)
  have hv₂ : m ≤ v₂ := hv₁.trans (Real.sqrt_le_sqrt (by nlinarith))
  have hB : a₁ * (s ^ 2 - 1) / (M₁ * M₂ * (2 * M₁ + M₂)) ≤ s / u₂ - 1 / u₁ := by
    have hid : (s / u₂ - 1 / u₁) * (u₁ * u₂ * (s * u₁ + u₂)) = a₁ * (s ^ 2 - 1) := by
      rw [show (s / u₂ - 1 / u₁) * (u₁ * u₂ * (s * u₁ + u₂)) = s ^ 2 * u₁ ^ 2 - u₂ ^ 2 by
        field_simp [hu₁p.ne', hu₂p.ne']; ring, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    have hden : u₁ * u₂ * (s * u₁ + u₂) ≤ M₁ * M₂ * (2 * M₁ + M₂) := mul_le_mul
      (mul_le_mul hu₁ hu₂ hu₂p.le hM₁p.le) (by nlinarith) (by positivity) (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (hid ▸ mul_le_mul_of_nonneg_left hden
      (nonneg_of_mul_nonneg_left (hid.symm ▸ mul_nonneg ha₁.le hs_sq) (by positivity)))
  have hC : 1 / v₁ - 1 / v₂ ≤ b₂ * (s ^ 2 - 1) / (2 * m ^ 3) := by
    have hid : (1 / v₁ - 1 / v₂) * (v₁ * v₂ * (v₂ + v₁)) = b₂ * (s ^ 2 - 1) := by
      rw [show (1 / v₁ - 1 / v₂) * (v₁ * v₂ * (v₂ + v₁)) = v₂ ^ 2 - v₁ ^ 2 by
        field_simp [hv₁p.ne', hv₂p.ne']; ring, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    exact (le_div_iff₀ (by positivity)).mpr <| (mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul hv₁ hv₂ hmp.le hv₁p.le] : 2 * m ^ 3 ≤ v₁ * v₂ * (v₂ + v₁))
      (nonneg_of_mul_nonneg_left (hid.symm ▸ mul_nonneg hb₂.le hs_sq)
        (by positivity))).trans_eq hid
  linarith [(div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (show b₂ * (s ^ 2 - 1) * (M₁ * M₂ * (2 * M₁ + M₂)) ≤
      a₁ * (s ^ 2 - 1) * (2 * m ^ 3) by nlinarith)]
private theorem cyclicV0_s_one_nonpos {t : ℝ} (ht4 : 4 < t) (ht5 : t < 5) (hFt : cyclicF t = 0)
    {s : ℝ} (hs : 1 ≤ s) : cyclicV0 t s 1 ≤ 0 := by
  have ht0 : 0 < t := by linarith
  have hA1 : t / Real.sqrt (t ^ 2 + s ^ 2 / 16 + 1 ^ 2 / 4) < 1 := by
    rw [add_assoc]; exact div_sqrt_sq_add_lt_one ht0 (by positivity)
  rw [cyclicV0]; by_cases hs2 : s ≤ 2
  · have hg := cyclic_diff_ge_of_bounds (a₁ := t ^ 2 / 4 + 1 / 16) (a₂ := 1 + t ^ 2 / 16)
      (b₂ := 1 / 4) (M₁ := 3) (M₂ := 7 / 2) (m := 3 / 2) (by positivity) (by positivity)
      (by norm_num) hs hs2 (by nlinarith) (by nlinarith) (by norm_num) (by norm_num)
      (by nlinarith) (by norm_num) (by nlinarith)
    have hA : t / Real.sqrt (t ^ 2 + s ^ 2 / 16 + 1 ^ 2 / 4) ≤ t / Real.sqrt (t ^ 2 + 5 / 16) :=
      div_le_div_of_nonneg_left ht0.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))
    rw [show t ^ 2 / 4 + 1 / 16 + 1 = t ^ 2 / 4 + 17 / 16 by ring,
      show 1 + t ^ 2 / 16 + 1 / 4 = t ^ 2 / 16 + 5 / 4 by ring,
      show t ^ 2 / 4 + 1 / 16 + s ^ 2 = t ^ 2 / 4 + s ^ 2 + 1 ^ 2 / 16 by ring,
      show 1 + t ^ 2 / 16 + 1 / 4 * s ^ 2 = t ^ 2 / 16 + s ^ 2 / 4 + 1 ^ 2 by ring] at hg
    rw [cyclicF] at hFt; linarith
  · push Not at hs2; by_cases hs4 : s ≤ 4
    · linarith [div_sqrt_ge_of_sq 8 13 s (t ^ 2 / 4 + s ^ 2 + 1 ^ 2 / 16) (by norm_num)
        (by linarith) (by positivity) (by nlinarith), div_sqrt_ge_of_sq 40 103 1
        (t ^ 2 / 16 + s ^ 2 / 4 + 1 ^ 2) (by norm_num) zero_le_one (by positivity) (by nlinarith)]
    · push Not at hs4; by_cases hs7 : s ≤ 7
      · linarith [div_sqrt_ge_of_sq 16 19 s (t ^ 2 / 4 + s ^ 2 + 1 ^ 2 / 16) (by norm_num)
          (by linarith) (by positivity) (by nlinarith), div_sqrt_ge_of_sq 1 4 1
          (t ^ 2 / 16 + s ^ 2 / 4 + 1 ^ 2) (by norm_num) zero_le_one (by positivity)
          (by nlinarith)]
      · push Not at hs7; linarith [div_sqrt_le_div_sqrt_of_sq (a := t) (by linarith : 0 ≤ s)
            (by positivity : 0 < t ^ 2 + s ^ 2 / 16 + 1 ^ 2 / 4)
            (by positivity : 0 < t ^ 2 / 4 + s ^ 2 + 1 ^ 2 / 16)
            (by nlinarith [show t ^ 2 < 25 by nlinarith, show 49 < s ^ 2 by nlinarith]),
          show (0 : ℝ) ≤ 1 / Real.sqrt (t ^ 2 / 16 + s ^ 2 / 4 + 1 ^ 2) by positivity]
private theorem cyclicV0_one_s_nonpos {t : ℝ} (ht4 : 4 < t) (ht5 : t < 5) (hFt : cyclicF t = 0)
    {s : ℝ} (hs : 1 ≤ s) : cyclicV0 t 1 s ≤ 0 := by
  have ht0 : 0 < t := by linarith
  have hA1 : t / Real.sqrt (t ^ 2 + 1 ^ 2 / 16 + s ^ 2 / 4) < 1 := by
    rw [add_assoc]; exact div_sqrt_sq_add_lt_one ht0 (by positivity)
  rw [cyclicV0]; by_cases hs2 : s ≤ 2
  · have hg := cyclic_diff_ge_of_bounds (a₁ := t ^ 2 / 16 + 1 / 4) (a₂ := t ^ 2 / 4 + 1)
      (b₂ := 1 / 16) (M₁ := 2) (M₂ := 3) (m := 2) (by positivity) (by positivity)
      (by norm_num) hs hs2 (by nlinarith) (by nlinarith) (by norm_num) (by norm_num)
      (by nlinarith) (by norm_num) (by nlinarith)
    have hA : t / Real.sqrt (t ^ 2 + 1 ^ 2 / 16 + s ^ 2 / 4) ≤ t / Real.sqrt (t ^ 2 + 5 / 16) :=
      div_le_div_of_nonneg_left ht0.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))
    rw [show t ^ 2 / 16 + 1 / 4 + 1 = t ^ 2 / 16 + 5 / 4 by ring,
      show t ^ 2 / 4 + 1 + 1 / 16 = t ^ 2 / 4 + 17 / 16 by ring,
      show t ^ 2 / 16 + 1 / 4 + s ^ 2 = t ^ 2 / 16 + 1 ^ 2 / 4 + s ^ 2 by ring,
      show t ^ 2 / 4 + 1 + 1 / 16 * s ^ 2 = t ^ 2 / 4 + 1 ^ 2 + s ^ 2 / 16 by ring] at hg
    rw [cyclicF] at hFt; linarith
  · push Not at hs2; by_cases hs4 : s ≤ 4
    · linarith [div_sqrt_ge_of_sq 4 5 s (t ^ 2 / 16 + 1 ^ 2 / 4 + s ^ 2) (by norm_num)
        (by linarith) (by positivity) (by nlinarith), div_sqrt_ge_of_sq 1 3 1
        (t ^ 2 / 4 + 1 ^ 2 + s ^ 2 / 16) (by norm_num) zero_le_one (by positivity) (by nlinarith)]
    · push Not at hs4; linarith [div_sqrt_le_div_sqrt_of_sq (a := t) (by linarith : 0 ≤ s)
          (by positivity : 0 < t ^ 2 + 1 ^ 2 / 16 + s ^ 2 / 4)
          (by positivity : 0 < t ^ 2 / 16 + 1 ^ 2 / 4 + s ^ 2)
          (by nlinarith [show t ^ 2 < 25 by nlinarith, show 16 < s ^ 2 by nlinarith]),
        show (0 : ℝ) ≤ 1 / Real.sqrt (t ^ 2 / 4 + 1 ^ 2 + s ^ 2 / 16) by positivity]
private theorem cyclicV0_nonpos {t : ℝ} (ht4 : 4 < t) (ht5 : t < 5) (hFt : cyclicF t = 0)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) : cyclicV0 t u v ≤ 0 := by
  have hterm : ∀ {lam num c d : ℝ}, 1 ≤ lam → 0 < num → 0 < c → 0 ≤ d →
      num / Real.sqrt (c + d) ≤ lam * num / Real.sqrt (c + lam ^ 2 * d) :=
    fun {lam num c d} hlam hnum hc hd ↦ by
      have hl : 0 < lam := by linarith
      rw [show c + lam ^ 2 * d = lam ^ 2 * (c / lam ^ 2 + d) by field_simp [hl.ne'],
        Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hl.le, mul_div_mul_left _ _ hl.ne']
      exact div_le_div_of_nonneg_left hnum.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith [div_le_self hc.le (by nlinarith : 1 ≤ lam ^ 2)]))
  have hscale : ∀ {lam a b : ℝ}, 1 ≤ lam → 0 < a → 0 < b →
      cyclicV0 t (lam * a) (lam * b) ≤ cyclicV0 t a b := fun {lam a b} hlam ha hb ↦ by
    have hlam2 : 1 ≤ lam ^ 2 := by nlinarith
    have hA : t / Real.sqrt (t ^ 2 + (lam * a) ^ 2 / 16 + (lam * b) ^ 2 / 4) ≤
        t / Real.sqrt (t ^ 2 + a ^ 2 / 16 + b ^ 2 / 4) :=
      div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg a, sq_nonneg b]))
    have hB := hterm (c := t ^ 2 / 4) (d := a ^ 2 + b ^ 2 / 16) hlam ha (by positivity)
      (by positivity)
    have hC := hterm (c := t ^ 2 / 16) (d := a ^ 2 / 4 + b ^ 2) hlam hb (by positivity)
      (by positivity)
    rw [show t ^ 2 / 4 + (a ^ 2 + b ^ 2 / 16) = t ^ 2 / 4 + a ^ 2 + b ^ 2 / 16 by ring,
      show t ^ 2 / 4 + lam ^ 2 * (a ^ 2 + b ^ 2 / 16) =
        t ^ 2 / 4 + (lam * a) ^ 2 + (lam * b) ^ 2 / 16 by ring] at hB
    rw [show t ^ 2 / 16 + (a ^ 2 / 4 + b ^ 2) = t ^ 2 / 16 + a ^ 2 / 4 + b ^ 2 by ring,
      show t ^ 2 / 16 + lam ^ 2 * (a ^ 2 / 4 + b ^ 2) =
        t ^ 2 / 16 + (lam * a) ^ 2 / 4 + (lam * b) ^ 2 by ring] at hC
    rw [cyclicV0, cyclicV0]; linarith
  rcases le_total v u with hvu | huv
  · have hv0 : 0 < v := by linarith
    have h1 := hscale hv (by positivity : 0 < u / v) zero_lt_one
    rw [mul_div_cancel₀ _ hv0.ne', mul_one] at h1
    exact h1.trans (cyclicV0_s_one_nonpos ht4 ht5 hFt ((one_le_div hv0).mpr hvu))
  · have hu0 : 0 < u := by linarith
    have h1 := hscale hu zero_lt_one (by positivity : 0 < v / u)
    rw [mul_one, mul_div_cancel₀ _ hu0.ne'] at h1
    exact h1.trans (cyclicV0_one_s_nonpos ht4 ht5 hFt ((one_le_div hu0).mpr huv))
private theorem tendsto_sum_inv_mul_log_atTop :
    Tendsto (fun r : ℕ ↦ ∑ s ∈ Finset.range r, ((s : ℝ) + 2)⁻¹ * (Real.log ((s : ℝ) + 2))⁻¹)
      atTop atTop := by
  have hle : ∀ r : ℕ, Real.log (Real.log ((r : ℝ) + 2)) - Real.log (Real.log 2) ≤
      ∑ s ∈ Finset.range r, ((s : ℝ) + 2)⁻¹ * (Real.log ((s : ℝ) + 2))⁻¹ := fun r ↦ by
    rw [← show ∑ s ∈ Finset.range r,
        (Real.log (Real.log ((s : ℝ) + 3)) - Real.log (Real.log ((s : ℝ) + 2))) =
        Real.log (Real.log ((r : ℝ) + 2)) - Real.log (Real.log 2) by
      convert Finset.sum_range_sub (fun k : ℕ ↦ Real.log (Real.log ((k : ℝ) + 2))) r using 1
      · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
      · simp]
    refine Finset.sum_le_sum fun s _ ↦ ?_; set x : ℝ := (s : ℝ) + 2
    have hlx : 0 < Real.log x := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s]))
    have hlx1 : 0 < Real.log (x + 1) := hlx.trans_le
      (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by linarith))
    rw [show (s : ℝ) + 3 = x + 1 by ring, ← div_eq_mul_inv, ← Real.log_div hlx1.ne' hlx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hlx1 hlx)).trans ?_
    rw [← div_self hlx.ne', ← sub_div]; refine div_le_div_of_nonneg_right ?_ hlx.le
    rw [← Real.log_div (by positivity) (by positivity)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
      (by field_simp [show x ≠ 0 by positivity]; ring)
  exact tendsto_atTop_mono hle (by
    simpa [sub_eq_add_neg] using (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).atTop_add
      (tendsto_const_nhds (x := -Real.log (Real.log 2))))

/-- On the 3D cyclic dataset `cyclicData3 tStar` at $\beta_2 = 1/4$ (where $t^* \in (4, 5)$ is a
root of `cyclicF`), the epoch-wise proxy recurrence holds along $w_r = g_r (1, 1, 1)$ with
$\varepsilon_r \to 0$, $\mathcal{L}(w_r) \to 0$, and $\rho(r) \equiv 0$, yet the limit direction
$\hat{w} = (1/\sqrt{3})(1, 1, 1)$ is not positively proportional to the general-$\beta_2$ proxy
expression for any $c \in \Delta^2$ (because the main term vanishes identically on $w_r$). -/
theorem erratum_direction_newproxy_vanishing_limit_counterexample :
    ∃ tStar : ℝ, 4 < tStar ∧ tStar < 5 ∧
      let X := cyclicData3 tStar
      let wHat : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt 3) • ones3
      let η : ℕ → ℝ := polyLR 1
      let ε : ℕ → EuclideanSpace ℝ (Fin 3) := fun r ↦ -((Real.log ((r : ℝ) + 2))⁻¹) • ones3
      let w : ℕ → EuclideanSpace ℝ (Fin 3) :=
        fun r ↦ (∑ s ∈ Finset.range r, η s * (Real.log ((s : ℝ) + 2))⁻¹) • ones3
      IsLinearlySeparable X ∧ HasNonzeroCoords X ∧
      IsAdmissibleLR η ∧ HasAsymptoticLRRatio η ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ r : ℕ, w (r + 1) - w r = -η r • ((WithLp.toLp 2 fun k : Fin 3 ↦
        ∑ i : Fin 3, sampleGrad .exp X i (w r) k /
          Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j *
            (sampleGrad .exp X j (w r) k) ^ 2)) + ε r)) ∧
      Tendsto (fun r ↦ empLoss .exp X (w r)) atTop (𝓝 0) ∧
      (∀ r : ℕ, w r = ‖w r‖ • wHat + 0) ∧
      (∀ c ∈ Convex.probSimplex (Fin 3),
        (∀ i k : Fin 3,
          0 < ∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (c j) ^ 2 * (X j k) ^ 2) ∧
        ¬ PosProp wHat (WithLp.toLp 2 fun k : Fin 3 ↦
          ∑ i : Fin 3, (c i * X i k) /
            Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j *
              (c j) ^ 2 * (X j k) ^ 2))) := by
  obtain ⟨tStar, ht4, ht5, hFt⟩ := exists_cyclicF_root; refine ⟨tStar, ht4, ht5, ?_⟩
  intro X wHat η ε w
  have hinner : ∀ i : Fin 3, ⟪ones3, X i⟫_ℝ = tStar - 2 := fun i ↦ by
    rw [inner_eq_sum, Fin.sum_univ_three]; fin_cases i <;> simp [ones3, X, cyclicData3] <;> ring
  have hnz : HasNonzeroCoords X := (hasNonzeroCoords_iff _).mpr fun i k ↦ by
    change (if k = i then tStar else -1) ≠ 0; split_ifs <;> linarith
  have hspade_zero : ∀ r : ℕ, (WithLp.toLp 2 fun k : Fin 3 ↦
      ∑ i : Fin 3, sampleGrad .exp X i (w r) k /
        Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j *
          (sampleGrad .exp X j (w r) k) ^ 2)) = 0 := fun r ↦ by
    set g : ℝ := ∑ s ∈ Finset.range r, η s * (Real.log ((s : ℝ) + 2))⁻¹
    set a : ℝ := Real.exp (-(g * (tStar - 2))); have ha_pos : 0 < a := Real.exp_pos _
    have hsg : ∀ i k : Fin 3, sampleGrad .exp X i (w r) k = -a * X i k := fun i k ↦ by
      rw [sampleGrad_apply, SurrogateLoss.deriv_exp]; dsimp [w]; rw [real_inner_smul_left, hinner]
    ext k; change ∑ i : Fin 3, sampleGrad .exp X i (w r) k /
      Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j *
        (sampleGrad .exp X j (w r) k) ^ 2) = 0
    simp_rw [hsg _ k, show ∀ i : Fin 3,
        ∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (-a * X j k) ^ 2 =
        a ^ 2 * ∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (X j k) ^ 2 from fun i ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le, neg_mul, neg_div,
      mul_div_mul_left _ _ ha_pos.ne']
    rw [Finset.sum_neg_distrib, neg_eq_zero, show ∑ i : Fin 3, X i k /
        Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (X j k) ^ 2) = cyclicF tStar by
      fin_cases k <;> simp only [Fin.sum_univ_three, X, cyclicData3, cyclicF, cyclicDiff_def] <;>
        norm_num <;> ring_nf, hFt]
  have hg_top : Tendsto (fun r ↦ ∑ s ∈ Finset.range r, η s * (Real.log ((s : ℝ) + 2))⁻¹)
      atTop atTop := tendsto_sum_inv_mul_log_atTop.congr fun r ↦
    Finset.sum_congr rfl fun s _ ↦ by dsimp [η]; rw [polyLR_apply, Real.rpow_neg_one]
  refine ⟨(isLinearlySeparable_iff _).mpr ⟨ones3, fun i ↦ by rw [hinner i]; linarith⟩,
    hnz, isAdmissibleLR_polyLR zero_lt_one le_rfl, hasAsymptoticLRRatio_polyLR 1,
    by simpa [ε] using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).neg.smul_const ones3,
    fun r ↦ by
      rw [hspade_zero r, zero_add]; dsimp only [w, ε]
      rw [Finset.sum_range_succ, add_smul, add_sub_cancel_left, neg_smul, neg_smul, smul_neg,
        neg_neg, smul_smul],
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hg_top.atTop_mul_const (by linarith : 0 < tStar - 2)))).congr fun r ↦ by
      rw [empLoss_def]
      simp_rw [show ∀ i : Fin 3, sampleLoss .exp X i (w r) = Real.exp (-((∑ s ∈ Finset.range r,
          η s * (Real.log ((s : ℝ) + 2))⁻¹) * (tStar - 2))) from fun i ↦ by
        rw [sampleLoss_def, SurrogateLoss.eval_exp]; dsimp [w]; rw [real_inner_smul_left, hinner]]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Function.comp_def]; ring,
    fun r ↦ by
      have hg_nn : 0 ≤ ∑ s ∈ Finset.range r, η s * (Real.log ((s : ℝ) + 2))⁻¹ :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (by dsimp [η]; rw [polyLR_apply]; positivity)
          (inv_nonneg.mpr (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])))
      have hones : ‖ones3‖ = Real.sqrt 3 := by
        rw [← Real.sqrt_sq (norm_nonneg ones3), norm_sq_eq_sum, Fin.sum_univ_three]
        simp only [ones3]; norm_num
      rw [add_zero]; dsimp only [w, wHat]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg_nn, hones, smul_smul]
      congr 1; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'],
    fun c hc ↦ ?_⟩
  have ⟨hc_nn, hc_sum⟩ := Convex.mem_probSimplex_iff.mp hc; refine ⟨fun i k ↦ ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, 0 < c j₀ := by
      by_contra h; push Not at h
      linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (h j) (hc_nn j)]
    exact Finset.sum_pos' (fun j _ ↦ by positivity)
      ⟨j₀, Finset.mem_univ _, mul_pos (mul_pos (pow_pos (by norm_num) _) (sq_pos_of_pos hj₀))
        (sq_pos_of_ne_zero ((hasNonzeroCoords_iff _).mp hnz j₀ k))⟩
  · rw [posProp_iff]; rintro ⟨α, hα, heq⟩
    obtain ⟨k, _, hk_min⟩ :=
      Finset.exists_min_image Finset.univ (fun j : Fin 3 ↦ c j) Finset.univ_nonempty
    have hcoord_pos : 0 < ∑ i : Fin 3, (c i * X i k) /
        Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (c j) ^ 2 * (X j k) ^ 2) := by
      have hk := congrArg (· k) heq
      simp only [wHat, ones3, PiLp.smul_apply, smul_eq_mul, mul_one] at hk
      nlinarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
    have hcoord_le : ∑ i : Fin 3, (c i * X i k) /
        Real.sqrt (∑ j : Fin 3, (1 / 4 : ℝ) ^ cyclicDiff i j * (c j) ^ 2 * (X j k) ^ 2) ≤ 0 := by
      rcases eq_or_lt_of_le (hc_nn k) with hck0 | hck_pos
      · refine Finset.sum_nonpos fun i _ ↦ div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)
        by_cases hik : i = k
        · subst hik; rw [← hck0, zero_mul]
        · rw [show X i k = -1 from ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hik)]
          linarith [hc_nn i]
      · have hred_k : ∀ (a b d : ℝ), 0 < a → a ≤ b → a ≤ d →
            (a * tStar) / Real.sqrt (a ^ 2 * tStar ^ 2 + (1 / 16 : ℝ) * b ^ 2 +
              (1 / 4 : ℝ) * d ^ 2) + (b * (-1)) / Real.sqrt ((1 / 4 : ℝ) * a ^ 2 * tStar ^ 2 +
              b ^ 2 + (1 / 16 : ℝ) * d ^ 2) + (d * (-1)) / Real.sqrt ((1 / 16 : ℝ) * a ^ 2 *
              tStar ^ 2 + (1 / 4 : ℝ) * b ^ 2 + d ^ 2) ≤ 0 := fun a b d ha hab had ↦ by
          set u := b / a; set v := d / a
          have hfac : ∀ x y : ℝ, a * x / Real.sqrt (a ^ 2 * y) = x / Real.sqrt y := fun x y ↦ by
            rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_div_mul_left _ _ ha.ne']
          have hle := cyclicV0_nonpos ht4 ht5 hFt
            ((one_le_div ha).mpr hab) ((one_le_div ha).mpr had)
          rw [show b = a * u from (mul_div_cancel₀ b ha.ne').symm,
            show d = a * v from (mul_div_cancel₀ d ha.ne').symm,
            show a ^ 2 * tStar ^ 2 + (1 / 16 : ℝ) * (a * u) ^ 2 + (1 / 4 : ℝ) * (a * v) ^ 2 =
              a ^ 2 * (tStar ^ 2 + u ^ 2 / 16 + v ^ 2 / 4) by ring,
            show (1 / 4 : ℝ) * a ^ 2 * tStar ^ 2 + (a * u) ^ 2 + (1 / 16 : ℝ) * (a * v) ^ 2 =
              a ^ 2 * (tStar ^ 2 / 4 + u ^ 2 + v ^ 2 / 16) by ring,
            show (1 / 16 : ℝ) * a ^ 2 * tStar ^ 2 + (1 / 4 : ℝ) * (a * u) ^ 2 + (a * v) ^ 2 =
              a ^ 2 * (tStar ^ 2 / 16 + u ^ 2 / 4 + v ^ 2) by ring, mul_assoc a u, mul_assoc a v,
            hfac, hfac, hfac, mul_neg_one, mul_neg_one, neg_div, neg_div]
          rw [cyclicV0] at hle; linarith
        fin_cases k <;> simp only [Fin.sum_univ_three, X, cyclicData3, cyclicDiff_def]
        · convert hred_k (c 0) (c 1) (c 2) hck_pos (hk_min 1 (Finset.mem_univ _))
            (hk_min 2 (Finset.mem_univ _)) using 1; norm_num
        · convert hred_k (c 1) (c 2) (c 0) hck_pos (hk_min 2 (Finset.mem_univ _))
            (hk_min 0 (Finset.mem_univ _)) using 1; norm_num; ring_nf
        · convert hred_k (c 2) (c 0) (c 1) hck_pos (hk_min 0 (Finset.mem_univ _))
            (hk_min 1 (Finset.mem_univ _)) using 1; norm_num; ring_nf
    linarith

/-! ### 9. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity witness for Scaled Rademacher `Inc-Adam` results on the
2D dataset `sr2Data` with $\beta_1 = 1/4, \beta_2 = 1/2$, and $\eta = \mathrm{polyLR}\,1$. -/
theorem nonvacuity_sr_dataset :
    IsScaledRademacher sr2Data ∧ IsAdmissibleLR (polyLR 1) ∧ HasAsymptoticLRRatio (polyLR 1) ∧
    (0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    ((2 / 3 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    IsL2MaxMarginDir sr2Data sr2L2MaxMarginDir ∧ sr2L2MaxMarginDir ≠ sr2BasisZero :=
  ⟨sr2Data_isScaledRademacher, isAdmissibleLR_polyLR zero_lt_one le_rfl,
    hasAsymptoticLRRatio_polyLR 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, le_rfl⟩, sr2Data_isL2MaxMarginDir, sr2L2MaxMarginDir_ne_basisZero⟩
/-- Joint intended-domain non-vacuity witness for the 4D shifted-diagonal dataset
$a = (1, 2, 4, 8)$, $\delta = 1/10$, verifying linear separability, nonzero coordinates, LICQ,
positive `AdamProxy` step-size bound, and the exact fixed point `basisZero` with primal solution
`shiftedDiagSol`. -/
theorem nonvacuity_shiftedDiag_fixed_pt :
    let a : Fin 4 → ℝ := ![1, 2, 4, 8]; let δ : ℝ := 1 / 10; let x := shiftedDiagData a δ
    IsLinearlySeparable x ∧ HasNonzeroCoords x ∧ HasAdamLICQ x ∧ 0 < adamProxyStepBound x ∧
    (basisZero : EuclideanSpace ℝ (Fin 4)) ∈ Convex.probSimplex (Fin 4) ∧
    adamFixedPointMap x basisZero = basisZero ∧ adamPrimal x basisZero = shiftedDiagSol a δ := by
  intro a δ x; have hδ : 0 < δ := (by norm_num); have ha0 : 0 < a 0 := by simp [a]
  have hmono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢ <;> norm_num
  have hsep := shiftedDiagData_isLinearlySeparable hδ ha0 hmono
  have hnz := shiftedDiagData_hasNonzeroCoords hδ ha0 hmono
  have hfp := example_shiftedDiag_fixed_point hδ ha0 hmono
  exact ⟨hsep, hnz, shiftedDiagData_hasAdamLICQ_of_strictDiagDom hδ.le
    (fun i ↦ by fin_cases i <;> simp [a, δ] <;> norm_num),
    adamProxyStepBound_pos hsep hnz, hfp.1, hfp.2.2.2.2.2, hfp.2.2.2.2.1⟩
/-- Joint intended-domain non-vacuity witness for mini-batch `Inc-Signum` (`thm_signum`) on
`sr2Data` ($N = d = 2$) with $b = 1 < N$, $b \mid N$, $\delta = 1/2$, $\eta = \mathrm{polyLR}\,1$,
and $\beta = 1 - \mathrm{signumEps}(\mathrm{sr2Data}, 1, 1/2) / 2$, yielding the concrete
asymptotic normalized margin lower bound
$5/6 \le \liminf_t \min_i \langle w_t, x_i \rangle / \|w_t\|_\infty$. -/
theorem nonvacuity_signum (ℓ : SurrogateLoss) :
    let β : ℝ := 1 - signumEps sr2Data 1 (1 / 2) / 2
    let f : ℕ → ℝ := fun t ↦
      minMargin sr2Data (incSignumW ℓ sr2Data (polyLR 1) β 1 0 t) /
        lInfNorm (incSignumW ℓ sr2Data (polyLR 1) β 1 0 t)
    IsLinearlySeparable sr2Data ∧ (0 < (1 : ℕ) ∧ (1 : ℕ) < 2 ∧ 1 ∣ 2) ∧
    IsAdmissibleLR (polyLR 1) ∧ 0 < signumEps sr2Data 1 (1 / 2) ∧
    (1 - signumEps sr2Data 1 (1 / 2) < β ∧ β < 1) ∧ lInfMaxMargin sr2Data = 4 / 3 ∧
    IsCoboundedUnder (· ≥ ·) atTop f ∧ IsBoundedUnder (· ≤ ·) atTop f ∧
    (5 / 6 : ℝ) ≤ Filter.liminf f atTop := by
  intro β f; have hsep := ((isScaledRademacher_iff _).mp sr2Data_isScaledRademacher).2.2
  have hadm := isAdmissibleLR_polyLR (a := 1) zero_lt_one le_rfl
  have heps := signumEps_pos hsep Nat.one_pos (one_dvd 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hβ_lo : 1 - signumEps sr2Data 1 (1 / 2) < β := by dsimp [β]; linarith
  have hβ_hi : β < 1 := by dsimp [β]; linarith
  have hlinf : lInfMaxMargin sr2Data = 4 / 3 := by
    let wInf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 3]
    refine lInfMaxMargin_eq_of_bound (u := wInf)
      (by rw [lInfNorm_le_iff zero_le_one]; intro k; fin_cases k <;> (dsimp [wInf]; norm_num))
      (minMargin_eq_of_le (0 : Fin 2)
        (by rw [inner_eq_sum, Fin.sum_univ_two]; dsimp [wInf, sr2Data]; norm_num) fun i ↦ by
          fin_cases i <;> (rw [inner_eq_sum, Fin.sum_univ_two]; dsimp [wInf, sr2Data]; norm_num))
      fun w hw ↦ by
        have hm0 := minMargin_le sr2Data w 0; have hm1 := minMargin_le sr2Data w 1
        rw [inner_eq_sum, Fin.sum_univ_two] at hm0 hm1
        simp only [sr2Data, Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
        linarith [(le_abs_self _).trans ((abs_coord_le_lInfNorm w 0).trans hw)]
  have hthm := thm_signum ℓ hsep Nat.one_pos (one_dvd 2) hadm (by norm_num : (0 : ℝ) < 1 / 2)
    hβ_lo hβ_hi 0
  exact ⟨hsep, ⟨Nat.one_pos, by omega, one_dvd 2⟩, hadm, heps, ⟨hβ_lo, hβ_hi⟩, hlinf,
    hthm.1, hthm.2.1, by have hlim := hthm.2.2; rw [hlinf] at hlim; linarith⟩

end Papers.arxiv_2510_26303
