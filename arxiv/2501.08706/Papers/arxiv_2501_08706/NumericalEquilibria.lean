module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08706.SteadyState

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Equilibria, Two-Control Branches, and Parametric Contours

Formalization of the numerical steady-state verifications of
Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of Counter-Terrorism Tactics"*
(`arXiv:2501.08706`):

1. **Section 5.3 low-value steady states (`v = 0`, `x < x^S`)**: continuity of
   `reducedEvolution baseCase` on `(0, ∞)` and intermediate-value existence of the stable root
   `x₁ ∈ ((19/40)^20, (1/2)^20)` (`x₁ ≈ 7.945e-7`) and unstable root
   `x₂ ∈ ((4/5)^20, (5/6)^20)` (`x₂ ≈ 0.02061`) below `switchingPoint baseCase = 1/16`.
2. **Sections 5.2 and 6.2 high-value simultaneous two-control steady states (`x > x^S`)**:
   strict antitonicity of the costate-parameterized net flow along `(optWater, optFire)`, unique
   continuous branch `highBranchM` on `[(33/34)^20, (49/50)^20]`, and intermediate-value
   existence of the linear-cost equilibrium (`x_s ∈ ((39/40)^20, (49/50)^20)`) and quadratic-cost
   equilibrium (`x_s ∈ ((33/34)^20, (49/50)^20)`) via `steadyState_characterization_linear` and
   `steadyState_characterization_quad`.
3. **Section 5.4 Table 2 parametric study**: all 11 `(γ, β)` pairs along the `x_s ≈ 0.4` contour,
   the quadratic surrogate `table2Surrogate`, strict admissibility, `x^S < 0.4`, and contour
   residual `< 0.005`.

## Main declarations

- `Papers.arxiv_2501_08706.continuousOn_reducedEvolution_baseCase`,
  `Papers.arxiv_2501_08706.reducedEvolution_baseCase_low1_neg`,
  `Papers.arxiv_2501_08706.reducedEvolution_baseCase_low1_pos`,
  `Papers.arxiv_2501_08706.exists_lowSteadyState1_baseCase`,
  `Papers.arxiv_2501_08706.reducedEvolution_baseCase_low2_pos`,
  `Papers.arxiv_2501_08706.reducedEvolution_baseCase_low2_neg`,
  `Papers.arxiv_2501_08706.exists_lowSteadyState2_baseCase`,
  `Papers.arxiv_2501_08706.exists_two_lowSteadyStates_baseCase`.
- `Papers.arxiv_2501_08706.strictAntiOn_flow_optControls_baseCase`,
  `Papers.arxiv_2501_08706.flow_optControls_baseCase_zero_pos`,
  `Papers.arxiv_2501_08706.flow_optControls_baseCase_fifty_neg`,
  `Papers.arxiv_2501_08706.existsUnique_highBranchM`,
  `Papers.arxiv_2501_08706.highBranchM`,
  `Papers.arxiv_2501_08706.continuousOn_highBranchM`,
  `Papers.arxiv_2501_08706.linearCostateResidual`,
  `Papers.arxiv_2501_08706.quadCostateResidual`,
  `Papers.arxiv_2501_08706.linearCostateResidual_neg_at_39_40`,
  `Papers.arxiv_2501_08706.linearCostateResidual_pos_at_49_50`,
  `Papers.arxiv_2501_08706.exists_highSteadyState_linear_baseCase`,
  `Papers.arxiv_2501_08706.quadCostateResidual_neg_at_33_34`,
  `Papers.arxiv_2501_08706.quadCostateResidual_pos_at_49_50`,
  `Papers.arxiv_2501_08706.exists_highSteadyState_quad_baseCase`,
  `Papers.arxiv_2501_08706.exists_highSteadyState_quad_baseCase_spec`.
- `Papers.arxiv_2501_08706.table2GridPairs`,
  `Papers.arxiv_2501_08706.table2Surrogate`,
  `Papers.arxiv_2501_08706.table2GridPairs_strictAdmissible_and_above_switchingPoint`.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 4 L479--488;
  Section 5.2 L584--602; Section 5.3 L723--777, Eq. `(steady-states-pequenos)`, Fig. 6;
  Section 5.4 L835--1001, Eq. `(960)`--`(961)`, Table 2 L972--990; Section 6.2 L1148--1155).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-! ### Base-case parameter identities, power-of-20 evaluations, and log bounds -/

private lemma baseCase_τ_eq : baseCase.τ = 1 / 100000 := rfl
private lemma baseCase_ρ_eq : baseCase.ρ = 1 := rfl
private lemma baseCase_k_eq : baseCase.k = 1 / 20 := rfl
private lemma baseCase_α_eq : baseCase.α = 3 / 4 := rfl
private lemma baseCase_μ_eq : baseCase.μ = 1 / 20 := rfl
private lemma baseCase_β_eq : baseCase.β = 1 / 100 := rfl
private lemma baseCase_θ_eq : baseCase.θ = 1 / 10 := rfl
private lemma baseCase_γ_eq : baseCase.γ = 1 / 10 := rfl
private lemma baseCase_c_eq : baseCase.c = 1 := rfl
private lemma baseCase_r_eq : baseCase.r = 1 / 20 := rfl

private lemma pow20_rpow_nat {q : ℝ} (hq : 0 < q) {e : ℝ} {n : ℕ}
    (he : (20 : ℝ) * e = n) : (q ^ (20 : ℕ)) ^ e = q ^ n := by
  rw [← Real.rpow_natCast q 20, ← Real.rpow_mul hq.le,
    show ((20 : ℕ) : ℝ) = (20 : ℝ) by norm_num, he, Real.rpow_natCast]

private lemma pow20_rpow_neg_nat {q : ℝ} (hq : 0 < q) {e : ℝ} {n : ℕ}
    (he : (20 : ℝ) * e = -(n : ℝ)) : (q ^ (20 : ℕ)) ^ e = (q ^ n)⁻¹ := by
  rw [← Real.rpow_natCast q 20, ← Real.rpow_mul hq.le,
    show ((20 : ℕ) : ℝ) = (20 : ℝ) by norm_num, he, Real.rpow_neg hq.le, Real.rpow_natCast]

private noncomputable def logSeriesLo (y : ℝ) : ℝ :=
  let t := (y - 1) / (y + 1)
  2 * (t + t ^ 3 / 3)

private lemma logSeriesLo_apply (y : ℝ) :
    logSeriesLo y = 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3) := rfl

private noncomputable def logSeriesHi (y : ℝ) : ℝ :=
  let t := (y - 1) / (y + 1)
  2 * (t + t ^ 3 / 3 + t ^ 5 / (1 - t ^ 2))

private lemma logSeriesHi_apply (y : ℝ) :
    logSeriesHi y =
      2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 +
        ((y - 1) / (y + 1)) ^ 5 / (1 - ((y - 1) / (y + 1)) ^ 2)) := rfl

private lemma log_div_param {y : ℝ} (hy : 1 < y) :
    let t := (y - 1) / (y + 1)
    0 ≤ t ∧ t < 1 ∧ (1 + t) / (1 - t) = y := by
  intro t
  have hy1 : 0 < y + 1 := by linarith
  have ht_lt : t < 1 := by rw [div_lt_one hy1]; linarith
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
  exact ⟨div_nonneg (by linarith) hy1.le, ht_lt,
    by dsimp only [t]; field_simp [hy1.ne']; ring⟩

private lemma logSeriesLo_le_log {y : ℝ} (hy : 1 ≤ y) : logSeriesLo y ≤ Real.log y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp [logSeriesLo_apply]
  · obtain ⟨ht_nn, ht_lt, hdiv⟩ := log_div_param hy1
    have hsum := Real.sum_range_le_log_div ht_nn ht_lt 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hdiv] at hsum
    rw [logSeriesLo_apply]; norm_num at hsum; linarith

private lemma log_le_logSeriesHi {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ logSeriesHi y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · simp [logSeriesHi_apply]
  · obtain ⟨ht_nn, ht_lt, hdiv⟩ := log_div_param hy1
    have hsum := Real.log_div_le_sum_range_add ht_nn ht_lt 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hdiv] at hsum
    rw [logSeriesHi_apply]; norm_num at hsum; linarith

/-! ### Section 5.3: Low-value steady states (`v = 0`) for `baseCase` -/

private lemma flow_zero_zero_pos_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < flow baseCase x 0 0 := by
  have hx_le : x ≤ x ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  rw [flow_zero_left, baseCase_τ_eq, baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_μ_eq,
    baseCase_γ_eq]
  simp only [mul_zero, add_zero, Real.log_one]; linarith

private lemma waterFeedback_baseCase_zero_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < waterFeedback baseCase 0 x :=
  (waterFeedback_pos_iff baseCase (by rw [baseCase_β_eq]; norm_num) 0 hx0).mpr
    (by simpa only [flow_zero_left] using flow_zero_zero_pos_of_le_one hx0 hx1)

private lemma log_one_add_waterFeedback (p : CounterTerrorParams) (v x : ℝ) :
    Real.log (1 + waterFeedback p v x) = waterFeedbackArg p v x := by
  rw [waterFeedback_apply, show 1 + (-1 + Real.exp (waterFeedbackArg p v x)) =
    Real.exp (waterFeedbackArg p v x) by ring, Real.log_exp]

private lemma continuousOn_waterFeedbackArg_baseCase :
    ContinuousOn (waterFeedbackArg baseCase 0) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x ^ (-baseCase.θ)) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ x ^ baseCase.α) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hlin : ContinuousOn (fun x : ℝ ↦ baseCase.τ + (1 + baseCase.ρ * 0) * baseCase.k *
      x ^ baseCase.α - baseCase.μ * x - baseCase.γ * Real.log (1 + 0) * x) (Ioi 0) :=
    ((continuousOn_const.add (continuousOn_const.mul h2)).sub
      (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul continuousOn_id)
  exact ((h1.mul hlin).div_const baseCase.β).congr fun x _ ↦ waterFeedbackArg_apply baseCase 0 x

/-- Continuity of `reducedEvolution baseCase` on `(0, ∞)` (Section 5.3). -/
theorem continuousOn_reducedEvolution_baseCase :
    ContinuousOn (reducedEvolution baseCase) (Ioi 0) := by
  have hβ : 0 < baseCase.β := by rw [baseCase_β_eq]; norm_num
  have hr : baseCase.r ≠ 0 := by rw [baseCase_r_eq]; norm_num
  have hfb : ContinuousOn (waterFeedback baseCase 0) (Ioi 0) :=
    (continuousOn_const.add continuousOn_waterFeedbackArg_baseCase.rexp).congr fun x _ ↦
      waterFeedback_apply baseCase 0 x
  have hα1 : ContinuousOn (fun x : ℝ ↦ x ^ (baseCase.α - 1)) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hθ1 : ContinuousOn (fun x : ℝ ↦ x ^ (baseCase.θ - 1)) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hθ : ContinuousOn (fun x : ℝ ↦ x ^ baseCase.θ) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 + waterFeedback baseCase 0 x)) (Ioi 0) :=
    (continuousOn_const.add hfb).log fun x _ ↦ by
      simp only [Pi.add_apply]; linarith [neg_one_lt_waterFeedback baseCase 0 x]
  have hfx : ContinuousOn (fun x : ℝ ↦ flowDerivX baseCase x (waterFeedback baseCase 0 x) 0)
      (Ioi 0) :=
    ((((continuousOn_const.mul hα1).sub continuousOn_const).sub
      (((continuousOn_const.mul hlog).mul continuousOn_const).mul hθ1)).sub
      continuousOn_const).congr fun x _ ↦ flowDerivX_apply baseCase x (waterFeedback baseCase 0 x) 0
  have hdiv : ContinuousOn (fun x : ℝ ↦ 2 * waterFeedback baseCase 0 x *
      (1 + waterFeedback baseCase 0 x) / (baseCase.β * x ^ baseCase.θ)) (Ioi 0) :=
    ((continuousOn_const.mul hfb).mul (continuousOn_const.add hfb)).div
      (continuousOn_const.mul hθ) fun x hx ↦
      (mul_pos hβ (Real.rpow_pos_of_pos (mem_Ioi.mp hx) _)).ne'
  exact (continuousOn_const.sub ((continuousOn_const.sub hfx).mul hdiv)).congr fun x hx ↦
    reducedEvolution_eq baseCase hβ hr (mem_Ioi.mp hx)

private noncomputable def lowBoundArg (q : ℝ) : ℝ :=
  (q ^ 2)⁻¹ * (1 / 100000 + 1 / 20 * q ^ 15 - 1 / 20 * q ^ 20) / (1 / 100)

private noncomputable def lowBoundFx (q : ℝ) : ℝ :=
  1 / 20 * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 - 1 / 100 * lowBoundArg q * (1 / 10) * (q ^ 18)⁻¹

private lemma waterFeedbackArg_baseCase_pow20 {q : ℝ} (hq : 0 < q) :
    waterFeedbackArg baseCase 0 (q ^ (20 : ℕ)) = lowBoundArg q := by
  rw [waterFeedbackArg_apply, lowBoundArg, baseCase_θ_eq, baseCase_τ_eq, baseCase_ρ_eq,
    baseCase_k_eq, baseCase_α_eq, baseCase_μ_eq, baseCase_γ_eq, baseCase_β_eq,
    pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * -(1 / 10 : ℝ) = -((2 : ℕ) : ℝ)),
    pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (3 / 4 : ℝ) = (15 : ℕ))]
  simp only [mul_zero, add_zero, one_mul, Real.log_one, zero_mul, sub_zero]

private lemma flowDerivX_baseCase_zero_pow20 {q : ℝ} (hq : 0 < q) :
    flowDerivX baseCase (q ^ (20 : ℕ)) (waterFeedback baseCase 0 (q ^ (20 : ℕ))) 0 =
      lowBoundFx q := by
  rw [flowDerivX_apply, lowBoundFx, log_one_add_waterFeedback, waterFeedbackArg_baseCase_pow20 hq,
    baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_μ_eq, baseCase_β_eq, baseCase_θ_eq,
    baseCase_γ_eq,
    pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((3 / 4 : ℝ) - 1) = -((5 : ℕ) : ℝ)),
    pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((1 / 10 : ℝ) - 1) = -((18 : ℕ) : ℝ))]
  simp only [mul_zero, add_zero, one_mul, Real.log_one, sub_zero]

private lemma reducedEvolution_baseCase_pow20_eq {q : ℝ} (hq : 0 < q) :
    reducedEvolution baseCase (q ^ (20 : ℕ)) = 1 - (1 / 20 - lowBoundFx q) *
      (2 * waterFeedback baseCase 0 (q ^ (20 : ℕ)) * (1 + waterFeedback baseCase 0 (q ^ (20 : ℕ))) /
        (1 / 100 * q ^ 2)) := by
  have hβ : 0 < baseCase.β := by rw [baseCase_β_eq]; norm_num
  have hr : baseCase.r ≠ 0 := by rw [baseCase_r_eq]; norm_num
  rw [reducedEvolution_eq baseCase hβ hr (pow_pos hq 20), flowDerivX_baseCase_zero_pow20 hq,
    baseCase_c_eq, baseCase_r_eq, baseCase_β_eq, baseCase_θ_eq,
    pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ))]

private lemma reducedEvolution_baseCase_le_of_lt_r {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hfx : lowBoundFx q < 1 / 20) :
    reducedEvolution baseCase (q ^ (20 : ℕ)) ≤ 1 - (1 / 20 - lowBoundFx q) *
      (2 * lowBoundArg q * (1 + lowBoundArg q) / (1 / 100 * q ^ 2)) := by
  set a := lowBoundArg q; set u := waterFeedback baseCase 0 (q ^ (20 : ℕ))
  have hu_pos : 0 < u := waterFeedback_baseCase_zero_pos (pow_pos hq 20) (pow_le_one₀ hq.le hq1)
  have hu_eq : u = -1 + Real.exp a := by
    dsimp only [u]; rw [waterFeedback_apply, waterFeedbackArg_baseCase_pow20 hq]
  have ha_le_u : a ≤ u := by linarith [Real.add_one_le_exp a]
  have ha_pos : 0 < a := Real.one_lt_exp_iff.mp (by linarith)
  have hdiv : 2 * a * (1 + a) / (1 / 100 * q ^ 2) ≤ 2 * u * (1 + u) / (1 / 100 * q ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 1 / 20 - lowBoundFx q)
  rw [reducedEvolution_baseCase_pow20_eq hq]; linarith

private lemma reducedEvolution_baseCase_ge_of_lt_r {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (ha1 : lowBoundArg q < 1) (hfx : lowBoundFx q < 1 / 20) :
    1 - (1 / 20 - lowBoundFx q) *
      (2 * (lowBoundArg q / (1 - lowBoundArg q)) * (1 / (1 - lowBoundArg q)) /
        (1 / 100 * q ^ 2)) ≤ reducedEvolution baseCase (q ^ (20 : ℕ)) := by
  set a := lowBoundArg q; set u := waterFeedback baseCase 0 (q ^ (20 : ℕ))
  have hu_pos : 0 < u := waterFeedback_baseCase_zero_pos (pow_pos hq 20) (pow_le_one₀ hq.le hq1)
  have hu_eq : u = -1 + Real.exp a := by
    dsimp only [u]; rw [waterFeedback_apply, waterFeedbackArg_baseCase_pow20 hq]
  have ha_pos : 0 < a := Real.one_lt_exp_iff.mp (by linarith)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hexp_le : Real.exp a ≤ 1 / (1 - a) := by
    have hneg : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    rw [Real.exp_neg] at hneg; simpa only [inv_inv, one_div] using inv_anti₀ h1a hneg
  have hu1_le : 1 + u ≤ 1 / (1 - a) := by linarith
  have hu_le : u ≤ a / (1 - a) := by
    have hsub : 1 / (1 - a) - 1 = a / (1 - a) := by field_simp [h1a.ne']; ring
    linarith
  have hprod : 2 * u * (1 + u) ≤ 2 * (a / (1 - a)) * (1 / (1 - a)) :=
    mul_le_mul (by linarith) hu1_le (by linarith)
      (mul_nonneg zero_le_two (div_nonneg ha_pos.le h1a.le))
  have hdiv : 2 * u * (1 + u) / (1 / 100 * q ^ 2) ≤
      2 * (a / (1 - a)) * (1 / (1 - a)) / (1 / 100 * q ^ 2) :=
    div_le_div_of_nonneg_right hprod (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 1 / 20 - lowBoundFx q)
  dsimp only [u, a] at hmul; rw [reducedEvolution_baseCase_pow20_eq hq]; linarith

/-- Negative sign of `reducedEvolution baseCase` at `(19 / 40) ^ 20` (`≈ 3.419e-7`). -/
theorem reducedEvolution_baseCase_low1_neg :
    reducedEvolution baseCase ((19 / 40 : ℝ) ^ 20) < 0 := by
  have hle := reducedEvolution_baseCase_le_of_lt_r (q := 19 / 40) (by norm_num) (by norm_num)
    (by dsimp [lowBoundFx, lowBoundArg]; norm_num)
  have hnum : 1 - (1 / 20 - lowBoundFx (19 / 40)) * (2 * lowBoundArg (19 / 40) *
      (1 + lowBoundArg (19 / 40)) / (1 / 100 * (19 / 40 : ℝ) ^ 2)) < 0 := by
    dsimp [lowBoundFx, lowBoundArg]; norm_num
  linarith

/-- Positive sign of `reducedEvolution baseCase` at `(1 / 2) ^ 20` (`≈ 9.537e-7`). -/
theorem reducedEvolution_baseCase_low1_pos :
    0 < reducedEvolution baseCase ((1 / 2 : ℝ) ^ 20) := by
  have hge := reducedEvolution_baseCase_ge_of_lt_r (q := 1 / 2) (by norm_num) (by norm_num)
    (by dsimp [lowBoundArg]; norm_num) (by dsimp [lowBoundFx, lowBoundArg]; norm_num)
  have hnum : 0 < 1 - (1 / 20 - lowBoundFx (1 / 2)) *
      (2 * (lowBoundArg (1 / 2) / (1 - lowBoundArg (1 / 2))) * (1 / (1 - lowBoundArg (1 / 2))) /
        (1 / 100 * (1 / 2 : ℝ) ^ 2)) := by
    dsimp [lowBoundFx, lowBoundArg]; norm_num
  linarith

/-- Positive sign of `reducedEvolution baseCase` at `(4 / 5) ^ 20` (`≈ 0.01153`). -/
theorem reducedEvolution_baseCase_low2_pos :
    0 < reducedEvolution baseCase ((4 / 5 : ℝ) ^ 20) := by
  have hq : (0 : ℝ) < 4 / 5 := by norm_num
  have hu := waterFeedback_baseCase_zero_pos (pow_pos hq 20) (pow_le_one₀ hq.le (by norm_num))
  have hfx : 1 / 20 < lowBoundFx (4 / 5) := by dsimp [lowBoundFx, lowBoundArg]; norm_num
  rw [reducedEvolution_baseCase_pow20_eq hq]
  have hfac : 0 < 2 * waterFeedback baseCase 0 ((4 / 5 : ℝ) ^ (20 : ℕ)) *
      (1 + waterFeedback baseCase 0 ((4 / 5 : ℝ) ^ (20 : ℕ))) / (1 / 100 * (4 / 5 : ℝ) ^ 2) := by
    positivity
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hfx) hfac]

/-- Negative sign of `reducedEvolution baseCase` at `(5 / 6) ^ 20` (`≈ 0.02608`). -/
theorem reducedEvolution_baseCase_low2_neg :
    reducedEvolution baseCase ((5 / 6 : ℝ) ^ 20) < 0 := by
  have hle := reducedEvolution_baseCase_le_of_lt_r (q := 5 / 6) (by norm_num) (by norm_num)
    (by dsimp [lowBoundFx, lowBoundArg]; norm_num)
  have hnum : 1 - (1 / 20 - lowBoundFx (5 / 6)) * (2 * lowBoundArg (5 / 6) *
      (1 + lowBoundArg (5 / 6)) / (1 / 100 * (5 / 6 : ℝ) ^ 2)) < 0 := by
    dsimp [lowBoundFx, lowBoundArg]; norm_num
  linarith

private lemma lowSteadyState_of_bracket {a b : ℝ} (ha : 0 < a) (hbS : b < switchingPoint baseCase)
    (hb1 : b ≤ 1) (hzero : ∃ x ∈ Ioo a b, reducedEvolution baseCase x = 0) :
    ∃ x ∈ Ioo a b, x < switchingPoint baseCase ∧ 0 < waterFeedback baseCase 0 x ∧
      flow baseCase x (waterFeedback baseCase 0 x) 0 = 0 ∧
      reducedEvolution baseCase x = 0 ∧
      flowDerivX baseCase x (waterFeedback baseCase 0 x) 0 < baseCase.r := by
  obtain ⟨x, hx_mem, hx_L⟩ := hzero
  have hx_pos : 0 < x := ha.trans hx_mem.1
  have hu_pos := waterFeedback_baseCase_zero_pos hx_pos (hx_mem.2.le.trans hb1)
  have hβ : 0 < baseCase.β := by rw [baseCase_β_eq]; norm_num
  have hr : baseCase.r ≠ 0 := by rw [baseCase_r_eq]; norm_num
  have hL_eq := reducedEvolution_eq baseCase hβ hr hx_pos
  rw [hx_L] at hL_eq
  have hxθ : 0 < x ^ baseCase.θ := Real.rpow_pos_of_pos hx_pos baseCase.θ
  have hfac : 0 < 2 * waterFeedback baseCase 0 x * (1 + waterFeedback baseCase 0 x) /
      (baseCase.β * x ^ baseCase.θ) := by positivity
  have hc : 0 < baseCase.c := by rw [baseCase_c_eq]; norm_num
  have hprod_pos : 0 < (baseCase.r - flowDerivX baseCase x (waterFeedback baseCase 0 x) 0) *
      (2 * waterFeedback baseCase 0 x * (1 + waterFeedback baseCase 0 x) /
        (baseCase.β * x ^ baseCase.θ)) := by linarith
  exact ⟨x, hx_mem, hx_mem.2.trans hbS, hu_pos, flow_waterFeedback_eq_zero baseCase hβ 0 hx_pos,
    hx_L, sub_pos.mp (pos_of_mul_pos_left hprod_pos hfac.le)⟩

/-- Existence of the stable low-value steady state `x₁ ∈ ((19/40)^20, (1/2)^20)` (`x₁ ≈ 7.945e-7`)
for `baseCase` (Section 5.3 L734, Fig. 6). -/
theorem exists_lowSteadyState1_baseCase :
    ∃ x₁ ∈ Ioo ((19 / 40 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20),
      x₁ < switchingPoint baseCase ∧ 0 < waterFeedback baseCase 0 x₁ ∧
        flow baseCase x₁ (waterFeedback baseCase 0 x₁) 0 = 0 ∧
        reducedEvolution baseCase x₁ = 0 ∧
        flowDerivX baseCase x₁ (waterFeedback baseCase 0 x₁) 0 < baseCase.r :=
  lowSteadyState_of_bracket (by norm_num) (by rw [baseCase_switchingPoint_eq]; norm_num)
    (by norm_num) (intermediate_value_Ioo (by norm_num) (continuousOn_reducedEvolution_baseCase.mono
      fun _ hx ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < (19 / 40 : ℝ) ^ 20) hx.1)
      ⟨reducedEvolution_baseCase_low1_neg, reducedEvolution_baseCase_low1_pos⟩)

/-- Existence of the unstable low-value steady state `x₂ ∈ ((4/5)^20, (5/6)^20)` (`x₂ ≈ 0.02061`)
for `baseCase` (Section 5.3 L734, Fig. 6). -/
theorem exists_lowSteadyState2_baseCase :
    ∃ x₂ ∈ Ioo ((4 / 5 : ℝ) ^ 20) ((5 / 6 : ℝ) ^ 20),
      x₂ < switchingPoint baseCase ∧ 0 < waterFeedback baseCase 0 x₂ ∧
        flow baseCase x₂ (waterFeedback baseCase 0 x₂) 0 = 0 ∧
        reducedEvolution baseCase x₂ = 0 ∧
        flowDerivX baseCase x₂ (waterFeedback baseCase 0 x₂) 0 < baseCase.r :=
  lowSteadyState_of_bracket (by norm_num) (by rw [baseCase_switchingPoint_eq]; norm_num)
    (by norm_num) (intermediate_value_Ioo' (by norm_num)
      (continuousOn_reducedEvolution_baseCase.mono
        fun _ hx ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < (4 / 5 : ℝ) ^ 20) hx.1)
      ⟨reducedEvolution_baseCase_low2_neg, reducedEvolution_baseCase_low2_pos⟩)

/-- Simultaneous existence of both reduced 1D steady states `0 < x₁ < x₂ < switchingPoint baseCase`
witnessing the `-` to `+` (stable) and `+` to `-` (unstable) crossings of `reducedEvolution`
(Section 5.3 L723--777, Fig. 6). -/
theorem exists_two_lowSteadyStates_baseCase :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < switchingPoint baseCase ∧
      x₁ ∈ Ioo ((19 / 40 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20) ∧
      x₂ ∈ Ioo ((4 / 5 : ℝ) ^ 20) ((5 / 6 : ℝ) ^ 20) ∧
      0 < waterFeedback baseCase 0 x₁ ∧ 0 < waterFeedback baseCase 0 x₂ ∧
      flow baseCase x₁ (waterFeedback baseCase 0 x₁) 0 = 0 ∧
      flow baseCase x₂ (waterFeedback baseCase 0 x₂) 0 = 0 ∧
      reducedEvolution baseCase x₁ = 0 ∧ reducedEvolution baseCase x₂ = 0 ∧
      flowDerivX baseCase x₁ (waterFeedback baseCase 0 x₁) 0 < baseCase.r ∧
      flowDerivX baseCase x₂ (waterFeedback baseCase 0 x₂) 0 < baseCase.r := by
  obtain ⟨x₁, hx₁_mem, _, hu₁, hf₁, hL₁, hr₁⟩ := exists_lowSteadyState1_baseCase
  obtain ⟨x₂, hx₂_mem, hx₂S, hu₂, hf₂, hL₂, hr₂⟩ := exists_lowSteadyState2_baseCase
  exact ⟨x₁, x₂, lt_trans (by norm_num) hx₁_mem.1,
    hx₁_mem.2.trans ((by norm_num : (1 / 2 : ℝ) ^ 20 < (4 / 5 : ℝ) ^ 20).trans hx₂_mem.1),
    hx₂S, hx₁_mem, hx₂_mem, hu₁, hu₂, hf₁, hf₂, hL₁, hL₂, hr₁, hr₂⟩

/-! ### Sections 5.2 & 6.2: High-value two-control steady states (`x > x^S`) -/

private lemma mem_Icc_highBranch_pos {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    0 < x ∧ x ≤ 1 ∧ switchingPoint baseCase < x := by
  have hxS : switchingPoint baseCase < x := by
    rw [baseCase_switchingPoint_eq]; exact lt_of_lt_of_le (by norm_num) hx.1
  exact ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num), hxS⟩

private noncomputable def fireStationary (p : CounterTerrorParams) (x m v : ℝ) : ℝ :=
  2 * v + m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))

private lemma fireStationary_apply (p : CounterTerrorParams) (x m v : ℝ) :
    fireStationary p x m v = 2 * v + m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) := rfl

private lemma fireStationary_strictMonoOn (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 ≤ m) : StrictMonoOn (fireStationary p x m) (Ioi (-1 : ℝ)) := by
  intro v₁ hv₁ v₂ _ hlt
  have hdiv : p.γ * x / (1 + v₂) < p.γ * x / (1 + v₁) :=
    div_lt_div_of_pos_left (mul_pos hγ hx) (by linarith [mem_Ioi.mp hv₁]) (by linarith)
  have hmul : m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₁)) ≤
      m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₂)) := mul_le_mul_of_nonneg_left (by linarith) hm
  rw [fireStationary_apply, fireStationary_apply]; linarith

private lemma fireStationary_optFire_eq_zero (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) : fireStationary p x m (optFire p 0 x m) = 0 := by
  simpa only [fireStationary_apply, mul_zero, neg_zero, Real.exp_zero, mul_one] using
    (hasDerivAt_linearHamiltonian_v_eq_zero_iff p 0 hγ hm hx
      (neg_one_lt_optFire p 0 hm hγ hx)).mpr rfl

private lemma le_optFire_of_station_nonpos (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m v₀ : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hv₀ : -1 < v₀) (hd : fireStationary p x m v₀ ≤ 0) :
    v₀ ≤ optFire p 0 x m := by
  by_contra hlt; push Not at hlt
  have hst := fireStationary_strictMonoOn p hγ hx hm.le (neg_one_lt_optFire p 0 hm hγ hx) hv₀ hlt
  rw [fireStationary_optFire_eq_zero p hγ hx hm] at hst; linarith

private lemma optFire_le_of_station_nonneg (p : CounterTerrorParams) (hγ : 0 < p.γ) {x m v₁ : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hv₁ : -1 < v₁) (hd : 0 ≤ fireStationary p x m v₁) :
    optFire p 0 x m ≤ v₁ := by
  by_contra hlt; push Not at hlt
  have hst := fireStationary_strictMonoOn p hγ hx hm.le hv₁ (neg_one_lt_optFire p 0 hm hγ hx) hlt
  rw [fireStationary_optFire_eq_zero p hγ hx hm] at hst; linarith

private lemma strictMonoOn_optWater_m {p : CounterTerrorParams} (hβ : 0 < p.β) {x : ℝ}
    (hx : 0 < x) : StrictMonoOn (fun m ↦ optWater p 0 x m) (Ici 0) := by
  intro m₁ hm₁ m₂ _ hlt
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
  dsimp only; rw [optWater_apply, optWater_apply]
  have h1 : 0 ≤ 2 * p.β * m₁ * Real.exp (p.r * 0) * x ^ p.θ + 1 := by
    have hm1 : 0 ≤ m₁ := mem_Ici.mp hm₁
    have hexp : 0 < Real.exp (p.r * 0) := Real.exp_pos _
    positivity
  have h2 : 2 * p.β * m₁ * Real.exp (p.r * 0) * x ^ p.θ + 1 <
      2 * p.β * m₂ * Real.exp (p.r * 0) * x ^ p.θ + 1 := by
    simp only [mul_zero, Real.exp_zero, mul_one]; nlinarith [mul_pos hβ hxθ]
  linarith [Real.sqrt_lt_sqrt h1 h2]

private lemma strictMonoOn_optFire_m {p : CounterTerrorParams} (hp : p.StrictAdmissible) {x : ℝ}
    (hxS : switchingPoint p < x) : StrictMonoOn (fun m ↦ optFire p 0 x m) (Ici 0) := by
  obtain ⟨hadm, hρ, hα, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hkρx : p.ρ * p.k * x ^ p.α < p.γ * x := lt_of_not_ge <| by
    rw [le_switchingPoint_iff p hρ hk hγ hα hx]; exact not_le_of_gt hxS
  intro m₁ hm₁ m₂ _ hlt
  dsimp only
  rcases eq_or_lt_of_le (mem_Ici.mp hm₁) with rfl | hm₁_pos
  · rw [optFire_lam_zero]; exact (optFire_pos_iff p 0 hlt hx hk.le hρ.le).mpr hkρx
  · have hm₂_pos : 0 < m₂ := hm₁_pos.trans hlt
    have hv₁_pos := (optFire_pos_iff p 0 hm₁_pos hx hk.le hρ.le).mpr hkρx
    have hv₂_gt := neg_one_lt_optFire p 0 hm₂_pos hγ hx
    have hs₁ := fireStationary_optFire_eq_zero p hγ hx hm₁_pos
    have hs₂ := fireStationary_optFire_eq_zero p hγ hx hm₂_pos
    rw [fireStationary_apply] at hs₁ hs₂
    have hdiff_neg : p.k * p.ρ * x ^ p.α - p.γ * x / (1 + optFire p 0 x m₁) < 0 :=
      neg_of_mul_neg_right (by linarith : m₁ * _ < 0) hm₁_pos.le
    by_contra hle; push Not at hle
    have hdiv : p.γ * x / (1 + optFire p 0 x m₁) ≤ p.γ * x / (1 + optFire p 0 x m₂) :=
      div_le_div_of_nonneg_left (mul_pos hγ hx).le (by linarith) (by linarith)
    nlinarith

private lemma optFire_nonneg_of_switchingPoint_lt {p : CounterTerrorParams}
    (hp : p.StrictAdmissible) {x m : ℝ} (hxS : switchingPoint p < x) (hm : 0 ≤ m) :
    0 ≤ optFire p 0 x m := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · rw [optFire_lam_zero]
  · have hlt := strictMonoOn_optFire_m hp hxS (mem_Ici.mpr le_rfl) (mem_Ici.mpr hm) hm_pos
    dsimp only at hlt; rw [optFire_lam_zero] at hlt; exact hlt.le

private lemma fire_inflow_sub_outflow_strictAntiOn {p : CounterTerrorParams} (hγ : 0 < p.γ)
    {x v_lo v_hi : ℝ} (hx : 0 < x) (hv_lo : -1 < v_lo)
    (hfv : p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v_hi) < 0) :
    StrictAntiOn (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α - p.γ * Real.log (1 + s) * x)
      (Icc v_lo v_hi) := by
  have hderiv : ∀ v ∈ Icc v_lo v_hi, HasDerivAt
      (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α - p.γ * Real.log (1 + s) * x)
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) v := fun v hv ↦ by
    have hin : HasDerivAt (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α) (p.ρ * p.k * x ^ p.α) v := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' v).const_mul p.ρ).const_add 1).mul_const p.k).mul_const (x ^ p.α)
    have hfire : HasDerivAt (fun s ↦ p.γ * Real.log (1 + s) * x) (p.γ * (1 / (1 + v)) * x) v :=
      ((((hasDerivAt_id' v).const_add 1).log (by linarith [hv.1])).const_mul p.γ).mul_const x
    exact (hin.sub hfire).congr_deriv (by ring)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc v_lo v_hi)
    (fun v hv ↦ (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hderiv v (interior_subset hv)).hasDerivWithinAt) fun v hv ↦ ?_
  have hv_mem := interior_subset hv
  have hdiv : p.γ * x / (1 + v_hi) ≤ p.γ * x / (1 + v) :=
    div_le_div_of_nonneg_left (mul_pos hγ hx).le (by linarith [hv_mem.1]) (by linarith [hv_mem.2])
  linarith

/-- Strict antitonicity of `m ↦ flow baseCase x (optWater baseCase 0 x m) (optFire baseCase 0 x m)`
on `[0, ∞)` for any `x ∈ [(33/34)^20, (49/50)^20]` (Section 5.2). -/
theorem strictAntiOn_flow_optControls_baseCase {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    StrictAntiOn
      (fun m ↦ flow baseCase x (optWater baseCase 0 x m) (optFire baseCase 0 x m)) (Ici 0) := by
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_highBranch_pos hx
  have hadm := baseCase_strictAdmissible
  have hβ : 0 < baseCase.β := by rw [baseCase_β_eq]; norm_num
  have hγ : 0 < baseCase.γ := by rw [baseCase_γ_eq]; norm_num
  intro m₁ hm₁ m₂ hm₂ hlt
  have hm₂_pos : 0 < m₂ := lt_of_le_of_lt (mem_Ici.mp hm₁) hlt
  set u₁ := optWater baseCase 0 x m₁; set u₂ := optWater baseCase 0 x m₂
  set v₁ := optFire baseCase 0 x m₁; set v₂ := optFire baseCase 0 x m₂
  have hu₁_nn := optWater_nonneg baseCase 0 hβ.le hx_pos.le (mem_Ici.mp hm₁)
  have hu_lt := strictMonoOn_optWater_m hβ hx_pos hm₁ hm₂ hlt
  have hv₁_nn := optFire_nonneg_of_switchingPoint_lt hadm hxS (mem_Ici.mp hm₁)
  have hv_lt := strictMonoOn_optFire_m hadm hxS hm₁ hm₂ hlt
  have hxθ : 0 < x ^ baseCase.θ := Real.rpow_pos_of_pos hx_pos baseCase.θ
  have hwater_lt : baseCase.β * Real.log (1 + u₁) * x ^ baseCase.θ <
      baseCase.β * Real.log (1 + u₂) * x ^ baseCase.θ :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) hβ) hxθ
  have hs₂ := fireStationary_optFire_eq_zero baseCase hγ hx_pos hm₂_pos
  rw [fireStationary_apply] at hs₂
  have hm_neg :
      m₂ * (baseCase.k * baseCase.ρ * x ^ baseCase.α - baseCase.γ * x / (1 + v₂)) < 0 := by
    have hv₂_pos : 0 < v₂ := lt_of_le_of_lt hv₁_nn hv_lt; linarith
  have hφ_lt := fire_inflow_sub_outflow_strictAntiOn hγ hx_pos (by linarith)
    (neg_of_mul_neg_right hm_neg hm₂_pos.le) ⟨le_rfl, hv_lt.le⟩ ⟨hv_lt.le, le_rfl⟩ hv_lt
  dsimp only at hφ_lt; simp only [flow_apply]; linarith

/-- Positive sign of `flow baseCase x 0 0` on `[(33/34)^20, (49/50)^20]`. -/
theorem flow_optControls_baseCase_zero_pos {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    0 < flow baseCase x (optWater baseCase 0 x 0) (optFire baseCase 0 x 0) := by
  obtain ⟨hx_pos, hx_le1, _⟩ := mem_Icc_highBranch_pos hx
  rw [optWater_lam_zero, optFire_lam_zero]; exact flow_zero_zero_pos_of_le_one hx_pos hx_le1

/-- Negative sign of `flow baseCase x (optWater baseCase 0 x 50) (optFire baseCase 0 x 50)`
on `[(33/34)^20, (49/50)^20]`. -/
theorem flow_optControls_baseCase_fifty_neg {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    flow baseCase x (optWater baseCase 0 x 50) (optFire baseCase 0 x 50) < 0 := by
  obtain ⟨hx_pos, _, _⟩ := mem_Icc_highBranch_pos hx
  have hγ : 0 < baseCase.γ := by rw [baseCase_γ_eq]; norm_num
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy_lo : (33 / 34 : ℝ) ^ 5 ≤ y := by
    have ha : (33 / 34 : ℝ) ^ 5 = ((33 / 34 : ℝ) ^ 20) ^ (1 / 4 : ℝ) :=
      (pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 4 : ℝ) = (5 : ℕ))).symm
    rw [ha]; exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hy3 : x ^ (3 / 4 : ℝ) = y ^ 3 := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]; norm_num
  have hy4 : x = y ^ 4 := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]; norm_num
  have hy10 : ((33 / 34 : ℝ) ^ 2) ≤ x ^ (1 / 10 : ℝ) := by
    have ha : (33 / 34 : ℝ) ^ 2 = ((33 / 34 : ℝ) ^ 20) ^ (1 / 10 : ℝ) :=
      (pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ))).symm
    rw [ha]; exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hu_ge : (49 / 250 : ℝ) ≤ optWater baseCase 0 x 50 := by
    rw [optWater_apply, baseCase_β_eq, baseCase_r_eq, baseCase_θ_eq]
    simp only [mul_zero, Real.exp_zero, mul_one]
    linarith [Real.le_sqrt_of_sq_le (by linarith :
      (2 * (49 / 250 : ℝ) + 1) ^ 2 ≤ 2 * (1 / 100 : ℝ) * 50 * x ^ (1 / 10 : ℝ) + 1)]
  have hlog_u := (logSeriesLo_le_log (by norm_num)).trans
    (Real.log_le_log (by norm_num) (by linarith : 1 + 49 / 250 ≤ 1 + optWater baseCase 0 x 50))
  have hv_ge : (277 / 1000 : ℝ) ≤ optFire baseCase 0 x 50 := by
    refine le_optFire_of_station_nonpos baseCase hγ hx_pos (by norm_num) (by norm_num) ?_
    rw [fireStationary_apply, baseCase_k_eq, baseCase_ρ_eq, baseCase_α_eq, baseCase_γ_eq, hy3, hy4]
    have hsub : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 277 / 1000) * y ≤
        (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 277 / 1000) * (33 / 34 : ℝ) ^ 5 := by nlinarith
    have hterm := (mul_le_mul_of_nonneg_left hsub (pow_nonneg hy_pos.le 3)).trans
      (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (by norm_num) hy_lo 3)
        (by norm_num : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 277 / 1000) * (33 / 34 : ℝ) ^ 5 ≤ 0))
    rw [show (1 / 20 : ℝ) * 1 * y ^ 3 - (1 / 10 : ℝ) * y ^ 4 / (1 + 277 / 1000) =
      y ^ 3 * ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 277 / 1000) * y) by ring]
    linarith [show 2 * (277 / 1000 : ℝ) + 50 * (((33 / 34 : ℝ) ^ 5) ^ 3 *
      ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 277 / 1000) * (33 / 34 : ℝ) ^ 5)) < 0 by norm_num]
  set v := optFire baseCase 0 x 50
  have hs := fireStationary_optFire_eq_zero baseCase hγ hx_pos (by norm_num : (0 : ℝ) < 50)
  rw [fireStationary_apply] at hs
  have hm_neg : 50 * (baseCase.k * baseCase.ρ * x ^ baseCase.α - baseCase.γ * x / (1 + v)) < 0 :=
    by linarith
  have hψ_le := (fire_inflow_sub_outflow_strictAntiOn hγ hx_pos
    (by norm_num : (-1 : ℝ) < 277 / 1000)
    (neg_of_mul_neg_right hm_neg (by norm_num))).antitoneOn ⟨le_rfl, hv_ge⟩ ⟨hv_ge, le_rfl⟩ hv_ge
  have hlog_v := logSeriesLo_le_log (by norm_num : (1 : ℝ) ≤ 1 + 277 / 1000)
  have hc2_nn : 0 ≤ 1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000) := by
    rw [logSeriesLo_apply]; norm_num
  have hpoly_le : (1 + 277 / 1000 : ℝ) * (1 / 20) * y ^ 3 -
      (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * y ^ 4 ≤
      (1 + 277 / 1000) * (1 / 20) * ((33 / 34 : ℝ) ^ 5) ^ 3 -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * ((33 / 34 : ℝ) ^ 5) ^ 4 := by
    have hfac := (mul_le_mul_of_nonneg_left (by nlinarith : (1 + 277 / 1000 : ℝ) * (1 / 20) -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * y ≤ (1 + 277 / 1000) * (1 / 20) -
          (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * (33 / 34 : ℝ) ^ 5)
        (pow_nonneg hy_pos.le 3)).trans (mul_le_mul_of_nonpos_right
        (pow_le_pow_left₀ (by norm_num) hy_lo 3) (by rw [logSeriesLo_apply]; norm_num))
    linarith [show (1 + 277 / 1000 : ℝ) * (1 / 20) * y ^ 3 -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * y ^ 4 = y ^ 3 *
        ((1 + 277 / 1000) * (1 / 20) - (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * y)
        by ring,
      show (1 + 277 / 1000 : ℝ) * (1 / 20) * ((33 / 34 : ℝ) ^ 5) ^ 3 -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * ((33 / 34 : ℝ) ^ 5) ^ 4 =
        ((33 / 34 : ℝ) ^ 5) ^ 3 * ((1 + 277 / 1000) * (1 / 20) -
          (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * (33 / 34 : ℝ) ^ 5) by ring]
  have hwat_le : (1 / 100 : ℝ) * logSeriesLo (1 + 49 / 250) * ((33 / 34 : ℝ) ^ 2) ≤
      baseCase.β * Real.log (1 + optWater baseCase 0 x 50) * x ^ baseCase.θ := by
    rw [baseCase_β_eq, baseCase_θ_eq]
    have hlog_nn : 0 ≤ logSeriesLo (1 + 49 / 250) := by rw [logSeriesLo_apply]; norm_num
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_u (by norm_num)) hy10
      (by positivity) (mul_nonneg (by norm_num) (hlog_nn.trans hlog_u))
  have h1 : (1 + baseCase.ρ * (277 / 1000)) * baseCase.k * x ^ baseCase.α -
      baseCase.γ * Real.log (1 + 277 / 1000) * x - baseCase.μ * x ≤
      (1 + 277 / 1000) * (1 / 20) * y ^ 3 -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * y ^ 4 := by
    rw [baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_γ_eq, baseCase_μ_eq, hy3, hy4]
    have hm := mul_le_mul_of_nonneg_right hlog_v hx_pos.le; rw [hy4] at hm; linarith
  have hnum : 1 / 100000 + ((1 + 277 / 1000 : ℝ) * (1 / 20) * ((33 / 34 : ℝ) ^ 5) ^ 3 -
      (1 / 20 + 1 / 10 * logSeriesLo (1 + 277 / 1000)) * ((33 / 34 : ℝ) ^ 5) ^ 4) -
      1 / 100 * logSeriesLo (1 + 49 / 250) * (33 / 34 : ℝ) ^ 2 < 0 := by
    rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num
  rw [flow_apply, baseCase_τ_eq] at *; linarith

private lemma continuousOn_optControls_general {p : CounterTerrorParams} (hβ : 0 < p.β)
    (hγ : 0 < p.γ) {s : Set ℝ} {xFun mFun : ℝ → ℝ}
    (hx_cont : ContinuousOn xFun s) (hm_cont : ContinuousOn mFun s)
    (hx_pos : ∀ x ∈ s, 0 < xFun x) (hm_nn : ∀ x ∈ s, 0 ≤ mFun x) :
    ContinuousOn (fun x ↦ flow p (xFun x)
        (optWater p 0 (xFun x) (mFun x)) (optFire p 0 (xFun x) (mFun x))) s ∧
      ContinuousOn (fun x ↦ flowDerivX p (xFun x)
        (optWater p 0 (xFun x) (mFun x)) (optFire p 0 (xFun x) (mFun x))) s := by
  have hxα := hx_cont.rpow_const (p := p.α) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxθ := hx_cont.rpow_const (p := p.θ) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxα1 := hx_cont.rpow_const (p := p.α - 1) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hxθ1 := hx_cont.rpow_const (p := p.θ - 1) fun x hx ↦ Or.inl (hx_pos x hx).ne'
  have hu : ContinuousOn (fun x ↦ optWater p 0 (xFun x) (mFun x)) s :=
    (((((continuousOn_const.mul hm_cont).mul continuousOn_const).mul hxθ).add
      continuousOn_const).sqrt.sub continuousOn_const |>.div_const 2).congr fun x _ ↦
      optWater_apply _ _ _ _
  have hv : ContinuousOn (fun x ↦ optFire p 0 (xFun x) (mFun x)) s := by
    have hA : ContinuousOn (fun x ↦
        p.k * mFun x * p.ρ * Real.exp (p.r * 0) * (xFun x) ^ p.α) s :=
      (((continuousOn_const.mul hm_cont).mul continuousOn_const).mul continuousOn_const).mul hxα
    have hrad : ContinuousOn (fun x ↦
        (p.k * mFun x * p.ρ * Real.exp (p.r * 0) * (xFun x) ^ p.α -
          2) ^ 2 + 8 * p.γ * mFun x * xFun x * Real.exp (p.r * 0)) s :=
      ((hA.sub continuousOn_const).pow 2).add
        (((continuousOn_const.mul hm_cont).mul hx_cont).mul continuousOn_const)
    exact (((hrad.sqrt.sub hA).sub continuousOn_const).div_const 4).congr fun x _ ↦
      optFire_apply _ _ _ _
  have hlogu : ContinuousOn (fun x ↦ Real.log (1 + optWater p 0 (xFun x) (mFun x))) s :=
    (continuousOn_const.add hu).log fun x hx ↦ by
      simp only [Pi.add_apply]
      linarith [optWater_nonneg p 0 hβ.le (hx_pos x hx).le (hm_nn x hx)]
  have hlogv : ContinuousOn (fun x ↦ Real.log (1 + optFire p 0 (xFun x) (mFun x))) s :=
    (continuousOn_const.add hv).log fun x hx ↦ by
      simp only [Pi.add_apply]
      rcases eq_or_lt_of_le (hm_nn x hx) with hm0 | hm_pos
      · rw [← hm0, optFire_lam_zero]; norm_num
      · linarith [neg_one_lt_optFire p 0 hm_pos hγ (hx_pos x hx)]
  exact ⟨((((continuousOn_const.add (((continuousOn_const.add (continuousOn_const.mul hv)).mul
      continuousOn_const).mul hxα)).sub (continuousOn_const.mul hx_cont)).sub
      ((continuousOn_const.mul hlogu).mul hxθ)).sub
      ((continuousOn_const.mul hlogv).mul hx_cont)).congr fun x _ ↦ flow_apply _ _ _ _,
    (((((continuousOn_const.add (continuousOn_const.mul hv)).mul continuousOn_const).mul
      continuousOn_const).mul hxα1).sub continuousOn_const |>.sub
      (((continuousOn_const.mul hlogu).mul continuousOn_const).mul hxθ1) |>.sub
      (continuousOn_const.mul hlogv)).congr fun x _ ↦ flowDerivX_apply _ _ _ _⟩

/-- Unique root `m ∈ (0, 50)` solving `flow baseCase x (optWater baseCase 0 x m)
(optFire baseCase 0 x m) = 0` for `x ∈ [(33/34)^20, (49/50)^20]` (Section 5.2). -/
theorem existsUnique_highBranchM {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    ∃! m ∈ Ioo (0 : ℝ) 50,
      flow baseCase x (optWater baseCase 0 x m) (optFire baseCase 0 x m) = 0 := by
  obtain ⟨hx_pos, _, _⟩ := mem_Icc_highBranch_pos hx
  have hcont := (continuousOn_optControls_general (by rw [baseCase_β_eq]; norm_num)
    (by rw [baseCase_γ_eq]; norm_num) continuousOn_const continuousOn_id
    (fun _ _ ↦ hx_pos) (fun _ hm ↦ (mem_Icc.mp hm).1) (s := Icc 0 50)).1
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 50) hcont
    ⟨flow_optControls_baseCase_fifty_neg hx, flow_optControls_baseCase_zero_pos hx⟩
  dsimp only [id_eq] at hm_eq
  refine ⟨m, ⟨hm_mem, hm_eq⟩, fun m' ⟨hm'_mem, hm'_eq⟩ ↦ ?_⟩
  by_contra hne
  have hanti := strictAntiOn_flow_optControls_baseCase hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hanti (mem_Ici.mpr hm'_mem.1.le) (mem_Ici.mpr hm_mem.1.le) hlt
    dsimp only at hlt'; linarith
  · have hgt' := hanti (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm'_mem.1.le) hgt
    dsimp only at hgt'; linarith

/-- Implicit steady-state costate branch `m(x) ∈ (0, 50)` solving
`flow baseCase x (optWater baseCase 0 x m) (optFire baseCase 0 x m) = 0` on
`[(33/34)^20, (49/50)^20]` (Section 5.2). -/
@[expose] noncomputable def highBranchM (x : ℝ) : ℝ :=
  @dite _ (x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) (Classical.propDecidable _)
    (fun hx ↦ Classical.choose (existsUnique_highBranchM hx).exists) (fun _ ↦ 0)

/-- Definitional unfolding of `highBranchM`. -/
lemma highBranchM_def :
    highBranchM = fun x ↦
      @dite _ (x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) (Classical.propDecidable _)
        (fun hx ↦ Classical.choose (existsUnique_highBranchM hx).exists) (fun _ ↦ 0) :=
  rfl

/-- Characterization of `highBranchM x` on `[(33/34)^20, (49/50)^20]`: `highBranchM x ∈ (0, 50)`
and `flow baseCase x (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x))
= 0`. -/
theorem highBranchM_spec {x : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :
    highBranchM x ∈ Ioo (0 : ℝ) 50 ∧
      flow baseCase x (optWater baseCase 0 x (highBranchM x))
        (optFire baseCase 0 x (highBranchM x)) = 0 := by
  have heq : highBranchM x = Classical.choose (existsUnique_highBranchM hx).exists := by
    rw [highBranchM_def]; dsimp only; exact dite_eq_left hx
  rw [heq]; exact Classical.choose_spec (existsUnique_highBranchM hx).exists

/-- Uniqueness of `highBranchM x` among nonnegative solutions `m ≥ 0` on
`[(33/34)^20, (49/50)^20]`. -/
theorem highBranchM_eq {x m : ℝ}
    (hx : x ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) (hm : 0 ≤ m)
    (hflow : flow baseCase x (optWater baseCase 0 x m) (optFire baseCase 0 x m) = 0) :
    highBranchM x = m := by
  have hm_spec := (highBranchM_spec hx).1
  have hm_flow := (highBranchM_spec hx).2
  have hanti := strictAntiOn_flow_optControls_baseCase hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti (mem_Ici.mpr hm_spec.1.le) (mem_Ici.mpr hm) hlt; linarith
  · have := hanti (mem_Ici.mpr hm) (mem_Ici.mpr hm_spec.1.le) hgt; linarith

/-- Continuity of the implicit high-branch costate `highBranchM` on
`[(33/34)^20, (49/50)^20]` (Section 5.2). -/
theorem continuousOn_highBranchM :
    ContinuousOn highBranchM (Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨hm₀_mem, hm₀_flow⟩ := highBranchM_spec hx₀
  set m₀ := highBranchM x₀
  set η := min (ε / 2) (min (m₀ / 2) ((50 - m₀) / 2))
  have hη_pos : 0 < η := by
    have : 0 < m₀ := hm₀_mem.1; have : 0 < 50 - m₀ := sub_pos.mpr hm₀_mem.2; positivity
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  set m₁ := m₀ - η; set m₂ := m₀ + η
  have hm₁_nn : 0 ≤ m₁ := by
    have hη_le : η ≤ m₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hm₀_mem.1]
  have hm₂_nn : 0 ≤ m₂ := by linarith [hm₀_mem.1]
  have hanti₀ := strictAntiOn_flow_optControls_baseCase hx₀
  have hF₁_pos : 0 < flow baseCase x₀ (optWater baseCase 0 x₀ m₁) (optFire baseCase 0 x₀ m₁) := by
    linarith [hanti₀ (mem_Ici.mpr hm₁_nn) (mem_Ici.mpr hm₀_mem.1.le) (by linarith : m₁ < m₀)]
  have hF₂_neg : flow baseCase x₀ (optWater baseCase 0 x₀ m₂) (optFire baseCase 0 x₀ m₂) < 0 := by
    linarith [hanti₀ (mem_Ici.mpr hm₀_mem.1.le) (mem_Ici.mpr hm₂_nn) (by linarith : m₀ < m₂)]
  have hcF := fun (m : ℝ) (hm : 0 ≤ m) ↦ (continuousOn_optControls_general
    (by rw [baseCase_β_eq]; norm_num) (by rw [baseCase_γ_eq]; norm_num) continuousOn_id
    continuousOn_const (fun x hx ↦ (mem_Icc_highBranch_pos hx).1) (fun _ _ ↦ hm)).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp (hcF m₁ hm₁_nn) x₀ hx₀ _ hF₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp (hcF m₂ hm₂_nn) x₀ hx₀ _
    (neg_pos.mpr hF₂_neg)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
  have hF₁_x : 0 < flow baseCase x (optWater baseCase 0 x m₁) (optFire baseCase 0 x m₁) := by
    have h := hδ₁ x hx (lt_of_lt_of_le hdist (min_le_left _ _))
    dsimp only [id_eq] at h; rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hF₂_x : flow baseCase x (optWater baseCase 0 x m₂) (optFire baseCase 0 x m₂) < 0 := by
    have h := hδ₂ x hx (lt_of_lt_of_le hdist (min_le_right _ _))
    dsimp only [id_eq] at h; rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  obtain ⟨hm_mem, hm_flow⟩ := highBranchM_spec hx
  have hanti_x := strictAntiOn_flow_optControls_baseCase hx
  have hm_gt : m₁ < highBranchM x := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hF₁_x; rw [hm_flow] at hF₁_x; exact lt_irrefl _ hF₁_x
    · have := hanti_x (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm₁_nn) hlt; linarith
  have hm_lt : highBranchM x < m₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hF₂_x; rw [hm_flow] at hF₂_x; exact lt_irrefl _ hF₂_x
    · have := hanti_x (mem_Ici.mpr hm₂_nn) (mem_Ici.mpr hm_mem.1.le) hlt; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma uv_pow20_bracket_param {γ β q m u_lo u_hi v_lo v_hi : ℝ} (hγ : 0 < γ)
    (hq : 0 < q) (hm : 0 < m)
    (hcond : 0 ≤ u_lo ∧ u_lo ≤ u_hi ∧ 0 ≤ v_lo ∧ v_lo ≤ v_hi ∧
      (2 * u_lo + 1) ^ 2 ≤ 2 * β * m * q ^ 2 + 1 ∧
      2 * β * m * q ^ 2 + 1 ≤ (2 * u_hi + 1) ^ 2 ∧
      2 * v_lo + m * (1 / 20 * q ^ 15 - γ * q ^ 20 / (1 + v_lo)) ≤ 0 ∧
      0 ≤ 2 * v_hi + m * (1 / 20 * q ^ 15 - γ * q ^ 20 / (1 + v_hi))) :
    u_lo ≤ optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m ∧
      optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m ≤ u_hi ∧
      v_lo ≤ optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m ∧
      optFire (table2Params γ β) 0 (q ^ (20 : ℕ)) m ≤ v_hi := by
  obtain ⟨hu_nn, hu_le, hv_nn, hv_le, hu1, hu2, hv1, hv2⟩ := hcond
  have hx := pow_pos hq 20
  have hβ_eq : (table2Params γ β).β = β := rfl
  have hγ_eq : (table2Params γ β).γ = γ := rfl
  have hk_eq : (table2Params γ β).k = 1 / 20 := by rw [table2Params_apply, baseCase_k_eq]
  have hρ_eq : (table2Params γ β).ρ = 1 := by rw [table2Params_apply, baseCase_ρ_eq]
  have hα_eq : (table2Params γ β).α = 3 / 4 := by rw [table2Params_apply, baseCase_α_eq]
  have hθ_eq : (table2Params γ β).θ = 1 / 10 := by rw [table2Params_apply, baseCase_θ_eq]
  have hr_eq : (table2Params γ β).r = 1 / 20 := by rw [table2Params_apply, baseCase_r_eq]
  have ha : (q ^ (20 : ℕ)) ^ (table2Params γ β).α = q ^ 15 := by
    rw [hα_eq]; exact pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (3 / 4 : ℝ) = (15 : ℕ))
  have hu_eq : optWater (table2Params γ β) 0 (q ^ (20 : ℕ)) m =
      (Real.sqrt (2 * β * m * q ^ 2 + 1) - 1) / 2 := by
    rw [optWater_apply, hβ_eq, hr_eq, hθ_eq,
      pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ))]
    simp only [mul_zero, Real.exp_zero, mul_one]
  refine ⟨by rw [hu_eq]; linarith [Real.le_sqrt_of_sq_le hu1],
    by rw [hu_eq]; linarith [Real.sqrt_le_iff.mpr ⟨by linarith, hu2⟩],
    le_optFire_of_station_nonpos (table2Params γ β) (hγ_eq ▸ hγ) hx hm (by linarith) (by
      simpa only [fireStationary_apply, hk_eq, hρ_eq, mul_one, ha, hγ_eq] using hv1),
    optFire_le_of_station_nonneg (table2Params γ β) (hγ_eq ▸ hγ) hx hm (by linarith) (by
      simpa only [fireStationary_apply, hk_eq, hρ_eq, mul_one, ha, hγ_eq] using hv2)⟩

private lemma uv_pow20_bracket {q m u_lo u_hi v_lo v_hi : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hcond : 0 ≤ u_lo ∧ u_lo ≤ u_hi ∧ 0 ≤ v_lo ∧ v_lo ≤ v_hi ∧
      (2 * u_lo + 1) ^ 2 ≤ 2 * (1 / 100 : ℝ) * m * q ^ 2 + 1 ∧
      2 * (1 / 100 : ℝ) * m * q ^ 2 + 1 ≤ (2 * u_hi + 1) ^ 2 ∧
      2 * v_lo + m * (1 / 20 * q ^ 15 - (1 / 10) * q ^ 20 / (1 + v_lo)) ≤ 0 ∧
      0 ≤ 2 * v_hi + m * (1 / 20 * q ^ 15 - (1 / 10) * q ^ 20 / (1 + v_hi))) :
    u_lo ≤ optWater baseCase 0 (q ^ (20 : ℕ)) m ∧
      optWater baseCase 0 (q ^ (20 : ℕ)) m ≤ u_hi ∧
      v_lo ≤ optFire baseCase 0 (q ^ (20 : ℕ)) m ∧
      optFire baseCase 0 (q ^ (20 : ℕ)) m ≤ v_hi :=
  uv_pow20_bracket_param (γ := 1 / 10) (β := 1 / 100) (by norm_num) hq hm hcond

private lemma log_bracket_series {x x_lo x_hi : ℝ} (hx0 : 0 ≤ x_lo)
    (hx : x_lo ≤ x ∧ x ≤ x_hi) :
    logSeriesLo (1 + x_lo) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ logSeriesHi (1 + x_hi) :=
  ⟨(logSeriesLo_le_log (by linarith)).trans (Real.log_le_log (by linarith) (by linarith)),
    (Real.log_le_log (by linarith) (by linarith)).trans (log_le_logSeriesHi (by linarith))⟩

private lemma mul_le_mul_const3 {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a ≤ b) :
    c * a * d ≤ c * b * d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hc) hd

private lemma highBranchM_fx_pow20_bounds
    {q m_lo m_hi ul_lo ul_hi vl_lo vl_hi uh_lo uh_hi vh_lo vh_hi : ℝ} (hq : 0 < q)
    (hx_mem : q ^ (20 : ℕ) ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20))
    (hm_cond : 0 < m_lo ∧ m_lo < m_hi ∧ 0 ≤ ul_lo ∧ 0 ≤ vl_lo ∧ 0 ≤ uh_lo ∧ 0 ≤ vh_lo)
    (hlo : ul_lo ≤ optWater baseCase 0 (q ^ (20 : ℕ)) m_lo ∧
      optWater baseCase 0 (q ^ (20 : ℕ)) m_lo ≤ ul_hi ∧
      vl_lo ≤ optFire baseCase 0 (q ^ (20 : ℕ)) m_lo ∧
      optFire baseCase 0 (q ^ (20 : ℕ)) m_lo ≤ vl_hi)
    (hhi : uh_lo ≤ optWater baseCase 0 (q ^ (20 : ℕ)) m_hi ∧
      optWater baseCase 0 (q ^ (20 : ℕ)) m_hi ≤ uh_hi ∧
      vh_lo ≤ optFire baseCase 0 (q ^ (20 : ℕ)) m_hi ∧
      optFire baseCase 0 (q ^ (20 : ℕ)) m_hi ≤ vh_hi)
    (hF_pos : 0 < 1 / 100000 + (1 + vl_lo) * (1 / 20) * q ^ 15 - (1 / 20) * q ^ 20 -
      (1 / 100) * logSeriesHi (1 + ul_hi) * q ^ 2 -
      (1 / 10) * logSeriesHi (1 + vl_hi) * q ^ 20)
    (hF_neg : 1 / 100000 + (1 + vh_hi) * (1 / 20) * q ^ 15 - (1 / 20) * q ^ 20 -
      (1 / 100) * logSeriesLo (1 + uh_lo) * q ^ 2 -
      (1 / 10) * logSeriesLo (1 + vh_lo) * q ^ 20 < 0) :
    m_lo < highBranchM (q ^ (20 : ℕ)) ∧ highBranchM (q ^ (20 : ℕ)) < m_hi ∧
      (1 + vl_lo) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
        (1 / 100) * logSeriesHi (1 + uh_hi) * (1 / 10) * (q ^ 18)⁻¹ -
        (1 / 10) * logSeriesHi (1 + vh_hi) ≤
        flowDerivX baseCase (q ^ (20 : ℕ)) (optWater baseCase 0 (q ^ (20 : ℕ))
          (highBranchM (q ^ (20 : ℕ)))) (optFire baseCase 0 (q ^ (20 : ℕ))
          (highBranchM (q ^ (20 : ℕ)))) ∧
      flowDerivX baseCase (q ^ (20 : ℕ)) (optWater baseCase 0 (q ^ (20 : ℕ))
        (highBranchM (q ^ (20 : ℕ)))) (optFire baseCase 0 (q ^ (20 : ℕ))
        (highBranchM (q ^ (20 : ℕ)))) ≤
        (1 + vh_hi) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
          (1 / 100) * logSeriesLo (1 + ul_lo) * (1 / 10) * (q ^ 18)⁻¹ -
          (1 / 10) * logSeriesLo (1 + vl_lo) := by
  obtain ⟨hm_lo, hm_lt, hul_nn, hvl_nn, huh_nn, hvh_nn⟩ := hm_cond
  have hm_hi := hm_lo.trans hm_lt
  have hf_eq : ∀ u v : ℝ, flow baseCase (q ^ (20 : ℕ)) u v = 1 / 100000 + (1 + v) * (1 / 20) *
      q ^ 15 - (1 / 20) * q ^ 20 - (1 / 100) * Real.log (1 + u) * q ^ 2 -
      (1 / 10) * Real.log (1 + v) * q ^ 20 := fun u v ↦ by
    rw [flow_apply, baseCase_τ_eq, baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_μ_eq,
      baseCase_β_eq, baseCase_θ_eq, baseCase_γ_eq,
      pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (3 / 4 : ℝ) = (15 : ℕ)),
      pow20_rpow_nat hq (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ)), one_mul]
  have hq15 : 0 ≤ (1 / 20 : ℝ) * q ^ 15 := by positivity
  have hlu1 := log_bracket_series hul_nn ⟨hlo.1, hlo.2.1⟩
  have hlv1 := log_bracket_series hvl_nn ⟨hlo.2.2.1, hlo.2.2.2⟩
  have hlu2 := log_bracket_series huh_nn ⟨hhi.1, hhi.2.1⟩
  have hlv2 := log_bracket_series hvh_nn ⟨hhi.2.2.1, hhi.2.2.2⟩
  have hFl : 0 < flow baseCase (q ^ (20 : ℕ))
      (optWater baseCase 0 (q ^ (20 : ℕ)) m_lo) (optFire baseCase 0 (q ^ (20 : ℕ)) m_lo) := by
    have ha1 : (1 + vl_lo) * (1 / 20) * q ^ 15 ≤
        (1 + optFire baseCase 0 (q ^ (20 : ℕ)) m_lo) * (1 / 20) * q ^ 15 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hlo.2.2.1]) hq15
    have ha2 := mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 100) (sq_nonneg q) hlu1.2
    have ha3 := mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 10) (pow_nonneg hq.le 20) hlv1.2
    rw [hf_eq]; linarith
  have hFh : flow baseCase (q ^ (20 : ℕ))
      (optWater baseCase 0 (q ^ (20 : ℕ)) m_hi) (optFire baseCase 0 (q ^ (20 : ℕ)) m_hi) < 0 := by
    have hb1 : (1 + optFire baseCase 0 (q ^ (20 : ℕ)) m_hi) * (1 / 20) * q ^ 15 ≤
        (1 + vh_hi) * (1 / 20) * q ^ 15 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hhi.2.2.2]) hq15
    have hb2 := mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 100) (sq_nonneg q) hlu2.1
    have hb3 := mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 10) (pow_nonneg hq.le 20) hlv2.1
    rw [hf_eq]; linarith
  obtain ⟨hm_mem, hm_flow⟩ := highBranchM_spec hx_mem
  have hanti := strictAntiOn_flow_optControls_baseCase hx_mem
  have hm_gt : m_lo < highBranchM (q ^ (20 : ℕ)) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hFl; rw [hm_flow] at hFl; exact lt_irrefl _ hFl
    · have := hanti (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_lo.le) hlt; linarith
  have hm_lt' : highBranchM (q ^ (20 : ℕ)) < m_hi := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hFh; rw [hm_flow] at hFh; exact lt_irrefl _ hFh
    · have := hanti (mem_Ici.mpr hm_hi.le) (mem_Ici.mpr hm_mem.1.le) hlt; linarith
  have hβ : 0 < baseCase.β := by rw [baseCase_β_eq]; norm_num
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_highBranch_pos hx_mem
  have hmono_u := strictMonoOn_optWater_m hβ hx_pos
  have hmono_v := strictMonoOn_optFire_m baseCase_strictAdmissible hxS
  have hu_b : ul_lo ≤ optWater baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ))) ∧
      optWater baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ))) ≤ uh_hi :=
    ⟨hlo.1.trans (hmono_u (mem_Ici.mpr hm_lo.le) (mem_Ici.mpr hm_mem.1.le) hm_gt).le,
      (hmono_u (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_hi.le) hm_lt').le.trans hhi.2.1⟩
  have hv_b : vl_lo ≤ optFire baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ))) ∧
      optFire baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ))) ≤ vh_hi :=
    ⟨hlo.2.2.1.trans (hmono_v (mem_Ici.mpr hm_lo.le) (mem_Ici.mpr hm_mem.1.le) hm_gt).le,
      (hmono_v (mem_Ici.mpr hm_mem.1.le) (mem_Ici.mpr hm_hi.le) hm_lt').le.trans hhi.2.2.2⟩
  obtain ⟨hlu_lo, hlu_hi⟩ := log_bracket_series hul_nn hu_b
  obtain ⟨hlv_lo, hlv_hi⟩ := log_bracket_series hvl_nn hv_b
  set u := optWater baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ)))
  set v := optFire baseCase 0 (q ^ (20 : ℕ)) (highBranchM (q ^ (20 : ℕ)))
  have hfx_eq : flowDerivX baseCase (q ^ (20 : ℕ)) u v =
      (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ - 1 / 20 -
        (1 / 100) * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ - (1 / 10) * Real.log (1 + v) := by
    rw [flowDerivX_apply, baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_μ_eq,
      baseCase_β_eq, baseCase_θ_eq, baseCase_γ_eq,
      pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((3 / 4 : ℝ) - 1) = -((5 : ℕ) : ℝ)),
      pow20_rpow_neg_nat hq (by norm_num : (20 : ℝ) * ((1 / 10 : ℝ) - 1) = -((18 : ℕ) : ℝ)),
      one_mul]
  have hq5 : 0 ≤ (1 / 20 : ℝ) * (3 / 4) * (q ^ 5)⁻¹ := by positivity
  have hq18 : 0 ≤ (1 / 10) * (q ^ 18)⁻¹ := by positivity
  have hc1 : (1 + vl_lo) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ ≤
      (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ := by
    rw [mul_assoc (1 + vl_lo), mul_assoc (1 + vl_lo), mul_assoc (1 + v), mul_assoc (1 + v)]
    exact mul_le_mul_of_nonneg_right (by linarith [hv_b.1]) hq5
  have hc2 : (1 / 100) * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ ≤
      (1 / 100) * logSeriesHi (1 + uh_hi) * (1 / 10) * (q ^ 18)⁻¹ := by
    rw [mul_assoc (1 / 100 * Real.log (1 + u)), mul_assoc (1 / 100 * logSeriesHi (1 + uh_hi))]
    exact mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 100) hq18 hlu_hi
  have hc3 : (1 + v) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ ≤
      (1 + vh_hi) * (1 / 20) * (3 / 4) * (q ^ 5)⁻¹ := by
    rw [mul_assoc (1 + v), mul_assoc (1 + v), mul_assoc (1 + vh_hi), mul_assoc (1 + vh_hi)]
    exact mul_le_mul_of_nonneg_right (by linarith [hv_b.2]) hq5
  have hc4 : (1 / 100) * logSeriesLo (1 + ul_lo) * (1 / 10) * (q ^ 18)⁻¹ ≤
      (1 / 100) * Real.log (1 + u) * (1 / 10) * (q ^ 18)⁻¹ := by
    rw [mul_assoc (1 / 100 * logSeriesLo (1 + ul_lo)), mul_assoc (1 / 100 * Real.log (1 + u))]
    exact mul_le_mul_const3 (by norm_num : (0 : ℝ) ≤ 1 / 100) hq18 hlu_lo
  have hc5 := mul_le_mul_of_nonneg_left hlv_hi (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hc6 := mul_le_mul_of_nonneg_left hlv_lo (by norm_num : (0 : ℝ) ≤ 1 / 10)
  exact ⟨hm_gt, hm_lt', by rw [hfx_eq]; linarith, by rw [hfx_eq]; linarith⟩

/-- Linear-cost steady-state costate residual along the implicit two-control branch:
`c - highBranchM x * (r - f_x(x, u⁰(0, x, highBranchM x), v⁰(0, x, highBranchM x)))`. -/
@[expose] noncomputable def linearCostateResidual (x : ℝ) : ℝ :=
  baseCase.c - highBranchM x * (baseCase.r - flowDerivX baseCase x
    (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x)))

/-- Definitional unfolding of `linearCostateResidual`. -/
lemma linearCostateResidual_def :
    linearCostateResidual = fun x ↦ baseCase.c - highBranchM x * (baseCase.r - flowDerivX baseCase
      x (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x))) := rfl

@[simp, grind =]
lemma linearCostateResidual_apply (x : ℝ) :
    linearCostateResidual x = baseCase.c - highBranchM x * (baseCase.r - flowDerivX baseCase x
      (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x))) := rfl

/-- Quadratic-cost steady-state costate residual along the implicit two-control branch:
`2 c x - highBranchM x * (r - f_x(x, u⁰(0, x, highBranchM x), v⁰(0, x, highBranchM x)))`. -/
@[expose] noncomputable def quadCostateResidual (x : ℝ) : ℝ :=
  2 * baseCase.c * x - highBranchM x * (baseCase.r - flowDerivX baseCase x
    (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x)))

/-- Definitional unfolding of `quadCostateResidual`. -/
lemma quadCostateResidual_def :
    quadCostateResidual = fun x ↦ 2 * baseCase.c * x - highBranchM x * (baseCase.r -
      flowDerivX baseCase x (optWater baseCase 0 x (highBranchM x))
        (optFire baseCase 0 x (highBranchM x))) := rfl

@[simp, grind =]
lemma quadCostateResidual_apply (x : ℝ) :
    quadCostateResidual x = 2 * baseCase.c * x - highBranchM x * (baseCase.r - flowDerivX baseCase x
      (optWater baseCase 0 x (highBranchM x)) (optFire baseCase 0 x (highBranchM x))) := rfl

/-- Negative sign of `linearCostateResidual` at `(39 / 40) ^ 20` (`≈ 0.6027`, where `16 < m < 19`).
-/
theorem linearCostateResidual_neg_at_39_40 :
    linearCostateResidual ((39 / 40 : ℝ) ^ 20) < 0 := by
  obtain ⟨hm_lo, _, _, hfx⟩ := highBranchM_fx_pow20_bounds (q := 39 / 40) (m_lo := 16) (m_hi := 19)
    (ul_lo := 71 / 1000) (ul_hi := 711 / 10000) (vl_lo := 367 / 2500) (vl_hi := 1469 / 10000)
    (uh_lo := 833 / 10000) (uh_hi := 417 / 5000) (vh_lo := 83 / 500) (vh_hi := 1661 / 10000)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (by rw [logSeriesHi_apply, logSeriesHi_apply]; norm_num)
    (by rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num)
  have hnum : 0 < 1 / 20 - ((1 + 1661 / 10000 : ℝ) * (1 / 20) * (3 / 4) * ((39 / 40 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesLo (1 + 71 / 1000) * (1 / 10) * ((39 / 40 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesLo (1 + 367 / 2500)) ∧
      1 - 16 * (1 / 20 - ((1 + 1661 / 10000 : ℝ) * (1 / 20) * (3 / 4) * ((39 / 40 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesLo (1 + 71 / 1000) * (1 / 10) * ((39 / 40 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesLo (1 + 367 / 2500))) < 0 := by
    rw [logSeriesLo_apply, logSeriesLo_apply]; constructor <;> norm_num
  rw [linearCostateResidual_apply, baseCase_c_eq, baseCase_r_eq]; nlinarith

/-- Positive sign of `linearCostateResidual` at `(49 / 50) ^ 20` (`≈ 0.6676`, where `8 < m < 13`).
-/
theorem linearCostateResidual_pos_at_49_50 :
    0 < linearCostateResidual ((49 / 50 : ℝ) ^ 20) := by
  have hx_mem : (49 / 50 : ℝ) ^ (20 : ℕ) ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) :=
    ⟨by norm_num, le_rfl⟩
  obtain ⟨_, hm_hi, hfx, _⟩ := highBranchM_fx_pow20_bounds (q := 49 / 50) (m_lo := 8) (m_hi := 13)
    (ul_lo := 37 / 1000) (ul_hi := 371 / 10000) (vl_lo := 959 / 10000) (vl_hi := 12 / 125)
    (uh_lo := 589 / 10000) (uh_hi := 59 / 1000) (vh_lo := 351 / 2500) (vh_hi := 281 / 2000)
    (by norm_num) hx_mem (by norm_num)
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (by rw [logSeriesHi_apply, logSeriesHi_apply]; norm_num)
    (by rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num)
  have hm_pos := (highBranchM_spec hx_mem).1.1
  have hnum : 0 ≤ 1 / 20 - ((1 + 959 / 10000 : ℝ) * (1 / 20) * (3 / 4) * ((49 / 50 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesHi (1 + 59 / 1000) * (1 / 10) * ((49 / 50 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesHi (1 + 281 / 2000)) ∧
      0 < 1 - 13 * (1 / 20 - ((1 + 959 / 10000 : ℝ) * (1 / 20) * (3 / 4) * ((49 / 50 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesHi (1 + 59 / 1000) * (1 / 10) * ((49 / 50 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesHi (1 + 281 / 2000))) := by
    rw [logSeriesHi_apply, logSeriesHi_apply]; constructor <;> norm_num
  rw [linearCostateResidual_apply, baseCase_c_eq, baseCase_r_eq]; nlinarith

/-- Negative sign of `quadCostateResidual` at `(33 / 34) ^ 20` (`≈ 0.5504`, where `22 < m < 30`).
-/
theorem quadCostateResidual_neg_at_33_34 :
    quadCostateResidual ((33 / 34 : ℝ) ^ 20) < 0 := by
  obtain ⟨hm_lo, _, _, hfx⟩ := highBranchM_fx_pow20_bounds (q := 33 / 34) (m_lo := 22) (m_hi := 30)
    (ul_lo := 473 / 5000) (ul_hi := 947 / 10000) (vl_lo := 209 / 1250) (vl_hi := 1673 / 10000)
    (uh_lo := 251 / 2000) (uh_hi := 157 / 1250) (vh_lo := 411 / 2000) (vh_hi := 257 / 1250)
    (by norm_num) ⟨le_rfl, by norm_num⟩ (by norm_num)
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (by rw [logSeriesHi_apply, logSeriesHi_apply]; norm_num)
    (by rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num)
  have hnum : 0 < 1 / 20 - ((1 + 257 / 1250 : ℝ) * (1 / 20) * (3 / 4) * ((33 / 34 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesLo (1 + 473 / 5000) * (1 / 10) * ((33 / 34 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesLo (1 + 209 / 1250)) ∧
      2 * (33 / 34 : ℝ) ^ 20 - 22 * (1 / 20 - ((1 + 257 / 1250 : ℝ) * (1 / 20) * (3 / 4) *
      ((33 / 34 : ℝ) ^ 5)⁻¹ - 1 / 20 - (1 / 100) * logSeriesLo (1 + 473 / 5000) * (1 / 10) *
      ((33 / 34 : ℝ) ^ 18)⁻¹ - (1 / 10) * logSeriesLo (1 + 209 / 1250))) < 0 := by
    rw [logSeriesLo_apply, logSeriesLo_apply]; constructor <;> norm_num
  rw [quadCostateResidual_apply, baseCase_c_eq, baseCase_r_eq]; nlinarith

/-- Positive sign of `quadCostateResidual` at `(49 / 50) ^ 20` (`≈ 0.6676`, where `8 < m < 13`). -/
theorem quadCostateResidual_pos_at_49_50 :
    0 < quadCostateResidual ((49 / 50 : ℝ) ^ 20) := by
  have hlin := linearCostateResidual_pos_at_49_50
  rw [linearCostateResidual_apply] at hlin
  rw [quadCostateResidual_apply, baseCase_c_eq] at *
  have hx : (1 : ℝ) < 2 * (49 / 50 : ℝ) ^ 20 := by norm_num
  linarith

private lemma highSteadyState_of_root {a_lo : ℝ} (ha_lo : (33 / 34 : ℝ) ^ 20 ≤ a_lo)
    (hab : a_lo ≤ (49 / 50 : ℝ) ^ 20) {res : ℝ → ℝ}
    (hres_cont : ContinuousOn res (Icc a_lo ((49 / 50 : ℝ) ^ 20)))
    (hneg : res a_lo < 0) (hpos : 0 < res ((49 / 50 : ℝ) ^ 20)) :
    ∃ x_s ∈ Ioo a_lo ((49 / 50 : ℝ) ^ 20), res x_s = 0 ∧ 0 < x_s ∧
      switchingPoint baseCase < x_s ∧ 0 < highBranchM x_s ∧
      0 < optWater baseCase 0 x_s (highBranchM x_s) ∧
      0 < optFire baseCase 0 x_s (highBranchM x_s) ∧
      flow baseCase x_s (optWater baseCase 0 x_s (highBranchM x_s))
        (optFire baseCase 0 x_s (highBranchM x_s)) = 0 := by
  obtain ⟨x_s, hx_mem, hx_eq⟩ := intermediate_value_Ioo hab hres_cont ⟨hneg, hpos⟩
  have hx_icc : x_s ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) :=
    ⟨ha_lo.trans hx_mem.1.le, hx_mem.2.le⟩
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_highBranch_pos hx_icc
  obtain ⟨hm_mem, hflow⟩ := highBranchM_spec hx_icc
  have hu_pos := optWater_pos baseCase 0 (by rw [baseCase_β_eq]; norm_num) hx_pos hm_mem.1
  have hv_pos : 0 < optFire baseCase 0 x_s (highBranchM x_s) := by
    obtain ⟨hstrict, hρ, hα, _, _⟩ :=
      (CounterTerrorParams.strictAdmissible_iff baseCase).mp baseCase_strictAdmissible
    obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ :=
      (CounterTerrorParams.admissible_iff baseCase).mp hstrict
    exact (optFire_pos_iff baseCase 0 hm_mem.1 hx_pos hk.le hρ.le).mpr <| lt_of_not_ge <| by
      rw [le_switchingPoint_iff baseCase hρ hk hγ hα hx_pos]; exact not_le_of_gt hxS
  exact ⟨x_s, hx_mem, hx_eq, hx_pos, hxS, hm_mem.1, hu_pos, hv_pos, hflow⟩

/-- Existence of the linear-cost high-value simultaneous two-control steady state
`x_s ∈ ((39/40)^20, (49/50)^20)` (`x_s ≈ 0.61773`) for `baseCase`, connected via
`steadyState_characterization_linear` (Section 5.2 L584--598). -/
theorem exists_highSteadyState_linear_baseCase :
    ∃ x_s ∈ Ioo ((39 / 40 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20),
      ∃ u_s v_s m_s : ℝ, switchingPoint baseCase < x_s ∧ 0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧
        u_s = optWater baseCase 0 x_s m_s ∧ v_s = optFire baseCase 0 x_s m_s ∧
        1 + v_s < fireBranchThreshold baseCase x_s ∧
        u_s = waterFeedback baseCase v_s x_s ∧ v_s = fireFeedback baseCase u_s x_s ∧
        flow baseCase x_s u_s v_s = 0 ∧ waterEvolution baseCase v_s x_s = 0 ∧
        fireEvolution baseCase u_s x_s = 0 ∧
        baseCase.c = m_s * (baseCase.r - flowDerivX baseCase x_s u_s v_s) ∧
        flowDerivX baseCase x_s u_s v_s < baseCase.r := by
  have hsub1 : Icc ((39 / 40 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) ⊆
      Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) := fun x hx ↦
    ⟨(by norm_num : (33 / 34 : ℝ) ^ 20 ≤ (39 / 40 : ℝ) ^ 20).trans hx.1, hx.2⟩
  have hm_cont := continuousOn_highBranchM.mono hsub1
  have hfx_cont := (continuousOn_optControls_general (by rw [baseCase_β_eq]; norm_num)
    (by rw [baseCase_γ_eq]; norm_num) continuousOn_id hm_cont
    (fun x hx ↦ (mem_Icc_highBranch_pos (hsub1 hx)).1)
    (fun x hx ↦ (highBranchM_spec (hsub1 hx)).1.1.le)).2
  have hres_cont : ContinuousOn linearCostateResidual
      (Icc ((39 / 40 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :=
    (continuousOn_const.sub (hm_cont.mul (continuousOn_const.sub hfx_cont))).congr fun x _ ↦
      (linearCostateResidual_apply x).symm
  obtain ⟨x_s, hx_mem, hx_eq, hx_pos, hxS, hm_pos, hu_pos, hv_pos, hflow⟩ :=
    highSteadyState_of_root (by norm_num) (by norm_num) hres_cont
      linearCostateResidual_neg_at_39_40 linearCostateResidual_pos_at_49_50
  have hc_eq : baseCase.c = highBranchM x_s * (baseCase.r - flowDerivX baseCase x_s
      (optWater baseCase 0 x_s (highBranchM x_s)) (optFire baseCase 0 x_s (highBranchM x_s))) := by
    rw [linearCostateResidual_apply] at hx_eq; linarith
  have hc_pos : 0 < baseCase.c := by rw [baseCase_c_eq]; norm_num
  have hchar := steadyState_characterization_linear baseCase baseCase_strictAdmissible.admissible
    (by rw [baseCase_ρ_eq]; norm_num) hx_pos hu_pos.le hv_pos hm_pos rfl rfl hflow hc_eq
  exact ⟨x_s, hx_mem, _, _, _, hxS, hu_pos, hv_pos, hm_pos, rfl, rfl, hchar.1, hchar.2.1,
    hchar.2.2.1, hflow, hchar.2.2.2.1, hchar.2.2.2.2.1, hc_eq,
    sub_pos.mp (pos_of_mul_pos_right (hc_eq ▸ hc_pos) hm_pos.le)⟩

/-- Existence of the Section 6.2 quadratic-cost high-value simultaneous two-control steady state
`x_s ∈ ((33/34)^20, (49/50)^20)` (`x_s ≈ 0.605`) for `baseCase`, connected via
`steadyState_characterization_quad` (Section 6.2 L1148--1155). -/
theorem exists_highSteadyState_quad_baseCase :
    ∃ x_s ∈ Ioo ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20),
      ∃ u_s v_s m_s : ℝ, switchingPoint baseCase < x_s ∧ 0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧
        u_s = optWater baseCase 0 x_s m_s ∧ v_s = optFire baseCase 0 x_s m_s ∧
        1 + v_s < fireBranchThreshold baseCase x_s ∧
        u_s = waterFeedback baseCase v_s x_s ∧ v_s = fireFeedback baseCase u_s x_s ∧
        flow baseCase x_s u_s v_s = 0 ∧ quadWaterEvolution baseCase v_s x_s = 0 ∧
        quadFireEvolution baseCase u_s x_s = 0 ∧
        2 * baseCase.c * x_s = m_s * (baseCase.r - flowDerivX baseCase x_s u_s v_s) ∧
        flowDerivX baseCase x_s u_s v_s < baseCase.r := by
  have hm_cont := continuousOn_highBranchM
  have hfx_cont := (continuousOn_optControls_general (by rw [baseCase_β_eq]; norm_num)
    (by rw [baseCase_γ_eq]; norm_num) continuousOn_id hm_cont
    (fun x hx ↦ (mem_Icc_highBranch_pos hx).1)
    (fun x hx ↦ (highBranchM_spec hx).1.1.le)).2
  have hres_cont : ContinuousOn quadCostateResidual
      (Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20)) :=
    ((continuousOn_const.mul continuousOn_id).sub
      (hm_cont.mul (continuousOn_const.sub hfx_cont))).congr fun x _ ↦
      (quadCostateResidual_apply x).symm
  obtain ⟨x_s, hx_mem, hx_eq, hx_pos, hxS, hm_pos, hu_pos, hv_pos, hflow⟩ :=
    highSteadyState_of_root le_rfl (by norm_num) hres_cont
      quadCostateResidual_neg_at_33_34 quadCostateResidual_pos_at_49_50
  have hc_eq : 2 * baseCase.c * x_s = highBranchM x_s * (baseCase.r - flowDerivX baseCase x_s
      (optWater baseCase 0 x_s (highBranchM x_s)) (optFire baseCase 0 x_s (highBranchM x_s))) := by
    rw [quadCostateResidual_apply] at hx_eq; linarith
  have hc_pos : 0 < 2 * baseCase.c * x_s := by rw [baseCase_c_eq]; positivity
  have hchar := steadyState_characterization_quad baseCase baseCase_strictAdmissible.admissible
    (by rw [baseCase_ρ_eq]; norm_num) hx_pos hu_pos.le hv_pos hm_pos rfl rfl hflow hc_eq
  exact ⟨x_s, hx_mem, _, _, _, hxS, hu_pos, hv_pos, hm_pos, rfl, rfl, hchar.1, hchar.2.1,
    hchar.2.2.1, hflow, hchar.2.2.2.1, hchar.2.2.2.2.1, hc_eq,
    sub_pos.mp (pos_of_mul_pos_right (hc_eq ▸ hc_pos) hm_pos.le)⟩

/-- Negative sign of `quadCostateResidual` at `(37 / 38) ^ 20` (`≈ 0.5866`, `19 < m < 21`). -/
theorem quadCostateResidual_neg_at_37_38 : quadCostateResidual ((37 / 38 : ℝ) ^ 20) < 0 := by
  obtain ⟨hm_lo, _, _, hfx⟩ := highBranchM_fx_pow20_bounds (q := 37 / 38) (m_lo := 19) (m_hi := 21)
    (ul_lo := 831 / 10000) (ul_hi := 52 / 625) (vl_lo := 807 / 5000) (vl_hi := 323 / 2000)
    (uh_lo := 57 / 625) (uh_hi := 913 / 10000) (vh_lo := 1731 / 10000) (vh_hi := 433 / 2500)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (by rw [logSeriesHi_apply, logSeriesHi_apply]; norm_num)
    (by rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num)
  have hnum : 0 < 1 / 20 - ((1 + 433 / 2500 : ℝ) * (1 / 20) * (3 / 4) * ((37 / 38 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesLo (1 + 831 / 10000) * (1 / 10) * ((37 / 38 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesLo (1 + 807 / 5000)) ∧
      2 * (37 / 38 : ℝ) ^ 20 - 19 * (1 / 20 - ((1 + 433 / 2500 : ℝ) * (1 / 20) * (3 / 4) *
      ((37 / 38 : ℝ) ^ 5)⁻¹ - 1 / 20 - (1 / 100) * logSeriesLo (1 + 831 / 10000) * (1 / 10) *
      ((37 / 38 : ℝ) ^ 18)⁻¹ - (1 / 10) * logSeriesLo (1 + 807 / 5000))) < 0 := by
    rw [logSeriesLo_apply, logSeriesLo_apply]; constructor <;> norm_num
  rw [quadCostateResidual_apply, baseCase_c_eq, baseCase_r_eq]; nlinarith

/-- Positive sign of `quadCostateResidual` at `(39 / 40) ^ 20` (`≈ 0.6027`, `17 < m < 18`). -/
theorem quadCostateResidual_pos_at_39_40 : 0 < quadCostateResidual ((39 / 40 : ℝ) ^ 20) := by
  have hx_mem : (39 / 40 : ℝ) ^ (20 : ℕ) ∈ Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) :=
    ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hm_hi, hfx, _⟩ := highBranchM_fx_pow20_bounds (q := 39 / 40) (m_lo := 17) (m_hi := 18)
    (ul_lo := 751 / 10000) (ul_hi := 47 / 625) (vl_lo := 767 / 5000) (vl_hi := 307 / 2000)
    (uh_lo := 99 / 1250) (uh_hi := 793 / 10000) (vh_lo := 799 / 5000) (vh_hi := 1599 / 10000)
    (by norm_num) hx_mem (by norm_num)
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (uv_pow20_bracket (by norm_num) (by norm_num) (by norm_num))
    (by rw [logSeriesHi_apply, logSeriesHi_apply]; norm_num)
    (by rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num)
  have hm_pos := (highBranchM_spec hx_mem).1.1
  have hnum : 0 ≤ 1 / 20 - ((1 + 767 / 5000 : ℝ) * (1 / 20) * (3 / 4) * ((39 / 40 : ℝ) ^ 5)⁻¹ -
      1 / 20 - (1 / 100) * logSeriesHi (1 + 793 / 10000) * (1 / 10) * ((39 / 40 : ℝ) ^ 18)⁻¹ -
      (1 / 10) * logSeriesHi (1 + 1599 / 10000)) ∧
      0 < 2 * (39 / 40 : ℝ) ^ 20 - 18 * (1 / 20 - ((1 + 767 / 5000 : ℝ) * (1 / 20) * (3 / 4) *
      ((39 / 40 : ℝ) ^ 5)⁻¹ - 1 / 20 - (1 / 100) * logSeriesHi (1 + 793 / 10000) * (1 / 10) *
      ((39 / 40 : ℝ) ^ 18)⁻¹ - (1 / 10) * logSeriesHi (1 + 1599 / 10000))) := by
    rw [logSeriesHi_apply, logSeriesHi_apply]; constructor <;> norm_num
  rw [quadCostateResidual_apply, baseCase_c_eq, baseCase_r_eq]; nlinarith

private lemma flow_optControls_baseCase_twentyTwo_neg {x : ℝ}
    (hx : x ∈ Icc ((37 / 38 : ℝ) ^ 20) ((39 / 40 : ℝ) ^ 20)) :
    flow baseCase x (optWater baseCase 0 x 22) (optFire baseCase 0 x 22) < 0 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hγ : 0 < baseCase.γ := by rw [baseCase_γ_eq]; norm_num
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy_lo : (37 / 38 : ℝ) ^ 5 ≤ y := by
    rw [← pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 4 : ℝ) = (5 : ℕ))]
    exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hy_hi : y ≤ (39 / 40 : ℝ) ^ 5 := by
    rw [← pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 4 : ℝ) = (5 : ℕ))]
    exact Real.rpow_le_rpow hx_pos.le hx.2 (by norm_num)
  have hy3 : x ^ (3 / 4 : ℝ) = y ^ 3 := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hx_pos.le]; norm_num
  have hy4 : x = y ^ 4 := by
    dsimp only [y]
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]; norm_num
  have hy10 : ((37 / 38 : ℝ) ^ 2) ≤ x ^ (1 / 10 : ℝ) := by
    rw [← pow20_rpow_nat (by norm_num) (by norm_num : (20 : ℝ) * (1 / 10 : ℝ) = (2 : ℕ))]
    exact Real.rpow_le_rpow (by norm_num) hx.1 (by norm_num)
  have hu_ge : (93 / 1000 : ℝ) ≤ optWater baseCase 0 x 22 := by
    rw [optWater_apply, baseCase_β_eq, baseCase_r_eq, baseCase_θ_eq]
    simp only [mul_zero, Real.exp_zero, mul_one]
    linarith [Real.le_sqrt_of_sq_le (by linarith :
      (2 * (93 / 1000 : ℝ) + 1) ^ 2 ≤ 2 * (1 / 100 : ℝ) * 22 * x ^ (1 / 10 : ℝ) + 1)]
  have hv_ge : (89 / 500 : ℝ) ≤ optFire baseCase 0 x 22 := by
    refine le_optFire_of_station_nonpos baseCase hγ hx_pos (by norm_num) (by norm_num) ?_
    rw [fireStationary_apply, baseCase_k_eq, baseCase_ρ_eq, baseCase_α_eq, baseCase_γ_eq, hy3, hy4]
    have hsub : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 89 / 500) * y ≤
        (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 89 / 500) * (37 / 38 : ℝ) ^ 5 := by nlinarith
    have hterm := (mul_le_mul_of_nonneg_left hsub (pow_nonneg hy_pos.le 3)).trans
      (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (by norm_num) hy_lo 3)
        (by norm_num : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 89 / 500) * (37 / 38 : ℝ) ^ 5 ≤ 0))
    rw [show (1 / 20 : ℝ) * 1 * y ^ 3 - (1 / 10 : ℝ) * y ^ 4 / (1 + 89 / 500) =
      y ^ 3 * ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 89 / 500) * y) by ring]
    linarith [show 2 * (89 / 500 : ℝ) + 22 * (((37 / 38 : ℝ) ^ 5) ^ 3 *
      ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 89 / 500) * (37 / 38 : ℝ) ^ 5)) < 0 by norm_num]
  have hv_le : optFire baseCase 0 x 22 ≤ (23 / 125 : ℝ) := by
    refine optFire_le_of_station_nonneg baseCase hγ hx_pos (by norm_num) (by norm_num) ?_
    rw [fireStationary_apply, baseCase_k_eq, baseCase_ρ_eq, baseCase_α_eq, baseCase_γ_eq, hy3, hy4]
    have hsub : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 23 / 125) * (39 / 40 : ℝ) ^ 5 ≤
        (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 23 / 125) * y := by nlinarith
    have hterm := (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hy_pos.le hy_hi 3)
      (by norm_num : (1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 23 / 125) * (39 / 40 : ℝ) ^ 5 ≤ 0)).trans
      (mul_le_mul_of_nonneg_left hsub (pow_nonneg hy_pos.le 3))
    rw [show (1 / 20 : ℝ) * 1 * y ^ 3 - (1 / 10 : ℝ) * y ^ 4 / (1 + 23 / 125) =
      y ^ 3 * ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 23 / 125) * y) by ring]
    linarith [show 0 ≤ 2 * (23 / 125 : ℝ) + 22 * (((39 / 40 : ℝ) ^ 5) ^ 3 *
      ((1 / 20 : ℝ) - (1 / 10 : ℝ) / (1 + 23 / 125) * (39 / 40 : ℝ) ^ 5)) by norm_num]
  have hlog_u := (logSeriesLo_le_log (by norm_num)).trans
    (Real.log_le_log (by norm_num) (by linarith : 1 + 93 / 1000 ≤ 1 + optWater baseCase 0 x 22))
  have hlog_v := (logSeriesLo_le_log (by norm_num)).trans
    (Real.log_le_log (by norm_num) (by linarith : 1 + 89 / 500 ≤ 1 + optFire baseCase 0 x 22))
  have hlog_u_nn : 0 ≤ logSeriesLo (1 + 93 / 1000) := by rw [logSeriesLo_apply]; norm_num
  have hlog_v_nn : 0 ≤ logSeriesLo (1 + 89 / 500) := by rw [logSeriesLo_apply]; norm_num
  have hwat : (1 / 100 : ℝ) * logSeriesLo (1 + 93 / 1000) * (37 / 38 : ℝ) ^ 2 ≤
      baseCase.β * Real.log (1 + optWater baseCase 0 x 22) * x ^ baseCase.θ := by
    rw [baseCase_β_eq, baseCase_θ_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_u (by norm_num)) hy10 (by positivity)
      (mul_nonneg (by norm_num) (hlog_u_nn.trans hlog_u))
  have hin_le : (1 + baseCase.ρ * optFire baseCase 0 x 22) * baseCase.k * x ^ baseCase.α -
      baseCase.γ * Real.log (1 + optFire baseCase 0 x 22) * x - baseCase.μ * x ≤
      y ^ 3 * ((1 + 23 / 125 : ℝ) * (1 / 20) -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5) := by
    rw [baseCase_ρ_eq, baseCase_k_eq, baseCase_α_eq, baseCase_γ_eq, baseCase_μ_eq]
    have h1 : (1 + optFire baseCase 0 x 22) * (1 / 20) * y ^ 3 ≤
        (1 + 23 / 125 : ℝ) * (1 / 20) * y ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy_pos.le 3)
    have h2 : (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5 * y ^ 3 ≤
        (1 / 20 + 1 / 10 * Real.log (1 + optFire baseCase 0 x 22)) * y * y ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hy_lo (by positivity) (by linarith))
        (pow_nonneg hy_pos.le 3)
    have hx3 : x ^ (3 / 4 : ℝ) = y ^ 3 := hy3
    have hx4 : x = y * y ^ 3 := by rw [hy4]; ring
    linarith [show (1 + 1 * optFire baseCase 0 x 22) * (1 / 20) * x ^ (3 / 4 : ℝ) -
        (1 / 10) * Real.log (1 + optFire baseCase 0 x 22) * x - (1 / 20) * x =
      (1 + optFire baseCase 0 x 22) * (1 / 20) * y ^ 3 -
        (1 / 20 + 1 / 10 * Real.log (1 + optFire baseCase 0 x 22)) * y * y ^ 3 by
      rw [hx3, hx4]; ring]
  have hy3_le : y ^ 3 ≤ ((39 / 40 : ℝ) ^ 5) ^ 3 := pow_le_pow_left₀ hy_pos.le hy_hi 3
  have hfac_nn : 0 ≤ (1 + 23 / 125 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5 := by
    rw [logSeriesLo_apply]; norm_num
  have hpoly_le : y ^ 3 * ((1 + 23 / 125 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5) ≤
      ((39 / 40 : ℝ) ^ 5) ^ 3 * ((1 + 23 / 125 : ℝ) * (1 / 20) -
        (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5) :=
    mul_le_mul_of_nonneg_right hy3_le hfac_nn
  have hnum : 1 / 100000 + ((39 / 40 : ℝ) ^ 5) ^ 3 * ((1 + 23 / 125 : ℝ) * (1 / 20) -
      (1 / 20 + 1 / 10 * logSeriesLo (1 + 89 / 500)) * (37 / 38 : ℝ) ^ 5) -
      (1 / 100 : ℝ) * logSeriesLo (1 + 93 / 1000) * (37 / 38 : ℝ) ^ 2 < 0 := by
    rw [logSeriesLo_apply, logSeriesLo_apply]; norm_num
  rw [flow_apply, baseCase_τ_eq]; linarith

/-- Tight Section 6.2 quadratic-cost high-value steady-state specification for `baseCase`:
locates `x_s ∈ ((37/38)^20, (39/40)^20)` with exact optimal controls `u_s = optWater baseCase 0 x_s
m_s`, `v_s = optFire baseCase 0 x_s m_s`, `0 < m_s < 22`, and costate stationarity
`2 c x_s = m_s (r - f_x(x_s, u_s, v_s))`. -/
theorem exists_highSteadyState_quad_baseCase_spec :
    ∃ x_s ∈ Ioo ((37 / 38 : ℝ) ^ 20) ((39 / 40 : ℝ) ^ 20),
      ∃ u_s v_s m_s : ℝ, switchingPoint baseCase < x_s ∧ 0 < u_s ∧ 0 < v_s ∧ 0 < m_s ∧
        m_s < 22 ∧ u_s = optWater baseCase 0 x_s m_s ∧ v_s = optFire baseCase 0 x_s m_s ∧
        flow baseCase x_s u_s v_s = 0 ∧ quadWaterEvolution baseCase v_s x_s = 0 ∧
        quadFireEvolution baseCase u_s x_s = 0 ∧
        2 * baseCase.c * x_s = m_s * (baseCase.r - flowDerivX baseCase x_s u_s v_s) ∧
        flowDerivX baseCase x_s u_s v_s < baseCase.r := by
  have hsub : Icc ((37 / 38 : ℝ) ^ 20) ((39 / 40 : ℝ) ^ 20) ⊆
      Icc ((33 / 34 : ℝ) ^ 20) ((49 / 50 : ℝ) ^ 20) := fun x hx ↦
    ⟨(by norm_num : (33 / 34 : ℝ) ^ 20 ≤ (37 / 38 : ℝ) ^ 20).trans hx.1,
      hx.2.trans (by norm_num)⟩
  have hm_cont := continuousOn_highBranchM.mono hsub
  have hfx_cont := (continuousOn_optControls_general (by rw [baseCase_β_eq]; norm_num)
    (by rw [baseCase_γ_eq]; norm_num) continuousOn_id hm_cont
    (fun x hx ↦ (mem_Icc_highBranch_pos (hsub hx)).1)
    (fun x hx ↦ (highBranchM_spec (hsub hx)).1.1.le)).2
  have hres_cont : ContinuousOn quadCostateResidual
      (Icc ((37 / 38 : ℝ) ^ 20) ((39 / 40 : ℝ) ^ 20)) :=
    ((continuousOn_const.mul continuousOn_id).sub
      (hm_cont.mul (continuousOn_const.sub hfx_cont))).congr fun x _ ↦
      (quadCostateResidual_apply x).symm
  obtain ⟨x_s, hx_mem, hx_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (37 / 38 : ℝ) ^ 20 ≤ (39 / 40 : ℝ) ^ 20)
      hres_cont ⟨quadCostateResidual_neg_at_37_38, quadCostateResidual_pos_at_39_40⟩
  have hx_icc := hsub (Ioo_subset_Icc_self hx_mem)
  obtain ⟨hx_pos, _, hxS⟩ := mem_Icc_highBranch_pos hx_icc
  obtain ⟨hm_mem, hflow⟩ := highBranchM_spec hx_icc
  have hm_lt : highBranchM x_s < 22 := by
    have hanti := strictAntiOn_flow_optControls_baseCase hx_icc
    have hneg := flow_optControls_baseCase_twentyTwo_neg (Ioo_subset_Icc_self hx_mem)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq] at hflow; linarith
    · have := hanti (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 22))
        (mem_Ici.mpr hm_mem.1.le) hgt; linarith
  have hu_pos := optWater_pos baseCase 0 (by rw [baseCase_β_eq]; norm_num) hx_pos hm_mem.1
  have hv_pos : 0 < optFire baseCase 0 x_s (highBranchM x_s) := by
    obtain ⟨hstrict, hρ, hα, _, _⟩ :=
      (CounterTerrorParams.strictAdmissible_iff baseCase).mp baseCase_strictAdmissible
    obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ :=
      (CounterTerrorParams.admissible_iff baseCase).mp hstrict
    exact (optFire_pos_iff baseCase 0 hm_mem.1 hx_pos hk.le hρ.le).mpr <| lt_of_not_ge <| by
      rw [le_switchingPoint_iff baseCase hρ hk hγ hα hx_pos]; exact not_le_of_gt hxS
  have hc_eq : 2 * baseCase.c * x_s = highBranchM x_s * (baseCase.r - flowDerivX baseCase x_s
      (optWater baseCase 0 x_s (highBranchM x_s)) (optFire baseCase 0 x_s (highBranchM x_s))) := by
    rw [quadCostateResidual_apply] at hx_eq; linarith
  have hc_pos : 0 < 2 * baseCase.c * x_s := by rw [baseCase_c_eq]; positivity
  have hchar := steadyState_characterization_quad baseCase baseCase_strictAdmissible.admissible
    (by rw [baseCase_ρ_eq]; norm_num) hx_pos hu_pos.le hv_pos hm_mem.1 rfl rfl hflow hc_eq
  exact ⟨x_s, hx_mem, _, _, _, hxS, hu_pos, hv_pos, hm_mem.1, hm_lt, rfl, rfl, hflow,
    hchar.2.2.2.1, hchar.2.2.2.2.1, hc_eq,
    sub_pos.mp (pos_of_mul_pos_right (hc_eq ▸ hc_pos) hm_mem.1.le)⟩

/-! ### Section 5.4: Table 2 parametric contour `x_s(γ, β) ≈ 0.4` -/

/-- All 11 `(γ, β)` efficiency pairs from Section 5.4 Table 2 (L978--988). -/
@[expose] def table2GridPairs : List (ℝ × ℝ) :=
  [ (0.141, 0.010), (0.140, 0.011), (0.139, 0.012), (0.137, 0.013),
    (0.136, 0.014), (0.134, 0.015), (0.133, 0.016), (0.131, 0.017),
    (0.129, 0.018), (0.127, 0.019), (0.125, 0.020) ]

/-- Definitional unfolding of `table2GridPairs`. -/
lemma table2GridPairs_def :
    table2GridPairs =
      [ (0.141, 0.010), (0.140, 0.011), (0.139, 0.012), (0.137, 0.013),
        (0.136, 0.014), (0.134, 0.015), (0.133, 0.016), (0.131, 0.017),
        (0.129, 0.018), (0.127, 0.019), (0.125, 0.020) ] := rfl

/-- Least-squares quadratic regression surrogate for the steady state `x_s(γ, β)` from Section 5.4
Eq. `(960)`--`(961)`. -/
@[expose] def table2Surrogate (γ β : ℝ) : ℝ :=
  1.43186 - 10.5508 * γ + 23.4843 * γ ^ 2 + 1.97376 * β - 301.821 * β ^ 2

/-- Definitional unfolding of `table2Surrogate`. -/
lemma table2Surrogate_def :
    table2Surrogate = fun γ β ↦
      1.43186 - 10.5508 * γ + 23.4843 * γ ^ 2 + 1.97376 * β - 301.821 * β ^ 2 := rfl

@[simp, grind =]
lemma table2Surrogate_apply (γ β : ℝ) :
    table2Surrogate γ β =
      1.43186 - 10.5508 * γ + 23.4843 * γ ^ 2 + 1.97376 * β - 301.821 * β ^ 2 := rfl

private lemma table2_switchingPoint_lt {γ β : ℝ} (hγ : 1 / 8 ≤ γ) :
    switchingPoint (table2Params γ β) < 2 / 5 := by
  have hρ : (table2Params γ β).ρ = 1 := by rw [table2Params_apply, baseCase_ρ_eq]
  have hk : (table2Params γ β).k = 1 / 20 := by rw [table2Params_apply, baseCase_k_eq]
  have hα : (table2Params γ β).α = 3 / 4 := by rw [table2Params_apply, baseCase_α_eq]
  have hγ_eq : (table2Params γ β).γ = γ := by rw [table2Params_apply]
  rw [switchingPoint_apply, hρ, hk, hα, hγ_eq,
    show (1 : ℝ) / (1 - 3 / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbase_le : 1 * (1 / 20 : ℝ) / γ ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith [pow_le_pow_left₀ (by positivity) hbase_le 4, show (2 / 5 : ℝ) ^ 4 < 2 / 5 by norm_num]

private lemma table2_pair_verify {γ β : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : 1 / 8 ≤ γ)
    (hsur : |table2Surrogate γ β - 2 / 5| < 1 / 200) :
    (table2Params γ β).StrictAdmissible ∧ switchingPoint (table2Params γ β) < 2 / 5 ∧
      |table2Surrogate γ β - 2 / 5| < 1 / 200 :=
  ⟨table2Params_strictAdmissible hβ hβγ, table2_switchingPoint_lt hγ, hsur⟩

/-- Every `(γ, β)` grid pair in `table2GridPairs` defines a `StrictAdmissible` parameter tuple
with switching threshold strictly below `0.4` and quadratic contour value within `0.005` of `0.4`
(Section 5.4 Table 2, L958--990). -/
theorem table2GridPairs_strictAdmissible_and_above_switchingPoint :
    ∀ γ β, (γ, β) ∈ table2GridPairs →
      (table2Params γ β).StrictAdmissible ∧ switchingPoint (table2Params γ β) < 2 / 5 ∧
        |table2Surrogate γ β - 2 / 5| < 1 / 200 := by
  intro γ β hmem
  simp only [table2GridPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact table2_pair_verify (by norm_num) (by norm_num) (by norm_num)
      (by rw [table2Surrogate_apply]; norm_num)

attribute [nolint defsWithUnderscore]
  highBranchM linearCostateResidual quadCostateResidual table2GridPairs table2Surrogate

end Papers.arxiv_2501_08706
