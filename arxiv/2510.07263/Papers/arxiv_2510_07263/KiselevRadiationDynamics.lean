module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_07263.KiselevRadiation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Radial Dynamics, Horizon Structure, and Spacetime Regularity in the Radiation Kiselev Sector

Formalization of the analytic, dynamical, asymptotic, and Lorentzian-chart properties of the
radiation-dominated ($\omega = 1/3$) electrically charged Kiselev black hole in conventional and
modified Painlevé–Gullstrand coordinates from Subsection 2.1 and Section 4 of Bijan Bagchi and
Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`).

## Main results

- **Radial calculus, monotonicity, sign intervals, and barrier criterion of $f_{\mathrm{rad}}(r)$**:
  - `hasDerivAt_kiselevRadLapse`, `deriv_kiselevRadLapse`, `deriv_kiselevRadLapse_minRadius`:
    radial derivative $f_{\mathrm{rad}}'(r) = 2(Mr - (Q^2 - \alpha))/r^3$ and critical point at
    $r_0 = (Q^2 - \alpha)/M$.
  - `strictAntiOn_kiselevRadLapse_Ioc`, `strictMonoOn_kiselevRadLapse_Ici`,
    `tendsto_kiselevRadLapse_atTop`, `tendsto_kiselevRadLapse_nhdsWithin_zero`:
    strict radial decrease on $(0, r_0]$, strict radial increase on $[r_0, \infty)$, asymptotic
    flatness $f_{\mathrm{rad}}(r) \to 1$ as $r \to \infty$, and repulsive core blowup as
    $r \to 0^+$.
  - `kiselevRadLapse_eq_mul_horizons_div_sq`, `kiselevRadLapse_outerHorizon`,
    `kiselevRadLapse_innerHorizon`, `kiselevRadLapse_neg_iff`, `kiselevRadLapse_pos_iff`:
    horizon vanishing and exact trapping/exterior sign intervals relative to $r_-$ and $r_+$.
  - `kiselevRadLapse_minRadius_strictAnti_alpha`, `kiselevRadLapse_benchmark_dip_lt`:
    strictly deeper minimum dip of $f_{\mathrm{rad}}(r_0)$ with increasing $\alpha$.
  - `kiselevRadHorizon_harmonic_ratio_lt_innerHorizon`, `kiselevRadShiftSq_neg_iff`,
    `kiselevRadShiftSq_nonneg_iff`:
    harmonic barrier radius $(Q^2 - \alpha)/(2M) < r_-$ and exact forbidden-region criterion for
    conventional Painlevé–Gullstrand shift velocity.
- **Extremal Reissner–Nordström reduction ($\alpha = 0$, $M = Q$)**:
  - `kiselevRad_extremal_reissner_nordstrom`, `kiselevRadLapse_extremal_reissner_nordstrom`:
    horizon merger $r_+ = r_- = r_0 = M$, vanishing horizon gap, and perfect-square lapse
    $f_{\mathrm{rad}}(r) = (1 - M/r)^2$.
- **Asymptotic velocity saturation as $r \to \infty$**:
  - `pgSaturationVel`, `tendsto_kiselevRadModShiftSq_atTop`, `tendsto_kiselevRadModShift_atTop`,
    `tendsto_kiselevRadShift_atTop`, `strictMonoOn_pgSaturationVel`:
    asymptotic limit $v_{\mathrm{mod}}(r) \to \sqrt{(1 + \lambda)\lambda}$ and strict monotonicity
    of the saturation velocity in $\lambda$ on $[0, \infty)$.
- **Interior halt radius on $A \cap B$ vs unphysical blowup on $C \cap D$**:
  - `kiselevRadHaltRadius`, `kiselevRadHaltRadius_def`, `kiselevRadHaltRadius_zero`,
    `kiselevRadHaltRadius_pos`, `kiselevRadModShiftSq_haltRadius`, `kiselevRadModShift_haltRadius`,
    `kiselevRadHaltRadius_lt_innerHorizon`, `kiselevRadHaltRadius_lt_minRadius`,
    `kiselevRadHaltRadius_strictAnti_lambda`, `strictAntiOn_kiselevRadHaltRadius_lambda`,
    `tendsto_kiselevRadHaltRadius_atTop`:
    stopping point $0 < r_{\mathrm{halt}} < r_-$ inside the inner horizon on $A \cap B$, strict
    deeper penetration toward $r = 0$ as $\lambda$ increases, and $r_{\mathrm{halt}} \to 0$ as
    $\lambda \to \infty$.
  - `hasDerivAt_kiselevRadModShiftSq`, `hasDerivAt_kiselevRadModShift`,
    `hasDerivAt_kiselevRadModShift_minRadius`, `deriv_kiselevRadModShift_minRadius`,
    `strictMonoOn_kiselevRadModShift_Icc`, `strictAntiOn_kiselevRadModShift_Ici`:
    radial derivative of $v_{\mathrm{mod}}(r)$, stationary peak at $r_0$, strict increase on
    $[r_{\mathrm{halt}}, r_0]$, and strict decrease on $[r_0, \infty)$ for $\lambda \ge 0$.
  - `tendsto_kiselevRadModShiftSq_nhdsWithin_zero`, `tendsto_kiselevRadModShift_nhdsWithin_zero`:
    unphysical divergence $v_{\mathrm{mod}}(r) \to \infty$ as $r \to 0^+$ on $C \cap D$.
- **Dual-horizon smooth Lorentzian spacetime chart**:
  - `radKiselevDualHorizonChart`, `radKiselevDualHorizonMetricNeg`,
    `exists_radKiselev_dualHorizon_lorentzian_chart`:
    smooth 4D `IsLorentzianMetric 3` Painlevé–Gullstrand chart extending from $r_{\mathrm{halt}}$ to
    $\infty$ and simultaneously containing equatorial points at $r_-$, $r_0$, and $r_+$.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»`, proved under standard
Lean axioms.
-/

@[expose] public section

open Bundle FiberBundle Filter Lorentzian Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_07263

/-! ### 1. Derivative, Monotonicity, Sign Intervals, and Dip Comparison of `kiselevRadLapse` -/

/-- Exact radial derivative `f_rad'(r) = 2 * (M * r - (Q^2 - α)) / r^3` of the radiation Kiselev
lapse for `r ≠ 0`. -/
theorem hasDerivAt_kiselevRadLapse {M Q α r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevRadLapse M Q α) (2 * (M * r - (Q ^ 2 - α)) / r ^ 3) r := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * M / y) ((0 * r - 2 * M * 1) / r ^ 2) r :=
    (hasDerivAt_const r (2 * M)).div (hasDerivAt_id r) hr
  have h3 : HasDerivAt (fun y : ℝ ↦ (Q ^ 2 - α) / y ^ 2)
      ((0 * r ^ 2 - (Q ^ 2 - α) * ((2 : ℕ) * r ^ (2 - 1))) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (Q ^ 2 - α)).div (hasDerivAt_pow 2 r) hr2
  have hcomb := (h1.sub h2).add h3
  have hfn : (((fun _ : ℝ ↦ (1 : ℝ)) - fun y ↦ 2 * M / y) + fun y ↦ (Q ^ 2 - α) / y ^ 2) =
      kiselevRadLapse M Q α := by
    ext y
    simp only [Pi.add_apply, Pi.sub_apply, kiselevRadLapse_def]
  have hval :
      0 - (0 * r - 2 * M * 1) / r ^ 2 +
          (0 * r ^ 2 - (Q ^ 2 - α) * ((2 : ℕ) * r ^ (2 - 1))) / (r ^ 2) ^ 2 =
        2 * (M * r - (Q ^ 2 - α)) / r ^ 3 := by
    norm_num
    field_simp [hr]
    ring
  rwa [hfn, hval] at hcomb

/-- Pointwise `deriv` formula for `kiselevRadLapse` away from `r = 0`. -/
theorem deriv_kiselevRadLapse {M Q α r : ℝ} (hr : r ≠ 0) :
    deriv (kiselevRadLapse M Q α) r = 2 * (M * r - (Q ^ 2 - α)) / r ^ 3 :=
  (hasDerivAt_kiselevRadLapse hr).deriv

/-- Vanishing radial derivative `f_rad'(r₀) = 0` at the extremum radius `r₀ = (Q^2 - α) / M`. -/
theorem deriv_kiselevRadLapse_minRadius {M Q α : ℝ} (hM : M ≠ 0) (hQα : Q ^ 2 ≠ α) :
    deriv (kiselevRadLapse M Q α) (kiselevRadMinRadius M Q α) = 0 := by
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hr₀ : kiselevRadMinRadius M Q α ≠ 0 := by
    rw [kiselevRadMinRadius_def]
    exact div_ne_zero hsub hM
  rw [deriv_kiselevRadLapse hr₀, kiselevRadMinRadius_def]
  field_simp [hM, hsub]
  ring

/-- Strict radial anti-monotonicity of `kiselevRadLapse` on `Set.Ioc 0 r₀` when `0 < M` and
`α < Q^2`. -/
theorem strictAntiOn_kiselevRadLapse_Ioc {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    StrictAntiOn (kiselevRadLapse M Q α) (Set.Ioc 0 (kiselevRadMinRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsub : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hQα : Q ^ 2 ≠ α := ne_of_gt hα
  rw [kiselevRadLapse_eq_sub_sq hr₂.1.ne' hQα, kiselevRadLapse_eq_sub_sq hr₁.1.ne' hQα]
  have hr₂_le : r₂ ≤ (Q ^ 2 - α) / M := by
    simpa only [kiselevRadMinRadius_def] using hr₂.2
  have hinv_ge : M / (Q ^ 2 - α) ≤ 1 / r₂ := by
    have h1 : 1 / ((Q ^ 2 - α) / M) ≤ 1 / r₂ := one_div_le_one_div_of_le hr₂.1 hr₂_le
    have h2 : 1 / ((Q ^ 2 - α) / M) = M / (Q ^ 2 - α) := by
      field_simp [hM.ne', hsub.ne']
    rwa [h2] at h1
  have hinv_lt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁.1 hlt
  have ha_nonneg : 0 ≤ 1 / r₂ - M / (Q ^ 2 - α) := sub_nonneg.mpr hinv_ge
  have hab_lt : 1 / r₂ - M / (Q ^ 2 - α) < 1 / r₁ - M / (Q ^ 2 - α) := by linarith
  have hsq_lt : (1 / r₂ - M / (Q ^ 2 - α)) ^ 2 < (1 / r₁ - M / (Q ^ 2 - α)) ^ 2 := by
    nlinarith
  have hmul_lt := mul_lt_mul_of_pos_left hsq_lt hsub
  linarith

/-- Strict radial monotonicity of `kiselevRadLapse` on `Set.Ici r₀` when `0 < M` and `α < Q^2`. -/
theorem strictMonoOn_kiselevRadLapse_Ici {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    StrictMonoOn (kiselevRadLapse M Q α) (Set.Ici (kiselevRadMinRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsub : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hQα : Q ^ 2 ≠ α := ne_of_gt hα
  have hr₀_pos : 0 < kiselevRadMinRadius M Q α := kiselevRadMinRadius_pos hM hα
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₁
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hlt
  rw [kiselevRadLapse_eq_sub_sq hr₁_pos.ne' hQα, kiselevRadLapse_eq_sub_sq hr₂_pos.ne' hQα]
  have hr₁_ge : (Q ^ 2 - α) / M ≤ r₁ := by
    have hmem : kiselevRadMinRadius M Q α ≤ r₁ := hr₁
    rwa [kiselevRadMinRadius_def] at hmem
  have hinv_le : 1 / r₁ ≤ M / (Q ^ 2 - α) := by
    have h0 : 0 < (Q ^ 2 - α) / M := div_pos hsub hM
    have h1 : 1 / r₁ ≤ 1 / ((Q ^ 2 - α) / M) := one_div_le_one_div_of_le h0 hr₁_ge
    have h2 : 1 / ((Q ^ 2 - α) / M) = M / (Q ^ 2 - α) := by
      field_simp [hM.ne', hsub.ne']
    rwa [h2] at h1
  have hinv_lt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁_pos hlt
  have ha_nonneg : 0 ≤ M / (Q ^ 2 - α) - 1 / r₁ := sub_nonneg.mpr hinv_le
  have hab_lt : M / (Q ^ 2 - α) - 1 / r₁ < M / (Q ^ 2 - α) - 1 / r₂ := by linarith
  have hsq_lt : (1 / r₁ - M / (Q ^ 2 - α)) ^ 2 < (1 / r₂ - M / (Q ^ 2 - α)) ^ 2 := by
    nlinarith
  have hmul_lt := mul_lt_mul_of_pos_left hsq_lt hsub
  linarith

/-- Asymptotic flatness `f_rad(r) → 1` as `r → ∞`. -/
theorem tendsto_kiselevRadLapse_atTop (M Q α : ℝ) :
    Tendsto (kiselevRadLapse M Q α) atTop (nhds 1) := by
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun r : ℝ ↦ 2 * M * r⁻¹) atTop (nhds (2 * M * 0)) :=
    tendsto_const_nhds.mul hinv
  have h2 : Tendsto (fun r : ℝ ↦ (Q ^ 2 - α) * (r⁻¹) ^ 2) atTop (nhds ((Q ^ 2 - α) * 0 ^ 2)) :=
    tendsto_const_nhds.mul (hinv.pow 2)
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ)).sub h1).add h2
  have hval : (1 : ℝ) - 2 * M * 0 + (Q ^ 2 - α) * 0 ^ 2 = 1 := by ring
  rw [hval] at hcomb
  refine hcomb.congr fun r ↦ ?_
  rw [kiselevRadLapse_def, div_eq_mul_inv, div_eq_mul_inv, inv_pow]

/-- Repulsive core divergence `f_rad(r) → +∞` as `r → 0⁺` when `α < Q^2`. -/
theorem tendsto_kiselevRadLapse_nhdsWithin_zero {M Q α : ℝ} (hα : α < Q ^ 2) :
    Tendsto (kiselevRadLapse M Q α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hu : Tendsto (fun r : ℝ ↦ r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
  have hlin : Tendsto (fun r : ℝ ↦ (Q ^ 2 - α) * r⁻¹ + (-2 * M))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hu.const_mul_atTop hc).atTop_add tendsto_const_nhds
  have hprod : Tendsto (fun r : ℝ ↦ r⁻¹ * ((Q ^ 2 - α) * r⁻¹ + (-2 * M)) + 1)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hu.atTop_mul_atTop₀ hlin).atTop_add tendsto_const_nhds
  refine hprod.congr fun r ↦ ?_
  rw [kiselevRadLapse_def, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  ring

/-- Factored representation `f_rad(r) = (r - r₊) * (r - r₋) / r^2` for `r ≠ 0` when
`0 ≤ M^2 - (Q^2 - α)`. -/
theorem kiselevRadLapse_eq_mul_horizons_div_sq {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadLapse M Q α r =
      (r - kiselevRadOuterHorizon M Q α) * (r - kiselevRadInnerHorizon M Q α) / r ^ 2 := by
  rw [kiselevRadLapse_eq_div_sq hr, kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  have hs : Real.sqrt (M ^ 2 - (Q ^ 2 - α)) ^ 2 = M ^ 2 - (Q ^ 2 - α) := Real.sq_sqrt hΔ
  congr 1
  nlinarith

/-- Vanishing of `kiselevRadLapse` at the outer horizon `r₊` when `r₊ ≠ 0` and
`0 ≤ M^2 - (Q^2 - α)`. -/
@[simp, grind =]
theorem kiselevRadLapse_outerHorizon {M Q α : ℝ} (hr : kiselevRadOuterHorizon M Q α ≠ 0)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadLapse M Q α (kiselevRadOuterHorizon M Q α) = 0 :=
  (kiselevRadLapse_eq_zero_iff hr hΔ).mpr (Or.inl rfl)

/-- Vanishing of `kiselevRadLapse` at the inner horizon `r₋` when `r₋ ≠ 0` and
`0 ≤ M^2 - (Q^2 - α)`. -/
@[simp, grind =]
theorem kiselevRadLapse_innerHorizon {M Q α : ℝ} (hr : kiselevRadInnerHorizon M Q α ≠ 0)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadLapse M Q α (kiselevRadInnerHorizon M Q α) = 0 :=
  (kiselevRadLapse_eq_zero_iff hr hΔ).mpr (Or.inr rfl)

/-- Exact trapping-region sign characterization: in the sub-extremal regime `Q^2 - α < M^2` for
`r ≠ 0`, `f_rad(r) < 0` if and only if `r₋ < r < r₊`. -/
theorem kiselevRadLapse_neg_iff {M Q α r : ℝ} (hr : r ≠ 0) (hΔ : Q ^ 2 - α < M ^ 2) :
    kiselevRadLapse M Q α r < 0 ↔
      kiselevRadInnerHorizon M Q α < r ∧ r < kiselevRadOuterHorizon M Q α := by
  rw [kiselevRadLapse_eq_mul_horizons_div_sq hr (sub_pos.mpr hΔ).le,
    div_lt_iff₀ (sq_pos_of_ne_zero hr), zero_mul, mul_neg_iff]
  have hlt : kiselevRadInnerHorizon M Q α < kiselevRadOuterHorizon M Q α :=
    kiselevRadInnerHorizon_lt_outerHorizon hΔ
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exfalso
      linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Exact exterior/core positivity characterization: when `0 ≤ M^2 - (Q^2 - α)` and `r ≠ 0`,
`0 < f_rad(r)` if and only if `r < r₋` or `r₊ < r`. -/
theorem kiselevRadLapse_pos_iff {M Q α r : ℝ} (hr : r ≠ 0) (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    0 < kiselevRadLapse M Q α r ↔
      r < kiselevRadInnerHorizon M Q α ∨ kiselevRadOuterHorizon M Q α < r := by
  rw [kiselevRadLapse_eq_mul_horizons_div_sq hr hΔ,
    div_pos_iff_of_pos_right (sq_pos_of_ne_zero hr), mul_pos_iff]
  have hle : kiselevRadInnerHorizon M Q α ≤ kiselevRadOuterHorizon M Q α :=
    kiselevRadInnerHorizon_le_outerHorizon M Q α
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h1 | h2)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- Increasing the quintessence parameter `α` strictly lowers the minimum value `f_rad(r₀)` on
`α < Q^2`. -/
theorem kiselevRadLapse_minRadius_strictAnti_alpha {M Q α₁ α₂ : ℝ} (hM : 0 < M)
    (hα : α₁ < α₂) (hα₂ : α₂ < Q ^ 2) :
    kiselevRadLapse M Q α₂ (kiselevRadMinRadius M Q α₂) <
      kiselevRadLapse M Q α₁ (kiselevRadMinRadius M Q α₁) := by
  have hα₁ : α₁ < Q ^ 2 := lt_trans hα hα₂
  rw [kiselevRadLapse_minRadius hM.ne' (ne_of_gt hα₂),
    kiselevRadLapse_minRadius hM.ne' (ne_of_gt hα₁)]
  have hdiv : M ^ 2 / (Q ^ 2 - α₁) < M ^ 2 / (Q ^ 2 - α₂) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hM) (sub_pos.mpr hα₂) (by linarith)
  linarith

/-- Benchmark verification that the minimum dip of `f_rad` at `(M, Q, α) = (1, 3 / 4, 1 / 2)`
(`-15`) is strictly deeper than at `(M, Q, α) = (1, 3 / 4, 0)` (`-7 / 9`). -/
theorem kiselevRadLapse_benchmark_dip_lt :
    kiselevRadLapse 1 (3 / 4) (1 / 2) (kiselevRadMinRadius 1 (3 / 4) (1 / 2)) <
      kiselevRadLapse 1 (3 / 4) 0 (kiselevRadMinRadius 1 (3 / 4) 0) :=
  kiselevRadLapse_minRadius_strictAnti_alpha (by norm_num) (by norm_num) (by norm_num)

/-- The harmonic barrier radius `(Q^2 - α) / (2 * M) = r₊ r₋ / (r₊ + r₋)` lies strictly inside
the inner horizon `r₋` whenever `0 < M`, `α < Q^2`, and `Q^2 - α ≤ M^2`. -/
theorem kiselevRadHorizon_harmonic_ratio_lt_innerHorizon {M Q α : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    (Q ^ 2 - α) / (2 * M) < kiselevRadInnerHorizon M Q α := by
  have hr_in : 0 < kiselevRadInnerHorizon M Q α := kiselevRadInnerHorizon_pos hM hα hΔ
  have hr_out : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  rw [← kiselevRadHorizon_harmonic_ratio hM.ne' (sub_nonneg.mpr hΔ)]
  have hsum_pos : 0 < kiselevRadOuterHorizon M Q α + kiselevRadInnerHorizon M Q α :=
    add_pos hr_out hr_in
  rw [div_lt_iff₀ hsum_pos]
  nlinarith

/-- In conventional Painlevé–Gullstrand coordinates (`𝒩 = 1`), the squared shift velocity
`v^2(r)` is negative on `(0, ∞)` if and only if `r` lies inside the harmonic barrier radius
`(Q^2 - α) / (2 * M)`. -/
theorem kiselevRadShiftSq_neg_iff {M Q α r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    kiselevRadShiftSq M Q α r < 0 ↔ r < (Q ^ 2 - α) / (2 * M) := by
  rw [kiselevRadShiftSq_def]
  have h2M : 0 < 2 * M := by positivity
  have heq : 2 * M / r - (Q ^ 2 - α) / r ^ 2 = (2 * M * r - (Q ^ 2 - α)) / r ^ 2 := by
    field_simp [hr.ne']
  rw [heq, div_lt_iff₀ (sq_pos_of_pos hr), zero_mul, lt_div_iff₀ h2M]
  constructor <;> intro h <;> linarith

/-- In conventional Painlevé–Gullstrand coordinates (`𝒩 = 1`), the squared shift velocity
`v^2(r)` is nonnegative on `(0, ∞)` if and only if `(Q^2 - α) / (2 * M) ≤ r`. -/
theorem kiselevRadShiftSq_nonneg_iff {M Q α r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    0 ≤ kiselevRadShiftSq M Q α r ↔ (Q ^ 2 - α) / (2 * M) ≤ r := by
  rw [← not_lt, kiselevRadShiftSq_neg_iff hM hr, not_lt]

/-! ### 2. Extremal Reissner–Nordström Reduction (`α = 0`, `M = Q`) -/

/-- Extremal Reissner–Nordström merger (`α = 0`, `M = Q`, `0 < M`): the outer horizon, inner
horizon, and extremum radius all merge to `M`, closing the horizon gap to `0`. -/
theorem kiselevRad_extremal_reissner_nordstrom {M : ℝ} (hM : 0 < M) :
    kiselevRadOuterHorizon M M 0 = M ∧
      kiselevRadInnerHorizon M M 0 = M ∧
      kiselevRadMinRadius M M 0 = M ∧
      kiselevRadOuterHorizon M M 0 - kiselevRadInnerHorizon M M 0 = 0 := by
  have hΔ : M ^ 2 = M ^ 2 - 0 := by ring
  have hout : kiselevRadOuterHorizon M M 0 = M := kiselevRadOuterHorizon_eq_of_extremal hΔ
  have hin : kiselevRadInnerHorizon M M 0 = M := kiselevRadInnerHorizon_eq_of_extremal hΔ
  have hmin : kiselevRadMinRadius M M 0 = M := by
    rw [kiselevRadMinRadius_def, sub_zero, sq, mul_div_cancel_right₀ M hM.ne']
  exact ⟨hout, hin, hmin, by rw [hout, hin, sub_self]⟩

/-- Perfect-square factorization `f_rad(r) = (1 - M / r)^2` in the extremal Reissner–Nordström
limit `α = 0`, `Q = M`. -/
theorem kiselevRadLapse_extremal_reissner_nordstrom {M r : ℝ} (hr : r ≠ 0) :
    kiselevRadLapse M M 0 r = (1 - M / r) ^ 2 := by
  rw [kiselevRadLapse_def]
  field_simp [hr]
  ring

/-! ### 3. Asymptotic Saturation of Modified Shift Velocity as `r → ∞` -/

/-- Asymptotic limit `v_mod^2(r) → (1 + lam) * lam` as `r → ∞`. -/
theorem tendsto_kiselevRadModShiftSq_atTop (M Q α lam : ℝ) :
    Tendsto (kiselevRadModShiftSq M Q α lam) atTop (nhds ((1 + lam) * lam)) := by
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun r : ℝ ↦ 2 * M * r⁻¹) atTop (nhds (2 * M * 0)) :=
    tendsto_const_nhds.mul hinv
  have h2 : Tendsto (fun r : ℝ ↦ (Q ^ 2 - α) * (r⁻¹) ^ 2) atTop (nhds ((Q ^ 2 - α) * 0 ^ 2)) :=
    tendsto_const_nhds.mul (hinv.pow 2)
  have hcomb :=
    tendsto_const_nhds (x := 1 + lam).mul ((h1.sub h2).add (tendsto_const_nhds (x := lam)))
  have hval : (1 + lam) * (2 * M * 0 - (Q ^ 2 - α) * 0 ^ 2 + lam) = (1 + lam) * lam := by ring
  rw [hval] at hcomb
  refine hcomb.congr fun r ↦ ?_
  rw [kiselevRadModShiftSq_def, div_eq_mul_inv, div_eq_mul_inv, inv_pow]

/-- Asymptotic velocity saturation `v_mod(r) → √((1 + lam) * lam)` as `r → ∞`. -/
theorem tendsto_kiselevRadModShift_atTop (M Q α lam : ℝ) :
    Tendsto (kiselevRadModShift M Q α lam) atTop (nhds (Real.sqrt ((1 + lam) * lam))) := by
  have h := (tendsto_kiselevRadModShiftSq_atTop M Q α lam).sqrt
  exact h.congr fun r ↦ (kiselevRadModShift_def M Q α lam r).symm

/-- Asymptotic decay `v(r) → 0` as `r → ∞` in conventional Painlevé–Gullstrand coordinates
(`lam = 0`). -/
theorem tendsto_kiselevRadShift_atTop (M Q α : ℝ) :
    Tendsto (kiselevRadShift M Q α) atTop (nhds 0) := by
  have h := tendsto_kiselevRadModShift_atTop M Q α 0
  rw [mul_zero, Real.sqrt_zero] at h
  exact h.congr fun r ↦ kiselevRadModShift_zero M Q α r

/-- Asymptotic Painlevé–Gullstrand saturation velocity `v_∞(lam) = √((1 + lam) * lam)` approached
by `v_mod(r)` as `r → ∞`. -/
noncomputable def pgSaturationVel (lam : ℝ) : ℝ :=
  Real.sqrt ((1 + lam) * lam)

/-- Definitional unfolding of `pgSaturationVel`. -/
theorem pgSaturationVel_def (lam : ℝ) :
    pgSaturationVel lam = Real.sqrt ((1 + lam) * lam) := rfl

/-- Strict monotonicity of the asymptotic saturation velocity `pgSaturationVel` on `Set.Ici 0`. -/
theorem strictMonoOn_pgSaturationVel :
    StrictMonoOn pgSaturationVel (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hlt
  rw [pgSaturationVel_def, pgSaturationVel_def]
  have h0 : 0 ≤ lam₁ := hlam₁
  have h1 : 0 ≤ 1 + lam₁ := by linarith
  have hsq_nonneg : 0 ≤ (1 + lam₁) * lam₁ := mul_nonneg h1 h0
  have hsq_lt : (1 + lam₁) * lam₁ < (1 + lam₂) * lam₂ :=
    mul_lt_mul'' (by linarith) hlt h1 h0
  exact Real.sqrt_lt_sqrt hsq_nonneg hsq_lt

/-! ### 4. Interior Halt Radius on `A ∩ B` vs Unphysical Divergence on `C ∩ D` -/

/-- Interior halt radius `r_halt = (Q^2 - α) / (M + √(M^2 + lam * (Q^2 - α)))` at which the
modified Painlevé–Gullstrand shift velocity `v_mod(r)` reaches zero inside the inner horizon on
the physical branch `A ∩ B`. -/
noncomputable def kiselevRadHaltRadius (M Q α lam : ℝ) : ℝ :=
  (Q ^ 2 - α) / (M + Real.sqrt (M ^ 2 + lam * (Q ^ 2 - α)))

/-- Definitional unfolding of `kiselevRadHaltRadius`. -/
theorem kiselevRadHaltRadius_def (M Q α lam : ℝ) :
    kiselevRadHaltRadius M Q α lam =
      (Q ^ 2 - α) / (M + Real.sqrt (M ^ 2 + lam * (Q ^ 2 - α))) := rfl

/-- At `lam = 0` (`0 ≤ M`), the halt radius coincides with the harmonic barrier radius
`(Q^2 - α) / (2 * M)`. -/
theorem kiselevRadHaltRadius_zero {M : ℝ} (hM : 0 ≤ M) (Q α : ℝ) :
    kiselevRadHaltRadius M Q α 0 = (Q ^ 2 - α) / (2 * M) := by
  rw [kiselevRadHaltRadius_def, zero_mul, add_zero, Real.sqrt_sq hM, ← two_mul]

/-- Strict positivity `0 < r_halt` of the halt radius on the physical region `0 < M`, `α < Q^2`,
and `-(M^2) / (Q^2 - α) < lam`. -/
theorem kiselevRadHaltRadius_pos {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hB : -(M ^ 2) / (Q ^ 2 - α) < lam) :
    0 < kiselevRadHaltRadius M Q α lam := by
  rw [kiselevRadHaltRadius_def]
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hrad : 0 < M ^ 2 + lam * (Q ^ 2 - α) := by
    have hmul : -(M ^ 2) < lam * (Q ^ 2 - α) := (div_lt_iff₀ hc).mp hB
    linarith
  exact div_pos hc (add_pos hM (Real.sqrt_pos.mpr hrad))

private theorem kiselevRadShiftSq_add_lam_haltRadius {M Q α lam : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hB : -(M ^ 2) / (Q ^ 2 - α) ≤ lam) :
    2 * M / kiselevRadHaltRadius M Q α lam -
      (Q ^ 2 - α) / kiselevRadHaltRadius M Q α lam ^ 2 + lam = 0 := by
  rw [kiselevRadHaltRadius_def]
  set c : ℝ := Q ^ 2 - α
  have hc : 0 < c := sub_pos.mpr hα
  have hrad : 0 ≤ M ^ 2 + lam * c := by
    have hmul : -(M ^ 2) ≤ lam * c := (div_le_iff₀ hc).mp hB
    linarith
  set s : ℝ := Real.sqrt (M ^ 2 + lam * c)
  have hs_sq : s ^ 2 = M ^ 2 + lam * c := Real.sq_sqrt hrad
  have hden_pos : 0 < M + s := add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  have hrew :
      2 * M / (c / (M + s)) - c / (c / (M + s)) ^ 2 + lam =
        (M ^ 2 - s ^ 2 + lam * c) / c := by
    field_simp [hc.ne', hden_pos.ne']
    ring
  rw [hrew, hs_sq]
  ring

/-- Exact vanishing of the squared shift velocity `v_mod^2(r_halt) = 0` at the halt radius when
`0 < M`, `α < Q^2`, and `-(M^2) / (Q^2 - α) ≤ lam`. -/
theorem kiselevRadModShiftSq_haltRadius {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hB : -(M ^ 2) / (Q ^ 2 - α) ≤ lam) :
    kiselevRadModShiftSq M Q α lam (kiselevRadHaltRadius M Q α lam) = 0 := by
  rw [kiselevRadModShiftSq_def, kiselevRadShiftSq_add_lam_haltRadius hM hα hB, mul_zero]

/-- Exact vanishing of the modified shift velocity `v_mod(r_halt) = 0` at the halt radius when
`0 < M`, `α < Q^2`, and `-(M^2) / (Q^2 - α) ≤ lam`. -/
theorem kiselevRadModShift_haltRadius {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hB : -(M ^ 2) / (Q ^ 2 - α) ≤ lam) :
    kiselevRadModShift M Q α lam (kiselevRadHaltRadius M Q α lam) = 0 := by
  rw [kiselevRadModShift_def, kiselevRadModShiftSq_haltRadius hM hα hB, Real.sqrt_zero]

/-- Value of `kiselevRadLapse` at the halt radius: `f_rad(r_halt) = 1 + lam`. -/
theorem kiselevRadLapse_haltRadius {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hB : -(M ^ 2) / (Q ^ 2 - α) ≤ lam) :
    kiselevRadLapse M Q α (kiselevRadHaltRadius M Q α lam) = 1 + lam := by
  have hr_inner := kiselevRadShiftSq_add_lam_haltRadius hM hα hB
  rw [kiselevRadLapse_def]
  linarith

/-- On the physical branch `-1 < lam` in the sub-extremal or extremal regime `Q^2 - α ≤ M^2`
(`0 < M`, `α < Q^2`), the particle halts strictly inside the inner horizon: `r_halt < r₋`. -/
theorem kiselevRadHaltRadius_lt_innerHorizon {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) (hlam : -1 < lam) :
    kiselevRadHaltRadius M Q α lam < kiselevRadInnerHorizon M Q α := by
  set c : ℝ := Q ^ 2 - α
  have hc : 0 < c := sub_pos.mpr hα
  have hΔ_nonneg : 0 ≤ M ^ 2 - c := sub_nonneg.mpr hΔ
  have hrad_lt : M ^ 2 - c < M ^ 2 + lam * c := by
    have hmc : -c < lam * c := by nlinarith
    linarith
  set sIn : ℝ := Real.sqrt (M ^ 2 - c)
  set sHalt : ℝ := Real.sqrt (M ^ 2 + lam * c)
  have hs_lt : sIn < sHalt := Real.sqrt_lt_sqrt hΔ_nonneg hrad_lt
  have hsIn_sq : sIn ^ 2 = M ^ 2 - c := Real.sq_sqrt hΔ_nonneg
  have hdenIn_pos : 0 < M + sIn := add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  have hin_eq : kiselevRadInnerHorizon M Q α = c / (M + sIn) := by
    rw [kiselevRadInnerHorizon_def]
    change M - sIn = c / (M + sIn)
    rw [eq_div_iff hdenIn_pos.ne']
    nlinarith
  rw [kiselevRadHaltRadius_def, hin_eq]
  exact div_lt_div_of_pos_left hc hdenIn_pos (by linarith)

/-- On the physical region `0 < M`, `α < Q^2`, `-(M^2) / (Q^2 - α) < lam`, the halt radius lies
strictly inside the extremum radius: `r_halt < r₀`. -/
theorem kiselevRadHaltRadius_lt_minRadius {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hB : -(M ^ 2) / (Q ^ 2 - α) < lam) :
    kiselevRadHaltRadius M Q α lam < kiselevRadMinRadius M Q α := by
  rw [kiselevRadHaltRadius_def, kiselevRadMinRadius_def]
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hrad : 0 < M ^ 2 + lam * (Q ^ 2 - α) := by
    have hmul : -(M ^ 2) < lam * (Q ^ 2 - α) := (div_lt_iff₀ hc).mp hB
    linarith
  have hs : 0 < Real.sqrt (M ^ 2 + lam * (Q ^ 2 - α)) := Real.sqrt_pos.mpr hrad
  exact div_lt_div_of_pos_left hc hM (by linarith)

/-- Higher `lam` penetrates strictly closer to the central singularity `r = 0`:
`r_halt(lam₂) < r_halt(lam₁)` whenever `-(M^2) / (Q^2 - α) ≤ lam₁ < lam₂`. -/
theorem kiselevRadHaltRadius_strictAnti_lambda {M Q α lam₁ lam₂ : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hB : -(M ^ 2) / (Q ^ 2 - α) ≤ lam₁) (hlt : lam₁ < lam₂) :
    kiselevRadHaltRadius M Q α lam₂ < kiselevRadHaltRadius M Q α lam₁ := by
  rw [kiselevRadHaltRadius_def, kiselevRadHaltRadius_def]
  set c : ℝ := Q ^ 2 - α
  have hc : 0 < c := sub_pos.mpr hα
  have hrad₁ : 0 ≤ M ^ 2 + lam₁ * c := by
    have hmul : -(M ^ 2) ≤ lam₁ * c := (div_le_iff₀ hc).mp hB
    linarith
  have hrad_lt : M ^ 2 + lam₁ * c < M ^ 2 + lam₂ * c := by nlinarith
  have hs_lt : Real.sqrt (M ^ 2 + lam₁ * c) < Real.sqrt (M ^ 2 + lam₂ * c) :=
    Real.sqrt_lt_sqrt hrad₁ hrad_lt
  have hden₁ : 0 < M + Real.sqrt (M ^ 2 + lam₁ * c) :=
    add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  exact div_lt_div_of_pos_left hc hden₁ (by linarith)

/-- Order-theoretic `StrictAntiOn` formulation for `lam ↦ kiselevRadHaltRadius M Q α lam` on
`Set.Ici (-(M^2) / (Q^2 - α))`. -/
theorem strictAntiOn_kiselevRadHaltRadius_lambda {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    StrictAntiOn (kiselevRadHaltRadius M Q α) (Set.Ici (-(M ^ 2) / (Q ^ 2 - α))) :=
  fun _ h₁ _ _ hlt ↦ kiselevRadHaltRadius_strictAnti_lambda hM hα h₁ hlt

/-- As `lam → ∞`, the halt radius approaches the singularity `r = 0`. -/
theorem tendsto_kiselevRadHaltRadius_atTop {M Q α : ℝ} (hα : α < Q ^ 2) :
    Tendsto (kiselevRadHaltRadius M Q α) atTop (nhds 0) := by
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hlin : Tendsto (fun lam : ℝ ↦ M ^ 2 + lam * (Q ^ 2 - α)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hc)
  have hden : Tendsto (fun lam : ℝ ↦ M + Real.sqrt (M ^ 2 + lam * (Q ^ 2 - α))) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_sqrt_atTop.comp hlin)
  have hinv : Tendsto (fun lam : ℝ ↦ (M + Real.sqrt (M ^ 2 + lam * (Q ^ 2 - α)))⁻¹)
      atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hmul := tendsto_const_nhds (x := Q ^ 2 - α).mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr fun lam ↦ ?_
  rw [kiselevRadHaltRadius_def, div_eq_mul_inv]

/-- Radial derivative of the squared modified shift velocity `v_mod^2(r)` away from `r = 0`. -/
theorem hasDerivAt_kiselevRadModShiftSq (M Q α lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevRadModShiftSq M Q α lam)
      (2 * (1 + lam) * ((Q ^ 2 - α) - M * r) / r ^ 3) r := by
  have hlapse := hasDerivAt_kiselevRadLapse (M := M) (Q := Q) (α := α) hr
  have hcomb :=
    (hasDerivAt_const r (1 + lam)).sub hlapse |>.const_mul (1 + lam)
  have hfn :
      (fun y : ℝ ↦ (1 + lam) * ((fun _ : ℝ ↦ 1 + lam) - kiselevRadLapse M Q α) y) =
        kiselevRadModShiftSq M Q α lam := by
    ext y
    exact (kiselevRadModShiftSq_eq_mul_sub_lapse M Q α lam y).symm
  have hval :
      (1 + lam) * (0 - 2 * (M * r - (Q ^ 2 - α)) / r ^ 3) =
        2 * (1 + lam) * ((Q ^ 2 - α) - M * r) / r ^ 3 := by
    ring
  rwa [hfn, hval] at hcomb

/-- Radial derivative of the modified shift velocity `v_mod(r)` at any `r ≠ 0` with positive
radicand `0 < kiselevRadModShiftSq M Q α lam r`. -/
theorem hasDerivAt_kiselevRadModShift {M Q α lam r : ℝ} (hr : r ≠ 0)
    (hv : 0 < kiselevRadModShiftSq M Q α lam r) :
    HasDerivAt (kiselevRadModShift M Q α lam)
      ((1 + lam) * ((Q ^ 2 - α) - M * r) / (r ^ 3 * kiselevRadModShift M Q α lam r)) r := by
  have hsq := (hasDerivAt_kiselevRadModShiftSq M Q α lam hr).sqrt hv.ne'
  have hfn : (fun y : ℝ ↦ Real.sqrt (kiselevRadModShiftSq M Q α lam y)) =
      kiselevRadModShift M Q α lam := by
    ext y
    exact (kiselevRadModShift_def M Q α lam y).symm
  have hv_ne : kiselevRadModShift M Q α lam r ≠ 0 := by
    rw [kiselevRadModShift_def]
    exact (Real.sqrt_pos.mpr hv).ne'
  have hval :
      2 * (1 + lam) * ((Q ^ 2 - α) - M * r) / r ^ 3 /
          (2 * Real.sqrt (kiselevRadModShiftSq M Q α lam r)) =
        (1 + lam) * ((Q ^ 2 - α) - M * r) / (r ^ 3 * kiselevRadModShift M Q α lam r) := by
    rw [← kiselevRadModShift_def]
    field_simp [hr, hv_ne]
  rwa [hfn, hval] at hsq

/-- Stationary peak derivative `HasDerivAt (kiselevRadModShift M Q α lam) 0 r₀` at the extremum
radius `r₀ = (Q^2 - α) / M` on the admissible `lam`-domain. -/
theorem hasDerivAt_kiselevRadModShift_minRadius {M Q α lam : ℝ} (hM : M ≠ 0) (hQα : Q ^ 2 ≠ α)
    (hv : 0 < kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α)) :
    HasDerivAt (kiselevRadModShift M Q α lam) 0 (kiselevRadMinRadius M Q α) := by
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hr₀ : kiselevRadMinRadius M Q α ≠ 0 := by
    rw [kiselevRadMinRadius_def]
    exact div_ne_zero hsub hM
  have hd := hasDerivAt_kiselevRadModShift hr₀ hv
  have hzero :
      (1 + lam) * ((Q ^ 2 - α) - M * kiselevRadMinRadius M Q α) /
        (kiselevRadMinRadius M Q α ^ 3 *
          kiselevRadModShift M Q α lam (kiselevRadMinRadius M Q α)) = 0 := by
    have hmr : (Q ^ 2 - α) - M * kiselevRadMinRadius M Q α = 0 := by
      rw [kiselevRadMinRadius_def]
      field_simp [hM]
      ring
    rw [hmr, mul_zero, zero_div]
  rwa [hzero] at hd

/-- Vanishing radial derivative `deriv (kiselevRadModShift M Q α lam) r₀ = 0` at `r₀` on the
admissible `lam`-domain. -/
theorem deriv_kiselevRadModShift_minRadius {M Q α lam : ℝ} (hM : M ≠ 0) (hQα : Q ^ 2 ≠ α)
    (hv : 0 < kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α)) :
    deriv (kiselevRadModShift M Q α lam) (kiselevRadMinRadius M Q α) = 0 :=
  (hasDerivAt_kiselevRadModShift_minRadius hM hQα hv).deriv

/-- Strict radial increase of `kiselevRadModShift` from `0` at `r_halt` up to its peak at `r₀` on
the physical branch `A ∩ B` (`-1 < lam` and `-(M^2) / (Q^2 - α) < lam`). -/
theorem strictMonoOn_kiselevRadModShift_Icc {M Q α lam : ℝ} (hlam : -1 < lam) (hM : 0 < M)
    (hα : α < Q ^ 2) (hB : -(M ^ 2) / (Q ^ 2 - α) < lam) :
    StrictMonoOn (kiselevRadModShift M Q α lam)
      (Set.Icc (kiselevRadHaltRadius M Q α lam) (kiselevRadMinRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr_halt_pos : 0 < kiselevRadHaltRadius M Q α lam := kiselevRadHaltRadius_pos hM hα hB
  have hr_halt_le_min : kiselevRadHaltRadius M Q α lam ≤ kiselevRadMinRadius M Q α :=
    (kiselevRadHaltRadius_lt_minRadius hM hα hB).le
  have hr₁_mem : r₁ ∈ Set.Ioc 0 (kiselevRadMinRadius M Q α) :=
    ⟨lt_of_lt_of_le hr_halt_pos hr₁.1, hr₁.2⟩
  have hr₂_mem : r₂ ∈ Set.Ioc 0 (kiselevRadMinRadius M Q α) :=
    ⟨lt_of_lt_of_le hr_halt_pos hr₂.1, hr₂.2⟩
  have hr_halt_mem : kiselevRadHaltRadius M Q α lam ∈ Set.Ioc 0 (kiselevRadMinRadius M Q α) :=
    ⟨hr_halt_pos, hr_halt_le_min⟩
  have hlapse_lt : kiselevRadLapse M Q α r₂ < kiselevRadLapse M Q α r₁ :=
    strictAntiOn_kiselevRadLapse_Ioc hM hα hr₁_mem hr₂_mem hlt
  have hlapse_le :
      kiselevRadLapse M Q α r₁ ≤ kiselevRadLapse M Q α (kiselevRadHaltRadius M Q α lam) :=
    (strictAntiOn_kiselevRadLapse_Ioc hM hα).antitoneOn hr_halt_mem hr₁_mem hr₁.1
  have h1lam : 0 < 1 + lam := by linarith
  have hsq_nonneg : 0 ≤ kiselevRadModShiftSq M Q α lam r₁ := by
    rw [kiselevRadModShiftSq_eq_mul_sub_lapse]
    have hhalt := kiselevRadLapse_haltRadius hM hα hB.le
    exact mul_nonneg h1lam.le (by linarith)
  have hsq_lt : kiselevRadModShiftSq M Q α lam r₁ < kiselevRadModShiftSq M Q α lam r₂ := by
    rw [kiselevRadModShiftSq_eq_mul_sub_lapse, kiselevRadModShiftSq_eq_mul_sub_lapse]
    exact mul_lt_mul_of_pos_left (by linarith) h1lam
  rw [kiselevRadModShift_def, kiselevRadModShift_def]
  exact Real.sqrt_lt_sqrt hsq_nonneg hsq_lt

/-- Strict positivity of `kiselevRadModShiftSq` on the entire exterior ray `Set.Ici r₀` when
`0 ≤ lam`, `0 < M`, and `α < Q^2`. -/
theorem kiselevRadModShiftSq_pos_of_minRadius_le {M Q α lam r : ℝ} (hlam : 0 ≤ lam)
    (hM : 0 < M) (hα : α < Q ^ 2) (hr : kiselevRadMinRadius M Q α ≤ r) :
    0 < kiselevRadModShiftSq M Q α lam r := by
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hr₀_pos : 0 < kiselevRadMinRadius M Q α := kiselevRadMinRadius_pos hM hα
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr
  have hmr : Q ^ 2 - α ≤ M * r := by
    have hdiv : (Q ^ 2 - α) / M ≤ r := by rwa [kiselevRadMinRadius_def] at hr
    linarith [(div_le_iff₀ hM).mp hdiv]
  have hshift_pos : 0 < 2 * M / r - (Q ^ 2 - α) / r ^ 2 := by
    have heq : 2 * M / r - (Q ^ 2 - α) / r ^ 2 = (2 * M * r - (Q ^ 2 - α)) / r ^ 2 := by
      field_simp [hr_pos.ne']
    rw [heq]
    exact div_pos (by linarith) (sq_pos_of_pos hr_pos)
  rw [kiselevRadModShiftSq_def]
  exact mul_pos (by linarith) (by linarith)

/-- Strict radial decrease of `kiselevRadModShift` on `Set.Ici r₀` toward its saturation value when
`0 ≤ lam`, `0 < M`, and `α < Q^2`. -/
theorem strictAntiOn_kiselevRadModShift_Ici {M Q α lam : ℝ} (hlam : 0 ≤ lam) (hM : 0 < M)
    (hα : α < Q ^ 2) :
    StrictAntiOn (kiselevRadModShift M Q α lam) (Set.Ici (kiselevRadMinRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hlapse_lt : kiselevRadLapse M Q α r₁ < kiselevRadLapse M Q α r₂ :=
    strictMonoOn_kiselevRadLapse_Ici hM hα hr₁ hr₂ hlt
  have h1lam : 0 < 1 + lam := by linarith
  have hsq₂_pos : 0 < kiselevRadModShiftSq M Q α lam r₂ :=
    kiselevRadModShiftSq_pos_of_minRadius_le hlam hM hα hr₂
  have hsq_lt : kiselevRadModShiftSq M Q α lam r₂ < kiselevRadModShiftSq M Q α lam r₁ := by
    rw [kiselevRadModShiftSq_eq_mul_sub_lapse, kiselevRadModShiftSq_eq_mul_sub_lapse]
    exact mul_lt_mul_of_pos_left (by linarith) h1lam
  rw [kiselevRadModShift_def, kiselevRadModShift_def]
  exact Real.sqrt_lt_sqrt hsq₂_pos.le hsq_lt

/-- Unphysical divergence `v_mod^2(r) → +∞` as `r → 0⁺` on the `C ∩ D` branch (`lam < -1` and
`α < Q^2`). -/
theorem tendsto_kiselevRadModShiftSq_nhdsWithin_zero {M Q α lam : ℝ} (hlam : lam < -1)
    (hα : α < Q ^ 2) :
    Tendsto (kiselevRadModShiftSq M Q α lam) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have ha : 0 < -(1 + lam) * (Q ^ 2 - α) :=
    mul_pos (by linarith) (sub_pos.mpr hα)
  have hu : Tendsto (fun r : ℝ ↦ r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
  have hlin : Tendsto (fun r : ℝ ↦ (-(1 + lam) * (Q ^ 2 - α)) * r⁻¹ + 2 * M * (1 + lam))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hu.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have hprod : Tendsto
      (fun r : ℝ ↦ r⁻¹ * ((-(1 + lam) * (Q ^ 2 - α)) * r⁻¹ + 2 * M * (1 + lam)) + (1 + lam) * lam)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hu.atTop_mul_atTop₀ hlin).atTop_add tendsto_const_nhds
  refine hprod.congr fun r ↦ ?_
  rw [kiselevRadModShiftSq_def, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  ring

/-- Unphysical divergence `v_mod(r) → +∞` as `r → 0⁺` on the `C ∩ D` branch (`lam < -1` and
`α < Q^2`). -/
theorem tendsto_kiselevRadModShift_nhdsWithin_zero {M Q α lam : ℝ} (hlam : lam < -1)
    (hα : α < Q ^ 2) :
    Tendsto (kiselevRadModShift M Q α lam) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h :=
    Real.tendsto_sqrt_atTop.comp (tendsto_kiselevRadModShiftSq_nhdsWithin_zero (M := M) hlam hα)
  exact h.congr fun r ↦ (kiselevRadModShift_def M Q α lam r).symm

/-! ### 5. Smooth Dual-Horizon Lorentzian Spacetime Chart -/

/-- Strict lapse bound `f_rad(r) < 1 + lam` everywhere strictly beyond the halt radius `r_halt`
when `0 ≤ lam`, `0 < M`, and `α < Q^2`. -/
theorem kiselevRadLapse_lt_one_add_lam_of_haltRadius_lt {M Q α lam r : ℝ} (hlam : 0 ≤ lam)
    (hM : 0 < M) (hα : α < Q ^ 2) (hr : kiselevRadHaltRadius M Q α lam < r) :
    kiselevRadLapse M Q α r < 1 + lam := by
  have hc : 0 < Q ^ 2 - α := sub_pos.mpr hα
  have hB : -(M ^ 2) / (Q ^ 2 - α) < lam := by
    have hneg : -(M ^ 2) / (Q ^ 2 - α) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hM)) hc
    linarith
  rcases le_or_gt r (kiselevRadMinRadius M Q α) with hr_le | hr_gt
  · have hr_halt_pos : 0 < kiselevRadHaltRadius M Q α lam := kiselevRadHaltRadius_pos hM hα hB
    have hr_halt_mem : kiselevRadHaltRadius M Q α lam ∈ Set.Ioc 0 (kiselevRadMinRadius M Q α) :=
      ⟨hr_halt_pos, le_trans hr.le hr_le⟩
    have hr_mem : r ∈ Set.Ioc 0 (kiselevRadMinRadius M Q α) :=
      ⟨lt_trans hr_halt_pos hr, hr_le⟩
    have hlt := strictAntiOn_kiselevRadLapse_Ioc hM hα hr_halt_mem hr_mem hr
    rwa [kiselevRadLapse_haltRadius hM hα hB.le] at hlt
  · have hpos : 0 < kiselevRadModShiftSq M Q α lam r :=
      kiselevRadModShiftSq_pos_of_minRadius_le hlam hM hα hr_gt.le
    rw [kiselevRadModShiftSq_eq_mul_sub_lapse] at hpos
    have hsub : 0 < 1 + lam - kiselevRadLapse M Q α r :=
      pos_of_mul_pos_right hpos (by linarith)
    linarith

/-- Open modified Painlevé–Gullstrand coordinate chart
`U = {x ∈ efExteriorDomain | r_halt < x 1}` extending from the interior halt radius `r_halt` to
spatial infinity across `r₋`, `r₀`, and `r₊`. -/
noncomputable def radKiselevDualHorizonChart (M Q α lam : ℝ) : Opens (Fin 4 → ℝ) :=
  ⟨efExteriorDomain ∩ {x : Fin 4 → ℝ | kiselevRadHaltRadius M Q α lam < x 1},
    isOpen_efExteriorDomain.inter (isOpen_lt continuous_const (continuous_apply 1))⟩

/-- Definitional unfolding of the underlying set of `radKiselevDualHorizonChart`. -/
theorem coe_radKiselevDualHorizonChart (M Q α lam : ℝ) :
    (radKiselevDualHorizonChart M Q α lam : Set (Fin 4 → ℝ)) =
      efExteriorDomain ∩ {x : Fin 4 → ℝ | kiselevRadHaltRadius M Q α lam < x 1} := rfl

/-- Membership characterization for `radKiselevDualHorizonChart`. -/
@[simp, grind =]
theorem mem_radKiselevDualHorizonChart_iff {M Q α lam : ℝ} {x : Fin 4 → ℝ} :
    x ∈ radKiselevDualHorizonChart M Q α lam ↔
      x ∈ efExteriorDomain ∧ kiselevRadHaltRadius M Q α lam < x 1 := Iff.rfl

/-- Inclusion `radKiselevDualHorizonChart M Q α lam ⊆ efExteriorDomain`. -/
theorem radKiselevDualHorizonChart_subset_efExteriorDomain (M Q α lam : ℝ) :
    (radKiselevDualHorizonChart M Q α lam : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain :=
  fun _ hx ↦ hx.1

/-- Smooth sign-flipped (`IsLorentzianMetric 3`) modified Painlevé–Gullstrand metric on
`radKiselevDualHorizonChart M Q α lam` for `0 ≤ lam`, `0 < M`, and `α < Q^2`. -/
noncomputable def radKiselevDualHorizonMetricNeg {M Q α lam : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hlam : 0 ≤ lam) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := radKiselevDualHorizonChart M Q α lam) :=
  kiselevPGSpacetimeMetricNeg M Q α (1 / 3) lam (by linarith)
    (radKiselevDualHorizonChart M Q α lam)
    (radKiselevDualHorizonChart_subset_efExteriorDomain M Q α lam)
    (by
      rintro r ⟨x, hx, rfl⟩
      rw [kiselevLapse_one_third_eq_radLapse M Q α hx.1.1]
      exact kiselevRadLapse_lt_one_add_lam_of_haltRadius_lt hlam hM hα hx.2)

/-- `radKiselevDualHorizonMetricNeg` is a smooth 4-dimensional Lorentzian metric
(`IsLorentzianMetric 3`) everywhere on `radKiselevDualHorizonChart`. -/
theorem isLorentzianMetric_radKiselevDualHorizonMetricNeg {M Q α lam : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hlam : 0 ≤ lam) :
    IsLorentzianMetric 3 (radKiselevDualHorizonMetricNeg hM hα hlam) :=
  isLorentzianMetric_kiselevPGSpacetimeMetricNeg M Q α (1 / 3) lam _ _ _ _

/-- For any sub-extremal radiation-dominated charged Kiselev black hole (`0 < M`, `α < Q^2`,
`Q^2 - α < M^2`) and any `0 ≤ lam`, the single open chart
`U = radKiselevDualHorizonChart M Q α lam` carries the smooth `IsLorentzianMetric 3` modified
Painlevé–Gullstrand metric `kiselevPGSpacetimeMetricNeg M Q α (1 / 3) lam ...` and simultaneously
contains equatorial spacetime points at the inner horizon `r₋`, the extremum radius `r₀`, and the
outer horizon `r₊`. -/
theorem exists_radKiselev_dualHorizon_lorentzian_chart {M Q α lam : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hΔ : Q ^ 2 - α < M ^ 2) (hlam : 0 ≤ lam) :
    let U := radKiselevDualHorizonChart M Q α lam
    ∃ g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U),
      IsLorentzianMetric 3 g ∧
        mkEfPt 0 (kiselevRadInnerHorizon M Q α) (Real.pi / 2) 0 ∈ U ∧
        mkEfPt 0 (kiselevRadMinRadius M Q α) (Real.pi / 2) 0 ∈ U ∧
        mkEfPt 0 (kiselevRadOuterHorizon M Q α) (Real.pi / 2) 0 ∈ U ∧
        kiselevLapse M Q α (1 / 3) (kiselevRadInnerHorizon M Q α) = 0 ∧
        kiselevLapse M Q α (1 / 3) (kiselevRadOuterHorizon M Q α) = 0 := by
  intro U
  have h1lam : -1 < lam := by linarith
  have hr_in_pos : 0 < kiselevRadInnerHorizon M Q α :=
    kiselevRadInnerHorizon_pos hM hα hΔ.le
  have hr_halt_lt_in : kiselevRadHaltRadius M Q α lam < kiselevRadInnerHorizon M Q α :=
    kiselevRadHaltRadius_lt_innerHorizon hM hα hΔ.le h1lam
  obtain ⟨hr_in_lt_min, hr_min_lt_out⟩ :=
    kiselevRadInnerHorizon_lt_minRadius_lt_outerHorizon (sub_pos.mpr hα) hΔ
  have hr_min_pos : 0 < kiselevRadMinRadius M Q α := lt_trans hr_in_pos hr_in_lt_min
  have hr_out_pos : 0 < kiselevRadOuterHorizon M Q α := lt_trans hr_min_pos hr_min_lt_out
  have hr_halt_lt_min : kiselevRadHaltRadius M Q α lam < kiselevRadMinRadius M Q α :=
    lt_trans hr_halt_lt_in hr_in_lt_min
  have hr_halt_lt_out : kiselevRadHaltRadius M Q α lam < kiselevRadOuterHorizon M Q α :=
    lt_trans hr_halt_lt_min hr_min_lt_out
  refine ⟨radKiselevDualHorizonMetricNeg hM hα hlam,
    isLorentzianMetric_radKiselevDualHorizonMetricNeg hM hα hlam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_radKiselevDualHorizonChart_iff, mkEfPt_one]
    exact ⟨mem_efExteriorDomain_equator hr_in_pos, hr_halt_lt_in⟩
  · rw [mem_radKiselevDualHorizonChart_iff, mkEfPt_one]
    exact ⟨mem_efExteriorDomain_equator hr_min_pos, hr_halt_lt_min⟩
  · rw [mem_radKiselevDualHorizonChart_iff, mkEfPt_one]
    exact ⟨mem_efExteriorDomain_equator hr_out_pos, hr_halt_lt_out⟩
  · rw [kiselevLapse_one_third_eq_radLapse M Q α hr_in_pos]
    exact kiselevRadLapse_innerHorizon hr_in_pos.ne' (sub_pos.mpr hΔ).le
  · rw [kiselevLapse_one_third_eq_radLapse M Q α hr_out_pos]
    exact kiselevRadLapse_outerHorizon hr_out_pos.ne' (sub_pos.mpr hΔ).le

end Papers.arxiv_2510_07263

end
