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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2510_07263.KiselevDust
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

/-!
# Dust Kiselev Radial Dynamics, Horizon-Gap Comparison & Spacetime Chart (`arXiv:2510.07263v2`)

Formalization of the radial dynamics, asymptotic profiles, figure/text discrepancy verifications,
and radiation-vs-dust horizon-gap comparison from Subsection 2.2 (lines 273–393, Figures 3–4) and
Section 4 (lines 794–801) of Bijan Bagchi and Sauvik Sen, *"Painlevé-Gullstrand coordinates for
Kiselev black holes"* (`arXiv:2510.07263v2`, https://arxiv.org/abs/2510.07263).

## Main declarations

- **Derivative, monotonicity, sign intervals & dip comparison of `kiselevDustLapse`**:
  `hasDerivAt_kiselevDustLapse`, `deriv_kiselevDustLapse_extremumRadius`,
  `strictAntiOn_kiselevDustLapse_Ioc`, `strictMonoOn_kiselevDustLapse_Ici`,
  `kiselevDustLapse_neg_iff`, `kiselevDustLapse_pos_iff`,
  `kiselevDustLapse_min_strictAnti_alpha`.
- **Asymptotic saturation, halt radius & unphysical divergence of `kiselevDustModShift`**:
  `tendsto_kiselevDustModShiftSq_atTop`, `tendsto_kiselevDustModShift_atTop`,
  `kiselevDustHaltRadius`, `kiselevDustHaltRadius_def`, `kiselevDustHaltRadius_pos`,
  `kiselevDustModShiftSq_haltRadius`, `kiselevDustModShift_haltRadius`,
  `kiselevDustHaltRadius_lt_innerHorizon`, `kiselevDustHaltRadius_strictAnti_lambda`,
  `tendsto_kiselevDustHaltRadius_atTop`, `strictMonoOn_kiselevDustModShift_Icc`,
  `strictAntiOn_kiselevDustModShift_Ici`, `tendsto_kiselevDustModShift_nhdsWithin_zero`.
- **Line-325 & Figure-4(b) discrepancy verifications**:
  `erratum_dust_peak_velocity_nonzero`, `erratum_dust_peak_velocity_nonzero_benchmark`,
  `erratum_fig4b_subcaption_extremumRadius`.
- **Section 4 summary horizon-gap comparison (radiation vs. dust)**:
  `kiselevRadHorizonGap`, `kiselevRadHorizonGap_def`, `kiselevDustHorizonGap`,
  `kiselevDustHorizonGap_def`, `kiselevRadHorizonGap_sq_sub_dustHorizonGap_sq`,
  `kiselevDustHorizonGap_lt_radHorizonGap_iff`,
  `kiselevRadHorizonGap_lt_dustHorizonGap_of_one_le_mass`,
  `erratum_summary_horizon_gap_counterexample`.
- **Dual-horizon dust Lorentzian spacetime chart instantiation**:
  `dustKiselevExteriorChart`, `dustKiselevExteriorChart_def`,
  `exists_dustKiselev_dualHorizon_lorentzian_chart`.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»` under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

open Filter Lorentzian Set TopologicalSpace TauCeti.Manifold
open scoped Topology

namespace Papers.arxiv_2510_07263

/-! ### 1. Derivative, Monotonicity, Sign Intervals, and Dip Depth of `kiselevDustLapse` -/

/-- Radial derivative of the dust-sector Kiselev lapse `f(r) = 1 - (2M + α)/r + Q^2/r^2`:
`f'(r) = ((2M + α) r - 2 Q^2) / r^3` for `r ≠ 0`. -/
theorem hasDerivAt_kiselevDustLapse {M Q α r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevDustLapse M Q α) (((2 * M + α) * r - 2 * Q ^ 2) / r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 * M + α) * x⁻¹)
      ((2 * M + α) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul (2 * M + α)
  have h2 : HasDerivAt (fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹)
      (Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2)
  have h3 := ((hasDerivAt_const r (1 : ℝ)).sub h1).add h2
  have hfun : (((fun _ : ℝ ↦ (1 : ℝ)) - fun x : ℝ ↦ (2 * M + α) * x⁻¹) +
      fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹) = kiselevDustLapse M Q α := by
    ext x
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [kiselevDustLapse_def]
    ring
  have hderiv : 0 - (2 * M + α) * -(r ^ 2)⁻¹ +
      Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) =
      ((2 * M + α) * r - 2 * Q ^ 2) / r ^ 3 := by
    field_simp
    ring
  rw [hfun, hderiv] at h3
  exact h3

/-- The radial derivative of `kiselevDustLapse` vanishes at `r₀ = 2 Q^2 / (2M + α)`. -/
theorem deriv_kiselevDustLapse_extremumRadius {M Q α : ℝ} (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) :
    deriv (kiselevDustLapse M Q α) (kiselevDustExtremumRadius M Q α) = 0 := by
  have hr₀ : kiselevDustExtremumRadius M Q α ≠ 0 := by
    rw [kiselevDustExtremumRadius_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hQ)) hB
  rw [(hasDerivAt_kiselevDustLapse hr₀).deriv]
  have hnum : (2 * M + α) * kiselevDustExtremumRadius M Q α - 2 * Q ^ 2 = 0 := by
    rw [kiselevDustExtremumRadius_def]
    field_simp
    ring
  rw [hnum, zero_div]

/-- `kiselevDustLapse M Q α` is strictly decreasing on `(0, r₀]` whenever `0 < 2M + α` and
`Q ≠ 0`. -/
theorem strictAntiOn_kiselevDustLapse_Ioc {M Q α : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    StrictAntiOn (kiselevDustLapse M Q α) (Set.Ioc 0 (kiselevDustExtremumRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := hr₁.1
  have hr₂_le : r₂ ≤ kiselevDustExtremumRadius M Q α := hr₂.2
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hlt
  have hr₀_pos : 0 < kiselevDustExtremumRadius M Q α := kiselevDustExtremumRadius_pos hB hQ
  rw [kiselevDustLapse_eq_min_add_sq_radius hr₁_pos.ne' hB.ne' hQ,
    kiselevDustLapse_eq_min_add_sq_radius hr₂_pos.ne' hB.ne' hQ]
  have hinv_lt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁_pos hlt
  have hinv_le : 1 / kiselevDustExtremumRadius M Q α ≤ 1 / r₂ :=
    one_div_le_one_div_of_le hr₂_pos hr₂_le
  have hnonneg : 0 ≤ 1 / r₂ - 1 / kiselevDustExtremumRadius M Q α := sub_nonneg.mpr hinv_le
  have hdiff_lt : 1 / r₂ - 1 / kiselevDustExtremumRadius M Q α <
      1 / r₁ - 1 / kiselevDustExtremumRadius M Q α := by linarith
  have hsq_lt : (1 / r₂ - 1 / kiselevDustExtremumRadius M Q α) ^ 2 <
      (1 / r₁ - 1 / kiselevDustExtremumRadius M Q α) ^ 2 := by nlinarith
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
  linarith [mul_lt_mul_of_pos_left hsq_lt hQ2]

/-- `kiselevDustLapse M Q α` is strictly increasing on `[r₀, ∞)` whenever `0 < 2M + α` and
`Q ≠ 0`. -/
theorem strictMonoOn_kiselevDustLapse_Ici {M Q α : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    StrictMonoOn (kiselevDustLapse M Q α) (Set.Ici (kiselevDustExtremumRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₀_pos : 0 < kiselevDustExtremumRadius M Q α := kiselevDustExtremumRadius_pos hB hQ
  have hr₁_ge : kiselevDustExtremumRadius M Q α ≤ r₁ := hr₁
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₁_ge
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hlt
  rw [kiselevDustLapse_eq_min_add_sq_radius hr₁_pos.ne' hB.ne' hQ,
    kiselevDustLapse_eq_min_add_sq_radius hr₂_pos.ne' hB.ne' hQ]
  have hinv_lt : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁_pos hlt
  have hinv_le : 1 / r₁ ≤ 1 / kiselevDustExtremumRadius M Q α :=
    one_div_le_one_div_of_le hr₀_pos hr₁_ge
  have hnonneg : 0 ≤ 1 / kiselevDustExtremumRadius M Q α - 1 / r₁ := sub_nonneg.mpr hinv_le
  have hdiff_lt : 1 / kiselevDustExtremumRadius M Q α - 1 / r₁ <
      1 / kiselevDustExtremumRadius M Q α - 1 / r₂ := by linarith
  have hsq1 : (1 / r₁ - 1 / kiselevDustExtremumRadius M Q α) ^ 2 =
      (1 / kiselevDustExtremumRadius M Q α - 1 / r₁) ^ 2 := by ring
  have hsq2 : (1 / r₂ - 1 / kiselevDustExtremumRadius M Q α) ^ 2 =
      (1 / kiselevDustExtremumRadius M Q α - 1 / r₂) ^ 2 := by ring
  rw [hsq1, hsq2]
  have hsq_lt : (1 / kiselevDustExtremumRadius M Q α - 1 / r₁) ^ 2 <
      (1 / kiselevDustExtremumRadius M Q α - 1 / r₂) ^ 2 := by nlinarith
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
  linarith [mul_lt_mul_of_pos_left hsq_lt hQ2]

/-- Exact negative-lapse region `(r₋, r₊)`: for `r ≠ 0` and `0 ≤ (2M + α)^2 - 4 Q^2`,
`kiselevDustLapse M Q α r < 0` iff `r₋ < r < r₊`. -/
theorem kiselevDustLapse_neg_iff {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevDustLapse M Q α r < 0 ↔
      kiselevDustInnerHorizon M Q α < r ∧ r < kiselevDustOuterHorizon M Q α := by
  rw [kiselevDustLapse_eq_div hr, div_neg_iff, sq_sub_mul_add_sq_eq_mul_horizons hΔ]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hle : kiselevDustInnerHorizon M Q α ≤ kiselevDustOuterHorizon M Q α :=
    kiselevDustInnerHorizon_le_outer M Q α
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exfalso; linarith
    · rcases mul_neg_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exfalso; linarith
      · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨mul_neg_of_neg_of_pos ?_ ?_, hr2⟩ <;> linarith

/-- Exact positive-lapse region: for `r ≠ 0` and `0 ≤ (2M + α)^2 - 4 Q^2`,
`0 < kiselevDustLapse M Q α r` iff `r < r₋ ∨ r₊ < r`. -/
theorem kiselevDustLapse_pos_iff {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    0 < kiselevDustLapse M Q α r ↔
      r < kiselevDustInnerHorizon M Q α ∨ kiselevDustOuterHorizon M Q α < r := by
  rw [kiselevDustLapse_eq_div hr, div_pos_iff, sq_sub_mul_add_sq_eq_mul_horizons hΔ]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hle : kiselevDustInnerHorizon M Q α ≤ kiselevDustOuterHorizon M Q α :=
    kiselevDustInnerHorizon_le_outer M Q α
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · rcases mul_pos_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exfalso; linarith
  · rintro (h | h)
    · refine Or.inl ⟨mul_pos_of_neg_of_neg ?_ ?_, hr2⟩ <;> linarith
    · refine Or.inl ⟨mul_pos ?_ ?_, hr2⟩ <;> linarith

/-- Deeper minimum dip of `kiselevDustLapse` with increasing `α`: whenever `0 < 2M + α₁`,
`Q ≠ 0`, and `α₁ < α₂`, the global minimum `f(r₀)` strictly decreases in `α`. -/
theorem kiselevDustLapse_min_strictAnti_alpha {M Q α₁ α₂ : ℝ}
    (hB : 0 < 2 * M + α₁) (hQ : Q ≠ 0) (hα : α₁ < α₂) :
    kiselevDustLapse M Q α₂ (kiselevDustExtremumRadius M Q α₂) <
      kiselevDustLapse M Q α₁ (kiselevDustExtremumRadius M Q α₁) := by
  have hB2 : 0 < 2 * M + α₂ := by linarith
  rw [kiselevDustLapse_at_extremumRadius hB2.ne' hQ,
    kiselevDustLapse_at_extremumRadius hB.ne' hQ]
  have hsq : (2 * M + α₁) ^ 2 < (2 * M + α₂) ^ 2 := by nlinarith
  have hdiv : (2 * M + α₁) ^ 2 / (4 * Q ^ 2) < (2 * M + α₂) ^ 2 / (4 * Q ^ 2) :=
    div_lt_div_of_pos_right hsq (by positivity)
  linarith

/-! ### 2. Asymptotic Saturation, Halt Radius, and Unphysical Divergence -/

/-- Asymptotic saturation of `kiselevDustModShiftSq` as `r → ∞`: `v^2(r) → (1 + λ) λ`. -/
theorem tendsto_kiselevDustModShiftSq_atTop (M Q α lam : ℝ) :
    Filter.Tendsto (kiselevDustModShiftSq M Q α lam) Filter.atTop (nhds ((1 + lam) * lam)) := by
  have hfun : kiselevDustModShiftSq M Q α lam =
      fun r ↦ (1 + lam) * ((2 * M + α) / r - Q ^ 2 / r ^ 2 + lam) := by
    ext r
    exact kiselevDustModShiftSq_def M Q α lam r
  rw [hfun]
  have h1 : Filter.Tendsto (fun r : ℝ ↦ (2 * M + α) / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Filter.Tendsto (fun r : ℝ ↦ Q ^ 2 / r ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ (1 + lam) * ((2 * M + α) / r - Q ^ 2 / r ^ 2 + lam))
      Filter.atTop (nhds ((1 + lam) * (0 - 0 + lam))) :=
    tendsto_const_nhds.mul (((h1.sub h2).add tendsto_const_nhds))
  simpa using hlim

/-- Asymptotic saturation of `kiselevDustModShift` as `r → ∞`: `v(r) → √((1 + λ) λ)`. -/
theorem tendsto_kiselevDustModShift_atTop (M Q α lam : ℝ) :
    Filter.Tendsto (kiselevDustModShift M Q α lam) Filter.atTop
      (nhds (Real.sqrt ((1 + lam) * lam))) := by
  have hfun : kiselevDustModShift M Q α lam =
      fun r ↦ Real.sqrt (kiselevDustModShiftSq M Q α lam r) := by
    ext r
    exact kiselevDustModShift_def M Q α lam r
  rw [hfun]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_kiselevDustModShiftSq_atTop M Q α lam)

/-- Halt radius `r_halt = 2 Q^2 / ((2M + α) + √((2M + α)^2 + 4 λ Q^2))` where the modified
Painlevé–Gullstrand shift velocity vanishes on the physical branch. -/
def kiselevDustHaltRadius (M Q α lam : ℝ) : ℝ :=
  2 * Q ^ 2 / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2))

/-- Definitional unfolding of `kiselevDustHaltRadius`. -/
theorem kiselevDustHaltRadius_def (M Q α lam : ℝ) :
    kiselevDustHaltRadius M Q α lam =
      2 * Q ^ 2 / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2)) :=
  rfl

/-- Positivity of `kiselevDustHaltRadius` when `0 < 2M + α` and `Q ≠ 0`. -/
theorem kiselevDustHaltRadius_pos {M Q α lam : ℝ} (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) :
    0 < kiselevDustHaltRadius M Q α lam := by
  rw [kiselevDustHaltRadius_def]
  have hs : 0 ≤ Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2) := Real.sqrt_nonneg _
  have hden : 0 < (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2) := by linarith
  exact div_pos (by positivity) hden

/-- At `r = kiselevDustHaltRadius`, `kiselevDustModShiftSq` vanishes whenever `0 < 2M + α`,
`Q ≠ 0`, and `-((2M + α)^2) / (4 Q^2) < λ`. -/
theorem kiselevDustModShiftSq_haltRadius {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam : -((2 * M + α) ^ 2) / (4 * Q ^ 2) < lam) :
    kiselevDustModShiftSq M Q α lam (kiselevDustHaltRadius M Q α lam) = 0 := by
  set B : ℝ := 2 * M + α
  have hQ2 : 0 < 4 * Q ^ 2 := by positivity
  have hΔ : 0 < B ^ 2 + 4 * lam * Q ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hlam hQ2
    have heq : -B ^ 2 / (4 * Q ^ 2) * (4 * Q ^ 2) = -B ^ 2 := by field_simp
    have hmul' : -B ^ 2 < 4 * lam * Q ^ 2 := by
      have : lam * (4 * Q ^ 2) = 4 * lam * Q ^ 2 := by ring
      linarith
    linarith
  set S : ℝ := Real.sqrt (B ^ 2 + 4 * lam * Q ^ 2)
  have hSsq : S ^ 2 = B ^ 2 + 4 * lam * Q ^ 2 := Real.sq_sqrt hΔ.le
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hBS_ne : B + S ≠ 0 := by linarith
  rw [kiselevDustModShiftSq_def, kiselevDustHaltRadius_def]
  change (1 + lam) * (B / (2 * Q ^ 2 / (B + S)) - Q ^ 2 / (2 * Q ^ 2 / (B + S)) ^ 2 + lam) = 0
  have hnum : B / (2 * Q ^ 2 / (B + S)) - Q ^ 2 / (2 * Q ^ 2 / (B + S)) ^ 2 + lam =
      (B ^ 2 - S ^ 2 + 4 * lam * Q ^ 2) / (4 * Q ^ 2) := by
    field_simp [hQ, hBS_ne]
    ring
  rw [hnum, hSsq]
  ring

/-- At `r = kiselevDustHaltRadius`, `kiselevDustModShift` vanishes. -/
theorem kiselevDustModShift_haltRadius {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam : -((2 * M + α) ^ 2) / (4 * Q ^ 2) < lam) :
    kiselevDustModShift M Q α lam (kiselevDustHaltRadius M Q α lam) = 0 := by
  rw [kiselevDustModShift_def, kiselevDustModShiftSq_haltRadius hB hQ hlam, Real.sqrt_zero]

/-- Strict ordering `r_halt < r₀` whenever `0 < 2M + α`, `Q ≠ 0`, and
`-((2M + α)^2) / (4 Q^2) < λ`. -/
theorem kiselevDustHaltRadius_lt_extremumRadius {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam : -((2 * M + α) ^ 2) / (4 * Q ^ 2) < lam) :
    kiselevDustHaltRadius M Q α lam < kiselevDustExtremumRadius M Q α := by
  set B : ℝ := 2 * M + α
  have hQ2 : 0 < 4 * Q ^ 2 := by positivity
  have hΔ : 0 < B ^ 2 + 4 * lam * Q ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hlam hQ2
    have heq : -B ^ 2 / (4 * Q ^ 2) * (4 * Q ^ 2) = -B ^ 2 := by field_simp
    have hmul' : lam * (4 * Q ^ 2) = 4 * lam * Q ^ 2 := by ring
    linarith
  have hS : 0 < Real.sqrt (B ^ 2 + 4 * lam * Q ^ 2) := Real.sqrt_pos.mpr hΔ
  rw [kiselevDustHaltRadius_def, kiselevDustExtremumRadius_def]
  exact div_lt_div_of_pos_left (by positivity) hB (by linarith)

/-- The halt radius lies strictly inside the inner horizon (`r_halt < r₋`) whenever
`-1 < λ`, `0 < 2M + α`, `Q ≠ 0`, and `4 Q^2 ≤ (2M + α)^2`. -/
theorem kiselevDustHaltRadius_lt_innerHorizon {M Q α lam : ℝ}
    (hlam : -1 < lam) (hB : 0 < 2 * M + α) (hQ : Q ≠ 0)
    (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustHaltRadius M Q α lam < kiselevDustInnerHorizon M Q α := by
  set B : ℝ := 2 * M + α
  have hΔ0 : 0 ≤ B ^ 2 - 4 * Q ^ 2 := sub_nonneg.mpr hΔ
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
  have hΔ_lt : B ^ 2 - 4 * Q ^ 2 < B ^ 2 + 4 * lam * Q ^ 2 := by nlinarith
  have hS_lt : Real.sqrt (B ^ 2 - 4 * Q ^ 2) < Real.sqrt (B ^ 2 + 4 * lam * Q ^ 2) :=
    Real.sqrt_lt_sqrt hΔ0 hΔ_lt
  have hBS_pos : 0 < B + Real.sqrt (B ^ 2 - 4 * Q ^ 2) := by
    linarith [Real.sqrt_nonneg (B ^ 2 - 4 * Q ^ 2)]
  have hinner_eq : kiselevDustInnerHorizon M Q α =
      2 * Q ^ 2 / (B + Real.sqrt (B ^ 2 - 4 * Q ^ 2)) := by
    rw [kiselevDustInnerHorizon_def]
    have hsq : Real.sqrt (B ^ 2 - 4 * Q ^ 2) ^ 2 = B ^ 2 - 4 * Q ^ 2 := Real.sq_sqrt hΔ0
    field_simp [hBS_pos.ne']
    nlinarith
  rw [kiselevDustHaltRadius_def, hinner_eq]
  exact div_lt_div_of_pos_left (by positivity) hBS_pos (by linarith)

/-- Strict anti-monotonicity of the halt radius in `λ`: higher `λ` penetrates closer to `r = 0`
(`r_halt(λ₂) < r_halt(λ₁)` for `λ₁ < λ₂`). -/
theorem kiselevDustHaltRadius_strictAnti_lambda {M Q α lam₁ lam₂ : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam₁ : -((2 * M + α) ^ 2) / (4 * Q ^ 2) ≤ lam₁)
    (hlt : lam₁ < lam₂) :
    kiselevDustHaltRadius M Q α lam₂ < kiselevDustHaltRadius M Q α lam₁ := by
  set B : ℝ := 2 * M + α
  have h4Q2 : 0 < 4 * Q ^ 2 := by positivity
  have hΔ1 : 0 ≤ B ^ 2 + 4 * lam₁ * Q ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hlam₁ h4Q2.le
    have heq : -B ^ 2 / (4 * Q ^ 2) * (4 * Q ^ 2) = -B ^ 2 := by field_simp
    have hmul' : lam₁ * (4 * Q ^ 2) = 4 * lam₁ * Q ^ 2 := by ring
    linarith
  have hΔ_lt : B ^ 2 + 4 * lam₁ * Q ^ 2 < B ^ 2 + 4 * lam₂ * Q ^ 2 := by nlinarith
  have hS_lt : Real.sqrt (B ^ 2 + 4 * lam₁ * Q ^ 2) <
      Real.sqrt (B ^ 2 + 4 * lam₂ * Q ^ 2) := Real.sqrt_lt_sqrt hΔ1 hΔ_lt
  have hden1 : 0 < B + Real.sqrt (B ^ 2 + 4 * lam₁ * Q ^ 2) := by
    linarith [Real.sqrt_nonneg (B ^ 2 + 4 * lam₁ * Q ^ 2)]
  rw [kiselevDustHaltRadius_def, kiselevDustHaltRadius_def]
  exact div_lt_div_of_pos_left (by positivity) hden1 (by linarith)

/-- As `λ → ∞`, the halt radius tends to the central singularity `r = 0` whenever `Q ≠ 0`. -/
theorem tendsto_kiselevDustHaltRadius_atTop {M Q α : ℝ} (hQ : Q ≠ 0) :
    Filter.Tendsto (kiselevDustHaltRadius M Q α) Filter.atTop (nhds 0) := by
  have hQ2 : 0 < 4 * Q ^ 2 := by positivity
  have hden : Filter.Tendsto
      (fun lam : ℝ ↦ (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    set K : ℝ := max (b - (2 * M + α)) 0
    refine ⟨K ^ 2 / (4 * Q ^ 2), fun lam hlam ↦ ?_⟩
    have hmul : K ^ 2 ≤ 4 * lam * Q ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hlam hQ2.le
      have h2 : K ^ 2 / (4 * Q ^ 2) * (4 * Q ^ 2) = K ^ 2 := div_mul_cancel₀ _ hQ2.ne'
      linarith
    have hsq : K ^ 2 ≤ (2 * M + α) ^ 2 + 4 * lam * Q ^ 2 := by
      have hB2 : 0 ≤ (2 * M + α) ^ 2 := sq_nonneg _
      linarith
    have hs : K ≤ Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2) := Real.le_sqrt_of_sq_le hsq
    have hbK : b - (2 * M + α) ≤ K := le_max_left _ _
    linarith
  have hfun : kiselevDustHaltRadius M Q α =
      fun lam ↦ 2 * Q ^ 2 /
        ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 + 4 * lam * Q ^ 2)) := by
    ext lam
    exact kiselevDustHaltRadius_def M Q α lam
  rw [hfun]
  exact tendsto_const_nhds.div_atTop hden

/-- On `[r_halt, r₀]`, `kiselevDustModShift M Q α lam` is strictly increasing whenever `0 < 2M + α`,
`Q ≠ 0`, `-1 < λ`, and `-((2M + α)^2) / (4 Q^2) < λ`. -/
theorem strictMonoOn_kiselevDustModShift_Icc {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam : -1 < lam)
    (hdom : -((2 * M + α) ^ 2) / (4 * Q ^ 2) < lam) :
    StrictMonoOn (kiselevDustModShift M Q α lam)
      (Set.Icc (kiselevDustHaltRadius M Q α lam) (kiselevDustExtremumRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hrh_pos : 0 < kiselevDustHaltRadius M Q α lam := kiselevDustHaltRadius_pos hB hQ
  have hr₀_pos : 0 < kiselevDustExtremumRadius M Q α := kiselevDustExtremumRadius_pos hB hQ
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hrh_pos hr₁.1
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hlt
  have h1lam : 0 < 1 + lam := by linarith
  have hf_lt : kiselevDustLapse M Q α r₂ < kiselevDustLapse M Q α r₁ :=
    strictAntiOn_kiselevDustLapse_Ioc hB hQ ⟨hr₁_pos, hr₁.2⟩ ⟨hr₂_pos, hr₂.2⟩ hlt
  have hsq_lt : kiselevDustModShiftSq M Q α lam r₁ < kiselevDustModShiftSq M Q α lam r₂ := by
    rw [kiselevDustModShiftSq_eq_lapse, kiselevDustModShiftSq_eq_lapse]
    exact mul_lt_mul_of_pos_left (by linarith) h1lam
  have hr₁_nonneg : 0 ≤ kiselevDustModShiftSq M Q α lam r₁ := by
    have hrh_lt_r₀ : kiselevDustHaltRadius M Q α lam ≤ kiselevDustExtremumRadius M Q α :=
      (kiselevDustHaltRadius_lt_extremumRadius hB hQ hdom).le
    have hf_le : kiselevDustLapse M Q α r₁ ≤
        kiselevDustLapse M Q α (kiselevDustHaltRadius M Q α lam) := by
      rcases eq_or_lt_of_le hr₁.1 with heq | hgt
      · rw [← heq]
      · exact (strictAntiOn_kiselevDustLapse_Ioc hB hQ ⟨hrh_pos, hrh_lt_r₀⟩
          ⟨hr₁_pos, hr₁.2⟩ hgt).le
    have hsq_ge : kiselevDustModShiftSq M Q α lam (kiselevDustHaltRadius M Q α lam) ≤
        kiselevDustModShiftSq M Q α lam r₁ := by
      rw [kiselevDustModShiftSq_eq_lapse, kiselevDustModShiftSq_eq_lapse]
      exact mul_le_mul_of_nonneg_left (by linarith) h1lam.le
    rwa [kiselevDustModShiftSq_haltRadius hB hQ hdom] at hsq_ge
  rw [kiselevDustModShift_def, kiselevDustModShift_def]
  exact Real.sqrt_lt_sqrt hr₁_nonneg hsq_lt

/-- Beyond the peak radius `r₀`, `kiselevDustModShift M Q α lam` is strictly decreasing on
`[r₀, ∞)` for all `0 ≤ λ`, `0 < 2M + α`, and `Q ≠ 0`. -/
theorem strictAntiOn_kiselevDustModShift_Ici {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hlam : 0 ≤ lam) :
    StrictAntiOn (kiselevDustModShift M Q α lam) (Set.Ici (kiselevDustExtremumRadius M Q α)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₀_pos : 0 < kiselevDustExtremumRadius M Q α := kiselevDustExtremumRadius_pos hB hQ
  have hr₂_ge : kiselevDustExtremumRadius M Q α ≤ r₂ := hr₂
  have hr₁_ge : kiselevDustExtremumRadius M Q α ≤ r₁ := hr₁
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₀_pos hr₂_ge
  have h1lam : 0 < 1 + lam := by linarith
  have hf_lt : kiselevDustLapse M Q α r₁ < kiselevDustLapse M Q α r₂ :=
    strictMonoOn_kiselevDustLapse_Ici hB hQ hr₁ hr₂ hlt
  have hsq_lt : kiselevDustModShiftSq M Q α lam r₂ < kiselevDustModShiftSq M Q α lam r₁ := by
    rw [kiselevDustModShiftSq_eq_lapse, kiselevDustModShiftSq_eq_lapse]
    exact mul_lt_mul_of_pos_left (by linarith) h1lam
  have hr₂_nonneg : 0 ≤ kiselevDustModShiftSq M Q α lam r₂ := by
    rw [kiselevDustModShiftSq_def]
    have hBr : 2 * Q ^ 2 ≤ (2 * M + α) * r₂ := by
      have hmul := mul_le_mul_of_nonneg_left hr₂_ge hB.le
      have heq : (2 * M + α) * kiselevDustExtremumRadius M Q α = 2 * Q ^ 2 := by
        rw [kiselevDustExtremumRadius_def]
        field_simp [hB.ne']
      linarith
    have hQ2_pos : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
    have hshift_pos : 0 < (2 * M + α) / r₂ - Q ^ 2 / r₂ ^ 2 := by
      have heq : (2 * M + α) / r₂ - Q ^ 2 / r₂ ^ 2 = ((2 * M + α) * r₂ - Q ^ 2) / r₂ ^ 2 := by
        field_simp [hr₂_pos.ne']
      rw [heq]
      exact div_pos (by linarith) (sq_pos_of_pos hr₂_pos)
    exact mul_nonneg h1lam.le (by linarith)
  rw [kiselevDustModShift_def, kiselevDustModShift_def]
  exact Real.sqrt_lt_sqrt hr₂_nonneg hsq_lt

/-- Unphysical branch `R ∩ S` (`λ < -1`, `Q ≠ 0`): `kiselevDustModShift M Q α lam r → +∞`
as `r → 0⁺`. -/
theorem tendsto_kiselevDustModShift_nhdsWithin_zero {M Q α lam : ℝ}
    (hlam : lam < -1) (hQ : Q ≠ 0) :
    Filter.Tendsto (kiselevDustModShift M Q α lam) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
  have hc : 0 < -(1 + lam) := by linarith
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hsq : Filter.Tendsto (fun r : ℝ ↦ r ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc2 : ContinuousAt (fun r : ℝ ↦ r ^ 2) 0 := (continuous_pow 2).continuousAt
        simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ sq_pos_of_pos hr
    exact tendsto_inv_nhdsGT_zero.comp hsq
  have hpoly : Filter.Tendsto (fun r : ℝ ↦ -(1 + lam) * (Q ^ 2 - (2 * M + α) * r - lam * r ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 + lam) * Q ^ 2)) := by
    have hcont : ContinuousAt
        (fun r : ℝ ↦ -(1 + lam) * (Q ^ 2 - (2 * M + α) * r - lam * r ^ 2)) 0 := by
      fun_prop
    have h0 : -(1 + lam) * (Q ^ 2 - (2 * M + α) * 0 - lam * 0 ^ 2) = -(1 + lam) * Q ^ 2 := by
      ring
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_lim : Filter.Tendsto (kiselevDustModShiftSq M Q α lam)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hmul := Filter.Tendsto.atTop_mul_pos (mul_pos hc hQ2) hinv2 hpoly
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    rw [kiselevDustModShiftSq_def]
    field_simp [hr.ne']
    ring
  have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    refine ⟨max b 0 ^ 2, fun y hy ↦ le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le hy)⟩
  have hcomp := hsqrt.comp hsq_lim
  refine hcomp.congr fun r ↦ ?_
  exact (kiselevDustModShift_def M Q α lam r).symm

/-! ### 3. Line-325 and Figure-4(b) Discrepancy Verifications -/

/-- Peak velocity non-vanishing property: at `r₀ = 2 Q^2 / (2M + α)`, the radial derivative
`v'(r₀)` vanishes while the velocity itself is strictly positive (`v(r₀) > 0`) throughout the
admissible domain `kiselevDustLambdaDomain M Q α`. -/
theorem erratum_dust_peak_velocity_nonzero {M Q α lam : ℝ}
    (hB : 2 * M + α ≠ 0) (hQ : Q ≠ 0) (hlam : lam ∈ kiselevDustLambdaDomain M Q α) :
    deriv (kiselevDustModShift M Q α lam) (kiselevDustExtremumRadius M Q α) = 0 ∧
      0 < kiselevDustModShift M Q α lam (kiselevDustExtremumRadius M Q α) := by
  have hpos : 0 < kiselevDustModShiftSq M Q α lam (kiselevDustExtremumRadius M Q α) := by
    rw [kiselevDustModShiftSq_peak_radius hB hQ]
    exact (mem_kiselevDustLambdaDomain_iff M Q α lam).mp hlam
  refine ⟨deriv_kiselevDustModShift_extremumRadius hB hQ hpos, ?_⟩
  rw [kiselevDustModShift_def]
  exact Real.sqrt_pos.mpr hpos

/-- Explicit rational benchmark witness at `(M, Q, α, λ) = (1, 3 / 4, 1 / 2, 10)` confirming
`v'(9 / 20) = 0` and `0 < v(9 / 20)`. -/
theorem erratum_dust_peak_velocity_nonzero_benchmark :
    deriv (kiselevDustModShift 1 (3 / 4) (1 / 2) 10) (9 / 20) = 0 ∧
      0 < kiselevDustModShift 1 (3 / 4) (1 / 2) 10 (9 / 20) := by
  have hB : 2 * (1 : ℝ) + 1 / 2 ≠ 0 := by norm_num
  have hQ : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have hr₀ : kiselevDustExtremumRadius 1 (3 / 4) (1 / 2) = 9 / 20 :=
    kiselevDustExtremumRadius_benchmark_half_alpha.1
  have hlam : (10 : ℝ) ∈ kiselevDustLambdaDomain 1 (3 / 4) (1 / 2) := by
    rw [mem_kiselevDustLambdaDomain_iff, hr₀]
    norm_num
  have h := erratum_dust_peak_velocity_nonzero hB hQ hlam
  rwa [hr₀] at h

/-- Benchmark extremum-radius comparison at `(M, Q) = (1, 3 / 4)`: `α = 1 / 10` gives
`r₀ = 15 / 28 ≠ 9 / 20`, whereas `α = 1 / 2` gives `r₀ = 9 / 20` (`0.45`). -/
theorem erratum_fig4b_subcaption_extremumRadius :
    kiselevDustExtremumRadius 1 (3 / 4) (1 / 10) = 15 / 28 ∧
      (15 / 28 : ℝ) ≠ 9 / 20 ∧
      kiselevDustExtremumRadius 1 (3 / 4) (1 / 2) = 9 / 20 := by
  refine ⟨?_, by norm_num, kiselevDustExtremumRadius_benchmark_half_alpha.1⟩
  rw [kiselevDustExtremumRadius_def]
  norm_num

/-! ### 4. Section 4 Summary Horizon-Gap Comparison (Radiation vs. Dust) -/

/-- Horizon barrier width `r₊ - r₋` in the radiation-dominated (`ω = 1 / 3`) charged Kiselev
sector. -/
def kiselevRadHorizonGap (M Q α : ℝ) : ℝ :=
  kiselevRadOuterHorizon M Q α - kiselevRadInnerHorizon M Q α

/-- Definitional unfolding of `kiselevRadHorizonGap`. -/
theorem kiselevRadHorizonGap_def (M Q α : ℝ) :
    kiselevRadHorizonGap M Q α =
      kiselevRadOuterHorizon M Q α - kiselevRadInnerHorizon M Q α :=
  rfl

/-- Closed-form square-root formula `kiselevRadHorizonGap M Q α = 2 √(M^2 - (Q^2 - α))`. -/
theorem kiselevRadHorizonGap_eq (M Q α : ℝ) :
    kiselevRadHorizonGap M Q α = 2 * Real.sqrt (M ^ 2 - (Q ^ 2 - α)) :=
  kiselevRadOuterHorizon_sub_innerHorizon M Q α

/-- Horizon barrier width `r₊ - r₋` in the dust-dominated (`ω = 0`) charged Kiselev sector. -/
def kiselevDustHorizonGap (M Q α : ℝ) : ℝ :=
  kiselevDustOuterHorizon M Q α - kiselevDustInnerHorizon M Q α

/-- Definitional unfolding of `kiselevDustHorizonGap`. -/
theorem kiselevDustHorizonGap_def (M Q α : ℝ) :
    kiselevDustHorizonGap M Q α =
      kiselevDustOuterHorizon M Q α - kiselevDustInnerHorizon M Q α :=
  rfl

/-- Closed-form square-root formula `kiselevDustHorizonGap M Q α = √((2M + α)^2 - 4 Q^2)`. -/
theorem kiselevDustHorizonGap_eq (M Q α : ℝ) :
    kiselevDustHorizonGap M Q α = Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) :=
  kiselevDustOuterHorizon_sub_inner M Q α

/-- Exact squared horizon-gap difference between radiation and dust:
`(Δr_rad)^2 - (Δr_dust)^2 = α (4 - 4M - α)`. -/
theorem kiselevRadHorizonGap_sq_sub_dustHorizonGap_sq {M Q α : ℝ}
    (hRad : 0 ≤ M ^ 2 - (Q ^ 2 - α)) (hDust : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevRadHorizonGap M Q α ^ 2 - kiselevDustHorizonGap M Q α ^ 2 = α * (4 - 4 * M - α) := by
  rw [kiselevRadHorizonGap_eq, kiselevDustHorizonGap_eq]
  have h1 : (2 * Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 2 = 4 * (M ^ 2 - (Q ^ 2 - α)) := by
    rw [mul_pow, Real.sq_sqrt hRad]
    norm_num
  have h2 : Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ^ 2 = (2 * M + α) ^ 2 - 4 * Q ^ 2 :=
    Real.sq_sqrt hDust
  rw [h1, h2]
  ring

/-- Exact characterization of when the radiation horizon gap exceeds the dust horizon gap
(`0 < α`): `Δr_dust < Δr_rad ↔ α < 4 (1 - M)`. -/
theorem kiselevDustHorizonGap_lt_radHorizonGap_iff {M Q α : ℝ} (hα : 0 < α)
    (hRad : 0 ≤ M ^ 2 - (Q ^ 2 - α)) (hDust : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevDustHorizonGap M Q α < kiselevRadHorizonGap M Q α ↔ α < 4 * (1 - M) := by
  have hrad_nn : 0 ≤ kiselevRadHorizonGap M Q α := by
    rw [kiselevRadHorizonGap_eq]
    exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hdust_nn : 0 ≤ kiselevDustHorizonGap M Q α := by
    rw [kiselevDustHorizonGap_eq]
    exact Real.sqrt_nonneg _
  have hdiff := kiselevRadHorizonGap_sq_sub_dustHorizonGap_sq hRad hDust
  constructor
  · intro hlt
    have hsq : kiselevDustHorizonGap M Q α ^ 2 < kiselevRadHorizonGap M Q α ^ 2 := by nlinarith
    have hprod : 0 < α * (4 - 4 * M - α) := by linarith
    have hpos : 0 < 4 - 4 * M - α := (mul_pos_iff_of_pos_left hα).mp hprod
    linarith
  · intro hlt
    have hpos : 0 < 4 - 4 * M - α := by linarith
    have hprod : 0 < α * (4 - 4 * M - α) := mul_pos hα hpos
    have hsq : kiselevDustHorizonGap M Q α ^ 2 < kiselevRadHorizonGap M Q α ^ 2 := by linarith
    nlinarith

/-- Whenever `1 ≤ M` and `0 < α`, the dust horizon gap is strictly wider than the radiation
horizon gap (`Δr_rad < Δr_dust`). -/
theorem kiselevRadHorizonGap_lt_dustHorizonGap_of_one_le_mass {M Q α : ℝ}
    (hM : 1 ≤ M) (hα : 0 < α)
    (hRad : 0 ≤ M ^ 2 - (Q ^ 2 - α)) (hDust : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) :
    kiselevRadHorizonGap M Q α < kiselevDustHorizonGap M Q α := by
  have hdust_nn : 0 ≤ kiselevDustHorizonGap M Q α := by
    rw [kiselevDustHorizonGap_eq]
    exact Real.sqrt_nonneg _
  have hdiff := kiselevRadHorizonGap_sq_sub_dustHorizonGap_sq hRad hDust
  have hneg : α * (4 - 4 * M - α) < 0 := mul_neg_of_pos_of_neg hα (by linarith)
  have hsq : kiselevRadHorizonGap M Q α ^ 2 < kiselevDustHorizonGap M Q α ^ 2 := by linarith
  nlinarith

/-- Benchmark horizon-gap comparison at `(M, Q, α) = (1, 3 / 4, 1 / 2)`:
`Δr_rad = √15 / 2 < 2 = Δr_dust`. -/
theorem erratum_summary_horizon_gap_counterexample :
    kiselevRadHorizonGap 1 (3 / 4) (1 / 2) = Real.sqrt 15 / 2 ∧
      kiselevDustHorizonGap 1 (3 / 4) (1 / 2) = 2 ∧
      kiselevRadHorizonGap 1 (3 / 4) (1 / 2) < kiselevDustHorizonGap 1 (3 / 4) (1 / 2) := by
  have hrad : kiselevRadHorizonGap 1 (3 / 4) (1 / 2) = Real.sqrt 15 / 2 := by
    rw [kiselevRadHorizonGap_eq]
    have hnum : (1 : ℝ) ^ 2 - ((3 / 4 : ℝ) ^ 2 - 1 / 2) = 15 / 4 ^ 2 := by norm_num
    rw [hnum, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hdust : kiselevDustHorizonGap 1 (3 / 4) (1 / 2) = 2 := by
    rw [kiselevDustHorizonGap_eq]
    have hnum : (2 * (1 : ℝ) + 1 / 2) ^ 2 - 4 * (3 / 4 : ℝ) ^ 2 = 2 ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num)]
  refine ⟨hrad, hdust, ?_⟩
  rw [hrad, hdust]
  have hsqrt16 : Real.sqrt 15 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-! ### 5. Dual-Horizon Dust Lorentzian Spacetime Chart Instantiation -/

/-- Open exterior chart `{x ∈ efExteriorDomain | r_halt < x 1}` for the dust-dominated
charged Kiselev black hole in modified Painlevé–Gullstrand coordinates. -/
def dustKiselevExteriorChart (M Q α lam : ℝ) : Opens (Fin 4 → ℝ) :=
  ⟨efExteriorDomain ∩ {x : Fin 4 → ℝ | kiselevDustHaltRadius M Q α lam < x 1},
    isOpen_efExteriorDomain.inter (isOpen_lt continuous_const (continuous_apply 1))⟩

/-- Definitional unfolding of `dustKiselevExteriorChart`. -/
theorem dustKiselevExteriorChart_def (M Q α lam : ℝ) :
    (dustKiselevExteriorChart M Q α lam : Set (Fin 4 → ℝ)) =
      efExteriorDomain ∩ {x : Fin 4 → ℝ | kiselevDustHaltRadius M Q α lam < x 1} :=
  rfl

/-- Membership characterization for `dustKiselevExteriorChart`. -/
@[simp, grind =]
theorem mem_dustKiselevExteriorChart_iff {M Q α lam : ℝ} {x : Fin 4 → ℝ} :
    x ∈ dustKiselevExteriorChart M Q α lam ↔
      x ∈ efExteriorDomain ∧ kiselevDustHaltRadius M Q α lam < x 1 :=
  Iff.rfl

/-- Dual-horizon dust Lorentzian spacetime chart instantiation: when `0 < 2M + α`, `Q ≠ 0`,
`4 Q^2 < (2M + α)^2`, and `0 ≤ λ`, the chart `U = {x ∈ efExteriorDomain | r_halt < x 1}`
carries the smooth `IsLorentzianMetric 3` metric `kiselevPGSpacetimeMetricNeg M Q α 0 lam ...`
and contains equatorial points at `r₋`, `r₀`, and `r₊`. -/
theorem exists_dustKiselev_dualHorizon_lorentzian_chart {M Q α lam : ℝ}
    (hB : 0 < 2 * M + α) (hQ : Q ≠ 0) (hΔ : 4 * Q ^ 2 < (2 * M + α) ^ 2)
    (hlam : 0 ≤ lam) :
    ∃ (hU : (dustKiselevExteriorChart M Q α lam : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain)
      (hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) ''
          (dustKiselevExteriorChart M Q α lam : Set (Fin 4 → ℝ)),
        kiselevLapse M Q α 0 r < 1 + lam),
      IsLorentzianMetric 3
        (kiselevPGSpacetimeMetricNeg M Q α 0 lam (add_pos_of_pos_of_nonneg one_pos hlam)
          (dustKiselevExteriorChart M Q α lam) hU hv) ∧
        mkEfPt 0 (kiselevDustInnerHorizon M Q α) (Real.pi / 2) 0 ∈
          dustKiselevExteriorChart M Q α lam ∧
        mkEfPt 0 (kiselevDustExtremumRadius M Q α) (Real.pi / 2) 0 ∈
          dustKiselevExteriorChart M Q α lam ∧
        mkEfPt 0 (kiselevDustOuterHorizon M Q α) (Real.pi / 2) 0 ∈
          dustKiselevExteriorChart M Q α lam ∧
        kiselevLapse M Q α 0 (kiselevDustInnerHorizon M Q α) = 0 ∧
        kiselevLapse M Q α 0 (kiselevDustOuterHorizon M Q α) = 0 := by
  have hU : (dustKiselevExteriorChart M Q α lam : Set (Fin 4 → ℝ)) ⊆ efExteriorDomain :=
    fun _ hx ↦ hx.1
  have h1lam : 0 < 1 + lam := add_pos_of_pos_of_nonneg one_pos hlam
  have hrh_pos : 0 < kiselevDustHaltRadius M Q α lam := kiselevDustHaltRadius_pos hB hQ
  have hv : ∀ r ∈ (fun x : Fin 4 → ℝ ↦ x 1) ''
      (dustKiselevExteriorChart M Q α lam : Set (Fin 4 → ℝ)),
      kiselevLapse M Q α 0 r < 1 + lam := by
    rintro r ⟨x, hx, rfl⟩
    have hr_gt : kiselevDustHaltRadius M Q α lam < x 1 := hx.2
    have hr_pos : 0 < x 1 := lt_trans hrh_pos hr_gt
    rw [kiselevLapse_zero_eq_dustLapse, kiselevDustLapse_def]
    set B : ℝ := 2 * M + α
    have h4Q2 : 0 ≤ 4 * lam * Q ^ 2 := by positivity
    have hΔlam : 0 < B ^ 2 + 4 * lam * Q ^ 2 := by positivity
    set S : ℝ := Real.sqrt (B ^ 2 + 4 * lam * Q ^ 2)
    have hB_le_S : B ≤ S := by
      have hsq : B ^ 2 ≤ B ^ 2 + 4 * lam * Q ^ 2 := by linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hS_sq : S ^ 2 = B ^ 2 + 4 * lam * Q ^ 2 := Real.sq_sqrt hΔlam.le
    have hBS_pos : 0 < B + S := by linarith
    set u : ℝ := 1 / x 1
    set uHalt : ℝ := (B + S) / (2 * Q ^ 2)
    set uOther : ℝ := (B - S) / (2 * Q ^ 2)
    have hu_pos : 0 < u := one_div_pos.mpr hr_pos
    have hu_lt : u < uHalt := by
      have huH : uHalt = 1 / kiselevDustHaltRadius M Q α lam := by
        dsimp only [uHalt]
        rw [kiselevDustHaltRadius_def]
        change (B + S) / (2 * Q ^ 2) = 1 / (2 * Q ^ 2 / (B + S))
        field_simp [hQ, hBS_pos.ne']
      rw [show u = 1 / x 1 from rfl, huH]
      exact one_div_lt_one_div_of_lt hrh_pos hr_gt
    have huOther_nonpos : uOther ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hB_le_S) (by positivity)
    have hfactor : B / x 1 - Q ^ 2 / x 1 ^ 2 + lam =
        Q ^ 2 * (uHalt - u) * (u - uOther) := by
      dsimp [u, uHalt, uOther]
      field_simp [hQ, hr_pos.ne']
      nlinarith [hS_sq]
    have hpos_quad : 0 < Q ^ 2 * (uHalt - u) * (u - uOther) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero hQ) (sub_pos.mpr hu_lt)) (by linarith)
    linarith
  have hr_inner_pos : 0 < kiselevDustInnerHorizon M Q α :=
    kiselevDustInnerHorizon_pos hB hQ hΔ.le
  have hbracket := kiselevDustInnerHorizon_lt_extremumRadius_lt_outer (by positivity) hΔ
  have hrh_lt_inner : kiselevDustHaltRadius M Q α lam < kiselevDustInnerHorizon M Q α :=
    kiselevDustHaltRadius_lt_innerHorizon (by linarith) hB hQ hΔ.le
  have hr₀_gt_halt : kiselevDustHaltRadius M Q α lam < kiselevDustExtremumRadius M Q α :=
    lt_trans hrh_lt_inner hbracket.1
  have hr_outer_gt_halt : kiselevDustHaltRadius M Q α lam < kiselevDustOuterHorizon M Q α :=
    lt_trans hr₀_gt_halt hbracket.2
  have hr₀_pos : 0 < kiselevDustExtremumRadius M Q α := kiselevDustExtremumRadius_pos hB hQ
  have hr_outer_pos : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  refine ⟨hU, hv,
    isLorentzianMetric_kiselevPGSpacetimeMetricNeg M Q α 0 lam h1lam
      (dustKiselevExteriorChart M Q α lam) hU hv,
    ⟨mem_efExteriorDomain_equator hr_inner_pos, hrh_lt_inner⟩,
    ⟨mem_efExteriorDomain_equator hr₀_pos, hr₀_gt_halt⟩,
    ⟨mem_efExteriorDomain_equator hr_outer_pos, hr_outer_gt_halt⟩,
    ?_, ?_⟩
  · rw [kiselevLapse_zero_eq_dustLapse]
    exact kiselevDustLapse_innerHorizon (sub_nonneg.mpr hΔ.le) hr_inner_pos.ne'
  · rw [kiselevLapse_zero_eq_dustLapse]
    exact kiselevDustLapse_outerHorizon (sub_nonneg.mpr hΔ.le) hr_outer_pos.ne'

end Papers.arxiv_2510_07263

end
