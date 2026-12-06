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

import Papers.arxiv_2509_00999.DrawdownExpectation
import Papers.arxiv_2509_00999.FluctuationIdentities
import Papers.arxiv_2509_00999.ScaleHJB
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linter.Style

/-!
# Smooth-Paste Quintic Mollification and Stopped Itô–Reflection Bounds (`arXiv:2509.00999v1`)

Auxiliary smooth-paste mollification across $a^*$, Gaussian occupation-time estimates, and
uniform-grid normal-reflection telescoping bounds supporting the HJB verification inequality
(Lemma 1) and optimal expectation identity (Theorem 1) in
`Papers/arxiv_2509_00999/VerificationAndMain.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Itô Process Expectation Bounds and Quintic Smooth-Paste Mollification -/

section SmoothPasteMollification

/-- Quintic Hermite smoothstep polynomial $6 s^5 - 15 s^4 + 10 s^3$ clamped to $[0, 1]$,
matching $0$ at $s \le 0$ and $1$ at $s \ge 1$ with vanishing first and second derivatives at both
endpoints. -/
@[nolint defsWithUnderscore]
def smoothStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3 else 1

private def smoothStepDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 30 * s ^ 2 * (s - 1) ^ 2 else 0

private def smoothStepSecondDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 60 * s * (s - 1) * (2 * s - 1) else 0

private lemma hasDerivAt_smoothStepDeriv (s : ℝ) :
    HasDerivAt smoothStepDeriv (smoothStepSecondDeriv s) s := by
  let p1 : ℝ → ℝ := fun u ↦ 30 * u ^ 2 * (u - 1) ^ 2
  let p2 : ℝ → ℝ := fun u ↦ 60 * u * (u - 1) * (2 * u - 1)
  have hp1_deriv : ∀ u : ℝ, HasDerivAt p1 (p2 u) u := fun u ↦ by
    have hd := (((hasDerivAt_pow 2 u).const_mul 30).mul (((hasDerivAt_id' u).sub_const 1).pow 2))
    have hval : 30 * (↑(2 : ℕ) * u ^ (2 - 1)) * (u - 1) ^ 2 +
        30 * u ^ 2 * (↑(2 : ℕ) * (u - 1) ^ (2 - 1) * 1) = p2 u := by
      dsimp only [p2]; norm_num; ring
    exact hval ▸ hd
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have h0 : smoothStepSecondDeriv s = 0 := by simp [smoothStepSecondDeriv, hs0.le]
    rw [h0]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with u hu
    simp [smoothStepDeriv, hu.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hp2_0 : smoothStepSecondDeriv 0 = 0 := by simp [smoothStepSecondDeriv]
    rw [hp2_0]
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 30 * t * (t - 1) ^ 2
    have hg_cont : Continuous g :=
      Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const (by simp)
    have h0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      have hg0 : g 0 = 0 := by simp [g]
      simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothStepDeriv t - smoothStepDeriv 0))
        (𝓝[≠] 0) (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioo_mem_nhds neg_one_lt_zero zero_lt_one))] with t ⟨ht0, ht1⟩
      simp only [smul_eq_mul, smoothStepDeriv, le_refl, ↓reduceIte, sub_zero, g]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · simp [hlt.le]
      · exact absurd rfl ht0
      · rw [ite_eq_right hgt.not_ge, ite_eq_right hgt.not_ge, ite_eq_left ht1.2]
        have ht_ne : t ≠ 0 := hgt.ne'
        field_simp [ht_ne]
    simpa [slope_def_field] using hlim
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have h0 : smoothStepSecondDeriv s = p2 s := by
        dsimp only [smoothStepSecondDeriv, p2]
        rw [ite_eq_right hs0.not_ge, ite_eq_left hs1]
      rw [h0]
      refine (hp1_deriv s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu
      dsimp only [smoothStepDeriv, p1]
      rw [ite_eq_right hu.1.not_ge, ite_eq_left hu.2]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hp2_1 : smoothStepSecondDeriv 1 = 0 := by simp [smoothStepSecondDeriv]
      rw [hp2_1]
      let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 30 * (1 + t) ^ 2 * t else 0
      have hg_cont : Continuous g :=
        Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (by simp)
      have h0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
        have hg0 : g 0 = 0 := by simp [g]
        simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothStepDeriv (1 + t) - smoothStepDeriv 1))
          (𝓝[≠] 0) (𝓝 0) := by
        refine h0.congr' ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioo_mem_nhds neg_one_lt_zero zero_lt_one))] with t ⟨ht0, ht1⟩
        simp only [smul_eq_mul, smoothStepDeriv, not_le_of_gt zero_lt_one, lt_irrefl, ↓reduceIte,
          sub_zero, g]
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · have h1 : ¬ 1 + t ≤ 0 := by linarith [ht1.1]
          have h2 : 1 + t < 1 := by linarith
          rw [ite_eq_left hlt.le, ite_eq_right h1, ite_eq_left h2]
          have ht_ne : t ≠ 0 := hlt.ne
          field_simp [ht_ne]; ring
        · exact absurd rfl ht0
        · have h1 : ¬ 1 + t ≤ 0 := by linarith
          have h2 : ¬ 1 + t < 1 := by linarith
          rw [ite_eq_right hgt.not_ge, ite_eq_right h1, ite_eq_right h2, mul_zero]
      simpa [slope_def_field] using hlim
    · have h0 : smoothStepSecondDeriv s = 0 := by
        dsimp only [smoothStepSecondDeriv]
        rw [ite_eq_right (zero_lt_one.trans hs1).not_ge, ite_eq_right hs1.not_gt]
      rw [h0]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with u hu
      dsimp only [smoothStepDeriv]
      rw [ite_eq_right (zero_lt_one.trans hu).not_ge, ite_eq_right hu.not_gt]

private lemma hasDerivAt_smoothStep (s : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv s) s := by
  let p0 : ℝ → ℝ := fun u ↦ 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3
  let p1 : ℝ → ℝ := fun u ↦ 30 * u ^ 2 * (u - 1) ^ 2
  have hp0_deriv : ∀ u : ℝ, HasDerivAt p0 (p1 u) u := fun u ↦ by
    have hd := (((hasDerivAt_pow 5 u).const_mul 6).sub ((hasDerivAt_pow 4 u).const_mul 15)).add
      ((hasDerivAt_pow 3 u).const_mul 10)
    have hval : 6 * (↑(5 : ℕ) * u ^ (5 - 1)) - 15 * (↑(4 : ℕ) * u ^ (4 - 1)) +
        10 * (↑(3 : ℕ) * u ^ (3 - 1)) = p1 u := by
      dsimp only [p1]; norm_num; ring
    exact hval ▸ hd
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have h0 : smoothStepDeriv s = 0 := by simp [smoothStepDeriv, hs0.le]
    rw [h0]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with u hu
    simp [smoothStep, hu.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hp1_0 : smoothStepDeriv 0 = 0 := by simp [smoothStepDeriv]
    rw [hp1_0]
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 6 * t ^ 4 - 15 * t ^ 3 + 10 * t ^ 2
    have hg_cont : Continuous g :=
      Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const (by simp)
    have h0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      have hg0 : g 0 = 0 := by simp [g]
      simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothStep t - smoothStep 0))
        (𝓝[≠] 0) (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioo_mem_nhds neg_one_lt_zero zero_lt_one))] with t ⟨ht0, ht1⟩
      simp only [smul_eq_mul, smoothStep, le_refl, ↓reduceIte, sub_zero, g]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · simp [hlt.le]
      · exact absurd rfl ht0
      · rw [ite_eq_right hgt.not_ge, ite_eq_right hgt.not_ge, ite_eq_left ht1.2]
        have ht_ne : t ≠ 0 := hgt.ne'
        field_simp [ht_ne]
    simpa [slope_def_field] using hlim
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have h0 : smoothStepDeriv s = p1 s := by
        dsimp only [smoothStepDeriv, p1]
        rw [ite_eq_right hs0.not_ge, ite_eq_left hs1]
      rw [h0]
      refine (hp0_deriv s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu
      dsimp only [smoothStep, p0]
      rw [ite_eq_right hu.1.not_ge, ite_eq_left hu.2]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hp1_1 : smoothStepDeriv 1 = 0 := by simp [smoothStepDeriv]
      rw [hp1_1]
      let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 6 * t ^ 4 + 15 * t ^ 3 + 10 * t ^ 2 else 0
      have hg_cont : Continuous g :=
        Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (by simp)
      have h0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
        have hg0 : g 0 = 0 := by simp [g]
        simpa [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothStep (1 + t) - smoothStep 1))
          (𝓝[≠] 0) (𝓝 0) := by
        refine h0.congr' ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioo_mem_nhds neg_one_lt_zero zero_lt_one))] with t ⟨ht0, ht1⟩
        simp only [smul_eq_mul, smoothStep, not_le_of_gt zero_lt_one, lt_irrefl, ↓reduceIte, g]
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · have h1 : ¬ 1 + t ≤ 0 := by linarith [ht1.1]
          have h2 : 1 + t < 1 := by linarith
          rw [ite_eq_left hlt.le, ite_eq_right h1, ite_eq_left h2]
          have ht_ne : t ≠ 0 := hlt.ne
          field_simp [ht_ne]; ring
        · exact absurd rfl ht0
        · have h1 : ¬ 1 + t ≤ 0 := by linarith
          have h2 : ¬ 1 + t < 1 := by linarith
          rw [ite_eq_right hgt.not_ge, ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]
      exact hlim
    · have h0 : smoothStepDeriv s = 0 := by
        dsimp only [smoothStepDeriv]
        rw [ite_eq_right (zero_lt_one.trans hs1).not_ge, ite_eq_right (not_lt.mpr hs1.le)]
      rw [h0]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with u hu
      simp only [smoothStep, (zero_lt_one.trans hu).not_ge, not_lt.mpr hu.le, ↓reduceIte]

private lemma continuous_smoothStepSecondDeriv : Continuous smoothStepSecondDeriv := by
  have hpoly : Continuous (fun s : ℝ ↦ 60 * s * (s - 1) * (2 * s - 1)) := by fun_prop
  have hinner : Continuous (fun s : ℝ ↦ if s < 1 then 60 * s * (s - 1) * (2 * s - 1) else 0) :=
    hpoly.if (fun s hs ↦ by
      have hs1 : s = 1 := frontier_lt_subset_eq continuous_id continuous_const hs
      simp [hs1]) continuous_const
  exact continuous_const.if
    (fun s hs ↦ by
      have hs0 : s = 0 := frontier_le_subset_eq continuous_id continuous_const hs
      simp [hs0])
    hinner

private lemma contDiff_two_smoothStep : ContDiff ℝ 2 smoothStep := by
  have hd1 : deriv smoothStep = smoothStepDeriv := funext fun s ↦ (hasDerivAt_smoothStep s).deriv
  have hd2 : deriv smoothStepDeriv = smoothStepSecondDeriv :=
    funext fun s ↦ (hasDerivAt_smoothStepDeriv s).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothStep s).differentiableAt, ?_⟩
  rw [hd1, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun h ↦ absurd h (by simp), fun s ↦ (hasDerivAt_smoothStepDeriv s).differentiableAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [hd2, show ((0 : ℕ) : WithTop ℕ∞) = 0 by rfl, contDiff_zero]
  exact continuous_smoothStepSecondDeriv

/-- Symmetric quintic Hermite cutoff transition on $[-1, 1]$ defined by
$\mathrm{blendStep}(u) = \mathrm{smoothStep}((u + 1) / 2)$. -/
@[nolint defsWithUnderscore]
def blendStep (u : ℝ) : ℝ :=
  smoothStep ((u + 1) / 2)

lemma blendStep_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : blendStep u = 0 := by
  simp [blendStep, smoothStep, show (u + 1) / 2 ≤ 0 by linarith]

lemma blendStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : blendStep u = 1 := by
  have h1 : ¬ (u + 1) / 2 ≤ 0 := by linarith
  have h2 : ¬ (u + 1) / 2 < 1 := by linarith
  simp [blendStep, smoothStep, h1, h2]

lemma contDiff_two_blendStep : ContDiff ℝ 2 blendStep :=
  contDiff_two_smoothStep.comp ((contDiff_id.add contDiff_const).div_const 2)

private lemma blendStep_bounds (u : ℝ) :
    0 ≤ blendStep u ∧ blendStep u ≤ 1 ∧
    |deriv blendStep u| ≤ 2 ∧ |deriv (deriv blendStep) u| ≤ 15 := by
  have hd_blend : deriv blendStep = fun x ↦ smoothStepDeriv ((x + 1) / 2) * (1 / 2) := by
    ext x
    have ha : HasDerivAt (fun t ↦ (t + 1) / 2) (1 / 2) x :=
      ((hasDerivAt_id x).add_const 1).div_const 2
    exact ((hasDerivAt_smoothStep ((x + 1) / 2)).comp x ha).deriv
  have hdd_blend : deriv (deriv blendStep) =
      fun x ↦ smoothStepSecondDeriv ((x + 1) / 2) * (1 / 4) := by
    ext x
    rw [hd_blend]
    have ha : HasDerivAt (fun t ↦ (t + 1) / 2) (1 / 2) x :=
      ((hasDerivAt_id x).add_const 1).div_const 2
    have hcomp := (((hasDerivAt_smoothStepDeriv ((x + 1) / 2)).comp x ha).mul_const (1 / 2))
    have hval : smoothStepSecondDeriv ((x + 1) / 2) * (1 / 2) * (1 / 2) =
        smoothStepSecondDeriv ((x + 1) / 2) * (1 / 4) := by ring
    exact hval ▸ hcomp.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [blendStep, smoothStep]
    split_ifs with h1 h2
    · exact le_rfl
    · have hs0 : 0 < (u + 1) / 2 := lt_of_not_ge h1
      have hs1 : (u + 1) / 2 < 1 := h2
      nlinarith [sq_nonneg ((u + 1) / 2), sq_nonneg (((u + 1) / 2) - 1),
        pow_nonneg hs0.le 3]
    · exact zero_le_one
  · dsimp only [blendStep, smoothStep]
    split_ifs with h1 h2
    · exact zero_le_one
    · have hs0 : 0 < (u + 1) / 2 := lt_of_not_ge h1
      have hs1 : (u + 1) / 2 < 1 := h2
      have hid : 1 - (6 * ((u + 1) / 2) ^ 5 - 15 * ((u + 1) / 2) ^ 4 + 10 * ((u + 1) / 2) ^ 3) =
          (1 - (u + 1) / 2) ^ 3 * (6 * ((u + 1) / 2) ^ 2 + 3 * ((u + 1) / 2) + 1) := by ring
      have hpos : 0 ≤ (1 - (u + 1) / 2) ^ 3 *
          (6 * ((u + 1) / 2) ^ 2 + 3 * ((u + 1) / 2) + 1) := by
        refine mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith [sq_nonneg ((u + 1) / 2)])
      linarith
    · exact le_rfl
  · rw [hd_blend]; dsimp only [smoothStepDeriv]
    split_ifs with h1 h2
    · norm_num
    · have hs0 : 0 ≤ (u + 1) / 2 := le_of_not_ge h1
      have hs1 : (u + 1) / 2 ≤ 1 := h2.le
      have hhalf : ((u + 1) / 2) * (1 - (u + 1) / 2) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((u + 1) / 2 - 1 / 2)]
      have hprod : 0 ≤ 30 * ((u + 1) / 2) ^ 2 * ((u + 1) / 2 - 1) ^ 2 * (1 / 2) := by positivity
      rw [abs_of_nonneg hprod]
      have hrew : 30 * ((u + 1) / 2) ^ 2 * ((u + 1) / 2 - 1) ^ 2 * (1 / 2) =
          15 * (((u + 1) / 2) * (1 - (u + 1) / 2)) ^ 2 := by ring
      rw [hrew]
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    · norm_num
  · rw [hdd_blend]; dsimp only [smoothStepSecondDeriv]
    split_ifs with h1 h2
    · norm_num
    · have hs0 : 0 ≤ (u + 1) / 2 := le_of_not_ge h1
      have hs1 : (u + 1) / 2 ≤ 1 := h2.le
      have h1' : |(u + 1) / 2| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
      have h2' : |(u + 1) / 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h3' : |2 * ((u + 1) / 2) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |60 * ((u + 1) / 2) * ((u + 1) / 2 - 1) * (2 * ((u + 1) / 2) - 1) * (1 / 4)|
          = 15 * |(u + 1) / 2| * |(u + 1) / 2 - 1| * |2 * ((u + 1) / 2) - 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 60),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            ring
        _ ≤ 15 * 1 * 1 * 1 := by gcongr
        _ = 15 := by norm_num
    · norm_num

/-- Immediate exercise branch $K - e^y$ to the left of the optimal stopping barrier $a^*$. -/
@[nolint defsWithUnderscore]
def smoothPasteLeft (K y : ℝ) : ℝ :=
  K - Real.exp y

/-- Definitional expansion of `smoothPasteLeft`. -/
lemma smoothPasteLeft_def (K y : ℝ) : smoothPasteLeft K y = K - Real.exp y := by rfl

/-- Scale-function continuation branch to the right of the optimal stopping barrier $a^*$
for $\overline{x} \le a^* + c$. -/
@[nolint defsWithUnderscore]
def smoothPasteRight (r σ K c y : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  (K - Real.exp a) * scaleZ r σ (y - a) - (σ ^ 2 / 2) * Real.exp a * scaleW r σ (y - a)

/-- Definitional expansion of `smoothPasteRight`. -/
lemma smoothPasteRight_def (r σ K c y : ℝ) :
    smoothPasteRight r σ K c y =
      let a := optimalBarrier r σ K c
      (K - Real.exp a) * scaleZ r σ (y - a) - (σ ^ 2 / 2) * Real.exp a * scaleW r σ (y - a) := by
  rfl

/-- Global piecewise candidate value function extended across $y \le a^*$ and
$\overline{x} \le a^* + c$ for the smooth-paste mollification argument (Lemma 1). -/
@[nolint defsWithUnderscore]
def smoothPasteGlobal (r σ K c y m : ℝ) : ℝ :=
  if m ≤ optimalBarrier r σ K c + c then
    if y ≤ optimalBarrier r σ K c then smoothPasteLeft K y
    else smoothPasteRight r σ K c y
  else
    valueCase2 r σ K c y m

/-- Definitional expansion of `smoothPasteGlobal`. -/
lemma smoothPasteGlobal_def (r σ K c y m : ℝ) :
    smoothPasteGlobal r σ K c y m =
      if m ≤ optimalBarrier r σ K c + c then
        if y ≤ optimalBarrier r σ K c then smoothPasteLeft K y
        else smoothPasteRight r σ K c y
      else
        valueCase2 r σ K c y m := by
  rfl

/-- $C^2$ quintic Hermite smooth-paste mollification $\Psi_\varepsilon(y, m)$ smoothing the
second-derivative jump of `smoothPasteGlobal` across $y = a^*$ on
$(a^* - \varepsilon, a^* + \varepsilon)$. -/
@[nolint defsWithUnderscore]
def smoothPasteMoll (r σ K c ε y m : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  let hL := smoothPasteLeft K y
  let hR := smoothPasteRight r σ K c y
  let gε := hL + blendStep ((y - a) / ε) * (hR - hL)
  if m ≤ a + c then gε else valueCase2 r σ K c y m + (gε - hR)

/-- Definitional expansion of `smoothPasteMoll`. -/
lemma smoothPasteMoll_def (r σ K c ε y m : ℝ) :
    smoothPasteMoll r σ K c ε y m =
      let a := optimalBarrier r σ K c
      let hL := smoothPasteLeft K y
      let hR := smoothPasteRight r σ K c y
      let gε := hL + blendStep ((y - a) / ε) * (hR - hL)
      if m ≤ a + c then gε else valueCase2 r σ K c y m + (gε - hR) := by
  rfl

private lemma smoothPaste_diff_taylor_bounds {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ y ∈ Icc (optimalBarrier r σ K c - 1) (optimalBarrier r σ K c + 1),
      |smoothPasteRight r σ K c y - smoothPasteLeft K y| ≤ M₂ * (y - optimalBarrier r σ K c) ^ 2 ∧
      |deriv (fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u) y| ≤
        M₂ * |y - optimalBarrier r σ K c| ∧
      |deriv (deriv (fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u)) y| ≤ M₂ := by
  let a : ℝ := optimalBarrier r σ K c
  let d : ℝ → ℝ := fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u
  let d₁ : ℝ → ℝ := fun u ↦
    ((K - Real.exp a) * (r * scaleW r σ (u - a)) -
      (σ ^ 2 / 2) * Real.exp a * scaleWDeriv r σ (u - a)) - (-Real.exp u)
  let d₂ : ℝ → ℝ := fun u ↦
    ((K - Real.exp a) * (r * scaleWDeriv r σ (u - a)) -
      (σ ^ 2 / 2) * Real.exp a * scaleWSecondDeriv r σ (u - a)) - (-Real.exp u)
  have hd_deriv : ∀ u : ℝ, HasDerivAt d (d₁ u) u := fun u ↦ by
    have hs : HasDerivAt (fun t ↦ t - a) 1 u := (hasDerivAt_id u).sub_const a
    have hR := (((hasDerivAt_scaleZ hr hσ (u - a)).comp u hs).const_mul (K - Real.exp a)).sub
      (((hasDerivAt_scaleW r σ (u - a)).comp u hs).const_mul ((σ ^ 2 / 2) * Real.exp a))
    have hL : HasDerivAt (smoothPasteLeft K) (0 - Real.exp u) u :=
      (hasDerivAt_const u K).sub (Real.hasDerivAt_exp u)
    have hval : ((K - Real.exp a) * (r * scaleW r σ (u - a) * 1) -
        (σ ^ 2 / 2) * Real.exp a * (scaleWDeriv r σ (u - a) * 1)) - (0 - Real.exp u) = d₁ u := by
      dsimp only [d₁]; ring
    exact hval ▸ (hR.sub hL)
  have hd1_deriv : ∀ u : ℝ, HasDerivAt d₁ (d₂ u) u := fun u ↦ by
    have hs : HasDerivAt (fun t ↦ t - a) 1 u := (hasDerivAt_id u).sub_const a
    have hR := ((((hasDerivAt_scaleW r σ (u - a)).comp u hs).const_mul r).const_mul
        (K - Real.exp a)).sub
      (((hasDerivAt_scaleWDeriv r σ (u - a)).comp u hs).const_mul ((σ ^ 2 / 2) * Real.exp a))
    have hL : HasDerivAt (fun t : ℝ ↦ -Real.exp t) (-Real.exp u) u := (Real.hasDerivAt_exp u).neg
    have hval : ((K - Real.exp a) * (r * (scaleWDeriv r σ (u - a) * 1)) -
        (σ ^ 2 / 2) * Real.exp a * (scaleWSecondDeriv r σ (u - a) * 1)) - (-Real.exp u) = d₂ u := by
      dsimp only [d₂]; ring
    exact hval ▸ (hR.sub hL)
  have hd_0 : d a = 0 := by
    dsimp only [d, smoothPasteRight, smoothPasteLeft, a]
    rw [sub_self, scaleZ_zero hr hσ, scaleW_zero]; ring
  have hd1_0 : d₁ a = 0 := by
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    dsimp only [d₁, a]
    rw [sub_self, scaleW_zero, scaleWDeriv_zero hr hσ]
    field_simp [hσ2]; ring
  have hd2_cont : Continuous d₂ := by
    dsimp only [d₂]
    have hWd : Continuous (scaleWDeriv r σ) := by
      simp_rw [funext (scaleWDeriv_def r σ)]
      exact continuous_const.mul (Real.continuous_exp.sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    have hWdd : Continuous (scaleWSecondDeriv r σ) := by
      simp_rw [funext (scaleWSecondDeriv_def r σ)]
      exact continuous_const.mul (Real.continuous_exp.sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    exact ((continuous_const.mul (continuous_const.mul
      (hWd.comp (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul (hWdd.comp (continuous_id.sub continuous_const)))).sub
      Real.continuous_exp.neg
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Icc (a - 1) (a + 1)))
  let M₂ : ℝ := max C2 0 + 1
  have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; positivity
  refine ⟨M₂, hM₂_pos.le, fun y hy ↦ ?_⟩
  have ha_mem : a ∈ Icc (a - 1) (a + 1) := ⟨by linarith, by linarith⟩
  have hd2_le : ∀ u ∈ Icc (a - 1) (a + 1), |d₂ u| ≤ M₂ := fun u hu ↦ by
    have h := hC2 u hu; rw [Real.norm_eq_abs] at h
    dsimp only [M₂]; linarith [le_max_left C2 0]
  have hd1_le : ∀ u ∈ Icc (a - 1) (a + 1), |d₁ u| ≤ M₂ * |u - a| := fun u hu ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := d₁) (f' := d₂) (s := Icc (a - 1) (a + 1)) (C := M₂)
      (fun w _ ↦ (hd1_deriv w).hasDerivWithinAt)
      (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hd2_le w hw)
      (convex_Icc _ _) ha_mem hu
    simpa only [Real.norm_eq_abs, hd1_0, sub_zero] using hmvt
  have hd_le : |d y| ≤ M₂ * (y - a) ^ 2 := by
    have huicc_sub : uIcc a y ⊆ Icc (a - 1) (a + 1) :=
      uIcc_subset_Icc ha_mem hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := d) (f' := d₁) (s := uIcc a y) (C := M₂ * |y - a|)
      (fun w _ ↦ (hd_deriv w).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        have hwa : |w - a| ≤ |y - a| := by
          rw [mem_uIcc] at hw
          rw [abs_le]
          rcases hw with ⟨haw, hwy⟩ | ⟨hyw, hwa'⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr (haw.trans hwy))]; constructor <;> linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr (hyw.trans hwa'))]; constructor <;> linarith
        exact (hd1_le w (huicc_sub hw)).trans (mul_le_mul_of_nonneg_left hwa hM₂_pos.le))
      (convex_uIcc a y) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hd_0, sub_zero] at hmvt
    calc |d y| ≤ M₂ * |y - a| * |y - a| := hmvt
      _ = M₂ * (y - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hd_eq1 : deriv d = d₁ := funext fun u ↦ (hd_deriv u).deriv
  have hd_eq2 : deriv (deriv d) y = d₂ y := by rw [hd_eq1]; exact (hd1_deriv y).deriv
  refine ⟨hd_le, ?_, ?_⟩
  · rw [hd_eq1]; exact hd1_le y hy
  · rw [hd_eq2]; exact hd2_le y hy

private lemma lipschitz_deriv_valueCase2_xbar {r σ K c a₀ b₀ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
      |deriv (fun m' ↦ valueCase2 r σ K c y m') m| ≤ L₁ * |y - m| := by
  let f2 : ℝ × ℝ → ℝ := fun p ↦ valueCase2 r σ K c p.1 p.2
  have hf2 : ContDiff ℝ 2 f2 := contDiff_two_valueCase2 r σ K c
  let dfm : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f2 p (0, 1)
  have hdfm_cd : ContDiff ℝ 1 dfm :=
    (hf2.fderiv_right le_rfl).clm_apply contDiff_const
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdfm_cd.continuous_fderiv one_ne_zero).continuousOn (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
  let L₁ : ℝ := max M1 0 + 1
  refine ⟨L₁, by positivity, fun y hy m hm ↦ ?_⟩
  have hderiv_eq : ∀ y' : ℝ,
      deriv (fun m' ↦ valueCase2 r σ K c y' m') m = dfm (y', m) := fun y' ↦ by
    have hc1 : DifferentiableAt ℝ f2 (y', m) :=
      (hf2.differentiable (OfNat.ofNat_ne_zero 2)).differentiableAt
    have ha : HasDerivAt (fun w : ℝ ↦ (y', w)) ((0 : ℝ), (1 : ℝ)) m :=
      (hasDerivAt_const m y').prodMk (hasDerivAt_id m)
    exact (hc1.hasFDerivAt.comp_hasDerivAt m ha).deriv
  have hdiag0 : dfm (m, m) = 0 := by
    rw [← hderiv_eq m]
    exact (hasDerivAt_valueCase2_xbar_diag hr hσ hc K m).deriv
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := dfm) (f' := fderiv ℝ dfm) (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀) (C := L₁)
    (x := (m, m)) (y := (y, m))
    (fun p _ ↦ (hdfm_cd.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp ↦ (hM1 p hp).trans (by change M1 ≤ max M1 0 + 1; linarith [le_max_left M1 0]))
    ((convex_Icc a₀ b₀).prod (convex_Icc a₀ b₀)) ⟨hm, hm⟩ ⟨hy, hm⟩
  rw [hderiv_eq y]
  rw [hdiag0, sub_zero, Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    sub_self, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)] at hmvt
  exact hmvt

private lemma exists_bound_deriv_valueCase2_y (r σ K c a₀ b₀ : ℝ) :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
        |deriv (fun u ↦ valueCase2 r σ K c u m) y| ≤ B1 ∧
        |deriv (deriv (fun u ↦ valueCase2 r σ K c u m)) y| ≤ B2 := by
  have hf2 := contDiff_two_valueCase2 r σ K c
  obtain ⟨CV2_1, hCV2_1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hf2.of_le one_le_two).continuous_fderiv one_ne_zero).continuousOn
    (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
  obtain ⟨CV2_2, hCV2_2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hf2.fderiv_right le_rfl).continuous_fderiv one_ne_zero).continuousOn
    (s := Icc a₀ b₀ ×ˢ Icc a₀ b₀)
  refine ⟨max CV2_1 0, max CV2_2 0, le_max_right _ _, le_max_right _ _, fun y hy m hm ↦ ?_⟩
  have hv2_fderiv : ∀ u : ℝ, deriv (fun w ↦ valueCase2 r σ K c w m) u =
      fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) (u, m) (1, 0) := fun u ↦ by
    have hc1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) (u, m) :=
      (hf2.differentiable (OfNat.ofNat_ne_zero 2)).differentiableAt
    have ha : HasDerivAt (fun w : ℝ ↦ (w, m)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u m)
    exact (hc1.hasFDerivAt.comp_hasDerivAt u ha).deriv
  have hnorm1 : |fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) (y, m) (1, 0)| ≤
      ‖fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) (y, m)‖ := by
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2) (y, m)).le_opNorm (1, 0)
  have hv2_fderiv2 : deriv (deriv (fun w ↦ valueCase2 r σ K c w m)) y =
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m) (1, 0) (1, 0) := by
    rw [funext hv2_fderiv]
    have hc2 : DifferentiableAt ℝ
        (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m) :=
      ((hf2.fderiv_right le_rfl).differentiable one_ne_zero).differentiableAt
    have ha : HasDerivAt (fun w : ℝ ↦ (w, m)) ((1 : ℝ), (0 : ℝ)) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y m)
    have hcomp := (hc2.hasFDerivAt.comp_hasDerivAt y ha).clm_apply
      (hasDerivAt_const y ((1 : ℝ), (0 : ℝ)))
    simpa using hcomp.deriv
  have hnorm2 : |fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2))
      (y, m) (1, 0) (1, 0)| ≤
      ‖fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m)‖ := by
    calc |fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m) (1, 0) (1, 0)|
        ≤ ‖fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m) (1, 0)‖ *
            ‖((1 : ℝ), (0 : ℝ))‖ :=
          (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2))
            (y, m) (1, 0)).le_opNorm _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m)‖ *
            ‖((1 : ℝ), (0 : ℝ))‖ * ‖((1 : ℝ), (0 : ℝ))‖ := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2))
            (y, m)).le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ valueCase2 r σ K c p.1 p.2)) (y, m)‖ := by
          simp [Prod.norm_def]
  rw [hv2_fderiv y, hv2_fderiv2]
  exact ⟨(hnorm1.trans (hCV2_1 (y, m) ⟨hy, hm⟩)).trans (le_max_left _ _),
    (hnorm2.trans (hCV2_2 (y, m) ⟨hy, hm⟩)).trans (le_max_left _ _)⟩

private lemma smoothPasteLeftRight_moll_bounds {r σ K c M₂ ε : ℝ}
    (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ y ∈ Icc (optimalBarrier r σ K c - 1) (optimalBarrier r σ K c + 1),
      |smoothPasteRight r σ K c y - smoothPasteLeft K y| ≤ M₂ * (y - optimalBarrier r σ K c) ^ 2 ∧
      |deriv (fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u) y| ≤
        M₂ * |y - optimalBarrier r σ K c| ∧
      |deriv (deriv (fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u)) y| ≤ M₂)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let a : ℝ := optimalBarrier r σ K c
    let gε : ℝ → ℝ := fun u ↦ smoothPasteLeft K u +
      blendStep ((u - a) / ε) * (smoothPasteRight r σ K c u - smoothPasteLeft K u)
    ContDiff ℝ 2 gε ∧
    ∀ y : ℝ,
      (|y - a| ≤ ε → |gε y - smoothPasteLeft K y| ≤ M₂ ∧
        |deriv (fun u ↦ gε u - smoothPasteLeft K u) y| ≤ 5 * M₂ ∧
        |deriv (deriv (fun u ↦ gε u - smoothPasteLeft K u)) y| ≤ 40 * M₂) ∧
      (y ≤ a - ε → gε y = smoothPasteLeft K y ∧ deriv gε y = deriv (smoothPasteLeft K) y ∧
        deriv (deriv gε) y = deriv (deriv (smoothPasteLeft K)) y) ∧
      (a + ε ≤ y → gε y = smoothPasteRight r σ K c y ∧
        deriv gε y = deriv (smoothPasteRight r σ K c) y ∧
        deriv (deriv gε) y = deriv (deriv (smoothPasteRight r σ K c)) y) := by
  intro a gε
  let d : ℝ → ℝ := fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u
  let hL_fn : ℝ → ℝ := smoothPasteLeft K
  let hR_fn : ℝ → ℝ := smoothPasteRight r σ K c
  have hhL_cd : ContDiff ℝ 2 hL_fn := contDiff_const.sub Real.contDiff_exp
  have hhR_cd : ContDiff ℝ 2 hR_fn := by
    have hs : ContDiff ℝ 2 (fun u : ℝ ↦ u - a) := contDiff_id.sub contDiff_const
    have hZ : ContDiff ℝ 2 (fun u : ℝ ↦ scaleZ r σ (u - a)) := by
      simp_rw [scaleZ_def]
      exact ((contDiff_const.mul hs).exp.sub (contDiff_const.mul hs.exp)).div_const _
    have hW : ContDiff ℝ 2 (fun u : ℝ ↦ scaleW r σ (u - a)) := by
      simp_rw [scaleW_def]
      exact contDiff_const.mul (hs.exp.sub (contDiff_const.mul hs).exp)
    exact (contDiff_const.mul hZ).sub (contDiff_const.mul hW)
  have hblend_cd : ContDiff ℝ 2 blendStep := contDiff_two_blendStep
  let θε : ℝ → ℝ := fun u ↦ blendStep ((u - a) / ε)
  have hθε_cd : ContDiff ℝ 2 θε :=
    hblend_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hgε_cd : ContDiff ℝ 2 gε := hhL_cd.add (hθε_cd.mul (hhR_cd.sub hhL_cd))
  refine ⟨hgε_cd, fun y ↦ ?_⟩
  have hθ_derivs : ∀ u : ℝ,
      deriv θε u = deriv blendStep ((u - a) / ε) * (1 / ε) ∧
      deriv (deriv θε) u = deriv (deriv blendStep) ((u - a) / ε) * (1 / ε ^ 2) := fun u ↦ by
    have ha : HasDerivAt (fun w ↦ (w - a) / ε) (1 / ε) u :=
      ((hasDerivAt_id u).sub_const a).div_const ε
    have hd1 : ∀ w : ℝ, HasDerivAt θε (deriv blendStep ((w - a) / ε) * (1 / ε)) w := fun w ↦
      (((hblend_cd.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt.comp w
        (((hasDerivAt_id w).sub_const a).div_const ε))
    have hd1_eq : deriv θε = fun w ↦ deriv blendStep ((w - a) / ε) * (1 / ε) :=
      funext fun w ↦ (hd1 w).deriv
    refine ⟨hd1_eq ▸ rfl, ?_⟩
    rw [hd1_eq]
    have hd2 := (((hblend_cd.deriv' (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
      ha).mul_const (1 / ε)
    have hval : deriv (deriv blendStep) ((u - a) / ε) * (1 / ε) * (1 / ε) =
        deriv (deriv blendStep) ((u - a) / ε) * (1 / ε ^ 2) := by ring
    exact hval ▸ hd2.deriv
  have hdiff_eq : (fun u ↦ gε u - hL_fn u) = fun u ↦ θε u * d u := by
    ext u; dsimp only [gε, θε, hL_fn, hR_fn, d]; ring
  have hd_cd : ContDiff ℝ 2 d := hhR_cd.sub hhL_cd
  have hd1_fn : ∀ u : ℝ, HasDerivAt (fun w ↦ θε w * d w)
      (deriv θε u * d u + θε u * deriv d u) u := fun u ↦
    (((hθε_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt).mul
      (((hd_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt)
  have hd1_eq : deriv (fun w ↦ θε w * d w) = fun u ↦ deriv θε u * d u + θε u * deriv d u :=
    funext fun u ↦ (hd1_fn u).deriv
  have hd2_fn : HasDerivAt (fun u ↦ deriv θε u * d u + θε u * deriv d u)
      (deriv (deriv θε) y * d y + 2 * deriv θε y * deriv d y +
        θε y * deriv (deriv d) y) y := by
    have h1 := (((hθε_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).mul
      (((hd_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt)
    have h2 := (((hθε_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt).mul
      (((hd_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt)
    have hval : (deriv (deriv θε) y * d y + deriv θε y * deriv d y) +
        (deriv θε y * deriv d y + θε y * deriv (deriv d) y) =
        deriv (deriv θε) y * d y + 2 * deriv θε y * deriv d y +
          θε y * deriv (deriv d) y := by ring
    exact hval ▸ (h1.add h2)
  have hsub1 : deriv gε - deriv hL_fn = deriv (fun u ↦ gε u - hL_fn u) :=
    funext fun u ↦ (deriv_sub ((hgε_cd.of_le one_le_two).differentiable one_ne_zero u)
      ((hhL_cd.of_le one_le_two).differentiable one_ne_zero u)).symm
  have hwin_bds : |y - a| ≤ ε → |gε y - hL_fn y| ≤ M₂ ∧
      |deriv (fun u ↦ gε u - hL_fn u) y| ≤ 5 * M₂ ∧
      |deriv (deriv (fun u ↦ gε u - hL_fn u)) y| ≤ 40 * M₂ := by
    intro hwin
    have hy_mem : y ∈ Icc (a - 1) (a + 1) := by
      rw [abs_le] at hwin; constructor <;> linarith
    obtain ⟨hdt0, hdt1, hdt2⟩ := hM₂ y hy_mem
    obtain ⟨hb0, hb1, hb_d1, hb_d2⟩ := blendStep_bounds ((y - a) / ε)
    have hθ_bd : |θε y| ≤ 1 := by
      dsimp only [θε]; rw [abs_of_nonneg hb0]; exact hb1
    have hθd1_bd : |deriv θε y| ≤ 2 / ε := by
      rw [(hθ_derivs y).1, abs_mul, abs_of_pos (one_div_pos.mpr hε_pos)]
      calc |deriv blendStep ((y - a) / ε)| * (1 / ε) ≤ 2 * (1 / ε) :=
            mul_le_mul_of_nonneg_right hb_d1 (one_div_pos.mpr hε_pos).le
        _ = 2 / ε := by ring
    have hθd2_bd : |deriv (deriv θε) y| ≤ 15 / ε ^ 2 := by
      rw [(hθ_derivs y).2, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos))]
      calc |deriv (deriv blendStep) ((y - a) / ε)| * (1 / ε ^ 2) ≤ 15 * (1 / ε ^ 2) :=
            mul_le_mul_of_nonneg_right hb_d2 (one_div_pos.mpr (sq_pos_of_pos hε_pos)).le
        _ = 15 / ε ^ 2 := by ring
    have hbd0 : |gε y - hL_fn y| ≤ M₂ := by
      dsimp only [gε, θε, hL_fn, hR_fn, d]; rw [add_sub_cancel_left, abs_mul]
      calc |blendStep ((y - a) / ε)| * |smoothPasteRight r σ K c y - smoothPasteLeft K y|
          ≤ 1 * (M₂ * (y - a) ^ 2) := mul_le_mul hθ_bd hdt0 (abs_nonneg _) zero_le_one
        _ ≤ 1 * (M₂ * 1) := by gcongr; nlinarith [hy_mem.1, hy_mem.2]
        _ = M₂ := by ring
    have hbd1 : |deriv (fun u ↦ gε u - hL_fn u) y| ≤ 5 * M₂ := by
      rw [hdiff_eq, hd1_eq]; dsimp only
      have hterm1 : |deriv θε y * d y| ≤ 2 * M₂ := by
        rw [abs_mul]
        calc |deriv θε y| * |d y| ≤ (2 / ε) * (M₂ * (y - a) ^ 2) :=
              mul_le_mul hθd1_bd hdt0 (abs_nonneg _) (by positivity)
          _ ≤ (2 / ε) * (M₂ * ε ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by rw [← sq_abs]; nlinarith [abs_nonneg (y - a)])
                  hM₂_nn)
                (by positivity)
          _ = 2 * M₂ * ε := by field_simp [hε_pos.ne']
          _ ≤ 2 * M₂ := by nlinarith
      have hterm2 : |θε y * deriv d y| ≤ M₂ := by
        rw [abs_mul]
        calc |θε y| * |deriv d y| ≤ 1 * (M₂ * |y - a|) :=
              mul_le_mul hθ_bd hdt1 (abs_nonneg _) zero_le_one
          _ ≤ 1 * (M₂ * 1) := by gcongr; exact hwin.trans hε_le
          _ = M₂ := by ring
      calc |deriv θε y * d y + θε y * deriv d y|
          ≤ |deriv θε y * d y| + |θε y * deriv d y| := abs_add_le _ _
        _ ≤ 2 * M₂ + M₂ := add_le_add hterm1 hterm2
        _ ≤ 5 * M₂ := by linarith
    have hbd2 : |deriv (deriv (fun u ↦ gε u - hL_fn u)) y| ≤ 40 * M₂ := by
      rw [hdiff_eq, hd1_eq, hd2_fn.deriv]
      have hterm1 : |deriv (deriv θε) y * d y| ≤ 15 * M₂ := by
        rw [abs_mul]
        calc |deriv (deriv θε) y| * |d y| ≤ (15 / ε ^ 2) * (M₂ * (y - a) ^ 2) :=
              mul_le_mul hθd2_bd hdt0 (abs_nonneg _) (by positivity)
          _ ≤ (15 / ε ^ 2) * (M₂ * ε ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by rw [← sq_abs]; nlinarith [abs_nonneg (y - a)])
                  hM₂_nn)
                (by positivity)
          _ = 15 * M₂ := by field_simp [hε_pos.ne']
      have hterm2 : |2 * deriv θε y * deriv d y| ≤ 4 * M₂ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |deriv θε y| * |deriv d y| ≤ 2 * (2 / ε) * (M₂ * |y - a|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hθd1_bd (by norm_num))
                hdt1 (abs_nonneg _) (by positivity)
          _ ≤ 2 * (2 / ε) * (M₂ * ε) := by gcongr
          _ = 4 * M₂ := by field_simp [hε_pos.ne']; ring
      have hterm3 : |θε y * deriv (deriv d) y| ≤ M₂ := by
        rw [abs_mul]
        calc |θε y| * |deriv (deriv d) y| ≤ 1 * M₂ :=
              mul_le_mul hθ_bd hdt2 (abs_nonneg _) zero_le_one
        _ = M₂ := one_mul M₂
      calc |deriv (deriv θε) y * d y + 2 * deriv θε y * deriv d y +
            θε y * deriv (deriv d) y|
          ≤ |deriv (deriv θε) y * d y + 2 * deriv θε y * deriv d y| +
            |θε y * deriv (deriv d) y| := abs_add_le _ _
        _ ≤ |deriv (deriv θε) y * d y| + |2 * deriv θε y * deriv d y| +
            |θε y * deriv (deriv d) y| := by
          have htri := abs_add_le (deriv (deriv θε) y * d y) (2 * deriv θε y * deriv d y)
          linarith
        _ ≤ 15 * M₂ + 4 * M₂ + M₂ := by linarith
        _ ≤ 40 * M₂ := by linarith
    exact ⟨hbd0, hbd1, hbd2⟩
  have hleft_id : y ≤ a - ε → gε y = hL_fn y ∧ deriv gε y = deriv hL_fn y ∧
      deriv (deriv gε) y = deriv (deriv hL_fn) y := by
    intro hle
    have hle_neg : (y - a) / ε ≤ -1 := by rw [div_le_iff₀ hε_pos]; linarith
    have hθ0 : θε y = 0 := blendStep_of_le_neg_one hle_neg
    have hθd1_0 : deriv θε y = 0 := by
      rw [(hθ_derivs y).1]
      have hd_b : deriv blendStep ((y - a) / ε) = 0 := by
        rcases lt_or_eq_of_le hle_neg with hlt | heq
        · have hev : blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (0 : ℝ)) := by
            filter_upwards [Iio_mem_nhds hlt] with w hw; exact blendStep_of_le_neg_one hw.le
          rw [hev.deriv_eq]; simp
        · rw [heq]; unfold blendStep
          have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) (-1) :=
            ((hasDerivAt_id (-1 : ℝ)).add_const 1).div_const 2
          have hval : (-1 + 1) / 2 = (0 : ℝ) := by norm_num
          have hcomp := (hasDerivAt_smoothStep ((-1 + 1) / 2)).comp (-1 : ℝ) ha
          exact hcomp.deriv.trans (by rw [hval]; simp [smoothStepDeriv])
      rw [hd_b, zero_mul]
    have hθd2_0 : deriv (deriv θε) y = 0 := by
      rw [(hθ_derivs y).2]
      have hdd_b : deriv (deriv blendStep) ((y - a) / ε) = 0 := by
        rcases lt_or_eq_of_le hle_neg with hlt | heq
        · have hev : blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (0 : ℝ)) := by
            filter_upwards [Iio_mem_nhds hlt] with w hw; exact blendStep_of_le_neg_one hw.le
          have hev1 : deriv blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (0 : ℝ)) :=
            hev.deriv.mono fun w hw ↦ by simpa using hw
          rw [hev1.deriv_eq]; simp
        · rw [heq]
          have hd_b : deriv blendStep = fun x : ℝ ↦ smoothStepDeriv ((x + 1) / 2) * (1 / 2) := by
            ext x
            have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) x :=
              ((hasDerivAt_id x).add_const 1).div_const 2
            exact ((hasDerivAt_smoothStep ((x + 1) / 2)).comp x ha).deriv
          rw [hd_b]
          have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) (-1) :=
            ((hasDerivAt_id (-1 : ℝ)).add_const 1).div_const 2
          have hval : (-1 + 1) / 2 = (0 : ℝ) := by norm_num
          have hcomp :=
            ((hasDerivAt_smoothStepDeriv ((-1 + 1) / 2)).comp (-1 : ℝ) ha).mul_const (1 / 2)
          exact hcomp.deriv.trans (by rw [hval]; simp [smoothStepSecondDeriv])
      rw [hdd_b, zero_mul]
    have hg1 : deriv gε y = deriv hL_fn y := by
      have h1 := congrFun hsub1.symm y
      dsimp only [Pi.sub_apply] at h1
      rw [hdiff_eq, hd1_eq] at h1; dsimp only at h1
      rw [hθd1_0, hθ0, zero_mul, zero_mul, add_zero] at h1; linarith
    have hg2 : deriv (deriv gε) y = deriv (deriv hL_fn) y := by
      have hdd := deriv_sub ((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y)
        ((hhL_cd.deriv' (n := 1)).differentiable one_ne_zero y)
      rw [hsub1, hdiff_eq, hd1_eq, hd2_fn.deriv, hθd2_0, hθd1_0, hθ0] at hdd
      simp only [zero_mul, mul_zero, add_zero] at hdd; linarith
    refine ⟨?_, hg1, hg2⟩
    change hL_fn y + θε y * d y = hL_fn y
    rw [hθ0, zero_mul, add_zero]
  have hright_id : a + ε ≤ y → gε y = hR_fn y ∧ deriv gε y = deriv hR_fn y ∧
      deriv (deriv gε) y = deriv (deriv hR_fn) y := by
    intro hge
    have hge_one : 1 ≤ (y - a) / ε := by rw [le_div_iff₀ hε_pos]; linarith
    have hθ1 : θε y = 1 := blendStep_of_one_le hge_one
    have hθd1_0 : deriv θε y = 0 := by
      rw [(hθ_derivs y).1]
      have hd_b : deriv blendStep ((y - a) / ε) = 0 := by
        rcases lt_or_eq_of_le hge_one with hgt | heq
        · have hev : blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (1 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds hgt] with w hw; exact blendStep_of_one_le hw.le
          rw [hev.deriv_eq]; simp
        · rw [← heq]; unfold blendStep
          have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) 1 :=
            ((hasDerivAt_id (1 : ℝ)).add_const 1).div_const 2
          have hval : (1 + 1) / 2 = (1 : ℝ) := by norm_num
          have hcomp := (hasDerivAt_smoothStep ((1 + 1) / 2)).comp (1 : ℝ) ha
          exact hcomp.deriv.trans (by rw [hval]; simp [smoothStepDeriv])
      rw [hd_b, zero_mul]
    have hθd2_0 : deriv (deriv θε) y = 0 := by
      rw [(hθ_derivs y).2]
      have hdd_b : deriv (deriv blendStep) ((y - a) / ε) = 0 := by
        rcases lt_or_eq_of_le hge_one with hgt | heq
        · have hev : blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (1 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds hgt] with w hw; exact blendStep_of_one_le hw.le
          have hev1 : deriv blendStep =ᶠ[𝓝 ((y - a) / ε)] (fun _ ↦ (0 : ℝ)) :=
            hev.deriv.mono fun w hw ↦ by simpa using hw
          rw [hev1.deriv_eq]; simp
        · rw [← heq]
          have hd_b : deriv blendStep = fun x : ℝ ↦ smoothStepDeriv ((x + 1) / 2) * (1 / 2) := by
            ext x
            have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) x :=
              ((hasDerivAt_id x).add_const 1).div_const 2
            exact ((hasDerivAt_smoothStep ((x + 1) / 2)).comp x ha).deriv
          rw [hd_b]
          have ha : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) 1 :=
            ((hasDerivAt_id (1 : ℝ)).add_const 1).div_const 2
          have hval : (1 + 1) / 2 = (1 : ℝ) := by norm_num
          have hcomp :=
            ((hasDerivAt_smoothStepDeriv ((1 + 1) / 2)).comp (1 : ℝ) ha).mul_const (1 / 2)
          exact hcomp.deriv.trans (by rw [hval]; simp [smoothStepSecondDeriv])
      rw [hdd_b, zero_mul]
    have hd_sub : deriv d y = deriv hR_fn y - deriv hL_fn y :=
      deriv_sub ((hhR_cd.of_le one_le_two).differentiable one_ne_zero y)
        ((hhL_cd.of_le one_le_two).differentiable one_ne_zero y)
    have hdd_sub : deriv (deriv d) y = deriv (deriv hR_fn) y - deriv (deriv hL_fn) y := by
      have hd_d : deriv d = fun u ↦ deriv hR_fn u - deriv hL_fn u :=
        funext fun u ↦ deriv_sub ((hhR_cd.of_le one_le_two).differentiable one_ne_zero u)
          ((hhL_cd.of_le one_le_two).differentiable one_ne_zero u)
      rw [hd_d]
      exact deriv_sub ((hhR_cd.deriv' (n := 1)).differentiable one_ne_zero y)
        ((hhL_cd.deriv' (n := 1)).differentiable one_ne_zero y)
    have hg1 : deriv gε y = deriv hR_fn y := by
      have h1 := congrFun hsub1.symm y
      dsimp only [Pi.sub_apply] at h1
      rw [hdiff_eq, hd1_eq] at h1; dsimp only at h1
      rw [hθd1_0, hθ1, zero_mul, one_mul, zero_add, hd_sub] at h1; linarith
    have hg2 : deriv (deriv gε) y = deriv (deriv hR_fn) y := by
      have hdd := deriv_sub ((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y)
        ((hhL_cd.deriv' (n := 1)).differentiable one_ne_zero y)
      rw [hsub1, hdiff_eq, hd1_eq, hd2_fn.deriv, hθd2_0, hθd1_0, hθ1, hdd_sub] at hdd
      simp only [zero_mul, mul_zero, one_mul, zero_add] at hdd; linarith
    refine ⟨?_, hg1, hg2⟩
    change hL_fn y + θε y * d y = hR_fn y
    rw [hθ1, one_mul]; dsimp only [hL_fn, hR_fn, d]; ring
  exact ⟨hwin_bds, hleft_id, hright_id⟩

lemma smoothPasteMoll_properties {r σ K c a₀ b₀ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) :
    ∃ (L₁ M₂ Cgen Cderiv Cm : ℝ),
      0 ≤ L₁ ∧ 0 ≤ M₂ ∧ 0 ≤ Cgen ∧ 0 ≤ Cderiv ∧ 0 ≤ Cm ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∀ m : ℝ, ContDiff ℝ 2 (fun y ↦ smoothPasteMoll r σ K c ε y m)) ∧
        (∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
          |deriv (fun m' ↦ smoothPasteMoll r σ K c ε y m') m| ≤ L₁ * |y - m|) ∧
        (∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
          |deriv (fun m' ↦ smoothPasteMoll r σ K c ε y m') m| ≤ Cm) ∧
        (∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
          |deriv (fun u ↦ smoothPasteMoll r σ K c ε u m) y| ≤ Cderiv) ∧
        (∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
          |bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
            r * smoothPasteMoll r σ K c ε y m| ≤ Cgen) ∧
        (∀ y m : ℝ,
          bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
            r * smoothPasteMoll r σ K c ε y m ≤
            (Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator
              (fun _ ↦ Cgen) y) ∧
        (∀ y : ℝ, optimalBarrier r σ K c ≤ y → ∀ m : ℝ,
          -(Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator
              (fun _ ↦ Cgen) y ≤
            bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
              r * smoothPasteMoll r σ K c ε y m) ∧
        (∀ y m : ℝ, m - c ≤ y → |smoothPasteMoll r σ K c ε y m - smoothPasteGlobal r σ K c y m| ≤
          (Ioo (optimalBarrier r σ K c - ε) (optimalBarrier r σ K c + ε)).indicator
            (fun _ ↦ M₂ * ε ^ 2) y)) := by
  let a : ℝ := optimalBarrier r σ K c
  obtain ⟨L₁, hL₁_nn, hL₁⟩ :=
    lipschitz_deriv_valueCase2_xbar (K := K) hr hσ hc (a₀ := a₀) (b₀ := b₀)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := smoothPaste_diff_taylor_bounds hr hσ
  let d : ℝ → ℝ := fun u ↦ smoothPasteRight r σ K c u - smoothPasteLeft K u
  let hL_fn : ℝ → ℝ := smoothPasteLeft K
  let hR_fn : ℝ → ℝ := smoothPasteRight r σ K c
  have hhL_cd : ContDiff ℝ 2 hL_fn := contDiff_const.sub Real.contDiff_exp
  have hhR_cd : ContDiff ℝ 2 hR_fn := by
    have hs : ContDiff ℝ 2 (fun u : ℝ ↦ u - a) := contDiff_id.sub contDiff_const
    have hZ : ContDiff ℝ 2 (fun u : ℝ ↦ scaleZ r σ (u - a)) := by
      simp_rw [scaleZ_def]
      exact ((contDiff_const.mul hs).exp.sub (contDiff_const.mul hs.exp)).div_const _
    have hW : ContDiff ℝ 2 (fun u : ℝ ↦ scaleW r σ (u - a)) := by
      simp_rw [scaleW_def]
      exact contDiff_const.mul (hs.exp.sub (contDiff_const.mul hs).exp)
    exact (contDiff_const.mul hZ).sub (contDiff_const.mul hW)
  obtain ⟨CL0, hCL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hhL_cd.continuous.continuousOn (s := Icc a₀ b₀)
  obtain ⟨CL1, hCL1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hhL_cd.of_le one_le_two).continuous_deriv le_rfl).continuousOn (s := Icc a₀ b₀)
  obtain ⟨CL2, hCL2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hhL_cd.deriv' (n := 1)).continuous_deriv_one).continuousOn (s := Icc a₀ b₀))
  obtain ⟨CR0, hCR0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hhR_cd.continuous.continuousOn (s := Icc a₀ b₀)
  obtain ⟨CR1, hCR1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hhR_cd.of_le one_le_two).continuous_deriv le_rfl).continuousOn (s := Icc a₀ b₀)
  obtain ⟨CR2, hCR2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hhR_cd.deriv' (n := 1)).continuous_deriv_one).continuousOn (s := Icc a₀ b₀))
  obtain ⟨B1, B2, hB1_nn, hB2_nn, hV2_y_bds⟩ := exists_bound_deriv_valueCase2_y r σ K c a₀ b₀
  let C0_unif : ℝ := max CL0 0 + max CR0 0 + M₂ + 1
  let Cderiv : ℝ := max CL1 0 + 2 * max CR1 0 + B1 + 5 * M₂ + 1
  let C2_unif : ℝ := max CL2 0 + max CR2 0 + B2 + 40 * M₂ + 1
  let Cgen : ℝ := (|r - σ ^ 2 / 2| + σ ^ 2 / 2 + r + 1) *
    (C0_unif + Cderiv + C2_unif + 50 * M₂ + 1) + r * K + 1
  let Cm : ℝ := L₁ * (|b₀ - a₀| + 1) + 1
  refine ⟨L₁, M₂, Cgen, Cderiv, Cm, hL₁_nn, hM₂_nn, by positivity, by positivity, by positivity,
    fun ε hε_pos hε_le ↦ ?_⟩
  let θε : ℝ → ℝ := fun u ↦ blendStep ((u - a) / ε)
  let gε : ℝ → ℝ := fun u ↦ hL_fn u + θε u * d u
  obtain ⟨hgε_cd, hgε_bounds⟩ := smoothPasteLeftRight_moll_bounds hM₂_nn hM₂ hε_pos hε_le
  have hV2_y_cd : ∀ m : ℝ, ContDiff ℝ 2 (fun u ↦ valueCase2 r σ K c u m) := fun m ↦
    (contDiff_two_valueCase2 r σ K c).comp (contDiff_id.prodMk contDiff_const)
  have hΨ_cd : ∀ m : ℝ, ContDiff ℝ 2 (fun y ↦ smoothPasteMoll r σ K c ε y m) := by
    intro m
    have heq : (fun y ↦ smoothPasteMoll r σ K c ε y m) =
        if m ≤ a + c then gε else fun y ↦ valueCase2 r σ K c y m + (gε y - hR_fn y) := by
      ext y; simp only [smoothPasteMoll, a, gε, θε, hL_fn, hR_fn, d]; split_ifs <;> rfl
    rw [heq]; split_ifs
    · exact hgε_cd
    · exact (hV2_y_cd m).add (hgε_cd.sub hhR_cd)
  have hm_deriv_bound : ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
      |deriv (fun m' ↦ smoothPasteMoll r σ K c ε y m') m| ≤ L₁ * |y - m| := by
    intro y hy m hm
    let φ : ℝ → ℝ := fun m' ↦ if m' ≤ a + c then hR_fn y else valueCase2 r σ K c y m'
    let φ' : ℝ → ℝ := fun m' ↦ if m' ≤ a + c then 0 else deriv (fun u ↦ valueCase2 r σ K c y u) m'
    have hshift_eq : (fun m' ↦ smoothPasteMoll r σ K c ε y m') =
        fun m' ↦ φ m' + (gε y - hR_fn y) := by
      ext m'; simp only [smoothPasteMoll, φ, a, gε, θε, hL_fn, hR_fn, d]; split_ifs <;> ring
    have hφ_at_add : valueCase2 r σ K c y (a + c) = hR_fn y := by
      dsimp only [a, hR_fn, smoothPasteRight]
      rw [valueCase2_at_add hr hσ hc,
        valueCase1_eq_linear_comb hr hσ hK hc (by linarith : a + c ≠ a)]
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
      rcases lt_trichotomy u (a + c) with hu | rfl | hu
      · rw [show φ' u = 0 by
            dsimp only [φ']
            split_ifs with h
            · rfl
            · exact absurd hu.le h]
        refine (hasDerivAt_const u (hR_fn y)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hu] with w hw
        dsimp only [φ]
        split_ifs with h
        · rfl
        · exact absurd (mem_Iio.mp hw).le h
      · rw [show φ' (a + c) = 0 by
            dsimp only [φ']
            split_ifs with h
            · rfl
            · exact absurd le_rfl h]
        have hleft : HasDerivWithinAt φ 0 (Iic (a + c)) (a + c) :=
          ((hasDerivAt_const (a + c) (hR_fn y)).hasDerivWithinAt).congr
            (fun w hw ↦ by
              dsimp only [φ]
              split_ifs with h
              · rfl
              · exact absurd (mem_Iic.mp hw) h)
            (by
              dsimp only [φ]
              split_ifs with h
              · rfl
              · exact absurd le_rfl h)
        have hright : HasDerivWithinAt φ 0 (Ici (a + c)) (a + c) := by
          refine ((hasDerivAt_valueCase2_xbar_at_add hr hσ hK hc y).hasDerivWithinAt).congr
            (fun w hw ↦ ?_) (by
              dsimp only [φ]
              split_ifs with h
              · exact hφ_at_add.symm
              · exact absurd le_rfl h)
          rcases hw.eq_or_lt with rfl | hgt
          · dsimp only [φ]
            split_ifs with h
            · exact hφ_at_add.symm
            · exact absurd le_rfl h
          · dsimp only [φ]
            split_ifs with h
            · exact absurd h hgt.not_ge
            · rfl
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · rw [show φ' u = deriv (fun w ↦ valueCase2 r σ K c y w) u by
            dsimp only [φ']
            split_ifs with h
            · exact absurd h hu.not_ge
            · rfl]
        have hv2_d : DifferentiableAt ℝ (fun w ↦ valueCase2 r σ K c y w) u :=
          (((contDiff_two_valueCase2 r σ K c).differentiable
            (OfNat.ofNat_ne_zero 2)).differentiableAt.comp
            u (differentiableAt_const y |>.prodMk differentiableAt_id))
        refine hv2_d.hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hu] with w hw
        dsimp only [φ]; split_ifs with h
        · exact absurd h (mem_Ioi.mp hw).not_ge
        · rfl
    rw [hshift_eq, show deriv (fun m' ↦ φ m' + (gε y - hR_fn y)) m = φ' m from
      ((hφ_deriv m).add_const _).deriv]
    dsimp only [φ']
    split_ifs with hm_le
    · rw [abs_zero]; exact mul_nonneg hL₁_nn (abs_nonneg _)
    · exact hL₁ y hy m hm
  have hgen_hL : ∀ y : ℝ, bsGenerator r σ hL_fn y - r * hL_fn y = -r * K := by
    intro y
    have hd1 : deriv hL_fn = fun u ↦ -Real.exp u := by
      ext u
      have h := (hasDerivAt_const u K).sub (Real.hasDerivAt_exp u)
      have hd := h.deriv
      rw [zero_sub] at hd
      exact hd
    have hd2 : deriv (deriv hL_fn) y = -Real.exp y := by
      rw [hd1]; exact (Real.hasDerivAt_exp y).neg.deriv
    rw [bsGenerator_def, hd2, congrFun hd1 y]; dsimp only [hL_fn, smoothPasteLeft]; ring
  have hgen_hR : ∀ y : ℝ, bsGenerator r σ hR_fn y - r * hR_fn y = 0 := by
    intro y
    have heq : hR_fn = fun u ↦ valueCase1 r σ K c u (a + c) := by
      ext u; dsimp only [hR_fn, smoothPasteRight, a]
      exact (valueCase1_eq_linear_comb hr hσ hK hc (by linarith : a + c ≠ a)).symm
    rw [heq]; exact bsGenerator_valueCase1_sub hr hσ hK hc (by linarith : a + c ≠ a)
  have hgen_gε : ∀ y : ℝ,
      bsGenerator r σ gε y - r * gε y ≤
        (Ioo (a - ε) (a + ε)).indicator (fun _ ↦ Cgen) y ∧
      (a ≤ y → -(Ioo (a - ε) (a + ε)).indicator (fun _ ↦ Cgen) y ≤
        bsGenerator r σ gε y - r * gε y) := by
    intro y
    obtain ⟨hwin_bds, hleft_id, hright_id⟩ := hgε_bounds y
    by_cases hy_mem : y ∈ Ioo (a - ε) (a + ε)
    · rw [indicator_of_mem hy_mem]
      obtain ⟨hbd0, hbd1, hbd2⟩ := hwin_bds (abs_lt.mpr ⟨by linarith [hy_mem.1],
        by linarith [hy_mem.2]⟩).le
      have hsub1 : deriv (fun u ↦ gε u - hL_fn u) = fun u ↦ deriv gε u - deriv hL_fn u :=
        funext fun u ↦ deriv_sub ((hgε_cd.of_le one_le_two).differentiable one_ne_zero u)
          ((hhL_cd.of_le one_le_two).differentiable one_ne_zero u)
      have hdd : deriv (deriv (fun u ↦ gε u - hL_fn u)) y =
          deriv (deriv gε) y - deriv (deriv hL_fn) y := by
        rw [hsub1]
        exact deriv_sub ((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y)
          ((hhL_cd.deriv' (n := 1)).differentiable one_ne_zero y)
      have hgen_diff : |(bsGenerator r σ gε y - r * gε y) -
          (bsGenerator r σ hL_fn y - r * hL_fn y)| ≤
          (|r - σ ^ 2 / 2| + σ ^ 2 / 2 + r + 1) * (50 * M₂) := by
        rw [bsGenerator_def, bsGenerator_def]
        have hrew : ((r - σ ^ 2 / 2) * deriv gε y + (σ ^ 2 / 2) * deriv (deriv gε) y - r * gε y) -
            ((r - σ ^ 2 / 2) * deriv hL_fn y + (σ ^ 2 / 2) * deriv (deriv hL_fn) y - r * hL_fn y) =
            (r - σ ^ 2 / 2) * deriv (fun u ↦ gε u - hL_fn u) y +
              (σ ^ 2 / 2) * deriv (deriv (fun u ↦ gε u - hL_fn u)) y -
              r * (gε y - hL_fn y) := by
          rw [congrFun hsub1 y, hdd]; ring
        rw [hrew]
        calc |(r - σ ^ 2 / 2) * deriv (fun u ↦ gε u - hL_fn u) y +
              (σ ^ 2 / 2) * deriv (deriv (fun u ↦ gε u - hL_fn u)) y -
              r * (gε y - hL_fn y)|
            ≤ |(r - σ ^ 2 / 2) * deriv (fun u ↦ gε u - hL_fn u) y +
                (σ ^ 2 / 2) * deriv (deriv (fun u ↦ gε u - hL_fn u)) y| +
                |r * (gε y - hL_fn y)| := abs_sub _ _
          _ ≤ |(r - σ ^ 2 / 2) * deriv (fun u ↦ gε u - hL_fn u) y| +
                |(σ ^ 2 / 2) * deriv (deriv (fun u ↦ gε u - hL_fn u)) y| +
                |r * (gε y - hL_fn y)| := by
              have htri := abs_add_le ((r - σ ^ 2 / 2) * deriv (fun u ↦ gε u - hL_fn u) y)
                ((σ ^ 2 / 2) * deriv (deriv (fun u ↦ gε u - hL_fn u)) y)
              linarith
          _ = |r - σ ^ 2 / 2| * |deriv (fun u ↦ gε u - hL_fn u) y| +
                (σ ^ 2 / 2) * |deriv (deriv (fun u ↦ gε u - hL_fn u)) y| +
                r * |gε y - hL_fn y| := by
                rw [abs_mul, abs_mul, abs_mul,
                  abs_of_pos (half_pos (sq_pos_of_pos hσ)), abs_of_pos hr]
          _ ≤ |r - σ ^ 2 / 2| * (5 * M₂) + (σ ^ 2 / 2) * (40 * M₂) + r * M₂ := by gcongr
          _ ≤ (|r - σ ^ 2 / 2| + σ ^ 2 / 2 + r + 1) * (50 * M₂) := by
                nlinarith [abs_nonneg (r - σ ^ 2 / 2), sq_nonneg σ]
      have habs_le : |bsGenerator r σ gε y - r * gε y| ≤ Cgen := by
        have htri := abs_sub_abs_le_abs_sub (bsGenerator r σ gε y - r * gε y)
          (bsGenerator r σ hL_fn y - r * hL_fn y)
        rw [hgen_hL y] at htri hgen_diff
        have habs_rK : |-r * K| = r * K := by
          rw [abs_mul, abs_neg, abs_of_pos hr, abs_of_pos hK]
        rw [habs_rK] at htri
        have hC0 : 0 ≤ C0_unif := by dsimp only [C0_unif]; positivity
        have hCd : 0 ≤ Cderiv := by dsimp only [Cderiv]; positivity
        have hC2 : 0 ≤ C2_unif := by dsimp only [C2_unif]; positivity
        dsimp only [Cgen]
        nlinarith [abs_nonneg (r - σ ^ 2 / 2), sq_nonneg σ]
      exact ⟨(abs_le.mp habs_le).2, fun _ ↦ (abs_le.mp habs_le).1⟩
    · rw [indicator_of_notMem hy_mem]
      simp only [mem_Ioo, not_and_or, not_lt] at hy_mem
      rcases hy_mem with hle | hge
      · obtain ⟨h0, h1, h2⟩ := hleft_id hle
        have hgen_eq : bsGenerator r σ gε y - r * gε y = -r * K := by
          rw [bsGenerator_def]
          dsimp only [gε, θε, hL_fn, hR_fn, d, a] at h0 h1 h2 ⊢
          rw [h0, h1, h2, ← bsGenerator_def, hgen_hL y]
        refine ⟨by rw [hgen_eq]; nlinarith, fun hay ↦ by linarith⟩
      · obtain ⟨h0, h1, h2⟩ := hright_id hge
        have hgen_eq : bsGenerator r σ gε y - r * gε y = 0 := by
          rw [bsGenerator_def]
          dsimp only [gε, θε, hL_fn, hR_fn, d, a] at h0 h1 h2 ⊢
          rw [h0, h1, h2, ← bsGenerator_def, hgen_hR y]
        exact ⟨hgen_eq.le, fun _ ↦ by linarith⟩
  have hm_unif : ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
      |deriv (fun m' ↦ smoothPasteMoll r σ K c ε y m') m| ≤ Cm := fun y hy m hm ↦ by
    have h1 := hm_deriv_bound y hy m hm
    have hym : |y - m| ≤ |b₀ - a₀| := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hm.1, hm.2, abs_nonneg (b₀ - a₀),
        le_abs_self (b₀ - a₀), neg_le_abs (b₀ - a₀)]
    dsimp only [Cm]
    nlinarith
  have hy_unif : ∀ y ∈ Icc a₀ b₀, ∀ m ∈ Icc a₀ b₀,
      |deriv (fun u ↦ smoothPasteMoll r σ K c ε u m) y| ≤ Cderiv ∧
      |bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m| ≤ Cgen := by
    intro y hy m hm
    obtain ⟨hwin_bds, hleft_id, hright_id⟩ := hgε_bounds y
    have hgε_bds : |gε y| ≤ C0_unif ∧ |deriv gε y| ≤ max CL1 0 + max CR1 0 + 5 * M₂ ∧
        |deriv (deriv gε) y| ≤ max CL2 0 + max CR2 0 + 40 * M₂ := by
      have hL0_b : |hL_fn y| ≤ max CL0 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCL0 y hy) (le_max_left _ _)
      have hR0_b : |hR_fn y| ≤ max CR0 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCR0 y hy) (le_max_left _ _)
      have hL1_b : |deriv hL_fn y| ≤ max CL1 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCL1 y hy) (le_max_left _ _)
      have hL2_b : |deriv (deriv hL_fn) y| ≤ max CL2 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCL2 y hy) (le_max_left _ _)
      have hR1_b : |deriv hR_fn y| ≤ max CR1 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCR1 y hy) (le_max_left _ _)
      have hR2_b : |deriv (deriv hR_fn) y| ≤ max CR2 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hCR2 y hy) (le_max_left _ _)
      by_cases hwin : |y - a| ≤ ε
      · obtain ⟨hbd0, hbd1, hbd2⟩ := hwin_bds hwin
        have hsub1 : deriv (fun u ↦ gε u - hL_fn u) y = deriv gε y - deriv hL_fn y :=
          deriv_sub ((hgε_cd.of_le one_le_two).differentiable one_ne_zero y)
            ((hhL_cd.of_le one_le_two).differentiable one_ne_zero y)
        have hsub1_fn : deriv (fun u ↦ gε u - hL_fn u) = fun u ↦ deriv gε u - deriv hL_fn u :=
          funext fun u ↦ deriv_sub ((hgε_cd.of_le one_le_two).differentiable one_ne_zero u)
            ((hhL_cd.of_le one_le_two).differentiable one_ne_zero u)
        have hsub2 : deriv (deriv (fun u ↦ gε u - hL_fn u)) y =
            deriv (deriv gε) y - deriv (deriv hL_fn) y := by
          rw [hsub1_fn]
          exact deriv_sub ((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y)
            ((hhL_cd.deriv' (n := 1)).differentiable one_ne_zero y)
        refine ⟨?_, ?_, ?_⟩
        · have := abs_sub_abs_le_abs_sub (gε y) (hL_fn y)
          dsimp only [C0_unif]; linarith [le_max_right CR0 0]
        · have := abs_sub_abs_le_abs_sub (deriv gε y) (deriv hL_fn y)
          rw [← hsub1] at this; linarith [le_max_right CR1 0]
        · have := abs_sub_abs_le_abs_sub (deriv (deriv gε) y) (deriv (deriv hL_fn) y)
          rw [← hsub2] at this; linarith [le_max_right CR2 0]
      · push Not at hwin
        have hy_ne_a : y ≠ a := fun h ↦ by rw [h, sub_self, abs_zero] at hwin; linarith
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hy_ne_a) with hlt | hgt
        · obtain ⟨h0, h1, h2⟩ := hleft_id (by rw [abs_of_neg hlt] at hwin; linarith)
          dsimp only [gε, θε, hL_fn, hR_fn, d, a] at h0 h1 h2 ⊢
          rw [h0, h1, h2]
          dsimp only [C0_unif]
          exact ⟨by linarith [le_max_right CR0 0], by linarith [le_max_right CR1 0],
            by linarith [le_max_right CR2 0]⟩
        · obtain ⟨h0, h1, h2⟩ := hright_id (by rw [abs_of_pos hgt] at hwin; linarith)
          dsimp only [gε, θε, hL_fn, hR_fn, d, a] at h0 h1 h2 ⊢
          rw [h0, h1, h2]
          dsimp only [C0_unif]
          exact ⟨by linarith [le_max_right CL0 0], by linarith [le_max_right CL1 0],
            by linarith [le_max_right CL2 0]⟩
    obtain ⟨hv2_1, hv2_2⟩ := hV2_y_bds y hy m hm
    have hR1_b : |deriv hR_fn y| ≤ max CR1 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hCR1 y hy) (le_max_left _ _)
    have hΨ_d1 : |deriv (fun u ↦ smoothPasteMoll r σ K c ε u m) y| ≤ Cderiv := by
      have heq : (fun u ↦ smoothPasteMoll r σ K c ε u m) =
          if m ≤ a + c then gε else fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u) := by
        ext u; simp only [smoothPasteMoll, a, gε, θε, hL_fn, hR_fn, d]; split_ifs <;> rfl
      rw [heq]; split_ifs
      · dsimp only [Cderiv]; linarith [hgε_bds.2.1, hB1_nn, le_max_right CR1 0]
      · have hd_add : deriv (fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u)) y =
            deriv (fun u ↦ valueCase2 r σ K c u m) y + (deriv gε y - deriv hR_fn y) :=
          ((((hV2_y_cd m).of_le one_le_two).differentiable one_ne_zero y).hasDerivAt.add
            (((hgε_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt.sub
              ((hhR_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt)).deriv
        rw [hd_add]
        have habs1 := abs_add_le (deriv (fun u ↦ valueCase2 r σ K c u m) y)
          (deriv gε y - deriv hR_fn y)
        have habs2 := abs_sub (deriv gε y) (deriv hR_fn y)
        dsimp only [Cderiv]; linarith [hv2_1, hgε_bds.2.1, hR1_b, habs1, habs2]
    refine ⟨hΨ_d1, ?_⟩
    have hgen_lin : bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m = bsGenerator r σ gε y - r * gε y := by
      have heq : (fun u ↦ smoothPasteMoll r σ K c ε u m) =
          if m ≤ a + c then gε else fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u) := by
        ext u; simp only [smoothPasteMoll, a, gε, θε, hL_fn, hR_fn, d]; split_ifs <;> rfl
      rw [heq, congrFun heq y]; split_ifs with hm_le
      · rfl
      · have hd_fn : deriv (fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u)) =
            fun u ↦ deriv (fun w ↦ valueCase2 r σ K c w m) u + (deriv gε u - deriv hR_fn u) := by
          ext u
          exact ((((hV2_y_cd m).of_le one_le_two).differentiable one_ne_zero u).hasDerivAt.add
            (((hgε_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt.sub
              ((hhR_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt)).deriv
        have hdd : deriv (deriv (fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u))) y =
            deriv (deriv (fun w ↦ valueCase2 r σ K c w m)) y +
              (deriv (deriv gε) y - deriv (deriv hR_fn) y) := by
          rw [hd_fn]
          exact ((((hV2_y_cd m).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt.add
            ((((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt.sub
              ((hhR_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt))).deriv
        have hv2_0 := bsGenerator_valueCase2_sub hr hσ K c y m
        have hR_0 := hgen_hR y
        rw [bsGenerator_def, congrFun hd_fn y, hdd]
        rw [bsGenerator_def] at hv2_0 hR_0 ⊢
        linarith [hv2_0, hR_0]
    rw [hgen_lin, bsGenerator_def]
    calc |(r - σ ^ 2 / 2) * deriv gε y + (σ ^ 2 / 2) * deriv (deriv gε) y - r * gε y|
        ≤ |(r - σ ^ 2 / 2) * deriv gε y + (σ ^ 2 / 2) * deriv (deriv gε) y| + |r * gε y| :=
          abs_sub _ _
      _ ≤ |(r - σ ^ 2 / 2) * deriv gε y| + |(σ ^ 2 / 2) * deriv (deriv gε) y| + |r * gε y| := by
          linarith [abs_add_le ((r - σ ^ 2 / 2) * deriv gε y)
            ((σ ^ 2 / 2) * deriv (deriv gε) y)]
      _ = |r - σ ^ 2 / 2| * |deriv gε y| + (σ ^ 2 / 2) * |deriv (deriv gε) y| + r * |gε y| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (half_pos (sq_pos_of_pos hσ)), abs_of_pos hr]
      _ ≤ |r - σ ^ 2 / 2| * Cderiv + (σ ^ 2 / 2) * C2_unif + r * C0_unif := by
          have hg1 : |deriv gε y| ≤ Cderiv := by
            dsimp only [Cderiv]; linarith [hgε_bds.2.1, hB1_nn, le_max_right CR1 0]
          have hg2 : |deriv (deriv gε) y| ≤ C2_unif := by
            dsimp only [C2_unif]; linarith [hgε_bds.2.2, hB2_nn]
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hg1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hg2 (half_pos (sq_pos_of_pos hσ)).le))
            (mul_le_mul_of_nonneg_left hgε_bds.1 hr.le)
      _ ≤ Cgen := by
          have hC0 : 0 ≤ C0_unif := by dsimp only [C0_unif]; positivity
          have hCd : 0 ≤ Cderiv := by dsimp only [Cderiv]; positivity
          have hC2 : 0 ≤ C2_unif := by dsimp only [C2_unif]; positivity
          dsimp only [Cgen]; nlinarith [abs_nonneg (r - σ ^ 2 / 2), sq_nonneg σ]
  have hgen_global : ∀ y m : ℝ,
      bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m ≤
        (Ioo (a - ε) (a + ε)).indicator (fun _ ↦ Cgen) y ∧
      (a ≤ y → -(Ioo (a - ε) (a + ε)).indicator (fun _ ↦ Cgen) y ≤
        bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
          r * smoothPasteMoll r σ K c ε y m) := by
    intro y m
    have hgen_lin : bsGenerator r σ (fun u ↦ smoothPasteMoll r σ K c ε u m) y -
        r * smoothPasteMoll r σ K c ε y m = bsGenerator r σ gε y - r * gε y := by
      have heq : (fun u ↦ smoothPasteMoll r σ K c ε u m) =
          if m ≤ a + c then gε else fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u) := by
        ext u; simp only [smoothPasteMoll, a, gε, θε, hL_fn, hR_fn, d]; split_ifs <;> rfl
      rw [heq, congrFun heq y]; split_ifs with hm_le
      · rfl
      · have hd_fn : deriv (fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u)) =
            fun u ↦ deriv (fun w ↦ valueCase2 r σ K c w m) u + (deriv gε u - deriv hR_fn u) := by
          ext u
          exact ((((hV2_y_cd m).of_le one_le_two).differentiable one_ne_zero u).hasDerivAt.add
            (((hgε_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt.sub
              ((hhR_cd.of_le one_le_two).differentiable one_ne_zero u).hasDerivAt)).deriv
        have hdd : deriv (deriv (fun u ↦ valueCase2 r σ K c u m + (gε u - hR_fn u))) y =
            deriv (deriv (fun w ↦ valueCase2 r σ K c w m)) y +
              (deriv (deriv gε) y - deriv (deriv hR_fn) y) := by
          rw [hd_fn]
          exact ((((hV2_y_cd m).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt.add
            ((((hgε_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt.sub
              ((hhR_cd.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt))).deriv
        have hv2_0 := bsGenerator_valueCase2_sub hr hσ K c y m
        have hR_0 := hgen_hR y
        rw [bsGenerator_def, congrFun hd_fn y, hdd]
        rw [bsGenerator_def] at hv2_0 hR_0 ⊢
        linarith [hv2_0, hR_0]
    rw [hgen_lin]; exact hgen_gε y
  have hunif_close : ∀ y m : ℝ, m - c ≤ y →
      |smoothPasteMoll r σ K c ε y m - smoothPasteGlobal r σ K c y m| ≤
        (Ioo (a - ε) (a + ε)).indicator (fun _ ↦ M₂ * ε ^ 2) y := by
    intro y m hym
    have hdiff_eq : smoothPasteMoll r σ K c ε y m - smoothPasteGlobal r σ K c y m =
        if m ≤ a + c then gε y - (if y ≤ a then hL_fn y else hR_fn y) else gε y - hR_fn y := by
      dsimp only [smoothPasteMoll, smoothPasteGlobal, a, gε, θε, hL_fn, hR_fn, d]
      split_ifs <;> ring
    rw [hdiff_eq]
    obtain ⟨_, hleft_id, hright_id⟩ := hgε_bounds y
    by_cases hy_mem : y ∈ Ioo (a - ε) (a + ε)
    · rw [indicator_of_mem hy_mem]
      have hy_cc : y ∈ Icc (a - 1) (a + 1) := ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
      obtain ⟨hdt0, _, _⟩ := hM₂ y hy_cc
      obtain ⟨hb0, hb1, _, _⟩ := blendStep_bounds ((y - a) / ε)
      have hsq_le : (y - a) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        have habs : |y - a| ≤ ε := abs_le.mpr ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
        nlinarith [abs_nonneg (y - a)]
      have hR_bd : |gε y - hR_fn y| ≤ M₂ * ε ^ 2 := by
        have heq : gε y - hR_fn y = (θε y - 1) * d y := by dsimp only [gε, d]; ring
        rw [heq, abs_mul]
        have hθ1_bd : |θε y - 1| ≤ 1 := by
          dsimp only [θε]; rw [abs_le]; constructor <;> linarith
        calc |θε y - 1| * |d y| ≤ 1 * (M₂ * (y - a) ^ 2) :=
              mul_le_mul hθ1_bd hdt0 (abs_nonneg _) zero_le_one
          _ ≤ 1 * (M₂ * ε ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq_le hM₂_nn) zero_le_one
          _ = M₂ * ε ^ 2 := one_mul _
      split_ifs with hm_le hya
      · dsimp only [gε]; rw [add_sub_cancel_left, abs_mul]
        have hθ_bd : |θε y| ≤ 1 := by dsimp only [θε]; rw [abs_of_nonneg hb0]; exact hb1
        calc |θε y| * |d y| ≤ 1 * (M₂ * (y - a) ^ 2) :=
              mul_le_mul hθ_bd hdt0 (abs_nonneg _) zero_le_one
          _ ≤ 1 * (M₂ * ε ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq_le hM₂_nn) zero_le_one
          _ = M₂ * ε ^ 2 := one_mul _
      · exact hR_bd
      · exact hR_bd
    · rw [indicator_of_notMem hy_mem]
      simp only [mem_Ioo, not_and_or, not_lt] at hy_mem
      dsimp only [gε, θε, hL_fn, hR_fn, d, a] at hleft_id hright_id ⊢
      split_ifs with hm_le hya
      · rw [(hleft_id (hy_mem.resolve_right (by linarith))).1, sub_self, abs_zero]
      · rw [(hright_id (hy_mem.resolve_left (by linarith [not_le.mp hya]))).1, sub_self, abs_zero]
      · have ha_lt_y : optimalBarrier r σ K c < y := by linarith [not_le.mp hm_le]
        have hge : optimalBarrier r σ K c + ε ≤ y := hy_mem.resolve_left (by linarith)
        rw [(hright_id hge).1, sub_self, abs_zero]
  exact ⟨hΨ_cd, hm_deriv_bound, hm_unif,
    fun y hy m hm ↦ (hy_unif y hy m hm).1,
    fun y hy m hm ↦ (hy_unif y hy m hm).2,
    fun y m ↦ (hgen_global y m).1,
    fun y hay m ↦ (hgen_global y m).2 hay,
    hunif_close⟩

/-- Global differentiability of `m ↦ smoothPasteMoll r σ K c ε y m` on `ℝ`
(across the smooth-pasting join `m = a* + c`). -/
lemma differentiable_smoothPasteMoll_xbar {r σ K c : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (ε y : ℝ) :
    Differentiable ℝ (fun m ↦ smoothPasteMoll r σ K c ε y m) := by
  let a : ℝ := optimalBarrier r σ K c
  let hL_fn : ℝ := smoothPasteLeft K y
  let hR_fn : ℝ := smoothPasteRight r σ K c y
  let gε : ℝ := hL_fn + blendStep ((y - a) / ε) * (hR_fn - hL_fn)
  let φ : ℝ → ℝ := fun m' ↦ if m' ≤ a + c then hR_fn else valueCase2 r σ K c y m'
  let φ' : ℝ → ℝ := fun m' ↦ if m' ≤ a + c then 0 else deriv (fun u ↦ valueCase2 r σ K c y u) m'
  have hshift_eq : (fun m' ↦ smoothPasteMoll r σ K c ε y m') = fun m' ↦ φ m' + (gε - hR_fn) := by
    ext m'; dsimp only [smoothPasteMoll, φ, a, gε, hL_fn, hR_fn]; split_ifs <;> ring
  have hφ_at_add : valueCase2 r σ K c y (a + c) = hR_fn := by
    dsimp only [a, hR_fn, smoothPasteRight]
    rw [valueCase2_at_add hr hσ hc,
      valueCase1_eq_linear_comb hr hσ hK hc (by linarith : a + c ≠ a)]
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    dsimp only [φ']
    rcases lt_trichotomy u (a + c) with hu | rfl | hu
    · rw [ite_eq_left hu.le]
      refine (hasDerivAt_const u hR_fn).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hu] with w hw
      dsimp only [φ]; rw [ite_eq_left (mem_Iio.mp hw).le]
    · rw [ite_eq_left le_rfl]
      have hleft : HasDerivWithinAt φ 0 (Iic (a + c)) (a + c) :=
        ((hasDerivAt_const (a + c) hR_fn).hasDerivWithinAt).congr
          (fun w hw ↦ by dsimp only [φ]; rw [ite_eq_left (mem_Iic.mp hw)])
          (by dsimp only [φ]; rw [ite_eq_left le_rfl])
      have hright : HasDerivWithinAt φ 0 (Ici (a + c)) (a + c) := by
        refine ((hasDerivAt_valueCase2_xbar_at_add hr hσ hK hc y).hasDerivWithinAt).congr
          (fun w hw ↦ ?_) (by dsimp only [φ]; rw [ite_eq_left le_rfl, hφ_at_add])
        rcases (mem_Ici.mp hw).eq_or_lt with heq | hgt
        · dsimp only [φ]; rw [← heq, ite_eq_left le_rfl, hφ_at_add]
        · dsimp only [φ]; rw [ite_eq_right hgt.not_ge]
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rw [ite_eq_right hu.not_ge]
      have hv2_d : DifferentiableAt ℝ (fun w ↦ valueCase2 r σ K c y w) u :=
        (((contDiff_two_valueCase2 r σ K c).differentiable
          (OfNat.ofNat_ne_zero 2)).differentiableAt.comp
          u (differentiableAt_const y |>.prodMk differentiableAt_id))
      refine hv2_d.hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with w hw
      dsimp only [φ]; rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hw))]
  rw [hshift_eq]
  exact fun u ↦ ((hφ_deriv u).add_const (gε - hR_fn)).differentiableAt

end SmoothPasteMollification

end Papers.arxiv_2509_00999
