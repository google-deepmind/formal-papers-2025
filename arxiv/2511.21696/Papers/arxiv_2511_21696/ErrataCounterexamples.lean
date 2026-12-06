module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21696.Integral

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Denumerable

/-!
# Counterexamples to Source Discrepancies in `arXiv:2511.21696v1`

Formalizes compiling counterexamples on genuine `RI` and `RealInterval` carriers for every
mathematical discrepancy documented in Wei Liu, Muhammad Aamir Ali, and Yanrong An,
*New Interval Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`).

## Main declarations

- `Papers.arxiv_2511_21696.erratum_p11_inv`,
  `Papers.arxiv_2511_21696.erratum_p11_mul_order`,
  `Papers.arxiv_2511_21696.erratum_binomial_missing_zero`,
  `Papers.arxiv_2511_21696.erratum_parallelogram_law`,
  `Papers.arxiv_2511_21696.erratum_ex3_swapped_branches`,
  `Papers.arxiv_2511_21696.erratum_diff_ghdiff_converse`,
  `Papers.arxiv_2511_21696.erratum_ex4_global_moore_scaling`,
  `Papers.arxiv_2511_21696.erratum_e6_gh_differentiable`,
  `Papers.arxiv_2511_21696.erratum_mct_dct_integrability`,
  `Papers.arxiv_2511_21696.erratum_L1_12_and_L1_2`,
  `Papers.arxiv_2511_21696.erratum_norm_max_between`,
  `Papers.arxiv_2511_21696.erratum_e1_H3`.

## Source correspondence

Corresponds to `New_interval_operator.tex` at lines
`700, 702, 840, 1035, 1205–1208, 1461, 1474–1495, 1515, 1888, 1920, 1975, 1990, 2009, 2060`.

## Formalization Notes

Every declaration in this module witnesses a documented source statement discrepancy in
`arXiv:2511.21696v1`.
-/

public section

namespace Papers.arxiv_2511_21696

open Filter MeasureTheory NumericalAnalysis
open scoped Topology

noncomputable section

/-- Counterexample to Proposition `\label{p11}` (4) (L700): multiplicative inverses fail to exist
in `RI` whenever `a.c = 0` or `a.w = 1` (witnessed by `⟨-2, 2⟩` and `⟨0, 2⟩`). -/
theorem erratum_p11_inv :
    (¬ ∀ a : RI, ∃ b : RI, a * b = 1) ∧
    (∃ a : RI, a.c = 0 ∧ a.w ≠ 1 ∧ ∀ b : RI, a * b ≠ 1) ∧
    (∃ a : RI, a.c ≠ 0 ∧ a.w = 1 ∧ ∀ b : RI, a * b ≠ 1) := by
  let a₁ : RI := ⟨-2, 2, by norm_num⟩
  let a₂ : RI := ⟨0, 2, by norm_num⟩
  have ha₁_c : a₁.c = 0 := by simp [a₁, RI.c_def]
  have ha₁_w : a₁.w = 2 := by simp [a₁, RI.w_def]
  have ha₁_no : ∀ b : RI, a₁ * b ≠ 1 := fun b hb ↦ by
    have hc := congrArg RI.c hb
    rw [RI.mul_c, ha₁_c, zero_mul, RI.one_c] at hc
    norm_num at hc
  have ha₂_c : a₂.c = 1 := by simp [a₂, RI.c_def]
  have ha₂_w : a₂.w = 1 := by simp [a₂, RI.w_def]
  have ha₂_no : ∀ b : RI, a₂ * b ≠ 1 := fun b hb ↦ by
    have hw := congrArg (fun x : RI ↦ Real.log x.w) hb
    rw [RI.mul_log_w, ha₂_w, Real.log_one, zero_mul, RI.one_log_w] at hw
    norm_num at hw
  refine ⟨fun h ↦ let ⟨b, hb⟩ := h a₁; ha₁_no b hb,
    ⟨a₁, ha₁_c, by rw [ha₁_w]; norm_num, ha₁_no⟩,
    ⟨a₂, by rw [ha₂_c]; norm_num, ha₂_w, ha₂_no⟩⟩

/-- Counterexample to Proposition `\label{p11}` (5) (L702): multiplication by `c > 0` neither
preserves nor reflects `≤` when `0 < c.c` and `c.w < 1` (witnessed by `a = 0`, `b = ⟨-2, 2⟩`, and
`c = ⟨1 / 2, 3 / 2⟩`). -/
theorem erratum_p11_mul_order :
    (¬ ∀ a b c : RI, a * c ≤ b * c ↔ (a ≤ b ∧ 0 ≤ c) ∨ (b ≤ a ∧ c < 0)) ∧
    (∃ a b c : RI, 0 < c ∧ a ≤ b ∧ ¬ (a * c ≤ b * c)) ∧
    (∃ a b c : RI, 0 < c ∧ a * c ≤ b * c ∧ ¬ (a ≤ b)) := by
  let a : RI := 0
  let b : RI := ⟨-2, 2, by norm_num⟩
  let c : RI := ⟨1 / 2, 3 / 2, by norm_num⟩
  have hcc : c.c = 1 := by simp [c, RI.c_def]; norm_num
  have hcw : c.w = 1 / 2 := by simp [c, RI.w_def]; norm_num
  have hbc : b.c = 0 := by simp [b, RI.c_def]
  have hbw : b.w = 2 := by simp [b, RI.w_def]
  have hc_pos : 0 < c := Or.inl (by simp [hcc])
  have hab : a ≤ b := Or.inr ⟨by simp [a, hbc], by simp [a, hbw]⟩
  have hlt_mul : b * c < a * c := by
    refine Or.inr ⟨by simp [a, hbc, RI.mul_c], ?_⟩
    rw [RI.mul_w, RI.mul_w, Real.exp_lt_exp, RI.zero_log_w, zero_mul, hbw, hcw,
      one_div, Real.log_inv]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hnot : ¬ (a * c ≤ b * c) := not_le_of_gt hlt_mul
  refine ⟨fun h ↦ hnot ((h a b c).mpr (Or.inl ⟨hab, hc_pos.le⟩)),
    ⟨a, b, c, hc_pos, hab, hnot⟩,
    ⟨b, a, c, hc_pos, hlt_mul.le, not_le_of_gt (Or.inr ⟨by simp [a, hbc], by simp [a, hbw]⟩)⟩⟩

/-- Counterexample to the binomial formula (L840, item (4)): starting the sum at `i = 1` omits
the `i = 0` term `b ^ n` (witnessed at `a = 1`, `b = 1`, `n = 1`). -/
theorem erratum_binomial_missing_zero :
    ¬ ∀ a b : RI, ∀ n : ℕ, 0 < n →
      (a + b) ^ n = ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℝ) • (a ^ i * b ^ (n - i)) := by
  intro h
  have h1c := congrArg RI.c (h 1 1 1 one_pos)
  simp at h1c

/-- Counterexample to Lemma `\label{law}` (L1035): omitting the squares on `‖a‖` and `‖b‖` yields
`4 ≠ 8` at `a = ⟨1, 3⟩` and `b = 0`. -/
theorem erratum_parallelogram_law :
    ¬ ∀ a b : RI, 2 * ‖a‖ + 2 * ‖b‖ = ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  intro h
  let a : RI := ⟨1, 3, by norm_num⟩
  have ha_sq : ‖a‖ ^ 2 = 4 := by
    rw [RI.norm_sq_eq]
    have hac : a.c = 2 := by simp [a, RI.c_def]; norm_num
    have haw : a.w = 1 := by simp [a, RI.w_def]; norm_num
    rw [hac, haw, Real.log_one]; norm_num
  have ha_norm : ‖a‖ = 2 := by
    rw [RI.norm_eq_sqrt, ← RI.norm_sq_eq, ha_sq,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 := h a 0
  rw [add_zero, sub_zero, norm_zero, mul_zero, add_zero, ha_norm] at h0
  norm_num at h0

/-- Counterexample to Example `\label{ex3}` (L1205–1208): the piecewise branches stated for
`g(x) = [0, 2] ⊖_{gH} ([-1, 1] ⊙ |x - 2|)` are swapped, yielding invalid reversed endpoints
`[2, 0]` at both `x = 0` and `x = 2`. -/
theorem erratum_ex3_swapped_branches :
    let base : RI := ⟨0, 2, by norm_num⟩
    let z : RI := ⟨-1, 1, by norm_num⟩
    let g : ℝ → RealInterval :=
      fun x ↦ RealInterval.gHSub base.toRealInterval (RealInterval.smul |x - 2| z.toRealInterval)
    (¬ ∀ x ∈ Set.Icc (0 : ℝ) 4,
      ((x < 1 ∨ 3 < x) → (g x).lo = |x - 2| ∧ (g x).hi = 2 - |x - 2|) ∧
      (x ∈ Set.Icc (1 : ℝ) 3 → (g x).lo = 2 - |x - 2| ∧ (g x).hi = |x - 2|)) ∧
    ((g 0).lo = 0 ∧ (g 0).hi = 2 ∧
      (g 0).lo ≠ |(0 : ℝ) - 2| ∧ (g 0).hi ≠ (2 : ℝ) - |(0 : ℝ) - 2| ∧
      (2 : ℝ) - |(0 : ℝ) - 2| < |(0 : ℝ) - 2|) ∧
    ((g 2).lo = 0 ∧ (g 2).hi = 2 ∧
      (g 2).lo ≠ (2 : ℝ) - |(2 : ℝ) - 2| ∧ (g 2).hi ≠ |(2 : ℝ) - 2| ∧
      |(2 : ℝ) - 2| < (2 : ℝ) - |(2 : ℝ) - 2|) := by
  intro base z g
  have hex := example_ex3_ivf_vs_gh
  obtain ⟨hg0_lo, hg0_hi⟩ := hex.2.1 0 (by norm_num) (Or.inl (by norm_num))
  obtain ⟨hg2_lo, hg2_hi⟩ := hex.2.2 2 (by norm_num)
  refine ⟨fun h ↦ ?_,
    ⟨hg0_lo.trans (by norm_num), hg0_hi.trans (by norm_num),
      by rw [hg0_lo]; norm_num, by rw [hg0_hi]; norm_num, by norm_num⟩,
    ⟨hg2_lo.trans (by norm_num), hg2_hi.trans (by norm_num),
      by rw [hg2_lo]; norm_num, by rw [hg2_hi]; norm_num, by norm_num⟩⟩
  have h0 := (h 0 (by norm_num)).1 (Or.inl (by norm_num))
  rw [hg0_lo] at h0; norm_num at h0

/-- Counterexample to the converse of Theorem `\label{diff-ghdiff}` (L1461): the continuous IVF
`f(x) = [|x|, 1 - |x|]` on `[-1 / 4, 1 / 4]` is `gH`-differentiable everywhere on
`[-1 / 4, 1 / 4]` (with constant `gH`-derivative `[-1, 1]`), yet not differentiable in the new
sense at `0`. -/
theorem erratum_diff_ghdiff_converse :
    let f : ℝ → RI :=
      fun x ↦ ⟨min |x| (1 / 4), 1 - min |x| (1 / 4), by linarith [min_le_right |x| (1 / 4)]⟩
    (∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), (f x).lo = |x| ∧ (f x).hi = 1 - |x|) ∧
    ContinuousOn f (Set.Icc (-1 / 4) (1 / 4)) ∧
    (∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      HasGHDerivWithinAt f ⟨-1, 1, by norm_num⟩ (Set.Icc (-1 / 4) (1 / 4)) x) ∧
    ¬ DifferentiableOn ℝ f (Set.Icc (-1 / 4) (1 / 4)) := by
  intro f
  have hval : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), (f x).lo = |x| ∧ (f x).hi = 1 - |x| := by
    intro x hx
    dsimp only [f]
    rw [min_eq_left (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    exact ⟨rfl, rfl⟩
  have hcont : ContinuousOn f (Set.Icc (-1 / 4) (1 / 4)) := by
    rw [continuousOn_ri_iff_lo_hi]
    exact ⟨continuous_abs.continuousOn.congr (fun x hx ↦ (hval x hx).1),
      (continuous_const.sub continuous_abs).continuousOn.congr (fun x hx ↦ (hval x hx).2)⟩
  have hgh : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      HasGHDerivWithinAt f ⟨-1, 1, by norm_num⟩ (Set.Icc (-1 / 4) (1 / 4)) x := by
    intro x hx
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : ∀ᶠ t in 𝓝[Set.Icc (-1 / 4 : ℝ) (1 / 4)] x,
          t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ t < 0 :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx_neg))
      have hlo : HasDerivWithinAt (fun t ↦ (f t).lo) (-1) (Set.Icc (-1 / 4) (1 / 4)) x :=
        (hasDerivAt_neg x).hasDerivWithinAt.congr_of_eventuallyEq
          (hev.mono fun t ⟨ht, hn⟩ ↦ (hval t ht).1.trans (abs_of_neg hn))
          ((hval x hx).1.trans (abs_of_neg hx_neg))
      have hhi : HasDerivWithinAt (fun t ↦ (f t).hi) 1 (Set.Icc (-1 / 4) (1 / 4)) x := by
        have hid : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Set.Icc (-1 / 4) (1 / 4)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).hasDerivWithinAt
        exact hid.congr_of_eventuallyEq
          (hev.mono fun t ⟨ht, hn⟩ ↦ by dsimp; rw [(hval t ht).2, abs_of_neg hn]; ring)
          (by rw [(hval x hx).2, abs_of_neg hx_neg]; ring)
      convert hasGHDerivWithinAt_of_endpoints hlo hhi using 1; ext <;> norm_num
    · have hslopes : ∀ y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) \ {0},
          min (slope (fun t ↦ (f t).lo) 0 y) (slope (fun t ↦ (f t).hi) 0 y) = -1 ∧
          max (slope (fun t ↦ (f t).lo) 0 y) (slope (fun t ↦ (f t).hi) 0 y) = 1 := by
        intro y hy
        have hyn : y ≠ 0 := by simpa using hy.2
        rw [slope_def_field, slope_def_field, (hval y hy.1).1, (hval y hy.1).2,
          (hval 0 (by norm_num)).1, (hval 0 (by norm_num)).2, abs_zero, sub_zero, sub_zero,
          show (1 - |y|) - (1 - 0) = -|y| by ring]
        rcases lt_or_gt_of_ne hyn with hlt | hgt
        · rw [abs_of_neg hlt, show -y / y = -1 by field_simp [hyn],
            show -(-y) / y = 1 by field_simp [hyn]]
          constructor <;> norm_num
        · rw [abs_of_pos hgt, div_self hyn, show -y / y = -1 by field_simp [hyn]]
          constructor <;> norm_num
      refine ⟨?_, ?_⟩
      · simp_rw [ghSlope_lo_eq]
        exact tendsto_const_nhds.congr'
          (Eventually.mono self_mem_nhdsWithin fun y hy ↦ (hslopes y hy).1.symm)
      · simp_rw [ghSlope_hi_eq]
        exact tendsto_const_nhds.congr'
          (Eventually.mono self_mem_nhdsWithin fun y hy ↦ (hslopes y hy).2.symm)
    · have hev : ∀ᶠ t in 𝓝[Set.Icc (-1 / 4 : ℝ) (1 / 4)] x,
          t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ 0 < t :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos))
      have hlo : HasDerivWithinAt (fun t ↦ (f t).lo) 1 (Set.Icc (-1 / 4) (1 / 4)) x :=
        (hasDerivAt_id x).hasDerivWithinAt.congr_of_eventuallyEq
          (hev.mono fun t ⟨ht, hp⟩ ↦ (hval t ht).1.trans (abs_of_pos hp))
          ((hval x hx).1.trans (abs_of_pos hx_pos))
      have hhi : HasDerivWithinAt (fun t ↦ (f t).hi) (-1) (Set.Icc (-1 / 4) (1 / 4)) x := by
        have hid : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Icc (-1 / 4) (1 / 4)) x := by
          simpa using ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
        exact hid.congr_of_eventuallyEq
          (hev.mono fun t ⟨ht, hp⟩ ↦ by dsimp; rw [(hval t ht).2, abs_of_pos hp])
          (by rw [(hval x hx).2, abs_of_pos hx_pos])
      convert hasGHDerivWithinAt_of_endpoints hlo hhi using 1; ext <;> norm_num
  refine ⟨hval, hcont, hgh, fun hdiff ↦ ?_⟩
  have hlo_at : DifferentiableAt ℝ (fun t ↦ (f t).lo) 0 :=
    ((differentiableOn_ri_iff_endpoints.mp hdiff).1 0 (by norm_num)).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hev : (fun t ↦ (f t).lo) =ᶠ[𝓝 0] abs :=
    Eventually.mono (Icc_mem_nhds (by norm_num) (by norm_num)) fun t ht ↦ (hval t ht).1
  exact not_differentiableAt_abs_zero (hlo_at.congr_of_eventuallyEq hev.symm)

/-- Counterexample to Example `\label{ex4}` (L1474–1495): under Moore scalar multiplication
`[0, 1] ⊙ (1 - x^2 sin(1/x))`, `g_moore` exits `RI` on `ℝ` (attaining the degenerate singleton
`[0, 0]` by the intermediate value theorem on `[1 / 2, 6 / π]`), swaps endpoints at `x = 6 / π`,
and differs from the global new-scaled interval `s(x) • [0, 1]`. -/
theorem erratum_ex4_global_moore_scaling :
    let a : RI := ⟨0, 1, by norm_num⟩
    let s : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 1 - x ^ 2 * Real.sin x⁻¹
    let g_moore : ℝ → RealInterval := fun x ↦ RealInterval.smul (s x) a.toRealInterval
    (s (6 / Real.pi) < 0 ∧
      (g_moore (6 / Real.pi)).lo = s (6 / Real.pi) ∧
      (g_moore (6 / Real.pi)).hi = 0 ∧
      (s (6 / Real.pi) • a).toRealInterval ≠ g_moore (6 / Real.pi)) ∧
    (∃ x₀ ∈ Set.Icc (1 / 2 : ℝ) (6 / Real.pi),
      g_moore x₀ = RealInterval.singleton 0 ∧
      g_moore x₀ ∉ Set.range RI.toRealInterval) := by
  intro a s g_moore
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_ne : (6 / Real.pi : ℝ) ≠ 0 := by positivity
  have hs_eval : s (6 / Real.pi) = 1 - 18 / Real.pi ^ 2 := by
    have hval : s (6 / Real.pi) = 1 - (6 / Real.pi) ^ 2 * Real.sin (6 / Real.pi)⁻¹ := by
      simp [s, hx_ne]
    rw [hval, inv_div, show Real.pi / 6 = Real.pi / 6 by rfl, Real.sin_pi_div_six]
    ring
  have hs_neg : s (6 / Real.pi) < 0 := by
    rw [hs_eval]
    have hpi2 : Real.pi ^ 2 < 18 := by nlinarith
    rw [sub_lt_zero, one_lt_div (sq_pos_of_pos hpi_pos)]
    exact hpi2
  have hs_gt_neg1 : -1 < s (6 / Real.pi) := by
    rw [hs_eval]
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    linarith [show 18 / Real.pi ^ 2 < 2 by rw [div_lt_iff₀ (sq_pos_of_pos hpi_pos)]; linarith]
  have hglo : (g_moore (6 / Real.pi)).lo = s (6 / Real.pi) := by
    rw [show g_moore (6 / Real.pi) = RealInterval.smul (s (6 / Real.pi)) a.toRealInterval from rfl,
      RealInterval.smul_lo_of_nonpos hs_neg.le]
    simp [a]
  have hghi : (g_moore (6 / Real.pi)).hi = 0 := by
    rw [show g_moore (6 / Real.pi) = RealInterval.smul (s (6 / Real.pi)) a.toRealInterval from rfl,
      RealInterval.smul_hi_of_nonpos hs_neg.le]
    simp [a]
  have hneq : (s (6 / Real.pi) • a).toRealInterval ≠ g_moore (6 / Real.pi) := by
    intro h
    have hhi := congrArg RealInterval.hi h
    rw [RI.toRealInterval_hi, hghi, RI.hi_eq_c_add_w, RI.smul_c, RI.smul_w] at hhi
    have hac : a.c = 1 / 2 := by simp [a, RI.c_def]
    have haw : a.w = 1 / 2 := by simp [a, RI.w_def]
    have hpow : 1 < (1 / 2 : ℝ) ^ s (6 / Real.pi) := by
      have h2s_pos : 0 < (2 : ℝ) ^ s (6 / Real.pi) := Real.rpow_pos_of_pos (by norm_num) _
      have h2s_lt : (2 : ℝ) ^ s (6 / Real.pi) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hs_neg
      rw [one_div, Real.inv_rpow (by norm_num), inv_eq_one_div, one_lt_div h2s_pos]
      exact h2s_lt
    rw [hac, haw] at hhi
    linarith
  have hle_end : (1 / 2 : ℝ) ≤ 6 / Real.pi := by
    rw [le_div_iff₀ hpi_pos]; linarith
  have hs_half : 0 < s (1 / 2) := by
    have hval : s (1 / 2) = 1 - (1 / 2) ^ 2 * Real.sin (1 / 2 : ℝ)⁻¹ := by simp [s]
    rw [hval]
    nlinarith [Real.sin_le_one (1 / 2 : ℝ)⁻¹]
  have hs_cont : ContinuousOn s (Set.Icc (1 / 2 : ℝ) (6 / Real.pi)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 - x ^ 2 * Real.sin x⁻¹)
        (Set.Icc (1 / 2 : ℝ) (6 / Real.pi)) := by
      refine continuousOn_const.sub ((continuousOn_pow 2).mul ?_)
      refine Real.continuous_sin.comp_continuousOn ?_
      exact continuousOn_inv₀.mono fun x hx ↦
        ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1)
    exact hcont.congr fun x hx ↦ by
      simp [s, ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1)]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (s (6 / Real.pi)) (s (1 / 2)) := ⟨hs_neg.le, hs_half.le⟩
  obtain ⟨x₀, hx₀, hsx₀⟩ := intermediate_value_Icc' hle_end hs_cont h0_mem
  have hg₀ : g_moore x₀ = RealInterval.singleton 0 := by
    dsimp only [g_moore]
    rw [hsx₀]
    ext <;> simp
  exact ⟨⟨hs_neg, hglo, hghi, hneq⟩,
    ⟨x₀, hx₀, hg₀, hg₀ ▸ RI.singleton_notMem_range_toRealInterval 0⟩⟩

/-- Counterexample to Example `\label{e6}` (L1515): although `f_l(x) = -|x|`, `f_r(x) = |x| + 1`,
and `f` itself are all non-differentiable at `0`, `f` IS `gH`-differentiable at `0` with
`f'_{gH}(0) = [-1, 1]`. -/
theorem erratum_e6_gh_differentiable :
    let f : ℝ → RI := fun x ↦ ⟨-|x|, |x| + 1, by linarith [abs_nonneg x]⟩
    ¬ DifferentiableAt ℝ f 0 ∧
    ¬ DifferentiableAt ℝ (fun x ↦ (f x).lo) 0 ∧
    ¬ DifferentiableAt ℝ (fun x ↦ (f x).hi) 0 ∧
    HasGHDerivWithinAt f ⟨-1, 1, by norm_num⟩ Set.univ 0 := by
  intro f
  have hex := example_e6_abs
  refine ⟨hex.2.2.1, fun hlo ↦ ?_, fun hhi ↦ ?_, hex.2.2.2⟩
  · exact not_differentiableAt_abs_zero (by simpa [f] using hlo.neg)
  · exact not_differentiableAt_abs_zero (by simpa [f] using hhi.sub_const 1)

private lemma isRiemannIntegrableOn_of_bdd_closed_countable_support {φ : ℝ → ℝ} {S : Set ℝ}
    (hclosed : IsClosed S) (hcount : S.Countable) (hzero : ∀ t ∉ S, φ t = 0)
    {a b : ℝ} (C : ℝ) (hbdd : ∀ t ∈ Set.Icc a b, |φ t| ≤ C) :
    IsRiemannIntegrableOn φ a b := by
  refine isRiemannIntegrableOn_of_bdd_countable_not_continuousAt ⟨C, hbdd⟩ ?_
  refine hcount.mono fun z hz ↦ ?_
  by_contra hnz
  have hev : φ =ᶠ[𝓝 z] (0 : ℝ → ℝ) :=
    Eventually.mono (hclosed.isOpen_compl.mem_nhds hnz) fun t ht ↦ hzero t ht
  exact hz (continuousAt_const.congr hev.symm)

private lemma intervalIntegral_eq_zero_of_countable_support {g : ℝ → ℝ} {S : Set ℝ}
    (hS : S.Countable) (hg : ∀ t ∉ S, g t = 0) (a b : ℝ) :
    ∫ t in a..b, g t = 0 := by
  have hae : g =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun t ht ↦ by by_contra hnt; exact ht (hg t hnt))
      (hS.measure_zero volume)
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h)]
  simp

/-- Counterexample to Theorems `\label{TThem4.1}` (L1888) and `\label{DCT}` (L1920): a monotone
sequence `f_seq n` of interval Riemann integrable functions bounded between `0` and `⟨0, 2⟩`
converges pointwise on `[0, 1]` to the Dirichlet-type IVF `1_{ℚ}(t) • ⟨0, 2⟩`, with
`irIntegral (f_seq n) 0 1 = 0` for all `n`, yet the pointwise limit is not interval Riemann
integrable on `[0, 1]`. -/
theorem erratum_mct_dct_integrability :
    let u : RI := ⟨0, 2, by norm_num⟩
    let f : ℝ → RI := fun t ↦ (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ)) t • u
    ∃ f_seq : ℕ → ℝ → RI,
      (∀ n, IRIntegrableOn (f_seq n) 0 1) ∧
      IRIntegrableOn (fun _ ↦ (0 : RI)) 0 1 ∧
      IRIntegrableOn (fun _ ↦ u) 0 1 ∧
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≼ f_seq n t ∧ f_seq n t ≼ u) ∧
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, f_seq n t ≼ f_seq (n + 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ f_seq n t) atTop (𝓝 (f t))) ∧
      (∀ n, irIntegral (f_seq n) 0 1 = 0) ∧
      Tendsto (fun n ↦ irIntegral (f_seq n) 0 1) atTop (𝓝 0) ∧
      ¬ IRIntegrableOn f 0 1 := by
  classical
  intro u f
  have huc : u.c = 1 := by simp [u, RI.c_def]
  have huw : u.w = 1 := by simp [u, RI.w_def]
  let S : ℕ → Finset ℝ := fun n ↦ (Finset.range n).biUnion fun k ↦
    match Encodable.decode (α := ℚ) k with | none => ∅ | some q => {(q : ℝ)}
  let f_seq : ℕ → ℝ → RI := fun n t ↦ if t ∈ S n then u else 0
  have hS_mono : ∀ n t, t ∈ S n → t ∈ S (n + 1) := by
    intro n t ht
    simp only [S, Finset.mem_biUnion, Finset.mem_range] at ht ⊢
    obtain ⟨k, hk, htk⟩ := ht
    exact ⟨k, Nat.lt_succ_of_lt hk, htk⟩
  have hf_seq_int : ∀ n, IRIntegrableOn (f_seq n) 0 1 := fun n ↦ by
    rw [irIntegrableOn_iff_c_logw]
    refine ⟨isRiemannIntegrableOn_of_bdd_closed_countable_support (S n).finite_toSet.isClosed
        (S n).finite_toSet.countable (fun t ht ↦ by simp [f_seq, show t ∉ S n from ht]) 1
        (fun t _ ↦ by dsimp only [f_seq]; split_ifs <;> simp [huc]),
      (isRiemannIntegrableOn_zero 0 1).congr fun t _ ↦ by
        dsimp only [f_seq]; split_ifs <;> simp [huw]⟩
  have hf_seq_int0 : ∀ n, irIntegral (f_seq n) 0 1 = 0 := fun n ↦ by
    rw [irIntegral_eq_ofCR (by norm_num) (hf_seq_int n)]
    have hc0 : ∫ t in (0 : ℝ)..1, (f_seq n t).c = 0 :=
      intervalIntegral_eq_zero_of_countable_support (S n).finite_toSet.countable
        (fun t ht ↦ by simp [f_seq, show t ∉ S n from ht]) 0 1
    have hw0 : ∫ t in (0 : ℝ)..1, Real.log (f_seq n t).w = 0 := by
      have hfn : (fun t ↦ Real.log (f_seq n t).w) = fun _ ↦ (0 : ℝ) := by
        ext t; dsimp only [f_seq]; split_ifs <;> simp [huw]
      rw [hfn, intervalIntegral.integral_zero]
    apply RI.ext_cr <;> simp [hc0, hw0]
  refine ⟨f_seq, hf_seq_int, irIntegrableOn_of_continuousOn continuousOn_const,
    irIntegrableOn_of_continuousOn continuousOn_const, ?_, ?_, ?_, hf_seq_int0, ?_, ?_⟩
  · intro n t _; dsimp only [f_seq]; split_ifs
    · exact ⟨⟨by simp [huc], by simp [huw]⟩, RI.preceq_refl u⟩
    · exact ⟨RI.preceq_refl 0, ⟨by simp [huc], by simp [huw]⟩⟩
  · intro n t _; dsimp only [f_seq]; split_ifs with h1 h2 h2
    · exact RI.preceq_refl u
    · exact absurd (hS_mono n t h1) h2
    · exact ⟨by simp [huc], by simp [huw]⟩
    · exact RI.preceq_refl 0
  · intro t _
    by_cases ht : t ∈ Set.range ((↑) : ℚ → ℝ)
    · obtain ⟨q, rfl⟩ := ht
      rw [show f (q : ℝ) = u by simp [f]]
      refine tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨Encodable.encode q + 1, fun n hn ↦ ?_⟩)
      have hmem : (q : ℝ) ∈ S n := by
        simp only [S, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨Encodable.encode q, hn, by simp [Encodable.encodek]⟩
      simp [f_seq, hmem]
    · rw [show f t = 0 by simp [f, Set.indicator_of_notMem ht]]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot : t ∉ S n := fun hmem ↦ by
        simp only [S, Finset.mem_biUnion, Finset.mem_range] at hmem
        obtain ⟨k, _, htk⟩ := hmem
        cases hd : Encodable.decode (α := ℚ) k with
        | none => simp [hd] at htk
        | some q => simp only [hd, Finset.mem_singleton] at htk; exact ht ⟨q, htk.symm⟩
      simp [f_seq, hnot]
  · simp [hf_seq_int0]
  · intro hf
    have hc := (irIntegrableOn_iff_c_logw.mp hf).1 zero_lt_one
    have hdir : (fun x : Fin 1 → ℝ ↦ (f (x 0)).c) = BoxIntegral.dirichletBoxFun := by
      ext x
      rw [BoxIntegral.dirichletBoxFun_def]
      by_cases hx : ∃ q : ℚ, (q : ℝ) = x 0
      · obtain ⟨q, hq⟩ := hx
        have h1 : x 0 ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, hq⟩
        have h2 : x ∈ {y : Fin 1 → ℝ | ∃ q : ℚ, (q : ℝ) = y 0} := ⟨q, hq⟩
        simp [f, huc, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : x 0 ∉ Set.range ((↑) : ℚ → ℝ) := fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩
        have h2 : x ∉ {y : Fin 1 → ℝ | ∃ q : ℚ, (q : ℝ) = y 0} := fun h ↦ hx h
        simp [f, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hdir] at hc
    exact BoxIntegral.not_integrable_riemann_dirichletBoxFun hc

/-- Counterexample to Lemma `\label{L1.12.}` (backward direction, L1975) and Theorem `\label{L1.2}`
(L1990): `f(t, _) = if t = 1 / 2 then RI.ofCR 1 2 else 0` satisfies `(H₁)`–`(H₃)` on `[0, 1]`,
`x ≡ 0` is `C¹` and satisfies the integral equation on `[0, 1]` without solving the ODE, and in
fact no `y : ℝ → RI` satisfies `IsPrimitiveOn y (fun t ↦ f t (y t)) 0 1`. -/
theorem erratum_L1_12_and_L1_2 :
    let hval : RI := RI.ofCR 1 2 zero_lt_two
    let f : ℝ → RI → RI := fun t _ ↦ if t = 1 / 2 then hval else 0
    let g : ℝ → RI := fun _ ↦ 0
    let h : ℝ → RI := fun _ ↦ hval
    let x₀ : RI := 0
    let x : ℝ → RI := fun _ ↦ 0
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun y : RI ↦ f t y)) ∧
    (∀ y : ℝ → RI, IRIntegrableOn (fun t ↦ f t (y t)) 0 1) ∧
    (IRIntegrableOn g 0 1 ∧ IRIntegrableOn h 0 1 ∧
      ∀ y : ℝ → RI, ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≼ f t (y t) ∧ f t (y t) ≼ h t) ∧
    (IsPrimitiveOn x (fun _ ↦ 0) 0 1 ∧ ContinuousOn (fun _ : ℝ ↦ (0 : RI)) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x t = x₀ + irIntegral (fun s ↦ f s (x s)) 0 t) ∧
      ¬ IsPrimitiveOn x (fun t ↦ f t (x t)) 0 1) ∧
    (∀ y : ℝ → RI, ¬ IsPrimitiveOn y (fun t ↦ f t (y t)) 0 1) := by
  intro hval f g h x₀ x
  have h2 : ∀ y : ℝ → RI, IRIntegrableOn (fun t ↦ f t (y t)) 0 1 := fun y ↦ by
    rw [irIntegrableOn_iff_c_logw]
    refine ⟨isRiemannIntegrableOn_of_bdd_closed_countable_support isClosed_singleton
        (Set.countable_singleton (1 / 2 : ℝ))
        (fun t ht ↦ by dsimp only [f]; rw [ite_eq_right (show t ≠ 1 / 2 from ht), RI.zero_c]) 1
        (fun t _ ↦ by dsimp only [f]; split_ifs <;> simp [hval]),
      isRiemannIntegrableOn_of_bdd_closed_countable_support isClosed_singleton
        (Set.countable_singleton (1 / 2 : ℝ))
        (fun t ht ↦ by
          dsimp only [f]; rw [ite_eq_right (show t ≠ 1 / 2 from ht), RI.zero_w, Real.log_one])
        |Real.log 2| (fun t _ ↦ by dsimp only [f]; split_ifs <;> simp [hval])⟩
  have h3 : IRIntegrableOn g 0 1 ∧ IRIntegrableOn h 0 1 ∧
      ∀ y : ℝ → RI, ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≼ f t (y t) ∧ f t (y t) ≼ h t := by
    refine ⟨irIntegrableOn_of_continuousOn continuousOn_const,
      irIntegrableOn_of_continuousOn continuousOn_const, fun y t _ ↦ ?_⟩
    by_cases ht : t = 1 / 2 <;> simp only [f, ht, ↓reduceIte]
    · exact ⟨⟨by simp [g, hval], by simp [g, hval]⟩, RI.preceq_refl hval⟩
    · exact ⟨RI.preceq_refl 0, ⟨by simp [h, hval], by simp [h, hval]⟩⟩
  have h_int_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t = x₀ + irIntegral (fun s ↦ f s (x s)) 0 t := fun t ht ↦ by
    rw [irIntegral_eq_ofCR ht.1 ((h2 x).mono le_rfl ht.2)]
    have hc0 : ∫ s in (0 : ℝ)..t, (f s (x s)).c = 0 :=
      intervalIntegral_eq_zero_of_countable_support (Set.countable_singleton (1 / 2 : ℝ))
        (fun s hs ↦ by dsimp only [f]; rw [ite_eq_right (show s ≠ 1 / 2 from hs), RI.zero_c])
        0 t
    have hw0 : ∫ s in (0 : ℝ)..t, Real.log (f s (x s)).w = 0 :=
      intervalIntegral_eq_zero_of_countable_support (Set.countable_singleton (1 / 2 : ℝ))
        (fun s hs ↦ by
          dsimp only [f]; rw [ite_eq_right (show s ≠ 1 / 2 from hs), RI.zero_w, Real.log_one])
        0 t
    apply RI.ext_cr <;> simp [x, x₀, hc0, hw0]
  have hno : ∀ y : ℝ → RI, ¬ IsPrimitiveOn y (fun t ↦ f t (y t)) 0 1 := fun y hy ↦ by
    let gc : ℝ → ℝ := fun t ↦ (y t).c
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc_right (by norm_num)
    have hgc_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivWithinAt gc ((f t (y t)).c) (Set.Icc 0 (1 / 2)) t := fun t ht ↦
      ((hasDerivWithinAt_ri_iff_c_logw.mp (hy t (hsub ht))).1).mono hsub
    have hgc_diff : DifferentiableOn ℝ gc (Set.Icc 0 (1 / 2)) :=
      fun t ht ↦ (hgc_deriv t ht).differentiableWithinAt
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
    have hgc_zero : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
        derivWithin gc (Set.Icc 0 (1 / 2)) t = 0 := fun t ht ↦ by
      have hd := hgc_deriv t ⟨ht.1, ht.2.le⟩
      rw [show (f t (y t)).c = 0 by dsimp only [f]; rw [ite_eq_right ht.2.ne, RI.zero_c]] at hd
      exact hd.derivWithin (hud t ⟨ht.1, ht.2.le⟩)
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), gc t = gc 0 :=
      constant_of_derivWithin_zero hgc_diff hgc_zero
    have hd0 : HasDerivWithinAt gc 0 (Set.Icc 0 (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_const (1 / 2) (Set.Icc (0 : ℝ) (1 / 2)) (gc 0)).congr
        hconst (hconst (1 / 2) (by norm_num))
    have hd1 : HasDerivWithinAt gc 1 (Set.Icc 0 (1 / 2)) (1 / 2) := by
      simpa [f, hval] using hgc_deriv (1 / 2) (by norm_num)
    have heq : (0 : ℝ) = 1 :=
      (hd0.derivWithin (hud (1 / 2) (by norm_num))).symm.trans
        (hd1.derivWithin (hud (1 / 2) (by norm_num)))
    norm_num at heq
  exact ⟨fun _ _ ↦ continuous_const, h2, h3,
    ⟨fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) (0 : RI), continuousOn_const, h_int_eq,
      hno x⟩, hno⟩

/-- Counterexample to the norm bound assumed at L2009: `u ≼ v ≼ w` (and hence `u ≤ v ≤ w`) does
not imply `‖v‖ ≤ max ‖u‖ ‖w‖` (witnessed by `u = ⟨-1; 1⟩`, `v = ⟨-1; e⟩`, and `w = ⟨0; e⟩`,
where `max ‖u‖ ‖w‖ = 1 < √2 = ‖v‖`). -/
theorem erratum_norm_max_between :
    ∃ u v w : RI, u ≼ v ∧ v ≼ w ∧ u ≤ v ∧ v ≤ w ∧ max ‖u‖ ‖w‖ < ‖v‖ := by
  let u : RI := RI.ofCR (-1) 1 zero_lt_one
  let v : RI := RI.ofCR (-1) (Real.exp 1) (Real.exp_pos 1)
  let w : RI := RI.ofCR 0 (Real.exp 1) (Real.exp_pos 1)
  have huv : u ≼ v := ⟨by simp [u, v], by simp [u, v, Real.one_le_exp zero_le_one]⟩
  have hvw : v ≼ w := ⟨by simp [v, w], by simp [v, w]⟩
  have hu : ‖u‖ = 1 := by rw [RI.norm_eq_sqrt]; simp [u]
  have hw : ‖w‖ = 1 := by rw [RI.norm_eq_sqrt]; simp [w]
  have hv : ‖v‖ = Real.sqrt 2 := by rw [RI.norm_eq_sqrt]; simp [v]; norm_num
  refine ⟨u, v, w, huv, hvw, RI.preceq_le huv, RI.preceq_le hvw, ?_⟩
  rw [hu, hw, hv, max_self]
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- Counterexample to the `(H₃)` verification in Example `\label{e1}` (L2060): for
`f(t, y) = ([1, 2] * RI.ofReal t) / (1 + y ^ 2)`, the denominator `1 + y ^ 2` is always invertible
in `RI`, yet `0 ≼ f 1 y` fails for every `y : RI`, and `f 1 1 ≼ [1, 2] * RI.ofReal 1` also
fails. -/
theorem erratum_e1_H3 :
    let a : RI := ⟨1, 2, by norm_num⟩
    let f : ℝ → RI → RI := fun t y ↦ (a * RI.ofReal t) / (1 + y ^ 2)
    (∀ t : ℝ, ∀ y : RI, (RI.div? (a * RI.ofReal t) (1 + y ^ 2)).isSome) ∧
    (∀ y : RI, ¬ (0 ≼ f 1 y)) ∧
    (∃ y : RI, ¬ (f 1 y ≼ a * RI.ofReal 1)) := by
  intro a f
  have haw : a.w = 1 / 2 := by simp [a, RI.w_def]; norm_num
  have halw : Real.log a.w < 0 := by
    rw [haw, one_div, Real.log_inv]
    exact neg_neg_of_pos (Real.log_pos (by norm_num))
  have hden : ∀ y : RI, 0 < (1 + y ^ 2).c ∧ 0 < Real.log (1 + y ^ 2).w := fun y ↦
    ⟨by rw [RI.add_c, RI.one_c, RI.pow_c]; nlinarith [sq_nonneg y.c],
     by rw [RI.add_log_w, RI.one_log_w, RI.pow_log_w]; nlinarith [sq_nonneg (Real.log y.w)]⟩
  refine ⟨fun t y ↦ ?_, fun y hle ↦ ?_, ⟨1, fun hle ↦ ?_⟩⟩
  · have hw : (1 + y ^ 2).w ≠ 1 := fun hw1 ↦ by
      have h0 : Real.log (1 + y ^ 2).w = 0 := by rw [hw1, Real.log_one]
      linarith [(hden y).2]
    rw [show RI.div? (a * RI.ofReal t) (1 + y ^ 2) =
        some ((a * RI.ofReal t) / (1 + y ^ 2)) from ite_eq_left ⟨(hden y).1.ne', hw⟩]
    rfl
  · have hf_log : Real.log (f 1 y).w < 0 := by
      simp only [f, RI.ofReal_one, mul_one, RI.div_log_w]
      exact div_neg_of_neg_of_pos halw (hden y).2
    have hlog_nonneg : 0 ≤ Real.log (f 1 y).w := by
      simpa using Real.log_le_log zero_lt_one (by simpa using hle.2 : (1 : ℝ) ≤ (f 1 y).w)
    linarith
  · have hlog1 : Real.log (1 + (1 : RI) ^ 2).w = 2 := by
      rw [RI.add_log_w, RI.one_log_w, RI.pow_log_w, RI.one_log_w]; norm_num
    have hlog_lhs : Real.log (f 1 1).w = Real.log a.w / 2 := by
      simp only [f, RI.ofReal_one, mul_one, RI.div_log_w, hlog1]
    have hlog_rhs : Real.log (a * RI.ofReal 1).w = Real.log a.w := by simp
    have hle_log : Real.log (f 1 1).w ≤ Real.log (a * RI.ofReal 1).w :=
      Real.log_le_log (f 1 1).w_pos hle.2
    rw [hlog_lhs, hlog_rhs] at hle_log; linarith

end

end Papers.arxiv_2511_21696
