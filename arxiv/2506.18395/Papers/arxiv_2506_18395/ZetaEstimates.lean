module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Riemann Zeta Growth and Conditional Reciprocal Estimates

This module establishes the vertical-strip growth estimates for `riemannZeta`, conditional
polynomial bounds for `‖riemannZeta s‖⁻¹` and its removable-singularity continuations under
`RiemannHypothesis`, and the unconditional refutation of boundedness on the critical line.

## Main declarations

- `Papers.arxiv_2506_18395.exists_norm_riemannZeta_le_on_strip_one_le_im`: unconditional
  polynomial vertical-strip bound on `a ≤ Re s ≤ b` for `1 ≤ |Im s|`.
- `Papers.arxiv_2506_18395.exists_norm_riemannZeta_le_on_strip_ne_one`: unconditional
  polynomial vertical-strip bound on `a ≤ Re s ≤ b` when `1 ∉ [a, b]`.
- `Papers.arxiv_2506_18395.exists_norm_riemannZeta_le_of_neg_le_re`: functional-equation
  vertical-strip bound `‖ζ(s)‖ ≤ C * (1 + |Im s|) ^ (1 / 2 - Re s)` for `-1 ≤ a ≤ Re s ≤ b < 0`
  and `1 ≤ |Im s|`.
- `Papers.arxiv_2506_18395.riemannZeta_ne_zero_of_rh`,
  `Papers.arxiv_2506_18395.riemannZeta1_ne_zero_of_rh`: nonvanishing of `riemannZeta` and
  `riemannZeta₁` on `Re s > 1 / 2` under `RiemannHypothesis`.
- `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_rh`: conditional polynomial bound
  on `‖riemannZeta s‖⁻¹` for `σ₀ ≤ Re s`, `1 ≤ |Im s|` (`σ₀ > 1 / 2`), via holomorphic
  logarithms and the Borel–Carathéodory theorem.
- `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_rh_strip`: conditional polynomial
  bound on `‖riemannZeta s‖⁻¹` on `a ≤ Re s ≤ b` when `1 / 2 < a` and `1 ∉ [a, b]`.
- `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_rh_ge`: conditional polynomial
  bound on `‖riemannZeta s‖⁻¹` on `σ₀ ≤ Re s` and `s ≠ 1` (`σ₀ > 1 / 2`).
- `Papers.arxiv_2506_18395.differentiable_dslope_riemannZeta₁`,
  `Papers.arxiv_2506_18395.riemannZeta_eq_inv_sub_add_dslope`: entire simple-pole decomposition
  of `riemannZeta` via `dslope riemannZeta₁ 1`.
- `Papers.arxiv_2506_18395.invRiemannZetaAnalytic`,
  `Papers.arxiv_2506_18395.invRiemannZetaAnalytic_def`,
  `Papers.arxiv_2506_18395.invRiemannZetaAnalytic_one`,
  `Papers.arxiv_2506_18395.invRiemannZetaAnalytic_eq_inv`,
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic_of_rh`,
  `Papers.arxiv_2506_18395.exists_norm_invRiemannZetaAnalytic_le_of_rh_ge`: holomorphic
  continuation and conditional polynomial bound for `1 / ζ(w)` across `w = 1`.
- `Papers.arxiv_2506_18395.negZetaRatio`, `Papers.arxiv_2506_18395.negZetaRatio_def`,
  `Papers.arxiv_2506_18395.negZetaRatio_one`, `Papers.arxiv_2506_18395.negZetaRatio_eq`,
  `Papers.arxiv_2506_18395.differentiableOn_negZetaRatio_of_rh`,
  `Papers.arxiv_2506_18395.exists_norm_negZetaRatio_le_of_rh_strip`: holomorphic continuation
  and conditional polynomial strip bound for `ζ(2 - s) / ζ(s)` across `s = 1`.
- `Papers.arxiv_2506_18395.not_bounded_riemannZeta_half`: unconditional proof in Lean with
  standard axioms that `‖ζ(1 / 2 + i t)‖` is unbounded for `1 ≤ |t|`.

## Source correspondence

- `main.tex` (`arXiv:2506.18395v3`), Section 3 (Subsections 3.2–3.4,
  `\label{discussion}`): unconditional vertical-strip bounds, the functional-equation estimate in
  Subsection 3.2 (eq. (3.2), `main.tex:295-299`), and the conditional reciprocal estimate under
  `RiemannHypothesis` (replacing the sub-polynomial Titchmarsh bound with a polynomial bound
  sufficient for rapid-decay Mellin contour integrals).

## Formalization notes

- In Subsection 3.2 of `main.tex` (`arXiv:2506.18395v3`, eq. (3.2),
  lines 295–299), the functional-equation bound for `|ζ(σ + i t)|` is stated for `-1 ≤ σ ≤ 1 / 2`
  with the factor `|ζ(1 - σ)|`. At `σ = 0` this evaluates `ζ` at its pole `1`, and for
  `0 < σ ≤ 1 / 2` the factor `|ζ(1 - σ - i t)|` is not bounded uniformly in `t` by `|ζ(1 - σ)|`.
  Here `exists_norm_riemannZeta_le_of_neg_le_re` proves the bound on `-1 ≤ a ≤ σ ≤ b < 0`, which
  suffices for the paper's application at `σ = -1 / 2 + ε`, while `not_bounded_riemannZeta_half`
  refutes boundedness at `σ = 1 / 2` under standard Lean axioms.
-/

public section

open Complex Real Set Metric
open scoped Topology

namespace Papers.arxiv_2506_18395

/-- Unconditional polynomial vertical-strip growth bound for `riemannZeta` on `a ≤ Re s ≤ b`
with `1 ≤ |Im s|`. -/
theorem exists_norm_riemannZeta_le_on_strip_one_le_im (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A :=
  RiemannZeta.exists_norm_riemannZeta_le_on_strip a b

/-- Unconditional polynomial vertical-strip growth bound for `riemannZeta` on `a ≤ Re s ≤ b`
whenever `1 ∉ [a, b]`. -/
theorem exists_norm_riemannZeta_le_on_strip_ne_one {a b : ℝ} (h1 : (1 : ℝ) ∉ Set.Icc a b) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A, hC₁, hA, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip a b
  have hK : IsCompact (Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn riemannZeta (Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1) := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    have hs1 : s ≠ 1 := fun h ↦ h1 (by simpa [h] using hs.1)
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set C : ℝ := max C₁ M₀
  refine ⟨C, A, lt_of_lt_of_le hC₁ (le_max_left _ _), hA, fun s hsa hsb ↦ ?_⟩
  by_cases him : 1 ≤ |s.im|
  · calc ‖riemannZeta s‖ ≤ C₁ * (1 + |s.im|) ^ A := hstrip s hsa hsb him
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr; exact le_max_left _ _
  · push Not at him
    have hmem : s ∈ Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hsa, hsb⟩, abs_le.mp him.le⟩
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    have hrpow : 1 ≤ (1 + |s.im|) ^ A := Real.one_le_rpow hbase hA
    calc ‖riemannZeta s‖ ≤ M₀ := hM₀ s hmem
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr

/-- Functional-equation vertical-strip growth bound for `riemannZeta` on `-1 ≤ a ≤ Re s ≤ b < 0`
with `1 ≤ |Im s|`: `‖riemannZeta s‖ ≤ C * (1 + |Im s|) ^ (1 / 2 - Re s)`. -/
theorem exists_norm_riemannZeta_le_of_neg_le_re {a b : ℝ} (ha : -1 ≤ a) (hb : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (1 / 2 - s.re) := by
  obtain ⟨Cχ, hCχ, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 2) (by norm_num)
  have hnegb : 0 < -b := neg_pos.mpr hb
  have hfactor_pos : 0 < 1 + 1 / (-b) := by positivity
  refine ⟨Cχ * (1 + 1 / (-b)), mul_pos hCχ hfactor_pos, fun s hsa hsb him ↦ ?_⟩
  set w : ℂ := 1 - s
  have hw_re_lo : 1 - b ≤ w.re := by simp [w]; linarith
  have hw_gt1 : 1 < w.re := by linarith
  have hw_half : (1 / 2 : ℝ) ≤ w.re := by linarith
  have hw_re_hi : w.re ≤ 2 := by simp [w]; linarith
  have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne_one : w ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    rw [one_re] at this
    linarith
  have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
  rw [show 1 - w = s by simp [w]] at hfe
  have hχ_bd := hχ w hw_half hw_re_hi
  have hw_im : |w.im| = |s.im| := by simp [w]
  have hw_exp : w.re - 1 / 2 = 1 / 2 - s.re := by simp [w]; ring
  rw [hw_im, hw_exp] at hχ_bd
  have hζ_bd : ‖riemannZeta w‖ ≤ 1 + 1 / (-b) := by
    refine (RiemannZeta.norm_riemannZeta_le_one_add_inv hw_gt1).trans ?_
    have hre_sub : -b ≤ w.re - 1 := by linarith
    gcongr
  rw [hfe, norm_mul]
  calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
        ‖riemannZeta w‖
      ≤ (Cχ * (1 + |s.im|) ^ (1 / 2 - s.re)) * (1 + 1 / (-b)) := by gcongr
    _ = Cχ * (1 + 1 / (-b)) * (1 + |s.im|) ^ (1 / 2 - s.re) := by ring

/-- Assuming `RiemannHypothesis`, `riemannZeta` has no zeros on the open half-plane
`1 / 2 < Re s`. -/
theorem riemannZeta_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro hζ
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1 hζ
  · have hne1 : s ≠ 1 := fun h ↦ hs1 (by simp [h])
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hhalf := hRH s hζ htriv hne1
    linarith

/-- Borel–Carathéodory reciprocal bound for `riemannZeta` on `σ₀ ≤ Re s < 2` and `3 < |Im s|`
assuming `RiemannHypothesis`, using a holomorphic logarithm on a disc centred at `2 + Im s * I`. -/
private lemma inv_norm_riemannZeta_le_of_rh_large_im (hRH : RiemannHypothesis)
    {σ₀ C₁ A₁ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁)
    (hstrip : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 7 / 2 → 1 ≤ |w.im| →
      ‖riemannZeta w‖ ≤ C₁ * (1 + |w.im|) ^ A₁)
    {s : ℂ} (hsσ : σ₀ ≤ s.re) (hs2 : s.re < 2) (him : 3 < |s.im|) :
    ‖riemannZeta s‖⁻¹ ≤ 4 * (1 + |s.im|) ^
      (6 * (Real.log (max 1 (4 * C₁ * 2 ^ A₁)) + A₁ + 1) / min (σ₀ - 1 / 2) (1 / 2)) := by
  set δ : ℝ := min (σ₀ - 1 / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hσ₀) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_σ : δ ≤ σ₀ - 1 / 2 := min_le_left _ _
  set R : ℝ := 3 / 2 - δ / 2
  set R' : ℝ := 3 / 2 - δ / 4
  set r : ℝ := 3 / 2 - δ
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR'_pos : 0 < R' := by dsimp only [R']; linarith
  have hR_lt_R' : R < R' := by dsimp only [R, R']; linarith
  have hr_lt_R : r < R := by dsimp only [r, R]; linarith
  have _hr_le : r ≤ 3 / 2 := by dsimp only [r]; linarith
  have hR'_lt : R' < 3 / 2 := by dsimp only [R']; linarith
  set s₀ : ℂ := (2 : ℂ) + (s.im : ℂ) * I
  have hs₀_re : s₀.re = 2 := by simp [s₀]
  have _hs₀_im : s₀.im = s.im := by simp [s₀]
  have hball_geom : ∀ w ∈ ball s₀ R',
      1 / 2 < w.re ∧ w.re ≤ 7 / 2 ∧ 1 ≤ |w.im| ∧ 1 + |w.im| ≤ 2 * (1 + |s.im|) := by
    intro w hw
    have hdist : ‖w - s₀‖ < R' := by simpa only [mem_ball, dist_eq_norm] using hw
    have hre_diff : |w.re - 2| < R' := by
      have h := (Complex.abs_re_le_norm (w - s₀)).trans_lt hdist
      simpa only [s₀, sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero] using h
    have him_diff : |w.im - s.im| < R' := by
      have h := (Complex.abs_im_le_norm (w - s₀)).trans_lt hdist
      simpa only [s₀, sub_im, add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero, zero_add] using h
    have hre_abs := abs_lt.mp hre_diff
    have _him_abs := abs_lt.mp him_diff
    have hw_re_gt : 1 / 2 < w.re := by dsimp only [R'] at hre_abs; linarith
    have hw_re_hi : w.re ≤ 7 / 2 := by linarith
    have hw_im_ge : 1 ≤ |w.im| := by
      have := abs_sub_abs_le_abs_sub s.im w.im
      rw [abs_sub_comm] at this
      linarith
    have hw_im_hi : 1 + |w.im| ≤ 2 * (1 + |s.im|) := by
      have := abs_sub_abs_le_abs_sub w.im s.im
      linarith
    exact ⟨hw_re_gt, hw_re_hi, hw_im_ge, hw_im_hi⟩
  have hsc : IsSimplyConnected (ball s₀ R') := by
    have : ContractibleSpace (ball s₀ R') := Metric.contractibleSpace_ball hR'_pos
    exact SimplyConnectedSpace.ofContractible _
  have hdiff : DifferentiableOn ℂ riemannZeta (ball s₀ R') := by
    intro w hw
    have hw1 : w ≠ 1 := fun h ↦ by
      have hge := (hball_geom w hw).2.2.1
      rw [h, one_im, abs_zero] at hge
      linarith
    exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
  have hne0 : (0 : ℂ) ∉ riemannZeta '' ball s₀ R' := by
    rintro ⟨w, hw, hw0⟩
    exact riemannZeta_ne_zero_of_rh hRH (hball_geom w hw).1 hw0
  obtain ⟨g, hgd, hgeq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hdiff hne0
  set f : ℂ → ℂ := fun z ↦ g (s₀ + z) - g s₀
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) R) := by
    intro z hz
    have hz_ball : s₀ + z ∈ ball s₀ R' := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hz).trans hR_lt_R'
    have hcomp : DifferentiableAt ℂ (fun u ↦ g (s₀ + u)) z :=
      ((hgd _ hz_ball).differentiableAt (isOpen_ball.mem_nhds hz_ball)).comp z
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (g s₀)).differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  set C₂ : ℝ := max 1 (4 * C₁ * 2 ^ A₁)
  have hC₂_ge : 1 ≤ C₂ := le_max_left _ _
  set K₁ : ℝ := Real.log C₂ + A₁ + 1
  set M : ℝ := K₁ * Real.log (1 + |s.im|)
  have hlog_gt1 : 1 < Real.log (1 + |s.im|) := by
    have hexp4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 : 1 < Real.log 4 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
    exact h1.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hM_pos : 0 < M := by
    have hlogC₂ : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂_ge
    have hK₁ : 0 < K₁ := by dsimp only [K₁]; linarith
    exact mul_pos hK₁ (by linarith)
  have hf_re : Set.MapsTo f (ball (0 : ℂ) R) {z | z.re ≤ M} := by
    intro z hz
    have hw_ball : s₀ + z ∈ ball s₀ R' := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hz).trans hR_lt_R'
    obtain ⟨hw_re, hw_re_hi, hw_im_ge, hw_im_hi⟩ := hball_geom (s₀ + z) hw_ball
    have hs₀_ball : s₀ ∈ ball s₀ R' := mem_ball_self hR'_pos
    have hexp_eq : Real.exp (f z).re = ‖riemannZeta (s₀ + z)‖ / ‖riemannZeta s₀‖ := by
      rw [← Complex.norm_exp]
      dsimp only [f]
      rw [Complex.exp_sub, show Complex.exp (g (s₀ + z)) = riemannZeta (s₀ + z) from hgeq hw_ball,
        show Complex.exp (g s₀) = riemannZeta s₀ from hgeq hs₀_ball, norm_div]
    have hs₀_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta s₀‖ :=
      RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hs₀_re])
    have hw_bd : ‖riemannZeta (s₀ + z)‖ ≤ (C₁ * 2 ^ A₁) * (1 + |s.im|) ^ A₁ := by
      calc ‖riemannZeta (s₀ + z)‖ ≤ C₁ * (1 + |(s₀ + z).im|) ^ A₁ :=
            hstrip _ hw_re.le hw_re_hi hw_im_ge
        _ ≤ C₁ * (2 * (1 + |s.im|)) ^ A₁ := by
            gcongr
        _ = (C₁ * 2 ^ A₁) * (1 + |s.im|) ^ A₁ := by
            rw [Real.mul_rpow zero_le_two (by positivity)]; ring
    have hratio : ‖riemannZeta (s₀ + z)‖ / ‖riemannZeta s₀‖ ≤ C₂ * (1 + |s.im|) ^ A₁ := by
      calc ‖riemannZeta (s₀ + z)‖ / ‖riemannZeta s₀‖
          ≤ ((C₁ * 2 ^ A₁) * (1 + |s.im|) ^ A₁) / (1 / 4) :=
            div_le_div₀ (by positivity) hw_bd (by norm_num) hs₀_ge
        _ = (4 * C₁ * 2 ^ A₁) * (1 + |s.im|) ^ A₁ := by ring
        _ ≤ C₂ * (1 + |s.im|) ^ A₁ := by gcongr; exact le_max_right _ _
    rw [mem_ofPred_eq, ← Real.log_exp (f z).re, hexp_eq]
    have hlog_le := Real.log_le_log (by rw [← hexp_eq]; exact Real.exp_pos _) hratio
    have hC₂_pos : 0 < C₂ := by positivity
    have h1s_pos : 0 < 1 + |s.im| := by positivity
    rw [Real.log_mul hC₂_pos.ne' (Real.rpow_pos_of_pos h1s_pos _).ne',
      Real.log_rpow h1s_pos] at hlog_le
    have hlogC₂ : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂_ge
    have hstep : Real.log C₂ ≤ Real.log C₂ * Real.log (1 + |s.im|) :=
      le_mul_of_one_le_right hlogC₂ hlog_gt1.le
    calc Real.log (‖riemannZeta (s₀ + z)‖ / ‖riemannZeta s₀‖)
        ≤ Real.log C₂ + A₁ * Real.log (1 + |s.im|) := hlog_le
      _ ≤ (Real.log C₂ + A₁ + 1) * Real.log (1 + |s.im|) := by nlinarith
  have hss0_eq : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₀]
  have hss0_norm : ‖s - s₀‖ = 2 - s.re := by
    rw [hss0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hss0_le_r : ‖s - s₀‖ ≤ r := by
    rw [hss0_norm]
    dsimp only [r]
    linarith
  have hss0_ball : s - s₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact hss0_le_r.trans_lt hr_lt_R
  have hs_ball : s ∈ ball s₀ R' := by
    rw [mem_ball, dist_eq_norm]
    exact hss0_le_r.trans_lt (hr_lt_R.trans hR_lt_R')
  have hbc := Complex.borelCaratheodory_zero hM_pos hfd hf_re hR_pos hss0_ball hf0
  have hR_sub : δ / 2 ≤ R - ‖s - s₀‖ := by dsimp only [R] at *; linarith
  have hf_bd : ‖g s - g s₀‖ ≤ (6 * K₁ / δ) * Real.log (1 + |s.im|) := by
    have hfs : f (s - s₀) = g s - g s₀ := by simp [f]
    rw [← hfs]
    calc ‖f (s - s₀)‖ ≤ 2 * M * ‖s - s₀‖ / (R - ‖s - s₀‖) := hbc
      _ ≤ 2 * M * (3 / 2) / (δ / 2) :=
            div_le_div₀ (by positivity) (by gcongr; linarith) (by positivity) hR_sub
      _ = (6 * K₁ / δ) * Real.log (1 + |s.im|) := by dsimp only [M]; field_simp; ring
  have hs_exp : Complex.exp (g s) = riemannZeta s := hgeq hs_ball
  have hs₀_exp : Complex.exp (g s₀) = riemannZeta s₀ := hgeq (mem_ball_self hR'_pos)
  have hs_inv : ‖riemannZeta s‖⁻¹ = Real.exp (-(g s).re) := by
    rw [← hs_exp, Complex.norm_exp, ← Real.exp_neg]
  have hs₀_inv : ‖riemannZeta s₀‖⁻¹ = Real.exp (-(g s₀).re) := by
    rw [← hs₀_exp, Complex.norm_exp, ← Real.exp_neg]
  have hs₀_inv_le : Real.exp (-(g s₀).re) ≤ 4 := by
    rw [← hs₀_inv]
    exact RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re (by rw [hs₀_re])
  have hre_diff : (g s₀).re - (g s).re ≤ (6 * K₁ / δ) * Real.log (1 + |s.im|) := by
    calc (g s₀).re - (g s).re = -(g s - g s₀).re := by simp
      _ ≤ |(g s - g s₀).re| := neg_le_abs _
      _ ≤ ‖g s - g s₀‖ := Complex.abs_re_le_norm _
      _ ≤ (6 * K₁ / δ) * Real.log (1 + |s.im|) := hf_bd
  rw [hs_inv, show -(g s).re = -(g s₀).re + ((g s₀).re - (g s).re) by ring, Real.exp_add]
  calc Real.exp (-(g s₀).re) * Real.exp ((g s₀).re - (g s).re)
      ≤ 4 * Real.exp ((6 * K₁ / δ) * Real.log (1 + |s.im|)) := by
        gcongr
    _ = 4 * (1 + |s.im|) ^ (6 * K₁ / δ) := by
        rw [mul_comm (6 * K₁ / δ), ← Real.rpow_def_of_pos (by positivity)]

/-- Conditional polynomial growth bound for `‖riemannZeta s‖⁻¹` on `σ₀ ≤ Re s` and `1 ≤ |Im s|`
for any `σ₀ > 1 / 2`, assuming `RiemannHypothesis`. -/
theorem exists_inv_norm_riemannZeta_le_of_rh (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, σ₀ ≤ s.re → 1 ≤ |s.im| → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) (7 / 2)
  have hK₀ : IsCompact (Set.Icc σ₀ 2 ×ℂ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 3)) :=
    isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  have hcont₀ : ContinuousOn (fun z : ℂ ↦ ‖riemannZeta z‖⁻¹)
      (Set.Icc σ₀ 2 ×ℂ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 3)) := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hz_re : 1 / 2 < z.re := lt_of_lt_of_le hσ₀ hz.1.1
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_im] at hz
      rcases hz.2 with hneg | hpos
      · linarith [hneg.2]
      · linarith [hpos.1]
    have hζ_ne : ‖riemannZeta z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_rh hRH hz_re)
    exact ((differentiableAt_riemannZeta hz1).continuousAt.norm.inv₀ hζ_ne).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK₀.exists_bound_of_continuousOn hcont₀
  set δ : ℝ := min (σ₀ - 1 / 2) (1 / 2)
  have _hδ_pos : 0 < δ := lt_min (sub_pos.mpr hσ₀) (by norm_num)
  set K₁ : ℝ := Real.log (max 1 (4 * C₁ * 2 ^ A₁)) + A₁ + 1
  have hK₁_pos : 0 < K₁ := by
    have : 0 ≤ Real.log (max 1 (4 * C₁ * 2 ^ A₁)) := Real.log_nonneg (le_max_left _ _)
    dsimp only [K₁]; linarith
  set A : ℝ := 6 * K₁ / δ
  have hA_nn : 0 ≤ A := by positivity
  set C : ℝ := max 4 M₀
  refine ⟨C, A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), hA_nn, fun s hsσ him ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow : 1 ≤ (1 + |s.im|) ^ A := Real.one_le_rpow hbase hA_nn
  by_cases hs2 : 2 ≤ s.re
  · calc ‖riemannZeta s‖⁻¹ ≤ 4 := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re hs2
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr
  · push Not at hs2
    by_cases him3 : |s.im| ≤ 3
    · have him_mem : s.im ∈ Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 3 := by
        rcases le_or_gt 0 s.im with hnn | hneg
        · right
          rw [abs_of_nonneg hnn] at him him3
          exact ⟨him, him3⟩
        · left
          rw [abs_of_neg hneg] at him him3
          exact ⟨by linarith, by linarith⟩
      have hmem : s ∈ Set.Icc σ₀ 2 ×ℂ (Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 3) := by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨hsσ, hs2.le⟩, him_mem⟩
      have hbd := hM₀ s hmem
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hbd
      calc ‖riemannZeta s‖⁻¹ ≤ M₀ := hbd
        _ ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one _).symm
        _ ≤ C * (1 + |s.im|) ^ A := by gcongr
    · push Not at him3
      have hlg := inv_norm_riemannZeta_le_of_rh_large_im hRH hσ₀ hC₁ hA₁ hstrip hsσ hs2 him3
      calc ‖riemannZeta s‖⁻¹ ≤ 4 * (1 + |s.im|) ^ A := hlg
        _ ≤ C * (1 + |s.im|) ^ A := by gcongr; exact le_max_left _ _

/-- Conditional polynomial growth bound for `‖riemannZeta s‖⁻¹` on `σ₀ ≤ Re s` and `s ≠ 1` for
any `σ₀ > 1 / 2`, assuming `RiemannHypothesis`. -/
theorem exists_inv_norm_riemannZeta_le_of_rh_ge (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s ≠ 1 → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A, hC₁, hA, hrh⟩ := exists_inv_norm_riemannZeta_le_of_rh hRH hσ₀
  have hK : IsCompact (Set.Icc σ₀ 2 ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - 1) / riemannZeta₁ z)
      (Set.Icc σ₀ 2 ×ℂ Set.Icc (-1 : ℝ) 1) := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hz_re : 1 / 2 < z.re := lt_of_lt_of_le hσ₀ hz.1.1
    have hζ₁_ne : riemannZeta₁ z ≠ 0 := by
      by_cases hz1 : z = 1
      · simp [hz1]
      · have heq : riemannZeta₁ z = (z - 1) * riemannZeta z := by
          rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1),
            one_mul]
        rw [heq]
        exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_rh hRH hz_re)
    exact ((continuousAt_id.sub continuousAt_const).div
      differentiable_riemannZeta₁.continuous.continuousAt hζ₁_ne).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set C : ℝ := max (max C₁ 4) M₀
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, A, hC_pos, hA, fun s hsσ hs1 ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow : 1 ≤ (1 + |s.im|) ^ A := Real.one_le_rpow hbase hA
  by_cases him : 1 ≤ |s.im|
  · calc ‖riemannZeta s‖⁻¹ ≤ C₁ * (1 + |s.im|) ^ A := hrh s hsσ him
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  · push Not at him
    by_cases hs2 : 2 ≤ s.re
    · calc ‖riemannZeta s‖⁻¹ ≤ 4 := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re hs2
        _ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        _ = C * 1 := (mul_one _).symm
        _ ≤ C * (1 + |s.im|) ^ A := by gcongr
    · push Not at hs2
      have hmem : s ∈ Set.Icc σ₀ 2 ×ℂ Set.Icc (-1 : ℝ) 1 := by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨hsσ, hs2.le⟩, abs_le.mp him.le⟩
      have heq_norm : ‖riemannZeta s‖⁻¹ = ‖(s - 1) / riemannZeta₁ s‖ := by
        rw [riemannZeta_eq_inv_sub_mul hs1, norm_div, norm_mul, norm_inv, mul_inv, inv_inv,
          div_eq_inv_mul, mul_comm]
      calc ‖riemannZeta s‖⁻¹ = ‖(s - 1) / riemannZeta₁ s‖ := heq_norm
        _ ≤ M₀ := hM₀ s hmem
        _ ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one _).symm
        _ ≤ C * (1 + |s.im|) ^ A := by gcongr

/-- Conditional polynomial growth bound for `‖riemannZeta s‖⁻¹` on any vertical strip
`a ≤ Re s ≤ b` with `1 / 2 < a` and `1 ∉ [a, b]`, assuming `RiemannHypothesis`. -/
theorem exists_inv_norm_riemannZeta_le_of_rh_strip (hRH : RiemannHypothesis)
    {a b : ℝ} (ha : 1 / 2 < a) (h1 : (1 : ℝ) ∉ Set.Icc a b) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C, A, hC, hA, hge⟩ := exists_inv_norm_riemannZeta_le_of_rh_ge hRH ha
  refine ⟨C, A, hC, hA, fun s hsa hsb ↦ ?_⟩
  have hs1 : s ≠ 1 := fun h ↦
    h1 ⟨by rw [← one_re, ← h]; exact hsa, by rw [← one_re, ← h]; exact hsb⟩
  exact hge s hsa hs1

/-! ### Simple-pole decomposition and removable-singularity continuations -/

/-- Assuming `RiemannHypothesis`, the desingularized zeta function `riemannZeta₁` has no zeros on
the open half-plane `1 / 2 < Re s`. -/
theorem riemannZeta1_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · simp [hs1]
  · have heq : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
        one_mul]
    rw [heq]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_rh hRH hs)

/-- The shifted remainder `dslope riemannZeta₁ 1` in `ζ(w) = (w - 1)⁻¹ + dslope riemannZeta₁ 1 w`
is an entire function. -/
theorem differentiable_dslope_riemannZeta₁ : Differentiable ℂ (dslope riemannZeta₁ 1) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  exact differentiable_riemannZeta₁.differentiableOn

/-- Simple-pole decomposition of `riemannZeta` away from `w = 1` via `dslope riemannZeta₁ 1`. -/
theorem riemannZeta_eq_inv_sub_add_dslope {w : ℂ} (hw : w ≠ 1) :
    riemannZeta w = (w - 1)⁻¹ + dslope riemannZeta₁ 1 w := by
  rw [dslope_of_ne _ hw, slope_def_field, riemannZeta₁_one, riemannZeta_eq_inv_sub_mul hw,
    div_eq_mul_inv]
  ring

/-- Holomorphic continuation of `1 / ζ(w)` across the simple pole at `w = 1`, vanishing at `1`. -/
@[expose] noncomputable def invRiemannZetaAnalytic (w : ℂ) : ℂ :=
  (w - 1) / riemannZeta₁ w

/-- Definitional unfolding of `invRiemannZetaAnalytic`. -/
theorem invRiemannZetaAnalytic_def (w : ℂ) :
    invRiemannZetaAnalytic w = (w - 1) / riemannZeta₁ w := rfl

/-- At the simple pole `w = 1` of `ζ`, the continuation of `1 / ζ` vanishes. -/
@[simp]
theorem invRiemannZetaAnalytic_one : invRiemannZetaAnalytic 1 = 0 := by
  simp [invRiemannZetaAnalytic]

/-- Away from `w = 1`, `invRiemannZetaAnalytic w` agrees with `(riemannZeta w)⁻¹`. -/
theorem invRiemannZetaAnalytic_eq_inv {w : ℂ} (hw : w ≠ 1) :
    invRiemannZetaAnalytic w = (riemannZeta w)⁻¹ := by
  rw [invRiemannZetaAnalytic, riemannZeta_eq_inv_sub_mul hw, mul_inv, inv_inv, div_eq_mul_inv]

/-- Assuming `RiemannHypothesis`, `invRiemannZetaAnalytic` is holomorphic on `1 / 2 < Re w`. -/
theorem differentiableOn_invRiemannZetaAnalytic_of_rh (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invRiemannZetaAnalytic {w : ℂ | 1 / 2 < w.re} := by
  have hfun : invRiemannZetaAnalytic = fun z : ℂ ↦ (z - 1) / riemannZeta₁ z :=
    funext invRiemannZetaAnalytic_def
  rw [hfun]
  intro w hw
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1) / riemannZeta₁ z) w :=
    (differentiableAt_id.sub (differentiableAt_const 1)).div
      differentiable_riemannZeta₁.differentiableAt (riemannZeta1_ne_zero_of_rh hRH hw)
  exact hd.differentiableWithinAt

/-- Assuming `RiemannHypothesis`, `invRiemannZetaAnalytic` satisfies a polynomial vertical bound on
`σ₀ ≤ Re w` for any `σ₀ > 1 / 2`, including across `w = 1`. -/
theorem exists_norm_invRiemannZetaAnalytic_le_of_rh_ge (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ w : ℂ, σ₀ ≤ w.re → ‖invRiemannZetaAnalytic w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨C, A, hC, hA, hge⟩ := exists_inv_norm_riemannZeta_le_of_rh_ge hRH hσ₀
  refine ⟨C, A, hC, hA, fun w hw ↦ ?_⟩
  by_cases hw1 : w = 1
  · subst hw1
    simp only [invRiemannZetaAnalytic_one, norm_zero]
    positivity
  · rw [invRiemannZetaAnalytic_eq_inv hw1, norm_inv]
    exact hge w hw hw1

/-- Holomorphic continuation of `ζ(2 - s) / ζ(s)` across `s = 1`, taking value `-1` at `1`. -/
@[expose] noncomputable def negZetaRatio (s : ℂ) : ℂ :=
  -riemannZeta₁ (2 - s) / riemannZeta₁ s

/-- Definitional unfolding of `negZetaRatio`. -/
theorem negZetaRatio_def (s : ℂ) :
    negZetaRatio s = -riemannZeta₁ (2 - s) / riemannZeta₁ s := rfl

/-- At `s = 1`, `negZetaRatio 1 = -1`. -/
@[simp]
theorem negZetaRatio_one : negZetaRatio 1 = -1 := by
  simp [negZetaRatio, show (2 : ℂ) - 1 = 1 by norm_num]

/-- Away from `s = 1`, `riemannZeta (2 - s) / riemannZeta s = negZetaRatio s`. -/
theorem negZetaRatio_eq {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (2 - s) / riemannZeta s = negZetaRatio s := by
  have h2s : (2 : ℂ) - s ≠ 1 := fun h ↦ hs (by linear_combination -h)
  have hs1 : (s - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs)
  rw [riemannZeta_eq_inv_sub_mul h2s, riemannZeta_eq_inv_sub_mul hs,
    show (2 - s - 1 : ℂ) = -(s - 1) by ring, inv_neg, neg_mul, neg_div,
    mul_div_mul_left _ _ hs1, negZetaRatio_def, neg_div]

/-- Assuming `RiemannHypothesis`, `negZetaRatio` is holomorphic on `1 / 2 < Re s`. -/
theorem differentiableOn_negZetaRatio_of_rh (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ negZetaRatio {s : ℂ | 1 / 2 < s.re} := by
  have hfun : negZetaRatio = fun z : ℂ ↦ -riemannZeta₁ (2 - z) / riemannZeta₁ z :=
    funext negZetaRatio_def
  rw [hfun]
  intro s hs
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ -riemannZeta₁ (2 - z)) s :=
    (differentiable_riemannZeta₁.differentiableAt.comp s
      ((differentiableAt_const 2).sub differentiableAt_id)).neg
  exact (hnum.div differentiable_riemannZeta₁.differentiableAt
    (riemannZeta1_ne_zero_of_rh hRH hs)).differentiableWithinAt

/-- Assuming `RiemannHypothesis`, `negZetaRatio` satisfies a polynomial vertical bound on any
vertical strip `a ≤ Re s ≤ b` with `1 / 2 < a`. -/
theorem exists_norm_negZetaRatio_le_of_rh_strip (hRH : RiemannHypothesis)
    {a b : ℝ} (ha : 1 / 2 < a) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖negZetaRatio s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hζ⟩ := exists_norm_riemannZeta_le_on_strip_one_le_im (2 - b) (2 - a)
  obtain ⟨C₂, A₂, hC₂, hA₂, hinv⟩ := exists_inv_norm_riemannZeta_le_of_rh hRH ha
  have hK : IsCompact (Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn negZetaRatio (Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1) := by
    refine (differentiableOn_negZetaRatio_of_rh hRH).continuousOn.mono fun s hs ↦ ?_
    rw [Complex.mem_reProdIm] at hs
    exact lt_of_lt_of_le ha hs.1.1
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set C : ℝ := max (C₁ * C₂) M₀
  set A : ℝ := A₁ + A₂
  refine ⟨C, A, lt_of_lt_of_le (mul_pos hC₁ hC₂) (le_max_left _ _), add_nonneg hA₁ hA₂,
    fun s hsa hsb ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him; linarith
    have h2s_lo : 2 - b ≤ (2 - s).re := by simp; linarith
    have h2s_hi : (2 - s).re ≤ 2 - a := by simp; linarith
    have h2s_im : |(2 - s).im| = |s.im| := by simp
    have h1 := hζ (2 - s) h2s_lo h2s_hi (by simpa [h2s_im] using him)
    rw [h2s_im] at h1
    have h2 := hinv s hsa him
    rw [← negZetaRatio_eq hs1, norm_div, div_eq_mul_inv]
    calc ‖riemannZeta (2 - s)‖ * ‖riemannZeta s‖⁻¹
        ≤ (C₁ * (1 + |s.im|) ^ A₁) * (C₂ * (1 + |s.im|) ^ A₂) := mul_le_mul h1 h2
            (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = (C₁ * C₂) * ((1 + |s.im|) ^ A₁ * (1 + |s.im|) ^ A₂) := by ring
      _ = (C₁ * C₂) * (1 + |s.im|) ^ A := by
            rw [← Real.rpow_add (by positivity)]
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr; exact le_max_left _ _
  · push Not at him
    have hmem : s ∈ Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hsa, hsb⟩, abs_le.mp him.le⟩
    have hrpow : 1 ≤ (1 + |s.im|) ^ A := Real.one_le_rpow hbase (add_nonneg hA₁ hA₂)
    calc ‖negZetaRatio s‖ ≤ M₀ := hM₀ s hmem
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr

/-! ### Unboundedness on the critical line -/

private lemma exists_bound_riemannZeta_one_add_of_half_bounded {C : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C) :
    ∃ M₁ : ℝ, 2 ≤ M₁ ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ t : ℝ, 4 ≤ |t| →
      ‖riemannZeta ((1 + δ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I))
      (Set.Icc (-1 : ℝ) 1) := by
    intro t _
    have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hcomp : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I) t := by fun_prop
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp_of_eq hcomp
      rfl).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C₀ : ℝ := max 1 (max C M₀)
  have hC₀_half : ∀ w : ℂ, w.re = 1 / 2 → ‖riemannZeta w‖ ≤ C₀ := by
    intro w hw
    rw [show w = (1 / 2 : ℂ) + (w.im : ℂ) * I by apply Complex.ext <;> simp [hw]]
    by_cases him : 1 ≤ |w.im|
    · exact (hC w.im him).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hM₀ w.im (abs_le.mp (not_le.mp him).le)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  set f : ℂ → ℂ := fun s ↦ riemannZeta₁ s / (s + 2)
  have hadd2_ne : ∀ {w : ℂ}, 0 ≤ w.re → w + 2 ≠ 0 := fun hw h ↦ by
    have := congrArg Complex.re h; simp only [add_re, re_ofNat, zero_re] at this; linarith
  have hratio_le : ∀ {w : ℂ}, 0 ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
    intro w hw
    have hsq : ‖w - 1‖ ^ 2 ≤ ‖w + 2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    rw [norm_div]
    exact div_le_one_of_le₀ (by nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 2)])
      (norm_nonneg _)
  have hf_eq : ∀ {w : ℂ}, w ≠ 1 → f w = ((w - 1) / (w + 2)) * riemannZeta w := by
    intro w hw1
    dsimp only [f]
    rw [riemannZeta_eq_inv_sub_mul hw1,
      show ((w - 1) / (w + 2)) * ((w - 1)⁻¹ * riemannZeta₁ w) =
        (((w - 1) * (w - 1)⁻¹) * riemannZeta₁ w) / (w + 2) by ring,
      mul_inv_cancel₀ (sub_ne_zero.mpr hw1), one_mul]
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.re} := fun w hw ↦
    (differentiable_riemannZeta₁.differentiableAt.div
      (differentiableAt_id.add (differentiableAt_const 2)) (hadd2_ne hw.le)).differentiableWithinAt
  have hf_dc : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2) 2) := by
    refine ⟨hf_diff.mono fun w hw ↦ lt_trans (by norm_num) hw.1, hf_diff.continuousOn.mono ?_⟩
    have hcl : IsClosed {w : ℂ | (1 / 2 : ℝ) ≤ w.re} := isClosed_le continuous_const continuous_re
    exact (hcl.closure_subset_iff.mpr fun (w : ℂ) (hw : w ∈ re ⁻¹' Ioo (1 / 2 : ℝ) 2) ↦
      hw.1.le).trans fun (w : ℂ) (hw : (1 / 2 : ℝ) ≤ w.re) ↦ lt_of_lt_of_le (by norm_num) hw
  have hf_growth : ∃ A B : ℝ, f =O[Bornology.cobounded ℂ ⊓ Filter.principal (re ⁻¹' Ioo (1 / 2) 2)]
      fun w ↦ Real.exp (B * ‖w‖ ^ A) := by
    refine ⟨1, 1, Asymptotics.IsBigO.of_bound 12 ?_⟩
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_ge_atTop 3).filter_mono inf_le_left,
      (Filter.eventually_mem_principal (re ⁻¹' Ioo (1 / 2 : ℝ) 2)).filter_mono inf_le_right]
      with w hw_norm hw_strip
    have hw_im : 1 ≤ |w.im| := by
      have htri := Complex.norm_le_abs_re_add_abs_im w
      have hre_abs : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith [hw_strip.1], hw_strip.2.le⟩
      linarith
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw_im; linarith
    have hζ := RiemannZeta.norm_riemannZeta_le_of_half_le_re hw_strip.1.le hw_im
    have hf_le : ‖f w‖ ≤ 12 * (1 + ‖w‖) := by
      rw [hf_eq hw1, norm_mul]
      have h1 := mul_le_mul_of_nonneg_right (hratio_le (by linarith [hw_strip.1]))
        (norm_nonneg (riemannZeta w))
      have h2 := Complex.abs_im_le_norm w
      linarith [hw_strip.2, norm_nonneg w]
    have hexp : 1 + ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using
      hf_le.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hf_bound : ∀ s : ℂ, s.re ∈ Icc (1 / 2 : ℝ) 2 → ‖f s‖ ≤ max C₀ 2 := by
    intro s hs
    refine TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num) hf_dc
      hf_growth (fun w hw ↦ ?_) (fun w hw ↦ ?_) hs
    · have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      rw [hf_eq hw1, norm_mul]
      calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖ ≤ 1 * C₀ :=
            mul_le_mul (hratio_le (by linarith)) (hC₀_half w hw) (norm_nonneg _) zero_le_one
        _ ≤ max C₀ 2 := by linarith [le_max_left C₀ 2]
    · have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      have hζ2 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := w) (by linarith)
      rw [hw] at hζ2; rw [hf_eq hw1, norm_mul]
      calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖ ≤ 1 * (1 + 1 / (2 - 1)) :=
            mul_le_mul (hratio_le (by linarith)) hζ2 (norm_nonneg _) zero_le_one
        _ = 2 := by norm_num
        _ ≤ max C₀ 2 := le_max_right _ _
  refine ⟨2 * max C₀ 2, le_trans (by norm_num) (mul_le_mul_of_nonneg_left (le_max_right _ _)
    zero_le_two), fun δ hδ0 hδ1 t ht ↦ ?_⟩
  set s : ℂ := (1 + δ : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
  have hfs := hf_bound s ⟨by simp [s]; linarith, by simp [s]; linarith⟩
  rw [hf_eq hs1, norm_mul] at hfs
  have hsq : ‖s + 2‖ ^ 2 ≤ (2 * ‖s - 1‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, re_ofNat, one_re, add_im, im_ofNat, mul_im, one_im, sub_re, sub_im]
    have ht2 : 16 ≤ t ^ 2 := by nlinarith [sq_abs t]
    nlinarith
  have hnorm_le : ‖s + 2‖ ≤ 2 * ‖s - 1‖ := by nlinarith [norm_nonneg (s + 2), norm_nonneg (s - 1)]
  have hhalf_ratio : (1 / 2 : ℝ) ≤ ‖(s - 1) / (s + 2)‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (hadd2_ne (by simp [s]; linarith)))]
    linarith
  linarith [mul_le_mul_of_nonneg_right hhalf_ratio (norm_nonneg (riemannZeta s))]

private lemma sum_image_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (M : ℕ) {g : ℕ → ℝ} (hg1 : g 1 = 1)
    (hgmul : ∀ {u v : ℕ}, u.Coprime v → g (u * v) = g u * g v) :
    let φ : (↥S → Fin (M + 1)) → ℕ := fun e ↦ ∏ p : ↥S, p.1 ^ (e p : ℕ)
    Function.Injective φ ∧ (∀ e, 1 ≤ φ e) ∧ (Finset.univ.image φ).card ≤ (M + 1) ^ S.card ∧
    ∑ n ∈ Finset.univ.image φ, g n = ∏ p ∈ S, ∑ e ∈ Finset.range (M + 1), g (p ^ e) := by
  intro φ
  have hinj : Function.Injective φ := by
    intro e₁ e₂ h
    ext p
    have hfac := congrArg (fun n ↦ n.factorization p.1) h
    have hval : ∀ (e : ↥S → Fin (M + 1)) (T : Finset ↥S),
        (∏ q ∈ T, q.1 ^ (e q : ℕ)).factorization p.1 = if p ∈ T then (e p : ℕ) else 0 := by
      intro e T
      classical
      induction T using Finset.induction with
      | empty => simp
      | @insert q T hq ih =>
        have hq0 : q.1 ^ (e q : ℕ) ≠ 0 := pow_ne_zero _ (hS q.1 q.2).ne_zero
        have hT0 : ∏ r ∈ T, r.1 ^ (e r : ℕ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hS r.1 r.2).ne_zero
        rw [Finset.prod_insert hq, Nat.factorization_mul hq0 hT0, Finsupp.add_apply, ih,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q.1 q.2).factorization,
          Finsupp.single_apply]
        by_cases hqp : q = p
        · subst hqp; simp [hq]
        · have hpq : p ≠ q := fun hpq' ↦ hqp hpq'.symm
          have hne : q.1 ≠ p.1 := fun hqp' ↦ hqp (Subtype.ext hqp')
          simp [hpq, hne]
    have h₁ := hval e₁ Finset.univ
    have h₂ := hval e₂ Finset.univ
    change (φ e₁).factorization p.1 = _ at h₁
    change (φ e₂).factorization p.1 = _ at h₂
    simp only [Finset.mem_univ, ↓reduceIte] at h₁ h₂
    exact h₁.symm.trans (hfac.trans h₂)
  have hpos : ∀ e, 1 ≤ φ e := fun e ↦
    Finset.prod_pos fun (p : ↥S) _ ↦ pow_pos (hS p.1 p.2).pos _
  have hcard : (Finset.univ.image φ).card ≤ (M + 1) ^ S.card :=
    Finset.card_image_le.trans_eq (by simp)
  have hprod_mul : ∀ (e : ↥S → Fin (M + 1)) (T : Finset ↥S),
      g (∏ p ∈ T, p.1 ^ (e p : ℕ)) = ∏ p ∈ T, g (p.1 ^ (e p : ℕ)) := by
    intro e T
    classical
    induction T using Finset.induction with
    | empty => simpa using hg1
    | @insert q T hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
      refine hgmul (Nat.Coprime.prod_right fun r hr ↦ ?_)
      have hqr : q.1 ≠ r.1 := fun h ↦ hq (by convert hr; exact Subtype.ext h)
      exact ((Nat.coprime_primes (hS q.1 q.2) (hS r.1 r.2)).mpr hqr).pow _ _
  have hsum : ∑ n ∈ Finset.univ.image φ, g n =
      ∏ p ∈ S, ∑ e ∈ Finset.range (M + 1), g (p ^ e) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp_rw [show ∀ e, g (φ e) = ∏ p : ↥S, g (p.1 ^ (e p : ℕ)) from
      fun e ↦ hprod_mul e Finset.univ]
    rw [← Fintype.prod_sum (fun (p : ↥S) (e : Fin (M + 1)) ↦ g (p.1 ^ (e : ℕ))),
      Finset.prod_coe_sort S (fun p ↦ ∑ e : Fin (M + 1), g (p ^ (e : ℕ)))]
    exact Finset.prod_congr rfl fun p _ ↦ Fin.sum_univ_eq_sum_range (fun e ↦ g (p ^ e)) (M + 1)
  exact ⟨hinj, hpos, hcard, hsum⟩

private lemma sum_Icc_one_div_le_euler_prod {P : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 P).filter Nat.Prime
    ∑ n ∈ Finset.Icc 1 P, (1 : ℝ) / n ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  intro S
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  set g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ)⁻¹
  have hgmul : ∀ {u v : ℕ}, u.Coprime v → g (u * v) = g u * g v := by
    intro u v _
    rcases eq_or_ne u 0 with rfl | hu; · simp [g]
    rcases eq_or_ne v 0 with rfl | hv; · simp [g]
    simp [g, mul_ne_zero hu hv, hu, hv]; ring
  obtain ⟨_, _, _, hsum⟩ := sum_image_prod_prime_pow hS P (by simp [g]) hgmul
  set φ : (↥S → Fin (P + 1)) → ℕ := fun e ↦ ∏ p : ↥S, p.1 ^ (e p : ℕ)
  have hsub : Finset.Icc 1 P ⊆ Finset.univ.image φ := by
    intro n hn
    obtain ⟨hn1, hnP⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hlt : ∀ p : ↥S, n.factorization p.1 < P + 1 := fun p ↦ by
      have hle_n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have h2le := Nat.pow_le_pow_left (hS p.1 p.2).two_le (n.factorization p.1)
      have hlt2 : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
      omega
    refine Finset.mem_image.mpr ⟨fun p ↦ ⟨n.factorization p.1, hlt p⟩, Finset.mem_univ _, ?_⟩
    dsimp only [φ]
    rw [Finset.prod_coe_sort S (fun p ↦ p ^ n.factorization p)]
    have hpsub : n.primeFactors ⊆ S := fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_lt.le,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans hnP⟩,
        Nat.prime_of_mem_primeFactors hq⟩
    have hprod_eq : ∏ p ∈ S, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine (Finset.prod_subset hpsub fun q _ hqn ↦ ?_).symm
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hqn
      simp [hqn]
    rw [hprod_eq, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  calc ∑ n ∈ Finset.Icc 1 P, (1 : ℝ) / n
      = ∑ n ∈ Finset.Icc 1 P, g n := Finset.sum_congr rfl fun n hn ↦ by
          have : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
          simp [g, this, one_div]
    _ ≤ ∑ n ∈ Finset.univ.image φ, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
            dsimp [g]; split_ifs <;> positivity
    _ = ∏ p ∈ S, ∑ e ∈ Finset.range (P + 1), g (p ^ e) := hsum
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun e _ ↦ by
            dsimp [g]; split_ifs <;> positivity) fun p hp ↦ ?_
          have hp_pr := hS p hp
          have h1sub_pos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
            have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [← one_div]
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp_pr.two_le)
            linarith
          have hsum_eq : ∑ e ∈ Finset.range (P + 1), g (p ^ e) =
              ∑ e ∈ Finset.range (P + 1), (p : ℝ)⁻¹ ^ e :=
            Finset.sum_congr rfl fun e _ ↦ by
              dsimp [g]
              split_ifs with h
              · exact absurd h (pow_ne_zero e hp_pr.ne_zero)
              · rw [Nat.cast_pow, inv_pow]
          rw [hsum_eq, inv_eq_one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ h1sub_pos, geom_sum_mul_neg]
          linarith [pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)) (P + 1)]

private lemma zetaPow_nonneg (k n : ℕ) :
    0 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) n := by
  induction k generalizing n with
  | zero =>
    change 0 ≤ (1 : ArithmeticFunction ℝ) n
    rw [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (ih d.1)
      (by simp [ArithmeticFunction.zeta_apply]; split_ifs <;> norm_num)

private lemma hasSum_zetaPow_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun e : ℕ ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) (p ^ e) * y ^ e) ∧
    ∑' e : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) (p ^ e) * y ^ e =
      (1 - y)⁻¹ ^ k := by
  induction k with
  | zero =>
    have hfun : (fun e : ℕ ↦
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 0) (p ^ e) * y ^ e) =
        fun e ↦ if e = 0 then (1 : ℝ) else 0 := by
      ext e
      change (1 : ArithmeticFunction ℝ) (p ^ e) * y ^ e = _
      rw [ArithmeticFunction.one_apply]
      by_cases he : e = 0
      · subst he; simp
      · have hpe : p ^ e ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num)
          (le_trans hp.two_le (Nat.le_self_pow he p)))
        split_ifs <;> simp_all
    rw [hfun, pow_zero]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun e he ↦ by simp_all, tsum_ite_eq 0 1⟩
  | succ k ih =>
    rcases ih with ⟨hf, htf⟩
    set a : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k
    have hg := summable_geometric_of_lt_one hy0 hy1
    have hfg := hf.mul_of_nonneg hg
      (fun e ↦ mul_nonneg (zetaPow_nonneg k _) (pow_nonneg hy0 _)) (fun e ↦ pow_nonneg hy0 _)
    have hconv : ∀ e : ℕ, ∑ j ∈ Finset.range (e + 1), (a (p ^ j) * y ^ j) * y ^ (e - j) =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (k + 1)) (p ^ e) * y ^ e := by
      intro e
      rw [pow_succ, ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    refine ⟨(summable_sum_mul_range_of_summable_mul hfg).congr hconv, ?_⟩
    have hprod := hf.tsum_mul_tsum_eq_tsum_sum_range hg hfg
    simp_rw [hconv] at hprod
    rw [← hprod, htf, tsum_geometric_of_lt_one hy0 hy1, pow_succ]

private lemma sum_range_zetaPow_prime_pow_ge {k : ℕ} (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (1 / 2 : ℝ) * (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ^ k ≤
      ∑ e ∈ Finset.range (4 * k + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) (p ^ e) *
          ((p : ℝ) ^ (-(1 + δ))) ^ e := by
  set a : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k
  set x : ℝ := (p : ℝ) ^ (-(1 + δ))
  set r : ℝ := 6 / 5
  have hx0 : 0 < x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  have hx_half : x ≤ 1 / 2 := by
    calc x ≤ (p : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
      _ = 1 / 2 := by norm_num
  have hrx_lt1 : r * x < 1 := by dsimp [r]; linarith
  obtain ⟨hsx, htx⟩ := hasSum_zetaPow_prime_pow k hp hx0.le (by linarith)
  obtain ⟨hsrx, htrx⟩ := hasSum_zetaPow_prime_pow k hp (by positivity) hrx_lt1
  have hsplit := hsx.sum_add_tsum_nat_add (4 * k + 1)
  rw [htx] at hsplit
  have htail_shift :
      Summable (fun b : ℕ ↦ a (p ^ (b + (4 * k + 1))) * (r * x) ^ (b + (4 * k + 1))) :=
    (summable_nat_add_iff (4 * k + 1)).mpr hsrx
  have htail_x_shift :
      Summable (fun b : ℕ ↦ a (p ^ (b + (4 * k + 1))) * x ^ (b + (4 * k + 1))) :=
    (summable_nat_add_iff (4 * k + 1)).mpr hsx
  have htail_term : ∀ b : ℕ,
      a (p ^ (b + (4 * k + 1))) * x ^ (b + (4 * k + 1)) ≤
        r⁻¹ ^ (4 * k) * (a (p ^ (b + (4 * k + 1))) * (r * x) ^ (b + (4 * k + 1))) := by
    intro b
    have hpow_le : r⁻¹ ^ (b + (4 * k + 1)) ≤ r⁻¹ ^ (4 * k) :=
      pow_le_pow_of_le_one (by dsimp [r]; positivity) (by dsimp [r]; norm_num) (by omega)
    have hxp : x ^ (b + (4 * k + 1)) = r⁻¹ ^ (b + (4 * k + 1)) * (r * x) ^ (b + (4 * k + 1)) := by
      rw [← mul_pow, inv_mul_cancel_left₀ (by dsimp [r]; norm_num)]
    have ha_nn : 0 ≤ a (p ^ (b + (4 * k + 1))) := zetaPow_nonneg k _
    calc a (p ^ (b + (4 * k + 1))) * x ^ (b + (4 * k + 1))
        = a (p ^ (b + (4 * k + 1))) * (r⁻¹ ^ (b + (4 * k + 1)) * (r * x) ^ (b + (4 * k + 1))) := by
            rw [hxp]
      _ ≤ a (p ^ (b + (4 * k + 1))) * (r⁻¹ ^ (4 * k) * (r * x) ^ (b + (4 * k + 1))) := by gcongr
      _ = r⁻¹ ^ (4 * k) * (a (p ^ (b + (4 * k + 1))) * (r * x) ^ (b + (4 * k + 1))) := by ring
  have htail_sum_le :
      ∑' b : ℕ, a (p ^ (b + (4 * k + 1))) * (r * x) ^ (b + (4 * k + 1)) ≤ (1 - r * x)⁻¹ ^ k := by
    have hsp := hsrx.sum_add_tsum_nat_add (4 * k + 1)
    rw [htrx] at hsp
    linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.range (4 * k + 1)) ↦
      mul_nonneg (zetaPow_nonneg k (p ^ e)) (pow_nonneg (by positivity : 0 ≤ r * x) e)]
  have htail_le :
      ∑' b : ℕ, a (p ^ (b + (4 * k + 1))) * x ^ (b + (4 * k + 1)) ≤
        r⁻¹ ^ (4 * k) * (1 - r * x)⁻¹ ^ k :=
    (htail_x_shift.tsum_le_tsum htail_term (htail_shift.mul_left _)).trans
      (by rw [tsum_mul_left]; gcongr)
  have h1x_nn : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : (1 - r * x)⁻¹ ≤ (5 / 4 : ℝ) * (1 - x)⁻¹ := by
    rw [← one_div, show (5 / 4 : ℝ) * (1 - x)⁻¹ = (5 / 4) / (1 - x) by ring,
      div_le_div_iff₀ (sub_pos.mpr hrx_lt1) (by linarith)]
    dsimp [r]; linarith
  have hbase_le : r⁻¹ ^ 4 * (1 - r * x)⁻¹ ≤ (2 / 3 : ℝ) * (1 - x)⁻¹ := by
    have hcoeff : r⁻¹ ^ 4 * (5 / 4 : ℝ) ≤ 2 / 3 := by dsimp [r]; norm_num
    calc r⁻¹ ^ 4 * (1 - r * x)⁻¹ ≤ r⁻¹ ^ 4 * ((5 / 4 : ℝ) * (1 - x)⁻¹) := by gcongr
      _ = (r⁻¹ ^ 4 * (5 / 4 : ℝ)) * (1 - x)⁻¹ := by ring
      _ ≤ (2 / 3 : ℝ) * (1 - x)⁻¹ := mul_le_mul_of_nonneg_right hcoeff h1x_nn
  have hpowk : r⁻¹ ^ (4 * k) * (1 - r * x)⁻¹ ^ k ≤ (1 / 2 : ℝ) * (1 - x)⁻¹ ^ k := by
    have h23k : (2 / 3 : ℝ) ^ k ≤ 1 / 2 := by
      have hsq : (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      linarith [show (2 / 3 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
    calc r⁻¹ ^ (4 * k) * (1 - r * x)⁻¹ ^ k = (r⁻¹ ^ 4 * (1 - r * x)⁻¹) ^ k := by
          rw [mul_pow, ← pow_mul]
      _ ≤ ((2 / 3 : ℝ) * (1 - x)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
      _ = (2 / 3 : ℝ) ^ k * (1 - x)⁻¹ ^ k := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) * (1 - x)⁻¹ ^ k := mul_le_mul_of_nonneg_right h23k (pow_nonneg h1x_nn k)
  linarith

private lemma ofReal_zetaPow (k n : ℕ) :
    ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) n : ℝ) : ℂ) =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) n := by
  induction k generalizing n with
  | zero =>
    change ((1 : ArithmeticFunction ℝ) n : ℂ) = (1 : ArithmeticFunction ℂ) n
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Complex.ofReal_mul, ih d.1, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.natCoe_apply, Complex.ofReal_natCast]

private lemma LSeries_zetaPow (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) n)) s ∧
    LSeries (fun n : ℕ ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) n)) s =
      (riemannZeta s) ^ k := by
  induction k with
  | zero =>
    have hone : (fun n : ℕ ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 0) n)) =
        LSeries.delta := by simpa [pow_zero] using ArithmeticFunction.one_eq_delta
    rw [hone, pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_, by simp [LSeries_delta]⟩
    simp_all [LSeries.term_delta]
  | succ k ih =>
    rcases ih with ⟨hsum, hval⟩
    set aC : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k
    set zC : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
    have hz_eq : (fun n : ℕ ↦ (zC n : ℂ)) = fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ) := rfl
    have hzeta_sum : LSeriesSummable (fun n : ℕ ↦ (zC n : ℂ)) s := by
      rw [hz_eq]; exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
    have hzeta_val : LSeries (fun n : ℕ ↦ (zC n : ℂ)) s = riemannZeta s := by
      rw [hz_eq]; exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
    have hpow : (fun n : ℕ ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (k + 1)) n)) =
        fun n : ℕ ↦ ((aC * zC) n) := by rw [pow_succ]
    rw [hpow, pow_succ]
    exact ⟨@ArithmeticFunction.LSeriesSummable_mul aC zC s hsum hzeta_sum,
      by rw [@ArithmeticFunction.LSeries_mul' aC zC s hsum hzeta_sum, hval, hzeta_val]⟩

private lemma sum_sq_le_of_dirichletPoly_bound {N : ℕ} {c : ℕ → ℝ} {M : ℝ}
    (hbd : ∀ t : ℝ, 4 ≤ |t| →
      ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤ M) :
    ∑ n ∈ Finset.Icc 1 N, c n ^ 2 ≤ M ^ 2 := by
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I))
  have hexp_term : ∀ n ∈ Finset.Icc 1 N, ∀ t : ℝ,
      (n : ℂ) ^ (-((t : ℂ) * I)) = Complex.exp (-((t * Real.log n : ℝ) : ℂ) * I) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    congr 1; push_cast; ring
  have hS_eq : ∀ t : ℝ,
      S t = ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * I) :=
    fun t ↦ Finset.sum_congr rfl fun n hn ↦ by rw [hexp_term n hn t]
  have hS_cont : Continuous (fun t : ℝ ↦ ‖S t‖ ^ 2) := by
    have hSc : Continuous S := by
      simp_rw [funext hS_eq]
      exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg.mul
          continuous_const))
    exact hSc.norm.pow 2
  have hS_sq_cos : ∀ t : ℝ, ‖S t‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (c m * c n) * Real.cos ((Real.log n - Real.log m) * t) := by
    intro t
    have hmul : (S t * starRingEnd ℂ (S t)).re = ‖S t‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hmul, hS_eq t, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
      mul_neg, neg_mul, neg_neg]
    have hprod : ((c m : ℂ) * Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I))) *
        ((c n : ℂ) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * I)) =
        (((c m * c n : ℝ) : ℂ) *
          Complex.exp ((((Real.log n - Real.log m) * t : ℝ) : ℂ) * I)) := by
      rw [show ((c m : ℂ) * Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I))) *
            ((c n : ℂ) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * I)) =
          ((c m * c n : ℝ) : ℂ) * (Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) *
            Complex.exp (((t * Real.log n : ℝ) : ℂ) * I)) by push_cast; ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, |c n|
  have hS_B : ∀ t : ℝ, ‖S t‖ ≤ B := fun t ↦ by
    rw [hS_eq t]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖Complex.exp (-((t * Real.log n : ℝ) : ℂ) * I)‖ = 1 by
        simpa using Complex.norm_exp_ofReal_mul_I (-(t * Real.log n)), mul_one]
  set K_off : ℝ := ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    if m = n then 0 else |c m * c n| / |Real.log n - Real.log m|
  have _hB_nn : 0 ≤ B := Finset.sum_nonneg fun n _ ↦ abs_nonneg _
  have hint_upper : ∀ {T : ℝ}, 4 ≤ T →
      ∫ t in (-T)..T, ‖S t‖ ^ 2 ≤ 2 * T * M ^ 2 + 8 * B ^ 2 := by
    intro T hT
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hS_cont.intervalIntegrable (μ := MeasureTheory.volume) (-T) (-4))
      (hS_cont.intervalIntegrable (μ := MeasureTheory.volume) (-4) T)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hS_cont.intervalIntegrable (μ := MeasureTheory.volume) (-4) 4)
      (hS_cont.intervalIntegrable (μ := MeasureTheory.volume) 4 T)
    have h1 : ∫ t in (-T)..(-4), ‖S t‖ ^ 2 ≤ (T - 4) * M ^ 2 := by
      have hle : ∫ t in (-T)..(-4), ‖S t‖ ^ 2 ≤ ∫ _ in (-T)..(-4), M ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith)
          (hS_cont.intervalIntegrable (-T) (-4)) intervalIntegrable_const fun t ht ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (hbd t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])) 2
      simpa [intervalIntegral.integral_const, smul_eq_mul,
        show (-4 : ℝ) - (-T) = T - 4 by ring] using hle
    have h2 : ∫ t in (-4 : ℝ)..4, ‖S t‖ ^ 2 ≤ 8 * B ^ 2 := by
      have hle : ∫ t in (-4 : ℝ)..4, ‖S t‖ ^ 2 ≤ ∫ _ in (-4 : ℝ)..4, B ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hS_cont.intervalIntegrable (-4) 4) intervalIntegrable_const fun t _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hS_B t) 2
      simpa [intervalIntegral.integral_const, smul_eq_mul,
        show (4 : ℝ) - (-4) = 8 by ring] using hle
    have h3 : ∫ t in (4 : ℝ)..T, ‖S t‖ ^ 2 ≤ (T - 4) * M ^ 2 := by
      have hle : ∫ t in (4 : ℝ)..T, ‖S t‖ ^ 2 ≤ ∫ _ in (4 : ℝ)..T, M ^ 2 :=
        intervalIntegral.integral_mono_on hT
          (hS_cont.intervalIntegrable 4 T) intervalIntegrable_const fun t ht ↦
            pow_le_pow_left₀ (norm_nonneg _) (hbd t (le_trans ht.1 (le_abs_self t))) 2
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    linarith [sq_nonneg M]
  have hint_lower : ∀ {T : ℝ}, 4 ≤ T →
      (2 * T) * (∑ n ∈ Finset.Icc 1 N, c n ^ 2) - 2 * K_off ≤ ∫ t in (-T)..T, ‖S t‖ ^ 2 := by
    intro T _hT
    simp_rw [hS_sq_cos]
    have hterm_cont : ∀ m n : ℕ,
        Continuous (fun t : ℝ ↦ (c m * c n) * Real.cos ((Real.log n - Real.log m) * t)) :=
      fun m n ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
        (continuous_finsetSum _ fun n _ ↦ hterm_cont m n).intervalIntegrable (-T) T]
    have hsum2 : ∀ m ∈ Finset.Icc 1 N,
        ∫ t in (-T)..T, ∑ n ∈ Finset.Icc 1 N,
          (c m * c n) * Real.cos ((Real.log n - Real.log m) * t) =
        ∑ n ∈ Finset.Icc 1 N, (c m * c n) *
          ∫ t in (-T)..T, Real.cos ((Real.log n - Real.log m) * t) := fun m _ ↦ by
      rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hterm_cont m n).intervalIntegrable (-T) T]
      exact Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [Finset.sum_congr rfl hsum2]
    have hdiag : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
        (if m = n then (2 * T) * c m ^ 2 else -(2 * (|c m * c n| / |Real.log n - Real.log m|))) ≤
          (c m * c n) * ∫ t in (-T)..T, Real.cos ((Real.log n - Real.log m) * t) := by
      intro m hm n hn
      by_cases hmn : m = n
      · subst hmn; simp; nlinarith [sq (c m)]
      · simp only [hmn, ↓reduceIte]
        set α : ℝ := Real.log n - Real.log m
        have hα : α ≠ 0 := sub_ne_zero.mpr fun heq ↦ hmn <| by
          exact_mod_cast (Real.log_injOn_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
            (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1) heq).symm
        have hF : ∀ t ∈ Set.uIcc (-T) T,
            HasDerivAt (fun x : ℝ ↦ Real.sin (α * x) / α) (Real.cos (α * t)) t := fun t _ ↦ by
          simpa [hα] using ((Real.hasDerivAt_sin (α * t)).comp t
            ((hasDerivAt_id t).const_mul α)).div_const α
        have hcos_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
            (-T) T)
        have hcos_abs : |∫ t in (-T)..T, Real.cos (α * t)| ≤ 2 / |α| := by
          rw [hcos_int]
          calc |Real.sin (α * T) / α - Real.sin (α * (-T)) / α|
              ≤ |Real.sin (α * T)| / |α| + |Real.sin (α * (-T))| / |α| := by
                  simpa [abs_div] using abs_sub (Real.sin (α * T) / α) (Real.sin (α * (-T)) / α)
            _ ≤ 1 / |α| + 1 / |α| := by gcongr <;> exact Real.abs_sin_le_one _
            _ = 2 / |α| := by ring
        have hprod_abs : |(c m * c n) * ∫ t in (-T)..T, Real.cos (α * t)| ≤
            2 * (|c m * c n| / |α|) := by
          rw [abs_mul]
          calc |c m * c n| * |∫ t in (-T)..T, Real.cos (α * t)|
              ≤ |c m * c n| * (2 / |α|) := mul_le_mul_of_nonneg_left hcos_abs (abs_nonneg _)
            _ = 2 * (|c m * c n| / |α|) := by ring
        linarith [(abs_le.mp hprod_abs).1]
    have hsum_le := Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hdiag m hm n hn
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m = n then (2 * T) * c m ^ 2
          else -(2 * (|c m * c n| / |Real.log n - Real.log m|))) =
        (2 * T) * (∑ m ∈ Finset.Icc 1 N, c m ^ 2) - 2 * K_off := by
      have hterm_eq : ∀ m n : ℕ,
          (if m = n then (2 * T) * c m ^ 2
            else -(2 * (|c m * c n| / |Real.log n - Real.log m|))) =
          (if m = n then (2 * T) * c m ^ 2 else 0) -
            (if m = n then 0 else 2 * (|c m * c n| / |Real.log n - Real.log m|)) := by
        intro m n; split_ifs <;> ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
      · dsimp only [K_off]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    linarith
  by_contra! hgt
  set ε : ℝ := (∑ n ∈ Finset.Icc 1 N, c n ^ 2) - M ^ 2
  have hε : 0 < ε := sub_pos.mpr hgt
  set T : ℝ := max 4 (2 * (4 * B ^ 2 + K_off) / ε)
  have hT4 : 4 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hcomb : (2 * T) * (∑ n ∈ Finset.Icc 1 N, c n ^ 2) ≤
      (2 * T) * M ^ 2 + 2 * (4 * B ^ 2 + K_off) := by linarith [hint_lower hT4, hint_upper hT4]
  have herr_le : (4 * B ^ 2 + K_off) / T ≤ ε / 2 := by
    rw [div_le_iff₀ hT_pos]
    linarith [(div_le_iff₀ hε).mp (le_max_right 4 (2 * (4 * B ^ 2 + K_off) / ε))]
  have hdiv : ∑ n ∈ Finset.Icc 1 N, c n ^ 2 ≤ M ^ 2 + (4 * B ^ 2 + K_off) / T := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * T)
    have heq : (2 * T) * (M ^ 2 + (4 * B ^ 2 + K_off) / T) =
        (2 * T) * M ^ 2 + 2 * (4 * B ^ 2 + K_off) := by field_simp [hT_pos.ne']
    linarith
  linarith

/-- The Riemann zeta function is unbounded on `Re s = 1 / 2` for `1 ≤ |Im s|`, proved
unconditionally under standard Lean axioms. -/
theorem not_bounded_riemannZeta_half :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨M₁, hM₁_ge2, hM₁⟩ := exists_bound_riemannZeta_one_add_of_half_bounded hC
  have hM₁_pos : 0 < M₁ := by linarith
  obtain ⟨P₀, hP₀⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (8 * M₁ + 1)).exists
  set P : ℕ := max 2 P₀
  have _hP2 : 2 ≤ P := le_max_left _ _
  have hharm_eq : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1) = ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / m := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      push_cast; ring
  have hharm_gt : 8 * M₁ < ∑ n ∈ Finset.Icc 1 P, (1 : ℝ) / n := by
    rw [← hharm_eq P]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right 2 P₀))
      fun (i : ℕ) _ _ ↦ show (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) by positivity
    linarith [hP₀]
  set S : Finset ℕ := (Finset.Icc 1 P).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hS_card : S.card ≤ P := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hprod0 : 8 * M₁ < ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
    hharm_gt.trans_le sum_Icc_one_div_le_euler_prod
  set Phi : ℝ → ℝ := fun d ↦ ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + d)))⁻¹
  have hPhi0 : Phi 0 = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_congr rfl fun p _ ↦ by simp [Real.rpow_neg_one]
  have hPhi_cont : ContinuousAt Phi 0 := by
    refine tendsto_finsetProd S fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p hp).pos
    have hden_ne : 1 - (p : ℝ) ^ (-(1 + (0 : ℝ))) ≠ 0 := by
      simp only [add_zero, Real.rpow_neg_one]
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hS p hp).two_le)
      linarith
    exact ((continuousAt_const.sub (ContinuousAt.rpow continuousAt_const
      ((continuousAt_const.add continuousAt_id).neg) (Or.inl hp_pos.ne'))).inv₀
      hden_ne).tendsto
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hPhi_cont (Phi 0 - 6 * M₁)
    (by rw [hPhi0]; linarith)
  set δ : ℝ := min 1 (r / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos hr_pos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set L : ℝ := Phi δ
  have hL_gt : 6 * M₁ < L := by
    have hdist := abs_lt.mp (Real.dist_eq L (Phi 0) ▸ hr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)))
    linarith
  have hL_pos : 0 < L := by linarith
  set b : ℝ := (L / M₁) ^ 2
  have hb_gt : 1 < b := by have := (lt_div_iff₀ hM₁_pos).mpr hL_gt; nlinarith
  set lc : ℝ := Real.log b
  have hlc_pos : 0 < lc := Real.log_pos hb_gt
  set target : ℝ := 4 * (4 : ℝ) ^ P * (5 : ℝ) ^ P / lc ^ P
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop P).eventually_gt_atTop target)
  obtain ⟨k, hk_ge⟩ := exists_nat_ge (max 2 (max R 1 / lc))
  have hk2 : 2 ≤ k := by exact_mod_cast (le_trans (le_max_left _ _) hk_ge)
  have hRk : max R 1 ≤ lc * (k : ℝ) := by
    have := le_trans (le_max_right 2 (max R 1 / lc)) hk_ge
    rwa [div_le_iff₀ hlc_pos, mul_comm] at this
  have hexp_gt : target < Real.exp (lc * (k : ℝ)) / (lc * (k : ℝ)) ^ P :=
    hR (lc * k) (le_trans (le_max_left _ _) hRk)
  have hk_strict : (M₁ ^ k + 1) ^ 2 <
      (4 : ℝ) ^ (-(P : ℤ)) * (4 * (k : ℝ) + 1) ^ (-(P : ℤ)) * L ^ (2 * k) := by
    have h1 : 4 * (4 : ℝ) ^ P * (5 : ℝ) ^ P < Real.exp (lc * (k : ℝ)) / (k : ℝ) ^ P := by
      have hdiv_lc : target * lc ^ P = 4 * (4 : ℝ) ^ P * (5 : ℝ) ^ P := by
        dsimp [target]; field_simp [hlc_pos.ne']
      have hmul_lc : (Real.exp (lc * (k : ℝ)) / (lc * (k : ℝ)) ^ P) * lc ^ P =
          Real.exp (lc * (k : ℝ)) / (k : ℝ) ^ P := by rw [mul_pow]; field_simp [hlc_pos.ne']
      rw [← hdiv_lc, ← hmul_lc]
      exact mul_lt_mul_of_pos_right hexp_gt (pow_pos hlc_pos _)
    have hexp_b : Real.exp (lc * (k : ℝ)) = L ^ (2 * k) / M₁ ^ (2 * k) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      dsimp [b]; rw [← pow_mul, div_pow]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlt_5k : 4 * (4 : ℝ) ^ P * (5 * (k : ℝ)) ^ P < L ^ (2 * k) / M₁ ^ (2 * k) := by
      rw [← hexp_b, mul_pow]
      calc 4 * (4 : ℝ) ^ P * ((5 : ℝ) ^ P * (k : ℝ) ^ P)
          = (4 * (4 : ℝ) ^ P * (5 : ℝ) ^ P) * (k : ℝ) ^ P := by ring
        _ < (Real.exp (lc * (k : ℝ)) / (k : ℝ) ^ P) * (k : ℝ) ^ P :=
            mul_lt_mul_of_pos_right h1 (pow_pos hk_pos _)
        _ = Real.exp (lc * (k : ℝ)) := div_mul_cancel₀ _ (pow_pos hk_pos _).ne'
    have h4k1 : (4 * (k : ℝ) + 1) ^ P ≤ (5 * (k : ℝ)) ^ P :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)]) P
    have h2 : 4 * M₁ ^ (2 * k) * ((4 : ℝ) ^ P * (4 * (k : ℝ) + 1) ^ P) < L ^ (2 * k) := by
      have hM2k_pos : 0 < M₁ ^ (2 * k) := pow_pos hM₁_pos _
      calc 4 * M₁ ^ (2 * k) * ((4 : ℝ) ^ P * (4 * (k : ℝ) + 1) ^ P)
          ≤ 4 * M₁ ^ (2 * k) * ((4 : ℝ) ^ P * (5 * (k : ℝ)) ^ P) := by gcongr
        _ = (4 * (4 : ℝ) ^ P * (5 * (k : ℝ)) ^ P) * M₁ ^ (2 * k) := by ring
        _ < (L ^ (2 * k) / M₁ ^ (2 * k)) * M₁ ^ (2 * k) := mul_lt_mul_of_pos_right hlt_5k hM2k_pos
        _ = L ^ (2 * k) := div_mul_cancel₀ _ hM2k_pos.ne'
    have hM1k : (M₁ ^ k + 1) ^ 2 ≤ 4 * M₁ ^ (2 * k) := by
      have h1le : 1 ≤ M₁ ^ k := one_le_pow₀ (by linarith)
      calc (M₁ ^ k + 1) ^ 2 ≤ (M₁ ^ k + M₁ ^ k) ^ 2 := by gcongr
        _ = 4 * M₁ ^ (2 * k) := by
            rw [← two_mul, mul_pow, ← pow_mul, mul_comm k 2]; norm_num
    calc (M₁ ^ k + 1) ^ 2 ≤ 4 * M₁ ^ (2 * k) := hM1k
      _ < L ^ (2 * k) / ((4 : ℝ) ^ P * (4 * (k : ℝ) + 1) ^ P) :=
          (lt_div_iff₀ (by positivity)).mpr h2
      _ = (4 : ℝ) ^ (-(P : ℤ)) * (4 * (k : ℝ) + 1) ^ (-(P : ℤ)) * L ^ (2 * k) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; ring
  set a : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k
  have ha_mult : a.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.pow
  set c : ℕ → ℝ := fun n ↦ a n * (n : ℝ) ^ (-(1 + δ))
  have hc1 : c 1 = 1 := by simp [c, ha_mult.map_one]
  have hcmul : ∀ {u v : ℕ}, u.Coprime v → c (u * v) = c u * c v := by
    intro u v huv; dsimp [c]
    rw [ha_mult.map_mul_of_coprime huv, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg v)]
    ring
  obtain ⟨_, hF_pos, hF_card, hF_sum⟩ := sum_image_prod_prime_pow hS (4 * k) hc1 hcmul
  set φ : (↥S → Fin (4 * k + 1)) → ℕ := fun e ↦ ∏ p : ↥S, p.1 ^ (e p : ℕ)
  set F : Finset ℕ := Finset.univ.image φ
  have hF_one : ∀ n ∈ F, 1 ≤ n := fun n hn ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn; exact hF_pos e
  have hF_cardP : F.card ≤ (4 * k + 1) ^ P :=
    hF_card.trans (Nat.pow_le_pow_right (by omega) hS_card)
  have hF_sum_ge : (2 : ℝ) ^ (-(P : ℤ)) * L ^ k ≤ ∑ n ∈ F, c n := by
    rw [hF_sum]
    have hterm : ∀ p ∈ S, (1 / 2 : ℝ) * (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ^ k ≤
        ∑ e ∈ Finset.range (4 * k + 1), c (p ^ e) := fun p hp ↦
      (sum_range_zetaPow_prime_pow_ge hk2 (hS p hp) hδ0).trans_eq (Finset.sum_congr rfl fun e _ ↦ by
        calc ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ k) (p ^ e) *
                ((p : ℝ) ^ (-(1 + δ))) ^ e
            = a (p ^ e) * (p : ℝ) ^ (-(1 + δ) * (e : ℝ)) := by
                rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 + δ))) e,
                  ← Real.rpow_mul (Nat.cast_nonneg p)]
          _ = a (p ^ e) * ((p : ℝ) ^ (e : ℝ)) ^ (-(1 + δ)) := by
                rw [mul_comm (-(1 + δ)) (e : ℝ), Real.rpow_mul (Nat.cast_nonneg p)]
          _ = c (p ^ e) := by dsimp [c]; rw [Nat.cast_pow, Real.rpow_natCast])
    have hprod_le : ∏ p ∈ S, ((1 / 2 : ℝ) * (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ^ k) ≤
        ∏ p ∈ S, ∑ e ∈ Finset.range (4 * k + 1), c (p ^ e) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hterm
      have hx_lt1 : (p : ℝ) ^ (-(1 + δ)) < 1 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (hS p hp).one_lt.le : (1 : ℝ) ≤ p) (by linarith : -(1 + δ) ≤ -1)
        rw [Real.rpow_neg_one] at h1
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hS p hp).two_le)
        linarith
      exact mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    have hhalf : (2 : ℝ) ^ (-(P : ℤ)) * L ^ k ≤
        ∏ p ∈ S, ((1 / 2 : ℝ) * (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ^ k) := by
      have hLk : L ^ k = ∏ p ∈ S, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ^ k := by
        dsimp [L, Phi]; rw [Finset.prod_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← hLk]
      have h2le : (2 : ℝ) ^ (-(P : ℤ)) ≤ (1 / 2 : ℝ) ^ S.card := by
        rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hS_card
      exact mul_le_mul_of_nonneg_right h2le (pow_nonneg hL_pos.le _)
    exact hhalf.trans hprod_le
  have hCS : (4 : ℝ) ^ (-(P : ℤ)) * (4 * (k : ℝ) + 1) ^ (-(P : ℤ)) * L ^ (2 * k) ≤
      ∑ n ∈ F, c n ^ 2 := by
    have hsq_le := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ ↦ (1 : ℝ)) c
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq_le
    have hcard_le : (F.card : ℝ) ≤ (4 * (k : ℝ) + 1) ^ P := by exact_mod_cast hF_cardP
    have _hF_pos_r : (0 : ℝ) ≤ ∑ n ∈ F, c n ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcomb : ((2 : ℝ) ^ (-(P : ℤ)) * L ^ k) ^ 2 ≤
        (4 * (k : ℝ) + 1) ^ P * ∑ n ∈ F, c n ^ 2 := by
      calc ((2 : ℝ) ^ (-(P : ℤ)) * L ^ k) ^ 2 ≤ (∑ n ∈ F, c n) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hF_sum_ge 2
        _ ≤ (F.card : ℝ) * ∑ n ∈ F, c n ^ 2 := hsq_le
        _ ≤ (4 * (k : ℝ) + 1) ^ P * ∑ n ∈ F, c n ^ 2 := by gcongr
    have h4p : ((2 : ℝ) ^ (-(P : ℤ))) ^ 2 = (4 : ℝ) ^ (-(P : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul, mul_comm P 2,
        pow_mul]
      norm_num
    rw [mul_pow, ← pow_mul, mul_comm k 2, h4p] at hcomb
    calc (4 : ℝ) ^ (-(P : ℤ)) * (4 * (k : ℝ) + 1) ^ (-(P : ℤ)) * L ^ (2 * k)
        = ((4 : ℝ) ^ (-(P : ℤ)) * L ^ (2 * k)) / (4 * (k : ℝ) + 1) ^ P := by
            simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
      _ ≤ ∑ n ∈ F, c n ^ 2 := (div_le_iff₀' (by positivity)).mpr hcomb
  set aC : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k
  obtain ⟨hsum_real, _⟩ := LSeries_zetaPow k (by simp [hδ0] : (1 : ℝ) < ((1 + δ : ℝ) : ℂ).re)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) n‖) :=
    hsum_real.norm
  obtain ⟨M_tail, hM_tail⟩ := Metric.tendsto_atTop.mp hnorm_sum.hasSum.tendsto_sum_nat 1 zero_lt_one
  set N : ℕ := max (F.sup id) M_tail
  have hF_sub : F ⊆ Finset.Icc 1 N := fun n hn ↦
    Finset.mem_Icc.mpr ⟨hF_one n hn, le_trans (Finset.le_sup (f := id) hn) (le_max_left _ _)⟩
  have htail_1 :
      ∑' m : ℕ, ‖LSeries.term (fun j ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) j))
        (1 + δ : ℝ) (m + (N + 1))‖ ≤ 1 := by
    change ∑' m : ℕ, ‖LSeries.term (fun j ↦ (aC j : ℂ)) (1 + δ : ℝ) (m + (N + 1))‖ ≤ 1
    have hsplit_M := hnorm_sum.sum_add_tsum_nat_add M_tail
    have htn : 0 ≤ ∑' i : ℕ,
        ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) (i + M_tail)‖ :=
      tsum_nonneg fun _ ↦ norm_nonneg _
    have hle_total : ∑ i ∈ Finset.range M_tail,
          ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) i‖ ≤
        ∑' b : ℕ, ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) b‖ := by linarith
    have hdist_M := hM_tail M_tail le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_total)] at hdist_M
    have hsplit_N := hnorm_sum.sum_add_tsum_nat_add (N + 1)
    have hsub_sum : ∑ i ∈ Finset.range M_tail,
          ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) i‖ ≤
        ∑ i ∈ Finset.range (N + 1),
          ‖LSeries.term (fun m ↦ (aC m : ℂ)) (1 + δ : ℝ) i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : M_tail ≤ N + 1))
        fun _ _ _ ↦ norm_nonneg _
    linarith
  have hpoly_bd : ∀ t : ℝ, 4 ≤ |t| →
      ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤ M₁ ^ k + 1 := by
    intro t ht
    set s : ℂ := (1 + δ : ℂ) + (t : ℂ) * I
    obtain ⟨hs_sum, hs_val⟩ := LSeries_zetaPow k (by simp [s, hδ0] : 1 < s.re)
    have hsplit_s := hs_sum.sum_add_tsum_nat_add (N + 1)
    rw [show ∑' n, LSeries.term (fun j ↦ (aC j : ℂ)) s n = LSeries (fun j ↦ (aC j : ℂ)) s from rfl,
      hs_val] at hsplit_s
    have hhead_eq : ∑ n ∈ Finset.range (N + 1), LSeries.term (fun j ↦ (aC j : ℂ)) s n =
        ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) := by
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg, ← ofReal_zetaPow k n,
        show (-s : ℂ) = (-(1 + δ) : ℝ) + -((t : ℂ) * I) by simp [s]; ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0), ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      dsimp [c]; push_cast; ring
    have htail_norm : ‖∑' m : ℕ, LSeries.term (fun j ↦ (aC j : ℂ)) s (m + (N + 1))‖ ≤ 1 := by
      have hshift_s := (summable_nat_add_iff (N + 1)).mpr hs_sum
      refine (norm_tsum_le_tsum_norm hshift_s.norm).trans ?_
      have hnorm_eq : ∀ m : ℕ,
          ‖LSeries.term (fun j ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) j))
            s (m + (N + 1))‖ =
          ‖LSeries.term (fun j ↦ (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ k) j))
            (1 + δ : ℝ) (m + (N + 1))‖ := fun m ↦ by
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp [s]
      simp_rw [hnorm_eq]
      exact htail_1
    have heq : ∑ n ∈ Finset.range (N + 1), LSeries.term (fun j ↦ (aC j : ℂ)) s n =
        riemannZeta s ^ k - ∑' m : ℕ, LSeries.term (fun j ↦ (aC j : ℂ)) s (m + (N + 1)) := by
      linear_combination hsplit_s
    rw [← hhead_eq, heq]
    calc ‖riemannZeta s ^ k - ∑' m : ℕ, LSeries.term (fun j ↦ (aC j : ℂ)) s (m + (N + 1))‖
        ≤ ‖riemannZeta s ^ k‖ +
            ‖∑' m : ℕ, LSeries.term (fun j ↦ (aC j : ℂ)) s (m + (N + 1))‖ := norm_sub_le _ _
      _ ≤ M₁ ^ k + 1 := by
          rw [norm_pow]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM₁ δ hδ0 hδ1 t ht) k) htail_norm
  have hupp_sq := sum_sq_le_of_dirichletPoly_bound hpoly_bd
  have hF_le_N : ∑ n ∈ F, c n ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, c n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ sq_nonneg _
  exact lt_irrefl _ (hk_strict.trans_le (hCS.trans (hF_le_N.trans hupp_sq)))

end Papers.arxiv_2506_18395
