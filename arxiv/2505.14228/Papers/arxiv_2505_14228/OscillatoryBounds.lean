module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2505_14228.Defs

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# First- and Second-Derivative Oscillatory Integral Bounds

This module establishes global $C^n$ extension and Taylor integral-remainder calculus on compact
intervals `[x, y]` together with the first-derivative, quadratic integration-by-parts,
second-derivative, near-endpoint, and combined non-stationary $C^2$ oscillatory integral estimates
for $\int_x^y \phi(t)\,\mathrm{e}(f(t))\,dt$ (`arXiv:2505.14228v1`, Section 3,
Lemma 1), where $\mathrm{e}(u) = e^{2\pi i u}$ is `stdExp`.

## Main declarations

* `Papers.arxiv_2505_14228.exists_contDiff_eqOn_Icc`,
  `Papers.arxiv_2505_14228.eqOn_iteratedDerivWithin_of_isOpen`,
  `Papers.arxiv_2505_14228.exists_open_Ioo_ge_half`,
  `Papers.arxiv_2505_14228.taylor_segment_identities`:
  global $C^n$ extension from `[x, y]` to `ℝ`, open-neighborhood agreement of `iteratedDerivWithin`
  with `iteratedDeriv`, open-interval persistence of positive lower bounds, and integral-remainder
  identities around a stationary point.
* `Papers.arxiv_2505_14228.norm_integral_mul_stdExp_le_of_monotone_weight_deriv`,
  `Papers.arxiv_2505_14228.norm_integral_mul_stdExp_le_of_monotone_deriv`,
  `Papers.arxiv_2505_14228.norm_integral_mul_deriv_exp_pi_I_sq_le`:
  first-derivative oscillatory bounds for monotone or $C^1$ amplitudes and quadratic-phase
  integration by parts.
* `Papers.arxiv_2505_14228.norm_integral_mul_stdExp_le_of_contDiff_iteratedDeriv_two_ge`,
  `Papers.arxiv_2505_14228.norm_integral_stdExp_sub_mainTerm_le_of_min_dist_le`:
  second-derivative oscillatory bound when $c_1 A^{-1} \le |F''(t)|$ on `[x, y]` and near-boundary
  stationary-point bound when $\min(t_0 - x, y - t_0) \le L_0 \sqrt{A}$.
* `Papers.arxiv_2505_14228.norm_integral_mul_stdExp_le_of_derivWithin_ne_zero`,
  `Papers.arxiv_2505_14228.norm_integral_mul_stdExp_le_of_deriv_ne_zero`,
  `Papers.arxiv_2505_14228.exists_norm_integral_stdExp_le_of_deriv_ne_zero`:
  non-stationary $C^2$ oscillatory bounds combining the first- and second-derivative tests.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Lines 230–253 (Lemma 1) and lines 292–300, 343–350 (Eq. (13)):
    `norm_integral_mul_stdExp_le_of_monotone_weight_deriv`,
    `norm_integral_mul_stdExp_le_of_monotone_deriv`,
    `norm_integral_mul_deriv_exp_pi_I_sq_le`,
    `norm_integral_mul_stdExp_le_of_contDiff_iteratedDeriv_two_ge`,
    `norm_integral_stdExp_sub_mainTerm_le_of_min_dist_le`,
    `norm_integral_mul_stdExp_le_of_derivWithin_ne_zero`,
    `norm_integral_mul_stdExp_le_of_deriv_ne_zero`, and
    `exists_norm_integral_stdExp_le_of_deriv_ne_zero`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval

/-! ### 1. Smooth Extension, Open-Interval Persistence, and Segment Calculus -/

/-- Any function `f` that is `C^n` on a nondegenerate compact interval `[x, y]` (`x < y`) extends
to a globally `C^n` function `F : ℝ → ℝ` agreeing with `f` and its iterated derivatives up to
order `n` on `[x, y]`. -/
theorem exists_contDiff_eqOn_Icc :
    ∀ (n : ℕ) {x y : ℝ} (_hxy : x < y) {f : ℝ → ℝ} (_hf : ContDiffOn ℝ (n : ℕ) f (Set.Icc x y)),
      ∃ F : ℝ → ℝ, ContDiff ℝ (n : ℕ) F ∧
        (∀ t ∈ Set.Icc x y, F t = f t) ∧
        (∀ k ≤ n, ∀ t ∈ Set.Icc x y,
          iteratedDeriv k F t = iteratedDerivWithin k f (Set.Icc x y) t)
  | 0, x, y, hxy, f, hf => by
    let F : ℝ → ℝ := fun t ↦ f (max x (min y t))
    have hmem : ∀ t : ℝ, max x (min y t) ∈ Set.Icc x y := fun t ↦
      ⟨le_max_left _ _, max_le hxy.le (min_le_left _ _)⟩
    have hcont : Continuous F := hf.continuousOn.comp_continuous (by fun_prop) hmem
    have heq : ∀ t ∈ Set.Icc x y, F t = f t := fun t ht ↦ by
      simp [F, min_eq_right ht.2, max_eq_right ht.1]
    refine ⟨F, contDiff_zero.mpr hcont, heq, fun k hk t ht ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [heq t ht]
  | n + 1, x, y, hxy, f, hf => by
    have hs : UniqueDiffOn ℝ (Set.Icc x y) := uniqueDiffOn_Icc hxy
    have hg : ContDiffOn ℝ (n : ℕ) (derivWithin f (Set.Icc x y)) (Set.Icc x y) :=
      hf.derivWithin hs (by norm_cast)
    obtain ⟨G, hG_diff, hG_eq, hG_iter⟩ := exists_contDiff_eqOn_Icc n hxy hg
    let F : ℝ → ℝ := fun t ↦ f x + ∫ u in x..t, G u
    have hG_cont : Continuous G := hG_diff.continuous
    have hF_hasDeriv : ∀ t : ℝ, HasDerivAt F (G t) t := fun t ↦ by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable x t)
        hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt
      exact h1.const_add (f x)
    have hF_diff : Differentiable ℝ F := fun t ↦ (hF_hasDeriv t).differentiableAt
    have hderivF : deriv F = G := funext fun t ↦ (hF_hasDeriv t).deriv
    have hF_cd : ContDiff ℝ (n + 1 : ℕ) F := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hF_diff, by simp, hderivF.symm ▸ hG_diff⟩
    have hF_eq : ∀ t ∈ Set.Icc x y, F t = f t := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | hxt
      · simp [F]
      · have hf1 : ContDiffOn ℝ 1 f (Set.Icc x t) :=
          (hf.of_le (by norm_cast; omega)).mono (Set.Icc_subset_Icc_right ht.2)
        have hint_eq : (∫ u in x..t, G u) = ∫ u in x..t, deriv f u := by
          rw [intervalIntegral.integral_of_le hxt.le, intervalIntegral.integral_of_le hxt.le,
            ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hu_Icc : u ∈ Set.Icc x y := ⟨hu.1.le, hu.2.le.trans ht.2⟩
          rw [hG_eq u hu_Icc, derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))]
        rw [show F t = f x + ∫ u in x..t, G u from rfl, hint_eq,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc hf1 hxt.le]
        ring
    refine ⟨F, hF_cd, hF_eq, fun k hk t ht ↦ ?_⟩
    cases k with
    | zero => simp [hF_eq t ht]
    | succ m =>
      rw [iteratedDeriv_succ', hderivF, hG_iter m (Nat.le_of_succ_le_succ hk) t ht,
        ← iteratedDerivWithin_succ']

/-- If `g` is `C^n` on an open neighborhood `V` of `[x, y]` (`x < y`), its `iteratedDerivWithin`
and `derivWithin` on `[x, y]` coincide with `iteratedDeriv` and `deriv` up to order `n`. -/
theorem eqOn_iteratedDerivWithin_of_isOpen {n : ℕ} {x y : ℝ} (hxy : x < y) {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : Set.Icc x y ⊆ V) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (n : ℕ) g V) :
    (∀ k ≤ n, ∀ t ∈ Set.Icc x y,
      iteratedDerivWithin k g (Set.Icc x y) t = iteratedDeriv k g t) ∧
    (1 ≤ n → ∀ t ∈ Set.Icc x y, derivWithin g (Set.Icc x y) t = deriv g t) := by
  have hs : UniqueDiffOn ℝ (Set.Icc x y) := uniqueDiffOn_Icc hxy
  have hiter : ∀ k ≤ n, ∀ t ∈ Set.Icc x y,
      iteratedDerivWithin k g (Set.Icc x y) t = iteratedDeriv k g t := fun k hk t ht ↦
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((hg.of_le (by norm_cast)).contDiffAt (hV_open.mem_nhds (hV_sub ht))) ht
  refine ⟨hiter, fun hn t ht ↦ ?_⟩
  rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
  exact hiter 1 hn t ht

/-- A continuous function `F₂ : ℝ → ℝ` bounded below by `s_lo > 0` on `[x, y]` (`x < y`) remains
bounded below by `s_lo / 2` on an open interval `Set.Ioo (x - δ) (y + δ)` (`δ > 0`). -/
theorem exists_open_Ioo_ge_half {x y s_lo : ℝ} {F₂ : ℝ → ℝ} (hxy : x < y)
    (hs_lo : 0 < s_lo) (hcont : Continuous F₂) (hge : ∀ t ∈ Set.Icc x y, s_lo ≤ F₂ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Set.Ioo (x - δ) (y + δ), s_lo / 2 ≤ F₂ z := by
  let K : Set ℝ := Set.Icc (x - 1) (y + 1)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := K) hcont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (s_lo / 2) (half_pos hs_lo)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun z hz ↦ ?_⟩
  have hd1 : min 1 δ₁ ≤ 1 := min_le_left 1 δ₁
  have hd2 : min 1 δ₁ ≤ δ₁ := min_le_right 1 δ₁
  let u : ℝ := max x (min y z)
  have hu_Icc : u ∈ Set.Icc x y := ⟨le_max_left _ _, max_le hxy.le (min_le_left _ _)⟩
  have hdist : dist z u < δ₁ := by
    rw [Real.dist_eq]
    rcases lt_or_ge z x with hzx | hxz
    · rw [show u = x by simp [u, min_eq_right (hzx.trans hxy).le, max_eq_left hzx.le],
        abs_of_neg (by linarith)]
      linarith [hz.1]
    · rcases le_or_gt z y with hzy | hyz
      · rw [show u = z by simp [u, min_eq_right hzy, max_eq_right hxz], sub_self, abs_zero]
        exact hδ₁_pos
      · rw [show u = y by simp [u, min_eq_left hyz.le, max_eq_right hxy.le],
          abs_of_pos (by linarith)]
        linarith [hz.2]
  have hclose : |F₂ z - F₂ u| < s_lo / 2 := by
    simpa [Real.dist_eq] using hδ₁ z ⟨by linarith [hz.1], by linarith [hz.2]⟩
      u ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩ hdist
  linarith [(abs_lt.mp hclose).1, hge u hu_Icc]

/-- Taylor segment-integral identities around a critical point `deriv F t₀ = 0` of a globally
`C^4` function `F`: `deriv F t = (t - t₀) ∫_0^1 F''(t₀ + s(t - t₀)) ds` and
`F t - F t₀ = (1/2) (2 ∫_0^1 (1 - s) F''(t₀ + s(t - t₀)) ds) (t - t₀)^2`. -/
theorem taylor_segment_identities {F : ℝ → ℝ} (hF : ContDiff ℝ (4 : ℕ) F)
    {t₀ : ℝ} (hF't₀ : deriv F t₀ = 0) (t : ℝ) :
    deriv F t = (t - t₀) * (∫ s in (0 : ℝ)..1, 1 * deriv (deriv F) (t₀ + s * (t - t₀))) ∧
      F t - F t₀ = (1 / 2) *
        (2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv F) (t₀ + s * (t - t₀))) *
          (t - t₀) ^ 2 := by
  have hF0 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF1 : Differentiable ℝ (deriv F) := by
    simpa using hF.differentiable_iteratedDeriv 1 (by norm_cast)
  have hF2_cont : Continuous (deriv (deriv F)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      hF.continuous_iteratedDeriv 2 (by norm_num)
  let aff : ℝ → ℝ := fun u ↦ t₀ + u * (t - t₀)
  have haff_cont : Continuous aff := by fun_prop
  have hlin : ∀ s : ℝ, HasDerivAt aff (t - t₀) s := fun s ↦ by
    simpa [aff] using ((hasDerivAt_id' s).mul_const (t - t₀)).const_add t₀
  have hd_F : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ F (aff u)) ((t - t₀) * deriv F (aff s)) s := fun s _ ↦
    ((hF0 (aff s)).hasDerivAt.comp s (hlin s)).congr_deriv (by ring)
  have hd_F' : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ deriv F (aff u)) ((t - t₀) * deriv (deriv F) (aff s)) s :=
    fun s _ ↦ ((hF1 (aff s)).hasDerivAt.comp s (hlin s)).congr_deriv (by ring)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_F'
    ((continuous_const.mul (hF2_cont.comp haff_cont)).intervalIntegrable _ _)
  simp only [aff, one_mul, zero_mul, add_zero, add_sub_cancel, hF't₀, sub_zero] at h1
  have hF'_id : deriv F t =
      (t - t₀) * ∫ s in (0 : ℝ)..1, 1 * deriv (deriv F) (t₀ + s * (t - t₀)) := by
    rw [← h1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_F
    ((continuous_const.mul (hF1.continuous.comp haff_cont)).intervalIntegrable _ _)
  simp only [aff, one_mul, zero_mul, add_zero, add_sub_cancel] at h0
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (0 : ℝ)) (b := 1)
    (u := fun s : ℝ ↦ 1 - s) (u' := fun _ ↦ -1)
    (v := fun s : ℝ ↦ deriv F (aff s))
    (v' := fun s : ℝ ↦ (t - t₀) * deriv (deriv F) (aff s))
    (fun s _ ↦ ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring))
    hd_F' (intervalIntegrable_const (c := (-1 : ℝ)))
    ((continuous_const.mul (hF2_cont.comp haff_cont)).intervalIntegrable _ _)
  simp only [aff, sub_self, zero_mul, sub_zero, one_mul, add_zero, hF't₀, neg_one_mul] at hibp
  have hint_F' : (∫ s in (0 : ℝ)..1, deriv F (t₀ + s * (t - t₀))) =
      (t - t₀) * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv F) (t₀ + s * (t - t₀)) := by
    have fi1 : IntervalIntegrable (fun s : ℝ ↦ -deriv F (aff s)) volume 0 1 :=
      (hF1.continuous.comp haff_cont).neg.intervalIntegrable _ _
    have fi2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * ((t - t₀) * deriv (deriv F) (aff s))) volume 0 1 :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul
        (continuous_const.mul (hF2_cont.comp haff_cont))).intervalIntegrable _ _
    dsimp only [aff] at fi1 fi2
    rw [intervalIntegral.integral_add fi1 fi2, intervalIntegral.integral_neg] at hibp
    have hmul : (∫ s in (0 : ℝ)..1, (1 - s) * ((t - t₀) * deriv (deriv F) (t₀ + s * (t - t₀)))) =
        (t - t₀) * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv F) (t₀ + s * (t - t₀)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  exact ⟨hF'_id, by rw [← h0, intervalIntegral.integral_const_mul, hint_F']; ring⟩

/-! ### 2. First-Derivative and Quadratic Integration-by-Parts Oscillatory Bounds -/

private lemma stdExp_eq_exp_I (u : ℝ) :
    stdExp u = Complex.exp (I * ((2 * Real.pi * u : ℝ) : ℂ)) := by
  rw [stdExp_def]; congr 1; push_cast; ring

private lemma norm_integral_stdExp_le_of_monotone_deriv
    {f f' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ t ∈ Set.Icc a b, lam ≤ |f' t|) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 1 / (Real.pi * lam) := by
  rcases hab.eq_or_lt with rfl | _
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  simp_rw [stdExp_eq_exp_I]
  let g : ℝ → ℝ := fun t ↦ 2 * Real.pi * f t
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.pi * f' t
  have hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t :=
    fun t ht ↦ (hf t ht).const_mul (2 * Real.pi)
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := continuousOn_const.mul hf'_cont
  have hg'_mono : MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b) :=
    hf'_mono.imp
      (fun hm u hu v hv huv ↦ mul_le_mul_of_nonneg_left (hm hu hv huv) (by positivity))
      (fun ha u hu v hv huv ↦ mul_le_mul_of_nonneg_left (ha hu hv huv) (by positivity))
  have hg'_ge : ∀ t ∈ Set.Icc a b, 2 * Real.pi * lam ≤ |g' t| := fun t ht ↦ by
    dsimp only [g']
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hf'_ge t ht) (by positivity)
  have hg'_ne : ∀ t ∈ Set.Icc a b, g' t ≠ 0 := fun t ht h0 ↦ by
    have := hg'_ge t ht; rw [h0, abs_zero] at this; nlinarith [Real.pi_pos]
  refine (MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hg hg'_cont
    hg'_mono hg'_ne).trans ?_
  have hpos : 0 < 2 * Real.pi * lam := by positivity
  have hmax : max |g' a|⁻¹ |g' b|⁻¹ ≤ (2 * Real.pi * lam)⁻¹ :=
    max_le (inv_anti₀ hpos (hg'_ge a ⟨le_rfl, hab⟩)) (inv_anti₀ hpos (hg'_ge b ⟨hab, le_rfl⟩))
  calc 2 * max |g' a|⁻¹ |g' b|⁻¹
      ≤ 2 * (2 * Real.pi * lam)⁻¹ := mul_le_mul_of_nonneg_left hmax zero_le_two
    _ = 1 / (Real.pi * lam) := by field_simp [Real.pi_pos.ne', hlam.ne']

/-- First-derivative oscillatory integral bound for a nonnegative monotone or antitone weight:
if `x ≤ y`, `φ` is nonnegative, bounded above by `M₀`, and monotone or antitone on `[x, y]`, and
`f` has continuous monotone or antitone derivative `f'` satisfying `λ ≤ |f'(t)|` with `0 < λ` on
`[x, y]`, then `‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤ M₀ / (Real.pi * λ)`. -/
theorem norm_integral_mul_stdExp_le_of_monotone_weight_deriv
    {f f' φ : ℝ → ℝ} {x y M₀ lam : ℝ} (hxy : x ≤ y) (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc x y, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc x y))
    (hf'_mono : MonotoneOn f' (Set.Icc x y) ∨ AntitoneOn f' (Set.Icc x y))
    (hf'_ge : ∀ t ∈ Set.Icc x y, lam ≤ |f' t|)
    (hφ_nn : ∀ t ∈ Set.Icc x y, 0 ≤ φ t)
    (hφ_le : ∀ t ∈ Set.Icc x y, φ t ≤ M₀)
    (hφ_mono : MonotoneOn φ (Set.Icc x y) ∨ AntitoneOn φ (Set.Icc x y)) :
    ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤ M₀ / (Real.pi * lam) := by
  simp_rw [stdExp_eq_exp_I]
  have hf_cont : ContinuousOn (fun t ↦ 2 * Real.pi * f t) (Set.Icc x y) :=
    continuousOn_const.mul fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hsub : ∀ {u v : ℝ}, x ≤ u → u ≤ v → v ≤ y →
      ‖∫ t in u..v, Complex.exp (I * ((2 * Real.pi * f t : ℝ) : ℂ))‖ ≤
        1 / (Real.pi * lam) := by
    intro u v hxu huv hvy
    have hIcc : Set.Icc u v ⊆ Set.Icc x y := Set.Icc_subset_Icc hxu hvy
    simpa only [stdExp_eq_exp_I] using norm_integral_stdExp_le_of_monotone_deriv huv hlam
      (fun t ht ↦ hf t (hIcc ht)) (hf'_cont.mono hIcc)
      (hf'_mono.imp (fun h ↦ h.mono hIcc) (fun h ↦ h.mono hIcc))
      (fun t ht ↦ hf'_ge t (hIcc ht))
  refine (MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn hxy (by positivity) hM₀
    hf_cont (fun u hu ↦ hsub le_rfl hu.1 hu.2) (fun u hu ↦ hsub hu.1 hu.2 le_rfl)
    hφ_nn hφ_le hφ_mono).trans_eq ?_
  ring

/-- First-derivative oscillatory integral bound for a $C^1$ amplitude: if `x ≤ y`, `φ` has
continuous derivative `φ'` on `[x, y]` with `|φ y| ≤ M₀` and `∫ t in x..y, |φ' t| ≤ M₁`, and `f`
has continuous monotone or antitone derivative `f'` satisfying `λ ≤ |f' t|` (`0 < λ`) on `[x, y]`,
then `‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤ (M₀ + M₁) / (Real.pi * λ)`. -/
theorem norm_integral_mul_stdExp_le_of_monotone_deriv
    {f f' φ φ' : ℝ → ℝ} {x y M₀ M₁ lam : ℝ} (hxy : x ≤ y) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc x y, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc x y))
    (hf'_mono : MonotoneOn f' (Set.Icc x y) ∨ AntitoneOn f' (Set.Icc x y))
    (hf'_ge : ∀ t ∈ Set.Icc x y, lam ≤ |f' t|)
    (hφ : ∀ t ∈ Set.Icc x y, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc x y))
    (hφ_le : |φ y| ≤ M₀)
    (hφ'_int_le : (∫ t in x..y, |φ' t|) ≤ M₁) :
    ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤ (M₀ + M₁) / (Real.pi * lam) := by
  let e : ℝ → ℂ := fun t ↦ stdExp (f t)
  let H : ℝ → ℂ := fun t ↦ ∫ s in x..t, e s
  let B : ℝ := 1 / (Real.pi * lam)
  have hB_nn : 0 ≤ B := by positivity
  have he_cont : ContinuousOn e (Set.Icc x y) := by
    simp_rw [e, stdExp_def]
    exact Complex.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
        (hf t ht).continuousAt.continuousWithinAt
  have huIcc : Set.uIcc x y = Set.Icc x y := Set.uIcc_of_le hxy
  have hH_deriv : ∀ t ∈ Set.Icc x y, HasDerivWithinAt H (e t) (Set.Icc x y) t := by
    intro t ht
    have he_ax : IntervalIntegrable e volume x t :=
      (he_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have : Fact (t ∈ Set.Icc x y) := ⟨ht⟩
    have he_meas : StronglyMeasurableAtFilter e (𝓝[Set.Icc x y] t) volume :=
      he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact intervalIntegral.integral_hasDerivWithinAt_right he_ax he_meas (he_cont t ht)
  have hφc_deriv : ∀ t ∈ Set.Icc x y,
      HasDerivWithinAt (fun s ↦ (φ s : ℂ)) (φ' t : ℂ) (Set.Icc x y) t :=
    fun t ht ↦ (hφ t ht).ofReal_comp.hasDerivWithinAt
  have he_int : IntervalIntegrable e volume x y := he_cont.intervalIntegrable_of_Icc hxy
  have hφ'_int : IntervalIntegrable (fun s ↦ (φ' s : ℂ)) volume x y :=
    (Complex.continuous_ofReal.comp_continuousOn hφ'_cont).intervalIntegrable_of_Icc hxy
  have h1 : IntervalIntegrable (fun t ↦ e t * (φ t : ℂ)) volume x y :=
    he_int.mul_continuousOn (huIcc ▸ fun t ht ↦ (hφc_deriv t ht).continuousWithinAt)
  have h2 : IntervalIntegrable (fun t ↦ H t * (φ' t : ℂ)) volume x y :=
    hφ'_int.continuousOn_mul (huIcc ▸ fun t ht ↦ (hH_deriv t ht).continuousWithinAt)
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (u := H) (u' := e) (v := fun s ↦ (φ s : ℂ)) (v' := fun s ↦ (φ' s : ℂ))
    (huIcc ▸ hH_deriv) (huIcc ▸ hφc_deriv) he_int hφ'_int
  rw [intervalIntegral.integral_add h1 h2] at htot
  have hHx : H x = 0 := intervalIntegral.integral_same
  have hident : (∫ t in x..y, (φ t : ℂ) * e t) = H y * (φ y : ℂ) -
      ∫ t in x..y, H t * (φ' t : ℂ) := by
    have hcomm : (∫ t in x..y, (φ t : ℂ) * e t) = ∫ t in x..y, e t * (φ t : ℂ) :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hcomm, eq_sub_of_add_eq htot, hHx, zero_mul, sub_zero]
  have hH_bd : ∀ t ∈ Set.Icc x y, ‖H t‖ ≤ B := fun t ht ↦ by
    have hsub : Set.Icc x t ⊆ Set.Icc x y := Set.Icc_subset_Icc_right ht.2
    exact norm_integral_stdExp_le_of_monotone_deriv ht.1 hlam
      (fun s hs ↦ hf s (hsub hs)) (hf'_cont.mono hsub)
      (hf'_mono.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub))
      (fun s hs ↦ hf'_ge s (hsub hs))
  have hφ'_abs_int : IntervalIntegrable (fun t ↦ |φ' t|) volume x y :=
    hφ'_cont.norm.intervalIntegrable_of_Icc hxy
  rw [hident]
  calc ‖H y * (φ y : ℂ) - ∫ t in x..y, H t * (φ' t : ℂ)‖
      ≤ ‖H y * (φ y : ℂ)‖ + ‖∫ t in x..y, H t * (φ' t : ℂ)‖ := norm_sub_le _ _
    _ ≤ B * |φ y| + ∫ t in x..y, B * |φ' t| := by
      gcongr
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hH_bd y ⟨hxy, le_rfl⟩) (abs_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hxy ?_ (hφ'_abs_int.const_mul B)
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hH_bd t (Set.Ioc_subset_Icc_self ht)) (abs_nonneg _)
    _ = B * (|φ y| + ∫ t in x..y, |φ' t|) := by
      rw [intervalIntegral.integral_const_mul, mul_add]
    _ ≤ B * (M₀ + M₁) := mul_le_mul_of_nonneg_left (add_le_add hφ_le hφ'_int_le) hB_nn
    _ = (M₀ + M₁) / (Real.pi * lam) := by dsimp only [B]; ring

/-- Quadratic-phase integration-by-parts bound: if `w` has continuous derivative `R` and `P_w` has
continuous derivative `P_w'` on a set `J ⊇ [x, y]` (`x < y`), then the integral of
`P_w(t) w(t) R(t) exp(π i w(t)^2)` on `[x, y]` has norm at most
`(|P_w(y)| + |P_w(x)| + ∫_x^y |P_w'|) / (2π)`. -/
theorem norm_integral_mul_deriv_exp_pi_I_sq_le {J : Set ℝ} {x y : ℝ} (hxy : x < y)
    (hsub : Set.Icc x y ⊆ J) {w R P_w P_w' : ℝ → ℝ}
    (hw : ∀ t ∈ J, HasDerivAt w (R t) t) (hR_cont : ContinuousOn R J)
    (hP_w : ∀ t ∈ J, HasDerivAt P_w (P_w' t) t) (hP_w'_cont : ContinuousOn P_w' J) :
    ‖∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * I * (w t : ℂ) ^ 2)‖ ≤
      (|P_w y| + |P_w x| + ∫ t in x..y, |P_w' t|) / (2 * Real.pi) := by
  let E_w : ℝ → ℂ := fun t ↦ Complex.exp ((Real.pi : ℂ) * I * (w t : ℂ) ^ 2)
  let c_pi : ℂ := 2 * (Real.pi : ℂ) * I
  have hc_pi_ne : c_pi ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hc_pi_norm : ‖c_pi‖ = 2 * Real.pi := by
    dsimp only [c_pi]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hE_norm : ∀ t : ℝ, ‖E_w t‖ = 1 := fun t ↦ by
    dsimp only [E_w]
    rw [show (Real.pi : ℂ) * I * (w t : ℂ) ^ 2 = ((Real.pi * (w t) ^ 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let E_w' : ℝ → ℂ := fun t ↦ c_pi * ((w t * R t : ℝ) : ℂ) * E_w t
  have hE_hd : ∀ t ∈ J, HasDerivAt E_w (E_w' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (Real.pi : ℂ) * I * (w s : ℂ) ^ 2)
        (c_pi * ((w t * R t : ℝ) : ℂ)) t := by
      have hsq := ((hw t ht).ofReal_comp).pow 2
      refine (hsq.const_mul ((Real.pi : ℂ) * I)).congr_deriv ?_
      dsimp only [c_pi]; push_cast; ring
    exact (hd1.cexp).congr_deriv (by dsimp only [E_w, E_w']; ring)
  let V : ℝ → ℂ := fun t ↦ (P_w t : ℂ) / c_pi
  let V' : ℝ → ℂ := fun t ↦ (P_w' t : ℂ) / c_pi
  have hV_hd : ∀ t ∈ J, HasDerivAt V (V' t) t := fun t ht ↦ (hP_w t ht).ofReal_comp.div_const c_pi
  have huIcc : Set.uIcc x y = Set.Icc x y := Set.uIcc_of_le hxy.le
  have hw_cont : ContinuousOn w (Set.Icc x y) :=
    fun t ht ↦ (hw t (hsub ht)).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E_w (Set.Icc x y) :=
    fun t ht ↦ (hE_hd t (hsub ht)).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn V (Set.Icc x y) :=
    fun t ht ↦ (hV_hd t (hsub ht)).continuousAt.continuousWithinAt
  have hE'_cont : ContinuousOn E_w' (Set.Icc x y) :=
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mul (hR_cont.mono hsub)))).mul hE_cont
  have hV'_cont : ContinuousOn V' (Set.Icc x y) :=
    (Complex.continuous_ofReal.comp_continuousOn (hP_w'_cont.mono hsub)).div_const c_pi
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := x) (b := y) (u := E_w) (u' := E_w') (v := V) (v' := V')
    (fun t ht ↦ hE_hd t (hsub (huIcc ▸ ht))) (fun t ht ↦ hV_hd t (hsub (huIcc ▸ ht)))
    (hE'_cont.intervalIntegrable_of_Icc hxy.le) (hV'_cont.intervalIntegrable_of_Icc hxy.le)
  rw [intervalIntegral.integral_add
    (f := fun t ↦ E_w' t * V t) (g := fun t ↦ E_w t * V' t)
    ((hE'_cont.mul hV_cont).intervalIntegrable_of_Icc hxy.le)
    ((hE_cont.mul hV'_cont).intervalIntegrable_of_Icc hxy.le)] at hibp
  have hlhs_eq : (∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t) =
      ∫ t in x..y, E_w' t * V t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp only [E_w', V]; field_simp [hc_pi_ne]
  change ‖∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t‖ ≤ _
  rw [hlhs_eq, eq_sub_of_add_eq hibp]
  have hnorm_EV : ∀ z : ℝ, ‖E_w z * V z‖ = |P_w z| / (2 * Real.pi) := fun z ↦ by
    dsimp only [V]
    rw [norm_mul, hE_norm, one_mul, norm_div, hc_pi_norm, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_int : ‖∫ t in x..y, E_w t * V' t‖ ≤ (∫ t in x..y, |P_w' t|) / (2 * Real.pi) := by
    have habs_int : IntervalIntegrable (fun t ↦ |P_w' t| / (2 * Real.pi)) volume x y :=
      ((hP_w'_cont.mono hsub).norm.div_const (2 * Real.pi)).intervalIntegrable_of_Icc hxy.le
    refine (intervalIntegral.norm_integral_le_of_norm_le hxy.le ?_ habs_int).trans_eq
      (intervalIntegral.integral_div _ _)
    refine Filter.Eventually.of_forall fun t _ ↦ ?_
    dsimp only [V']
    rw [norm_mul, hE_norm, one_mul, norm_div, hc_pi_norm, Complex.norm_real, Real.norm_eq_abs]
  calc ‖E_w y * V y - E_w x * V x - ∫ t in x..y, E_w t * V' t‖
      ≤ ‖E_w y * V y‖ + ‖E_w x * V x‖ + ‖∫ t in x..y, E_w t * V' t‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ |P_w y| / (2 * Real.pi) + |P_w x| / (2 * Real.pi) +
          (∫ t in x..y, |P_w' t|) / (2 * Real.pi) := by
        rw [hnorm_EV y, hnorm_EV x]; exact add_le_add le_rfl hnorm_int
    _ = (|P_w y| + |P_w x| + ∫ t in x..y, |P_w' t|) / (2 * Real.pi) := by ring

/-! ### 3. Second-Derivative, Near-Boundary, and Non-Stationary `C^2` Bounds -/

private lemma rpow_neg_half_eq_inv_sqrt {A : ℝ} (hA : 0 < A) :
    A ^ (-(1 / 2 : ℝ)) = (Real.sqrt A)⁻¹ := by
  rw [Real.rpow_neg hA.le, Real.sqrt_eq_rpow]

private lemma const_sign_of_continuousOn_ne {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, g t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 < g t) ∨ (∀ t ∈ Set.Icc a b, g t < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with ht' | ht'
    · exact ht'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hg.mono (Set.Icc_subset_Icc_right ht.2))
        (⟨ha.le, ht'.le⟩ : (0 : ℝ) ∈ Set.Icc (g a) (g t))
      exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hc0
  · left; intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with ht' | ht'
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hg.mono (Set.Icc_subset_Icc_right ht.2))
        (⟨ht'.le, ha.le⟩ : (0 : ℝ) ∈ Set.Icc (g t) (g a))
      exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hc0
    · exact ht'

/-- Second-derivative oscillatory integral bound for a globally `C^2` phase `F` and `C^1`
amplitude `Φ`: if `x < y`, `y - x ≤ U`, `0 < c₁`, `0 < A`, `c₁ * A⁻¹ ≤ |F''(t)|`, `|Φ(t)| ≤ M₀`,
and `|Φ'(t)| ≤ M₁` on `[x, y]`, then
`‖∫ t in x..y, (Φ t : ℂ) * stdExp (F t)‖ ≤ (4 / √(π * c₁)) * √A * (M₀ + M₁ * U)`. -/
theorem norm_integral_mul_stdExp_le_of_contDiff_iteratedDeriv_two_ge
    {c₁ x y U A M₀ M₁ : ℝ} {F Φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hF : ContDiff ℝ (2 : ℕ) F) (hΦ : ContDiff ℝ (1 : ℕ) Φ)
    (hcurv : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 F t|)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁) :
    ‖∫ t in x..y, (Φ t : ℂ) * stdExp (F t)‖ ≤
      (4 / Real.sqrt (Real.pi * c₁)) * Real.sqrt A * (M₀ + M₁ * U) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hΦ₁ x ⟨le_rfl, hxy.le⟩)
  have hF2_cont : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
  have hF1_diff : Differentiable ℝ (deriv F) := by
    simpa using hF.differentiable_iteratedDeriv 1 (by norm_cast)
  have hF0_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by norm_num)
  have hcurv_ne : ∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≠ 0 := fun t ht h0 ↦ by
    have := hcurv t ht; rw [h0, abs_zero] at this; linarith [mul_pos hc₁ (inv_pos.mpr hA)]
  have hcurv_sign : (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t) ∨
      (∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ -(c₁ * A⁻¹)) := by
    rcases const_sign_of_continuousOn_ne hxy.le hF2_cont.continuousOn hcurv_ne with hpos | hneg
    · left; intro t ht; have := hcurv t ht; rwa [abs_of_pos (hpos t ht)] at this
    · right; intro t ht; have := hcurv t ht; rw [abs_of_neg (hneg t ht)] at this; linarith
  have hΦ'_int_le : (∫ t in x..y, |deriv Φ t|) ≤ M₁ * U := by
    have h1 : (∫ t in x..y, |deriv Φ t|) ≤ ∫ _ in x..y, M₁ :=
      intervalIntegral.integral_mono_on hxy.le
        (hΦ'_cont.norm.intervalIntegrable _ _) intervalIntegrable_const hΦ₁
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hU hM₁ |>.trans_eq (mul_comm _ _))
  simp_rw [stdExp_eq_exp_I]
  let μ : ℝ := 2 * Real.pi * (c₁ * A⁻¹)
  have hμ : 0 < μ := by positivity
  have hvdC := MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_c1
    (F := fun t ↦ 2 * Real.pi * F t) (F' := fun t ↦ 2 * Real.pi * deriv F t)
    (F'' := fun t ↦ 2 * Real.pi * iteratedDeriv 2 F t)
    (ψ := fun t ↦ (Φ t : ℂ)) (ψ' := fun t ↦ ((deriv Φ t : ℝ) : ℂ))
    hxy.le hμ (fun t _ ↦ (hF0_diff t).hasDerivAt.const_mul (2 * Real.pi))
    (fun t _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hF1_diff t).hasDerivAt.const_mul (2 * Real.pi))
    (hcurv_sign.imp
      (fun hp t ht ↦ mul_le_mul_of_nonneg_left (hp t ht) (by positivity))
      (fun hn t ht ↦ by
        have := mul_le_mul_of_nonneg_left (hn t ht) (by positivity : 0 ≤ 2 * Real.pi); linarith))
    (fun t _ ↦ (hΦ_diff t).hasDerivAt.ofReal_comp)
    (Complex.continuous_ofReal.comp hΦ'_cont).continuousOn
  have hcoef : 4 * Real.sqrt 2 / Real.sqrt μ =
      (4 / Real.sqrt (Real.pi * c₁)) * Real.sqrt A := by
    dsimp only [μ]
    rw [show 2 * Real.pi * (c₁ * A⁻¹) = 2 * (Real.pi * c₁) / A by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hne2 : Real.sqrt (Real.pi * c₁) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne3 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    field_simp [hne1, hne2, hne3]
  refine hvdC.trans ?_
  rw [hcoef]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (hΦ₀ y ⟨hxy.le, le_rfl⟩) hΦ'_int_le

/-- Near-endpoint stationary-phase bound via the second-derivative test: when a stationary point
`t₀ ∈ [x, y]` (`deriv F t₀ = 0`, `c₁ * A⁻¹ ≤ F'' ≤ C₂ * A⁻¹`) satisfies
`min (t₀ - x) (y - t₀) ≤ L₀ * √A` (`0 ≤ L₀`), both the integral and the stationary-phase main
term are bounded by an explicit multiple of
`(M₀ + M₁ * U) * ((max (A ^ (-1/2)) |F' x|)⁻¹ + (max (A ^ (-1/2)) |F' y|)⁻¹)`. -/
theorem norm_integral_stdExp_sub_mainTerm_le_of_min_dist_le
    {c₁ C₂ L₀ x y U A M₀ M₁ t₀ : ℝ} {F Φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hL₀ : 0 ≤ L₀)
    (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hF : ContDiff ℝ (4 : ℕ) F) (hΦ : ContDiff ℝ (2 : ℕ) Φ)
    (ht₀ : t₀ ∈ Set.Icc x y) (hF't₀ : deriv F t₀ = 0)
    (hcurv_lo : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t)
    (hcurv_hi : ∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ C₂ * A⁻¹)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁)
    (hnear : min (t₀ - x) (y - t₀) ≤ L₀ * Real.sqrt A) :
    ‖(∫ t in x..y, (Φ t : ℂ) * stdExp (F t)) -
        (Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
          (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      ((4 / Real.sqrt (Real.pi * c₁) + 1 / Real.sqrt c₁) * max 1 (C₂ * L₀)) *
        (M₀ + M₁ * U) *
        ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
  let K₁ : ℝ := max 1 (C₂ * L₀)
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hC₂_pos : 0 < C₂ := hc₁.trans_le hC₂
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΦ₀ t₀ ht₀)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hΦ₁ t₀ ht₀)
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hint_bd := norm_integral_mul_stdExp_le_of_contDiff_iteratedDeriv_two_ge hc₁ hxy hU hA
    (hF.of_le (by norm_num)) (hΦ.of_le (by norm_num))
    (fun t ht ↦ (hcurv_lo t ht).trans (le_abs_self _)) hΦ₀ hΦ₁
  have hmain_bd : ‖(Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
        (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      (1 / Real.sqrt c₁) * M₀ * Real.sqrt A := by
    have hF₂₀_pos : 0 < iteratedDeriv 2 F t₀ :=
      (mul_pos hc₁ (inv_pos.mpr hA)).trans_le (hcurv_lo t₀ ht₀)
    have hexp1 : ‖Complex.exp ((Real.pi : ℂ) * I / 4)‖ = 1 := by
      rw [show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_div, norm_mul, norm_mul, hexp1, one_mul, norm_stdExp, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      ← Real.sqrt_eq_rpow, abs_of_pos (Real.sqrt_pos.mpr hF₂₀_pos)]
    have hden : Real.sqrt c₁ / Real.sqrt A ≤ Real.sqrt (iteratedDeriv 2 F t₀) := by
      rw [← Real.sqrt_div hc₁.le, div_eq_mul_inv]; exact Real.sqrt_le_sqrt (hcurv_lo t₀ ht₀)
    refine (div_le_div₀ hM₀ (hΦ₀ t₀ ht₀)
      (div_pos (Real.sqrt_pos.mpr hc₁) (Real.sqrt_pos.mpr hA)) hden).trans_eq ?_
    have hc1_ne : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
    have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    field_simp [hc1_ne, hA_ne]
  have hend_bd : ∀ {z : ℝ}, z ∈ Set.Icc x y → |z - t₀| ≤ L₀ * Real.sqrt A →
      Real.sqrt A ≤ K₁ * (max (A ^ (-(1 / 2 : ℝ))) |deriv F z|)⁻¹ := by
    intro z hz hz_dist
    have hseg_bd : |∫ s in (0 : ℝ)..1, 1 * deriv (deriv F) (t₀ + s * (z - t₀))| ≤ C₂ * A⁻¹ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (zero_le_one' ℝ)
        (f := fun s ↦ 1 * deriv (deriv F) (t₀ + s * (z - t₀))) (g := fun _ ↦ C₂ * A⁻¹)
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hs' := Set.Ioc_subset_Icc_self hs
          have hmem : t₀ + s * (z - t₀) ∈ Set.Icc x y := by
            have heq : t₀ + s * (z - t₀) = (1 - s) • t₀ + s • z := by simp [smul_eq_mul]; ring
            exact heq ▸ convex_Icc x y ht₀ hz (sub_nonneg.mpr hs'.2) hs'.1 (by ring)
          have h2 : deriv (deriv F) (t₀ + s * (z - t₀)) =
              iteratedDeriv 2 F (t₀ + s * (z - t₀)) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [Real.norm_eq_abs, one_mul, h2,
            abs_of_pos ((mul_pos hc₁ (inv_pos.mpr hA)).trans_le (hcurv_lo _ hmem))]
          exact hcurv_hi _ hmem)
        (intervalIntegrable_const (μ := volume) (c := C₂ * A⁻¹))
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
    have hA_ident : A⁻¹ * Real.sqrt A = (Real.sqrt A)⁻¹ := by
      have hne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      field_simp [hne, hA.ne']; exact Real.sq_sqrt hA.le
    have hfz : |deriv F z| ≤ K₁ * (Real.sqrt A)⁻¹ := by
      rw [(taylor_segment_identities hF hF't₀ z).1, abs_mul]
      calc |z - t₀| * |∫ s in (0 : ℝ)..1, 1 * deriv (deriv F) (t₀ + s * (z - t₀))|
          ≤ (L₀ * Real.sqrt A) * (C₂ * A⁻¹) :=
            mul_le_mul hz_dist hseg_bd (abs_nonneg _) (by positivity)
        _ = (C₂ * L₀) * (Real.sqrt A)⁻¹ := by rw [show (L₀ * Real.sqrt A) * (C₂ * A⁻¹) =
            (C₂ * L₀) * (A⁻¹ * Real.sqrt A) by ring, hA_ident]
        _ ≤ K₁ * (Real.sqrt A)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hmax_le : max (A ^ (-(1 / 2 : ℝ))) |deriv F z| ≤ K₁ * (Real.sqrt A)⁻¹ := by
      rw [rpow_neg_half_eq_inv_sqrt hA]
      exact max_le (le_mul_of_one_le_left (by positivity) (le_max_left _ _)) hfz
    have hKeq : K₁⁻¹ * Real.sqrt A = (K₁ * (Real.sqrt A)⁻¹)⁻¹ := by rw [mul_inv, inv_inv]
    have hinv : K₁⁻¹ * Real.sqrt A ≤ (max (A ^ (-(1 / 2 : ℝ))) |deriv F z|)⁻¹ := by
      rw [hKeq]; exact inv_anti₀ (lt_max_of_lt_left (Real.rpow_pos_of_pos hA _)) hmax_le
    have := mul_le_mul_of_nonneg_left hinv hK₁_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK₁_pos.ne', one_mul] at this
  have hsqrt_le : Real.sqrt A ≤ K₁ *
      ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
        (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
    rcases min_le_iff.mp hnear with hx_near | hy_near
    · refine (hend_bd ⟨le_rfl, hxy.le⟩ ?_).trans ?_
      · rwa [abs_of_nonpos (by linarith [ht₀.1]), neg_sub]
      · rw [mul_add]; exact le_add_of_nonneg_right (by positivity)
    · refine (hend_bd ⟨hxy.le, le_rfl⟩ ?_).trans ?_
      · rwa [abs_of_nonneg (by linarith [ht₀.2])]
      · rw [mul_add]; exact le_add_of_nonneg_left (by positivity)
  calc ‖(∫ t in x..y, (Φ t : ℂ) * stdExp (F t)) -
        (Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
          (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖
      ≤ (4 / Real.sqrt (Real.pi * c₁)) * Real.sqrt A * (M₀ + M₁ * U) +
          (1 / Real.sqrt c₁) * M₀ * Real.sqrt A :=
        (norm_sub_le _ _).trans (add_le_add hint_bd hmain_bd)
    _ ≤ (4 / Real.sqrt (Real.pi * c₁) + 1 / Real.sqrt c₁) * (M₀ + M₁ * U) * Real.sqrt A := by
        have : 0 ≤ (1 / Real.sqrt c₁) * (M₁ * U) * Real.sqrt A := by positivity
        linarith
    _ ≤ ((4 / Real.sqrt (Real.pi * c₁) + 1 / Real.sqrt c₁) * K₁) * (M₀ + M₁ * U) *
          ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
        have := mul_le_mul_of_nonneg_left hsqrt_le
          (by positivity : 0 ≤ (4 / Real.sqrt (Real.pi * c₁) + 1 / Real.sqrt c₁) * (M₀ + M₁ * U))
        linarith

private lemma norm_integral_mul_stdExp_le_of_contDiff_deriv_ne_zero
    {c₁ x y U A M₀ M₁ : ℝ} {F Φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hF : ContDiff ℝ (2 : ℕ) F) (hΦ : ContDiff ℝ (1 : ℕ) Φ)
    (hcurv : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 F t|)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁)
    (hne : ∀ t ∈ Set.Icc x y, deriv F t ≠ 0) :
    ‖∫ t in x..y, (Φ t : ℂ) * stdExp (F t)‖ ≤
      max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) *
        ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΦ₀ y ⟨hxy.le, le_rfl⟩)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hΦ₁ x ⟨le_rfl, hxy.le⟩)
  have hU_nn : 0 ≤ U := (sub_pos.mpr hxy).le.trans hU
  set lam := min |deriv F x| |deriv F y|
  rcases le_or_gt lam (A ^ (-(1 / 2 : ℝ))) with hsmall | hlarge
  · have hend : Real.sqrt A ≤
        (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹ := by
      rcases min_cases |deriv F x| |deriv F y| with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hle : |deriv F x| ≤ A ^ (-(1 / 2 : ℝ)) := hmin ▸ hsmall
        rw [max_eq_left hle, rpow_neg_half_eq_inv_sqrt hA, inv_inv]
        exact le_add_of_nonneg_right (by positivity)
      · have hle : |deriv F y| ≤ A ^ (-(1 / 2 : ℝ)) := hmin ▸ hsmall
        rw [max_eq_left hle, rpow_neg_half_eq_inv_sqrt hA, inv_inv]
        exact le_add_of_nonneg_left (by positivity)
    calc ‖∫ t in x..y, (Φ t : ℂ) * stdExp (F t)‖
        ≤ (4 / Real.sqrt (Real.pi * c₁)) * Real.sqrt A * (M₀ + M₁ * U) :=
          norm_integral_mul_stdExp_le_of_contDiff_iteratedDeriv_two_ge hc₁ hxy hU hA hF hΦ
            hcurv hΦ₀ hΦ₁
      _ = (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) * Real.sqrt A := by ring
      _ ≤ max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) *
            ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
              (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
          gcongr; exact le_max_right _ _
  · have hF2_cont : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
    have hF1_diff : Differentiable ℝ (deriv F) := by
      simpa using hF.differentiable_iteratedDeriv 1 (by norm_cast)
    have hF0_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
    have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
    have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by norm_num)
    have hcurv_ne : ∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≠ 0 := fun t ht h0 ↦ by
      have := hcurv t ht; rw [h0, abs_zero] at this; linarith [mul_pos hc₁ (inv_pos.mpr hA)]
    have hcurv_sign : (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t) ∨
        (∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ -(c₁ * A⁻¹)) := by
      rcases const_sign_of_continuousOn_ne hxy.le hF2_cont.continuousOn hcurv_ne with hpos | hneg
      · left; intro t ht; have := hcurv t ht; rwa [abs_of_pos (hpos t ht)] at this
      · right; intro t ht; have := hcurv t ht; rw [abs_of_neg (hneg t ht)] at this; linarith
    have hΦ'_int_le : (∫ t in x..y, |deriv Φ t|) ≤ M₁ * U := by
      have h1 : (∫ t in x..y, |deriv Φ t|) ≤ ∫ _ in x..y, M₁ :=
        intervalIntegral.integral_mono_on hxy.le
          (hΦ'_cont.norm.intervalIntegrable _ _) intervalIntegrable_const hΦ₁
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hU hM₁ |>.trans_eq (mul_comm _ _))
    have hlam_pos : 0 < lam := (Real.rpow_pos_of_pos hA _).trans hlarge
    have hmono : MonotoneOn (deriv F) (Set.Icc x y) ∨ AntitoneOn (deriv F) (Set.Icc x y) := by
      rcases hcurv_sign with hp | hn
      · left
        refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hF1_diff.continuous.continuousOn
          hF1_diff.differentiableOn fun t ht ↦ ?_
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
        exact (mul_pos hc₁ (inv_pos.mpr hA)).le.trans (hp t (interior_subset ht))
      · right
        refine antitoneOn_of_deriv_nonpos (convex_Icc x y) hF1_diff.continuous.continuousOn
          hF1_diff.differentiableOn fun t ht ↦ ?_
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
        exact (hn t (interior_subset ht)).trans (by linarith [mul_pos hc₁ (inv_pos.mpr hA)])
    have hf'_ge : ∀ t ∈ Set.Icc x y, lam ≤ |deriv F t| := by
      rcases const_sign_of_continuousOn_ne hxy.le hF1_diff.continuous.continuousOn hne with hp | hn
      · intro t ht; rw [abs_of_pos (hp t ht)]
        rcases hmono with hinc | hdec
        · exact (min_le_left _ _).trans ((abs_of_pos (hp x ⟨le_rfl, hxy.le⟩)).symm ▸
            hinc ⟨le_rfl, hxy.le⟩ ht ht.1)
        · exact (min_le_right _ _).trans ((abs_of_pos (hp y ⟨hxy.le, le_rfl⟩)).symm ▸
            hdec ht ⟨hxy.le, le_rfl⟩ ht.2)
      · intro t ht; rw [abs_of_neg (hn t ht)]
        rcases hmono with hinc | hdec
        · have := hinc ht ⟨hxy.le, le_rfl⟩ ht.2
          have h1 : |deriv F y| = -deriv F y := abs_of_neg (hn y ⟨hxy.le, le_rfl⟩)
          exact (min_le_right _ _).trans (by linarith)
        · have := hdec ⟨le_rfl, hxy.le⟩ ht ht.1
          have h1 : |deriv F x| = -deriv F x := abs_of_neg (hn x ⟨le_rfl, hxy.le⟩)
          exact (min_le_left _ _).trans (by linarith)
    have h1 := norm_integral_mul_stdExp_le_of_monotone_deriv hxy.le hlam_pos
      (fun t _ ↦ (hF0_diff t).hasDerivAt) hF1_diff.continuous.continuousOn
      hmono hf'_ge (fun t _ ↦ (hΦ_diff t).hasDerivAt) hΦ'_cont.continuousOn
      (hΦ₀ y ⟨hxy.le, le_rfl⟩) hΦ'_int_le
    have hinv_le : lam⁻¹ ≤
        (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹ := by
      rw [max_eq_right (hlarge.le.trans (min_le_left _ _)),
        max_eq_right (hlarge.le.trans (min_le_right _ _))]
      rcases min_cases |deriv F x| |deriv F y| with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · change (min |deriv F x| |deriv F y|)⁻¹ ≤ _; rw [hmin]
        exact le_add_of_nonneg_right (by positivity)
      · change (min |deriv F x| |deriv F y|)⁻¹ ≤ _; rw [hmin]
        exact le_add_of_nonneg_left (by positivity)
    calc ‖∫ t in x..y, (Φ t : ℂ) * stdExp (F t)‖
        ≤ (1 / Real.pi) * (M₀ + M₁ * U) * lam⁻¹ := h1.trans_eq (by ring)
      _ ≤ max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) *
            ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
              (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
          gcongr; exact le_max_left _ _

/-- Non-stationary $C^2$ oscillatory integral bound on `[x, y]`: if `f ∈ C^2[x, y]`,
`φ ∈ C^1[x, y]`, `c₁ * A⁻¹ ≤ |f''(t)|` (`0 < c₁`, `0 < A`), `|φ(t)| ≤ M₀`, `|φ'(t)| ≤ M₁`
(`y - x ≤ U`), and `f'(t) ≠ 0` on `[x, y]`, then
`‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖` is bounded by an explicit multiple of
`(M₀ + M₁ * U) * ((max (A ^ (-1/2)) |f'(x)|)⁻¹ + (max (A ^ (-1/2)) |f'(y)|)⁻¹)`. -/
theorem norm_integral_mul_stdExp_le_of_derivWithin_ne_zero
    {c₁ x y U A M₀ M₁ : ℝ} {f φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hf : ContDiffOn ℝ 2 f (Set.Icc x y))
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc x y))
    (hcurv : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDerivWithin 2 f (Set.Icc x y) t|)
    (hφ₀ : ∀ t ∈ Set.Icc x y, |φ t| ≤ M₀)
    (hφ₁ : ∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ M₁)
    (hne : ∀ t ∈ Set.Icc x y, derivWithin f (Set.Icc x y) t ≠ 0) :
    ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
      max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) *
        ((max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹) := by
  obtain ⟨F, hF_cd, hF_eq, hF_iter⟩ := exists_contDiff_eqOn_Icc 2 hxy hf
  obtain ⟨Φ, hΦ_cd, hΦ_eq, hΦ_iter⟩ := exists_contDiff_eqOn_Icc 1 hxy hφ
  have hF1 : ∀ t ∈ Set.Icc x y, deriv F t = derivWithin f (Set.Icc x y) t := fun t ht ↦ by
    simpa using hF_iter 1 (by omega) t ht
  have hΦ1 : ∀ t ∈ Set.Icc x y, deriv Φ t = derivWithin φ (Set.Icc x y) t := fun t ht ↦ by
    simpa using hΦ_iter 1 (by omega) t ht
  have hint_eq : (∫ t in x..y, (φ t : ℂ) * stdExp (f t)) =
      ∫ t in x..y, (Φ t : ℂ) * stdExp (F t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hxy.le] at ht; rw [hΦ_eq t ht, hF_eq t ht]
  rw [hint_eq, ← hF1 x ⟨le_rfl, hxy.le⟩, ← hF1 y ⟨hxy.le, le_rfl⟩]
  exact norm_integral_mul_stdExp_le_of_contDiff_deriv_ne_zero hc₁ hxy hU hA hF_cd hΦ_cd
    (fun t ht ↦ hF_iter 2 le_rfl t ht ▸ hcurv t ht)
    (fun t ht ↦ hΦ_eq t ht ▸ hφ₀ t ht)
    (fun t ht ↦ hΦ1 t ht ▸ hφ₁ t ht)
    (fun t ht ↦ hF1 t ht ▸ hne t ht)

/-- Non-stationary $C^2$ oscillatory integral bound for functions smooth on an open neighborhood
`V` of `[x, y]`, stated directly in terms of `deriv` and `iteratedDeriv`. -/
theorem norm_integral_mul_stdExp_le_of_deriv_ne_zero
    {c₁ x y U A M₀ M₁ : ℝ} {f φ : ℝ → ℝ} {V : Set ℝ}
    (hc₁ : 0 < c₁) (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hV_open : IsOpen V) (hV_sub : Set.Icc x y ⊆ V)
    (hf : ContDiffOn ℝ 2 f V) (hφ : ContDiffOn ℝ 1 φ V)
    (hcurv : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 f t|)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv φ t| ≤ M₁)
    (hne : ∀ t ∈ Set.Icc x y, deriv f t ≠ 0) :
    ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
      max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)) * (M₀ + M₁ * U) *
        ((max (A ^ (-(1 / 2 : ℝ))) |deriv f x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv f y|)⁻¹) := by
  obtain ⟨hf_it, hf_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 2) hxy hV_open hV_sub hf
  obtain ⟨_, hφ_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 1) hxy hV_open hV_sub hφ
  rw [← hf_d (by omega) x ⟨le_rfl, hxy.le⟩, ← hf_d (by omega) y ⟨hxy.le, le_rfl⟩]
  exact norm_integral_mul_stdExp_le_of_derivWithin_ne_zero hc₁ hxy hU hA
    (hf.mono hV_sub) (hφ.mono hV_sub)
    (fun t ht ↦ (hf_it 2 le_rfl t ht).symm ▸ hcurv t ht) hΦ₀
    (fun t ht ↦ (hφ_d le_rfl t ht).symm ▸ hΦ₁ t ht)
    (fun t ht ↦ (hf_d (by omega) t ht).symm ▸ hne t ht)

/-- Existential form of the non-stationary $C^2$ oscillatory integral bound on `[x, y]`. -/
theorem exists_norm_integral_stdExp_le_of_deriv_ne_zero {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A M₀ M₁ : ℝ} {f φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A →
      ContDiffOn ℝ 2 f (Set.Icc x y) → ContDiffOn ℝ 1 φ (Set.Icc x y) →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDerivWithin 2 f (Set.Icc x y) t|) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ M₀) →
      (∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ M₁) →
      (∀ t ∈ Set.Icc x y, derivWithin f (Set.Icc x y) t ≠ 0) →
      ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
        C * (M₀ + M₁ * U) *
          ((max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹) :=
  ⟨max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁)),
    lt_max_of_lt_left (div_pos one_pos Real.pi_pos),
    fun hxy hU hA hf hφ hcurv hφ₀ hφ₁ hne ↦
      norm_integral_mul_stdExp_le_of_derivWithin_ne_zero hc₁ hxy hU hA hf hφ hcurv hφ₀ hφ₁ hne⟩

end Papers.arxiv_2505_14228
