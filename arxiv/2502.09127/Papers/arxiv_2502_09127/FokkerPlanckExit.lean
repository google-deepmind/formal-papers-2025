module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_09127.FokkerPlanckGreen
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fokker-Planck Exit Boundary Problem and Laplace-Space Green's Function

This module formalizes Appendix C (Eqs. `(C1)`--`(C6)` and exit probabilities) of Pal, Dagdug,
Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`) for one-
dimensional diffusion with diffusivity `D > 0` in an absorbing interval `[0, l]`.

## Main declarations

* `Papers.«arxiv-2502.09127».ExitSide`: binary exit-boundary outcome type (`left`, `right`).
* `Papers.«arxiv-2502.09127».fpDensity`, `Papers.«arxiv-2502.09127».fpDensity_pde`:
  eigenfunction series density `p₀(x, t)` solving Eq. `(C1)` and `p₀(0, t) = p₀(l, t) = 0`.
* `Papers.«arxiv-2502.09127».fpGreenLaplace`, `Papers.«arxiv-2502.09127».fpGreenLaplace_deriv_jump`:
  Laplace-space Green's function `\widetilde{p}₀(x, s)` solving `s p̃ - δ(x - x₀) = D ∂_x^2 p̃`.
* `Papers.«arxiv-2502.09127».fpRightCurrentLaplace`,
  `Papers.«arxiv-2502.09127».fpLeftCurrentLaplace`:
  boundary flux Laplace transforms Eq. `(C2)` and exit-probability limits (`x₀ / l`, `1 - x₀ / l`).
* `Papers.«arxiv-2502.09127».fpRightCondLaplace`, `Papers.«arxiv-2502.09127».fpLeftCondLaplace`,
  `Papers.«arxiv-2502.09127».fpUncondLaplace`:
  conditional and unconditional first-passage Laplace transforms Eqs. `(C3)`--`(C4)` with small-`s`
  limits recovering the 1st and 2nd moments Eqs. `(C5)`--`(C6)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2502_09127


/-! ## 4. Conditional & Unconditional Laplace Transforms Eqs. (C3)-(C4) and Small-`s` Limits -/

/-- Conditional first-passage time Laplace transform `\widetilde{T}₀⁺(u, s)` through `x = l`
(Eq. `(C3)`), with scaled starting position `u = x₀ / l`. -/
def fpRightCondLaplace (D l u s : ℝ) : ℝ :=
  Real.sinh (u * l * Real.sqrt (s / D)) / (u * Real.sinh (l * Real.sqrt (s / D)))

theorem fpRightCondLaplace_def :
    fpRightCondLaplace = fun D l u s ↦
      Real.sinh (u * l * Real.sqrt (s / D)) / (u * Real.sinh (l * Real.sqrt (s / D))) := by
  funext D l u s; rw [fpRightCondLaplace]

@[simp]
theorem fpRightCondLaplace_apply (D l u s : ℝ) :
    fpRightCondLaplace D l u s =
      Real.sinh (u * l * Real.sqrt (s / D)) / (u * Real.sinh (l * Real.sqrt (s / D))) := by
  rw [fpRightCondLaplace]

/-- Conditional first-passage time Laplace transform `\widetilde{T}₀⁻(u, s)` through `x = 0`
(Eq. `(C3)`), with scaled starting position `u = x₀ / l`. -/
def fpLeftCondLaplace (D l u s : ℝ) : ℝ :=
  Real.sinh ((1 - u) * l * Real.sqrt (s / D)) / ((1 - u) * Real.sinh (l * Real.sqrt (s / D)))

theorem fpLeftCondLaplace_def :
    fpLeftCondLaplace = fun D l u s ↦
      Real.sinh ((1 - u) * l * Real.sqrt (s / D)) /
        ((1 - u) * Real.sinh (l * Real.sqrt (s / D))) := by
  funext D l u s; rw [fpLeftCondLaplace]

@[simp]
theorem fpLeftCondLaplace_apply (D l u s : ℝ) :
    fpLeftCondLaplace D l u s =
      Real.sinh ((1 - u) * l * Real.sqrt (s / D)) /
        ((1 - u) * Real.sinh (l * Real.sqrt (s / D))) := by
  rw [fpLeftCondLaplace]

/-- Unconditional first-passage time Laplace transform `\widetilde{T}₀(u, s)` (Eq. `(C4)`). -/
def fpUncondLaplace (D l u s : ℝ) : ℝ :=
  (Real.sinh (u * l * Real.sqrt (s / D)) + Real.sinh ((1 - u) * l * Real.sqrt (s / D))) /
    Real.sinh (l * Real.sqrt (s / D))

theorem fpUncondLaplace_def :
    fpUncondLaplace = fun D l u s ↦
      (Real.sinh (u * l * Real.sqrt (s / D)) + Real.sinh ((1 - u) * l * Real.sqrt (s / D))) /
        Real.sinh (l * Real.sqrt (s / D)) := by
  funext D l u s; rw [fpUncondLaplace]

@[simp]
theorem fpUncondLaplace_apply (D l u s : ℝ) :
    fpUncondLaplace D l u s =
      (Real.sinh (u * l * Real.sqrt (s / D)) + Real.sinh ((1 - u) * l * Real.sqrt (s / D))) /
        Real.sinh (l * Real.sqrt (s / D)) := by
  rw [fpUncondLaplace]

theorem fpLeftCondLaplace_eq_fpRightCondLaplace (D l u s : ℝ) :
    fpLeftCondLaplace D l u s = fpRightCondLaplace D l (1 - u) s := by
  rw [fpLeftCondLaplace_apply, fpRightCondLaplace_apply]

theorem fpRightCurrentLaplace_eq_mul_cond {D l u s : ℝ} (hu : u ≠ 0) :
    fpRightCurrentLaplace D l (u * l) s = u * fpRightCondLaplace D l u s := by
  rw [fpRightCurrentLaplace_apply, fpRightCondLaplace_apply]; field_simp [hu]

theorem fpLeftCurrentLaplace_eq_mul_cond {D l u s : ℝ} (hu : u ≠ 1) :
    fpLeftCurrentLaplace D l (u * l) s = (1 - u) * fpLeftCondLaplace D l u s := by
  rw [fpLeftCurrentLaplace_apply, fpLeftCondLaplace_apply, show l - u * l = (1 - u) * l by ring]
  field_simp [sub_ne_zero.mpr hu.symm]

theorem fpUncondLaplace_eq_add_currents (D l u s : ℝ) :
    fpUncondLaplace D l u s =
      fpRightCurrentLaplace D l (u * l) s + fpLeftCurrentLaplace D l (u * l) s := by
  rw [fpUncondLaplace_apply, fpRightCurrentLaplace_apply, fpLeftCurrentLaplace_apply,
    show l - u * l = (1 - u) * l by ring, add_div]

theorem fpUncondLaplace_eq_convex_comb {D l u s : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    fpUncondLaplace D l u s =
      u * fpRightCondLaplace D l u s + (1 - u) * fpLeftCondLaplace D l u s := by
  rw [fpUncondLaplace_eq_add_currents, fpRightCurrentLaplace_eq_mul_cond hu0,
    fpLeftCurrentLaplace_eq_mul_cond hu1]

theorem fpRightCondLaplace_pos {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : 0 < fpRightCondLaplace D l u s := by
  rcases hu with ⟨hu0, _⟩; rw [fpRightCondLaplace_apply]
  have hα : 0 < Real.sqrt (s / D) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity))
    (mul_pos hu0 (Real.sinh_pos_iff.mpr (by positivity)))

theorem fpLeftCondLaplace_pos {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : 0 < fpLeftCondLaplace D l u s := by
  rw [fpLeftCondLaplace_eq_fpRightCondLaplace]
  exact fpRightCondLaplace_pos hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩ hs

theorem fpUncondLaplace_pos {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : 0 < fpUncondLaplace D l u s := by
  rw [fpUncondLaplace_eq_convex_comb hu.1.ne' hu.2.ne]
  have hr := fpRightCondLaplace_pos hD hl hu hs
  have hl' := fpLeftCondLaplace_pos hD hl hu hs
  nlinarith [hu.1, sub_pos.mpr hu.2]

theorem fpRightCondLaplace_lt_one {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : fpRightCondLaplace D l u s < 1 := by
  rcases hu with ⟨hu0, hu1⟩; rw [fpRightCondLaplace_apply]
  have hα : 0 < Real.sqrt (s / D) := Real.sqrt_pos.mpr (by positivity)
  refine (div_lt_one (mul_pos hu0 (Real.sinh_pos_iff.mpr (by positivity)))).2 ?_
  let g : ℝ → ℝ := fun x ↦ u * Real.sinh x - Real.sinh (u * x)
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hdg : HasDerivAt g (u * Real.cosh x - u * Real.cosh (u * x)) x :=
      ((Real.hasDerivAt_sinh x).const_mul u).fun_sub (by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul u).sinh)
    have hcosh : Real.cosh (u * x) < Real.cosh x :=
      Real.cosh_strictMonoOn (mem_Ici.mpr (mul_nonneg hu0.le hx.le)) hx.le (by nlinarith)
    rw [hdg.deriv]; nlinarith
  have hlt := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity))
    (show (0 : ℝ) < l * Real.sqrt (s / D) by positivity)
  dsimp [g] at hlt; rw [mul_zero, Real.sinh_zero, sub_zero, mul_zero] at hlt
  rw [mul_assoc]; linarith

theorem fpLeftCondLaplace_lt_one {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : fpLeftCondLaplace D l u s < 1 := by
  rw [fpLeftCondLaplace_eq_fpRightCondLaplace]
  exact fpRightCondLaplace_lt_one hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩ hs

theorem fpUncondLaplace_lt_one {D l u s : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1)
    (hs : 0 < s) : fpUncondLaplace D l u s < 1 := by
  rw [fpUncondLaplace_eq_convex_comb hu.1.ne' hu.2.ne]
  have hr := fpRightCondLaplace_lt_one hD hl hu hs
  have hl' := fpLeftCondLaplace_lt_one hD hl hu hs
  nlinarith [hu.1, sub_pos.mpr hu.2]

private lemma abs_sinh_sub_poly5_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 := by
  have hb1 := Real.exp_bound hx (n := 7) (by norm_num)
  have hb2 := Real.exp_bound (by simpa [abs_neg] using hx : |-x| ≤ 1) (n := 7) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hsum2 : ∑ m ∈ Finset.range 7, (-x) ^ m / (m.factorial : ℝ) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum1] at hb1; rw [hsum2, abs_neg] at hb2
  have hconst : |x| ^ 7 * (((7 : ℕ).succ : ℝ) / (((7 : ℕ).factorial : ℝ) * (7 : ℕ))) ≤
      |x| ^ 7 := mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  have hdiff : Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120) =
      (1 / 2) * ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
          x ^ 5 / 120 + x ^ 6 / 720)) -
        (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 -
          x ^ 5 / 120 + x ^ 6 / 720))) := by
    rw [Real.sinh_eq]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_sub
    (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720))
    (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720))
  linarith

private lemma tendsto_of_abs_sub_le_mul_sq {f : ℝ → ℝ} {L C : ℝ}
    (hb : ∀ᶠ α in 𝓝[>] 0, |f α - L| ≤ C * α ^ 2) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hCsq : Tendsto (fun α : ℝ ↦ C * α ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ C * α ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hCsq.neg.const_add L)
    (by simpa using hCsq.const_add L)
    (hb.mono fun _ h ↦ by linarith [(abs_sub_le_iff.1 h).2])
    (hb.mono fun _ h ↦ by linarith [(abs_sub_le_iff.1 h).1])

private lemma tendsto_sinh_div_self :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  have hder : Tendsto (fun x : ℝ ↦ (Real.sinh x - Real.sinh 0) / (x - 0)) (𝓝[≠] 0)
      (𝓝 (Real.cosh 0)) :=
    (Real.hasDerivAt_sinh 0).tendsto_slope_zero.congr' (Eventually.of_forall fun x ↦ by
      simp [Real.sinh_zero, div_eq_inv_mul])
  rw [Real.cosh_zero] at hder
  refine (hder.mono_left (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ (mem_Ioi.mp hx).ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [Real.sinh_zero]

private lemma tendsto_sqrt_div_zero {D l : ℝ} (hD : 0 < D) (hl : 0 < l) :
    Tendsto (fun s : ℝ ↦ l * Real.sqrt (s / D)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by have hc : ContinuousAt (fun s : ℝ ↦ l * Real.sqrt (s / D)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact mul_pos hl (Real.sqrt_pos.mpr (div_pos hs hD)))

/-- Exit-probability limit for the right boundary (Appendix C):
`\widetilde{J}₀⁺(x₀, s) → x₀ / l` as `s → 0⁺`. -/
theorem tendsto_fpRightCurrentLaplace_zero {D l : ℝ} (hD : 0 < D) (hl : 0 < l) (x₀ : ℝ) :
    Tendsto (fun s ↦ fpRightCurrentLaplace D l x₀ s) (𝓝[>] 0) (𝓝 (x₀ / l)) := by
  by_cases hx₀ : x₀ = 0
  · simp [fpRightCurrentLaplace_apply, hx₀]
  · have hpos : ∀ c : ℝ, 0 < c →
        Tendsto (fun α : ℝ ↦ Real.sinh (c * α) / (c * α)) (𝓝[>] 0) (𝓝 1) := fun c hc ↦
      tendsto_sinh_div_self.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have hc0 : ContinuousAt (fun α : ℝ ↦ c * α) 0 := by fun_prop
            simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with α (hα' : 0 < α); exact mul_pos hc hα'))
    have hnum : Tendsto (fun α : ℝ ↦ Real.sinh ((x₀ / l) * α) / ((x₀ / l) * α))
        (𝓝[>] 0) (𝓝 1) := by
      rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
      · refine (hpos (-x₀ / l) (div_pos (neg_pos.mpr hx_neg) hl)).congr'
          (Eventually.of_forall fun α ↦ ?_)
        rw [show -x₀ / l * α = -(x₀ / l * α) by ring, Real.sinh_neg, neg_div_neg_eq]
      · exact hpos (x₀ / l) (div_pos hx_pos hl)
    have hquot : Tendsto (fun α : ℝ ↦ (x₀ / l) *
        ((Real.sinh ((x₀ / l) * α) / ((x₀ / l) * α)) / (Real.sinh α / α)))
        (𝓝[>] 0) (𝓝 (x₀ / l)) := by
      simpa using (hnum.div tendsto_sinh_div_self one_ne_zero).const_mul (x₀ / l)
    refine (hquot.comp (tendsto_sqrt_div_zero hD hl)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hαs : l * Real.sqrt (s / D) ≠ 0 := (mul_pos hl (Real.sqrt_pos.mpr (div_pos hs hD))).ne'
    rw [Function.comp_apply, fpRightCurrentLaplace_apply,
      show x₀ * Real.sqrt (s / D) = (x₀ / l) * (l * Real.sqrt (s / D)) by field_simp [hl.ne']]
    field_simp [div_ne_zero hx₀ hl.ne', hαs]

/-- Exit-probability limit for the left boundary (Appendix C):
`\widetilde{J}₀⁻(x₀, s) → 1 - x₀ / l` as `s → 0⁺`. -/
theorem tendsto_fpLeftCurrentLaplace_zero {D l : ℝ} (hD : 0 < D) (hl : 0 < l) (x₀ : ℝ) :
    Tendsto (fun s ↦ fpLeftCurrentLaplace D l x₀ s) (𝓝[>] 0) (𝓝 (1 - x₀ / l)) := by
  have hlim := tendsto_fpRightCurrentLaplace_zero hD hl (l - x₀)
  rw [show (l - x₀) / l = 1 - x₀ / l by field_simp [hl.ne']] at hlim
  simpa [fpLeftCurrentLaplace_apply, fpRightCurrentLaplace_apply] using hlim

/-- Limit `\widetilde{T}₀⁺(u, s) → 1` as `s → 0⁺`. -/
theorem tendsto_fpRightCondLaplace_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ fpRightCondLaplace D l u s) (𝓝[>] 0) (𝓝 1) := by
  have hdiv := (tendsto_fpRightCurrentLaplace_zero hD hl (u * l)).div_const u
  rw [show (u * l) / l / u = 1 by field_simp [hl.ne', hu.1.ne']] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun s ↦ ?_)
  rw [fpRightCurrentLaplace_eq_mul_cond hu.1.ne']; field_simp [hu.1.ne']

/-- Limit `\widetilde{T}₀⁻(u, s) → 1` as `s → 0⁺`. -/
theorem tendsto_fpLeftCondLaplace_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ fpLeftCondLaplace D l u s) (𝓝[>] 0) (𝓝 1) := by
  simpa [fpLeftCondLaplace_eq_fpRightCondLaplace] using
    tendsto_fpRightCondLaplace_zero hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

/-- Limit `\widetilde{T}₀(u, s) → 1` as `s → 0⁺`. -/
theorem tendsto_fpUncondLaplace_zero {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ fpUncondLaplace D l u s) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun s ↦ fpUncondLaplace D l u s) =
      (fun s ↦ u * fpRightCondLaplace D l u s + (1 - u) * fpLeftCondLaplace D l u s) :=
    funext fun s ↦ fpUncondLaplace_eq_convex_comb hu.1.ne' hu.2.ne
  rw [heq]
  convert ((tendsto_fpRightCondLaplace_zero hD hl hu).const_mul u).add
    ((tendsto_fpLeftCondLaplace_zero hD hl hu).const_mul (1 - u)) using 1; ring

private lemma tendsto_cond_one_sub_div_sq {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fun α : ℝ ↦ (1 - Real.sinh (u * α) / (u * Real.sinh α)) / α ^ 2)
      (𝓝[>] 0) (𝓝 ((1 - u ^ 2) / 6)) := by
  rcases hu with ⟨hu0, hu1⟩
  let R : ℝ → ℝ := fun x ↦ Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)
  let num : ℝ → ℝ := fun α ↦ (u * Real.sinh α - Real.sinh (u * α)) / (u * α ^ 3)
  have hnum_tendsto : Tendsto num (𝓝[>] 0) (𝓝 ((1 - u ^ 2) / 6)) := by
    refine tendsto_of_abs_sub_le_mul_sq (C := 3) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
    rcases hα with ⟨hα0, hα1⟩
    have hR1 : |R α| ≤ α ^ 7 := by
      have h := abs_sinh_sub_poly5_le (by rw [abs_of_pos hα0]; exact hα1.le)
      rwa [abs_of_pos hα0] at h
    have hR2 : |R (u * α)| ≤ (u * α) ^ 7 := by
      have h := abs_sinh_sub_poly5_le (by rw [abs_of_pos (mul_pos hu0 hα0)]; nlinarith)
      rwa [abs_of_pos (mul_pos hu0 hα0)] at h
    have hdiff : num α - (1 - u ^ 2) / 6 =
        (u * α ^ 5 * ((1 - u ^ 4) / 120) + u * R α - R (u * α)) / (u * α ^ 3) := by
      have hs1 : Real.sinh α = α + α ^ 3 / 6 + α ^ 5 / 120 + R α := by dsimp [R]; ring
      have hs2 : Real.sinh (u * α) =
          u * α + (u * α) ^ 3 / 6 + (u * α) ^ 5 / 120 + R (u * α) := by dsimp [R]; ring
      dsimp [num]; rw [hs1, hs2]; field_simp [hu0.ne', hα0.ne']; ring
    have hu4 : |1 - u ^ 4| ≤ 1 := by
      have h4 : u ^ 4 ≤ 1 := pow_le_one₀ hu0.le hu1.le
      rw [abs_of_nonneg (by linarith)]
      linarith [pow_nonneg hu0.le 4]
    have hα7 : α ^ 7 ≤ α ^ 5 := by nlinarith [pow_nonneg hα0.le 5, show α ^ 2 ≤ 1 by nlinarith]
    have hu7 : u ^ 7 ≤ u := by nlinarith [pow_le_one₀ (n := 6) hu0.le hu1.le]
    have hnum_le : |u * α ^ 5 * ((1 - u ^ 4) / 120) + u * R α - R (u * α)| ≤ 3 * u * α ^ 5 := by
      calc |u * α ^ 5 * ((1 - u ^ 4) / 120) + u * R α - R (u * α)|
          ≤ |u * α ^ 5 * ((1 - u ^ 4) / 120)| + |u * R α| + |R (u * α)| := by
            linarith [abs_sub (u * α ^ 5 * ((1 - u ^ 4) / 120) + u * R α) (R (u * α)),
              abs_add_le (u * α ^ 5 * ((1 - u ^ 4) / 120)) (u * R α)]
        _ = u * α ^ 5 * (|1 - u ^ 4| / 120) + u * |R α| + |R (u * α)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hu0, abs_of_pos (pow_pos hα0 5),
              abs_of_pos (by norm_num : (0 : ℝ) < 120)]
        _ ≤ u * α ^ 5 * (1 / 120) + u * α ^ 7 + u ^ 7 * α ^ 7 := by
            gcongr; simpa [mul_pow] using hR2
        _ ≤ u * α ^ 5 * (1 / 120) + u * α ^ 5 + u * α ^ 5 := by gcongr
        _ ≤ 3 * u * α ^ 5 := by linarith [show 0 ≤ u * α ^ 5 by positivity]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < u * α ^ 3)]
    calc |u * α ^ 5 * ((1 - u ^ 4) / 120) + u * R α - R (u * α)| / (u * α ^ 3)
        ≤ (3 * u * α ^ 5) / (u * α ^ 3) := by gcongr
      _ = 3 * α ^ 2 := by field_simp [hu0.ne', hα0.ne']
  have hq : Tendsto (fun α : ℝ ↦ num α / (Real.sinh α / α)) (𝓝[>] 0) (𝓝 ((1 - u ^ 2) / 6)) := by
    simpa only [div_one, Pi.div_def] using hnum_tendsto.div tendsto_sinh_div_self one_ne_zero
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hsinh : Real.sinh α ≠ 0 := (Real.sinh_pos_iff.mpr hα).ne'
  dsimp [num]; field_simp [hu0.ne', hα.ne', hsinh]

private lemma tendsto_cond_second_moment_alpha {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto
      (fun α : ℝ ↦ (α ^ 2 * ((1 - u ^ 2) / 6) - (1 - Real.sinh (u * α) / (u * Real.sinh α))) /
        (α ^ 4 / 2)) (𝓝[>] 0) (𝓝 ((7 - 10 * u ^ 2 + 3 * u ^ 4) / 180)) := by
  rcases hu with ⟨hu0, hu1⟩
  let R : ℝ → ℝ := fun x ↦ Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)
  let num : ℝ → ℝ := fun α ↦
    2 * (u * Real.sinh α * α ^ 2 * ((1 - u ^ 2) / 6) - (u * Real.sinh α - Real.sinh (u * α))) /
      (u * α ^ 5)
  have hnum_tendsto : Tendsto num (𝓝[>] 0) (𝓝 ((7 - 10 * u ^ 2 + 3 * u ^ 4) / 180)) := by
    refine tendsto_of_abs_sub_le_mul_sq (C := 8) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
    rcases hα with ⟨hα0, hα1⟩
    have hR1 : |R α| ≤ α ^ 7 := by
      have h := abs_sinh_sub_poly5_le (by rw [abs_of_pos hα0]; exact hα1.le)
      rwa [abs_of_pos hα0] at h
    have hR2 : |R (u * α)| ≤ (u * α) ^ 7 := by
      have h := abs_sinh_sub_poly5_le (by rw [abs_of_pos (mul_pos hu0 hα0)]; nlinarith)
      rwa [abs_of_pos (mul_pos hu0 hα0)] at h
    let p1 : ℝ := u * (α ^ 5 / 120 + R α) * α ^ 2 * ((1 - u ^ 2) / 6)
    let rem : ℝ := p1 - u * R α + R (u * α)
    have hdiff : num α - (7 - 10 * u ^ 2 + 3 * u ^ 4) / 180 = (2 * rem) / (u * α ^ 5) := by
      have hs1 : Real.sinh α = α + α ^ 3 / 6 + α ^ 5 / 120 + R α := by dsimp [R]; ring
      have hs2 : Real.sinh (u * α) =
          u * α + (u * α) ^ 3 / 6 + (u * α) ^ 5 / 120 + R (u * α) := by dsimp [R]; ring
      dsimp [num, rem, p1]; rw [hs1, hs2]; field_simp [hu0.ne', hα0.ne']; ring
    have hu2 : |1 - u ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg u]⟩
    have hα9 : α ^ 9 ≤ α ^ 7 := by nlinarith [pow_nonneg hα0.le 7, show α ^ 2 ≤ 1 by nlinarith]
    have hu7 : u ^ 7 ≤ u := by nlinarith [pow_le_one₀ (n := 6) hu0.le hu1.le]
    have hpart1 : |p1| ≤ 2 * u * α ^ 7 := by
      dsimp [p1]
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hu0, abs_of_pos (pow_pos hα0 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hsum : |α ^ 5 / 120 + R α| ≤ α ^ 5 + α ^ 7 := by
        have htri := abs_add_le (α ^ 5 / 120) (R α)
        rw [abs_of_pos (by positivity : 0 < α ^ 5 / 120)] at htri
        linarith [show 0 ≤ α ^ 5 by positivity]
      calc u * |α ^ 5 / 120 + R α| * α ^ 2 * (|1 - u ^ 2| / 6)
          ≤ u * (α ^ 5 + α ^ 7) * α ^ 2 * (1 / 6) := by gcongr
        _ ≤ (u * α ^ 7 + u * α ^ 7) / 6 := by nlinarith [show u * α ^ 9 ≤ u * α ^ 7 by gcongr]
        _ ≤ 2 * u * α ^ 7 := by nlinarith [show 0 ≤ u * α ^ 7 by positivity]
    have hrem : |rem| ≤ 4 * u * α ^ 7 := by
      calc |rem| ≤ |p1| + |u * R α| + |R (u * α)| := by
            dsimp [rem]; linarith [abs_add_le (p1 - u * R α) (R (u * α)), abs_sub p1 (u * R α)]
        _ ≤ 2 * u * α ^ 7 + u * α ^ 7 + u ^ 7 * α ^ 7 := by
            gcongr; · rw [abs_mul, abs_of_pos hu0]; gcongr
            · simpa [mul_pow] using hR2
        _ ≤ 4 * u * α ^ 7 := by nlinarith [show u ^ 7 * α ^ 7 ≤ u * α ^ 7 by gcongr]
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < u * α ^ 5)]
    calc |2 * rem| / (u * α ^ 5) = 2 * |rem| / (u * α ^ 5) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (4 * u * α ^ 7) / (u * α ^ 5) := by gcongr
      _ = 8 * α ^ 2 := by field_simp [hu0.ne', hα0.ne']; ring
  have hq : Tendsto (fun α : ℝ ↦ num α / (Real.sinh α / α)) (𝓝[>] 0)
      (𝓝 ((7 - 10 * u ^ 2 + 3 * u ^ 4) / 180)) := by
    simpa only [div_one, Pi.div_def] using hnum_tendsto.div tendsto_sinh_div_self one_ne_zero
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hsinh : Real.sinh α ≠ 0 := (Real.sinh_pos_iff.mpr hα).ne'
  dsimp [num]; field_simp [hu0.ne', hα.ne', hsinh]

/-- Small-`s` first-moment limit for `fpRightCondLaplace` (Eq. `(C5)`). -/
theorem tendsto_one_sub_fpRightCondLaplace_div {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ (1 - fpRightCondLaplace D l u s) / s) (𝓝[>] 0)
      (𝓝 (l ^ 2 / (6 * D) * (1 - u ^ 2))) := by
  have hcomp := ((tendsto_cond_one_sub_div_sq hu).comp (tendsto_sqrt_div_zero hD hl)).const_mul
    (l ^ 2 / D)
  rw [show l ^ 2 / D * ((1 - u ^ 2) / 6) = l ^ 2 / (6 * D) * (1 - u ^ 2) by ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hsq : (l * Real.sqrt (s / D)) ^ 2 = l ^ 2 * s / D := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [Function.comp_apply, hsq, fpRightCondLaplace_apply,
    show u * l * Real.sqrt (s / D) = u * (l * Real.sqrt (s / D)) by ring]
  field_simp [hD.ne', hl.ne', hs.ne']

/-- Small-`s` first-moment limit for `fpLeftCondLaplace` (Eq. `(C5)`). -/
theorem tendsto_one_sub_fpLeftCondLaplace_div {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ (1 - fpLeftCondLaplace D l u s) / s) (𝓝[>] 0)
      (𝓝 (l ^ 2 / (6 * D) * (u * (2 - u)))) := by
  have hlim := tendsto_one_sub_fpRightCondLaplace_div hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [show l ^ 2 / (6 * D) * (1 - (1 - u) ^ 2) = l ^ 2 / (6 * D) * (u * (2 - u)) by ring] at hlim
  simpa [fpLeftCondLaplace_eq_fpRightCondLaplace] using hlim

/-- Small-`s` first-moment limit for `fpUncondLaplace` (Eq. `(C6)`). -/
theorem tendsto_one_sub_fpUncondLaplace_div {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto (fun s ↦ (1 - fpUncondLaplace D l u s) / s) (𝓝[>] 0)
      (𝓝 (l ^ 2 / (2 * D) * (u * (1 - u)))) := by
  have heq : (fun s ↦ (1 - fpUncondLaplace D l u s) / s) =
      (fun s ↦ u * ((1 - fpRightCondLaplace D l u s) / s) +
        (1 - u) * ((1 - fpLeftCondLaplace D l u s) / s)) :=
    funext fun s ↦ by rw [fpUncondLaplace_eq_convex_comb hu.1.ne' hu.2.ne]; ring
  rw [heq]
  convert ((tendsto_one_sub_fpRightCondLaplace_div hD hl hu).const_mul u).add
    ((tendsto_one_sub_fpLeftCondLaplace_div hD hl hu).const_mul (1 - u)) using 1; ring

/-- Small-`s` second-moment limit for `fpRightCondLaplace` (Eq. `(C5)`). -/
theorem tendsto_fpRightCondLaplace_secondMoment_quot {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto
      (fun s ↦ (s * (l ^ 2 / (6 * D) * (1 - u ^ 2)) - (1 - fpRightCondLaplace D l u s)) /
        (s ^ 2 / 2)) (𝓝[>] 0) (𝓝 (l ^ 4 / (180 * D ^ 2) * (7 - 10 * u ^ 2 + 3 * u ^ 4))) := by
  have hcomp := ((tendsto_cond_second_moment_alpha hu).comp (tendsto_sqrt_div_zero hD hl)).const_mul
    (l ^ 4 / D ^ 2)
  rw [show l ^ 4 / D ^ 2 * ((7 - 10 * u ^ 2 + 3 * u ^ 4) / 180) =
      l ^ 4 / (180 * D ^ 2) * (7 - 10 * u ^ 2 + 3 * u ^ 4) by ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hsq : (l * Real.sqrt (s / D)) ^ 2 = l ^ 2 * s / D := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hp4 : (l * Real.sqrt (s / D)) ^ 4 = l ^ 4 * s ^ 2 / D ^ 2 := by
    rw [show (l * Real.sqrt (s / D)) ^ 4 = ((l * Real.sqrt (s / D)) ^ 2) ^ 2 by ring, hsq]; ring
  rw [Function.comp_apply, hsq, hp4, fpRightCondLaplace_apply,
    show u * l * Real.sqrt (s / D) = u * (l * Real.sqrt (s / D)) by ring]
  field_simp [hD.ne', hl.ne', hs.ne']

/-- Small-`s` second-moment limit for `fpLeftCondLaplace` (Eq. `(C5)`). -/
theorem tendsto_fpLeftCondLaplace_secondMoment_quot {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto
      (fun s ↦ (s * (l ^ 2 / (6 * D) * (u * (2 - u))) - (1 - fpLeftCondLaplace D l u s)) /
        (s ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (l ^ 4 / (180 * D ^ 2) * (u * (2 - u) * (4 + 6 * u - 3 * u ^ 2)))) := by
  have hlim := tendsto_fpRightCondLaplace_secondMoment_quot hD hl
    ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [show l ^ 4 / (180 * D ^ 2) * (7 - 10 * (1 - u) ^ 2 + 3 * (1 - u) ^ 4) =
      l ^ 4 / (180 * D ^ 2) * (u * (2 - u) * (4 + 6 * u - 3 * u ^ 2)) by ring] at hlim
  simpa [fpLeftCondLaplace_eq_fpRightCondLaplace,
    show 1 - (1 - u) ^ 2 = u * (2 - u) by ring] using hlim

/-- Small-`s` second-moment limit for `fpUncondLaplace` (Eq. `(C6)`). -/
theorem tendsto_fpUncondLaplace_secondMoment_quot {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Ioo 0 1) :
    Tendsto
      (fun s ↦ (s * (l ^ 2 / (2 * D) * (u * (1 - u))) - (1 - fpUncondLaplace D l u s)) /
        (s ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (l ^ 4 / (12 * D ^ 2) * (u * (1 - 2 * u ^ 2 + u ^ 3)))) := by
  have heq : (fun s ↦ (s * (l ^ 2 / (2 * D) * (u * (1 - u))) -
      (1 - fpUncondLaplace D l u s)) / (s ^ 2 / 2)) =
      (fun s ↦
        u * ((s * (l ^ 2 / (6 * D) * (1 - u ^ 2)) - (1 - fpRightCondLaplace D l u s)) /
          (s ^ 2 / 2)) +
        (1 - u) * ((s * (l ^ 2 / (6 * D) * (u * (2 - u))) - (1 - fpLeftCondLaplace D l u s)) /
          (s ^ 2 / 2))) :=
    funext fun s ↦ by rw [fpUncondLaplace_eq_convex_comb hu.1.ne' hu.2.ne]; ring
  rw [heq]
  convert ((tendsto_fpRightCondLaplace_secondMoment_quot hD hl hu).const_mul u).add
    ((tendsto_fpLeftCondLaplace_secondMoment_quot hD hl hu).const_mul (1 - u)) using 1; ring

end Papers.arxiv_2502_09127
