module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.PiecewiseShift

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-$C^2$ Membrane Shift Constancy on Curvilinear Periodic Tilings

Proves global constancy of unit-cell increments for the horizontal displacement components
`dispU dx` and `dispV dx` along any piecewise-`C²` isometric deflection with doubly periodic
vertical component `dispW dx`, together with piecewise interval integration and differentiation
helpers across curvilinear boundaries.

## Main declarations

- `Papers.arxiv_2511_00223.piecewise_membrane_shifts_const`.
- `Papers.arxiv_2511_00223.dispU_shift_x_const_piecewise`,
  `Papers.arxiv_2511_00223.dispU_shift_y_const_piecewise`,
  `Papers.arxiv_2511_00223.dispV_shift_x_const_piecewise`,
  `Papers.arxiv_2511_00223.dispV_shift_y_const_piecewise`.

## Source correspondence

Supports the extension of Theorem 1 of `arXiv:2511.00223v1` (Section 1, lines 94 and 141–149)
to piecewise-smooth curved-crease and piecewise-linear origami periodic surfaces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Interval Helpers Across Curvilinear Creases -/

/-- Interval integral congruence from pointwise equality on the open interval `Set.Ioo a b`. -/
lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ≠ b := by simp [MeasureTheory.ae_iff]
    filter_upwards [hae] with x hxb hx
    exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-- Mean-value linear difference identity for a function continuous on `[a, b]` with constant
derivative `c` on `(a, b)`. -/
lemma eq_of_continuousOn_hasDerivAt_on_Ioo {a b c : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g c x) :
    g b - g a = c * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (fun x ↦ g x - c * x) (fun _ ↦ (0 : ℝ)) hlt
      (hg_cont.sub (continuousOn_const.mul continuousOn_id))
      (fun x hx ↦ by simpa using (hderiv x hx).fun_sub ((hasDerivAt_id' x).const_mul c))
    obtain ⟨ξ, _, hξ⟩ := hmvt
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hnum : (g b - c * b) - (g a - c * a) = 0 := by
      field_simp [hne] at hξ
      linarith
    linarith

private lemma piecewise_interval_const_of_deriv_zero {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∀ k : Fin K, p k.castSucc ≤ p k.succ)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hderiv : ∀ k : Fin K, p k.castSucc < p k.succ →
      ∀ x ∈ Set.Ioo (p k.castSucc) (p k.succ), HasDerivAt g 0 x) :
    g (p ⟨K, Nat.lt_succ_self K⟩) = g (p 0) := by
  induction K with
  | zero => exact congrArg g (congrArg p (Fin.ext rfl))
  | succ K ih =>
    have hstep : g (p ⟨K + 1, Nat.lt_succ_self (K + 1)⟩) =
        g (p ⟨K, Nat.lt_succ_of_lt (Nat.lt_succ_self K)⟩) := by
      let kLast : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
      have h0 := eq_of_continuousOn_hasDerivAt_on_Ioo (hp kLast) hg_cont.continuousOn
        (fun x hx ↦ hderiv kLast (lt_of_lt_of_le hx.1 hx.2.le) x hx)
      change g (p ⟨K + 1, Nat.lt_succ_self (K + 1)⟩) -
          g (p ⟨K, Nat.lt_succ_of_lt (Nat.lt_succ_self K)⟩) =
        0 * (p kLast.succ - p kLast.castSucc) at h0
      linarith
    have hip := ih (fun k ↦ p k.castSucc) (fun k ↦ hp k.castSucc)
      (fun k hlt x hx ↦ hderiv k.castSucc hlt x hx)
    exact hstep.trans hip

private lemma piecewise_interval_sub_of_deriv_const {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∀ k : Fin K, p k.castSucc ≤ p k.succ)
    {g : ℝ → ℝ} (c : ℝ) (hg_cont : Continuous g)
    (hderiv : ∀ k : Fin K, p k.castSucc < p k.succ →
      ∀ x ∈ Set.Ioo (p k.castSucc) (p k.succ), HasDerivAt g c x) :
    g (p ⟨K, Nat.lt_succ_self K⟩) - g (p 0) =
      c * (p ⟨K, Nat.lt_succ_self K⟩ - p 0) := by
  let g0 : ℝ → ℝ := fun x ↦ g x - c * x
  have hg0_cont : Continuous g0 := hg_cont.sub (continuous_const.mul continuous_id)
  have h0 := piecewise_interval_const_of_deriv_zero p hp hg0_cont (fun k hlt x hx ↦ by
    simpa [g0] using (hderiv k hlt x hx).fun_sub ((hasDerivAt_id' x).const_mul c))
  dsimp only [g0] at h0
  linarith

private lemma piecewise_interval_sub_of_deriv_const_sub {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∀ k : Fin K, p k.castSucc ≤ p k.succ)
    {u v : ℝ} (hu : p 0 ≤ u) (huv : u ≤ v) (hv : v ≤ p ⟨K, Nat.lt_succ_self K⟩)
    {g : ℝ → ℝ} (c : ℝ) (hg_cont : Continuous g)
    (hderiv : ∀ k : Fin K, p k.castSucc < p k.succ →
      ∀ x ∈ Set.Ioo (p k.castSucc) (p k.succ), HasDerivAt g c x) :
    g v - g u = c * (v - u) := by
  let q : Fin (K + 1) → ℝ := fun k ↦ max u (min (p k) v)
  have hq_mono : ∀ k : Fin K, q k.castSucc ≤ q k.succ := fun k ↦
    max_le_max_left u (min_le_min_right v (hp k))
  have hq0 : q 0 = u := by
    dsimp only [q]
    rw [min_eq_left (le_trans hu huv), max_eq_left hu]
  have hqK : q ⟨K, Nat.lt_succ_self K⟩ = v := by
    dsimp only [q]
    rw [min_eq_right hv, max_eq_right huv]
  have hq_deriv : ∀ k : Fin K, q k.castSucc < q k.succ →
      ∀ x ∈ Set.Ioo (q k.castSucc) (q k.succ), HasDerivAt g c x := by
    intro k _ x hx
    have hlo : u ≤ q k.castSucc := le_max_left _ _
    have hhi : q k.succ ≤ v := max_le huv (min_le_right _ _)
    have hx_gt : p k.castSucc < x := by
      by_contra hle
      have hxle : x ≤ p k.castSucc := le_of_not_gt hle
      have hmin : x ≤ min (p k.castSucc) v := le_min hxle (lt_of_lt_of_le hx.2 hhi).le
      have hqge : x ≤ q k.castSucc := le_trans hmin (le_max_right _ _)
      linarith [hx.1]
    have hx_lt : x < p k.succ := by
      by_contra hle
      have hple : p k.succ ≤ x := le_of_not_gt hle
      have hmin : min (p k.succ) v ≤ x := le_trans (min_le_left _ _) hple
      have hqle : q k.succ ≤ x := max_le (lt_of_le_of_lt hlo hx.1).le hmin
      linarith [hx.2]
    exact hderiv k (hx_gt.trans hx_lt) x ⟨hx_gt, hx_lt⟩
  have hs := piecewise_interval_sub_of_deriv_const q hq_mono c hg_cont hq_deriv
  rwa [hq0, hqK] at hs

/-- Splitting an interval integral over `[u, v]` along clamped monotone grid points `p`. -/
lemma piecewise_interval_integral_sub {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∀ k : Fin K, p k.castSucc ≤ p k.succ)
    {u v : ℝ} (hu : p 0 ≤ u) (huv : u ≤ v) (hv : v ≤ p ⟨K, Nat.lt_succ_self K⟩)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g MeasureTheory.volume u v) :
    ∫ x in u..v, g x =
      ∑ k : Fin K, ∫ x in max u (min (p k.castSucc) v)..max u (min (p k.succ) v), g x := by
  let q : Fin (K + 1) → ℝ := fun k ↦ max u (min (p k) v)
  have hq_mono : ∀ k : Fin K, q k.castSucc ≤ q k.succ := fun k ↦
    max_le_max_left u (min_le_min_right v (hp k))
  have hq0 : q 0 = u := by
    dsimp only [q]; rw [min_eq_left (le_trans hu huv), max_eq_left hu]
  have hqK : q ⟨K, Nat.lt_succ_self K⟩ = v := by
    dsimp only [q]; rw [min_eq_right hv, max_eq_right huv]
  have hq_bounds : ∀ k : Fin (K + 1), u ≤ q k ∧ q k ≤ v := fun k ↦
    ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩
  have hgen : ∀ (M : ℕ) (r : Fin (M + 1) → ℝ),
      (∀ k : Fin M, r k.castSucc ≤ r k.succ) →
      (∀ k : Fin (M + 1), u ≤ r k ∧ r k ≤ v) →
      ∫ x in r 0..r ⟨M, Nat.lt_succ_self M⟩, g x =
        ∑ k : Fin M, ∫ x in r k.castSucc..r k.succ, g x := by
    intro M r hr hrb
    induction M with
    | zero =>
      simp [show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from Fin.ext rfl]
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun k ↦ r k.castSucc) (fun k ↦ hr k.castSucc) (fun k ↦ hrb k.castSucc)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨(hrb 0).1, (hrb 0).2⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨(hrb ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩).1,
            (hrb ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩).2⟩))))
        (hg.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨(hrb ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩).1,
            (hrb ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩).2⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨(hrb ⟨M + 1, Nat.lt_succ_self (M + 1)⟩).1,
            (hrb ⟨M + 1, Nat.lt_succ_self (M + 1)⟩).2⟩))))
      have h0 : (0 : Fin (M + 1)).castSucc = 0 := Fin.ext rfl
      have hM : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc =
          ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩ := Fin.ext rfl
      have hL1 : (⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩ : Fin (M + 2)) =
          (Fin.last M).castSucc := Fin.ext rfl
      have hL2 : (Fin.last M).succ = ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ := Fin.ext rfl
      rw [h0, hM] at hih
      rw [hL1] at hih hadj
      rw [hih, ← hL2] at hadj
      exact hadj.symm
  have hres := hgen K q hq_mono hq_bounds
  rwa [hq0, hqK] at hres

/-! ### Membrane Shift Constancy (`c₁ = c₂ = 0`) -/

/-- Shifting `pt x y` along `L₁ • e0`. -/
lemma pt_add_L1_e0' (x y L₁ : ℝ) : pt x y + L₁ • e0 = pt (x + L₁) y := by
  rw [pt_add_L1_e0, pt_apply_zero, pt_apply_one]

/-- Shifting `pt x y` along `L₂ • e1`. -/
lemma pt_add_L2_e1' (x y L₂ : ℝ) : pt x y + L₂ • e1 = pt x (y + L₂) := by
  rw [pt_add_L2_e1, pt_apply_zero, pt_apply_one]

/-- Continuity of the `u`-component `dispU dx` for a continuous displacement field `dx`. -/
lemma continuous_dispU {dx : ℝ² → ℝ³} (hdx : Continuous dx) : Continuous (dispU dx) := by
  rw [show dispU dx = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) (dx p) from
    funext (dispU_def dx)]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hdx

/-- Continuity of the `v`-component `dispV dx` for a continuous displacement field `dx`. -/
lemma continuous_dispV {dx : ℝ² → ℝ³} (hdx : Continuous dx) : Continuous (dispV dx) := by
  rw [show dispV dx = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) (dx p) from
    funext (dispV_def dx)]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hdx

/-- Continuity of the `w`-component `dispW dx` for a continuous displacement field `dx`. -/
lemma continuous_dispW {dx : ℝ² → ℝ³} (hdx : Continuous dx) : Continuous (dispW dx) := by
  rw [show dispW dx = fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (dx p) from
    funext (dispW_def dx)]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hdx

/-- Strip membership criterion in explicit `(x, y)` coordinates. -/
lemma shiftedStrip_mem_pt {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (x y : ℝ)
    (hy : y - (n₂ : ℝ) * L₂ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    (hx : x - (n₁ : ℝ) * L₁ ∈
      Set.Icc (T.η j i.castSucc (y - (n₂ : ℝ) * L₂)) (T.η j i.succ (y - (n₂ : ℝ) * L₂))) :
    (T.shiftedStrip j i n₁ n₂).mem (pt x y) := by
  rw [PeriodicTiling.shiftedStrip_def, CurvedHStrip.mem_translate, CurvedHStrip.mem_iff,
    (T.strip_def j i).1, (T.strip_def j i).2.1, (T.strip_def j i).2.2.1,
    (T.strip_def j i).2.2.2]
  simp only [pt_apply_zero, pt_apply_one]
  exact ⟨hy, hx⟩

/-- Neighborhood strip membership along an open horizontal segment inside a strip. -/
lemma eventually_mem_shiftedStrip_horiz {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) {x y' : ℝ}
    (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    (hx : x ∈ Set.Ioo (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
      (T.η j i.succ y' + (n₁ : ℝ) * L₁)) :
    ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t (y' + (n₂ : ℝ) * L₂)) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  refine shiftedStrip_mem_pt T j i n₁ n₂ t (y' + (n₂ : ℝ) * L₂)
    (by simpa [add_sub_cancel_right] using hy') ?_
  rw [add_sub_cancel_right]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Neighborhood strip membership along the leftmost boundary curve `η j 0`. -/
lemma eventually_mem_shiftedStrip_curve0 {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (n₁ n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    ∀ᶠ t in 𝓝 y, (T.shiftedStrip j ⟨0, T.hcols j⟩ n₁ n₂).mem
      (pt (T.η j 0 (t - (n₂ : ℝ) * L₂) + (n₁ : ℝ) * L₁) t) := by
  filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
  have ht' : t - (n₂ : ℝ) * L₂ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine shiftedStrip_mem_pt T j ⟨0, T.hcols j⟩ n₁ n₂ _ t ht' ?_
  rw [add_sub_cancel_right]
  exact ⟨le_rfl, T.hη_le j ⟨0, T.hcols j⟩ (t - (n₂ : ℝ) * L₂) ht'⟩

private lemma deriv_dispU_shift_x_horiz_eq_zero {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    HasDerivAt (fun t ↦ dispU dx (pt t y₀ + L₁ • e0) - dispU dx (pt t y₀)) 0 x := by
  let W0 := getTile hiso j i n₁ n₂
  let W1 := getTile hiso j i (n₁ + 1) n₂
  have hS1 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i (n₁ + 1) n₂).mem (pt (t + L₁) y₀) := by
    filter_upwards [hS] with t ht
    rw [← pt_add_L1_e0']
    exact (mem_shiftedStrip_add_x T j i n₁ n₂ (pt t y₀)).mp ht
  have hxS : (T.shiftedStrip j i n₁ n₂).mem (pt x y₀) := hS.self_of_nhds
  have hdu0 := horiz_deriv_of_strip (g := dispU dx) (gLoc := dispU W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W0.heq r hr).2]) hS
  have hS_shift : ∀ᶠ t in 𝓝 (x + L₁), (T.shiftedStrip j i (n₁ + 1) n₂).mem (pt t y₀) := by
    have hmap : Filter.Tendsto (fun t : ℝ ↦ t - L₁) (𝓝 (x + L₁)) (𝓝 x) := by
      have h : ContinuousAt (fun t : ℝ ↦ t - L₁) (x + L₁) :=
        continuousAt_id.sub continuousAt_const
      simpa [add_sub_cancel_right] using h.tendsto
    filter_upwards [hmap.eventually hS1] with t ht
    simpa using ht
  have hdu1_raw := horiz_deriv_of_strip (g := dispU dx) (gLoc := dispU W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W1.heq r hr).2]) hS_shift
  have hdu1 : HasDerivAt (fun t ↦ dispU dx (pt t y₀ + L₁ • e0))
      (partialX (dispU W1.dxLoc) (pt x y₀ + L₁ • e0)) x := by
    have hcomp := hdu1_raw.comp x ((hasDerivAt_id' x).add_const L₁)
    simp only [Function.comp_def, mul_one] at hcomp
    simpa only [pt_add_L1_e0'] using hcomp
  have h11_0 := (W0.hiso (pt x y₀) hxS).1
  rw [infStrain11_eq_partials
    ((W0.hf.contDiffAt (W0.hU.mem_nhds (W0.hSU hxS))).differentiableAt (by norm_num))
    ((W0.hdx.contDiffAt (W0.hU.mem_nhds (W0.hSU hxS))).differentiableAt (by norm_num))] at h11_0
  have hxS1 := (mem_shiftedStrip_add_x T j i n₁ n₂ (pt x y₀)).mp hxS
  have h11_1 := (W1.hiso (pt x y₀ + L₁ • e0) hxS1).1
  rw [infStrain11_eq_partials
    ((W1.hf.contDiffAt (W1.hU.mem_nhds (W1.hSU hxS1))).differentiableAt (by norm_num))
    ((W1.hdx.contDiffAt (W1.hU.mem_nhds (W1.hSU hxS1))).differentiableAt (by norm_num))] at h11_1
  have hper_wt : ∀ p, (dispW dx (p + L₁ • e0) - quadraticDisplacement 0 0 0 (p + L₁ • e0)) =
      (dispW dx p - quadraticDisplacement 0 0 0 p) := fun p ↦ by
    simpa [quadraticDisplacement_zero, sub_zero] using periodic_add_e0 hper_w p
  have hm := shift_partials_match_on_strip (L₁ • e0) (periodic_add_e0 hper_f) hper_wt
    W0.hU W0.hSU W1.hU (fun r hr ↦ W1.hSU ((mem_shiftedStrip_add_x T j i n₁ n₂ r).mp hr))
    W0.hf W1.hf W0.hdx W1.hdx W0.heq
    (fun r hr ↦ W1.heq _ ((mem_shiftedStrip_add_x T j i n₁ n₂ r).mp hr)) hxS
  have hwx : partialX (dispW W1.dxLoc) (pt x y₀ + L₁ • e0) =
      partialX (dispW W0.dxLoc) (pt x y₀) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.1
  have hux_eq : partialX (dispU W1.dxLoc) (pt x y₀ + L₁ • e0) -
      partialX (dispU W0.dxLoc) (pt x y₀) = 0 := by
    rw [hm.1, hwx] at h11_1; linarith
  have hsub := hdu1.fun_sub hdu0
  rwa [hux_eq] at hsub

private lemma deriv_dispU_shift_y_horiz_eq_zero {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    HasDerivAt (fun t ↦ dispU dx (pt t y₀ + L₂ • e1) - dispU dx (pt t y₀)) 0 x := by
  let W0 := getTile hiso j i n₁ n₂
  let W1 := getTile hiso j i n₁ (n₂ + 1)
  have hS1 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ (n₂ + 1)).mem (pt t (y₀ + L₂)) := by
    filter_upwards [hS] with t ht
    rw [← pt_add_L2_e1']
    exact (mem_shiftedStrip_add_y T j i n₁ n₂ (pt t y₀)).mp ht
  have hxS : (T.shiftedStrip j i n₁ n₂).mem (pt x y₀) := hS.self_of_nhds
  have hdu0 := horiz_deriv_of_strip (g := dispU dx) (gLoc := dispU W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W0.heq r hr).2]) hS
  have hdu1_raw := horiz_deriv_of_strip (g := dispU dx) (gLoc := dispU W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W1.heq r hr).2]) hS1
  have hdu1 : HasDerivAt (fun t ↦ dispU dx (pt t y₀ + L₂ • e1))
      (partialX (dispU W1.dxLoc) (pt x y₀ + L₂ • e1)) x := by
    simpa only [pt_add_L2_e1'] using hdu1_raw
  have h11_0 := (W0.hiso (pt x y₀) hxS).1
  rw [infStrain11_eq_partials
    ((W0.hf.contDiffAt (W0.hU.mem_nhds (W0.hSU hxS))).differentiableAt (by norm_num))
    ((W0.hdx.contDiffAt (W0.hU.mem_nhds (W0.hSU hxS))).differentiableAt (by norm_num))] at h11_0
  have hxS1 := (mem_shiftedStrip_add_y T j i n₁ n₂ (pt x y₀)).mp hxS
  have h11_1 := (W1.hiso (pt x y₀ + L₂ • e1) hxS1).1
  rw [infStrain11_eq_partials
    ((W1.hf.contDiffAt (W1.hU.mem_nhds (W1.hSU hxS1))).differentiableAt (by norm_num))
    ((W1.hdx.contDiffAt (W1.hU.mem_nhds (W1.hSU hxS1))).differentiableAt (by norm_num))] at h11_1
  have hper_wt : ∀ p, (dispW dx (p + L₂ • e1) - quadraticDisplacement 0 0 0 (p + L₂ • e1)) =
      (dispW dx p - quadraticDisplacement 0 0 0 p) := fun p ↦ by
    simpa [quadraticDisplacement_zero, sub_zero] using periodic_add_e1 hper_w p
  have hm := shift_partials_match_on_strip (L₂ • e1) (periodic_add_e1 hper_f) hper_wt
    W0.hU W0.hSU W1.hU (fun r hr ↦ W1.hSU ((mem_shiftedStrip_add_y T j i n₁ n₂ r).mp hr))
    W0.hf W1.hf W0.hdx W1.hdx W0.heq
    (fun r hr ↦ W1.heq _ ((mem_shiftedStrip_add_y T j i n₁ n₂ r).mp hr)) hxS
  have hwx : partialX (dispW W1.dxLoc) (pt x y₀ + L₂ • e1) =
      partialX (dispW W0.dxLoc) (pt x y₀) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.1
  have hux_eq : partialX (dispU W1.dxLoc) (pt x y₀ + L₂ • e1) -
      partialX (dispU W0.dxLoc) (pt x y₀) = 0 := by
    rw [hm.1, hwx] at h11_1; linarith
  have hsub := hdu1.fun_sub hdu0
  rwa [hux_eq] at hsub

private lemma piecewise_horiz_line_const {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (y' : ℝ) (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    {g : ℝ → ℝ} (hg_cont : Continuous g) (c : ℝ)
    (hderiv : ∀ (n₁ : ℤ) (i : Fin (T.cols j)) (x : ℝ),
      x ∈ Set.Ioo (T.η j i.castSucc y' + (n₁ : ℝ) * L₁)
        (T.η j i.succ y' + (n₁ : ℝ) * L₁) → HasDerivAt g c x) :
    ∀ a b : ℝ, g b - g a = c * (b - a) := by
  have hcell : ∀ (n₁ : ℤ), g (T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁) -
      g (T.η j 0 y' + (n₁ : ℝ) * L₁) = c * L₁ := by
    intro n₁
    let p : Fin (T.cols j + 1) → ℝ := fun k ↦ T.η j k y' + (n₁ : ℝ) * L₁
    have hp : ∀ k : Fin (T.cols j), p k.castSucc ≤ p k.succ := fun k ↦ by
      dsimp only [p]; linarith [T.hη_le j k y' hy']
    have hs := piecewise_interval_sub_of_deriv_const p hp c hg_cont fun k _ x hx ↦ hderiv n₁ k x hx
    have hL : p ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ =
        T.η j 0 y' + ((n₁ + 1 : ℤ) : ℝ) * L₁ := by
      dsimp only [p]; rw [T.hη_period j y']; simp only [Int.cast_add, Int.cast_one]; ring
    have h0 : p 0 = T.η j 0 y' + (n₁ : ℝ) * L₁ := rfl
    rw [hL, h0] at hs
    simpa [show T.η j 0 y' + ((n₁ : ℝ) + 1) * L₁ - (T.η j 0 y' + (n₁ : ℝ) * L₁) = L₁ by ring]
      using hs
  have hanchor : ∀ n₁ : ℤ, g (T.η j 0 y' + (n₁ : ℝ) * L₁) - g (T.η j 0 y') =
      c * ((n₁ : ℝ) * L₁) := by
    intro n₁
    refine Int.induction_on n₁ (by simp) ?_ ?_
    · intro k ih
      have hc := hcell k
      simp only [Int.cast_add, Int.cast_one] at hc ⊢; linarith
    · intro k ih
      have hc := hcell (-k - 1)
      rw [show (-k - 1 : ℤ) + 1 = -k by omega] at hc
      push_cast at ih hc ⊢
      linarith
  have hpt : ∀ x : ℝ, g x - g (T.η j 0 y') = c * (x - T.η j 0 y') := by
    intro x
    let n₁ : ℤ := Int.floor ((x - T.η j 0 y') / L₁)
    let p : Fin (T.cols j + 1) → ℝ := fun k ↦ T.η j k y' + (n₁ : ℝ) * L₁
    have hp : ∀ k : Fin (T.cols j), p k.castSucc ≤ p k.succ := fun k ↦ by
      dsimp only [p]; linarith [T.hη_le j k y' hy']
    have hx_ge : p 0 ≤ x := by
      have hfl : (n₁ : ℝ) ≤ (x - T.η j 0 y') / L₁ := Int.floor_le _
      have hle := (le_div_iff₀ T.hL₁).mp hfl
      dsimp only [p]; linarith
    have hx_le : x ≤ p ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ := by
      have hfl : (x - T.η j 0 y') / L₁ < (n₁ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlt := (div_lt_iff₀ T.hL₁).mp hfl
      dsimp only [p]; rw [T.hη_period j y']; linarith
    have hs := piecewise_interval_sub_of_deriv_const_sub p hp (le_rfl) hx_ge hx_le c hg_cont
      fun k _ x hx ↦ hderiv n₁ k x hx
    have hstep0 := hanchor n₁
    dsimp only [p] at hs
    linarith
  intro a b
  have ha := hpt a; have hb := hpt b
  linarith

private lemma piecewise_const_on_R2_of_rows {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {g : ℝ² → ℝ} (hg_cont : Continuous g)
    (hhoriz : ∀ (j : Fin T.rows) (y' : ℝ) (_ : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (n₂ : ℤ) (a b : ℝ),
      g (pt b (y' + (n₂ : ℝ) * L₂)) = g (pt a (y' + (n₂ : ℝ) * L₂)))
    (hcurve : ∀ (j : Fin T.rows) (n₂ : ℤ) {y : ℝ},
      y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂) →
      HasDerivAt (fun t ↦ g (pt (T.η j 0 (t - (n₂ : ℝ) * L₂)) t)) 0 y) :
    ∀ p q : ℝ², g p = g q := by
  have hrow_curve : ∀ (j : Fin T.rows) (n₂ : ℤ) (y₁ y₂ : ℝ),
      y₁ ∈ Set.Icc (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂) →
      y₂ ∈ Set.Icc (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂) →
      g (pt (T.η j 0 (y₁ - (n₂ : ℝ) * L₂)) y₁) =
        g (pt (T.η j 0 (y₂ - (n₂ : ℝ) * L₂)) y₂) := by
    intro j n₂ y₁ y₂ hy₁ hy₂
    let cfn : ℝ → ℝ := fun t ↦ g (pt (T.η j 0 (t - (n₂ : ℝ) * L₂)) t)
    have hcont_c : ContinuousOn cfn (Set.Icc (T.y j.castSucc + (n₂ : ℝ) * L₂)
        (T.y j.succ + (n₂ : ℝ) * L₂)) := by
      refine hg_cont.comp_continuousOn ?_
      have hη_cont : ContinuousOn (fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂))
          (Set.Icc (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :=
        fun t ht ↦ ((T.hη_diff j 0 (t - (n₂ : ℝ) * L₂) ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).comp t
            (differentiableAt_id.sub (differentiableAt_const _))).continuousAt.continuousWithinAt
      have heq_pt : (fun t ↦ pt (T.η j 0 (t - (n₂ : ℝ) * L₂)) t) =
          fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂) • e0 + t • e1 :=
        funext fun t ↦ by ext k; fin_cases k <;> simp
      rw [heq_pt]
      exact (hη_cont.smul continuousOn_const).add (continuousOn_id.smul continuousOn_const)
    have hconst_all : ∀ y ∈ Set.Icc (T.y j.castSucc + (n₂ : ℝ) * L₂)
        (T.y j.succ + (n₂ : ℝ) * L₂),
        cfn y - cfn (T.y j.castSucc + (n₂ : ℝ) * L₂) = 0 := by
      intro y hy
      have hsub := eq_of_continuousOn_hasDerivAt_on_Ioo hy.1
        (hcont_c.mono (Set.Icc_subset_Icc_right hy.2))
        (fun t ht ↦ hcurve j n₂ ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
      simpa using hsub
    have h1 := hconst_all y₁ hy₁
    have h2 := hconst_all y₂ hy₂
    change cfn y₁ = cfn y₂
    linarith
  have hy_row_const : ∀ (j : Fin T.rows) (n₂ : ℤ) (y₁ y₂ : ℝ)
      (_ : y₁ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (_ : y₂ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ)) (x₁ x₂ : ℝ),
      g (pt x₁ (y₁ + (n₂ : ℝ) * L₂)) = g (pt x₂ (y₂ + (n₂ : ℝ) * L₂)) := by
    intro j n₂ y₁ y₂ hy₁ hy₂ x₁ x₂
    have h1 := hhoriz j y₁ hy₁ n₂ (T.η j 0 y₁) x₁
    have h2 := hhoriz j y₂ hy₂ n₂ (T.η j 0 y₂) x₂
    have hc := hrow_curve j n₂ (y₁ + (n₂ : ℝ) * L₂) (y₂ + (n₂ : ℝ) * L₂)
      ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩ ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    simp only [add_sub_cancel_right] at hc
    linarith
  have hy_band : ∀ (n₂ : ℤ) (j : Fin T.rows),
      g (pt 0 (T.y j.succ + (n₂ : ℝ) * L₂)) = g (pt 0 (T.y 0 + (n₂ : ℝ) * L₂)) := by
    intro n₂ j
    have hnat : ∀ (k : ℕ) (hk : k < T.rows),
        g (pt 0 (T.y (⟨k, hk⟩ : Fin T.rows).succ + (n₂ : ℝ) * L₂)) =
          g (pt 0 (T.y 0 + (n₂ : ℝ) * L₂)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hy_row_const ⟨0, hk⟩ n₂ (T.y (⟨0, hk⟩ : Fin T.rows).succ) (T.y 0)
          ⟨(T.hy_strict (show (⟨0, hk⟩ : Fin T.rows).castSucc < (⟨0, hk⟩ : Fin T.rows).succ
            from Nat.lt_succ_self 0)).le, le_rfl⟩
          ⟨le_rfl, (T.hy_strict (show (⟨0, hk⟩ : Fin T.rows).castSucc <
            (⟨0, hk⟩ : Fin T.rows).succ from Nat.lt_succ_self 0)).le⟩ 0 0
      | succ k ih =>
        intro hk
        let jPrev : Fin T.rows := ⟨k, Nat.lt_of_succ_lt hk⟩
        let jCurr : Fin T.rows := ⟨k + 1, hk⟩
        have hstep := hy_row_const jCurr n₂ (T.y jCurr.succ) (T.y jCurr.castSucc)
          ⟨(T.hy_strict (show jCurr.castSucc < jCurr.succ from Nat.lt_succ_self _)).le, le_rfl⟩
          ⟨le_rfl, (T.hy_strict (show jCurr.castSucc < jCurr.succ from Nat.lt_succ_self _)).le⟩
          0 0
        have heq_y : jCurr.castSucc = jPrev.succ := Fin.ext rfl
        rw [heq_y] at hstep
        exact hstep.trans (ih (Nat.lt_of_succ_lt hk))
    exact hnat j.1 j.isLt
  have hy_per : ∀ n₂ : ℤ, g (pt 0 (T.y 0 + (n₂ : ℝ) * L₂)) = g (pt 0 (T.y 0)) := by
    have hstep : ∀ m₂ : ℤ,
        g (pt 0 (T.y 0 + ((m₂ + 1 : ℤ) : ℝ) * L₂)) = g (pt 0 (T.y 0 + (m₂ : ℝ) * L₂)) := by
      intro m₂
      let jLast : Fin T.rows := ⟨T.rows - 1, Nat.sub_lt T.hrows Nat.one_pos⟩
      have hb := hy_band m₂ jLast
      have hsucc : jLast.succ = ⟨T.rows, Nat.lt_succ_self T.rows⟩ :=
        Fin.ext (Nat.sub_add_cancel T.hrows)
      rw [hsucc, T.hyR] at hb
      have heq1 : T.y 0 + ((m₂ + 1 : ℤ) : ℝ) * L₂ = L₂ + (m₂ : ℝ) * L₂ := by
        rw [T.hy₀]; push_cast; ring
      rw [heq1]
      exact hb
    intro n₂
    refine Int.induction_on n₂ (by simp) ?_ ?_
    · intro k ih; exact (hstep k).trans ih
    · intro k ih
      have hs := hstep (-k - 1)
      rw [show (-k - 1 : ℤ) + 1 = -k by omega] at hs
      exact hs.symm.trans ih
  have hall : ∀ p : ℝ², g p = g (pt 0 (T.y 0)) := by
    intro p
    obtain ⟨j, i, n₁, n₂, hmem⟩ := T.covers p
    rw [PeriodicTiling.shiftedStrip_def, CurvedHStrip.mem_translate, CurvedHStrip.mem_iff,
      (T.strip_def j i).1, (T.strip_def j i).2.1] at hmem
    simp only [pt_apply_zero, pt_apply_one] at hmem
    have hy0 := hmem.1
    have hp_eq : p = pt (p 0) ((p 1 - (n₂ : ℝ) * L₂) + (n₂ : ℝ) * L₂) := by
      ext k; fin_cases k
      · dsimp; rw [pt_apply_zero]
      · dsimp; rw [pt_apply_one]; ring
    rw [hp_eq]
    have hr := hy_row_const j n₂ (p 1 - (n₂ : ℝ) * L₂) (T.y j.succ) hy0
      ⟨(T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le, le_rfl⟩ (p 0) 0
    exact hr.trans ((hy_band n₂ j).trans (hy_per n₂))
  intro p q
  rw [hall p, hall q]

private lemma curve0_η_diff_and_mem {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    let η := fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂)
    DifferentiableAt ℝ η y ∧
      ∀ᶠ t in 𝓝 y, (T.shiftedStrip j ⟨0, T.hcols j⟩ 0 n₂).mem (pt (η t) t) := by
  have ht_mem : y - (n₂ : ℝ) * L₂ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨(T.hη_diff j 0 (y - (n₂ : ℝ) * L₂) ht_mem).comp y
    (differentiableAt_id.sub (differentiableAt_const _)), ?_⟩
  simpa only [zero_mul, Int.cast_zero, add_zero] using
    eventually_mem_shiftedStrip_curve0 T j 0 n₂ hy

private lemma shift_x_curve_dispU_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let η := fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂)
    HasDerivAt (fun t ↦ dispU dx (pt (η t) t + L₁ • e0) - dispU dx (pt (η t) t))
      (shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ -
        (partialX q (pt (η y) y + L₁ • e0) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y) y := by
  intro q η
  obtain ⟨hη, hS0⟩ := curve0_η_diff_and_mem T j n₂ hy
  have hS1 : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j ⟨0, T.hcols j⟩ 1 n₂).mem (pt (η t + L₁) t) := by
    simpa only [Int.cast_one, one_mul] using eventually_mem_shiftedStrip_curve0 T j 1 n₂ hy
  let W0 := getTile hiso j ⟨0, T.hcols j⟩ 0 n₂
  let W1 := getTile hiso j ⟨0, T.hcols j⟩ 1 n₂
  have hd0 := curve_deriv_of_strip (g := dispU dx) (gLoc := dispU W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W0.heq r hr).2]) hS0 hη
  have hd1_raw := curve_deriv_of_strip (g := dispU dx) (gLoc := dispU W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W1.heq r hr).2]) hS1
    (hη.add (differentiableAt_const _))
  have hd1 : HasDerivAt (fun t ↦ dispU dx (pt (η t) t + L₁ • e0))
      (deriv (fun t ↦ η t + L₁) y * partialX (dispU W1.dxLoc) (pt (η y + L₁) y) +
        partialY (dispU W1.dxLoc) (pt (η y + L₁) y)) y := by
    simpa only [pt_add_L1_e0'] using hd1_raw
  have hsub := hd1.fun_sub hd0
  have hval := shiftXVal_eq_of_mem T hper_f hcurv hiso j ⟨0, T.hcols j⟩ 0 n₂ hS0.self_of_nhds
  have htr := shiftXDiff_eq_curve_trace hper_f hcurv hiso j ⟨0, T.hcols j⟩ 0 n₂ hS0 hη
  dsimp only at htr
  rw [hval] at htr
  rw [← hd1.deriv, ← hd0.deriv] at hsub
  have heq_d : deriv (fun t ↦ dispU dx (pt (η t) t + L₁ • e0)) y -
      deriv (fun t ↦ dispU dx (pt (η t) t)) y =
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ -
        (partialX q (pt (η y) y + L₁ • e0) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y := by linarith
  rwa [heq_d] at hsub

private lemma shift_y_curve_dispU_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let η := fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂)
    HasDerivAt (fun t ↦ dispU dx (pt (η t) t + L₂ • e1) - dispU dx (pt (η t) t))
      (shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ -
        (partialX q (pt (η y) y + L₂ • e1) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y) y := by
  intro q η
  obtain ⟨hη, hS0⟩ := curve0_η_diff_and_mem T j n₂ hy
  let η1 : ℝ → ℝ := fun s ↦ T.η j 0 (s - ((n₂ + 1 : ℤ) : ℝ) * L₂)
  have hy1 : y + L₂ ∈ Set.Ioo (T.y j.castSucc + ((n₂ + 1 : ℤ) : ℝ) * L₂)
      (T.y j.succ + ((n₂ + 1 : ℤ) : ℝ) * L₂) := by
    push_cast; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hη1, hS1⟩ := curve0_η_diff_and_mem T j (n₂ + 1) hy1
  let W0 := getTile hiso j ⟨0, T.hcols j⟩ 0 n₂
  let W1 := getTile hiso j ⟨0, T.hcols j⟩ 0 (n₂ + 1)
  have hd0 := curve_deriv_of_strip (g := dispU dx) (gLoc := dispU W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W0.heq r hr).2]) hS0 hη
  have hd1_raw := curve_deriv_of_strip (g := dispU dx) (gLoc := dispU W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispU (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, (W1.heq r hr).2]) hS1 hη1
  have hd1_comp := hd1_raw.comp y ((hasDerivAt_id' y).add_const L₂)
  have hη1_deriv : deriv η1 (y + L₂) = deriv η y := by
    have h1 : deriv (fun t ↦ η1 (t + L₂)) y = deriv η1 (y + L₂) := by
      have hc := (hη1.hasDerivAt).comp y ((hasDerivAt_id' y).add_const L₂)
      simpa only [Function.comp_def, mul_one] using hc.deriv
    have h2 : (fun t ↦ η1 (t + L₂)) = η := funext fun t ↦ by
      dsimp only [η1, η]; congr 1; push_cast; ring
    rw [← h1, h2]
  have hη1_val : T.η j 0 (y + L₂ - ((n₂ + 1 : ℤ) : ℝ) * L₂) = η y := by
    dsimp only [η]; congr 1; push_cast; ring
  have hfn_eq : ((fun t ↦ dispU dx (pt (η1 t) t)) ∘ fun x ↦ x + L₂) =
      fun t ↦ dispU dx (pt (η t) t + L₂ • e1) := funext fun t ↦ by
    have hη_eq : η1 (t + L₂) = η t := by
      dsimp only [η1, η]; congr 1; push_cast; ring
    dsimp only [Function.comp_def]
    rw [hη_eq, pt_add_L2_e1']
  have hd1 : HasDerivAt (fun t ↦ dispU dx (pt (η t) t + L₂ • e1))
      (deriv η y * partialX (dispU W1.dxLoc) (pt (η y) y + L₂ • e1) +
        partialY (dispU W1.dxLoc) (pt (η y) y + L₂ • e1)) y := by
    rw [hfn_eq] at hd1_comp
    rwa [hη1_deriv, hη1_val, ← pt_add_L2_e1', mul_one] at hd1_comp
  have hsub := hd1.fun_sub hd0
  have hval := shiftYVal_eq_of_mem T hper_f hcurv hiso j ⟨0, T.hcols j⟩ 0 n₂ hS0.self_of_nhds
  have htr := shiftYDiff_eq_curve_trace hper_f hcurv hiso j ⟨0, T.hcols j⟩ 0 n₂ hS0 hη
  dsimp only at htr
  rw [hval] at htr
  rw [← hd1.deriv, ← hd0.deriv] at hsub
  have heq_d : deriv (fun t ↦ dispU dx (pt (η t) t + L₂ • e1)) y -
      deriv (fun t ↦ dispU dx (pt (η t) t)) y =
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ -
        (partialX q (pt (η y) y + L₂ • e1) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y := by linarith
  rwa [heq_d] at hsub

private lemma shift_x_horiz_dispV_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    HasDerivAt (fun t ↦ dispV dx (pt t y₀ + L₁ • e0) - dispV dx (pt t y₀))
      (-shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ -
        (partialY q (pt x y₀ + L₁ • e0) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x) x := by
  intro q
  let W0 := getTile hiso j i n₁ n₂
  let W1 := getTile hiso j i (n₁ + 1) n₂
  have hS1 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i (n₁ + 1) n₂).mem (pt (t + L₁) y₀) := by
    filter_upwards [hS] with t ht
    rw [← pt_add_L1_e0']
    exact (mem_shiftedStrip_add_x T j i n₁ n₂ (pt t y₀)).mp ht
  have hS_shift : ∀ᶠ t in 𝓝 (x + L₁), (T.shiftedStrip j i (n₁ + 1) n₂).mem (pt t y₀) := by
    have hmap : Filter.Tendsto (fun t : ℝ ↦ t - L₁) (𝓝 (x + L₁)) (𝓝 x) := by
      have h : ContinuousAt (fun t : ℝ ↦ t - L₁) (x + L₁) :=
        continuousAt_id.sub continuousAt_const
      simpa [add_sub_cancel_right] using h.tendsto
    filter_upwards [hmap.eventually hS1] with t ht
    simpa using ht
  have hd0 := horiz_deriv_of_strip (g := dispV dx) (gLoc := dispV W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W0.heq r hr).2]) hS
  have hd1_raw := horiz_deriv_of_strip (g := dispV dx) (gLoc := dispV W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W1.heq r hr).2]) hS_shift
  have hd1 : HasDerivAt (fun t ↦ dispV dx (pt t y₀ + L₁ • e0))
      (partialX (dispV W1.dxLoc) (pt x y₀ + L₁ • e0)) x := by
    have hcomp := hd1_raw.comp x ((hasDerivAt_id' x).add_const L₁)
    simp only [Function.comp_def, mul_one] at hcomp
    simpa only [pt_add_L1_e0'] using hcomp
  have hsub := hd1.fun_sub hd0
  have hval := shiftXVal_eq_of_mem T hper_f hcurv hiso j i n₁ n₂ hS.self_of_nhds
  have htr := shiftXDiff_eq_horiz_trace hper_f hcurv hiso j i n₁ n₂ hS
  dsimp only at htr
  rw [hval] at htr
  rw [← hd1.deriv, ← hd0.deriv] at hsub
  have heq_d : deriv (fun t ↦ dispV dx (pt t y₀ + L₁ • e0)) x -
      deriv (fun t ↦ dispV dx (pt t y₀)) x =
      -shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ -
        (partialY q (pt x y₀ + L₁ • e0) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x := by linarith
  rwa [heq_d] at hsub

private lemma shift_y_horiz_dispV_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    HasDerivAt (fun t ↦ dispV dx (pt t y₀ + L₂ • e1) - dispV dx (pt t y₀))
      (-shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ -
        (partialY q (pt x y₀ + L₂ • e1) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x) x := by
  intro q
  let W0 := getTile hiso j i n₁ n₂
  let W1 := getTile hiso j i n₁ (n₂ + 1)
  have hS1 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ (n₂ + 1)).mem (pt t (y₀ + L₂)) := by
    filter_upwards [hS] with t ht
    rw [← pt_add_L2_e1']
    exact (mem_shiftedStrip_add_y T j i n₁ n₂ (pt t y₀)).mp ht
  have hd0 := horiz_deriv_of_strip (g := dispV dx) (gLoc := dispV W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W0.heq r hr).2]) hS
  have hd1_raw := horiz_deriv_of_strip (g := dispV dx) (gLoc := dispV W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W1.heq r hr).2]) hS1
  have hd1 : HasDerivAt (fun t ↦ dispV dx (pt t y₀ + L₂ • e1))
      (partialX (dispV W1.dxLoc) (pt x y₀ + L₂ • e1)) x := by
    simpa only [pt_add_L2_e1'] using hd1_raw
  have hsub := hd1.fun_sub hd0
  have hval := shiftYVal_eq_of_mem T hper_f hcurv hiso j i n₁ n₂ hS.self_of_nhds
  have htr := shiftYDiff_eq_horiz_trace hper_f hcurv hiso j i n₁ n₂ hS
  dsimp only at htr
  rw [hval] at htr
  rw [← hd1.deriv, ← hd0.deriv] at hsub
  have heq_d : deriv (fun t ↦ dispV dx (pt t y₀ + L₂ • e1)) x -
      deriv (fun t ↦ dispV dx (pt t y₀)) x =
      -shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ -
        (partialY q (pt x y₀ + L₂ • e1) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x := by linarith
  rwa [heq_d] at hsub

private lemma shift_x_curve_dispV_zero_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx)
    (hc1 : shiftXVal T hiso 0 0 0 ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0 = 0)
    (j : Fin T.rows) (n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    let η := fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂)
    HasDerivAt (fun t ↦ dispV dx (pt (η t) t + L₁ • e0) - dispV dx (pt (η t) t)) 0 y := by
  intro η
  have hcurv0 : HasEffectiveCurvature L₁ L₂ dx 0 0 0 :=
    (hasEffectiveCurvature_zero_iff L₁ L₂ dx).mpr hper_w
  obtain ⟨hη, hS0⟩ := curve0_η_diff_and_mem T j n₂ hy
  have hS1 : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j ⟨0, T.hcols j⟩ 1 n₂).mem (pt (η t + L₁) t) := by
    have h := eventually_mem_shiftedStrip_curve0 T j 1 n₂ hy
    simp only [Int.cast_one, one_mul] at h
    exact h
  let W0 := getTile hiso j ⟨0, T.hcols j⟩ 0 n₂
  let W1 := getTile hiso j ⟨0, T.hcols j⟩ 1 n₂
  have hd0 := curve_deriv_of_strip (g := dispV dx) (gLoc := dispV W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W0.heq r hr).2]) hS0 hη
  have hd1_raw := curve_deriv_of_strip (g := dispV dx) (gLoc := dispV W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W1.heq r hr).2]) hS1
    (hη.add (differentiableAt_const _))
  have hd1 : HasDerivAt (fun t ↦ dispV dx (pt (η t) t + L₁ • e0))
      (deriv η y * partialX (dispV W1.dxLoc) (pt (η y) y + L₁ • e0) +
        partialY (dispV W1.dxLoc) (pt (η y) y + L₁ • e0)) y := by
    have hadd : deriv (fun t ↦ η t + L₁) y = deriv η y := by simp
    rw [← hadd]
    simpa only [pt_add_L1_e0'] using hd1_raw
  have hp0 := hS0.self_of_nhds
  have hp1 := (mem_shiftedStrip_add_x T j ⟨0, T.hcols j⟩ 0 n₂ (pt (η y) y)).mp hp0
  have h22_0 := (W0.hiso (pt (η y) y) hp0).2.1
  rw [infStrain22_eq_partials
    ((W0.hf.contDiffAt (W0.hU.mem_nhds (W0.hSU hp0))).differentiableAt (by norm_num))
    ((W0.hdx.contDiffAt (W0.hU.mem_nhds (W0.hSU hp0))).differentiableAt (by norm_num))] at h22_0
  have h22_1 := (W1.hiso (pt (η y) y + L₁ • e0) hp1).2.1
  rw [infStrain22_eq_partials
    ((W1.hf.contDiffAt (W1.hU.mem_nhds (W1.hSU hp1))).differentiableAt (by norm_num))
    ((W1.hdx.contDiffAt (W1.hU.mem_nhds (W1.hSU hp1))).differentiableAt (by norm_num))] at h22_1
  have hdr0 := darbouxRot_eq_neg_on_strip W0.hU W0.hSU W0.hf W0.hdx W0.hiso hp0
  have hdr1 := darbouxRot_eq_neg_on_strip W1.hU W1.hSU W1.hf W1.hdx W1.hiso hp1
  have hper_wt : ∀ p, (dispW dx (p + L₁ • e0) - quadraticDisplacement 0 0 0 (p + L₁ • e0)) =
      (dispW dx p - quadraticDisplacement 0 0 0 p) := fun p ↦ by
    simpa [quadraticDisplacement_zero, sub_zero] using periodic_add_e0 hper_w p
  have hm := shift_partials_match_on_strip (L₁ • e0) (periodic_add_e0 hper_f) hper_wt
    W0.hU W0.hSU W1.hU
    (fun r hr ↦ W1.hSU ((mem_shiftedStrip_add_x T j ⟨0, T.hcols j⟩ 0 n₂ r).mp hr))
    W0.hf W1.hf W0.hdx W1.hdx W0.heq
    (fun r hr ↦ W1.heq _ ((mem_shiftedStrip_add_x T j ⟨0, T.hcols j⟩ 0 n₂ r).mp hr)) hp0
  have hwx : partialX (dispW W1.dxLoc) (pt (η y) y + L₁ • e0) =
      partialX (dispW W0.dxLoc) (pt (η y) y) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.1
  have hwy : partialY (dispW W1.dxLoc) (pt (η y) y + L₁ • e0) =
      partialY (dispW W0.dxLoc) (pt (η y) y) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.2
  have hvy_eq : partialY (dispV W1.dxLoc) (pt (η y) y + L₁ • e0) -
      partialY (dispV W0.dxLoc) (pt (η y) y) = 0 := by
    rw [hm.2.1, hwy] at h22_1; linarith
  have hsx_val : shiftXDiff hiso 0 0 0 j ⟨0, T.hcols j⟩ 0 n₂ (pt (η y) y) = 0 := by
    rw [shiftXVal_eq_of_mem T hper_f hcurv0 hiso j ⟨0, T.hcols j⟩ 0 n₂ hp0,
      (shiftVals_global_const T hper_f hcurv0 hiso).1 j ⟨0, T.hcols j⟩ 0 n₂, hc1]
  have hdsq_0 : darbouxRotSubQuad W0.fLoc W0.dxLoc 0 0 0 (pt (η y) y) =
      darbouxRot W0.fLoc W0.dxLoc (pt (η y) y) := by
    rw [darbouxRotSubQuad_def, partialX_quadraticDisplacement, partialY_quadraticDisplacement]
    ring
  have hdsq_1 : darbouxRotSubQuad W1.fLoc W1.dxLoc 0 0 0 (pt (η y) y + L₁ • e0) =
      darbouxRot W1.fLoc W1.dxLoc (pt (η y) y + L₁ • e0) := by
    rw [darbouxRotSubQuad_def, partialX_quadraticDisplacement, partialY_quadraticDisplacement]
    ring
  have hvx_eq : partialX (dispV W1.dxLoc) (pt (η y) y + L₁ • e0) -
      partialX (dispV W0.dxLoc) (pt (η y) y) = 0 := by
    rw [shiftXDiff_def] at hsx_val
    change darbouxRotSubQuad (getTile hiso j ⟨0, T.hcols j⟩ (0 + 1) n₂).fLoc
        (getTile hiso j ⟨0, T.hcols j⟩ (0 + 1) n₂).dxLoc 0 0 0 (pt (η y) y + L₁ • e0) -
        darbouxRotSubQuad W0.fLoc W0.dxLoc 0 0 0 (pt (η y) y) = 0 at hsx_val
    have hW1 : getTile hiso j ⟨0, T.hcols j⟩ (0 + 1) n₂ = W1 := rfl
    rw [hW1, hdsq_0, hdsq_1, hdr0, hdr1, hm.2.1, hwx] at hsx_val
    linarith
  have hsub := hd1.fun_sub hd0
  have hzero : (deriv η y * partialX (dispV W1.dxLoc) (pt (η y) y + L₁ • e0) +
      partialY (dispV W1.dxLoc) (pt (η y) y + L₁ • e0)) -
      (deriv η y * partialX (dispV W0.dxLoc) (pt (η y) y) +
      partialY (dispV W0.dxLoc) (pt (η y) y)) = 0 := by
    linear_combination deriv η y * hvx_eq + hvy_eq
  rwa [hzero] at hsub

private lemma shift_y_curve_dispV_zero_hasDerivAt {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx)
    (hc2 : shiftYVal T hiso 0 0 0 ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0 = 0)
    (j : Fin T.rows) (n₂ : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂)) :
    let η := fun t ↦ T.η j 0 (t - (n₂ : ℝ) * L₂)
    HasDerivAt (fun t ↦ dispV dx (pt (η t) t + L₂ • e1) - dispV dx (pt (η t) t)) 0 y := by
  intro η
  have hcurv0 : HasEffectiveCurvature L₁ L₂ dx 0 0 0 :=
    (hasEffectiveCurvature_zero_iff L₁ L₂ dx).mpr hper_w
  obtain ⟨hη, hS0⟩ := curve0_η_diff_and_mem T j n₂ hy
  let η1 : ℝ → ℝ := fun s ↦ T.η j 0 (s - ((n₂ + 1 : ℤ) : ℝ) * L₂)
  have hy1 : y + L₂ ∈ Set.Ioo (T.y j.castSucc + ((n₂ + 1 : ℤ) : ℝ) * L₂)
      (T.y j.succ + ((n₂ + 1 : ℤ) : ℝ) * L₂) := by
    push_cast; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hη1, hS1⟩ := curve0_η_diff_and_mem T j (n₂ + 1) hy1
  let W0 := getTile hiso j ⟨0, T.hcols j⟩ 0 n₂
  let W1 := getTile hiso j ⟨0, T.hcols j⟩ 0 (n₂ + 1)
  have hd0 := curve_deriv_of_strip (g := dispV dx) (gLoc := dispV W0.dxLoc) W0.hU W0.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W0.hdx.contDiffAt (W0.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W0.heq r hr).2]) hS0 hη
  have hd1_raw := curve_deriv_of_strip (g := dispV dx) (gLoc := dispV W1.dxLoc) W1.hU W1.hSU
    (fun r hr ↦ ((contDiffAt_dispV (W1.hdx.contDiffAt (W1.hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, (W1.heq r hr).2]) hS1 hη1
  have hd1_comp := hd1_raw.comp y ((hasDerivAt_id' y).add_const L₂)
  have hfn_eq : ((fun t ↦ dispV dx (pt (η1 t) t)) ∘ fun x ↦ x + L₂) =
      fun t ↦ dispV dx (pt (η t) t + L₂ • e1) := funext fun t ↦ by
    have hη_eq : η1 (t + L₂) = η t := by
      dsimp only [η1, η]; congr 1; push_cast; ring
    dsimp only [Function.comp_def]
    rw [hη_eq, pt_add_L2_e1']
  have hη1_deriv : deriv η1 (y + L₂) = deriv η y := by
    have h1 : deriv (fun t ↦ η1 (t + L₂)) y = deriv η1 (y + L₂) := by
      have hc := (hη1.hasDerivAt).comp y ((hasDerivAt_id' y).add_const L₂)
      simpa only [Function.comp_def, mul_one] using hc.deriv
    have h2 : (fun t ↦ η1 (t + L₂)) = η := funext fun t ↦ by
      dsimp only [η1, η]; congr 1; push_cast; ring
    rw [← h1, h2]
  have hη1_val : T.η j 0 (y + L₂ - ((n₂ + 1 : ℤ) : ℝ) * L₂) = η y := by
    dsimp only [η]; congr 1; push_cast; ring
  have hd1 : HasDerivAt (fun t ↦ dispV dx (pt (η t) t + L₂ • e1))
      (deriv η y * partialX (dispV W1.dxLoc) (pt (η y) y + L₂ • e1) +
        partialY (dispV W1.dxLoc) (pt (η y) y + L₂ • e1)) y := by
    rw [hfn_eq] at hd1_comp
    rwa [hη1_deriv, hη1_val, ← pt_add_L2_e1', mul_one] at hd1_comp
  have hp0 := hS0.self_of_nhds
  have hp1 := (mem_shiftedStrip_add_y T j ⟨0, T.hcols j⟩ 0 n₂ (pt (η y) y)).mp hp0
  have h22_0 := (W0.hiso (pt (η y) y) hp0).2.1
  rw [infStrain22_eq_partials
    ((W0.hf.contDiffAt (W0.hU.mem_nhds (W0.hSU hp0))).differentiableAt (by norm_num))
    ((W0.hdx.contDiffAt (W0.hU.mem_nhds (W0.hSU hp0))).differentiableAt (by norm_num))] at h22_0
  have h22_1 := (W1.hiso (pt (η y) y + L₂ • e1) hp1).2.1
  rw [infStrain22_eq_partials
    ((W1.hf.contDiffAt (W1.hU.mem_nhds (W1.hSU hp1))).differentiableAt (by norm_num))
    ((W1.hdx.contDiffAt (W1.hU.mem_nhds (W1.hSU hp1))).differentiableAt (by norm_num))] at h22_1
  have hdr0 := darbouxRot_eq_neg_on_strip W0.hU W0.hSU W0.hf W0.hdx W0.hiso hp0
  have hdr1 := darbouxRot_eq_neg_on_strip W1.hU W1.hSU W1.hf W1.hdx W1.hiso hp1
  have hper_wt : ∀ p, (dispW dx (p + L₂ • e1) - quadraticDisplacement 0 0 0 (p + L₂ • e1)) =
      (dispW dx p - quadraticDisplacement 0 0 0 p) := fun p ↦ by
    simpa [quadraticDisplacement_zero, sub_zero] using periodic_add_e1 hper_w p
  have hm := shift_partials_match_on_strip (L₂ • e1) (periodic_add_e1 hper_f) hper_wt
    W0.hU W0.hSU W1.hU
    (fun r hr ↦ W1.hSU ((mem_shiftedStrip_add_y T j ⟨0, T.hcols j⟩ 0 n₂ r).mp hr))
    W0.hf W1.hf W0.hdx W1.hdx W0.heq
    (fun r hr ↦ W1.heq _ ((mem_shiftedStrip_add_y T j ⟨0, T.hcols j⟩ 0 n₂ r).mp hr)) hp0
  have hwx : partialX (dispW W1.dxLoc) (pt (η y) y + L₂ • e1) =
      partialX (dispW W0.dxLoc) (pt (η y) y) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.1
  have hwy : partialY (dispW W1.dxLoc) (pt (η y) y + L₂ • e1) =
      partialY (dispW W0.dxLoc) (pt (η y) y) := by
    simpa [quadraticDisplacement_zero, sub_zero] using hm.2.2.2.2.2.2
  have hvy_eq : partialY (dispV W1.dxLoc) (pt (η y) y + L₂ • e1) -
      partialY (dispV W0.dxLoc) (pt (η y) y) = 0 := by
    rw [hm.2.1, hwy] at h22_1; linarith
  have hsy_val : shiftYDiff hiso 0 0 0 j ⟨0, T.hcols j⟩ 0 n₂ (pt (η y) y) = 0 := by
    rw [shiftYVal_eq_of_mem T hper_f hcurv0 hiso j ⟨0, T.hcols j⟩ 0 n₂ hp0,
      (shiftVals_global_const T hper_f hcurv0 hiso).2 j ⟨0, T.hcols j⟩ 0 n₂, hc2]
  have hdsq_0 : darbouxRotSubQuad W0.fLoc W0.dxLoc 0 0 0 (pt (η y) y) =
      darbouxRot W0.fLoc W0.dxLoc (pt (η y) y) := by
    rw [darbouxRotSubQuad_def, partialX_quadraticDisplacement, partialY_quadraticDisplacement]
    ring
  have hdsq_1 : darbouxRotSubQuad W1.fLoc W1.dxLoc 0 0 0 (pt (η y) y + L₂ • e1) =
      darbouxRot W1.fLoc W1.dxLoc (pt (η y) y + L₂ • e1) := by
    rw [darbouxRotSubQuad_def, partialX_quadraticDisplacement, partialY_quadraticDisplacement]
    ring
  have hvx_eq : partialX (dispV W1.dxLoc) (pt (η y) y + L₂ • e1) -
      partialX (dispV W0.dxLoc) (pt (η y) y) = 0 := by
    rw [shiftYDiff_def] at hsy_val
    rw [hdsq_0, hdsq_1, hdr0, hdr1, hm.2.1, hwx] at hsy_val
    linarith
  have hsub := hd1.fun_sub hd0
  have hzero : (deriv η y * partialX (dispV W1.dxLoc) (pt (η y) y + L₂ • e1) +
      partialY (dispV W1.dxLoc) (pt (η y) y + L₂ • e1)) -
      (deriv η y * partialX (dispV W0.dxLoc) (pt (η y) y) +
      partialY (dispV W0.dxLoc) (pt (η y) y)) = 0 := by
    linear_combination deriv η y * hvx_eq + hvy_eq
  rwa [hzero] at hsub

/-- Telescoping sum of consecutive differences over `Fin n`. -/
lemma fin_sum_sub {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (a j.succ - a j.castSucc) = a ⟨n, Nat.lt_succ_self n⟩ - a 0 := by
  induction n with
  | zero => simp [show (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 from Fin.ext rfl]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin n, a k.castSucc.succ - a k.castSucc.castSucc =
        a k.succ.castSucc - a k.castSucc.castSucc := fun _ ↦ rfl
    simp_rw [hcast]
    rw [ih (fun k ↦ a k.castSucc)]
    have h1 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc = (Fin.last n).castSucc :=
      Fin.ext rfl
    have h2 : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext rfl
    have h3 : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
    rw [h1, h2, h3]
    ring

/-- For a piecewise-`C²` isometric deflection `dx` with doubly periodic vertical component
`dispW dx`, all four unit-cell period increments of `dispU dx` and `dispV dx` are globally constant
on `ℝ²`. -/
theorem piecewise_membrane_shifts_const {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx) :
    (∀ p q : ℝ², dispU dx (p + L₁ • e0) - dispU dx p = dispU dx (q + L₁ • e0) - dispU dx q) ∧
    (∀ p q : ℝ², dispU dx (p + L₂ • e1) - dispU dx p = dispU dx (q + L₂ • e1) - dispU dx q) ∧
    (∀ p q : ℝ², dispV dx (p + L₁ • e0) - dispV dx p = dispV dx (q + L₁ • e0) - dispV dx q) ∧
    (∀ p q : ℝ², dispV dx (p + L₂ • e1) - dispV dx p = dispV dx (q + L₂ • e1) - dispV dx q) := by
  have hcurv0 : HasEffectiveCurvature L₁ L₂ dx 0 0 0 :=
    (hasEffectiveCurvature_zero_iff L₁ L₂ dx).mpr hper_w
  have hdx_cont : Continuous dx := ((isPiecewiseC2Isometric_iff T f dx).mp hiso).1
  have hu_cont : Continuous (dispU dx) := continuous_dispU hdx_cont
  have hv_cont : Continuous (dispV dx) := continuous_dispV hdx_cont
  let c₁ : ℝ := shiftXVal T hiso 0 0 0 ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0
  let c₂ : ℝ := shiftYVal T hiso 0 0 0 ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0
  let g₁ : ℝ² → ℝ := fun p ↦ dispU dx (p + L₁ • e0) - dispU dx p
  let g₂ : ℝ² → ℝ := fun p ↦ dispU dx (p + L₂ • e1) - dispU dx p
  let h₁ : ℝ² → ℝ := fun p ↦ dispV dx (p + L₁ • e0) - dispV dx p
  let h₂ : ℝ² → ℝ := fun p ↦ dispV dx (p + L₂ • e1) - dispV dx p
  have hg₁_cont : Continuous g₁ :=
    (hu_cont.comp (continuous_id.add continuous_const)).sub hu_cont
  have hg₂_cont : Continuous g₂ :=
    (hu_cont.comp (continuous_id.add continuous_const)).sub hu_cont
  have hh₁_cont : Continuous h₁ :=
    (hv_cont.comp (continuous_id.add continuous_const)).sub hv_cont
  have hh₂_cont : Continuous h₂ :=
    (hv_cont.comp (continuous_id.add continuous_const)).sub hv_cont
  have hg₁_horiz : ∀ (j : Fin T.rows) (y' : ℝ) (_ : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (n₂ : ℤ) (a b : ℝ),
      g₁ (pt b (y' + (n₂ : ℝ) * L₂)) = g₁ (pt a (y' + (n₂ : ℝ) * L₂)) := by
    intro j y' hy' n₂ a b
    have hconst := piecewise_horiz_line_const T j y' hy'
      (hg₁_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) 0
      (fun n₁ i x hx ↦ deriv_dispU_shift_x_horiz_eq_zero hper_f hper_w hiso j i n₁ n₂
        (eventually_mem_shiftedStrip_horiz T j i n₁ n₂ hy' hx)) a b
    dsimp only [Function.comp_def, id_eq] at hconst
    linarith
  have hg₂_horiz : ∀ (j : Fin T.rows) (y' : ℝ) (_ : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (n₂ : ℤ) (a b : ℝ),
      g₂ (pt b (y' + (n₂ : ℝ) * L₂)) = g₂ (pt a (y' + (n₂ : ℝ) * L₂)) := by
    intro j y' hy' n₂ a b
    have hconst := piecewise_horiz_line_const T j y' hy'
      (hg₂_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) 0
      (fun n₁ i x hx ↦ deriv_dispU_shift_y_horiz_eq_zero hper_f hper_w hiso j i n₁ n₂
        (eventually_mem_shiftedStrip_horiz T j i n₁ n₂ hy' hx)) a b
    dsimp only [Function.comp_def, id_eq] at hconst
    linarith
  have hg₁_curve : ∀ (j : Fin T.rows) (n₂ : ℤ) {y : ℝ},
      y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂) →
      HasDerivAt (fun t ↦ g₁ (pt (T.η j 0 (t - (n₂ : ℝ) * L₂)) t)) c₁ y := by
    intro j n₂ y hy
    have hd := shift_x_curve_dispU_hasDerivAt hper_f hcurv0 hiso j n₂ hy
    have hpx : partialX (quadraticDisplacement 0 0 0) (pt (T.η j 0 (y - (n₂ : ℝ) * L₂)) y +
        L₁ • e0) -
        partialX (quadraticDisplacement 0 0 0) (pt (T.η j 0 (y - (n₂ : ℝ) * L₂)) y) = 0 := by
      simp [partialX_quadraticDisplacement]
    have hc_eq : shiftXVal T hiso 0 0 0 j ⟨0, T.hcols j⟩ 0 n₂ = c₁ :=
      (shiftVals_global_const T hper_f hcurv0 hiso).1 j ⟨0, T.hcols j⟩ 0 n₂
    dsimp only at hd
    rw [hpx, zero_mul, sub_zero, hc_eq] at hd
    exact hd
  have hg₂_curve : ∀ (j : Fin T.rows) (n₂ : ℤ) {y : ℝ},
      y ∈ Set.Ioo (T.y j.castSucc + (n₂ : ℝ) * L₂) (T.y j.succ + (n₂ : ℝ) * L₂) →
      HasDerivAt (fun t ↦ g₂ (pt (T.η j 0 (t - (n₂ : ℝ) * L₂)) t)) c₂ y := by
    intro j n₂ y hy
    have hd := shift_y_curve_dispU_hasDerivAt hper_f hcurv0 hiso j n₂ hy
    have hpx : partialX (quadraticDisplacement 0 0 0) (pt (T.η j 0 (y - (n₂ : ℝ) * L₂)) y +
        L₂ • e1) -
        partialX (quadraticDisplacement 0 0 0) (pt (T.η j 0 (y - (n₂ : ℝ) * L₂)) y) = 0 := by
      simp [partialX_quadraticDisplacement]
    have hc_eq : shiftYVal T hiso 0 0 0 j ⟨0, T.hcols j⟩ 0 n₂ = c₂ :=
      (shiftVals_global_const T hper_f hcurv0 hiso).2 j ⟨0, T.hcols j⟩ 0 n₂
    dsimp only at hd
    rw [hpx, zero_mul, sub_zero, hc_eq] at hd
    exact hd
  have hc₁ : c₁ = 0 := by
    have hrow : ∀ j : Fin T.rows,
        g₁ (pt 0 (T.y j.succ)) - g₁ (pt 0 (T.y j.castSucc)) =
          c₁ * (T.y j.succ - T.y j.castSucc) := by
      intro j
      have hle : T.y j.castSucc ≤ T.y j.succ :=
        (T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)).le
      have hcont_c : ContinuousOn (fun t ↦ g₁ (pt (T.η j 0 t) t))
          (Set.Icc (T.y j.castSucc) (T.y j.succ)) := by
        refine hg₁_cont.comp_continuousOn ?_
        have hηc : ContinuousOn (T.η j 0) (Set.Icc (T.y j.castSucc) (T.y j.succ)) :=
          fun t ht ↦ (T.hη_diff j 0 t ht).continuousAt.continuousWithinAt
        have heq_pt : (fun t ↦ pt (T.η j 0 t) t) = fun t ↦ T.η j 0 t • e0 + t • e1 :=
          funext fun t ↦ by ext k; fin_cases k <;> simp
        rw [heq_pt]
        exact (hηc.smul continuousOn_const).add (continuousOn_id.smul continuousOn_const)
      have hdiff := eq_of_continuousOn_hasDerivAt_on_Ioo hle hcont_c (fun t ht ↦ by
        simpa using hg₁_curve j 0 (by simpa using ht))
      have hbot := hg₁_horiz j (T.y j.castSucc) ⟨le_rfl, hle⟩ 0 0 (T.η j 0 (T.y j.castSucc))
      have htop := hg₁_horiz j (T.y j.succ) ⟨hle, le_rfl⟩ 0 0 (T.η j 0 (T.y j.succ))
      simp only [Int.cast_zero, zero_mul, add_zero] at hbot htop
      linarith
    have hsum : ∑ j : Fin T.rows, (g₁ (pt 0 (T.y j.succ)) - g₁ (pt 0 (T.y j.castSucc))) =
        g₁ (pt 0 L₂) - g₁ (pt 0 0) := by
      rw [fin_sum_sub (fun k ↦ g₁ (pt 0 (T.y k))), T.hy₀, T.hyR]
    have hsum2 : ∑ j : Fin T.rows, c₁ * (T.y j.succ - T.y j.castSucc) = c₁ * L₂ := by
      rw [← Finset.mul_sum, fin_sum_sub (fun k ↦ T.y k), T.hy₀, T.hyR, sub_zero]
    have hg₁_L₂ : g₁ (pt 0 L₂) - g₁ (pt 0 0) = c₁ * L₂ := by
      rw [← hsum, ← hsum2]; exact Finset.sum_congr rfl fun j _ ↦ hrow j
    have hg₂_L₁ : g₂ (pt L₁ 0) - g₂ (pt 0 0) = 0 := by
      have hy0 : T.y (⟨0, T.hrows⟩ : Fin T.rows).castSucc ≤
          T.y (⟨0, T.hrows⟩ : Fin T.rows).succ :=
        (T.hy_strict (show (⟨0, T.hrows⟩ : Fin T.rows).castSucc <
          (⟨0, T.hrows⟩ : Fin T.rows).succ from Nat.lt_succ_self 0)).le
      have hh := hg₂_horiz ⟨0, T.hrows⟩ (T.y 0) ⟨le_rfl, hy0⟩ 0 0 L₁
      simp only [T.hy₀, Int.cast_zero, zero_mul, add_zero] at hh
      linarith
    have hcomm : g₁ (pt 0 L₂) - g₁ (pt 0 0) = g₂ (pt L₁ 0) - g₂ (pt 0 0) := by
      dsimp only [g₁, g₂]
      rw [pt_add_L1_e0', pt_add_L2_e1', pt_add_L1_e0', pt_add_L2_e1']
      ring_nf
    exact (mul_eq_zero.mp (by linarith)).resolve_right T.hL₂.ne'
  have hh₁_horiz : ∀ (j : Fin T.rows) (y' : ℝ) (_ : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (n₂ : ℤ) (a b : ℝ),
      h₁ (pt b (y' + (n₂ : ℝ) * L₂)) = h₁ (pt a (y' + (n₂ : ℝ) * L₂)) := by
    intro j y' hy' n₂ a b
    have hconst := piecewise_horiz_line_const T j y' hy'
      (hh₁_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) 0
      (fun n₁ i x hx ↦ by
        have hd := shift_x_horiz_dispV_hasDerivAt hper_f hcurv0 hiso j i n₁ n₂
          (eventually_mem_shiftedStrip_horiz T j i n₁ n₂ hy' hx)
        have hpy : partialY (quadraticDisplacement 0 0 0) (pt x (y' + (n₂ : ℝ) * L₂) + L₁ • e0) -
            partialY (quadraticDisplacement 0 0 0) (pt x (y' + (n₂ : ℝ) * L₂)) = 0 := by
          simp [partialY_quadraticDisplacement]
        have hc_eq : shiftXVal T hiso 0 0 0 j i n₁ n₂ = 0 := by
          rw [(shiftVals_global_const T hper_f hcurv0 hiso).1 j i n₁ n₂]; exact hc₁
        dsimp only at hd
        rw [hpy, zero_mul, sub_zero, hc_eq, neg_zero] at hd
        exact hd) a b
    dsimp only [Function.comp_def, id_eq] at hconst
    linarith
  have hh₁_const : ∀ p q : ℝ², h₁ p = h₁ q :=
    piecewise_const_on_R2_of_rows T hh₁_cont hh₁_horiz (fun j n₂ y hy ↦
      shift_x_curve_dispV_zero_hasDerivAt hper_f hper_w hiso hc₁ j n₂ hy)
  have hc₂ : c₂ = 0 := by
    have hh₂_L₁ : h₂ (pt L₁ 0) - h₂ (pt 0 0) = (-c₂) * L₁ := by
      have hy0 : T.y (⟨0, T.hrows⟩ : Fin T.rows).castSucc ≤
          T.y (⟨0, T.hrows⟩ : Fin T.rows).succ :=
        (T.hy_strict (show (⟨0, T.hrows⟩ : Fin T.rows).castSucc <
          (⟨0, T.hrows⟩ : Fin T.rows).succ from Nat.lt_succ_self 0)).le
      have hy0_eq : (⟨0, T.hrows⟩ : Fin T.rows).castSucc = 0 := Fin.ext rfl
      have hconst := piecewise_horiz_line_const T ⟨0, T.hrows⟩ (T.y 0) ⟨le_rfl, hy0⟩
        (hh₂_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) (-c₂)
        (fun n₁ i x hx ↦ by
          have hd := shift_y_horiz_dispV_hasDerivAt hper_f hcurv0 hiso ⟨0, T.hrows⟩ i n₁ 0
            (eventually_mem_shiftedStrip_horiz T ⟨0, T.hrows⟩ i n₁ 0 ⟨le_rfl, hy0⟩ hx)
          rw [hy0_eq] at hd
          have hpy : partialY (quadraticDisplacement 0 0 0) (pt x (T.y 0 + (0 : ℤ) * L₂) +
              L₂ • e1) -
              partialY (quadraticDisplacement 0 0 0) (pt x (T.y 0 + (0 : ℤ) * L₂)) = 0 := by
            simp [partialY_quadraticDisplacement]
          have hc_eq : shiftYVal T hiso 0 0 0 ⟨0, T.hrows⟩ i n₁ 0 = c₂ :=
            (shiftVals_global_const T hper_f hcurv0 hiso).2 ⟨0, T.hrows⟩ i n₁ 0
          dsimp only at hd
          rw [hpy, zero_mul, sub_zero, hc_eq] at hd
          exact hd) 0 L₁
      dsimp only [Function.comp_def, id_eq] at hconst
      simp only [T.hy₀, Int.cast_zero, zero_mul, add_zero, sub_zero] at hconst
      exact hconst
    have hcomm : h₂ (pt L₁ 0) - h₂ (pt 0 0) = h₁ (pt 0 L₂) - h₁ (pt 0 0) := by
      dsimp only [h₁, h₂]
      rw [pt_add_L1_e0', pt_add_L2_e1', pt_add_L1_e0', pt_add_L2_e1']
      ring_nf
    have hh₁_zero : h₁ (pt 0 L₂) - h₁ (pt 0 0) = 0 := by rw [hh₁_const (pt 0 L₂) (pt 0 0), sub_self]
    have hneg : -c₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right T.hL₁.ne'
    linarith
  have hh₂_horiz : ∀ (j : Fin T.rows) (y' : ℝ) (_ : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
      (n₂ : ℤ) (a b : ℝ),
      h₂ (pt b (y' + (n₂ : ℝ) * L₂)) = h₂ (pt a (y' + (n₂ : ℝ) * L₂)) := by
    intro j y' hy' n₂ a b
    have hconst := piecewise_horiz_line_const T j y' hy'
      (hh₂_cont.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) 0
      (fun n₁ i x hx ↦ by
        have hd := shift_y_horiz_dispV_hasDerivAt hper_f hcurv0 hiso j i n₁ n₂
          (eventually_mem_shiftedStrip_horiz T j i n₁ n₂ hy' hx)
        have hpy : partialY (quadraticDisplacement 0 0 0) (pt x (y' + (n₂ : ℝ) * L₂) + L₂ • e1) -
            partialY (quadraticDisplacement 0 0 0) (pt x (y' + (n₂ : ℝ) * L₂)) = 0 := by
          simp [partialY_quadraticDisplacement]
        have hc_eq : shiftYVal T hiso 0 0 0 j i n₁ n₂ = 0 := by
          rw [(shiftVals_global_const T hper_f hcurv0 hiso).2 j i n₁ n₂]; exact hc₂
        dsimp only at hd
        rw [hpy, zero_mul, sub_zero, hc_eq, neg_zero] at hd
        exact hd) a b
    dsimp only [Function.comp_def, id_eq] at hconst
    linarith
  refine ⟨?_, ?_, hh₁_const, ?_⟩
  · exact piecewise_const_on_R2_of_rows T hg₁_cont hg₁_horiz (fun j n₂ y hy ↦ by
      have hd := hg₁_curve j n₂ hy; rwa [hc₁] at hd)
  · exact piecewise_const_on_R2_of_rows T hg₂_cont hg₂_horiz (fun j n₂ y hy ↦ by
      have hd := hg₂_curve j n₂ hy; rwa [hc₂] at hd)
  · exact piecewise_const_on_R2_of_rows T hh₂_cont hh₂_horiz (fun j n₂ y hy ↦
      shift_y_curve_dispV_zero_hasDerivAt hper_f hper_w hiso hc₂ j n₂ hy)

/-- Global constancy of unit-cell `x`-increments of `dispU dx` for piecewise-`C²` isometric
deflections with doubly periodic `dispW dx`. -/
theorem dispU_shift_x_const_piecewise {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx) (p : ℝ²) :
    dispU dx (p + L₁ • e0) - dispU dx p = dispU dx (pt L₁ 0) - dispU dx 0 := by
  have h := (piecewise_membrane_shifts_const T hper_f hper_w hiso).1 p 0
  have heq : (0 : ℝ²) + L₁ • e0 = pt L₁ 0 := by
    ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]
  rwa [heq] at h

/-- Global constancy of unit-cell `y`-increments of `dispU dx` for piecewise-`C²` isometric
deflections with doubly periodic `dispW dx`. -/
theorem dispU_shift_y_const_piecewise {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx) (p : ℝ²) :
    dispU dx (p + L₂ • e1) - dispU dx p = dispU dx (pt 0 L₂) - dispU dx 0 := by
  have h := (piecewise_membrane_shifts_const T hper_f hper_w hiso).2.1 p 0
  have heq : (0 : ℝ²) + L₂ • e1 = pt 0 L₂ := by
    ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]
  rwa [heq] at h

/-- Global constancy of unit-cell `x`-increments of `dispV dx` for piecewise-`C²` isometric
deflections with doubly periodic `dispW dx`. -/
theorem dispV_shift_x_const_piecewise {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx) (p : ℝ²) :
    dispV dx (p + L₁ • e0) - dispV dx p = dispV dx (pt L₁ 0) - dispV dx 0 := by
  have h := (piecewise_membrane_shifts_const T hper_f hper_w hiso).2.2.1 p 0
  have heq : (0 : ℝ²) + L₁ • e0 = pt L₁ 0 := by
    ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]
  rwa [heq] at h

/-- Global constancy of unit-cell `y`-increments of `dispV dx` for piecewise-`C²` isometric
deflections with doubly periodic `dispW dx`. -/
theorem dispV_shift_y_const_piecewise {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hper_f : IsDoublyPeriodic L₁ L₂ f) (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx))
    (hiso : IsPiecewiseC2Isometric T f dx) (p : ℝ²) :
    dispV dx (p + L₂ • e1) - dispV dx p = dispV dx (pt 0 L₂) - dispV dx 0 := by
  have h := (piecewise_membrane_shifts_const T hper_f hper_w hiso).2.2.2 p 0
  have heq : (0 : ℝ²) + L₂ • e1 = pt 0 L₂ := by
    ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]
  rwa [heq] at h

end

end Papers.arxiv_2511_00223
