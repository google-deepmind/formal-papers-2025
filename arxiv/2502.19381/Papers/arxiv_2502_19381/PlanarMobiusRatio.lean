module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19381.PlanarCone

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Möbius Reparameterization of the Planar Stationarity Ratio Function

One-dimensional real-analytic properties of the Möbius reparameterization
$u \mapsto f_\alpha((1 + u) / (1 - u))$ of the planar stationarity ratio function
`planarRatioFn α r`, including derivative factorization, monotonicity in non-acute
($\alpha \ge \pi / 2$) and acute ($\alpha < \pi / 2$) regimes, critical point `planarCritU`, and
root existence/localization across the interior cone, gap, and boundary regimes.

## Main declarations

* `planarMobiusRatio`: Möbius reparameterization $g_\alpha(u) = f_\alpha((1 + u) / (1 - u))$.
* `planarCritU`: positive acute critical point $\frac{s}{c}\sqrt{\frac{1+s^2}{1+c^2}} \in (0, 1)$.
* `planarMobiusRatio_strictMonoOn_nonacute`, `planarMobiusRatio_monotone_acute`,
  `planarMobiusRatio_abs_le_tan_acute`: monotonicity and sector-angle bounds.
* `mobius_acute_roots_interior_cone`, `mobius_acute_roots_pos_gap`,
  `mobius_acute_roots_neg_gap`: exact root and sign-change locations for acute planar cones.

## Source correspondence

* Section 2, Proposition 4 (`\label{geom4}`, `cone.tex`, lines
  265–287, `arXiv:2502.19381v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_19381

open Set

/-! ### Möbius reparameterization of the planar ratio function -/

section MobiusRatio

/-- Möbius reparameterization $g_\alpha(u) = f_\alpha\bigl((1 + u)/(1 - u)\bigr)$ of
`planarRatioFn α`. -/
noncomputable def planarMobiusRatio (α u : ℝ) : ℝ :=
  let s := Real.sin (α / 2)
  let c := Real.cos (α / 2)
  (s / c) * (u * (1 + s ^ 2 + c ^ 2 * u ^ 2)) / (s ^ 2 + (1 + c ^ 2) * u ^ 2)

/-- Definitional unfolding of `planarMobiusRatio`. -/
lemma planarMobiusRatio_def (α u : ℝ) :
    planarMobiusRatio α u =
      (Real.sin (α / 2) / Real.cos (α / 2)) *
        (u * (1 + Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 * u ^ 2)) /
        (Real.sin (α / 2) ^ 2 + (1 + Real.cos (α / 2) ^ 2) * u ^ 2) := by
  rfl

private lemma mobius_den_pos {α : ℝ} (hs : 0 < Real.sin (α / 2)) (u : ℝ) :
    0 < Real.sin (α / 2) ^ 2 + (1 + Real.cos (α / 2) ^ 2) * u ^ 2 := by
  positivity

/-- Odd symmetry of `planarMobiusRatio`. -/
lemma planarMobiusRatio_neg (α u : ℝ) :
    planarMobiusRatio α (-u) = -planarMobiusRatio α u := by
  simp only [planarMobiusRatio_def]; ring

/-- Value of `planarMobiusRatio` at `1`. -/
lemma planarMobiusRatio_one (α : ℝ) :
    planarMobiusRatio α 1 = Real.sin (α / 2) / Real.cos (α / 2) := by
  simp only [planarMobiusRatio_def, one_pow, mul_one, one_mul]
  have hden : Real.sin (α / 2) ^ 2 + (1 + Real.cos (α / 2) ^ 2) = 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have heq : 1 + Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 = 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  rw [heq, hden, mul_div_cancel_right₀ _ two_ne_zero]

/-- Value of `planarMobiusRatio` at `-1`. -/
lemma planarMobiusRatio_neg_one (α : ℝ) :
    planarMobiusRatio α (-1) = -(Real.sin (α / 2) / Real.cos (α / 2)) := by
  rw [planarMobiusRatio_neg, planarMobiusRatio_one]

/-- Identity $f_\alpha((1 + u) / (1 - u)) = g_\alpha(u)$ for $u \neq 1$. -/
lemma planarRatioFn_eq_mobius {α u : ℝ} (hc : Real.cos (α / 2) ≠ 0)
    (hs : 0 < Real.sin (α / 2)) (hu : u ≠ 1) :
    planarRatioFn α ((1 + u) / (1 - u)) = planarMobiusRatio α u := by
  let s := Real.sin (α / 2)
  let c := Real.cos (α / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
  have hs2 : 1 - c ^ 2 = s ^ 2 := by linarith
  have hc2 : 1 - s ^ 2 = c ^ 2 := by linarith
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hden : s ^ 2 + (1 + c ^ 2) * u ^ 2 ≠ 0 := (mobius_den_pos hs u).ne'
  have hr_sub : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by
    field_simp [h1u]; ring
  have hr_add : (1 + u) / (1 - u) + 1 = 2 / (1 - u) := by
    field_simp [h1u]; ring
  have hnum : ((1 + u) / (1 - u)) ^ 2 + 2 * s ^ 2 * ((1 + u) / (1 - u)) + 1 =
      2 * (1 + s ^ 2 + c ^ 2 * u ^ 2) / (1 - u) ^ 2 := by
    rw [← hc2]; field_simp [h1u]; ring
  have hqc_eq : ((1 + u) / (1 - u)) ^ 2 - 2 * c ^ 2 * ((1 + u) / (1 - u)) + 1 =
      2 * (s ^ 2 + (1 + c ^ 2) * u ^ 2) / (1 - u) ^ 2 := by
    rw [← hs2]; field_simp [h1u]; ring
  rw [planarRatioFn_def, planarMobiusRatio_def, hr_sub, hr_add, hnum, hqc_eq]
  dsimp only [s, c] at hden ⊢
  field_simp [hc, h1u, hden]

/-- Identity $f_\alpha(r) = g_\alpha((r - 1) / (r + 1))$ for $r > 0$. -/
lemma planarRatioFn_eq_mobius_of_pos {α r : ℝ} (hc : Real.cos (α / 2) ≠ 0)
    (hs : 0 < Real.sin (α / 2)) (hr : 0 < r) :
    planarRatioFn α r = planarMobiusRatio α ((r - 1) / (r + 1)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hu1 : (r - 1) / (r + 1) ≠ 1 := by
    intro h; rw [div_eq_iff hr1] at h; linarith
  have hinv : (1 + (r - 1) / (r + 1)) / (1 - (r - 1) / (r + 1)) = r := by
    field_simp [hr1]; ring
  rw [← planarRatioFn_eq_mobius hc hs hu1, hinv]

/-- For `0 < r`, the Möbius parameter `(r - 1) / (r + 1)` lies in `(-1, 1)`. -/
lemma mobius_map_mem_Ioo {r : ℝ} (hr : 0 < r) :
    (r - 1) / (r + 1) ∈ Ioo (-1 : ℝ) 1 := by
  have hr1 : 0 < r + 1 := by linarith
  exact ⟨by rw [lt_div_iff₀ hr1]; linarith, by rw [div_lt_iff₀ hr1]; linarith⟩

/-- For `u ∈ (-1, 1)`, the inverse Möbius parameter `(1 + u) / (1 - u)` is strictly positive. -/
lemma mobius_inv_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 + u) / (1 - u) :=
  div_pos (by linarith [hu.1]) (by linarith [hu.2])

/-- Left-inverse identity `((1 + u) / (1 - u) - 1) / ((1 + u) / (1 - u) + 1) = u` for `u ≠ 1`. -/
lemma mobius_inv_sub_div_add {u : ℝ} (hu : u ≠ 1) :
    (((1 + u) / (1 - u)) - 1) / (((1 + u) / (1 - u)) + 1) = u := by
  field_simp [sub_ne_zero.mpr hu.symm]; ring

/-- Strict monotonicity of the inverse Möbius map on `(-1, 1)`. -/
lemma mobius_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ (1 + u) / (1 - u)) (Ioo (-1 : ℝ) 1) := by
  intro u hu v hv huv
  rw [div_lt_div_iff₀ (by linarith [hu.2]) (by linarith [hv.2])]; nlinarith

private lemma hasDerivAt_planarMobiusRatio {α : ℝ} (hs : 0 < Real.sin (α / 2)) (u : ℝ) :
    let s := Real.sin (α / 2)
    let c := Real.cos (α / 2)
    HasDerivAt (planarMobiusRatio α)
      ((s / c) * ((1 - u ^ 2) * (s ^ 2 * (1 + s ^ 2) - c ^ 2 * (1 + c ^ 2) * u ^ 2)) /
        (s ^ 2 + (1 + c ^ 2) * u ^ 2) ^ 2) u := by
  intro s c
  have hden : s ^ 2 + (1 + c ^ 2) * u ^ 2 ≠ 0 := (mobius_den_pos hs u).ne'
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hnum : HasDerivAt (fun t : ℝ ↦ (s / c) * (t * (1 + s ^ 2 + c ^ 2 * t ^ 2)))
      ((s / c) * (1 + s ^ 2 + 3 * c ^ 2 * u ^ 2)) u := by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + s ^ 2 + c ^ 2 * t ^ 2) (2 * c ^ 2 * u) u :=
      ((hasDerivAt_const u (1 + s ^ 2)).fun_add
        ((hid.fun_pow 2).const_mul (c ^ 2))).congr_deriv (by norm_num; ring)
    exact ((hid.fun_mul hq).const_mul (s / c)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun t : ℝ ↦ s ^ 2 + (1 + c ^ 2) * t ^ 2)
      (2 * (1 + c ^ 2) * u) u :=
    ((hasDerivAt_const u (s ^ 2)).fun_add
      ((hid.fun_pow 2).const_mul (1 + c ^ 2))).congr_deriv (by norm_num; ring)
  have hderiv := (hnum.fun_div hden_d hden).congr_deriv (by
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
    have hpoly : (1 + s ^ 2 + 3 * c ^ 2 * u ^ 2) * (s ^ 2 + (1 + c ^ 2) * u ^ 2) -
          u * (1 + s ^ 2 + c ^ 2 * u ^ 2) * (2 * (1 + c ^ 2) * u) =
        (1 - u ^ 2) * (s ^ 2 * (1 + s ^ 2) - c ^ 2 * (1 + c ^ 2) * u ^ 2) := by
      linear_combination (s ^ 2 + c ^ 2 + 1) * u ^ 2 * hsc
    calc ((s / c) * (1 + s ^ 2 + 3 * c ^ 2 * u ^ 2) * (s ^ 2 + (1 + c ^ 2) * u ^ 2) -
          (s / c) * (u * (1 + s ^ 2 + c ^ 2 * u ^ 2)) * (2 * (1 + c ^ 2) * u)) /
          (s ^ 2 + (1 + c ^ 2) * u ^ 2) ^ 2
        = ((s / c) * ((1 + s ^ 2 + 3 * c ^ 2 * u ^ 2) * (s ^ 2 + (1 + c ^ 2) * u ^ 2) -
            u * (1 + s ^ 2 + c ^ 2 * u ^ 2) * (2 * (1 + c ^ 2) * u))) /
          (s ^ 2 + (1 + c ^ 2) * u ^ 2) ^ 2 := by ring
      _ = _ := by rw [hpoly])
  have heq : (fun t ↦ (s / c) * (t * (1 + s ^ 2 + c ^ 2 * t ^ 2)) /
      (s ^ 2 + (1 + c ^ 2) * t ^ 2)) = planarMobiusRatio α :=
    funext fun t ↦ (planarMobiusRatio_def α t).symm
  rwa [heq] at hderiv

/-- Continuity of `planarMobiusRatio α` on `ℝ` when `0 < sin (α / 2)`. -/
lemma continuous_planarMobiusRatio {α : ℝ} (hs : 0 < Real.sin (α / 2)) :
    Continuous (planarMobiusRatio α) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_planarMobiusRatio hs u).continuousAt

/-- Critical point $u_0(\alpha) = \frac{s}{c}\sqrt{\frac{1+s^2}{1+c^2}} \in (0, 1)$ for acute
$\alpha \in (0, \pi/2)$. -/
noncomputable def planarCritU (α : ℝ) : ℝ :=
  (Real.sin (α / 2) / Real.cos (α / 2)) *
    Real.sqrt ((1 + Real.sin (α / 2) ^ 2) / (1 + Real.cos (α / 2) ^ 2))

/-- Definitional unfolding of `planarCritU`. -/
lemma planarCritU_def (α : ℝ) :
    planarCritU α =
      (Real.sin (α / 2) / Real.cos (α / 2)) *
        Real.sqrt ((1 + Real.sin (α / 2) ^ 2) / (1 + Real.cos (α / 2) ^ 2)) := by
  rfl

private lemma planarCritU_sq {α : ℝ} (hc : 0 < Real.cos (α / 2)) :
    planarCritU α ^ 2 =
      Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) /
        (Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2)) := by
  rw [planarCritU_def, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hc.ne', (by positivity : 1 + Real.cos (α / 2) ^ 2 ≠ 0)]

/-- For acute `0 < α < π / 2`, `planarCritU α` lies in `(0, 1)`. -/
lemma planarCritU_mem_Ioo {α : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2) :
    planarCritU α ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsltc : Real.sin (α / 2) ^ 2 < Real.cos (α / 2) ^ 2 := by
    have h2 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
      conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    linarith
  have hpos : 0 < planarCritU α := by rw [planarCritU_def]; positivity
  refine ⟨hpos, ?_⟩
  have hsq : planarCritU α ^ 2 < 1 ^ 2 := by
    rw [planarCritU_sq hc, one_pow, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (Real.sin (α / 2)), sq_nonneg (Real.cos (α / 2))]
  exact (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2

/-- Critical value `planarMobiusRatio α (planarCritU α) = tan (planarSectorHalfAngle α)`. -/
lemma planarMobiusRatio_critU {α : ℝ} (hs : 0 < Real.sin (α / 2))
    (hc : 0 < Real.cos (α / 2)) :
    planarMobiusRatio α (planarCritU α) = Real.tan (planarSectorHalfAngle α) := by
  let s := Real.sin (α / 2)
  let c := Real.cos (α / 2)
  let q := (1 + s ^ 2) / (1 + c ^ 2)
  have hq_pos : 0 < q := by positivity
  have hu_sq : planarCritU α ^ 2 = (s ^ 2 / c ^ 2) * q := by
    rw [planarCritU_sq hc]; dsimp only [q, s, c]
    field_simp [hc.ne', (by positivity : 1 + Real.cos (α / 2) ^ 2 ≠ 0)]
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
  have hs_sub : Real.sin (α / 2) ^ 2 = 1 - Real.cos (α / 2) ^ 2 := by linarith
  have h1 : 1 + s ^ 2 + c ^ 2 * (s ^ 2 / c ^ 2 * q) = 2 * q := by
    dsimp only [q, s, c]
    field_simp [hc.ne', (by positivity : 1 + Real.cos (α / 2) ^ 2 ≠ 0)]
    rw [hs_sub]; ring
  have h2 : s ^ 2 + (1 + c ^ 2) * (s ^ 2 / c ^ 2 * q) = 2 * (s ^ 2 / c ^ 2) := by
    dsimp only [q, s, c]
    field_simp [hc.ne', (by positivity : 1 + Real.cos (α / 2) ^ 2 ≠ 0)]
    rw [hs_sub]; ring
  have hval : planarMobiusRatio α (planarCritU α) = q * Real.sqrt q := by
    rw [planarMobiusRatio_def]
    change (s / c) * (planarCritU α * (1 + s ^ 2 + c ^ 2 * planarCritU α ^ 2)) /
        (s ^ 2 + (1 + c ^ 2) * planarCritU α ^ 2) = q * Real.sqrt q
    rw [hu_sq, show planarCritU α = (s / c) * Real.sqrt q from planarCritU_def α, h1, h2]
    dsimp only [q, s, c]
    field_simp [hc.ne', hs.ne']
  rw [hval, tan_planarSectorHalfAngle]
  change q * Real.sqrt q = q ^ ((3 : ℝ) / 2)
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
    Real.rpow_add hq_pos, Real.rpow_one]

/-- Negative critical value
`planarMobiusRatio α (-planarCritU α) = -tan (planarSectorHalfAngle α)`. -/
lemma planarMobiusRatio_neg_critU {α : ℝ} (hs : 0 < Real.sin (α / 2))
    (hc : 0 < Real.cos (α / 2)) :
    planarMobiusRatio α (-planarCritU α) = -Real.tan (planarSectorHalfAngle α) := by
  rw [planarMobiusRatio_neg, planarMobiusRatio_critU hs hc]

/-- Strict monotonicity of `planarMobiusRatio α` on `[-1, 1]` in the non-acute regime
`π / 2 ≤ α`. -/
theorem planarMobiusRatio_strictMonoOn_nonacute {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi)
    (hge : Real.pi / 2 ≤ α) :
    StrictMonoOn (planarMobiusRatio α) (Icc (-1 : ℝ) 1) := by
  have hs : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith)
  have hc : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_le : Real.cos α ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
  have hc_le_s : Real.cos (α / 2) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
    have h2 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
      conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    linarith
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-1 : ℝ) 1)
    (continuous_planarMobiusRatio hs).continuousOn
    (fun u _ ↦ (hasDerivAt_planarMobiusRatio hs u).hasDerivWithinAt) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hmono_coef : Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) ≤
      Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) := by
    nlinarith [sq_nonneg (Real.cos (α / 2)), sq_nonneg (Real.sin (α / 2))]
  have hfac : 0 < Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) -
      Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u ^ 2 := by
    have hs_pos : 0 < Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) := by positivity
    nlinarith [sq_nonneg u]
  positivity

/-- Piecewise strict monotonicity and antitonicity of `planarMobiusRatio α` on `[-1, -u₀]`,
`[-u₀, u₀]`, and `[u₀, 1]` for acute `0 < α < π / 2`. -/
theorem planarMobiusRatio_monotone_acute {α : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2) :
    let u₀ := planarCritU α
    StrictAntiOn (planarMobiusRatio α) (Icc (-1 : ℝ) (-u₀)) ∧
      StrictMonoOn (planarMobiusRatio α) (Icc (-u₀) u₀) ∧
      StrictAntiOn (planarMobiusRatio α) (Icc u₀ 1) := by
  intro u₀
  have hs : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := planarCritU_mem_Ioo h0 hα
  have hu₀_sq : Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u₀ ^ 2 =
      Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) := by
    rw [planarCritU_sq hc]; field_simp [hc.ne', (by positivity : 1 + Real.cos (α / 2) ^ 2 ≠ 0)]
  have hc_pos_fac : 0 < Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) := by positivity
  have hcont : Continuous (planarMobiusRatio α) := continuous_planarMobiusRatio hs
  have hderiv : ∀ (S : Set ℝ) (u : ℝ), HasDerivWithinAt (planarMobiusRatio α)
      ((Real.sin (α / 2) / Real.cos (α / 2)) *
        ((1 - u ^ 2) * (Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) -
          Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u ^ 2)) /
        (Real.sin (α / 2) ^ 2 + (1 + Real.cos (α / 2) ^ 2) * u ^ 2) ^ 2) S u :=
    fun _ u ↦ (hasDerivAt_planarMobiusRatio hs u).hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont.continuousOn
      (fun u _ ↦ hderiv _ u) ?_
    intro u hu; rw [interior_Icc] at hu
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hu₀.1]
    have hneg : Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) -
        Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u ^ 2 < 0 := by
      have : u₀ ^ 2 < u ^ 2 := by nlinarith [hu.2, hu₀.1]
      nlinarith [hu₀_sq, hc_pos_fac]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hs hc)
      (mul_neg_of_pos_of_neg h1u2 hneg)) (sq_pos_of_pos (mobius_den_pos hs u))
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont.continuousOn
      (fun u _ ↦ hderiv _ u) ?_
    intro u hu; rw [interior_Icc] at hu
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hu₀.2]
    have hpos : 0 < Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) -
        Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u ^ 2 := by
      have : u ^ 2 < u₀ ^ 2 := by nlinarith [hu.1, hu.2]
      nlinarith [hu₀_sq, hc_pos_fac]
    positivity
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont.continuousOn
      (fun u _ ↦ hderiv _ u) ?_
    intro u hu; rw [interior_Icc] at hu
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hu₀.1]
    have hneg : Real.sin (α / 2) ^ 2 * (1 + Real.sin (α / 2) ^ 2) -
        Real.cos (α / 2) ^ 2 * (1 + Real.cos (α / 2) ^ 2) * u ^ 2 < 0 := by
      have : u₀ ^ 2 < u ^ 2 := by nlinarith [hu.1, hu₀.1]
      nlinarith [hu₀_sq, hc_pos_fac]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hs hc)
      (mul_neg_of_pos_of_neg h1u2 hneg)) (sq_pos_of_pos (mobius_den_pos hs u))

private lemma sin_cos_half_pos_of_acute {α : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2) :
    0 < Real.sin (α / 2) ∧ 0 < Real.cos (α / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos]),
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Sharp range bound `|planarMobiusRatio α u| ≤ tan (planarSectorHalfAngle α)` for
`u ∈ (-1, 1)` when `0 < α < π / 2`. -/
theorem planarMobiusRatio_abs_le_tan_acute {α u : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2)
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    |planarMobiusRatio α u| ≤ Real.tan (planarSectorHalfAngle α) := by
  obtain ⟨hs, hc⟩ := sin_cos_half_pos_of_acute h0 hα
  obtain ⟨hL, hM, hR⟩ := planarMobiusRatio_monotone_acute h0 hα
  have hu₀ := planarCritU_mem_Ioo h0 hα
  have hval := planarMobiusRatio_critU hs hc
  have hvaln := planarMobiusRatio_neg_critU hs hc
  have h1 := planarMobiusRatio_one α
  have hm1 := planarMobiusRatio_neg_one α
  have hsc_lt : Real.sin (α / 2) / Real.cos (α / 2) < Real.tan (planarSectorHalfAngle α) := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos h0).le
      (planarSectorHalfAngle_lt_pi_div_two α) (half_angle_lt_planarSectorHalfAngle h0 hα)
  rw [abs_le]
  by_cases h1u : u ≤ -planarCritU α
  · have hlo : -Real.tan (planarSectorHalfAngle α) ≤ planarMobiusRatio α u := by
      rw [← hvaln]; exact hL.antitoneOn ⟨hu.1.le, h1u⟩ ⟨by linarith [hu₀.2], le_rfl⟩ h1u
    have hhi : planarMobiusRatio α u ≤ -(Real.sin (α / 2) / Real.cos (α / 2)) := by
      rw [← hm1]; exact hL.antitoneOn ⟨le_rfl, by linarith [hu₀.2]⟩ ⟨hu.1.le, h1u⟩ hu.1.le
    exact ⟨hlo, by linarith [div_pos hs hc]⟩
  · by_cases h2u : u ≤ planarCritU α
    · push Not at h1u
      refine ⟨?_, ?_⟩
      · rw [← hvaln]
        exact hM.monotoneOn ⟨le_rfl, by linarith [hu₀.1]⟩ ⟨h1u.le, h2u⟩ h1u.le
      · rw [← hval]
        exact hM.monotoneOn ⟨h1u.le, h2u⟩ ⟨by linarith [hu₀.1], le_rfl⟩ h2u
    · push Not at h2u
      have hhi : planarMobiusRatio α u ≤ Real.tan (planarSectorHalfAngle α) := by
        rw [← hval]; exact hR.antitoneOn ⟨le_rfl, hu₀.2.le⟩ ⟨h2u.le, hu.2.le⟩ h2u.le
      have hlo : Real.sin (α / 2) / Real.cos (α / 2) ≤ planarMobiusRatio α u := by
        rw [← h1]; exact hR.antitoneOn ⟨h2u.le, hu.2.le⟩ ⟨hu₀.2.le, le_rfl⟩ hu.2.le
      exact ⟨by linarith [div_pos hs hc], hhi⟩

/-- Root existence, uniqueness, and strict sign change on `(-1, 1)` when `|y| ≤ sin (α/2)/cos (α/2)`
in the acute regime. -/
theorem mobius_acute_roots_interior_cone {α y : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2)
    (hy : |y| ≤ Real.sin (α / 2) / Real.cos (α / 2)) :
    ∃ u₀ ∈ Ioo (-planarCritU α) (planarCritU α),
      planarMobiusRatio α u₀ = y ∧
        (∀ u ∈ Ioo (-1 : ℝ) u₀, planarMobiusRatio α u < y) ∧
        (∀ u ∈ Ioo u₀ 1, y < planarMobiusRatio α u) := by
  obtain ⟨hs, hc⟩ := sin_cos_half_pos_of_acute h0 hα
  obtain ⟨hL, hM, hR⟩ := planarMobiusRatio_monotone_acute h0 hα
  have hcrit := planarCritU_mem_Ioo h0 hα
  have hsc_lt : Real.sin (α / 2) / Real.cos (α / 2) < Real.tan (planarSectorHalfAngle α) := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos h0).le
      (planarSectorHalfAngle_lt_pi_div_two α) (half_angle_lt_planarSectorHalfAngle h0 hα)
  have hcont : ContinuousOn (planarMobiusRatio α) (Icc (-planarCritU α) (planarCritU α)) :=
    (continuous_planarMobiusRatio hs).continuousOn
  have hy_oo : y ∈ Ioo (planarMobiusRatio α (-planarCritU α))
      (planarMobiusRatio α (planarCritU α)) := by
    rw [planarMobiusRatio_neg_critU hs hc, planarMobiusRatio_critU hs hc]
    exact ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hiv : Icc (planarMobiusRatio α (-planarCritU α)) (planarMobiusRatio α (planarCritU α)) ⊆
      planarMobiusRatio α '' Icc (-planarCritU α) (planarCritU α) :=
    intermediate_value_Icc (by linarith [hcrit.1]) hcont
  obtain ⟨u₀, hu₀_cc, hu₀_eq⟩ := hiv ⟨hy_oo.1.le, hy_oo.2.le⟩
  have hu₀_oo : u₀ ∈ Ioo (-planarCritU α) (planarCritU α) := by
    refine ⟨lt_of_le_of_ne hu₀_cc.1 fun h ↦ ?_, lt_of_le_of_ne hu₀_cc.2 fun h ↦ ?_⟩
    · rw [h, hu₀_eq] at hy_oo; exact lt_irrefl _ hy_oo.1
    · rw [← h, hu₀_eq] at hy_oo; exact lt_irrefl _ hy_oo.2
  refine ⟨u₀, hu₀_oo, hu₀_eq, ?_, ?_⟩
  · intro u hu
    by_cases h1 : u ≤ -planarCritU α
    · have hle : planarMobiusRatio α u < -(Real.sin (α / 2) / Real.cos (α / 2)) := by
        rw [← planarMobiusRatio_neg_one]
        exact hL ⟨le_rfl, by linarith [hcrit.2]⟩ ⟨hu.1.le, h1⟩ hu.1
      linarith [(abs_le.mp hy).1]
    · push Not at h1
      rw [← hu₀_eq]
      exact hM ⟨h1.le, hu.2.le.trans hu₀_cc.2⟩ hu₀_cc hu.2
  · intro u hu
    by_cases h1 : planarCritU α ≤ u
    · have hgt : Real.sin (α / 2) / Real.cos (α / 2) < planarMobiusRatio α u := by
        rw [← planarMobiusRatio_one]
        exact hR ⟨h1, hu.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hu.2
      linarith [(abs_le.mp hy).2]
    · push Not at h1
      rw [← hu₀_eq]
      exact hM hu₀_cc ⟨hu₀_cc.1.trans hu.1.le, h1.le⟩ hu.1

/-- Root existence and sign-interval separation in the positive gap
`sin (α/2)/cos (α/2) < y < tan (planarSectorHalfAngle α)`. -/
theorem mobius_acute_roots_pos_gap {α y : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2)
    (hy1 : Real.sin (α / 2) / Real.cos (α / 2) < y)
    (hy2 : y < Real.tan (planarSectorHalfAngle α)) :
    ∃ u₁ ∈ Ioo (-planarCritU α) (planarCritU α), ∃ u₂ ∈ Ioo (planarCritU α) 1,
      planarMobiusRatio α u₁ = y ∧ planarMobiusRatio α u₂ = y ∧
        (∀ u ∈ Ioo (-1 : ℝ) u₁, planarMobiusRatio α u < y) ∧
        (∀ u ∈ Ioo u₁ u₂, y < planarMobiusRatio α u) ∧
        (∀ u ∈ Ioo u₂ 1, planarMobiusRatio α u < y) := by
  obtain ⟨hs, hc⟩ := sin_cos_half_pos_of_acute h0 hα
  obtain ⟨hL, hM, hR⟩ := planarMobiusRatio_monotone_acute h0 hα
  have hcrit := planarCritU_mem_Ioo h0 hα
  have hcont : Continuous (planarMobiusRatio α) := continuous_planarMobiusRatio hs
  have hval := planarMobiusRatio_critU hs hc
  have hvaln := planarMobiusRatio_neg_critU hs hc
  have h1 := planarMobiusRatio_one α
  have hm1 := planarMobiusRatio_neg_one α
  have hy_pos : 0 < y := (div_pos hs hc).trans hy1
  have hiv₁ : Icc (planarMobiusRatio α (-planarCritU α)) (planarMobiusRatio α (planarCritU α)) ⊆
      planarMobiusRatio α '' Icc (-planarCritU α) (planarCritU α) :=
    intermediate_value_Icc (by linarith [hcrit.1]) hcont.continuousOn
  have hy_mem₁ : y ∈ Icc (planarMobiusRatio α (-planarCritU α))
      (planarMobiusRatio α (planarCritU α)) :=
    ⟨by rw [hvaln]; linarith, by rw [hval]; exact hy2.le⟩
  obtain ⟨u₁, hu₁_cc, hu₁_eq⟩ := hiv₁ hy_mem₁
  have hu₁_oo : u₁ ∈ Ioo (-planarCritU α) (planarCritU α) := by
    refine ⟨lt_of_le_of_ne hu₁_cc.1 fun h ↦ ?_, lt_of_le_of_ne hu₁_cc.2 fun h ↦ ?_⟩
    · rw [← h, hvaln] at hu₁_eq; linarith
    · rw [h, hval] at hu₁_eq; linarith
  have hiv₂ : Icc (planarMobiusRatio α 1) (planarMobiusRatio α (planarCritU α)) ⊆
      planarMobiusRatio α '' Icc (planarCritU α) 1 :=
    intermediate_value_Icc' hcrit.2.le hcont.continuousOn
  have hy_mem₂ : y ∈ Icc (planarMobiusRatio α 1) (planarMobiusRatio α (planarCritU α)) :=
    ⟨by rw [h1]; exact hy1.le, by rw [hval]; exact hy2.le⟩
  obtain ⟨u₂, hu₂_cc, hu₂_eq⟩ := hiv₂ hy_mem₂
  have hu₂_oo : u₂ ∈ Ioo (planarCritU α) 1 := by
    refine ⟨lt_of_le_of_ne hu₂_cc.1 fun h ↦ ?_, lt_of_le_of_ne hu₂_cc.2 fun h ↦ ?_⟩
    · rw [← h, hval] at hu₂_eq; linarith
    · rw [h, h1] at hu₂_eq; linarith
  refine ⟨u₁, hu₁_oo, u₂, hu₂_oo, hu₁_eq, hu₂_eq, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hle : u ≤ -planarCritU α
    · have : planarMobiusRatio α u < -(Real.sin (α / 2) / Real.cos (α / 2)) := by
        rw [← hm1]; exact hL ⟨le_rfl, by linarith [hcrit.2]⟩ ⟨hu.1.le, hle⟩ hu.1
      linarith [div_pos hs hc]
    · push Not at hle
      rw [← hu₁_eq]
      exact hM ⟨hle.le, hu.2.le.trans hu₁_cc.2⟩ hu₁_cc hu.2
  · intro u hu
    by_cases hle : u ≤ planarCritU α
    · rw [← hu₁_eq]
      exact hM hu₁_cc ⟨hu₁_cc.1.trans hu.1.le, hle⟩ hu.1
    · push Not at hle
      rw [← hu₂_eq]
      exact hR ⟨hle.le, hu.2.le.trans hu₂_cc.2⟩ hu₂_cc hu.2
  · intro u hu
    rw [← hu₂_eq]
    exact hR hu₂_cc ⟨hu₂_cc.1.trans hu.1.le, hu.2.le⟩ hu.1

/-- Root existence and sign-interval separation in the negative gap
`-tan (planarSectorHalfAngle α) < y < -(sin (α/2)/cos (α/2))`. -/
theorem mobius_acute_roots_neg_gap {α y : ℝ} (h0 : 0 < α) (hα : α < Real.pi / 2)
    (hy1 : y < -(Real.sin (α / 2) / Real.cos (α / 2)))
    (hy2 : -Real.tan (planarSectorHalfAngle α) < y) :
    ∃ u₁ ∈ Ioo (-1 : ℝ) (-planarCritU α), ∃ u₂ ∈ Ioo (-planarCritU α) (planarCritU α),
      planarMobiusRatio α u₁ = y ∧ planarMobiusRatio α u₂ = y ∧
        (∀ u ∈ Ioo (-1 : ℝ) u₁, y < planarMobiusRatio α u) ∧
        (∀ u ∈ Ioo u₁ u₂, planarMobiusRatio α u < y) ∧
        (∀ u ∈ Ioo u₂ 1, y < planarMobiusRatio α u) := by
  obtain ⟨v₁, hv₁, v₂, hv₂, heq1, heq2, hA, hB, hC⟩ :=
    mobius_acute_roots_pos_gap h0 hα (y := -y) (by linarith) (by linarith)
  refine ⟨-v₂, ⟨by linarith [hv₂.2], by linarith [hv₂.1]⟩,
    -v₁, ⟨by linarith [hv₁.2], by linarith [hv₁.1]⟩,
    by rw [planarMobiusRatio_neg, heq2, neg_neg],
    by rw [planarMobiusRatio_neg, heq1, neg_neg], ?_, ?_, ?_⟩
  · intro u hu
    have := hC (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [planarMobiusRatio_neg] at this; linarith
  · intro u hu
    have := hB (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [planarMobiusRatio_neg] at this; linarith
  · intro u hu
    have := hA (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [planarMobiusRatio_neg] at this; linarith

end MobiusRatio

end Papers.arxiv_2502_19381
