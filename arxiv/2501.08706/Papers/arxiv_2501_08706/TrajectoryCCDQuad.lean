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

public import Papers.arxiv_2501_08706.TrajectoryCCD

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Trajectory-Space CCD Witness for Quadratic Cost (Section 6.2)

Provides a concrete `StrictAdmissible` infinite-horizon ODE instance (`coupledQuadCCDParams`,
`x₀ = 2`) for the Section 6.2 quadratic cost `quadCost` where constant controls `(u, v) ∈ [0, 1]²`
generate coupled `IsInfiniteHorizonProcess` trajectories with exact improper integral
`coupledQuadJ (u, v)`, genuinely coupled non-constant contraction best-response maps `T₁` and
`T₂`, and global convergence via `counterTerror_quad_trajectory_ccd_tendsto`.

## Main declarations

- `Papers.arxiv_2501_08706.coupledQuadCCDParams`: `StrictAdmissible` quadratic-cost parameter
  tuple (`c = 1/20`, `α = θ = 0`).
- `Papers.arxiv_2501_08706.coupledQuadJ`: exact closed-form infinite-horizon discounted quadratic
  cost along constant-control trajectories from `x₀ = 2`.
- `Papers.arxiv_2501_08706.coupledQuadTrajectoryCCD_nonVacuity_witness`: full coupled
  infinite-horizon witness establishing admissibility, improper-integral convergence, `T₁ 1 < T₁ 0`,
  `T₂ 0 ≠ T₂ 1`, unique fixed point, and global `counterTerror_quad_trajectory_ccd_tendsto`
  convergence.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

private lemma quadLog_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.log (1 + s) ∧ Real.log (1 + s) ≤ 1 :=
  ⟨Real.log_nonneg (by linarith [hs.1]),
   (Real.log_le_sub_one_of_pos (by linarith [hs.1])).trans (by linarith [hs.2])⟩

private lemma quadLog_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (1 + s)) (Icc a b) :=
    Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
      fun s hs ↦ by simp; linarith [ha, hs.1]
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
    fun s hs ↦ by
      simpa [one_div] using ((hasDerivAt_id' s).const_add 1).log (by linarith [ha, hs.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
  have hc_pos : 1 ≤ 1 + c := by linarith [ha, hc.1]
  have hdiff : Real.log (1 + b) - Real.log (1 + a) = (b - a) / (1 + c) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    linarith [show (b - a) / (1 + c) = (b - a) * (1 / (1 + c)) by ring]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, hdiff]
  exact div_le_self (sub_nonneg.mpr hab) hc_pos

private lemma quadStrictMinOn_Icc_of_deriv {g g' : ℝ → ℝ} {xStar : ℝ}
    (hxStar : xStar ∈ Ioo (0 : ℝ) 1) (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg'_mono : StrictMonoOn g' (Icc 0 1)) (hzero : g' xStar = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hne : x ≠ xStar) : g xStar < g x := by
  have hcont : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → ContinuousOn g (Icc a b) := fun a b ha hb _ s hs ↦
    (hderiv s ⟨ha.trans hs.1, hs.2.trans hb⟩).continuousAt.continuousWithinAt
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (hcont x xStar hx.1 hxStar.2.le hlt.le)
      fun s hs ↦ hderiv s ⟨hx.1.trans hs.1.le, hs.2.le.trans hxStar.2.le⟩
    have hc_lt : g' c < 0 := hzero ▸ hg'_mono ⟨hx.1.trans hc.1.le, hc.2.le.trans hxStar.2.le⟩
      ⟨hxStar.1.le, hxStar.2.le⟩ hc.2
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_lt; linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (hcont xStar x hxStar.1.le hx.2 hgt.le)
      fun s hs ↦ hderiv s ⟨hxStar.1.le.trans hs.1.le, hs.2.le.trans hx.2⟩
    have hc_pos : 0 < g' c := hzero ▸ hg'_mono ⟨hxStar.1.le, hxStar.2.le⟩
      ⟨hxStar.1.le.trans hc.1.le, hc.2.le.trans hx.2⟩ hc.1
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hc_pos; linarith

private lemma mvt_lower_bound {g : ℝ → ℝ} {a b K : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∃ g' : ℝ, HasDerivAt g g' x ∧ K ≤ g')
    (hK : 0 ≤ K) : K * |a - b| ≤ |g a - g b| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  wlog hlt : a < b generalizing a b
  · have hlt' : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    rw [abs_sub_comm a b, abs_sub_comm (g a) (g b)]
    exact this hb ha hne.symm hlt'
  let g' : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then (hderiv x hx).choose else 0
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x ∧ K ≤ g' x := fun x hx ↦ by
    dsimp [g']; rw [dite_eq_left hx]; exact (hderiv x hx).choose_spec
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
    (fun x hx ↦ (hd x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩).1)
  have hc_ge := (hd c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩).2
  rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hc_ge
  have hdiff_nn : 0 ≤ g b - g a := by nlinarith [sub_pos.mpr hlt]
  rw [abs_of_neg (sub_neg.mpr hlt), abs_sub_comm, abs_of_nonneg hdiff_nn, neg_sub]
  exact hc_ge

/-- `StrictAdmissible` parameter tuple with `α = θ = 0` and `c = 1/20`, producing an explicitly
solvable, genuinely coupled two-control infinite-horizon quadratic-cost problem. -/
@[expose] noncomputable def coupledQuadCCDParams : CounterTerrorParams where
  τ := 2; ρ := 1 / 10; k := 1; α := 0; μ := 1; β := 1 / 2; θ := 0; γ := 1; c := 1 / 20; r := 1

private noncomputable def coupledQuadA (u v : ℝ) : ℝ :=
  3 + v / 10 - (1 / 2) * Real.log (1 + u)

/-- Exact infinite-horizon discounted quadratic objective `coupledQuadJ (u, v)` along constant
controls `(u, v) ∈ [0, 1] × [0, 1]` for `coupledQuadCCDParams` starting from `x₀ = 2`. -/
@[expose] noncomputable def coupledQuadJ (z : ℝ × ℝ) : ℝ :=
  let A := 3 + z.2 / 10 - (1 / 2) * Real.log (1 + z.1)
  let φ := 2 + Real.log (1 + z.2)
  let ψ := 3 + 2 * Real.log (1 + z.2)
  z.1 ^ 2 + z.2 ^ 2 + (1 / 20) * ((2 * A ^ 2 + 4 * A) / (φ * ψ) + 4 / ψ)

private noncomputable def coupledQuadG1' (u v : ℝ) : ℝ :=
  let A := coupledQuadA u v
  let φ := 2 + Real.log (1 + v)
  let ψ := 3 + 2 * Real.log (1 + v)
  2 * u - (A + 1) / (10 * (1 + u) * (φ * ψ))

private noncomputable def coupledQuadG2' (u v : ℝ) : ℝ :=
  let A := coupledQuadA u v
  let L := Real.log (1 + v)
  let φ := 2 + L
  let ψ := 3 + 2 * L
  let Q := φ * ψ
  2 * v + (1 / 50) * (A + 1) / Q -
    (1 / 20) * (2 * A ^ 2 + 4 * A) * (7 + 4 * L) / ((1 + v) * Q ^ 2) -
    (2 / 5) / ((1 + v) * ψ ^ 2)

private lemma coupledQuadA_bounds {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    5 / 2 ≤ coupledQuadA u v ∧ coupledQuadA u v ≤ 31 / 10 := by
  have hlu := quadLog_bounds hu
  dsimp [coupledQuadA]
  exact ⟨by linarith [hv.1, hlu.2], by linarith [hv.2, hlu.1]⟩

private lemma coupledQuadG1'_hasDerivAt_J {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ coupledQuadJ (s, v)) (coupledQuadG1' u v) u := by
  have hlv := quadLog_bounds hv
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have hφ : 0 < 2 + Real.log (1 + v) := by linarith [hlv.1]
  have hψ : 0 < 3 + 2 * Real.log (1 + v) := by linarith [hlv.1]
  have hQ : 0 < (2 + Real.log (1 + v)) * (3 + 2 * Real.log (1 + v)) := mul_pos hφ hψ
  have hdA : HasDerivAt (fun s ↦ coupledQuadA s v) (-(1 / 2) * (1 + u)⁻¹) u := by
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + u)⁻¹) u := by
      simpa using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
    exact (((hasDerivAt_const u (3 + v / 10)).sub (hlog.const_mul (1 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdN : HasDerivAt (fun s ↦ 2 * (coupledQuadA s v) ^ 2 + 4 * coupledQuadA s v)
      ((4 * coupledQuadA u v + 4) * (-(1 / 2) * (1 + u)⁻¹)) u := by
    have h1 := ((hdA.pow 2).const_mul 2).add (hdA.const_mul 4)
    refine h1.congr_deriv ?_; ring
  have hd_term := (hdN.div_const ((2 + Real.log (1 + v)) * (3 + 2 * Real.log (1 + v)))).add_const
    (4 / (3 + 2 * Real.log (1 + v))) |>.const_mul (1 / 20 : ℝ)
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + v ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
  have hd := (hd_sq.add hd_term).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp [coupledQuadJ, coupledQuadA])
  refine hd.congr_deriv ?_
  dsimp [coupledQuadG1']
  field_simp [h1u.ne', hQ.ne']; ring

private lemma coupledQuadG1'_deriv_ge {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ g'' : ℝ, HasDerivAt (fun s ↦ coupledQuadG1' s v) g'' u ∧
      (2 : ℝ) ≤ g'') ∧ coupledQuadG1' 0 v < 0 ∧ 0 < coupledQuadG1' 1 v := by
  have hlv := quadLog_bounds hv
  let φ := 2 + Real.log (1 + v); let ψ := 3 + 2 * Real.log (1 + v); let Q := φ * ψ
  have hφ_ge : 2 ≤ φ := by dsimp [φ]; linarith [hlv.1]
  have hψ_ge : 3 ≤ ψ := by dsimp [ψ]; linarith [hlv.1]
  have hQ_ge : 6 ≤ Q := by dsimp [Q]; nlinarith
  have hQ_pos : 0 < Q := by linarith
  refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
  · have h1u : 0 < 1 + u := by linarith [hu.1]
    have hA := coupledQuadA_bounds hu hv
    have hdA : HasDerivAt (fun s ↦ coupledQuadA s v + 1) (-(1 / 2) * (1 + u)⁻¹) u := by
      have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + u)⁻¹) u := by
        simpa using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
      exact ((((hasDerivAt_const u (3 + v / 10)).sub (hlog.const_mul (1 / 2))).add_const
        1).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp [coupledQuadA])).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s ↦ (coupledQuadA s v + 1) / (10 * (1 + s) * Q))
        ((-(1 / 2) * (1 + u)⁻¹ * (10 * (1 + u) * Q) -
          (coupledQuadA u v + 1) * (10 * Q)) / (10 * (1 + u) * Q) ^ 2) u := by
      have hden : HasDerivAt (fun s ↦ 10 * (1 + s) * Q) (10 * Q) u := by
        have h := ((hasDerivAt_id' u).const_add 1).const_mul 10 |>.mul_const Q
        exact h.congr_deriv (by ring)
      exact hdA.div hden (by positivity)
    have h2u : HasDerivAt (fun s ↦ 2 * s) 2 u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul 2
    have hsub := (h2u.sub hd1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [coupledQuadG1', Q, φ, ψ])
    refine ⟨_, hsub, ?_⟩
    have hnum_eq : -(1 / 2) * (1 + u)⁻¹ * (10 * (1 + u) * Q) - (coupledQuadA u v + 1) * (10 * Q) =
        -(10 * Q * (coupledQuadA u v + 3 / 2)) := by
      field_simp [h1u.ne']; ring
    rw [hnum_eq]
    have hneg_le : -(10 * Q * (coupledQuadA u v + 3 / 2)) / (10 * (1 + u) * Q) ^ 2 ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity [hA.1])
    linarith
  · have hA0 := coupledQuadA_bounds (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hv
    have hpos : 0 < (coupledQuadA 0 v + 1) / (10 * (1 + 0) * Q) := by
      have : 0 < coupledQuadA 0 v + 1 := by linarith [hA0.1]
      positivity
    dsimp [coupledQuadG1', Q, φ, ψ] at hpos ⊢; linarith
  · have hA1 := coupledQuadA_bounds (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hv
    have hbound : (coupledQuadA 1 v + 1) / (10 * (1 + 1) * Q) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hA1.2, hQ_ge]
    dsimp [coupledQuadG1', Q, φ, ψ] at hbound ⊢; linarith

private lemma coupledQuadG2'_hasDerivAt_J {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ coupledQuadJ (u, s)) (coupledQuadG2' u v) v := by
  have hlv := quadLog_bounds hv
  have h1v : 0 < 1 + v := by linarith [hv.1]
  have hφ_pos : 0 < 2 + Real.log (1 + v) := by linarith [hlv.1]
  have hψ_pos : 0 < 3 + 2 * Real.log (1 + v) := by linarith [hlv.1]
  have hQ_pos : 0 < (2 + Real.log (1 + v)) * (3 + 2 * Real.log (1 + v)) := mul_pos hφ_pos hψ_pos
  have hdL : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + v)⁻¹) v := by
    simpa using ((hasDerivAt_id' v).const_add 1).log h1v.ne'
  have hdA : HasDerivAt (fun s ↦ coupledQuadA u s) (1 / 10) v := by
    have h := (((hasDerivAt_id' v).div_const 10).const_add 3).sub_const
      ((1 / 2) * Real.log (1 + u))
    exact (h.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [coupledQuadA])).congr_deriv (by norm_num)
  have hdN2 : HasDerivAt (fun s ↦ 2 * (coupledQuadA u s) ^ 2 + 4 * coupledQuadA u s)
      ((2 / 5) * (coupledQuadA u v + 1)) v := by
    have h := ((hdA.pow 2).const_mul 2).add (hdA.const_mul 4)
    exact h.congr_deriv (by ring)
  have hdφ : HasDerivAt (fun s ↦ 2 + Real.log (1 + s)) ((1 + v)⁻¹) v := hdL.const_add 2
  have hdψ : HasDerivAt (fun s ↦ 3 + 2 * Real.log (1 + s)) (2 * (1 + v)⁻¹) v :=
    (hdL.const_mul 2).const_add 3
  have hdQ : HasDerivAt (fun s ↦ (2 + Real.log (1 + s)) * (3 + 2 * Real.log (1 + s)))
      ((7 + 4 * Real.log (1 + v)) * (1 + v)⁻¹) v := by
    refine (hdφ.mul hdψ).congr_deriv ?_; ring
  have hd_frac1 := hdN2.div hdQ hQ_pos.ne'
  have hd_frac2 := (hasDerivAt_const v (4 : ℝ)).div hdψ hψ_pos.ne'
  have hd_term := (hd_frac1.add hd_frac2).const_mul (1 / 20 : ℝ)
  have hd_sq : HasDerivAt (fun s : ℝ ↦ u ^ 2 + s ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add (u ^ 2)
  refine ((hd_sq.add hd_term).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp [coupledQuadJ, coupledQuadA])).congr_deriv ?_
  dsimp [coupledQuadG2']
  field_simp [h1v.ne', hφ_pos.ne', hψ_pos.ne', hQ_pos.ne']; ring

private lemma coupledQuadG2'_deriv_ge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ v ∈ Icc (0 : ℝ) 1, ∃ g'' : ℝ, HasDerivAt (fun s ↦ coupledQuadG2' u s) g'' v ∧
      (3 / 2 : ℝ) ≤ g'') ∧ coupledQuadG2' u 0 < 0 ∧ 0 < coupledQuadG2' u 1 := by
  have hlu := quadLog_bounds hu
  refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
  · have hlv := quadLog_bounds hv
    have hA := coupledQuadA_bounds hu hv
    have h1v : 0 < 1 + v := by linarith [hv.1]
    set L := Real.log (1 + v); set φ := 2 + L; set ψ := 3 + 2 * L; set Q := φ * ψ
    have hφ_ge : 2 ≤ φ := by linarith [hlv.1]
    have hφ_le : φ ≤ 3 := by linarith [hlv.2]
    have hψ_ge : 3 ≤ ψ := by linarith [hlv.1]
    have hψ_le : ψ ≤ 5 := by linarith [hlv.2]
    have hQ_ge : 6 ≤ Q := by dsimp [Q]; nlinarith
    have hQ_le : Q ≤ 15 := by dsimp [Q]; nlinarith
    have hQ_pos : 0 < Q := by linarith
    have hL'_d : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + v)⁻¹) v := by
      simpa using ((hasDerivAt_id' v).const_add 1).log h1v.ne'
    have hA_d : HasDerivAt (fun s ↦ coupledQuadA u s) (1 / 10) v := by
      have h := (((hasDerivAt_id' v).div_const 10).const_add 3).sub_const
        ((1 / 2) * Real.log (1 + u))
      exact (h.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp [coupledQuadA])).congr_deriv (by norm_num)
    have hφ_d : HasDerivAt (fun s ↦ 2 + Real.log (1 + s)) ((1 + v)⁻¹) v := hL'_d.const_add 2
    have hψ_d : HasDerivAt (fun s ↦ 3 + 2 * Real.log (1 + s)) (2 * (1 + v)⁻¹) v :=
      (hL'_d.const_mul 2).const_add 3
    have hQ_d : HasDerivAt (fun s ↦ (2 + Real.log (1 + s)) * (3 + 2 * Real.log (1 + s)))
        ((7 + 4 * L) * (1 + v)⁻¹) v := (hφ_d.mul hψ_d).congr_deriv (by dsimp [L, φ, ψ]; ring)
    have hN2_d : HasDerivAt (fun s ↦ 2 * (coupledQuadA u s) ^ 2 + 4 * coupledQuadA u s)
        ((2 / 5) * (coupledQuadA u v + 1)) v :=
      (((hA_d.pow 2).const_mul 2).add (hA_d.const_mul 4)).congr_deriv (by ring)
    have hd_lin : HasDerivAt (fun s ↦ 2 * s) 2 v := by
      simpa only [mul_one] using (hasDerivAt_id' v).const_mul 2
    have hd_a : HasDerivAt (fun s ↦ (1 / 50) * (coupledQuadA u s + 1) /
        ((2 + Real.log (1 + s)) * (3 + 2 * Real.log (1 + s))))
        (((1 / 50) * (1 / 10) * Q - (1 / 50) * (coupledQuadA u v + 1) * ((7 + 4 * L) * (1 + v)⁻¹)) /
          Q ^ 2) v :=
      (((hA_d.add_const 1).const_mul (1 / 50)).div hQ_d hQ_pos.ne').congr_deriv
        (by dsimp [L, φ, ψ, Q])
    let D₂ : ℝ → ℝ := fun s ↦ (7 + 4 * Real.log (1 + s)) /
      ((1 + s) * ((2 + Real.log (1 + s)) * (3 + 2 * Real.log (1 + s))) ^ 2)
    have hn_d : HasDerivAt (fun s ↦ 7 + 4 * Real.log (1 + s)) (4 * (1 + v)⁻¹) v :=
      (hL'_d.const_mul 4).const_add 7
    have hd_denom : HasDerivAt (fun s ↦ (1 + s) * ((2 + Real.log (1 + s)) *
        (3 + 2 * Real.log (1 + s))) ^ 2) (Q ^ 2 + 2 * Q * (7 + 4 * L)) v := by
      have h1 : HasDerivAt (fun s ↦ 1 + s) 1 v := by simpa using (hasDerivAt_id' v).const_add 1
      refine (h1.mul (hQ_d.pow 2)).congr_deriv ?_
      dsimp [Q, φ, ψ, L]; field_simp [h1v.ne']
    have hd_D2 : HasDerivAt D₂
        ((4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) - (7 + 4 * L) * (Q ^ 2 + 2 * Q * (7 + 4 * L))) /
          ((1 + v) * Q ^ 2) ^ 2) v :=
      (hn_d.div hd_denom (by positivity)).congr_deriv (by dsimp [Q, φ, ψ, L])
    have hd_b : HasDerivAt (fun s ↦ (1 / 20) * (2 * (coupledQuadA u s) ^ 2 + 4 * coupledQuadA u s) *
        D₂ s)
        ((1 / 20) * ((2 / 5) * (coupledQuadA u v + 1)) * D₂ v +
          (1 / 20) * (2 * (coupledQuadA u v) ^ 2 + 4 * coupledQuadA u v) *
            ((4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) -
              (7 + 4 * L) * (Q ^ 2 + 2 * Q * (7 + 4 * L))) / ((1 + v) * Q ^ 2) ^ 2)) v :=
      ((hN2_d.const_mul (1 / 20)).mul hd_D2).congr_deriv (by ring)
    have hd_c_den : HasDerivAt (fun s ↦ (1 + s) * (3 + 2 * Real.log (1 + s)) ^ 2)
        (ψ ^ 2 + 4 * ψ) v := by
      have h1 : HasDerivAt (fun s ↦ 1 + s) 1 v := by simpa using (hasDerivAt_id' v).const_add 1
      refine (h1.mul (hψ_d.pow 2)).congr_deriv ?_
      dsimp [ψ, L]; field_simp [h1v.ne']; ring
    have hd_c := (hasDerivAt_const v (2 / 5 : ℝ)).div hd_c_den (by positivity)
    have hfull : HasDerivAt (fun s ↦ coupledQuadG2' u s) _ v :=
      (((hd_lin.add hd_a).sub hd_b).sub hd_c).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp [coupledQuadG2', D₂]; ring)
    refine ⟨_, hfull, ?_⟩
    have hga_lb : -(1 / 30 : ℝ) ≤ ((1 / 50) * (1 / 10) * Q -
        (1 / 50) * (coupledQuadA u v + 1) * ((7 + 4 * L) * (1 + v)⁻¹)) / Q ^ 2 := by
      have h1 : (coupledQuadA u v + 1) * ((7 + 4 * L) * (1 + v)⁻¹) ≤ 50 := by
        have h74 : 7 + 4 * L ≤ 11 := by linarith [hlv.2]
        have hinv : (1 + v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hv.1])
        have h74i : (7 + 4 * L) * (1 + v)⁻¹ ≤ 11 := by nlinarith
        have hA1 : coupledQuadA u v + 1 ≤ 41 / 10 := by linarith [hA.2]
        nlinarith [hA.1, mul_nonneg (by linarith [hlv.1] : 0 ≤ 7 + 4 * L)
          (inv_nonneg.mpr (by linarith [hv.1] : 0 ≤ 1 + v))]
      have hnum : -1 ≤ (1 / 50) * (1 / 10) * Q -
          (1 / 50) * (coupledQuadA u v + 1) * ((7 + 4 * L) * (1 + v)⁻¹) := by linarith
      have h36 : 36 ≤ Q ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hgb1_lb : (1 / 20) * ((2 / 5) * (coupledQuadA u v + 1)) * D₂ v ≤ 1 / 10 := by
      have hD₂_le : D₂ v ≤ 11 / 36 := by
        dsimp [D₂]
        have h74 : 7 + 4 * L ≤ 11 := by linarith [hlv.2]
        have hden : 36 ≤ (1 + v) * Q ^ 2 := by nlinarith [hv.1, hQ_ge]
        exact div_le_div₀ (by norm_num) h74 (by positivity) hden
      have hN2p : (1 / 20) * ((2 / 5) * (coupledQuadA u v + 1)) ≤ 1 / 10 := by linarith [hA.2]
      have hN2p_nn : 0 ≤ (1 / 20) * ((2 / 5) * (coupledQuadA u v + 1)) := by linarith [hA.1]
      have hD₂_nn : 0 ≤ D₂ v := by dsimp [D₂]; positivity [hlv.1]
      nlinarith
    have hgb2_nonpos : (1 / 20) * (2 * (coupledQuadA u v) ^ 2 + 4 * coupledQuadA u v) *
        ((4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) -
          (7 + 4 * L) * (Q ^ 2 + 2 * Q * (7 + 4 * L))) / ((1 + v) * Q ^ 2) ^ 2) ≤ 0 := by
      have hnum : 4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) -
          (7 + 4 * L) * (Q ^ 2 + 2 * Q * (7 + 4 * L)) ≤ 0 := by
        have hid : 4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) = 4 * Q ^ 2 := by field_simp [h1v.ne']
        rw [hid]
        have h74 : 7 ≤ 7 + 4 * L := by linarith [hlv.1]
        nlinarith [hQ_pos]
      have hdiv : (4 * (1 + v)⁻¹ * ((1 + v) * Q ^ 2) -
          (7 + 4 * L) * (Q ^ 2 + 2 * Q * (7 + 4 * L))) / ((1 + v) * Q ^ 2) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity [hA.1]) hdiv
    have hgc_nonpos : (0 * ((1 + v) * ψ ^ 2) - 2 / 5 * (ψ ^ 2 + 4 * ψ)) /
        ((1 + v) * ψ ^ 2) ^ 2 ≤ 0 := by
      rw [zero_mul, zero_sub, neg_div]
      exact neg_nonpos.mpr (by positivity)
    linarith
  · have hA0 := coupledQuadA_bounds hu (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    have hl0 : Real.log (1 + 0) = 0 := by rw [add_zero, Real.log_one]
    have hlt1 : (1 / 50) * (coupledQuadA u 0 + 1) / ((2 + 0) * (3 + 2 * 0)) ≤ 1 / 50 := by
      linarith [hA0.2]
    have hlt2 : 1 / 5 ≤ (1 / 20) * (2 * (coupledQuadA u 0) ^ 2 + 4 * coupledQuadA u 0) *
        (7 + 4 * 0) / ((1 + 0) * ((2 + 0) * (3 + 2 * 0)) ^ 2) := by
      have : 45 / 2 ≤ 2 * (coupledQuadA u 0) ^ 2 + 4 * coupledQuadA u 0 := by nlinarith [hA0.1]
      linarith
    have hlt3 : 0 ≤ (2 / 5 : ℝ) / ((1 + 0) * (3 + 2 * 0) ^ 2) := by positivity
    dsimp [coupledQuadG2']; rw [hl0]; linarith
  · have hA1 := coupledQuadA_bounds hu (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    have hl2 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
      simpa only [one_add_one_eq_two] using quadLog_bounds (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    let L := Real.log 2; let φ := 2 + L; let ψ := 3 + 2 * L; let Q := φ * ψ
    have hQ_ge : 6 ≤ Q := by dsimp [Q, φ, ψ]; nlinarith [hl2.1]
    have hQ_pos : 0 < Q := by linarith
    have hψ_ge : 3 ≤ ψ := by dsimp [ψ]; linarith [hl2.1]
    have ht1 : 0 ≤ (1 / 50) * (coupledQuadA u 1 + 1) / Q := by positivity [hA1.1]
    have ht2 : (1 / 20) * (2 * (coupledQuadA u 1) ^ 2 + 4 * coupledQuadA u 1) * (7 + 4 * L) /
        (2 * Q ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hN2 : 2 * (coupledQuadA u 1) ^ 2 + 4 * coupledQuadA u 1 ≤ 32 := by
        nlinarith [hA1.1, hA1.2]
      have h74 : 7 + 4 * L ≤ 11 := by linarith [hl2.2]
      have hQ2 : 36 ≤ Q ^ 2 := by nlinarith
      nlinarith
    have ht3 : (2 / 5 : ℝ) / (2 * ψ ^ 2) ≤ 1 / 45 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hψ_ge]
    dsimp [coupledQuadG2']
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    change 0 < 2 * 1 + (1 / 50) * (coupledQuadA u 1 + 1) / Q -
      (1 / 20) * (2 * (coupledQuadA u 1) ^ 2 + 4 * coupledQuadA u 1) * (7 + 4 * L) /
        (2 * Q ^ 2) -
      (2 / 5) / (2 * ψ ^ 2)
    linarith

private lemma coupledQuadG1'_lt_at_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    coupledQuadG1' u 0 < coupledQuadG1' u 1 := by
  have hA0 := coupledQuadA_bounds hu (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have hA1 := coupledQuadA_bounds hu (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hhalf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hhalf
    linarith
  have hl0 : Real.log (1 + 0) = 0 := by rw [add_zero, Real.log_one]
  have hQ1 : 10 ≤ (2 + Real.log 2) * (3 + 2 * Real.log 2) := by nlinarith
  have hfrac0 : 7 / 12 ≤ (coupledQuadA u 0 + 1) / ((2 + 0) * (3 + 2 * 0)) := by linarith [hA0.1]
  have hfrac1 : (coupledQuadA u 1 + 1) / ((2 + Real.log 2) * (3 + 2 * Real.log 2)) ≤ 41 / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith [hA1.2, hQ1]
  have hlt_frac : (coupledQuadA u 1 + 1) / ((2 + Real.log 2) * (3 + 2 * Real.log 2)) <
      (coupledQuadA u 0 + 1) / ((2 + 0) * (3 + 2 * 0)) := by linarith
  have hpos_den : 0 < 10 * (1 + u) := by linarith [hu.1]
  dsimp [coupledQuadG1']
  rw [hl0, show (1 + 1 : ℝ) = 2 by norm_num]
  have hdiv_rew : ∀ a b c : ℝ, a / (b * c) = (a / c) / b := fun a b c ↦ by
    rcases eq_or_ne b 0 with rfl | hb; · simp
    rcases eq_or_ne c 0 with rfl | hc; · simp
    field_simp
  rw [hdiv_rew (coupledQuadA u 0 + 1), hdiv_rew (coupledQuadA u 1 + 1)]
  linarith [div_lt_div_of_pos_right hlt_frac hpos_den]

private lemma coupledQuadG2'_ne_of_common_root {v₀ : ℝ} (hv0 : v₀ ∈ Ioo (0 : ℝ) 1)
    (hz0 : coupledQuadG2' 0 v₀ = 0) (hz1 : coupledQuadG2' 1 v₀ = 0) : False := by
  have hv0_icc : v₀ ∈ Icc (0 : ℝ) 1 := ⟨hv0.1.le, hv0.2.le⟩
  have hlv := quadLog_bounds hv0_icc
  have hA0 := coupledQuadA_bounds (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hv0_icc
  have hA1 := coupledQuadA_bounds (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hv0_icc
  set L := Real.log (1 + v₀); set Q := (2 + L) * (3 + 2 * L)
  set D := (7 + 4 * L) / ((1 + v₀) * Q ^ 2)
  have hQ : 6 ≤ Q ∧ Q ≤ 15 := ⟨by dsimp [Q]; nlinarith [hlv.1], by dsimp [Q]; nlinarith [hlv.2]⟩
  have hD : 7 / 450 ≤ D := by
    dsimp [D]
    have h1v0 : 0 < 1 + v₀ := by linarith [hv0.1]
    have hQ_pos : 0 < Q := by linarith [hQ.1]
    have hden : (1 + v₀) * Q ^ 2 ≤ 450 := by nlinarith [hv0.2]
    exact div_le_div₀ (by linarith [hlv.1]) (by linarith [hlv.1]) (by positivity) hden
  have hprod_eq : (coupledQuadA 0 v₀ - coupledQuadA 1 v₀) *
      ((1 / 50 : ℝ) / Q - (1 / 20) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) * D) =
      0 := by
    have hdiff : coupledQuadG2' 0 v₀ - coupledQuadG2' 1 v₀ =
        (coupledQuadA 0 v₀ - coupledQuadA 1 v₀) *
          ((1 / 50) / Q - (1 / 20) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) * D) := by
      dsimp [coupledQuadG2', L, Q, D]; ring
    linarith
  have hAd_pos : 0 < coupledQuadA 0 v₀ - coupledQuadA 1 v₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [coupledQuadA]; rw [add_zero, Real.log_one, show (1 + 1 : ℝ) = 2 by norm_num]; linarith
  have hfac_neg : (1 / 50 : ℝ) / Q -
      (1 / 20) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) * D < 0 := by
    have h1 : (1 / 50 : ℝ) / Q ≤ 1 / 300 := by
      rw [div_le_iff₀ (by linarith [hQ.1])]; linarith [hQ.1]
    have h2 : 49 / 4500 ≤
        (1 / 20 : ℝ) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) * D := by
      have ha14 : (7 / 10 : ℝ) ≤
          (1 / 20 : ℝ) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) := by
        linarith [hA0.1, hA1.1]
      calc (49 / 4500 : ℝ) = (7 / 10) * (7 / 450) := by norm_num
        _ ≤ (1 / 20 : ℝ) * (2 * (coupledQuadA 0 v₀ + coupledQuadA 1 v₀) + 4) * D :=
            mul_le_mul ha14 hD (by norm_num) (by positivity [hA0.1, hA1.1])
    linarith
  exact absurd hprod_eq (mul_ne_zero hAd_pos.ne' hfac_neg.ne)

/-- **Concrete coupled non-separable infinite-horizon trajectory CCD witness for `quadCost`.**
On `coupledQuadCCDParams` (`StrictAdmissible`), constant control trajectories `u(·) ≡ u ∈ [0, 1]`,
`v(·) ≡ v ∈ [0, 1]` with `x₀ = 2` generate coupled `IsInfiniteHorizonProcess` trajectories
`state (u, v)` solving `vecFlow coupledQuadCCDParams`, improper `quadCost` integral
`coupledQuadJ (u, v)`, and genuinely coupled, non-constant Lipschitz contraction best-response maps
`T₁`, `T₂` satisfying `counterTerror_quad_trajectory_ccd_tendsto`. -/
theorem coupledQuadTrajectoryCCD_nonVacuity_witness :
    let p := coupledQuadCCDParams
    let K₁ : Set ℝ := Icc 0 1
    let K₂ : Set ℝ := Icc 0 1
    let eval₁ : ℝ → ℝ → ℝ := fun u _ ↦ u
    let eval₂ : ℝ → ℝ → ℝ := fun v _ ↦ v
    let A : ℝ → ℝ → ℝ := fun u v ↦ 3 + v / 10 - (1 / 2) * Real.log (1 + u)
    let B : ℝ → ℝ := fun v ↦ 1 + Real.log (1 + v)
    let state : ℝ × ℝ → ℝ → ℝ := fun z t ↦
      A z.1 z.2 / B z.2 + (2 - A z.1 z.2 / B z.2) * Real.exp (-B z.2 * t)
    p.StrictAdmissible ∧
      (∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet
        0 2 (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t))) ∧
      (∀ z ∈ K₁ ×ˢ K₂, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (state z t)
        (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 (coupledQuadJ z))) ∧
      ∃ T₁ T₂ : ℝ → ℝ, ∃ zStar ∈ K₁ ×ˢ K₂,
        MapsTo T₁ K₂ K₁ ∧ MapsTo T₂ K₁ K₂ ∧ ContinuousOn T₁ K₂ ∧ ContinuousOn T₂ K₁ ∧
        T₁ 1 < T₁ 0 ∧ T₂ 0 ≠ T₂ 1 ∧
        (∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → coupledQuadJ (T₁ v, v) < coupledQuadJ (u, v)) ∧
        (∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → coupledQuadJ (u, T₂ u) < coupledQuadJ (u, v)) ∧
        (∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) ∧
        (∀ z₀ ∈ K₁ ×ˢ K₂, Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar)) := by
  dsimp only
  let p := coupledQuadCCDParams; let K₁ : Set ℝ := Icc 0 1; let K₂ : Set ℝ := Icc 0 1
  let eval₁ : ℝ → ℝ → ℝ := fun u _ ↦ u; let eval₂ : ℝ → ℝ → ℝ := fun v _ ↦ v
  let B : ℝ → ℝ := fun v ↦ 1 + Real.log (1 + v)
  let state : ℝ × ℝ → ℝ → ℝ := fun z t ↦
    coupledQuadA z.1 z.2 / B z.2 + (2 - coupledQuadA z.1 z.2 / B z.2) * Real.exp (-B z.2 * t)
  have hp : p.StrictAdmissible := by
    simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
      p, coupledQuadCCDParams]; norm_num
  have hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p)
      controlSet 0 2 (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)) := by
    intro z hz
    have hA := coupledQuadA_bounds hz.1 hz.2; have hlv := quadLog_bounds hz.2
    have hB_ge : 1 ≤ B z.2 := by dsimp [B]; linarith [hlv.1]
    have hB_pos : 0 < B z.2 := by linarith
    have hAB_pos : 0 < coupledQuadA z.1 z.2 / B z.2 := div_pos (by linarith [hA.1]) hB_pos
    have hstate_pos : ∀ t ≥ 0, 0 < state z t := fun t ht ↦ by
      have hE_le : Real.exp (-B z.2 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB_pos.le) ht)
      have hid : state z t = (1 - Real.exp (-B z.2 * t)) * (coupledQuadA z.1 z.2 / B z.2) +
          Real.exp (-B z.2 * t) * 2 := by dsimp [state]; ring
      rw [hid]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hE_le) hAB_pos.le)
        (mul_pos (Real.exp_pos _) zero_lt_two)
    have hderiv : ∀ t ≥ 0, HasDerivAt (state z) (vecFlow p t (state z t) (z.1, z.2)) t :=
        fun t ht ↦ by
      have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-B z.2 * s))
          (-B z.2 * Real.exp (-B z.2 * t)) t := by
        simpa [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-B z.2)).exp
      have hs_d := (hE_d.const_mul (2 - coupledQuadA z.1 z.2 / B z.2)).const_add
        (coupledQuadA z.1 z.2 / B z.2)
      have hrp : (state z t) ^ (0 : ℝ) = 1 := Real.rpow_zero (state z t)
      have hflow : vecFlow p t (state z t) (z.1, z.2) =
          -B z.2 * (2 - coupledQuadA z.1 z.2 / B z.2) * Real.exp (-B z.2 * t) := by
        rw [vecFlow_apply, flow_apply]
        simp only [p, coupledQuadCCDParams, hrp, mul_one, one_mul]
        have h1 : coupledQuadA z.1 z.2 - B z.2 * state z t =
            -B z.2 * (2 - coupledQuadA z.1 z.2 / B z.2) * Real.exp (-B z.2 * t) := by
          dsimp [state]; field_simp [hB_pos.ne']; ring
        dsimp [coupledQuadA, B] at h1 ⊢; linarith
      exact hs_d.congr_deriv (by rw [hflow]; ring)
    rw [Dynamics.isInfiniteHorizonProcess_iff]
    intro T hT
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨by dsimp [state]; simp, ?_, fun t _ ↦ ⟨hz.1.1, hz.2.1⟩, ?_, ?_, ∅,
      fun t ht ↦ hderiv t ht.1.1.le⟩
    · refine ContinuousOn.congr (f := fun t ↦ coupledQuadA z.1 z.2 / B z.2 +
        (2 - coupledQuadA z.1 z.2 / B z.2) * Real.exp (-B z.2 * t)) (by fun_prop) fun _ _ ↦ rfl
    · have hcont : ContinuousOn (fun t ↦ vecFlow p t (state z t) (eval₁ z.1 t, eval₂ z.2 t))
          (Icc 0 T) := by
        refine ContinuousOn.congr (f := fun t ↦ coupledQuadA z.1 z.2 - B z.2 * state z t)
          (by fun_prop) fun t _ ↦ ?_
        rw [vecFlow_apply, flow_apply]
        simp only [p, coupledQuadCCDParams, Real.rpow_zero, mul_one, one_mul, eval₁, eval₂]
        dsimp [coupledQuadA, B]; ring
      exact hcont.intervalIntegrable_of_Icc hT
    · have hcont : ContinuousOn (fun t ↦ quadCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t))
          (Icc 0 T) := by
        refine ContinuousOn.congr (f := fun t ↦ ((1 / 20 : ℝ) * (state z t) ^ 2 + z.1 ^ 2 +
            z.2 ^ 2) * Real.exp (-1 * t)) (by fun_prop) fun _ _ ↦ by
          simp [quadCost_apply, p, coupledQuadCCDParams, eval₁, eval₂]
      exact hcont.intervalIntegrable_of_Icc hT
  have hJ : ∀ z ∈ K₁ ×ˢ K₂, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (state z t)
      (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 (coupledQuadJ z)) := by
    intro z hz
    have hlv := quadLog_bounds hz.2
    have hB_ge : 1 ≤ B z.2 := by dsimp [B]; linarith [hlv.1]
    have hB1_pos : 0 < B z.2 + 1 := by linarith
    have h2B1_pos : 0 < 2 * B z.2 + 1 := by linarith
    have hB_ne : B z.2 ≠ 0 := by linarith
    let M : ℝ := coupledQuadA z.1 z.2 / B z.2
    let D : ℝ := 2 - M
    let C₀ : ℝ := (1 / 20 : ℝ) * M ^ 2 + z.1 ^ 2 + z.2 ^ 2
    let C₁ : ℝ := (1 / 10 : ℝ) * M * D
    let C₂ : ℝ := (1 / 20 : ℝ) * D ^ 2
    let F_int : ℝ → ℝ := fun t ↦
      -C₀ * Real.exp (-t) - C₁ / (B z.2 + 1) * Real.exp (-(B z.2 + 1) * t) -
        C₂ / (2 * B z.2 + 1) * Real.exp (-(2 * B z.2 + 1) * t)
    have hint_eq : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, quadCost p t (state z t)
        (eval₁ z.1 t, eval₂ z.2 t)) = F_int T - F_int 0 := fun T ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F_int) (fun t _ ↦ ?_)
        (Continuous.intervalIntegrable (by
          refine Continuous.congr (f := fun t ↦ ((1 / 20 : ℝ) * (state z t) ^ 2 + z.1 ^ 2 +
            z.2 ^ 2) * Real.exp (-t)) (by fun_prop) fun s ↦ by
            simp [quadCost_apply, p, coupledQuadCCDParams, eval₁, eval₂]) 0 T)
      have hd0 : HasDerivAt (fun s ↦ -C₀ * Real.exp (-s)) (C₀ * Real.exp (-t)) t := by
        simpa [neg_neg] using (((hasDerivAt_neg' t).exp).const_mul (-C₀)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s ↦ C₁ / (B z.2 + 1) * Real.exp (-(B z.2 + 1) * s))
          (-C₁ * Real.exp (-(B z.2 + 1) * t)) t := by
        have hl : HasDerivAt (fun s ↦ -(B z.2 + 1) * s) (-(B z.2 + 1)) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(B z.2 + 1))
        refine ((hl.exp).const_mul (C₁ / (B z.2 + 1))).congr_deriv ?_
        field_simp [hB1_pos.ne']
      have hd2 : HasDerivAt (fun s ↦ C₂ / (2 * B z.2 + 1) * Real.exp (-(2 * B z.2 + 1) * s))
          (-C₂ * Real.exp (-(2 * B z.2 + 1) * t)) t := by
        have hl : HasDerivAt (fun s ↦ -(2 * B z.2 + 1) * s) (-(2 * B z.2 + 1)) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(2 * B z.2 + 1))
        refine ((hl.exp).const_mul (C₂ / (2 * B z.2 + 1))).congr_deriv ?_
        field_simp [h2B1_pos.ne']
      refine ((hd0.sub hd1).sub hd2).congr_deriv ?_
      rw [quadCost_apply]; simp only [p, coupledQuadCCDParams, neg_one_mul, eval₁, eval₂]
      have hst : state z t = M + D * Real.exp (-B z.2 * t) := by dsimp [state, M, D]
      have he1 : Real.exp (-(B z.2 + 1) * t) = Real.exp (-B z.2 * t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(2 * B z.2 + 1) * t) =
          (Real.exp (-B z.2 * t)) ^ 2 * Real.exp (-t) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hst, he1, he2]; dsimp [C₀, C₁, C₂]; ring
    have hlim_F : Tendsto (fun T ↦ F_int T - F_int 0) atTop (𝓝 (-F_int 0)) := by
      have he0 : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have he1 : Tendsto (fun T : ℝ ↦ Real.exp (-(B z.2 + 1) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have he2 : Tendsto (fun T : ℝ ↦ Real.exp (-(2 * B z.2 + 1) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have hlim' := (((tendsto_const_nhds (x := -C₀)).mul he0).sub
        ((tendsto_const_nhds (x := C₁ / (B z.2 + 1))).mul he1)).sub
        ((tendsto_const_nhds (x := C₂ / (2 * B z.2 + 1))).mul he2) |>.sub_const (F_int 0)
      simpa only [mul_zero, sub_zero, zero_sub] using hlim'
    have hJ_eq : -F_int 0 = coupledQuadJ z := by
      have hB_eq : B z.2 = 1 + Real.log (1 + z.2) := rfl
      have hB1 : B z.2 + 1 = 2 + Real.log (1 + z.2) := by rw [hB_eq]; ring
      have hB2 : 2 * B z.2 + 1 = 3 + 2 * Real.log (1 + z.2) := by rw [hB_eq]; ring
      have hB0_ne : 1 + Real.log (1 + z.2) ≠ 0 := by linarith [hlv.1]
      have hφ_ne : 2 + Real.log (1 + z.2) ≠ 0 := by linarith [hlv.1]
      have hψ_ne : 3 + 2 * Real.log (1 + z.2) ≠ 0 := by linarith [hlv.1]
      dsimp [F_int, C₀, C₁, C₂, M, D, coupledQuadJ, coupledQuadA]
      rw [hB1, hB2, hB_eq]
      simp only [neg_zero, mul_zero, Real.exp_zero, mul_one]
      field_simp [hB0_ne, hφ_ne, hψ_ne]; ring
    simp_rw [hint_eq]; rwa [hJ_eq] at hlim_F
  have hJ_cont : ContinuousOn coupledQuadJ (K₁ ×ˢ K₂) := by
    have hlog1 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.1)) (K₁ ×ˢ K₂) :=
      (Real.continuousOn_log.comp (continuous_const.add continuous_fst).continuousOn)
        fun z hz ↦ by simp; linarith [hz.1.1]
    have hlog2 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.2)) (K₁ ×ˢ K₂) :=
      (Real.continuousOn_log.comp (continuous_const.add continuous_snd).continuousOn)
        fun z hz ↦ by simp; linarith [hz.2.1]
    have hA_cont : ContinuousOn (fun z : ℝ × ℝ ↦ coupledQuadA z.1 z.2) (K₁ ×ˢ K₂) :=
      ((continuousOn_const.add (continuousOn_snd.div_const 10)).sub
        (continuousOn_const.mul hlog1)).congr fun _ _ ↦ rfl
    have hφ_cont : ContinuousOn (fun z : ℝ × ℝ ↦ 2 + Real.log (1 + z.2)) (K₁ ×ˢ K₂) :=
      continuousOn_const.add hlog2
    have hψ_cont : ContinuousOn (fun z : ℝ × ℝ ↦ 3 + 2 * Real.log (1 + z.2)) (K₁ ×ˢ K₂) :=
      continuousOn_const.add (continuousOn_const.mul hlog2)
    have hnum_cont : ContinuousOn (fun z : ℝ × ℝ ↦
        2 * (coupledQuadA z.1 z.2) ^ 2 + 4 * coupledQuadA z.1 z.2) (K₁ ×ˢ K₂) :=
      (continuousOn_const.mul (hA_cont.pow 2)).add (continuousOn_const.mul hA_cont)
    have hdiv1 := hnum_cont.div (hφ_cont.mul hψ_cont) fun z hz ↦ by
      have hlz := quadLog_bounds hz.2
      exact mul_ne_zero (by linarith [hlz.1]) (by linarith [hlz.1])
    have hdiv2 := (continuousOn_const (c := (4 : ℝ))).div hψ_cont fun z hz ↦ by
      have hlz := quadLog_bounds hz.2; linarith [hlz.1]
    exact ((continuousOn_fst.pow 2 |>.add (continuousOn_snd.pow 2)).add
      (continuousOn_const.mul (hdiv1.add hdiv2))).congr fun _ _ ↦ rfl
  have hex_T₁ : ∀ v ∈ K₂, ∃ u ∈ Ioo (0 : ℝ) 1, coupledQuadG1' u v = 0 := fun v hv ↦ by
    obtain ⟨hd, h0, h1⟩ := coupledQuadG1'_deriv_ge hv
    have hcont : ContinuousOn (fun u ↦ coupledQuadG1' u v) (Icc 0 1) := fun u hu ↦
      (hd u hu).choose_spec.1.continuousAt.continuousWithinAt
    exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  let T₁ : ℝ → ℝ := fun v ↦
    @dite _ (v ∈ K₂) (Classical.propDecidable _) (fun hv ↦ Classical.choose (hex_T₁ v hv))
      (fun _ ↦ 0)
  have hT₁_spec : ∀ v ∈ K₂, T₁ v ∈ Ioo (0 : ℝ) 1 ∧ coupledQuadG1' (T₁ v) v = 0 := fun v hv ↦ by
    have : T₁ v = Classical.choose (hex_T₁ v hv) := by dsimp [T₁]; exact dite_eq_left hv
    rw [this]; exact Classical.choose_spec (hex_T₁ v hv)
  have hT₁_lip : ∀ v₁ ∈ K₂, ∀ v₂ ∈ K₂, |T₁ v₁ - T₁ v₂| ≤ (1 / 15 : ℝ) * |v₁ - v₂| := by
    intro v₁ hv₁ v₂ hv₂
    obtain ⟨hu₁, hz₁⟩ := hT₁_spec v₁ hv₁
    obtain ⟨hu₂, hz₂⟩ := hT₁_spec v₂ hv₂
    obtain ⟨hd₁, _, _⟩ := coupledQuadG1'_deriv_ge hv₁
    have hlower : (2 : ℝ) * |T₁ v₁ - T₁ v₂| ≤
        |coupledQuadG1' (T₁ v₁) v₁ - coupledQuadG1' (T₁ v₂) v₁| :=
      mvt_lower_bound ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩ hd₁ (by norm_num)
    have hdiff_v : |coupledQuadG1' (T₁ v₂) v₁ - coupledQuadG1' (T₁ v₂) v₂| ≤
        (2 / 15 : ℝ) * |v₁ - v₂| := by
      have hlv₁ := quadLog_bounds hv₁; have hlv₂ := quadLog_bounds hv₂
      have hA₂ := coupledQuadA_bounds ⟨hu₂.1.le, hu₂.2.le⟩ hv₂
      set L₁ := Real.log (1 + v₁); set L₂ := Real.log (1 + v₂)
      set Q₁ := (2 + L₁) * (3 + 2 * L₁); set Q₂ := (2 + L₂) * (3 + 2 * L₂)
      have hQ₁ : 6 ≤ Q₁ := by dsimp [Q₁]; nlinarith [hlv₁.1]
      have hQ₂ : 6 ≤ Q₂ ∧ Q₂ ≤ 15 := ⟨by dsimp [Q₂]; nlinarith [hlv₂.1],
        by dsimp [Q₂]; nlinarith [hlv₂.2]⟩
      have hQ₁_pos : 0 < Q₁ := by linarith
      have hQ₂_pos : 0 < Q₂ := by linarith [hQ₂.1]
      have hden_pos : 0 < 10 * (1 + T₁ v₂) * (Q₁ * Q₂) := by
        have : 0 < 1 + T₁ v₂ := by linarith [hu₂.1]
        positivity
      have heq : coupledQuadG1' (T₁ v₂) v₁ - coupledQuadG1' (T₁ v₂) v₂ =
          -((v₁ - v₂) / 10 * Q₂ + (coupledQuadA (T₁ v₂) v₂ + 1) * (Q₂ - Q₁)) /
            (10 * (1 + T₁ v₂) * (Q₁ * Q₂)) := by
        dsimp [coupledQuadG1']
        have hAd : coupledQuadA (T₁ v₂) v₁ = coupledQuadA (T₁ v₂) v₂ + (v₁ - v₂) / 10 := by
          dsimp [coupledQuadA]; ring
        have h1u_ne : 1 + T₁ v₂ ≠ 0 := by linarith [hu₂.1]
        change 2 * T₁ v₂ - (coupledQuadA (T₁ v₂) v₁ + 1) / (10 * (1 + T₁ v₂) * Q₁) -
            (2 * T₁ v₂ - (coupledQuadA (T₁ v₂) v₂ + 1) / (10 * (1 + T₁ v₂) * Q₂)) = _
        rw [hAd]
        field_simp [hQ₁_pos.ne', hQ₂_pos.ne', h1u_ne]
        ring
      have hQ_diff : Q₂ - Q₁ = (L₂ - L₁) * (7 + 2 * (L₁ + L₂)) := by dsimp [Q₁, Q₂]; ring
      have hL_lip : |L₂ - L₁| ≤ |v₁ - v₂| := by
        rw [abs_sub_comm v₁ v₂]; exact quadLog_lipschitz hv₂.1 hv₁.1
      have hQ_abs : |Q₂ - Q₁| ≤ 11 * |v₁ - v₂| := by
        rw [hQ_diff, abs_mul,
          abs_of_nonneg (show 0 ≤ 7 + 2 * (L₁ + L₂) by linarith [hlv₁.1, hlv₂.1])]
        have h72 : 7 + 2 * (L₁ + L₂) ≤ 11 := by linarith [hlv₁.2, hlv₂.2]
        nlinarith [abs_nonneg (L₂ - L₁)]
      have hA_abs : |coupledQuadA (T₁ v₂) v₂ + 1| ≤ 41 / 10 :=
        abs_le.mpr ⟨by linarith [hA₂.1], by linarith [hA₂.2]⟩
      have hnum_le : |(v₁ - v₂) / 10 * Q₂ + (coupledQuadA (T₁ v₂) v₂ + 1) * (Q₂ - Q₁)| ≤
          48 * |v₁ - v₂| := by
        calc |(v₁ - v₂) / 10 * Q₂ + (coupledQuadA (T₁ v₂) v₂ + 1) * (Q₂ - Q₁)|
            ≤ |(v₁ - v₂) / 10 * Q₂| + |(coupledQuadA (T₁ v₂) v₂ + 1) * (Q₂ - Q₁)| := abs_add_le _ _
          _ = |v₁ - v₂| / 10 * Q₂ + |coupledQuadA (T₁ v₂) v₂ + 1| * |Q₂ - Q₁| := by
              rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10),
                abs_of_pos hQ₂_pos, abs_mul]
          _ ≤ |v₁ - v₂| / 10 * 15 + (41 / 10) * (11 * |v₁ - v₂|) := by
              have h1 : |v₁ - v₂| / 10 * Q₂ ≤ |v₁ - v₂| / 10 * 15 :=
                mul_le_mul_of_nonneg_left hQ₂.2 (by positivity)
              have h2 : |coupledQuadA (T₁ v₂) v₂ + 1| * |Q₂ - Q₁| ≤ (41 / 10) * (11 * |v₁ - v₂|) :=
                mul_le_mul hA_abs hQ_abs (abs_nonneg _) (by norm_num)
              linarith
          _ ≤ 48 * |v₁ - v₂| := by linarith [abs_nonneg (v₁ - v₂)]
      rw [heq, abs_div, abs_neg, abs_of_pos hden_pos]
      have hden_ge : 360 ≤ 10 * (1 + T₁ v₂) * (Q₁ * Q₂) := by
        have h1 : 1 ≤ 1 + T₁ v₂ := by linarith [hu₂.1]
        have hQQ : 36 ≤ Q₁ * Q₂ := by nlinarith
        nlinarith
      calc |(v₁ - v₂) / 10 * Q₂ + (coupledQuadA (T₁ v₂) v₂ + 1) * (Q₂ - Q₁)| /
            (10 * (1 + T₁ v₂) * (Q₁ * Q₂))
          ≤ 48 * |v₁ - v₂| / 360 := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
        _ = (2 / 15 : ℝ) * |v₁ - v₂| := by ring
    rw [hz₁, zero_sub, abs_neg] at hlower
    rw [hz₂, sub_zero] at hdiff_v
    linarith [abs_nonneg (v₁ - v₂)]
  have hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → coupledQuadJ (T₁ v, v) < coupledQuadJ (u, v) := by
    intro v hv u hu hne
    obtain ⟨hd, _, _⟩ := coupledQuadG1'_deriv_ge hv
    have hmono : StrictMonoOn (fun s ↦ coupledQuadG1' s v) K₁ :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s hs ↦ (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
        fun s hs ↦ by
          have hs_mem := interior_subset hs
          linarith [(hd s hs_mem).choose_spec.2, (hd s hs_mem).choose_spec.1.deriv]
    exact quadStrictMinOn_Icc_of_deriv (hT₁_spec v hv).1
      (fun s hs ↦ coupledQuadG1'_hasDerivAt_J hs hv) hmono (hT₁_spec v hv).2 hu hne
  have hex_T₂ : ∀ u ∈ K₁, ∃ v ∈ Ioo (0 : ℝ) 1, coupledQuadG2' u v = 0 := fun u hu ↦ by
    obtain ⟨hd, h0, h1⟩ := coupledQuadG2'_deriv_ge hu
    have hcont : ContinuousOn (coupledQuadG2' u) (Icc 0 1) := fun v hv ↦
      (hd v hv).choose_spec.1.continuousAt.continuousWithinAt
    exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  let T₂ : ℝ → ℝ := fun u ↦
    @dite _ (u ∈ K₁) (Classical.propDecidable _) (fun hu ↦ Classical.choose (hex_T₂ u hu))
      (fun _ ↦ 0)
  have hT₂_spec : ∀ u ∈ K₁, T₂ u ∈ Ioo (0 : ℝ) 1 ∧ coupledQuadG2' u (T₂ u) = 0 := fun u hu ↦ by
    have : T₂ u = Classical.choose (hex_T₂ u hu) := by dsimp [T₂]; exact dite_eq_left hu
    rw [this]; exact Classical.choose_spec (hex_T₂ u hu)
  have hT₂_lip : ∀ u₁ ∈ K₁, ∀ u₂ ∈ K₁, |T₂ u₁ - T₂ u₂| ≤ (1 / 10 : ℝ) * |u₁ - u₂| := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hv₁, hz₁⟩ := hT₂_spec u₁ hu₁
    obtain ⟨hv₂, hz₂⟩ := hT₂_spec u₂ hu₂
    obtain ⟨hd₁, _, _⟩ := coupledQuadG2'_deriv_ge hu₁
    have hlower : (3 / 2 : ℝ) * |T₂ u₁ - T₂ u₂| ≤
        |coupledQuadG2' u₁ (T₂ u₁) - coupledQuadG2' u₁ (T₂ u₂)| :=
      mvt_lower_bound ⟨hv₁.1.le, hv₁.2.le⟩ ⟨hv₂.1.le, hv₂.2.le⟩ hd₁ (by norm_num)
    have hdiff_u : |coupledQuadG2' u₁ (T₂ u₂) - coupledQuadG2' u₂ (T₂ u₂)| ≤
        (3 / 20 : ℝ) * |u₁ - u₂| := by
      have hv₂_icc : T₂ u₂ ∈ K₂ := ⟨hv₂.1.le, hv₂.2.le⟩
      have hlv₂ := quadLog_bounds hv₂_icc
      have hA₁ := coupledQuadA_bounds hu₁ hv₂_icc
      have hA₂ := coupledQuadA_bounds hu₂ hv₂_icc
      set L := Real.log (1 + T₂ u₂)
      set Q := (2 + L) * (3 + 2 * L)
      have hQ_ge : 6 ≤ Q := by dsimp [Q]; nlinarith [hlv₂.1]
      have h1v_ge : 1 ≤ 1 + T₂ u₂ := by linarith [hv₂.1]
      set a₁ := coupledQuadA u₁ (T₂ u₂); set a₂ := coupledQuadA u₂ (T₂ u₂)
      set D := (7 + 4 * L) / ((1 + T₂ u₂) * Q ^ 2)
      have heq : coupledQuadG2' u₁ (T₂ u₂) - coupledQuadG2' u₂ (T₂ u₂) =
          (a₁ - a₂) * ((1 / 50) / Q - (1 / 20) * (2 * (a₁ + a₂) + 4) * D) := by
        dsimp [coupledQuadG2']; ring
      have ha_lip : |a₁ - a₂| ≤ (1 / 2 : ℝ) * |u₁ - u₂| := by
        have h : a₁ - a₂ = -(1 / 2) * (Real.log (1 + u₁) - Real.log (1 + u₂)) := by
          dsimp [a₁, a₂, coupledQuadA]; ring
        rw [h, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (quadLog_lipschitz hu₁.1 hu₂.1) (by norm_num)
      have hD_nn : 0 ≤ D := by dsimp [D]; positivity [hlv₂.1]
      have hD_le : D ≤ 11 / 36 := by
        dsimp [D]; exact div_le_div₀ (by norm_num) (by linarith [hlv₂.2]) (by positivity)
          (by nlinarith)
      have hfac : |(1 / 50 : ℝ) / Q - (1 / 20) * (2 * (a₁ + a₂) + 4) * D| ≤ 3 / 10 := by
        have h1 : 0 ≤ (1 / 50 : ℝ) / Q ∧ (1 / 50 : ℝ) / Q ≤ 1 / 300 :=
          ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith [hQ_ge]⟩
        have h2 : 0 ≤ (1 / 20 : ℝ) * (2 * (a₁ + a₂) + 4) * D ∧
            (1 / 20 : ℝ) * (2 * (a₁ + a₂) + 4) * D ≤ 3 / 10 := by
          refine ⟨by positivity [hA₁.1, hA₂.1], ?_⟩
          have ha12 : (1 / 20 : ℝ) * (2 * (a₁ + a₂) + 4) ≤ 82 / 100 := by linarith [hA₁.2, hA₂.2]
          calc (1 / 20 : ℝ) * (2 * (a₁ + a₂) + 4) * D ≤ (82 / 100) * (11 / 36) :=
                mul_le_mul ha12 hD_le hD_nn (by norm_num)
            _ ≤ 3 / 10 := by norm_num
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [heq, abs_mul]
      calc |a₁ - a₂| * |(1 / 50 : ℝ) / Q - (1 / 20) * (2 * (a₁ + a₂) + 4) * D|
          ≤ (1 / 2 * |u₁ - u₂|) * (3 / 10) := mul_le_mul ha_lip hfac (abs_nonneg _) (by positivity)
        _ = (3 / 20 : ℝ) * |u₁ - u₂| := by ring
    rw [hz₁, zero_sub, abs_neg] at hlower
    rw [hz₂, sub_zero] at hdiff_u
    linarith [abs_nonneg (u₁ - u₂)]
  have hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → coupledQuadJ (u, T₂ u) < coupledQuadJ (u, v) := by
    intro u hu v hv hne
    obtain ⟨hd, _, _⟩ := coupledQuadG2'_deriv_ge hu
    have hmono : StrictMonoOn (coupledQuadG2' u) K₂ :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s hs ↦ (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
        fun s hs ↦ by
          have hs_mem := interior_subset hs
          linarith [(hd s hs_mem).choose_spec.2, (hd s hs_mem).choose_spec.1.deriv]
    exact quadStrictMinOn_Icc_of_deriv (hT₂_spec u hu).1
      (fun s hs ↦ coupledQuadG2'_hasDerivAt_J hs) hmono (hT₂_spec u hu).2 hv hne
  have hT₁_map : MapsTo T₁ K₂ K₁ := fun v hv ↦ ⟨(hT₁_spec v hv).1.1.le, (hT₁_spec v hv).1.2.le⟩
  have hT₂_map : MapsTo T₂ K₁ K₂ := fun u hu ↦ ⟨(hT₂_spec u hu).1.1.le, (hT₂_spec u hu).1.2.le⟩
  have hT₁_cont : ContinuousOn T₁ K₂ := Metric.continuousOn_iff.mpr fun v hv ε hε ↦
    ⟨15 * ε, by positivity, fun v' hv' hd ↦ by
      rw [Real.dist_eq] at hd ⊢; linarith [hT₁_lip v' hv' v hv]⟩
  have hT₂_cont : ContinuousOn T₂ K₁ := Metric.continuousOn_iff.mpr fun u hu ε hε ↦
    ⟨10 * ε, by positivity, fun u' hu' hd ↦ by
      rw [Real.dist_eq] at hd ⊢; linarith [hT₂_lip u' hu' u hu]⟩
  have hF_cont : ContinuousOn (fun v ↦ T₂ (T₁ v) - v) K₂ :=
    (hT₂_cont.comp hT₁_cont hT₁_map).sub continuousOn_id
  have h0_mem : (0 : ℝ) ∈ Icc (T₂ (T₁ 1) - 1) (T₂ (T₁ 0) - 0) :=
    ⟨by linarith [(hT₂_map (hT₁_map (show (1 : ℝ) ∈ K₂ by norm_num [K₂]))).2],
     by linarith [(hT₂_map (hT₁_map (show (0 : ℝ) ∈ K₂ by norm_num [K₂]))).1]⟩
  obtain ⟨vStar, hvStar, hvStar_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hF_cont h0_mem
  let zStar : ℝ × ℝ := (T₁ vStar, vStar)
  have hzStar_mem : zStar ∈ K₁ ×ˢ K₂ := ⟨hT₁_map hvStar, hvStar⟩
  have hzStar_fp : zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1 := ⟨rfl, by dsimp [zStar]; linarith⟩
  have hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar := fun z hz hfp ↦ by
    have h1 : |z.1 - zStar.1| ≤ (1 / 15 : ℝ) * |z.2 - zStar.2| := by
      rw [hfp.1, hzStar_fp.1]; exact hT₁_lip z.2 hz.2 zStar.2 hzStar_mem.2
    have h2 : |z.2 - zStar.2| ≤ (1 / 10 : ℝ) * |z.1 - zStar.1| := by
      rw [hfp.2, hzStar_fp.2]; exact hT₂_lip z.1 hz.1 zStar.1 hzStar_mem.1
    have hx_zero : z.1 - zStar.1 = 0 := by
      have : |z.1 - zStar.1| ≤ 0 := by linarith
      exact abs_nonpos_iff.mp (le_antisymm this (abs_nonneg _) ▸ le_rfl)
    have hy_zero : z.2 - zStar.2 = 0 := by
      have : |z.2 - zStar.2| ≤ 0 := by rw [hx_zero, abs_zero] at h2; linarith
      exact abs_nonpos_iff.mp (le_antisymm this (abs_nonneg _) ▸ le_rfl)
    exact Prod.ext (sub_eq_zero.mp hx_zero) (sub_eq_zero.mp hy_zero)
  have hT₁_nc : T₁ 1 < T₁ 0 := by
    have hu0 := (hT₁_spec 0 (by norm_num [K₂])).1
    have hz0 := (hT₁_spec 0 (by norm_num [K₂])).2
    have hz1 := (hT₁_spec 1 (by norm_num [K₂])).2
    have hu0_mem : T₁ 0 ∈ K₁ := ⟨hu0.1.le, hu0.2.le⟩
    have hpos_g1 : 0 < coupledQuadG1' (T₁ 0) 1 := by
      have h := coupledQuadG1'_lt_at_one hu0_mem; linarith [hz0]
    obtain ⟨hd1, _, _⟩ := coupledQuadG1'_deriv_ge (show (1 : ℝ) ∈ K₂ by norm_num [K₂])
    have hmono : StrictMonoOn (fun s ↦ coupledQuadG1' s 1) K₁ :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s hs ↦ (hd1 s hs).choose_spec.1.continuousAt.continuousWithinAt)
        fun s hs ↦ by
          have hs_mem := interior_subset hs
          linarith [(hd1 s hs_mem).choose_spec.2, (hd1 s hs_mem).choose_spec.1.deriv]
    by_contra hge
    have hle : T₁ 0 ≤ T₁ 1 := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hz1] at hpos_g1; linarith
    · have hmlt := hmono hu0_mem (hT₁_map (by norm_num [K₂])) hlt
      dsimp only at hmlt; rw [hz1] at hmlt; linarith
  have hT₂_nc : T₂ 0 ≠ T₂ 1 := fun heq ↦ by
    have h0 := hT₂_spec 0 (by norm_num [K₁])
    have h1 := hT₂_spec 1 (by norm_num [K₁])
    exact coupledQuadG2'_ne_of_common_root h0.1 h0.2 (heq ▸ h1.2)
  refine ⟨hp, hadm, hJ, T₁, T₂, zStar, hzStar_mem, hT₁_map, hT₂_map, hT₁_cont, hT₂_cont,
    hT₁_nc, hT₂_nc, hT₁_min, hT₂_min, hunique, fun z₀ hz₀ ↦ ?_⟩
  have htraj_eq : ∀ z ∈ K₁ ×ˢ K₂, trajectoryCost (quadCost p) eval₁ eval₂ state z =
      coupledQuadJ z := fun z hz ↦ (hJ z hz).limUnder_eq
  have hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
      quadCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz) :=
    fun z hz ↦ ⟨coupledQuadJ z, hJ z hz⟩
  have htraj_cont : ContinuousOn (trajectoryCost (quadCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂) :=
    hJ_cont.congr fun z hz ↦ htraj_eq z hz
  have hT₁_tmin : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (quadCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v) := by
    intro v hv u hu hne
    rw [htraj_eq _ ⟨hT₁_map hv, hv⟩, htraj_eq _ ⟨hu, hv⟩]
    exact hT₁_min v hv u hu hne
  have hT₂_tmin : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (quadCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v) := by
    intro u hu v hv hne
    rw [htraj_eq _ ⟨hu, hT₂_map hu⟩, htraj_eq _ ⟨hu, hv⟩]
    exact hT₂_min u hu v hv hne
  exact (counterTerror_quad_trajectory_ccd_tendsto p 2 isCompact_Icc isCompact_Icc eval₁ eval₂
    state hadm hconv htraj_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_tmin hT₂_tmin
    hz₀ hunique).2.2.2.1

attribute [nolint defsWithUnderscore] coupledQuadCCDParams coupledQuadJ

end Papers.arxiv_2501_08706
