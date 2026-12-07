module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_14123.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Papers.arxiv_2510_14123.Convex1DODI
import Papers.arxiv_2510_14123.LagrangianBridge1D
import Papers.arxiv_2510_14123.PrimitiveEstimates
import Papers.arxiv_2510_14123.SupportDiameter
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# One-Dimensional Dynamics with `(λ, Λ)`-Convex Interaction Potentials

Formalization of Section 4, and Remark 1.2 of José A. Carrillo, Young-Pil Choi, Dowan Koo, and
Oliver Tse,
*Exponential and algebraic decay in Euler--alignment system with nonlocal interaction forces*
(`arXiv:2510.14123`).

## Main declarations

- `prop_4_1_i`: Proposition 4.1(i) — two-sided exponential decay of `D_η(t) + D_ω(t)` and
  exponential upper decay of `D_v(t)` on `[0, ∞)` for locally bounded communication weights.
- `prop_4_1_ii`: Proposition 4.1(ii) — sharp algebraic decay `D_η(t) = Θ(t^{-1/α})`,
  `D_ω(t) = Θ(t^{-(1/α - 1)})`, and `D_v(t) = O(t^{-(1/α - 1)})` for weakly singular
  communication weights with exponent `α ∈ (0, 1)`.
- `thm_1_1_i`: Theorem 1.1(i) — Eulerian exponential decay of
  `W_∞(ρ(t), δ_{η_c(t)}) + ‖u(t, ·) - u_∞‖_{L^∞(ρ(t))}` for locally bounded communication weights.
- `thm_1_1_ii`: Theorem 1.1(ii) — Eulerian sharp algebraic decay
  `W_∞(ρ(t), δ_{η_c(t)}) = Θ(t^{-1/α})` and
  `‖u(t, ·) - u_∞‖_{L^∞(ρ(t))} = O(t^{-(1/α - 1)})` for weakly singular weights.
- `remark_1_2`: Remark 1.2 — qualitative Eulerian convergence to `(δ_{η_c(t)}, u_∞)` under
  one-sided `λ`-convexity alone.

## Source correspondence (`arXiv:2510.14123`, `LT_hydro_final_v2.tex`)

- Proposition 4.1(i) (`LT_hydro_final_v2.tex:1403-1416`): `prop_4_1_i`.
- Proposition 4.1(ii) (`LT_hydro_final_v2.tex:1403-1416`): `prop_4_1_ii`.
- Theorem 1.1(i) (`LT_hydro_final_v2.tex:343-369`): `thm_1_1_i`.
- Theorem 1.1(ii) (`LT_hydro_final_v2.tex:343-369`): `thm_1_1_ii`.
- Remark 1.2: `remark_1_2`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal helpers -/

private lemma ae_mem_support_1d {μ : Measure ℝ} : ∀ᵐ x ∂μ, x ∈ μ.support :=
  Measure.support_mem_ae

private lemma monotone_of_isLambdaConvex1D {W' : ℝ → ℝ} {lam : ℝ}
    (hW : IsLambdaConvex1D W' lam) : Monotone W' := by
  have hW' := (isLambdaConvex1D_iff W' lam).mp hW
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hpos := mul_pos hW'.1 (sub_pos.mpr hlt)
    linarith [hW'.2 b a hlt]

private lemma locallyIntegrable_of_isLambdaConvex1D {W' : ℝ → ℝ} {lam : ℝ}
    (hW : IsLambdaConvex1D W' lam) : LocallyIntegrable W' volume := by
  have hmono : Monotone W' := monotone_of_isLambdaConvex1D hW
  intro x
  set B : ℝ := max |W' (x - 1)| |W' (x + 1)|
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  refine (integrableOn_const (C := B) (hs := measure_closedBall_lt_top.ne)).mono'
    hmono.measurable.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ ?_)
  have hd : |y - x| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
  have hlo : W' (x - 1) ≤ W' y := hmono (by linarith [(abs_le.mp hd).1])
  have hhi : W' y ≤ W' (x + 1) := hmono (by linarith [(abs_le.mp hd).2])
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · calc -B ≤ -|W' (x - 1)| := neg_le_neg (le_max_left _ _)
      _ ≤ W' (x - 1) := neg_abs_le _
      _ ≤ W' y := hlo
  · calc W' y ≤ W' (x + 1) := hhi
      _ ≤ |W' (x + 1)| := le_abs_self _
      _ ≤ B := le_max_right _ _

private lemma hasDerivAt_shift_1d {g : ℝ → ℝ} {g' t t₀ : ℝ} (hg : HasDerivAt g g' (t + t₀)) :
    HasDerivAt (fun s ↦ g (s + t₀)) g' t := by
  have h1 := hg.comp t ((hasDerivAt_id t).add_const t₀)
  rw [mul_one] at h1
  exact h1

private lemma integrable_psiPrimitive_eta_sub_1d {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (t x : ℝ) :
    Integrable (fun z ↦ psiPrimitive φ (η t x - η t z)) (densityMeasure ρ₀) := by
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hf : Continuous fun z ↦ psiPrimitive φ (η t x - η t z) :=
    (psiPrimitive_continuous hφ).comp
      (continuous_const.sub (h.eta_cont.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const (max M 0)) hf.aestronglyMeasurable
    (ae_mem_support_1d.mono fun z hz ↦ (hM z hz).trans (le_max_left _ _))

private lemma auxOmega_sub_eq_v_sub_add_integral_1d {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (t x y : ℝ) :
    auxOmega φ (densityMeasure ρ₀) η v t x - auxOmega φ (densityMeasure ρ₀) η v t y =
      (v t x - v t y) +
        ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
          ∂(densityMeasure ρ₀) := by
  simp only [auxOmega_apply]
  rw [integral_sub (integrable_psiPrimitive_eta_sub_1d h hcomp hφ t x)
    (integrable_psiPrimitive_eta_sub_1d h hcomp hφ t y)]
  ring

private lemma isLambdaLambdaConvex1D_auxOmega_sub_deriv {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    {lam Lam : ℝ} (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hW : IsLambdaLambdaConvex1D W' lam Lam) {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ (densityMeasure ρ₀).support) (hy : y ∈ (densityMeasure ρ₀).support)
    (hyx : y < x) :
    let Y' : ℝ :=
      -(∫ z, W' (η t x - η t z) ∂(densityMeasure ρ₀)) -
        -(∫ z, W' (η t y - η t z) ∂(densityMeasure ρ₀))
    HasDerivAt (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x -
        auxOmega φ (densityMeasure ρ₀) η v s y) Y' t ∧
      -Lam * (η t x - η t y) ≤ Y' ∧ Y' ≤ -lam * (η t x - η t y) := by
  intro Y'
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hW' := (isLambdaLambdaConvex1D_iff W' lam Lam).mp hW
  have hW_mono : Monotone W' := monotone_of_isLambdaConvex1D hW.isLambdaConvex1D
  have hd := (h.hasDerivAt_auxOmega hcomp hφ ht hx).sub (h.hasDerivAt_auxOmega hcomp hφ ht hy)
  have hW_int : ∀ u : ℝ, Integrable (fun z ↦ W' (η t u - η t z)) μ₀ := fun u ↦ by
    have hηt : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hmeas : Measurable fun z ↦ W' (η t u - η t z) :=
      hW_mono.measurable.comp (measurable_const.sub hηt.measurable)
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
      (continuous_const.sub hηt).continuousOn
    set B : ℝ := max |W' (-max M 0)| |W' (max M 0)|
    refine Integrable.mono' (integrable_const B) hmeas.aestronglyMeasurable
      (ae_mem_support_1d.mono fun z hz ↦ ?_)
    have hbd : |η t u - η t z| ≤ max M 0 :=
      (by simpa [Real.norm_eq_abs] using hM z hz : |η t u - η t z| ≤ M).trans (le_max_left _ _)
    have hlo : W' (-max M 0) ≤ W' (η t u - η t z) := hW_mono (abs_le.mp hbd).1
    have hhi : W' (η t u - η t z) ≤ W' (max M 0) := hW_mono (abs_le.mp hbd).2
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · calc -B ≤ -|W' (-max M 0)| := neg_le_neg (le_max_left _ _)
        _ ≤ W' (-max M 0) := neg_abs_le _
        _ ≤ W' (η t u - η t z) := hlo
    · calc W' (η t u - η t z) ≤ W' (max M 0) := hhi
        _ ≤ |W' (max M 0)| := le_abs_self _
        _ ≤ B := le_max_right _ _
  have hsub : Y' = -(∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀) := by
    dsimp only [Y']
    rw [integral_sub (hW_int x) (hW_int y)]
    ring
  have hlo_int : lam * (η t x - η t y) ≤ ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀ := by
    calc lam * (η t x - η t y)
        = ∫ _, lam * (η t x - η t y) ∂μ₀ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀ := by
          refine integral_mono (integrable_const _) ((hW_int x).sub (hW_int y)) fun z ↦ ?_
          have hlt : η t y - η t z < η t x - η t z := by linarith [h.strictMono_eta ht.le hyx]
          simpa [sub_sub_sub_cancel_right] using (hW'.2.2 (η t x - η t z) (η t y - η t z) hlt).1
  have hhi_int : ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀ ≤ Lam * (η t x - η t y) := by
    calc ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀
        ≤ ∫ _, Lam * (η t x - η t y) ∂μ₀ := by
          refine integral_mono ((hW_int x).sub (hW_int y)) (integrable_const _) fun z ↦ ?_
          have hlt : η t y - η t z < η t x - η t z := by linarith [h.strictMono_eta ht.le hyx]
          simpa [sub_sub_sub_cancel_right] using (hW'.2.2 (η t x - η t z) (η t y - η t z) hlt).2
      _ = Lam * (η t x - η t y) := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨hd, by linarith, by linarith⟩

private lemma exists_time_diam_le {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {lam R : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaConvex1D W' lam) (hR : 0 < R) :
    ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, Metric.diam (η t '' (densityMeasure ρ₀).support) ≤ R := by
  have hlim := (prop_1dlc_0_i h hcomp hφ hW).2.1
  obtain ⟨T, hT⟩ := (tendsto_order.1 hlim).2 R hR |>.exists_forall_of_atTop
  exact ⟨max T 1, le_max_right _ _, fun t ht ↦ (hT t ((le_max_left _ _).trans ht)).le⟩

private lemma centerOfMass_map_eq {μ₀ : Measure ℝ} {ηt : ℝ → ℝ} (hηt : Continuous ηt) :
    centerOfMass (μ₀.map ηt) = ∫ x, ηt x ∂μ₀ := by
  rw [centerOfMass_def]
  exact integral_map (f := fun y : ℝ ↦ y) hηt.measurable.aemeasurable aestronglyMeasurable_id

private lemma eulerian_bounds_from_lagrangian {W' φ : ℝ → ℝ} {ρ u η : ℝ → ℝ → ℝ} {lam : ℝ}
    (h : IsClassicalEulerAlignment1D W' φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hW : IsLambdaConvex1D W' lam) (hW'_odd : ∀ r, W' (-r) = -W' r)
    (hmap : ∀ t ≥ 0, densityMeasure (ρ t) = (densityMeasure (ρ 0)).map (η t))
    (hlag : IsLagrangianSol1D W' φ (ρ 0) η (fun t x ↦ u t (η t x))) {t : ℝ} (ht : 0 ≤ t) :
    let μ₀ := densityMeasure (ρ 0)
    let μt := densityMeasure (ρ t)
    let S := μ₀.support
    let ηc := centerOfMass μt
    let u_inf := asympVelocity μ₀ (u 0)
    ηc = centerOfMass μ₀ + t * u_inf ∧
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Metric.diam (η t '' S)) ≤
        TauCeti.wassersteinEDist ∞ μt (Measure.dirac ηc) ∧
      TauCeti.wassersteinEDist ∞ μt (Measure.dirac ηc) ≤
        ENNReal.ofReal (Metric.diam (η t '' S)) ∧
      eLpNorm (fun z ↦ u t z - u_inf) ∞ μt ≤
        ENNReal.ofReal (Metric.diam ((fun x ↦ u t (η t x)) '' S)) := by
  intro μ₀ μt S ηc u_inf
  have := isProbabilityMeasure_densityMeasure hlag.rho0_nonneg hlag.rho0_mass
  have hS : IsCompact S := isCompact_support_densityMeasure hlag.rho0_nonneg hlag.rho0_cont hcomp
  have hηt : Continuous (η t) := hlag.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hut : Continuous (u t) :=
    h.u_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hW'_loc : LocallyIntegrable W' volume := locallyIntegrable_of_isLambdaConvex1D hW
  have hv0_eq : (fun x ↦ u 0 (η 0 x)) = u 0 := funext fun x ↦ by rw [hlag.eta_zero x]
  have hcm_eq : ηc = ∫ x, η t x ∂μ₀ := by
    dsimp only [ηc, μt]
    rw [hmap t ht, centerOfMass_map_eq hηt]
  have hcm_lin : ηc = centerOfMass μ₀ + t * u_inf := by
    rw [hcm_eq, hlag.centerOfMass_linear hcomp hφ hW'_odd hW'_loc t ht, hv0_eq]
  have hmom : ∫ x, u t (η t x) ∂μ₀ = u_inf := by
    simpa [hv0_eq] using hlag.momentum_conserved hcomp hφ hW'_odd hW'_loc t ht
  obtain ⟨_, hW_lo, hW_hi⟩ := lem_wst_dirac (μ₀ := μ₀) hηt hS
  have hW_lo' : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Metric.diam (η t '' S)) ≤
      TauCeti.wassersteinEDist ∞ μt (Measure.dirac ηc) := by
    simpa only [μt, hmap t ht, hcm_eq] using hW_lo
  have hW_hi' : TauCeti.wassersteinEDist ∞ μt (Measure.dirac ηc) ≤
      ENNReal.ofReal (Metric.diam (η t '' S)) := by
    simpa only [μt, hmap t ht, hcm_eq] using hW_hi
  have hvel : eLpNorm (fun z ↦ u t z - u_inf) ∞ μt ≤
      ENNReal.ofReal (Metric.diam ((fun x ↦ u t (η t x)) '' S)) :=
    eLpNorm_top_vel_sub_le_diam_1D (μ₀ := μ₀) (hmap t ht) hηt hut (fun _ ↦ rfl) hmom hS
  exact ⟨hcm_lin, hW_lo', hW_hi', hvel⟩

/-! ### Proposition 4.1(i): exponential decay for bounded weights -/

/-- For a compactly supported 1D Lagrangian solution with a `(λ, Λ)`-convex interaction potential
and a communication weight satisfying `0 < ψ_m ≤ φ(r) ≤ ψ_M` on `(0, R]`, the diameter sum
`D_η(t) + D_ω(t)` satisfies sharp two-sided exponential bounds and `D_v(t)` decays exponentially
at rate `min(ψ_m, λ / ψ_M)` on `[0, ∞)`. -/
theorem prop_4_1_i {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {lam Lam R ψ_m ψ_M : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaLambdaConvex1D W' lam Lam) (hR : 0 < R) (hψm : 0 < ψ_m) (hψmM : ψ_m ≤ ψ_M)
    (hbound : ∀ r ∈ Ioc 0 R, ψ_m ≤ φ r ∧ φ r ≤ ψ_M) :
    let S := (densityMeasure ρ₀).support
    let ω := auxOmega φ (densityMeasure ρ₀) η v
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ t ≥ 0,
      C₁ * Real.exp (-ψ_M * t) ≤ Metric.diam (η t '' S) + Metric.diam (ω t '' S) ∧
        Metric.diam (η t '' S) + Metric.diam (ω t '' S) ≤
          C₂ * Real.exp (-min ψ_m (lam / ψ_M) * t) ∧
        Metric.diam (v t '' S) ≤ C₃ * Real.exp (-min ψ_m (lam / ψ_M) * t) := by
  intro S ω
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hW' := (isLambdaLambdaConvex1D_iff W' lam Lam).mp hW
  have hψM : 0 < ψ_M := hψm.trans_le hψmM
  obtain ⟨hmin, hmax, hlt, hdiam_η, hdiam_ω_all⟩ := h.extreme_points_diam hcomp
  have hdiam_ω : ∀ t ≥ 0, Metric.diam (ω t '' S) = ω t (sSup S) - ω t (sInf S) :=
    hdiam_ω_all lam hφ hW.isLambdaConvex1D
  obtain ⟨t₀, ht₀_ge1, ht₀_small⟩ :=
    exists_time_diam_le h hcomp hφ hW.isLambdaConvex1D hR
  set x_max : ℝ := sSup S
  set x_min : ℝ := sInf S
  set X : ℝ → ℝ := fun s ↦ η (s + t₀) x_max - η (s + t₀) x_min
  set Y : ℝ → ℝ := fun s ↦ ω (s + t₀) x_max - ω (s + t₀) x_min
  set X' : ℝ → ℝ := fun s ↦ v (s + t₀) x_max - v (s + t₀) x_min
  set Y' : ℝ → ℝ := fun s ↦
    -(∫ z, W' (η (s + t₀) x_max - η (s + t₀) z) ∂μ₀) -
      -(∫ z, W' (η (s + t₀) x_min - η (s + t₀) z) ∂μ₀)
  have hX_pos : ∀ s ≥ 0, 0 < X s := fun s hs ↦
    sub_pos.mpr (h.strictMono_eta (by linarith) hlt)
  have hX_deriv : ∀ s ≥ 0, HasDerivAt X (X' s) s := fun s hs ↦
    hasDerivAt_shift_1d ((h.hasDerivAt_eta (s + t₀) (by linarith) x_max).sub
      (h.hasDerivAt_eta (s + t₀) (by linarith) x_min))
  have hY_all : ∀ s ≥ 0,
      HasDerivAt Y (Y' s) s ∧ -Lam * X s ≤ Y' s ∧ Y' s ≤ -lam * X s := fun s hs ↦ by
    obtain ⟨hd, hlo, hhi⟩ := isLambdaLambdaConvex1D_auxOmega_sub_deriv h hcomp hφ hW
      (t := s + t₀) (by linarith) hmax hmin hlt
    exact ⟨hasDerivAt_shift_1d hd, hlo, hhi⟩
  have hX_bounds : ∀ s ≥ 0, Y s - ψ_M * X s ≤ X' s ∧ X' s ≤ Y s - ψ_m * X s := fun s hs ↦ by
    have ht : 0 ≤ s + t₀ := by linarith
    have hηs : Continuous (η (s + t₀)) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hbdd : Bornology.IsBounded (η (s + t₀) '' S) := (hS.image hηs).isBounded
    have hDR : Metric.diam (η (s + t₀) '' S) ≤ R := ht₀_small (s + t₀) (by linarith)
    have hint : Integrable (fun z ↦ psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) μ₀ :=
      (integrable_psiPrimitive_eta_sub_1d h hcomp hφ (s + t₀) x_max).sub
        (integrable_psiPrimitive_eta_sub_1d h hcomp hφ (s + t₀) x_min)
    have hlo : ψ_m * X s ≤ ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ := by
      calc ψ_m * X s = ∫ _, ψ_m * X s ∂μ₀ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
              psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ := by
            refine integral_mono_ae (integrable_const _) hint
              (ae_mem_support_1d.mono fun z hz ↦ ?_)
            exact (cor_psi_bounded hφ (h.strictMono_eta ht) hbdd hmax hmin hz hlt hDR hbound).1
    have hhi : ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ ≤ ψ_M * X s := by
      calc ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
              psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀
          ≤ ∫ _, ψ_M * X s ∂μ₀ := by
            refine integral_mono_ae hint (integrable_const _)
              (ae_mem_support_1d.mono fun z hz ↦ ?_)
            exact (cor_psi_bounded hφ (h.strictMono_eta ht) hbdd hmax hmin hz hlt hDR hbound).2
        _ = ψ_M * X s := by rw [integral_const, probReal_univ, one_smul]
    have heq := auxOmega_sub_eq_v_sub_add_integral_1d h hcomp hφ (s + t₀) x_max x_min
    dsimp only [X', Y]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, K₁, hK₁_pos, K₂, hK₂_pos, hODI⟩ :=
    lem_ODI_1 hW'.1 hW'.2.1 hψm hψmM hX_pos hX_deriv (fun s hs ↦ (hY_all s hs).1)
      (fun s hs ↦ (hX_bounds s hs).1) (fun s hs ↦ (hX_bounds s hs).2)
      (fun s hs ↦ (hY_all s hs).2.1) (fun s hs ↦ (hY_all s hs).2.2)
  set γ : ℝ := min ψ_m (lam / ψ_M)
  have hγ_pos : 0 < γ := lt_min hψm (div_pos hW'.1 hψM)
  have hη_cont_t : Continuous fun t ↦ η t x_max - η t x_min :=
    (h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
      (h.eta_cont.comp (continuous_id.prodMk continuous_const))
  have hω_cont_t : ContinuousOn (fun t ↦ ω t x_max - ω t x_min) (Icc 0 t₀) :=
    ((h.continuousOn_auxOmega hcomp hφ hmax).sub
      (h.continuousOn_auxOmega hcomp hφ hmin)).mono Icc_subset_Ici_self
  have hsum_cont : ContinuousOn (fun t ↦ (η t x_max - η t x_min) + (ω t x_max - ω t x_min))
      (Icc 0 t₀) := hη_cont_t.continuousOn.add hω_cont_t
  have hIcc_ne : (Icc (0 : ℝ) t₀).Nonempty := ⟨0, le_rfl, by linarith⟩
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hsum_cont
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hsum_cont
  have hsum_pos_Icc : ∀ t ∈ Icc 0 t₀,
      0 < (η t x_max - η t x_min) + (ω t x_max - ω t x_min) := fun t ht ↦ by
    have h1 : 0 < η t x_max - η t x_min := sub_pos.mpr (h.strictMono_eta ht.1 hlt)
    have h2 : 0 < ω t x_max - ω t x_min :=
      sub_pos.mpr (h.strictMonoOn_auxOmega_of_isLambdaConvex1D hcomp hφ hW.isLambdaConvex1D ht.1
        hmin hmax hlt)
    linarith
  set m₀ : ℝ := (η t_min x_max - η t_min x_min) + (ω t_min x_max - ω t_min x_min)
  have hm₀_pos : 0 < m₀ := hsum_pos_Icc t_min ht_min_mem
  set M₀ : ℝ := (η t_max x_max - η t_max x_min) + (ω t_max x_max - ω t_max x_min)
  have hM₀_pos : 0 < M₀ := hsum_pos_Icc t_max ht_max_mem
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (s := Icc 0 t₀ ×ˢ S) h.v_cont.continuousOn
  set Mv' : ℝ := max (2 * max Mv 0) 1
  have hMv'_pos : 0 < Mv' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDv_Icc : ∀ t ∈ Icc 0 t₀, Metric.diam (v t '' S) ≤ Mv' := fun t ht ↦ by
    refine Metric.diam_le_of_forall_dist_le hMv'_pos.le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' : |v t x| ≤ max Mv 0 :=
      (by simpa [Real.norm_eq_abs] using hMv (t, x) ⟨ht, hx⟩ : |v t x| ≤ Mv).trans
        (le_max_left _ _)
    have hy' : |v t y| ≤ max Mv 0 :=
      (by simpa [Real.norm_eq_abs] using hMv (t, y) ⟨ht, hy⟩ : |v t y| ≤ Mv).trans
        (le_max_left _ _)
    rw [Real.dist_eq]
    calc |v t x - v t y| ≤ |v t x| + |v t y| := abs_sub _ _
      _ ≤ 2 * max Mv 0 := by linarith
      _ ≤ Mv' := le_max_left _ _
  set C₁ : ℝ := min m₀ (K₁ * Real.exp (ψ_M * t₀))
  set C₂ : ℝ := max (M₀ * Real.exp (γ * t₀)) (K₂ * Real.exp (γ * t₀))
  set C₃ : ℝ := max (Mv' * Real.exp (γ * t₀)) (max 1 ψ_M * C₂)
  have hC₁_pos : 0 < C₁ := lt_min hm₀_pos (mul_pos hK₁_pos (Real.exp_pos _))
  have hC₂_pos : 0 < C₂ :=
    lt_of_lt_of_le (mul_pos hM₀_pos (Real.exp_pos _)) (le_max_left _ _)
  have hC₃_pos : 0 < C₃ :=
    lt_of_lt_of_le (mul_pos hMv'_pos (Real.exp_pos _)) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, C₃, hC₃_pos, fun t ht ↦ ?_⟩
  have hsum_eq : Metric.diam (η t '' S) + Metric.diam (ω t '' S) =
      (η t x_max - η t x_min) + (ω t x_max - ω t x_min) := by
    rw [hdiam_η t ht, hdiam_ω t ht]
  have hlo_hi : C₁ * Real.exp (-ψ_M * t) ≤ Metric.diam (η t '' S) + Metric.diam (ω t '' S) ∧
      Metric.diam (η t '' S) + Metric.diam (ω t '' S) ≤ C₂ * Real.exp (-γ * t) := by
    rcases le_or_gt t t₀ with hle | hgt
    · have ht_Icc : t ∈ Icc 0 t₀ := ⟨ht, hle⟩
      constructor
      · have hexp : Real.exp (-ψ_M * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc C₁ * Real.exp (-ψ_M * t) ≤ m₀ * 1 :=
              mul_le_mul (min_le_left _ _) hexp (Real.exp_pos _).le hm₀_pos.le
          _ = m₀ := mul_one _
          _ ≤ Metric.diam (η t '' S) + Metric.diam (ω t '' S) := by
              rw [hsum_eq]; exact ht_min_le ht_Icc
      · have hexp : 1 ≤ Real.exp (γ * t₀) * Real.exp (-γ * t) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        calc Metric.diam (η t '' S) + Metric.diam (ω t '' S)
            ≤ M₀ := by rw [hsum_eq]; exact ht_max_ge ht_Icc
          _ ≤ M₀ * (Real.exp (γ * t₀) * Real.exp (-γ * t)) := by nlinarith
          _ = (M₀ * Real.exp (γ * t₀)) * Real.exp (-γ * t) := by ring
          _ ≤ C₂ * Real.exp (-γ * t) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hsub : t - t₀ + t₀ = t := sub_add_cancel t t₀
      obtain ⟨hlo_s, hhi_s⟩ := hODI (t - t₀) (sub_nonneg.mpr hgt.le)
      dsimp only [X, Y] at hlo_s hhi_s
      rw [hsub] at hlo_s hhi_s
      rw [hsum_eq]
      constructor
      · have hexp_eq : K₁ * Real.exp (ψ_M * t₀) * Real.exp (-ψ_M * t) =
            K₁ * Real.exp (-ψ_M * (t - t₀)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        calc C₁ * Real.exp (-ψ_M * t)
            ≤ K₁ * Real.exp (ψ_M * t₀) * Real.exp (-ψ_M * t) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
          _ = K₁ * Real.exp (-ψ_M * (t - t₀)) := hexp_eq
          _ ≤ (η t x_max - η t x_min) + (ω t x_max - ω t x_min) := hlo_s
      · have hexp_eq : K₂ * Real.exp (-γ * (t - t₀)) =
            K₂ * Real.exp (γ * t₀) * Real.exp (-γ * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        calc (η t x_max - η t x_min) + (ω t x_max - ω t x_min)
            ≤ K₂ * Real.exp (-γ * (t - t₀)) := hhi_s
          _ = K₂ * Real.exp (γ * t₀) * Real.exp (-γ * t) := hexp_eq
          _ ≤ C₂ * Real.exp (-γ * t) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨hlo_hi.1, hlo_hi.2, ?_⟩
  rcases le_or_gt t t₀ with hle | hgt
  · have hexp : 1 ≤ Real.exp (γ * t₀) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc Metric.diam (v t '' S) ≤ Mv' := hDv_Icc t ⟨ht, hle⟩
      _ ≤ Mv' * (Real.exp (γ * t₀) * Real.exp (-γ * t)) := by nlinarith
      _ = (Mv' * Real.exp (γ * t₀)) * Real.exp (-γ * t) := by ring
      _ ≤ C₃ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hDR : Metric.diam (η t '' S) ≤ R := ht₀_small t hgt.le
    have hψ_ub : psiPrimitive φ (Metric.diam (η t '' S) / 2) ≤
        ψ_M * (Metric.diam (η t '' S) / 2) :=
      psiPrimitive_le_mul_of_le hφ (fun r hr ↦ (hbound r hr).2)
        ⟨div_nonneg Metric.diam_nonneg (by norm_num), by linarith⟩
    have hDv_le : Metric.diam (v t '' S) ≤
        max 1 ψ_M * (Metric.diam (η t '' S) + Metric.diam (ω t '' S)) := by
      have h1 := diam_v_le_diam_auxOmega_add_psiPrimitive h hcomp hφ ht
      have h2 : Metric.diam (ω t '' S) ≤ max 1 ψ_M * Metric.diam (ω t '' S) :=
        le_mul_of_one_le_left Metric.diam_nonneg (le_max_left _ _)
      have h3 : ψ_M * Metric.diam (η t '' S) ≤ max 1 ψ_M * Metric.diam (η t '' S) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) Metric.diam_nonneg
      linarith
    calc Metric.diam (v t '' S)
        ≤ max 1 ψ_M * (Metric.diam (η t '' S) + Metric.diam (ω t '' S)) := hDv_le
      _ ≤ max 1 ψ_M * (C₂ * Real.exp (-γ * t)) :=
          mul_le_mul_of_nonneg_left hlo_hi.2 (le_trans zero_le_one (le_max_left _ _))
      _ = (max 1 ψ_M * C₂) * Real.exp (-γ * t) := by ring
      _ ≤ C₃ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### Proposition 4.1(ii): sharp algebraic decay for weakly singular weights -/

/-- For a compactly supported 1D Lagrangian solution with a `(λ, Λ)`-convex interaction potential
and a weakly singular communication weight satisfying `A r^{-α} ≤ φ(r) ≤ B r^{-α}` on `(0, R]`
with `α ∈ (0, 1)`, the diameters satisfy the sharp algebraic bounds `D_η(t) = Θ(t^{-1/α})`,
`D_ω(t) = Θ(t^{-(1/α - 1)})`, and `D_v(t) = O(t^{-(1/α - 1)})` as `t → ∞`. -/
theorem prop_4_1_ii {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {lam Lam α R A B : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaLambdaConvex1D W' lam Lam) (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ r ∈ Ioc 0 R, A * r ^ (-α) ≤ φ r ∧ φ r ≤ B * r ^ (-α)) :
    let S := (densityMeasure ρ₀).support
    let ω := auxOmega φ (densityMeasure ρ₀) η v
    ∃ T ≥ (1 : ℝ), ∃ c₁ > 0, ∃ C₁ > 0, ∃ c₂ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ t ≥ T,
      c₁ * t ^ (-(1 / α)) ≤ Metric.diam (η t '' S) ∧
        Metric.diam (η t '' S) ≤ C₁ * t ^ (-(1 / α)) ∧
        c₂ * t ^ (-(1 / α - 1)) ≤ Metric.diam (ω t '' S) ∧
        Metric.diam (ω t '' S) ≤ C₂ * t ^ (-(1 / α - 1)) ∧
        Metric.diam (v t '' S) ≤ C₃ * t ^ (-(1 / α - 1)) := by
  intro S ω
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hW' := (isLambdaLambdaConvex1D_iff W' lam Lam).mp hW
  have h1α : 0 < 1 - α := by linarith
  have hB : 0 < B := hA.trans_le hAB
  obtain ⟨hmin, hmax, hlt, hdiam_η, hdiam_ω_all⟩ := h.extreme_points_diam hcomp
  have hdiam_ω : ∀ t ≥ 0, Metric.diam (ω t '' S) = ω t (sSup S) - ω t (sInf S) :=
    hdiam_ω_all lam hφ hW.isLambdaConvex1D
  obtain ⟨t₀, ht₀_ge1, ht₀_small⟩ :=
    exists_time_diam_le h hcomp hφ hW.isLambdaConvex1D hR
  set x_max : ℝ := sSup S
  set x_min : ℝ := sInf S
  set X : ℝ → ℝ := fun s ↦ η (s + t₀) x_max - η (s + t₀) x_min
  set Y : ℝ → ℝ := fun s ↦ ω (s + t₀) x_max - ω (s + t₀) x_min
  set X' : ℝ → ℝ := fun s ↦ v (s + t₀) x_max - v (s + t₀) x_min
  set Y' : ℝ → ℝ := fun s ↦
    -(∫ z, W' (η (s + t₀) x_max - η (s + t₀) z) ∂μ₀) -
      -(∫ z, W' (η (s + t₀) x_min - η (s + t₀) z) ∂μ₀)
  set c_hi : ℝ := 2 ^ α * B / (1 - α)
  have hc_hi_ge : A ≤ c_hi := by
    have h2α : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα0.le
    have hnum : A ≤ 2 ^ α * B := by nlinarith
    have hdiv : A ≤ 2 ^ α * B / (1 - α) := by
      rw [le_div_iff₀ h1α]
      nlinarith
    exact hdiv
  have hX_pos : ∀ s ≥ 0, 0 < X s := fun s hs ↦
    sub_pos.mpr (h.strictMono_eta (by linarith) hlt)
  have hX_deriv : ∀ s ≥ 0, HasDerivAt X (X' s) s := fun s hs ↦
    hasDerivAt_shift_1d ((h.hasDerivAt_eta (s + t₀) (by linarith) x_max).sub
      (h.hasDerivAt_eta (s + t₀) (by linarith) x_min))
  have hY_all : ∀ s ≥ 0,
      HasDerivAt Y (Y' s) s ∧ -Lam * X s ≤ Y' s ∧ Y' s ≤ -lam * X s := fun s hs ↦ by
    obtain ⟨hd, hlo, hhi⟩ := isLambdaLambdaConvex1D_auxOmega_sub_deriv h hcomp hφ hW
      (t := s + t₀) (by linarith) hmax hmin hlt
    exact ⟨hasDerivAt_shift_1d hd, hlo, hhi⟩
  have hX_bounds : ∀ s ≥ 0,
      Y s - c_hi * X s ^ (1 - α) ≤ X' s ∧ X' s ≤ Y s - A * X s ^ (1 - α) := fun s hs ↦ by
    have ht : 0 ≤ s + t₀ := by linarith
    have hηs : Continuous (η (s + t₀)) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hbdd : Bornology.IsBounded (η (s + t₀) '' S) := (hS.image hηs).isBounded
    have hDR : Metric.diam (η (s + t₀) '' S) ≤ R := ht₀_small (s + t₀) (by linarith)
    have hD_eq : Metric.diam (η (s + t₀) '' S) = X s := hdiam_η (s + t₀) ht
    have hpow_eq : X s ^ (-α) * X s = X s ^ (1 - α) := by
      calc X s ^ (-α) * X s = X s ^ (-α) * X s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = X s ^ (-α + 1) := (Real.rpow_add (hX_pos s hs) (-α) 1).symm
        _ = X s ^ (1 - α) := by congr 1; ring
    have hint : Integrable (fun z ↦ psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) μ₀ :=
      (integrable_psiPrimitive_eta_sub_1d h hcomp hφ (s + t₀) x_max).sub
        (integrable_psiPrimitive_eta_sub_1d h hcomp hφ (s + t₀) x_min)
    have hlo : A * X s ^ (1 - α) ≤ ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ := by
      calc A * X s ^ (1 - α)
          = ∫ _, A * X s ^ (1 - α) ∂μ₀ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
              psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ := by
            refine integral_mono_ae (integrable_const _) hint
              (ae_mem_support_1d.mono fun z hz ↦ ?_)
            have hcs := (cor_psi_singular hφ (h.strictMono_eta ht) hbdd hα1 hmax hmin hz hlt
              hDR hbound).1
            rw [hD_eq, mul_assoc, hpow_eq] at hcs
            exact hcs
    have hhi : ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
        psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀ ≤ c_hi * X s ^ (1 - α) := by
      calc ∫ z, (psiPrimitive φ (η (s + t₀) x_max - η (s + t₀) z) -
              psiPrimitive φ (η (s + t₀) x_min - η (s + t₀) z)) ∂μ₀
          ≤ ∫ _, c_hi * X s ^ (1 - α) ∂μ₀ := by
            refine integral_mono_ae hint (integrable_const _)
              (ae_mem_support_1d.mono fun z hz ↦ ?_)
            exact (cor_psi_singular hφ (h.strictMono_eta ht) hbdd hα1 hmax hmin hz hlt
              hDR hbound).2
        _ = c_hi * X s ^ (1 - α) := by rw [integral_const, probReal_univ, one_smul]
    have heq := auxOmega_sub_eq_v_sub_add_integral_1d h hcomp hφ (s + t₀) x_max x_min
    dsimp only [X', Y]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨⟨K₁, hK₁_pos, K₂, hK₂_pos, T₁, hT₁_pos, hX_rate⟩,
      ⟨K₃, hK₃_pos, K₄, hK₄_pos, T₂, hT₂_pos, hY_rate⟩⟩ :=
    lem_ODI_2 hα0 hα1 hW'.1 hW'.2.1 hA hc_hi_ge hX_pos hX_deriv (fun s hs ↦ (hY_all s hs).1)
      (fun s hs ↦ (hX_bounds s hs).1) (fun s hs ↦ (hX_bounds s hs).2)
      (fun s hs ↦ (hY_all s hs).2.1) (fun s hs ↦ (hY_all s hs).2.2)
  set T : ℝ := max (2 * t₀) (max (t₀ + T₁) (t₀ + T₂))
  have hT_ge1 : 1 ≤ T := le_trans (by linarith) (le_max_left _ _)
  set pX : ℝ := -(1 / α)
  set pY : ℝ := -(1 / α - 1)
  have hpX_neg : pX ≤ 0 := by
    dsimp only [pX]; have : 0 < 1 / α := div_pos zero_lt_one hα0; linarith
  have hpY_neg : pY ≤ 0 := by
    dsimp only [pY]; have : 1 < 1 / α := (one_lt_div hα0).mpr hα1; linarith
  set C₁ : ℝ := K₂ * (1 / 2 : ℝ) ^ pX
  set C₂ : ℝ := K₄ * (1 / 2 : ℝ) ^ pY
  have hC₁_pos : 0 < C₁ := mul_pos hK₂_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hC₂_pos : 0 < C₂ := mul_pos hK₄_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set C₃ : ℝ := C₂ + c_hi * C₁ ^ (1 - α)
  have hC₃_pos : 0 < C₃ := add_pos hC₂_pos
    (mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hB) h1α)
      (Real.rpow_pos_of_pos hC₁_pos _))
  refine ⟨T, hT_ge1, K₁, hK₁_pos, C₁, hC₁_pos, K₃, hK₃_pos, C₂, hC₂_pos, C₃, hC₃_pos,
    fun t ht ↦ ?_⟩
  have ht_2t₀ : 2 * t₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht_T₁ : T₁ ≤ t - t₀ := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right (2 * t₀) _)) ht
    linarith
  have ht_T₂ : T₂ ≤ t - t₀ := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right (2 * t₀) _)) ht
    linarith
  have ht_nn : 0 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hsub_pos : 0 < t - t₀ := by linarith
  have hsub_ge_half : t / 2 ≤ t - t₀ := by linarith
  have hsub_le : t - t₀ ≤ t := by linarith
  have hsub_add : t - t₀ + t₀ = t := sub_add_cancel t t₀
  obtain ⟨hX_lo_s, hX_hi_s⟩ := hX_rate (t - t₀) ht_T₁
  obtain ⟨hY_lo_s, hY_hi_s⟩ := hY_rate (t - t₀) ht_T₂
  have hX_eq : X (t - t₀) = Metric.diam (η t '' S) := by
    dsimp only [X]; rw [hsub_add, hdiam_η t ht_nn]
  have hY_eq : Y (t - t₀) = Metric.diam (ω t '' S) := by
    dsimp only [Y]; rw [hsub_add, hdiam_ω t ht_nn]
  rw [hX_eq] at hX_lo_s hX_hi_s
  rw [hY_eq] at hY_lo_s hY_hi_s
  have hpowX_lo : t ^ pX ≤ (t - t₀) ^ pX := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le hpX_neg
  have hpowX_hi : (t - t₀) ^ pX ≤ (1 / 2 : ℝ) ^ pX * t ^ pX := by
    calc (t - t₀) ^ pX ≤ (t / 2) ^ pX :=
          Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) hsub_ge_half hpX_neg
      _ = ((1 / 2 : ℝ) * t) ^ pX := by congr 1; ring
      _ = (1 / 2 : ℝ) ^ pX * t ^ pX := Real.mul_rpow (by norm_num) ht_pos.le
  have hpowY_lo : t ^ pY ≤ (t - t₀) ^ pY := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le hpY_neg
  have hpowY_hi : (t - t₀) ^ pY ≤ (1 / 2 : ℝ) ^ pY * t ^ pY := by
    calc (t - t₀) ^ pY ≤ (t / 2) ^ pY :=
          Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) hsub_ge_half hpY_neg
      _ = ((1 / 2 : ℝ) * t) ^ pY := by congr 1; ring
      _ = (1 / 2 : ℝ) ^ pY * t ^ pY := Real.mul_rpow (by norm_num) ht_pos.le
  have hDη_lo : K₁ * t ^ pX ≤ Metric.diam (η t '' S) :=
    (mul_le_mul_of_nonneg_left hpowX_lo hK₁_pos.le).trans hX_lo_s
  have hDη_hi : Metric.diam (η t '' S) ≤ C₁ * t ^ pX := by
    calc Metric.diam (η t '' S) ≤ K₂ * (t - t₀) ^ pX := hX_hi_s
      _ ≤ K₂ * ((1 / 2 : ℝ) ^ pX * t ^ pX) := mul_le_mul_of_nonneg_left hpowX_hi hK₂_pos.le
      _ = C₁ * t ^ pX := by dsimp only [C₁]; ring
  have hDω_lo : K₃ * t ^ pY ≤ Metric.diam (ω t '' S) :=
    (mul_le_mul_of_nonneg_left hpowY_lo hK₃_pos.le).trans hY_lo_s
  have hDω_hi : Metric.diam (ω t '' S) ≤ C₂ * t ^ pY := by
    calc Metric.diam (ω t '' S) ≤ K₄ * (t - t₀) ^ pY := hY_hi_s
      _ ≤ K₄ * ((1 / 2 : ℝ) ^ pY * t ^ pY) := mul_le_mul_of_nonneg_left hpowY_hi hK₄_pos.le
      _ = C₂ * t ^ pY := by dsimp only [C₂]; ring
  refine ⟨hDη_lo, hDη_hi, hDω_lo, hDω_hi, ?_⟩
  have hDR : Metric.diam (η t '' S) ≤ R := ht₀_small t (by linarith)
  have hψ_ub : psiPrimitive φ (Metric.diam (η t '' S) / 2) ≤
      (B / (1 - α)) * (Metric.diam (η t '' S) / 2) ^ (1 - α) :=
    psiPrimitive_le_rpow_of_le hφ hα1 (fun r hr ↦ (hbound r hr).2)
      ⟨div_nonneg Metric.diam_nonneg (by norm_num), by linarith⟩
  have h2_psi : 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2) ≤
      c_hi * Metric.diam (η t '' S) ^ (1 - α) := by
    have halg : 2 * ((B / (1 - α)) * (Metric.diam (η t '' S) / 2) ^ (1 - α)) =
        c_hi * Metric.diam (η t '' S) ^ (1 - α) := by
      rw [Real.div_rpow Metric.diam_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2pow : (2 : ℝ) ^ α = 2 / (2 : ℝ) ^ (1 - α) := by
        have hsub := Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (1 - α)
        rwa [show (1 : ℝ) - (1 - α) = α by ring, Real.rpow_one] at hsub
      dsimp only [c_hi]
      rw [h2pow]
      ring
    linarith
  have hpow_conv : (C₁ * t ^ pX) ^ (1 - α) = C₁ ^ (1 - α) * t ^ pY := by
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
    congr 2
    dsimp only [pX, pY]
    field_simp [hα0.ne']
  have hDη_pow : Metric.diam (η t '' S) ^ (1 - α) ≤ C₁ ^ (1 - α) * t ^ pY := by
    rw [← hpow_conv]
    exact Real.rpow_le_rpow Metric.diam_nonneg hDη_hi h1α.le
  have hc_hi_nn : 0 ≤ c_hi :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hB.le) h1α.le
  calc Metric.diam (v t '' S)
      ≤ Metric.diam (ω t '' S) + 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2) :=
        diam_v_le_diam_auxOmega_add_psiPrimitive h hcomp hφ ht_nn
    _ ≤ C₂ * t ^ pY + c_hi * Metric.diam (η t '' S) ^ (1 - α) := add_le_add hDω_hi h2_psi
    _ ≤ C₂ * t ^ pY + c_hi * (C₁ ^ (1 - α) * t ^ pY) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hDη_pow hc_hi_nn) _
    _ = C₃ * t ^ pY := by dsimp only [C₃]; ring

/-! ### Theorem 1.1(i): Eulerian exponential decay -/

/-- For a compactly supported global classical 1D Euler--alignment solution with an odd
`(λ, Λ)`-convex interaction force `W'` and a locally bounded communication weight
`0 < ψ_m ≤ φ(r) ≤ ψ_M` on `(0, R]`, the center of mass moves linearly as
`η_c(t) = η_c(0) + t u_∞` and `W_∞(ρ(t), δ_{η_c(t)}) + ‖u(t, ·) - u_∞‖_{L^∞(ρ(t))}` decays
exponentially fast on `[0, ∞)`. -/
theorem thm_1_1_i {W' φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {lam Lam R ψ_m ψ_M : ℝ}
    (h : IsClassicalEulerAlignment1D W' φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hW : IsLambdaLambdaConvex1D W' lam Lam)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hR : 0 < R) (hψm : 0 < ψ_m) (hψmM : ψ_m ≤ ψ_M)
    (hbound : ∀ r ∈ Ioc 0 R, ψ_m ≤ φ r ∧ φ r ≤ ψ_M) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    (∀ t ≥ 0, η_c t = centerOfMass (μ 0) + t * u_inf) ∧
      ∃ C > 0, ∃ γ > 0, ∀ t ≥ 0,
        TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) +
          eLpNorm (fun z ↦ u t z - u_inf) ∞ (μ t) ≤
            ENNReal.ofReal (C * Real.exp (-γ * t)) := by
  intro μ η_c u_inf
  have hW'_loc : LocallyIntegrable W' volume :=
    locallyIntegrable_of_isLambdaConvex1D hW.isLambdaConvex1D
  obtain ⟨η, hlag, hmap, _, _, _, _⟩ := h.exists_lagrangian hcomp hφ hW'_loc
  obtain ⟨_, _, C₂, hC₂_pos, C₃, hC₃_pos, hdecay⟩ :=
    prop_4_1_i hlag hcomp hφ hW hR hψm hψmM hbound
  set γ : ℝ := min ψ_m (lam / ψ_M)
  have hW' := (isLambdaLambdaConvex1D_iff W' lam Lam).mp hW
  have hγ_pos : 0 < γ := lt_min hψm (div_pos hW'.1 (hψm.trans_le hψmM))
  refine ⟨fun t ht ↦ (eulerian_bounds_from_lagrangian h hcomp hφ hW.isLambdaConvex1D hW'_odd
      hmap hlag ht).1,
    C₂ + C₃, add_pos hC₂_pos hC₃_pos, γ, hγ_pos, fun t ht ↦ ?_⟩
  obtain ⟨_, _, hW_hi, hvel⟩ := eulerian_bounds_from_lagrangian h hcomp hφ hW.isLambdaConvex1D
    hW'_odd hmap hlag ht
  obtain ⟨_, hsum_ub, hv_ub⟩ := hdecay t ht
  have hDη_ub : Metric.diam (η t '' (μ 0).support) ≤ C₂ * Real.exp (-γ * t) :=
    le_trans (le_add_of_nonneg_right Metric.diam_nonneg) hsum_ub
  calc TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) +
        eLpNorm (fun z ↦ u t z - u_inf) ∞ (μ t)
      ≤ ENNReal.ofReal (Metric.diam (η t '' (μ 0).support)) +
        ENNReal.ofReal (Metric.diam ((fun x ↦ u t (η t x)) '' (μ 0).support)) :=
          add_le_add hW_hi hvel
    _ ≤ ENNReal.ofReal (C₂ * Real.exp (-γ * t)) + ENNReal.ofReal (C₃ * Real.exp (-γ * t)) :=
          add_le_add (ENNReal.ofReal_le_ofReal hDη_ub) (ENNReal.ofReal_le_ofReal hv_ub)
    _ = ENNReal.ofReal ((C₂ + C₃) * Real.exp (-γ * t)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₂_pos.le (Real.exp_pos _).le)
            (mul_nonneg hC₃_pos.le (Real.exp_pos _).le), add_mul]

/-! ### Theorem 1.1(ii): Eulerian sharp algebraic decay -/

/-- For a compactly supported global classical 1D Euler--alignment solution with an odd
`(λ, Λ)`-convex interaction force `W'` and a weakly singular communication weight satisfying
`A r^{-α} ≤ φ(r) ≤ B r^{-α}` on `(0, R]` with `α ∈ (0, 1)`, the center of mass moves linearly as
`η_c(t) = η_c(0) + t u_∞` and `W_∞(ρ(t), δ_{η_c(t)}) = Θ(t^{-1/α})`,
`‖u(t, ·) - u_∞‖_{L^∞(ρ(t))} = O(t^{-(1/α - 1)})`. -/
theorem thm_1_1_ii {W' φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {lam Lam α R A B : ℝ}
    (h : IsClassicalEulerAlignment1D W' φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hW : IsLambdaLambdaConvex1D W' lam Lam)
    (hW'_odd : ∀ r, W' (-r) = -W' r) (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ r ∈ Ioc 0 R, A * r ^ (-α) ≤ φ r ∧ φ r ≤ B * r ^ (-α)) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    (∀ t ≥ 0, η_c t = centerOfMass (μ 0) + t * u_inf) ∧
      ∃ T ≥ (1 : ℝ), ∃ c₁ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ T,
        ENNReal.ofReal (c₁ * t ^ (-(1 / α))) ≤
            TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) ∧
          TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) ≤
            ENNReal.ofReal (C₁ * t ^ (-(1 / α))) ∧
          eLpNorm (fun z ↦ u t z - u_inf) ∞ (μ t) ≤
            ENNReal.ofReal (C₂ * t ^ (-(1 / α - 1))) := by
  intro μ η_c u_inf
  have hW'_loc : LocallyIntegrable W' volume :=
    locallyIntegrable_of_isLambdaConvex1D hW.isLambdaConvex1D
  obtain ⟨η, hlag, hmap, _, _, _, _⟩ := h.exists_lagrangian hcomp hφ hW'_loc
  obtain ⟨T, hT_ge1, k₁, hk₁_pos, K₁, hK₁_pos, _, _, _, _, K₃, hK₃_pos, hdecay⟩ :=
    prop_4_1_ii hlag hcomp hφ hW hα0 hα1 hR hA hAB hbound
  refine ⟨fun t ht ↦ (eulerian_bounds_from_lagrangian h hcomp hφ hW.isLambdaConvex1D hW'_odd
      hmap hlag ht).1,
    T, hT_ge1, k₁ / 2, half_pos hk₁_pos, K₁, hK₁_pos, K₃, hK₃_pos, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := by linarith
  obtain ⟨_, hW_lo, hW_hi, hvel⟩ := eulerian_bounds_from_lagrangian h hcomp hφ hW.isLambdaConvex1D
    hW'_odd hmap hlag ht_nn
  obtain ⟨hDη_lo, hDη_hi, _, _, hDv_hi⟩ := hdecay t ht
  refine ⟨?_, hW_hi.trans (ENNReal.ofReal_le_ofReal hDη_hi),
    hvel.trans (ENNReal.ofReal_le_ofReal hDv_hi)⟩
  have hhalf_eq : ENNReal.ofReal (k₁ / 2 * t ^ (-(1 / α))) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (k₁ * t ^ (-(1 / α))) := by
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by simp
    rw [h12, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ENNReal.ofReal (k₁ / 2 * t ^ (-(1 / α)))
      = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (k₁ * t ^ (-(1 / α))) := hhalf_eq
    _ ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Metric.diam (η t '' (μ 0).support)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hDη_lo) _
    _ ≤ TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) := hW_lo

/-! ### Remark 1.2: qualitative Eulerian convergence under `λ`-convexity -/

/-- Under one-sided `λ`-convexity of an odd interaction force `W'` and any locally integrable
radial communication weight `φ`, the Eulerian observables satisfy
`W_∞(ρ(t), δ_{η_c(t)}) + ‖u(t, ·) - u_∞‖_{L^∞(ρ(t))} → 0` as `t → ∞`. -/
theorem remark_1_2 {W' φ : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} {lam : ℝ}
    (h : IsClassicalEulerAlignment1D W' φ ρ u) (hcomp : HasCompactSupport (ρ 0))
    (hφ : IsCommWeight1D φ) (hW : IsLambdaConvex1D W' lam) (hW'_odd : ∀ r, W' (-r) = -W' r) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    Tendsto (fun t ↦
      TauCeti.wassersteinEDist ∞ (μ t) (Measure.dirac (η_c t)) +
        eLpNorm (fun z ↦ u t z - u_inf) ∞ (μ t)) atTop (𝓝 0) := by
  intro μ η_c u_inf
  have hW'_loc : LocallyIntegrable W' volume := locallyIntegrable_of_isLambdaConvex1D hW
  obtain ⟨η, hlag, hmap, _, _, _, _⟩ := h.exists_lagrangian hcomp hφ hW'_loc
  obtain ⟨_, hDη_lim, _, hDv_lim⟩ := prop_1dlc_0_i hlag hcomp hφ hW
  have hsum_lim : Tendsto (fun t ↦
      ENNReal.ofReal (Metric.diam (η t '' (μ 0).support)) +
        ENNReal.ofReal (Metric.diam ((fun x ↦ u t (η t x)) '' (μ 0).support)))
      atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun t ↦ ENNReal.ofReal (Metric.diam (η t '' (μ 0).support))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hDη_lim
    have h2 : Tendsto
        (fun t ↦ ENNReal.ofReal (Metric.diam ((fun x ↦ u t (η t x)) '' (μ 0).support)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hDv_lim
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  obtain ⟨_, _, hW_hi, hvel⟩ := eulerian_bounds_from_lagrangian h hcomp hφ hW hW'_odd hmap hlag ht
  exact add_le_add hW_hi hvel

end Papers.arxiv_2510_14123

end
