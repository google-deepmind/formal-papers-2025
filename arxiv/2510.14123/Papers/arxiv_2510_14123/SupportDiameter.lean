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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_14123.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.OrderClosed
import Papers.arxiv_2510_14123.LagrangianBridge1D
import Papers.arxiv_2510_14123.ODEBounds
import Papers.arxiv_2510_14123.PrimitiveEstimates
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# Uniform-in-Time Bounds for the 1D Support Diameter

Formalization of Section 3 (`arXiv:2510.14123`) of José A. Carrillo, Young-Pil Choi, Dowan Koo,
and Oliver Tse, *Exponential and algebraic decay in Euler--alignment system with nonlocal
interaction forces*, establishing qualitative decay of the spatial, auxiliary-velocity, and
velocity support diameters for `λ`-convex interaction potentials and a uniform-in-time spatial
diameter bound for the repulsive--attractive Coulomb--quadratic potential.

## Main declarations

- `diam_eq_sSup_sub_sInf_of_monotone`: diameter of the image of a compact nonempty real set under
  a monotone function equals the endpoint difference `f (sSup S) - f (sInf S)`.
- `diam_v_le_diam_auxOmega_add_psiPrimitive`: velocity diameter estimate `(3.6)`
  `D_v(t) ≤ D_ω(t) + 2 Ψ(D_η(t) / 2)`.
- `IsLagrangianSol1D.strictMonoOn_auxOmega_of_isLambdaConvex1D`: strict monotonicity of
  `x ↦ ω(t, x)` on `supp(ρ₀)` for every `t ≥ 0` under `λ`-convexity.
- `IsLagrangianSol1D.extreme_points_diam`: endpoint diameter identities for `η(t, ·)` (and
  `ω(t, ·)` under `λ`-convexity) at `x_max = sSup S` and `x_min = sInf S`.
- `prop_1dlc_0_i`: Proposition 3.1(i) — explicit quadratic Lyapunov bound and qualitative decay
  `D_η(t), D_ω(t), D_v(t) → 0` as `t → ∞` for `λ`-convex potentials.
- `prop_1dlc_0_ii`: Proposition 3.1(ii) — uniform-in-time diameter bound for the 1D
  Coulomb--quadratic potential `W'(x) = x - sgn(x)`.

## Source correspondence (`arXiv:2510.14123`, `LT_hydro_final_v2.tex`)

- Equation `(3.6)`: `diam_v_le_diam_auxOmega_add_psiPrimitive`.
- Proposition 3.1(i) (`LT_hydro_final_v2.tex:1038-1051`): `prop_1dlc_0_i`.
- Proposition 3.1(ii) (`LT_hydro_final_v2.tex:1038-1051`): `prop_1dlc_0_ii`.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal helpers -/

private lemma ae_mem_support' {μ : Measure ℝ} : ∀ᵐ x ∂μ, x ∈ μ.support :=
  Measure.support_mem_ae

private lemma integrable_psiPrimitive_eta_sub {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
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
    (ae_mem_support'.mono fun z hz ↦ (hM z hz).trans (le_max_left _ _))

private lemma integral_psiPrimitive_sub_bounds {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {t x y : ℝ} (ht : 0 ≤ t) (hyx : y < x) :
    0 ≤ ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
        ∂(densityMeasure ρ₀) ∧
      ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
        ∂(densityMeasure ρ₀) ≤ 2 * psiPrimitive φ ((η t x - η t y) / 2) := by
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hint_sub : Integrable
      (fun z ↦ psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
      (densityMeasure ρ₀) :=
    (integrable_psiPrimitive_eta_sub h hcomp hφ t x).sub
      (integrable_psiPrimitive_eta_sub h hcomp hφ t y)
  constructor
  · exact integral_nonneg fun z ↦ sub_nonneg.mpr
      (psiPrimitive_mono hφ (by linarith [h.strictMono_eta ht hyx]))
  · calc ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
            ∂(densityMeasure ρ₀)
        ≤ ∫ _, 2 * psiPrimitive φ ((η t x - η t y) / 2) ∂(densityMeasure ρ₀) :=
          integral_mono hint_sub (integrable_const _) fun z ↦
            lem_psi_upper hφ (h.strictMono_eta ht) hyx
      _ = 2 * psiPrimitive φ ((η t x - η t y) / 2) := by
          rw [integral_const, probReal_univ, one_smul]

private lemma auxOmega_sub_eq_v_sub_add_integral {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (t x y : ℝ) :
    auxOmega φ (densityMeasure ρ₀) η v t x - auxOmega φ (densityMeasure ρ₀) η v t y =
      (v t x - v t y) +
        ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
          ∂(densityMeasure ρ₀) := by
  simp only [auxOmega_apply]
  rw [integral_sub (integrable_psiPrimitive_eta_sub h hcomp hφ t x)
    (integrable_psiPrimitive_eta_sub h hcomp hφ t y)]
  ring

private lemma continuous_auxOmega_space {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (t : ℝ) :
    Continuous (auxOmega φ (densityMeasure ρ₀) η v t) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hηt : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hvt : Continuous (v t) := h.v_cont.comp (continuous_const.prodMk continuous_id)
  have hΨ : Continuous (psiPrimitive φ) := psiPrimitive_continuous hφ
  have hF_cont : Continuous fun p : ℝ × ℝ ↦ psiPrimitive φ (η t p.1 - η t p.2) :=
    hΨ.comp ((hηt.comp continuous_fst).sub (hηt.comp continuous_snd))
  have hint_cont : Continuous fun x ↦ ∫ z, psiPrimitive φ (η t x - η t z) ∂μ₀ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod hS).exists_bound_of_continuousOn
      hF_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ max M 0)
      (.of_forall fun x ↦ (hΨ.comp (continuous_const.sub hηt)).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun z ↦
        (hΨ.comp (hηt.sub continuous_const)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    exact ae_mem_support'.mono fun z hz ↦ (hM (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)
  rw [auxOmega_def]
  exact hvt.add hint_cont

private lemma eta_sub_hasDerivAt {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    HasDerivAt (fun s ↦ η s x - η s y) (v t x - v t y) t :=
  (h.hasDerivAt_eta t ht x).sub (h.hasDerivAt_eta t ht y)

private lemma hasDerivAt_shift {g : ℝ → ℝ} {g' t ε : ℝ} (hg : HasDerivAt g g' (t + ε)) :
    HasDerivAt (fun s ↦ g (s + ε)) g' t := by
  have h1 := hg.comp t ((hasDerivAt_id t).add_const ε)
  rw [mul_one] at h1
  exact h1

private lemma isLambdaConvex1D_auxOmega_sub_deriv_le {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    {lam : ℝ} (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) (hW : IsLambdaConvex1D W' lam) {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ (densityMeasure ρ₀).support) (hy : y ∈ (densityMeasure ρ₀).support)
    (hyx : y < x) :
    HasDerivAt (fun s ↦ auxOmega φ (densityMeasure ρ₀) η v s x -
        auxOmega φ (densityMeasure ρ₀) η v s y)
      (-(∫ z, W' (η t x - η t z) ∂(densityMeasure ρ₀)) -
        -(∫ z, W' (η t y - η t z) ∂(densityMeasure ρ₀))) t ∧
      -(∫ z, W' (η t x - η t z) ∂(densityMeasure ρ₀)) -
        -(∫ z, W' (η t y - η t z) ∂(densityMeasure ρ₀)) ≤ -lam * (η t x - η t y) := by
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have hS := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hW' := (isLambdaConvex1D_iff W' lam).mp hW
  have hd := (h.hasDerivAt_auxOmega hcomp hφ ht hx).sub (h.hasDerivAt_auxOmega hcomp hφ ht hy)
  refine ⟨hd, ?_⟩
  have hW_mono : Monotone W' := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hpos := mul_pos hW'.1 (sub_pos.mpr hlt)
      linarith [hW'.2 b a hlt]
  have hW_int : ∀ u : ℝ, Integrable (fun z ↦ W' (η t u - η t z)) μ₀ := fun u ↦ by
    have hηt : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
    have hmeas : Measurable fun z ↦ W' (η t u - η t z) :=
      hW_mono.measurable.comp (measurable_const.sub hηt.measurable)
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
      (continuous_const.sub hηt).continuousOn
    set B : ℝ := max (|W' (-max M 0)|) (|W' (max M 0)|)
    refine Integrable.mono' (integrable_const B) hmeas.aestronglyMeasurable
      (ae_mem_support'.mono fun z hz ↦ ?_)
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
  have hsub : -(∫ z, W' (η t x - η t z) ∂μ₀) - -(∫ z, W' (η t y - η t z) ∂μ₀) =
      -(∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀) := by
    rw [integral_sub (hW_int x) (hW_int y)]
    ring
  rw [hsub]
  have hge : lam * (η t x - η t y) ≤ ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀ := by
    calc lam * (η t x - η t y)
        = ∫ _, lam * (η t x - η t y) ∂μ₀ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ z, (W' (η t x - η t z) - W' (η t y - η t z)) ∂μ₀ := by
          refine integral_mono (integrable_const _) ((hW_int x).sub (hW_int y)) fun z ↦ ?_
          have hlt : η t y - η t z < η t x - η t z := by linarith [h.strictMono_eta ht.le hyx]
          simpa [sub_sub_sub_cancel_right] using hW'.2 (η t x - η t z) (η t y - η t z) hlt
  linarith

/-! ### Monotone diameter identity and velocity diameter bound -/

/-- For a compact nonempty set `S ⊆ ℝ` and a map `f : ℝ → ℝ` that is monotone on `S`, the metric
diameter of `f '' S` equals `f (sSup S) - f (sInf S)`. -/
theorem diam_eq_sSup_sub_sInf_of_monotone {S : Set ℝ} {f : ℝ → ℝ}
    (hS : IsCompact S) (hne : S.Nonempty) (hf : MonotoneOn f S) :
    Metric.diam (f '' S) = f (sSup S) - f (sInf S) := by
  have hmax : sSup S ∈ S := hS.isClosed.csSup_mem hne hS.bddAbove
  have hmin : sInf S ∈ S := hS.isClosed.csInf_mem hne hS.bddBelow
  have hle_ends : sInf S ≤ sSup S := csInf_le hS.bddBelow hmax
  have hnonneg : 0 ≤ f (sSup S) - f (sInf S) := sub_nonneg.mpr (hf hmin hmax hle_ends)
  have hbdd : Bornology.IsBounded (f '' S) := by
    rw [Metric.isBounded_iff]
    refine ⟨f (sSup S) - f (sInf S), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx_lo : f (sInf S) ≤ f x := hf hmin hx (csInf_le hS.bddBelow hx)
    have hx_hi : f x ≤ f (sSup S) := hf hx hmax (le_csSup hS.bddAbove hx)
    have hy_lo : f (sInf S) ≤ f y := hf hmin hy (csInf_le hS.bddBelow hy)
    have hy_hi : f y ≤ f (sSup S) := hf hy hmax (le_csSup hS.bddAbove hy)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hnonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx_lo : f (sInf S) ≤ f x := hf hmin hx (csInf_le hS.bddBelow hx)
    have hx_hi : f x ≤ f (sSup S) := hf hx hmax (le_csSup hS.bddAbove hx)
    have hy_lo : f (sInf S) ≤ f y := hf hmin hy (csInf_le hS.bddBelow hy)
    have hy_hi : f y ≤ f (sSup S) := hf hy hmax (le_csSup hS.bddAbove hy)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  · calc f (sSup S) - f (sInf S)
        ≤ |f (sSup S) - f (sInf S)| := le_abs_self _
      _ = dist (f (sSup S)) (f (sInf S)) := (Real.dist_eq _ _).symm
      _ ≤ Metric.diam (f '' S) := Metric.dist_le_diam_of_mem hbdd ⟨_, hmax, rfl⟩ ⟨_, hmin, rfl⟩

/-- Velocity diameter estimate: for any compactly supported 1D Lagrangian solution and `t ≥ 0`,
`D_v(t) ≤ D_ω(t) + 2 Ψ(D_η(t) / 2)`. -/
theorem diam_v_le_diam_auxOmega_add_psiPrimitive {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    {t : ℝ} (ht : 0 ≤ t) :
    Metric.diam (v t '' (densityMeasure ρ₀).support) ≤
      Metric.diam (auxOmega φ (densityMeasure ρ₀) η v t '' (densityMeasure ρ₀).support) +
        2 * psiPrimitive φ (Metric.diam (η t '' (densityMeasure ρ₀).support) / 2) := by
  set S : Set ℝ := (densityMeasure ρ₀).support
  set ω := auxOmega φ (densityMeasure ρ₀) η v
  have hS : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hηt : Continuous (η t) := h.eta_cont.comp (continuous_const.prodMk continuous_id)
  have hωt : Continuous (ω t) := continuous_auxOmega_space h hcomp hφ t
  have hη_bdd : Bornology.IsBounded (η t '' S) := (hS.image hηt).isBounded
  have hω_bdd : Bornology.IsBounded (ω t '' S) := (hS.image hωt).isBounded
  have hrhs_nn :
      0 ≤ Metric.diam (ω t '' S) + 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2) :=
    add_nonneg Metric.diam_nonneg (mul_nonneg (by norm_num)
      (psiPrimitive_nonneg hφ (div_nonneg Metric.diam_nonneg (by norm_num))))
  refine Metric.diam_le_of_forall_dist_le hrhs_nn ?_
  have hpair : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → |v t x - v t y| ≤
      Metric.diam (ω t '' S) + 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2) :=
    fun x hx y hy hyx ↦ by
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · simpa using hrhs_nn
      · have heq := auxOmega_sub_eq_v_sub_add_integral h hcomp hφ t x y
        obtain ⟨hI_nn, hI_ub⟩ := integral_psiPrimitive_sub_bounds h hcomp hφ ht hlt
        have hη_dist : η t x - η t y ≤ Metric.diam (η t '' S) := by
          calc η t x - η t y ≤ |η t x - η t y| := le_abs_self _
            _ = dist (η t x) (η t y) := (Real.dist_eq _ _).symm
            _ ≤ Metric.diam (η t '' S) :=
                Metric.dist_le_diam_of_mem hη_bdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        have hΨ_le : psiPrimitive φ ((η t x - η t y) / 2) ≤
            psiPrimitive φ (Metric.diam (η t '' S) / 2) :=
          psiPrimitive_mono hφ (by linarith)
        have hω_dist : |ω t x - ω t y| ≤ Metric.diam (ω t '' S) := by
          simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hω_bdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        have hv_eq : v t x - v t y = (ω t x - ω t y) -
            ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
              ∂(densityMeasure ρ₀) := by
          linarith
        rw [hv_eq]
        calc |(ω t x - ω t y) -
              ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
                ∂(densityMeasure ρ₀)|
            ≤ |ω t x - ω t y| +
              |∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
                ∂(densityMeasure ρ₀)| := abs_sub _ _
          _ = |ω t x - ω t y| +
              ∫ z, (psiPrimitive φ (η t x - η t z) - psiPrimitive φ (η t y - η t z))
                ∂(densityMeasure ρ₀) := by rw [abs_of_nonneg hI_nn]
          _ ≤ Metric.diam (ω t '' S) + 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2) := by
              linarith
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  rcases le_total y x with hyx | hxy
  · exact hpair x hx y hy hyx
  · rw [abs_sub_comm]
    exact hpair y hy x hx hxy

/-! ### Strict monotonicity of `ω` and endpoint diameter identities -/

private lemma shifted_pair_odis {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {lam ε : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaConvex1D W' lam) (hε : 0 < ε)
    {x y : ℝ} (hx : x ∈ (densityMeasure ρ₀).support) (hy : y ∈ (densityMeasure ρ₀).support)
    (hyx : y < x) :
    let X := fun s ↦ η (s + ε) x - η (s + ε) y
    let Y := fun s ↦ auxOmega φ (densityMeasure ρ₀) η v (s + ε) x -
      auxOmega φ (densityMeasure ρ₀) η v (s + ε) y
    (StrictAntiOn Y (Ici 0) ∧ ∀ s ≥ 0, 0 < Y s) ∧
      Tendsto X atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 0) ∧
      ∀ s ≥ 0, lam * X s ^ 2 + Y s ^ 2 ≤ lam * X 0 ^ 2 + Y 0 ^ 2 := by
  intro X Y
  have hW' := (isLambdaConvex1D_iff W' lam).mp hW
  have hX_pos : ∀ s ≥ 0, 0 < X s := fun s hs ↦ sub_pos.mpr (h.strictMono_eta (by linarith) hyx)
  have hX_deriv : ∀ s ≥ 0, HasDerivAt X (v (s + ε) x - v (s + ε) y) s := fun s hs ↦
    hasDerivAt_shift (eta_sub_hasDerivAt h (by linarith) x y)
  let Y' : ℝ → ℝ := fun s ↦
    -(∫ z, W' (η (s + ε) x - η (s + ε) z) ∂(densityMeasure ρ₀)) -
      -(∫ z, W' (η (s + ε) y - η (s + ε) z) ∂(densityMeasure ρ₀))
  have hY_deriv : ∀ s ≥ 0, HasDerivAt Y (Y' s) s := fun s hs ↦
    hasDerivAt_shift (isLambdaConvex1D_auxOmega_sub_deriv_le h hcomp hφ hW
      (t := s + ε) (by linarith) hx hy hyx).1
  have hY_ub : ∀ s ≥ 0, Y' s ≤ -lam * X s := fun s hs ↦
    (isLambdaConvex1D_auxOmega_sub_deriv_le h hcomp hφ hW
      (t := s + ε) (by linarith) hx hy hyx).2
  have hX_ub : ∀ s ≥ 0, v (s + ε) x - v (s + ε) y ≤ Y s := fun s hs ↦ by
    have heq := auxOmega_sub_eq_v_sub_add_integral h hcomp hφ (s + ε) x y
    have hnn := (integral_psiPrimitive_sub_bounds h hcomp hφ (t := s + ε) (by linarith) hyx).1
    dsimp only [Y]
    linarith
  have hX_lb : ∀ s ≥ 0, (1 : ℝ) * (Y s - 2 * psiPrimitive φ (X s / 2)) ≤
      v (s + ε) x - v (s + ε) y := fun s hs ↦ by
    have heq := auxOmega_sub_eq_v_sub_add_integral h hcomp hφ (s + ε) x y
    have hub := (integral_psiPrimitive_sub_bounds h hcomp hφ (t := s + ε) (by linarith) hyx).2
    dsimp only [X, Y]
    linarith
  have hf_mono : MonotoneOn (fun r ↦ 2 * psiPrimitive φ (r / 2)) (Ici 0) := fun a _ b _ hab ↦
    mul_le_mul_of_nonneg_left (psiPrimitive_mono hφ (by linarith)) (by norm_num)
  have hf_cont : ContinuousOn (fun r ↦ 2 * psiPrimitive φ (r / 2)) (Ici 0) :=
    (continuous_const.mul
      ((psiPrimitive_continuous hφ).comp (continuous_id.div_const 2))).continuousOn
  have hf0 : 2 * psiPrimitive φ (0 / 2) = 0 := by rw [zero_div, psiPrimitive_zero, mul_zero]
  have hbasic := lem_1dlc_basic (κ := 1) (f := fun r ↦ 2 * psiPrimitive φ (r / 2))
    zero_le_one hW'.1 hf_mono hf_cont hf0 hX_pos hX_deriv hY_deriv hX_lb hX_ub hY_ub
  have hlyap := lem_1dlc_lyapunov_bound hW'.1 (fun s hs ↦ (hX_pos s hs).le)
    (fun s hs ↦ (hbasic.1.2 s hs).le) hX_deriv hY_deriv hX_ub hY_ub
  exact ⟨hbasic.1, hbasic.2.1, hbasic.2.2 zero_lt_one, hlyap⟩

/-- Under `λ`-convexity of `W'`, the auxiliary velocity `x ↦ ω(t, x)` is strictly increasing on
`supp(ρ₀)` for every `t ≥ 0`. -/
theorem IsLagrangianSol1D.strictMonoOn_auxOmega_of_isLambdaConvex1D {W' φ ρ₀ : ℝ → ℝ}
    {η v : ℝ → ℝ → ℝ} {lam : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaConvex1D W' lam) {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (auxOmega φ (densityMeasure ρ₀) η v t) (densityMeasure ρ₀).support := by
  intro y hy x hx hyx
  set ω := auxOmega φ (densityMeasure ρ₀) η v
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h1 := shifted_pair_odis h hcomp hφ hW (ε := 1) zero_lt_one hx hy hyx
    have hpos1 : 0 < ω 1 x - ω 1 y := by
      have h0 := h1.1.2 0 le_rfl
      dsimp only at h0
      rwa [zero_add] at h0
    have hanti : AntitoneOn (fun s ↦ ω s x - ω s y) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact ((h.continuousOn_auxOmega hcomp hφ hx).sub
          (h.continuousOn_auxOmega hcomp hφ hy)).mono Icc_subset_Ici_self
      · intro s hs
        rw [interior_Icc] at hs
        have hd := (isLambdaConvex1D_auxOmega_sub_deriv_le h hcomp hφ hW hs.1 hx hy hyx).1
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨hd, hle⟩ := isLambdaConvex1D_auxOmega_sub_deriv_le h hcomp hφ hW hs.1 hx hy hyx
        rw [hd.deriv]
        have hW' := (isLambdaConvex1D_iff W' lam).mp hW
        nlinarith [h.strictMono_eta hs.1.le hyx, hW'.1]
    have hge : ω 1 x - ω 1 y ≤ ω 0 x - ω 0 y := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
    linarith
  · have hε := shifted_pair_odis h hcomp hφ hW (ε := t / 2) (half_pos ht_pos) hx hy hyx
    have hpos := hε.1.2 (t / 2) (half_pos ht_pos).le
    dsimp only at hpos
    have heq : t / 2 + t / 2 = t := by ring
    rw [heq] at hpos
    linarith

/-- Endpoint diameter identities on `S = supp(ρ₀)`: `x_min = sInf S` and `x_max = sSup S` lie in
`S` with `x_min < x_max`, `diam(η(t, S)) = η(t, x_max) - η(t, x_min)` for all `t ≥ 0`, and under
`λ`-convexity `diam(ω(t, S)) = ω(t, x_max) - ω(t, x_min)` for all `t ≥ 0`. -/
theorem IsLagrangianSol1D.extreme_points_diam {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) :
    let S := (densityMeasure ρ₀).support
    sInf S ∈ S ∧ sSup S ∈ S ∧ sInf S < sSup S ∧
      (∀ t ≥ 0, Metric.diam (η t '' S) = η t (sSup S) - η t (sInf S)) ∧
      (∀ (lam : ℝ), IsCommWeight1D φ → IsLambdaConvex1D W' lam → ∀ t ≥ 0,
        Metric.diam (auxOmega φ (densityMeasure ρ₀) η v t '' S) =
          auxOmega φ (densityMeasure ρ₀) η v t (sSup S) -
            auxOmega φ (densityMeasure ρ₀) η v t (sInf S)) := by
  intro S
  have hS : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  have hne : S.Nonempty := nonempty_support_densityMeasure h.rho0_nonneg h.rho0_mass
  have hmin : sInf S ∈ S := hS.isClosed.csInf_mem hne hS.bddBelow
  have hmax : sSup S ∈ S := hS.isClosed.csSup_mem hne hS.bddAbove
  obtain ⟨x, hx, y, hy, hyx⟩ :=
    exists_lt_mem_support_densityMeasure h.rho0_nonneg h.rho0_cont h.rho0_mass
  have hlt : sInf S < sSup S :=
    lt_of_le_of_lt (csInf_le hS.bddBelow hy) (lt_of_lt_of_le hyx (le_csSup hS.bddAbove hx))
  refine ⟨hmin, hmax, hlt, fun t ht ↦ ?_, fun lam hφ hW t ht ↦ ?_⟩
  · exact diam_eq_sSup_sub_sInf_of_monotone hS hne ((h.strictMono_eta ht).monotone.monotoneOn S)
  · exact diam_eq_sSup_sub_sInf_of_monotone hS hne
      (h.strictMonoOn_auxOmega_of_isLambdaConvex1D hcomp hφ hW ht).monotoneOn

/-! ### Proposition 3.1(i): `λ`-convex qualitative decay and Lyapunov bound -/

/-- For a compactly supported 1D Lagrangian solution with a `λ`-convex interaction potential `W'`
and a locally integrable radial communication weight `φ`, the spatial diameter satisfies the
explicit Lyapunov upper bound for all `t ≥ 0` and all three diameters `D_η(t)`, `D_ω(t)`, and
`D_v(t)` converge to `0` as `t → ∞`. -/
theorem prop_1dlc_0_i {W' φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {lam : ℝ}
    (h : IsLagrangianSol1D W' φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀) (hφ : IsCommWeight1D φ)
    (hW : IsLambdaConvex1D W' lam) :
    let S := (densityMeasure ρ₀).support
    let ω := auxOmega φ (densityMeasure ρ₀) η v
    (∀ t ≥ 0, Metric.diam (η t '' S) ≤
      Real.sqrt (lam * Metric.diam (η 0 '' S) ^ 2 + Metric.diam (ω 0 '' S) ^ 2) / Real.sqrt lam) ∧
      Tendsto (fun t ↦ Metric.diam (η t '' S)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.diam (ω t '' S)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.diam (v t '' S)) atTop (𝓝 0) := by
  intro S ω
  have hW' := (isLambdaConvex1D_iff W' lam).mp hW
  obtain ⟨hmin, hmax, hlt, hdiam_η, hdiam_ω_all⟩ := h.extreme_points_diam hcomp
  have hdiam_ω : ∀ t ≥ 0, Metric.diam (ω t '' S) = ω t (sSup S) - ω t (sInf S) :=
    hdiam_ω_all lam hφ hW
  set X : ℝ → ℝ := fun t ↦ η t (sSup S) - η t (sInf S)
  set Y : ℝ → ℝ := fun t ↦ ω t (sSup S) - ω t (sInf S)
  have hlyap : ∀ t ≥ 0, lam * X t ^ 2 + Y t ^ 2 ≤ lam * X 0 ^ 2 + Y 0 ^ 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · have hX_cont : Continuous X :=
        (h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
          (h.eta_cont.comp (continuous_id.prodMk continuous_const))
      have hY_cont : ContinuousOn Y (Ici 0) :=
        (h.continuousOn_auxOmega hcomp hφ hmax).sub (h.continuousOn_auxOmega hcomp hφ hmin)
      have hE_cont : ContinuousOn (fun ε ↦ lam * X ε ^ 2 + Y ε ^ 2) (Ici 0) :=
        (continuousOn_const.mul (hX_cont.continuousOn.pow 2)).add (hY_cont.pow 2)
      have hE_tendsto : Tendsto (fun ε ↦ lam * X ε ^ 2 + Y ε ^ 2) (𝓝[>] 0)
          (𝓝 (lam * X 0 ^ 2 + Y 0 ^ 2)) :=
        (hE_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      refine ge_of_tendsto hE_tendsto ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      have hshift := shifted_pair_odis h hcomp hφ hW hε.1 hmax hmin hlt
      have hbd := hshift.2.2.2 (t - ε) (sub_nonneg.mpr hε.2.le)
      have heq1 : t - ε + ε = t := sub_add_cancel t ε
      have heq2 : (0 : ℝ) + ε = ε := zero_add ε
      simpa only [X, Y, heq1, heq2] using hbd
  have hbound : ∀ t ≥ 0, Metric.diam (η t '' S) ≤
      Real.sqrt (lam * Metric.diam (η 0 '' S) ^ 2 + Metric.diam (ω 0 '' S) ^ 2) / Real.sqrt lam :=
    fun t ht ↦ by
      rw [hdiam_η t ht, hdiam_η 0 le_rfl, hdiam_ω 0 le_rfl]
      change X t ≤ Real.sqrt (lam * X 0 ^ 2 + Y 0 ^ 2) / Real.sqrt lam
      have hX_nn : 0 ≤ X t := (sub_pos.mpr (h.strictMono_eta ht hlt)).le
      have hlam_sq : lam * X t ^ 2 ≤ lam * X 0 ^ 2 + Y 0 ^ 2 := by
        linarith [hlyap t ht, sq_nonneg (Y t)]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hW'.1)]
      calc X t * Real.sqrt lam
          = Real.sqrt (X t ^ 2) * Real.sqrt lam := by rw [Real.sqrt_sq hX_nn]
        _ = Real.sqrt (lam * X t ^ 2) := by
            rw [← Real.sqrt_mul (sq_nonneg _), mul_comm]
        _ ≤ Real.sqrt (lam * X 0 ^ 2 + Y 0 ^ 2) := Real.sqrt_le_sqrt hlam_sq
  have hshift1 := shifted_pair_odis h hcomp hφ hW (ε := 1) zero_lt_one hmax hmin hlt
  have hX_lim : Tendsto X atTop (𝓝 0) := by
    have hcomp_lim : Tendsto (fun s ↦ X (s + 1)) atTop (𝓝 0) := hshift1.2.1
    have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    simpa [Function.comp_def] using hcomp_lim.comp hsub
  have hY_lim : Tendsto Y atTop (𝓝 0) := by
    have hcomp_lim : Tendsto (fun s ↦ Y (s + 1)) atTop (𝓝 0) := hshift1.2.2.1
    have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    simpa [Function.comp_def] using hcomp_lim.comp hsub
  have hDη_lim : Tendsto (fun t ↦ Metric.diam (η t '' S)) atTop (𝓝 0) := by
    refine hX_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdiam_η t ht).symm
  have hDω_lim : Tendsto (fun t ↦ Metric.diam (ω t '' S)) atTop (𝓝 0) := by
    refine hY_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdiam_ω t ht).symm
  have hDv_lim : Tendsto (fun t ↦ Metric.diam (v t '' S)) atTop (𝓝 0) := by
    have hupper_lim : Tendsto
        (fun t ↦ Metric.diam (ω t '' S) + 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2))
        atTop (𝓝 0) := by
      have hψ_lim : Tendsto (fun t ↦ 2 * psiPrimitive φ (Metric.diam (η t '' S) / 2))
          atTop (𝓝 0) := by
        have hcont0 : ContinuousAt (fun r ↦ 2 * psiPrimitive φ (r / 2)) 0 :=
          (continuous_const.mul
            ((psiPrimitive_continuous hφ).comp (continuous_id.div_const 2))).continuousAt
        have hval0 : 2 * psiPrimitive φ (0 / 2) = 0 := by
          rw [zero_div, psiPrimitive_zero, mul_zero]
        simpa [Function.comp_def, hval0] using hcont0.tendsto.comp hDη_lim
      simpa using hDω_lim.add hψ_lim
    refine squeeze_zero' (.of_forall fun _ ↦ Metric.diam_nonneg) ?_ hupper_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact diam_v_le_diam_auxOmega_add_psiPrimitive h hcomp hφ ht
  exact ⟨hbound, hDη_lim, hDω_lim, hDv_lim⟩

/-! ### Proposition 3.1(ii): Coulomb--quadratic uniform diameter bound -/

/-- For a compactly supported 1D Lagrangian solution with the Coulomb--quadratic interaction force
`coulombQuadDeriv` and a locally integrable radial communication weight `φ`, the spatial support
diameter is uniformly bounded in time. -/
theorem prop_1dlc_0_ii {φ ρ₀ : ℝ → ℝ} {η v : ℝ → ℝ → ℝ}
    (h : IsLagrangianSol1D coulombQuadDeriv φ ρ₀ η v) (hcomp : HasCompactSupport ρ₀)
    (hφ : IsCommWeight1D φ) :
    let S := (densityMeasure ρ₀).support
    let ω := auxOmega φ (densityMeasure ρ₀) η v
    ∀ t ≥ 0, Metric.diam (η t '' S) ≤
      2 + max (Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω 0 '' S) ^ 2))
        (max (Metric.diam (ω 0 '' S)) (2 * psiPrimitive φ 1 + 1) + 2) := by
  intro S ω
  set μ₀ : Measure ℝ := densityMeasure ρ₀
  have := isProbabilityMeasure_densityMeasure h.rho0_nonneg h.rho0_mass
  have := noAtoms_densityMeasure ρ₀
  have hS : IsCompact S := isCompact_support_densityMeasure h.rho0_nonneg h.rho0_cont hcomp
  obtain ⟨hmin, hmax, hlt, hdiam_η, _⟩ := h.extreme_points_diam hcomp
  set x_max : ℝ := sSup S
  set x_min : ℝ := sInf S
  set X : ℝ → ℝ := fun t ↦ η t x_max - η t x_min
  set Y : ℝ → ℝ := fun t ↦ ω t x_max - ω t x_min
  have hηr_max : etaRef μ₀ x_max = 1 := etaRef_eq_one_of_ge hS le_rfl
  have hηr_min : etaRef μ₀ x_min = -1 := etaRef_eq_neg_one_of_le hS le_rfl
  have htilde_diff : ∀ x ∈ S, ∃ c : ℝ, ∀ s : ℝ,
      ω s x = tildeOmegaCoulomb φ μ₀ η v s x + c := fun x _ ↦ by
    refine ⟨∫ z, psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) ∂μ₀, fun s ↦ ?_⟩
    have hi1 := integrable_psiPrimitive_eta_sub h hcomp hφ s x
    have hi2 : Integrable (fun z ↦ psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z)) μ₀ := by
      have hf : Continuous fun z ↦ psiPrimitive φ (etaRef μ₀ x - etaRef μ₀ z) :=
        (psiPrimitive_continuous hφ).comp (continuous_const.sub etaRef_continuous)
      obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
      exact Integrable.mono' (integrable_const (max M 0)) hf.aestronglyMeasurable
        (ae_mem_support'.mono fun z hz ↦ (hM z hz).trans (le_max_left _ _))
    simp only [ω, auxOmega_apply, tildeOmegaCoulomb_apply]
    rw [integral_sub hi1 hi2]
    ring
  obtain ⟨c_max, hc_max⟩ := htilde_diff x_max hmax
  obtain ⟨c_min, hc_min⟩ := htilde_diff x_min hmin
  have hY_deriv_pos : ∀ s > 0, HasDerivAt Y (-(X s - 2)) s := fun s hs ↦ by
    have hfun : Y = fun τ ↦
        (tildeOmegaCoulomb φ μ₀ η v τ x_max - tildeOmegaCoulomb φ μ₀ η v τ x_min) +
          (c_max - c_min) := funext fun τ ↦ by
      dsimp only [Y]
      rw [hc_max τ, hc_min τ]
      ring
    rw [hfun]
    have hd := ((h.hasDerivAt_tildeOmegaCoulomb hcomp hφ hs hmax).sub
      (h.hasDerivAt_tildeOmegaCoulomb hcomp hφ hs hmin)).add_const (c_max - c_min)
    convert hd using 1
    simp only [tildeEtaCoulomb_apply, etaAsympCoulomb_apply, X]
    change -(η s x_max - η s x_min - 2) =
      -(η s x_max - (centerOfMass μ₀ + s * asympVelocity μ₀ (v 0) + etaRef μ₀ x_max)) -
        -(η s x_min - (centerOfMass μ₀ + s * asympVelocity μ₀ (v 0) + etaRef μ₀ x_min))
    rw [hηr_max, hηr_min]
    ring
  have hf_mono : MonotoneOn (fun r ↦ 2 * psiPrimitive φ (r / 2)) (Ici 0) := fun a _ b _ hab ↦
    mul_le_mul_of_nonneg_left (psiPrimitive_mono hφ (by linarith)) (by norm_num)
  have hf_nn : ∀ r ≥ 0, 0 ≤ 2 * psiPrimitive φ (r / 2) := fun r hr ↦
    mul_nonneg (by norm_num) (psiPrimitive_nonneg hφ (by linarith))
  have hX_eps : ∀ ε > 0, ∀ t ≥ ε,
      X t ≤ 2 + max (Real.sqrt ((X ε - 2) ^ 2 + Y ε ^ 2))
        (max (Y ε) (2 * psiPrimitive φ 1 + 1) + 2) := fun ε hε t ht ↦ by
    have hflock := lem_aux_flock (r := 2) (f := fun s ↦ 2 * psiPrimitive φ (s / 2))
      (X := fun s ↦ X (s + ε)) (Y := fun s ↦ Y (s + ε))
      (X' := fun s ↦ v (s + ε) x_max - v (s + ε) x_min)
      (Y' := fun s ↦ -(X (s + ε) - 2))
      (by norm_num) hf_mono hf_nn
      (fun s hs ↦ (sub_pos.mpr (h.strictMono_eta (by linarith) hlt)).le)
      (fun s hs ↦ hasDerivAt_shift (eta_sub_hasDerivAt h (by linarith) x_max x_min))
      (fun s hs ↦ hasDerivAt_shift (hY_deriv_pos (s + ε) (by linarith)))
      (fun s hs ↦ by
        have heq := auxOmega_sub_eq_v_sub_add_integral h hcomp hφ (s + ε) x_max x_min
        have hub :=
          (integral_psiPrimitive_sub_bounds h hcomp hφ (t := s + ε) (by linarith) hlt).2
        dsimp only [X, Y]
        linarith)
      (fun s hs ↦ by
        have heq := auxOmega_sub_eq_v_sub_add_integral h hcomp hφ (s + ε) x_max x_min
        have hnn :=
          (integral_psiPrimitive_sub_bounds h hcomp hφ (t := s + ε) (by linarith) hlt).1
        dsimp only [Y]
        linarith)
      (fun _ _ ↦ rfl) (t - ε) (sub_nonneg.mpr ht)
    have h1 : t - ε + ε = t := sub_add_cancel t ε
    have h2 : (0 : ℝ) + ε = ε := zero_add ε
    have h3 : (2 : ℝ) / 2 = 1 := by norm_num
    have h4 : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    simpa only [h1, h2, h3, h4] using hflock
  have hX_zero_bd : ∀ t ≥ 0,
      X t ≤ 2 + max (Real.sqrt ((X 0 - 2) ^ 2 + Y 0 ^ 2))
        (max (Y 0) (2 * psiPrimitive φ 1 + 1) + 2) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h1 : X 0 - 2 ≤ Real.sqrt ((X 0 - 2) ^ 2 + Y 0 ^ 2) := by
        calc X 0 - 2 ≤ |X 0 - 2| := le_abs_self _
          _ = Real.sqrt ((X 0 - 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((X 0 - 2) ^ 2 + Y 0 ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (Y 0)])
      linarith [le_max_left (Real.sqrt ((X 0 - 2) ^ 2 + Y 0 ^ 2))
        (max (Y 0) (2 * psiPrimitive φ 1 + 1) + 2)]
    · have hX_cont : Continuous X :=
        (h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
          (h.eta_cont.comp (continuous_id.prodMk continuous_const))
      have hY_cont : ContinuousOn Y (Ici 0) :=
        (h.continuousOn_auxOmega hcomp hφ hmax).sub (h.continuousOn_auxOmega hcomp hφ hmin)
      let B : ℝ → ℝ := fun ε ↦ 2 + max (Real.sqrt ((X ε - 2) ^ 2 + Y ε ^ 2))
        (max (Y ε) (2 * psiPrimitive φ 1 + 1) + 2)
      have hB1 : ContinuousOn (fun ε ↦ Real.sqrt ((X ε - 2) ^ 2 + Y ε ^ 2)) (Ici 0) :=
        (((hX_cont.continuousOn.sub continuousOn_const).pow 2).add (hY_cont.pow 2)).sqrt
      have hB2 : ContinuousOn (fun ε ↦ max (Y ε) (2 * psiPrimitive φ 1 + 1) + 2) (Ici 0) :=
        (ContinuousOn.sup hY_cont continuousOn_const).add continuousOn_const
      have hB_cont : ContinuousOn B (Ici 0) :=
        continuousOn_const.add (ContinuousOn.sup hB1 hB2)
      have hB_tendsto : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) :=
        (hB_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      refine ge_of_tendsto hB_tendsto ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      exact hX_eps ε hε.1 t hε.2.le
  have hX0 : X 0 = Metric.diam S := by
    have h0 := hdiam_η 0 le_rfl
    have himg : η 0 '' S = S := by
      ext z; simp [h.eta_zero]
    rw [himg] at h0
    exact h0.symm
  have hω0_bdd : Bornology.IsBounded (ω 0 '' S) :=
    (hS.image (continuous_auxOmega_space h hcomp hφ 0)).isBounded
  have hY0_abs : |Y 0| ≤ Metric.diam (ω 0 '' S) := by
    simpa [Y, Real.dist_eq] using Metric.dist_le_diam_of_mem hω0_bdd ⟨x_max, hmax, rfl⟩
      ⟨x_min, hmin, rfl⟩
  have hY0_le : Y 0 ≤ Metric.diam (ω 0 '' S) := (le_abs_self _).trans hY0_abs
  have hY0_sq : Y 0 ^ 2 ≤ Metric.diam (ω 0 '' S) ^ 2 := by
    have hsq := sq_le_sq.mpr (hY0_abs.trans_eq (abs_of_nonneg Metric.diam_nonneg).symm)
    exact hsq
  intro t ht
  rw [hdiam_η t ht]
  refine (hX_zero_bd t ht).trans ?_
  rw [hX0]
  have hsqrt : Real.sqrt ((Metric.diam S - 2) ^ 2 + Y 0 ^ 2) ≤
      Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω 0 '' S) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmax2 : max (Y 0) (2 * psiPrimitive φ 1 + 1) + 2 ≤
      max (Metric.diam (ω 0 '' S)) (2 * psiPrimitive φ 1 + 1) + 2 := by
    linarith [max_le_max_right (2 * psiPrimitive φ 1 + 1) hY0_le]
  linarith [max_le_max hsqrt hmax2]

end Papers.arxiv_2510_14123

end
