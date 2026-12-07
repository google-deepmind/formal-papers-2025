module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.PlanarLensShooting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Connectedness Shooting Argument for Global Trapping-Lens Orbits (`Pe⁻¹ > 0`)

Completes the constructive phase-plane shooting argument of Subsection 3.2
(`\label{sec:TWComp}`, lines 484–563) of J. Anglada Lloveras, M. Aguareles, and E. Barrabés,
*Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`):

Along the vertical segment `{y = 1 / 2, w ∈ (q_e / 2, w_*)}`, the set `U_bot` of initial heights
whose forward trajectories exit through the bottom boundary `w = q_e * y` and the set `U_top` of
initial heights whose forward trajectories exit through the upper nullcline `Q(y, w) = 0` are
both open (via Gronwall continuous dependence on initial conditions), nonempty (by local derivative
expansions at the endpoints `w = q_e / 2` and `w = w_*`), and disjoint (because the vector field
points strictly into the lens along both boundaries). By connectedness of `(q_e / 2, w_*)`, there
exists an initial height `w₀ ∉ U_bot ∪ U_top`, whose global solution remains in the open trapping
lens for all `η ∈ ℝ`.

## Main declarations

* `Papers.«arxiv-2507.16404».exists_global_trappingLens_orbit`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:TWComp}` and
  `\label{eq:fullODE}`.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2507_16404

section PlanarConnectednessShooting

/-- **Trapping-Lens Shooting Existence Theorem**: for `1 ≤ m ≤ n`, `Da > 0`, `PeInv > 0`, and
`α, q_e ∈ (0, 1)` satisfying `\eqref{eq:G_inf}`, there exists a global planar trajectory
`(F, G) : ℝ → ℝ × ℝ` with `F 0 = 1 / 2` that stays inside `InTrappingLens α q_e m n` for all
`η ∈ ℝ` and solves `F' = (1 / (PeInv * (q_e + Da))) * (q_e * F - G)` and
`G' = (q_e + Da) * ((1 - α) * G ^ n - α * F ^ m * (1 - G) ^ n)`. -/
theorem exists_global_trappingLens_orbit {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃ F G : ℝ → ℝ,
      F 0 = 1 / 2 ∧
      (∀ η : ℝ, InTrappingLens α q_e m n (F η, G η)) ∧
      (∀ η : ℝ, HasDerivAt F (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η)) η) ∧
      (∀ η : ℝ,
        HasDerivAt G ((q_e + Da) * ((1 - α) * G η ^ n - α * F η ^ m * (1 - G η) ^ n)) η) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedPlanarField Da PeInv α q_e m n
  let V := clampedPlanarField Da PeInv α q_e m n
  let γ : ℝ → ℝ → ℝ × ℝ := fun w₀ s ↦ ODE.globalSolution V hK (1 / 2, w₀) s
  have hγ_cont : ∀ w₀ : ℝ, Continuous (γ w₀) := fun w₀ ↦
    ODE.continuous_globalSolution_apply V hK (1 / 2, w₀)
  have hγ_box_of_lens : ∀ {y w : ℝ}, y ∈ Ioo 0 1 → w ∈ Ioo 0 q_e →
      y ∈ Icc (-1 : ℝ) 2 ∧ w ∈ Icc (-1 : ℝ) 2 := fun hy hw ↦
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2, hq1]⟩⟩
  let w_lo : ℝ := q_e / 2
  have hQ_lo : 0 < lensPolyQ α m n (1 / 2) w_lo := by
    have heq : w_lo = q_e * (1 / 2) := by dsimp only [w_lo]; ring
    rw [heq, lensPolyQ_at_qey m n hq0.ne']
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
      (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips (by norm_num) (by norm_num))
  have hQ_qe : lensPolyQ α m n (1 / 2) q_e < 0 :=
    lensPolyQ_neg_at_qe hα0 hα1 hq0 hq1 hm hsips (by norm_num) (by norm_num)
  obtain ⟨w_star, hw_star_mem, hQ_star⟩ :=
    intermediate_value_Icc' (by dsimp only [w_lo]; linarith : w_lo ≤ q_e)
      (by simp only [lensPolyQ_def]; fun_prop :
        ContinuousOn (fun w ↦ lensPolyQ α m n (1 / 2) w) (Icc w_lo q_e))
      ⟨hQ_qe.le, hQ_lo.le⟩
  have hw_lo_lt_star : w_lo < w_star := by
    refine lt_of_le_of_ne hw_star_mem.1 fun heq ↦ ?_
    rw [← heq] at hQ_star; linarith
  have hw_star_lt : w_star < q_e := by
    refine lt_of_le_of_ne hw_star_mem.2 fun heq ↦ ?_
    rw [heq] at hQ_star; linarith
  let I_shoot : Set ℝ := Ioo w_lo w_star
  let U_bot : Set ℝ := {w₀ ∈ I_shoot | ∃ η > 0,
    (∀ s ∈ Icc (0 : ℝ) η, (γ w₀ s).1 ∈ Ioo 0 1 ∧ (γ w₀ s).2 ∈ Ioo 0 q_e) ∧
    (γ w₀ η).2 - q_e * (γ w₀ η).1 < 0}
  let U_top : Set ℝ := {w₀ ∈ I_shoot | ∃ η > 0,
    (∀ s ∈ Icc (0 : ℝ) η, (γ w₀ s).1 ∈ Ioo 0 1 ∧ (γ w₀ s).2 ∈ Ioo 0 q_e) ∧
    lensPolyQ α m n (γ w₀ η).1 (γ w₀ η).2 < 0}
  have htube : ∀ {w₀ η : ℝ}, 0 < η →
      (∀ s ∈ Icc (0 : ℝ) η, (γ w₀ s).1 ∈ Ioo 0 1 ∧ (γ w₀ s).2 ∈ Ioo 0 q_e) →
      ∃ δ > 0, ∀ w : ℝ, |w - w₀| < δ →
        ∀ s ∈ Icc (0 : ℝ) η, (γ w s).1 ∈ Ioo 0 1 ∧ (γ w s).2 ∈ Ioo 0 q_e := by
    intro w₀ η hη_pos hbox
    have hcomp_y : IsCompact ((fun s ↦ (γ w₀ s).1) '' Icc 0 η) :=
      isCompact_Icc.image (continuous_fst.comp (hγ_cont w₀))
    have hcomp_w : IsCompact ((fun s ↦ (γ w₀ s).2) '' Icc 0 η) :=
      isCompact_Icc.image (continuous_snd.comp (hγ_cont w₀))
    have hne_y : ((fun s ↦ (γ w₀ s).1) '' Icc 0 η).Nonempty :=
      ⟨(γ w₀ 0).1, 0, left_mem_Icc.mpr hη_pos.le, rfl⟩
    have hne_w : ((fun s ↦ (γ w₀ s).2) '' Icc 0 η).Nonempty :=
      ⟨(γ w₀ 0).2, 0, left_mem_Icc.mpr hη_pos.le, rfl⟩
    obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
      hcomp_y.exists_isMinOn hne_y continuous_id.continuousOn
    obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ :=
      hcomp_y.exists_isMaxOn hne_y continuous_id.continuousOn
    obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
      hcomp_w.exists_isMinOn hne_w continuous_id.continuousOn
    obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ :=
      hcomp_w.exists_isMaxOn hne_w continuous_id.continuousOn
    obtain ⟨s₁, hs₁, rfl⟩ := hy_min_mem
    obtain ⟨s₂, hs₂, rfl⟩ := hy_max_mem
    obtain ⟨s₃, hs₃, rfl⟩ := hw_min_mem
    obtain ⟨s₄, hs₄, rfl⟩ := hw_max_mem
    let ε : ℝ := min (min (γ w₀ s₁).1 (1 - (γ w₀ s₂).1)) (min (γ w₀ s₃).2 (q_e - (γ w₀ s₄).2))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      exact lt_min (lt_min (hbox s₁ hs₁).1.1 (sub_pos.mpr (hbox s₂ hs₂).1.2))
        (lt_min (hbox s₃ hs₃).2.1 (sub_pos.mpr (hbox s₄ hs₄).2.2))
    let C : ℝ := Real.exp ((K : ℝ) * η)
    have hC_pos : 0 < C := Real.exp_pos _
    refine ⟨ε / C, div_pos hε_pos hC_pos, fun w hw s hs ↦ ?_⟩
    have hdist := ODE.dist_globalSolution_le V hK (1 / 2, w) (1 / 2, w₀) s
    have hdist0 : dist ((1 / 2 : ℝ), w) ((1 / 2 : ℝ), w₀) = |w - w₀| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    rw [hdist0, abs_of_nonneg hs.1] at hdist
    have h_step1 : dist (γ w s) (γ w₀ s) ≤ |w - w₀| * Real.exp ((K : ℝ) * η) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact hdist.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)) (abs_nonneg _))
    have h_lt_ε : dist (γ w s) (γ w₀ s) < ε := by
      have hmul : |w - w₀| * C < ε := (lt_div_iff₀ hC_pos).mp hw
      exact h_step1.trans_lt hmul
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h_lt_ε
    have hy_diff : |(γ w s).1 - (γ w₀ s).1| < ε := h_lt_ε.1
    have hw_diff : |(γ w s).2 - (γ w₀ s).2| < ε := h_lt_ε.2
    have hε_y1 : ε ≤ (γ w₀ s₁).1 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_y2 : ε ≤ 1 - (γ w₀ s₂).1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_w1 : ε ≤ (γ w₀ s₃).2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_w2 : ε ≤ q_e - (γ w₀ s₄).2 := (min_le_right _ _).trans (min_le_right _ _)
    have hy_lo_s : (γ w₀ s₁).1 ≤ (γ w₀ s).1 := hy_min_le ⟨s, hs, rfl⟩
    have hy_hi_s : (γ w₀ s).1 ≤ (γ w₀ s₂).1 := hy_max_ge ⟨s, hs, rfl⟩
    have hw_lo_s : (γ w₀ s₃).2 ≤ (γ w₀ s).2 := hw_min_le ⟨s, hs, rfl⟩
    have hw_hi_s : (γ w₀ s).2 ≤ (γ w₀ s₄).2 := hw_max_ge ⟨s, hs, rfl⟩
    rw [abs_lt] at hy_diff hw_diff
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hU_bot_open : IsOpen U_bot := by
    rw [isOpen_iff_mem_nhds]
    rintro w₀ ⟨hw₀_I, η, hη_pos, hbox_η, hexit⟩
    obtain ⟨δ₁, hδ₁, htube_w⟩ := htube hη_pos hbox_η
    have hexit_cont : Continuous (fun w : ℝ ↦ (γ w η).2 - q_e * (γ w η).1) := by
      have hc0 : Continuous (fun w : ℝ ↦ ODE.globalSolution V hK (1 / 2, w) η) :=
        (ODE.continuous_globalSolution V hK).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact (continuous_snd.comp hc0).sub (continuous_const.mul (continuous_fst.comp hc0))
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
      Metric.isOpen_iff.mp ((isOpen_gt' (0 : ℝ)).preimage hexit_cont) w₀ hexit
    obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo w₀ hw₀_I
    refine Filter.mem_of_superset
      (Metric.ball_mem_nhds w₀ (lt_min hδ₁ (lt_min hδ₂ hδ₃))) ?_
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw1 : |w - w₀| < δ₁ := hw.trans_le (min_le_left _ _)
    have hw2 : |w - w₀| < δ₂ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hw3 : |w - w₀| < δ₃ := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hδ₃_sub (by rwa [Metric.mem_ball, Real.dist_eq]), η, hη_pos, htube_w w hw1, ?_⟩
    exact hδ₂_sub (by rwa [Metric.mem_ball, Real.dist_eq])
  have hU_top_open : IsOpen U_top := by
    rw [isOpen_iff_mem_nhds]
    rintro w₀ ⟨hw₀_I, η, hη_pos, hbox_η, hexit⟩
    obtain ⟨δ₁, hδ₁, htube_w⟩ := htube hη_pos hbox_η
    have hexit_cont : Continuous (fun w : ℝ ↦ lensPolyQ α m n (γ w η).1 (γ w η).2) := by
      have hc0 : Continuous (fun w : ℝ ↦ ODE.globalSolution V hK (1 / 2, w) η) :=
        (ODE.continuous_globalSolution V hK).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      simp only [lensPolyQ_def]
      exact ((continuous_const.mul ((continuous_fst.comp hc0).pow m)).mul
        ((continuous_const.sub (continuous_snd.comp hc0)).pow n)).sub
        (continuous_const.mul ((continuous_snd.comp hc0).pow n))
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
      Metric.isOpen_iff.mp ((isOpen_gt' (0 : ℝ)).preimage hexit_cont) w₀ hexit
    obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo w₀ hw₀_I
    refine Filter.mem_of_superset
      (Metric.ball_mem_nhds w₀ (lt_min hδ₁ (lt_min hδ₂ hδ₃))) ?_
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw
    have hw1 : |w - w₀| < δ₁ := hw.trans_le (min_le_left _ _)
    have hw2 : |w - w₀| < δ₂ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hw3 : |w - w₀| < δ₃ := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hδ₃_sub (by rwa [Metric.mem_ball, Real.dist_eq]), η, hη_pos, htube_w w hw1, ?_⟩
    exact hδ₂_sub (by rwa [Metric.mem_ball, Real.dist_eq])
  have hU_bot_ne : U_bot.Nonempty := by
    have h0_eq : γ w_lo 0 = (1 / 2, w_lo) := ODE.globalSolution_zero V hK (1 / 2, w_lo)
    have hbox0 : (γ w_lo 0).1 ∈ Icc (-1 : ℝ) 2 ∧ (γ w_lo 0).2 ∈ Icc (-1 : ℝ) 2 := by
      rw [h0_eq]; dsimp only [w_lo]
      exact ⟨by norm_num, ⟨by linarith, by linarith⟩⟩
    have hd0 := deriv_sub_qey_along_clamped m n hK (1 / 2, w_lo) 0 hbox0
    have h0_raw : ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w_lo) 0 =
        (1 / 2, w_lo) := h0_eq
    rw [h0_raw] at hd0
    have hd_val : -(q_e + Da) * lensPolyQ α m n (1 / 2) w_lo -
        q_e * (1 / (PeInv * (q_e + Da)) * (q_e * (1 / 2) - w_lo)) =
        -(q_e + Da) * lensPolyQ α m n (1 / 2) w_lo := by
      dsimp only [w_lo]; ring
    rw [hd_val] at hd0
    have hd_neg : -(q_e + Da) * lensPolyQ α m n (1 / 2) w_lo < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) hQ_lo
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_box : ∀ᶠ s in 𝓝 (0 : ℝ), (γ w_lo s).1 ∈ Ioo 0 1 ∧ (γ w_lo s).2 ∈ Ioo 0 q_e := by
      have h1 := ((continuous_fst.comp (hγ_cont w_lo)).tendsto 0).eventually
        ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds
          (by simp only [Function.comp_apply, h0_eq]; norm_num))
      have h2 := ((continuous_snd.comp (hγ_cont w_lo)).tendsto 0).eventually
        ((isOpen_Ioo (a := (0 : ℝ)) (b := q_e)).mem_nhds (by
          simp only [Function.comp_apply, h0_eq]; dsimp only [w_lo]
          exact ⟨by linarith, by linarith⟩))
      exact h1.and h2
    obtain ⟨δ_box, hδ_box, hδ_box_sub⟩ := Metric.mem_nhds_iff.mp hev_box
    obtain ⟨η, ⟨hsl_neg, hη_pos⟩, hη_lt⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds hδ_box))).exists
    rw [slope_def_field, sub_zero] at hsl_neg
    have hη_exit : (γ w_lo η).2 - q_e * (γ w_lo η).1 < 0 := by
      have h0_val : (γ w_lo 0).2 - q_e * (γ w_lo 0).1 = 0 := by
        rw [h0_eq]; dsimp only [w_lo]; ring
      rw [h0_val, sub_zero] at hsl_neg
      exact (div_neg_iff.mp hsl_neg).resolve_left (fun h ↦ hη_pos.not_gt h.2) |>.1
    have hbox_η : ∀ s ∈ Icc (0 : ℝ) η, (γ w_lo s).1 ∈ Ioo 0 1 ∧ (γ w_lo s).2 ∈ Ioo 0 q_e := by
      intro s hs
      apply hδ_box_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hη_lt
    obtain ⟨δ₁, hδ₁, htube_w⟩ := htube hη_pos hbox_η
    have hexit_cont : Continuous (fun w : ℝ ↦ (γ w η).2 - q_e * (γ w η).1) := by
      have hc0 : Continuous (fun w : ℝ ↦ ODE.globalSolution V hK (1 / 2, w) η) :=
        (ODE.continuous_globalSolution V hK).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact (continuous_snd.comp hc0).sub (continuous_const.mul (continuous_fst.comp hc0))
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
      Metric.isOpen_iff.mp ((isOpen_gt' (0 : ℝ)).preimage hexit_cont) w_lo hη_exit
    let w_test : ℝ := w_lo + min (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)
    have hwt_gt : w_lo < w_test := by
      dsimp only [w_test]
      have : 0 < min (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2) :=
        lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (half_pos (sub_pos.mpr hw_lo_lt_star))
      linarith
    have hwt_lt : w_test < w_star := by
      dsimp only [w_test]
      have hle := min_le_right (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)
      linarith
    have hwt_abs : |w_test - w_lo| < min δ₁ δ₂ := by
      rw [abs_of_pos (sub_pos.mpr hwt_gt)]
      dsimp only [w_test]
      have h1 := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)).trans
        (min_le_left (δ₁ / 2) (δ₂ / 2))
      have h2 := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)).trans
        (min_le_right (δ₁ / 2) (δ₂ / 2))
      exact lt_min (by linarith) (by linarith)
    refine ⟨w_test, ⟨hwt_gt, hwt_lt⟩, η, hη_pos,
      htube_w w_test (hwt_abs.trans_le (min_le_left _ _)),
      hδ₂_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact hwt_abs.trans_le (min_le_right _ _))⟩
  have hU_top_ne : U_top.Nonempty := by
    have h0_eq : γ w_star 0 = (1 / 2, w_star) := ODE.globalSolution_zero V hK (1 / 2, w_star)
    have hw_star_gt_lo : w_lo < w_star := hw_lo_lt_star
    have hbox0 : (γ w_star 0).1 ∈ Icc (-1 : ℝ) 2 ∧ (γ w_star 0).2 ∈ Icc (-1 : ℝ) 2 := by
      rw [h0_eq]
      exact ⟨by norm_num, ⟨by dsimp only [w_lo] at hw_star_gt_lo; linarith, by linarith⟩⟩
    have hd0 := deriv_lensPolyQ_along_clamped m n hK (1 / 2, w_star) 0 hbox0
    dsimp only at hd0
    have h0_raw : ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w_star) 0 =
        (1 / 2, w_star) := h0_eq
    rw [h0_raw] at hd0
    have hQ_st : lensPolyQ α m n (1 / 2) w_star = 0 := hQ_star
    have hv2_zero : (planarField Da PeInv α q_e m n (1 / 2, w_star)).2 = 0 := by
      rw [planarField_def]
      have : (1 - α) * w_star ^ n - α * (1 / 2 : ℝ) ^ m * (1 - w_star) ^ n =
          -lensPolyQ α m n (1 / 2) w_star := by rw [lensPolyQ_def]; ring
      rw [this, hQ_st, neg_zero, mul_zero]
    have hv1_neg : (planarField Da PeInv α q_e m n (1 / 2, w_star)).1 < 0 := by
      rw [planarField_def]
      exact mul_neg_of_pos_of_neg hc1_pos (by dsimp only [w_lo] at hw_star_gt_lo; linarith)
    rw [hv2_zero] at hd0
    simp only [neg_zero, mul_zero, add_zero, sub_zero] at hd0
    have hd_neg : α * ((m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) *
        (planarField Da PeInv α q_e m n (1 / 2, w_star)).1) * (1 - w_star) ^ n < 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) *
          (planarField Da PeInv α q_e m n (1 / 2, w_star)).1 < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hm_pos (pow_pos (by norm_num) _)) hv1_neg
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 h1) (pow_pos (by linarith) n)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_box : ∀ᶠ s in 𝓝 (0 : ℝ),
        (γ w_star s).1 ∈ Ioo 0 1 ∧ (γ w_star s).2 ∈ Ioo 0 q_e := by
      have h1 := ((continuous_fst.comp (hγ_cont w_star)).tendsto 0).eventually
        ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds
          (by simp only [Function.comp_apply, h0_eq]; norm_num))
      have h2 := ((continuous_snd.comp (hγ_cont w_star)).tendsto 0).eventually
        ((isOpen_Ioo (a := (0 : ℝ)) (b := q_e)).mem_nhds (by
          simp only [Function.comp_apply, h0_eq]
          exact ⟨by dsimp only [w_lo] at hw_star_gt_lo; linarith, hw_star_lt⟩))
      exact h1.and h2
    obtain ⟨δ_box, hδ_box, hδ_box_sub⟩ := Metric.mem_nhds_iff.mp hev_box
    obtain ⟨η, ⟨hsl_neg, hη_pos⟩, hη_lt⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds hδ_box))).exists
    rw [slope_def_field, sub_zero] at hsl_neg
    have hη_exit : lensPolyQ α m n (γ w_star η).1 (γ w_star η).2 < 0 := by
      have h0_val : lensPolyQ α m n (γ w_star 0).1 (γ w_star 0).2 = 0 := by
        rw [h0_eq]; exact hQ_st
      rw [h0_val, sub_zero] at hsl_neg
      exact (div_neg_iff.mp hsl_neg).resolve_left (fun h ↦ hη_pos.not_gt h.2) |>.1
    have hbox_η : ∀ s ∈ Icc (0 : ℝ) η,
        (γ w_star s).1 ∈ Ioo 0 1 ∧ (γ w_star s).2 ∈ Ioo 0 q_e := by
      intro s hs
      apply hδ_box_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hη_lt
    obtain ⟨δ₁, hδ₁, htube_w⟩ := htube hη_pos hbox_η
    have hexit_cont : Continuous (fun w : ℝ ↦ lensPolyQ α m n (γ w η).1 (γ w η).2) := by
      have hc0 : Continuous (fun w : ℝ ↦ ODE.globalSolution V hK (1 / 2, w) η) :=
        (ODE.continuous_globalSolution V hK).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      simp only [lensPolyQ_def]
      exact ((continuous_const.mul ((continuous_fst.comp hc0).pow m)).mul
        ((continuous_const.sub (continuous_snd.comp hc0)).pow n)).sub
        (continuous_const.mul ((continuous_snd.comp hc0).pow n))
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
      Metric.isOpen_iff.mp ((isOpen_gt' (0 : ℝ)).preimage hexit_cont) w_star hη_exit
    let w_test : ℝ := w_star - min (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)
    have hwt_lt : w_test < w_star := by
      dsimp only [w_test]
      have : 0 < min (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2) :=
        lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (half_pos (sub_pos.mpr hw_lo_lt_star))
      linarith
    have hwt_gt : w_lo < w_test := by
      dsimp only [w_test]
      have hle := min_le_right (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)
      linarith
    have hwt_abs : |w_test - w_star| < min δ₁ δ₂ := by
      rw [abs_of_neg (sub_neg.mpr hwt_lt), neg_sub]
      dsimp only [w_test]
      have h1 := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)).trans
        (min_le_left (δ₁ / 2) (δ₂ / 2))
      have h2 := (min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((w_star - w_lo) / 2)).trans
        (min_le_right (δ₁ / 2) (δ₂ / 2))
      exact lt_min (by linarith) (by linarith)
    refine ⟨w_test, ⟨hwt_gt, hwt_lt⟩, η, hη_pos,
      htube_w w_test (hwt_abs.trans_le (min_le_left _ _)),
      hδ₂_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact hwt_abs.trans_le (min_le_right _ _))⟩
  have hQ_pos_at_init : ∀ w₀ ∈ I_shoot, 0 < lensPolyQ α m n (1 / 2) w₀ := by
    intro w₀ hw₀
    dsimp only [I_shoot, w_lo] at hw₀
    have hQ_st : lensPolyQ α m n (1 / 2) w_star = 0 := hQ_star
    have h1 := lensPolyQ_strictAnti_w (m := m) hα0 hα1 hn (y := (1 / 2 : ℝ))
      (w₁ := w₀) (w₂ := w_star) (by norm_num) (by linarith [hw₀.1])
      (hw_star_lt.le.trans hq1.le) hw₀.2
    linarith
  have hdisj : Disjoint U_bot U_top := by
    rw [Set.disjoint_left]
    rintro w₀ ⟨hw₀_I, η₁, hη₁, hbox₁, hexit₁⟩ ⟨_, η₂, hη₂, hbox₂, hexit₂⟩
    let η_max : ℝ := max η₁ η₂
    have hη_max_pos : 0 < η_max := lt_of_lt_of_le hη₁ (le_max_left _ _)
    have hbox_max : ∀ s ∈ Icc (0 : ℝ) η_max,
        (γ w₀ s).1 ∈ Ioo 0 1 ∧ (γ w₀ s).2 ∈ Ioo 0 q_e := by
      intro s hs
      rcases le_total η₁ η₂ with hle | hgt
      · exact hbox₂ s ⟨hs.1, hs.2.trans (max_eq_right hle).le⟩
      · exact hbox₁ s ⟨hs.1, hs.2.trans (max_eq_left hgt).le⟩
    let f₁ : ℝ → ℝ := fun s ↦ (γ w₀ s).2 - q_e * (γ w₀ s).1
    let f₂ : ℝ → ℝ := fun s ↦ lensPolyQ α m n (γ w₀ s).1 (γ w₀ s).2
    have hf₁_cont : Continuous f₁ :=
      (continuous_snd.comp (hγ_cont w₀)).sub
        (continuous_const.mul (continuous_fst.comp (hγ_cont w₀)))
    have hf₂_cont : Continuous f₂ := by
      dsimp only [f₂]; simp only [lensPolyQ_def]
      exact ((continuous_const.mul ((continuous_fst.comp (hγ_cont w₀)).pow m)).mul
        ((continuous_const.sub (continuous_snd.comp (hγ_cont w₀))).pow n)).sub
        (continuous_const.mul ((continuous_snd.comp (hγ_cont w₀)).pow n))
    let S_exit : Set ℝ := Icc 0 η_max ∩ {s : ℝ | f₁ s ≤ 0 ∨ f₂ s ≤ 0}
    have hS_ne : S_exit.Nonempty := ⟨η₁, ⟨hη₁.le, le_max_left _ _⟩, Or.inl hexit₁.le⟩
    have hS_comp : IsCompact S_exit := isCompact_Icc.inter_right
      ((isClosed_le hf₁_cont continuous_const).union (isClosed_le hf₂_cont continuous_const))
    obtain ⟨t_e, hte_mem, hte_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
    have h0_eq : γ w₀ 0 = (1 / 2, w₀) := ODE.globalSolution_zero V hK (1 / 2, w₀)
    have hf₁_0 : 0 < f₁ 0 := by
      dsimp only [f₁]; rw [h0_eq]; dsimp only [I_shoot, w_lo] at hw₀_I; linarith [hw₀_I.1]
    have hf₂_0 : 0 < f₂ 0 := by
      dsimp only [f₂]; rw [h0_eq]; exact hQ_pos_at_init w₀ hw₀_I
    have hte_pos : 0 < t_e := by
      refine lt_of_le_of_ne hte_mem.1.1 fun h0 ↦ ?_
      rw [← h0] at hte_mem
      rcases hte_mem.2 with h | h <;> linarith
    have hte_lt_max : t_e < η_max := by
      refine lt_of_le_of_ne hte_mem.1.2 fun heq ↦ ?_
      rcases hte_mem.2 with h1 | h2
      · by_cases hlt : f₁ t_e < 0
        · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hte_pos.le hf₁_cont.continuousOn
            ⟨hlt.le, hf₁_0.le⟩
          have hs_ne : s ≠ t_e := fun h ↦ by linarith [h ▸ hs_eq]
          have hle_s : t_e ≤ s := hte_min ⟨⟨hs_mem.1, hs_mem.2.trans hte_mem.1.2⟩, Or.inl hs_eq.le⟩
          exact (lt_of_le_of_ne hs_mem.2 hs_ne).not_ge hle_s
        · have hle1 : t_e ≤ η₁ := hte_min ⟨⟨hη₁.le, le_max_left _ _⟩, Or.inl hexit₁.le⟩
          have hne1 : t_e ≠ η₁ := fun h ↦ by
            have hf1_eq : f₁ η₁ = f₁ t_e := congrArg f₁ h.symm
            dsimp only [f₁] at hf1_eq hlt; linarith
          have hlt1 : t_e < η₁ := lt_of_le_of_ne hle1 hne1
          have hmax1 : η₁ ≤ η_max := le_max_left _ _
          linarith
      · by_cases hlt : f₂ t_e < 0
        · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hte_pos.le hf₂_cont.continuousOn
            ⟨hlt.le, hf₂_0.le⟩
          have hs_ne : s ≠ t_e := fun h ↦ by linarith [h ▸ hs_eq]
          have hle_s : t_e ≤ s := hte_min ⟨⟨hs_mem.1, hs_mem.2.trans hte_mem.1.2⟩, Or.inr hs_eq.le⟩
          exact (lt_of_le_of_ne hs_mem.2 hs_ne).not_ge hle_s
        · have hle2 : t_e ≤ η₂ := hte_min ⟨⟨hη₂.le, le_max_right _ _⟩, Or.inr hexit₂.le⟩
          have hne2 : t_e ≠ η₂ := fun h ↦ by
            have hf2_eq : f₂ η₂ = f₂ t_e := congrArg f₂ h.symm
            dsimp only [f₂] at hf2_eq hlt; linarith
          have hlt2 : t_e < η₂ := lt_of_le_of_ne hle2 hne2
          have hmax2 : η₂ ≤ η_max := le_max_right _ _
          linarith
    have hf_ge : 0 ≤ f₁ t_e ∧ 0 ≤ f₂ t_e := by
      refine ⟨?_, ?_⟩
      · by_contra hlt
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hte_pos.le hf₁_cont.continuousOn
          ⟨(not_le.mp hlt).le, hf₁_0.le⟩
        have hs_ne : s ≠ t_e := fun h ↦ by linarith [h ▸ hs_eq]
        have hle_s : t_e ≤ s := hte_min ⟨⟨hs_mem.1, hs_mem.2.trans hte_mem.1.2⟩, Or.inl hs_eq.le⟩
        exact (lt_of_le_of_ne hs_mem.2 hs_ne).not_ge hle_s
      · by_contra hlt
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hte_pos.le hf₂_cont.continuousOn
          ⟨(not_le.mp hlt).le, hf₂_0.le⟩
        have hs_ne : s ≠ t_e := fun h ↦ by linarith [h ▸ hs_eq]
        have hle_s : t_e ≤ s := hte_min ⟨⟨hs_mem.1, hs_mem.2.trans hte_mem.1.2⟩, Or.inr hs_eq.le⟩
        exact (lt_of_le_of_ne hs_mem.2 hs_ne).not_ge hle_s
    have hbox_te := hbox_max t_e hte_mem.1
    rcases hte_mem.2 with h1_le | h2_le
    · have hf₁_eq : f₁ t_e = 0 := le_antisymm h1_le hf_ge.1
      have hno_f2 : ∀ s ∈ Icc t_e η_max, 0 < f₂ s := by
        intro s hs
        by_contra hbad
        let S₂ : Set ℝ := Icc t_e η_max ∩ {u : ℝ | f₂ u ≤ 0}
        have hS₂_comp : IsCompact S₂ :=
          isCompact_Icc.inter_right (isClosed_le hf₂_cont continuous_const)
        obtain ⟨t₂, ht₂_mem, ht₂_min⟩ := hS₂_comp.exists_isMinOn ⟨s, hs, not_lt.mp hbad⟩
          continuous_id.continuousOn
        have hf₂_te_pos : 0 < f₂ t_e := by
          dsimp only [f₂]
          have hw_eq : (γ w₀ t_e).2 = q_e * (γ w₀ t_e).1 := by dsimp only [f₁] at hf₁_eq; linarith
          rw [hw_eq, lensPolyQ_at_qey m n hq0.ne']
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
            (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
              hbox_te.1.1 hbox_te.1.2)
        have ht₂_gt : t_e < t₂ := by
          refine lt_of_le_of_ne ht₂_mem.1.1 fun heq ↦ ?_
          rw [← heq] at ht₂_mem; exact hf₂_te_pos.not_ge ht₂_mem.2
        have hf₂_t₂ : f₂ t₂ = 0 := by
          refine le_antisymm ht₂_mem.2 ?_
          by_contra hlt2
          obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' ht₂_gt.le hf₂_cont.continuousOn
            ⟨(not_le.mp hlt2).le, hf₂_te_pos.le⟩
          have hu_ne : u ≠ t₂ := fun h ↦ by linarith [h ▸ hu_eq]
          have hle_u : t₂ ≤ u := ht₂_min ⟨⟨hu_mem.1, hu_mem.2.trans ht₂_mem.1.2⟩, hu_eq.le⟩
          exact (lt_of_le_of_ne hu_mem.2 hu_ne).not_ge hle_u
        have hf₁_t₂_le : f₁ t₂ ≤ 0 := by
          by_contra hf₁_pos
          let S₁ : Set ℝ := Icc t_e t₂ ∩ {u : ℝ | f₁ u ≤ 0}
          have hS₁_comp : IsCompact S₁ := isCompact_Icc.inter_right
            (isClosed_le hf₁_cont continuous_const)
          obtain ⟨u_last, hul_mem, hul_max⟩ := hS₁_comp.exists_isMaxOn
            ⟨t_e, left_mem_Icc.mpr ht₂_gt.le, hf₁_eq.le⟩ continuous_id.continuousOn
          have hul_lt : u_last < t₂ := by
            refine lt_of_le_of_ne hul_mem.1.2 fun heq ↦ ?_
            rw [heq] at hul_mem; exact hf₁_pos hul_mem.2
          have hf₁_ul : f₁ u_last = 0 := by
            refine le_antisymm hul_mem.2 ?_
            by_contra hlt_ul
            obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hul_lt.le hf₁_cont.continuousOn
              ⟨(not_le.mp hlt_ul).le, (not_le.mp hf₁_pos).le⟩
            have hu_ne : u ≠ u_last := fun h ↦ by linarith [h ▸ hu_eq]
            have hle_u : u ≤ u_last := hul_max ⟨⟨hul_mem.1.1.trans hu_mem.1, hu_mem.2⟩, hu_eq.le⟩
            exact (lt_of_le_of_ne hu_mem.1 hu_ne.symm).not_ge hle_u
          have hul_in_max : u_last ∈ Icc (0 : ℝ) η_max :=
            ⟨hte_mem.1.1.trans hul_mem.1.1, hul_mem.1.2.trans ht₂_mem.1.2⟩
          have hf₂_ul_pos : 0 < f₂ u_last := by
            by_contra hle_ul
            have hul_ge_t₂ : t₂ ≤ u_last := ht₂_min
              ⟨⟨hul_mem.1.1, hul_mem.1.2.trans ht₂_mem.1.2⟩, not_lt.mp hle_ul⟩
            linarith
          have hd_ul := deriv_sub_qey_along_clamped m n hK (1 / 2, w₀) u_last
            (hγ_box_of_lens (hbox_max u_last hul_in_max).1 (hbox_max u_last hul_in_max).2)
          have hd_ul_neg : -(q_e + Da) * lensPolyQ α m n (γ w₀ u_last).1 (γ w₀ u_last).2 -
              q_e * (1 / (PeInv * (q_e + Da)) *
                (q_e * (γ w₀ u_last).1 - (γ w₀ u_last).2)) < 0 := by
            have h0_diff : q_e * (γ w₀ u_last).1 - (γ w₀ u_last).2 = 0 := by
              dsimp only [f₁] at hf₁_ul; linarith
            rw [h0_diff, mul_zero, mul_zero, sub_zero]
            exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) hf₂_ul_pos
          have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ul).mono_left
            (nhdsWithin_mono u_last fun x (hx : x ∈ Ioi u_last) ↦ ne_of_gt hx)
          have hne : (𝓝[>] u_last).NeBot := nhdsWithin_Ioi_neBot le_rfl
          obtain ⟨u, ⟨hsl_neg, hu_gt⟩, hu_lt⟩ :=
            (((hsl.eventually (Iio_mem_nhds hd_ul_neg)).and self_mem_nhdsWithin).and
              (nhdsWithin_le_nhds (Iio_mem_nhds hul_lt))).exists
          rw [slope_def_field] at hsl_neg
          have hfu_neg : f₁ u < 0 := by
            have hnum : f₁ u - f₁ u_last < 0 :=
              (div_neg_iff.mp hsl_neg).resolve_left (fun h ↦ (sub_pos.mpr hu_gt).not_gt h.2) |>.1
            linarith
          have hu_le_ul : u ≤ u_last := hul_max ⟨⟨hul_mem.1.1.trans hu_gt.le, hu_lt.le⟩, hfu_neg.le⟩
          linarith
        have hbox_t₂ := hbox_max t₂ ⟨hte_mem.1.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩
        have hQ_ge : lensPolyQ α m n (γ w₀ t₂).1 (q_e * (γ w₀ t₂).1) ≤ f₂ t₂ := by
          dsimp only [f₁] at hf₁_t₂_le
          dsimp only [f₂]
          rcases eq_or_lt_of_le (sub_nonpos.mp hf₁_t₂_le) with heq | hlt
          · rw [heq]
          · exact (lensPolyQ_strictAnti_w hα0 hα1 hn hbox_t₂.1.1.le hbox_t₂.2.1.le
              (by nlinarith [hq0, hbox_t₂.1.2]) hlt).le
        have hQ_qey_pos : 0 < lensPolyQ α m n (γ w₀ t₂).1 (q_e * (γ w₀ t₂).1) := by
          rw [lensPolyQ_at_qey m n hq0.ne']
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
            (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
              hbox_t₂.1.1 hbox_t₂.1.2)
        linarith
      have ht_lt_η₂ : t_e < η₂ := by
        by_contra hle
        have hmin := hte_min ⟨⟨hη₂.le, le_max_right _ _⟩, Or.inr hexit₂.le⟩
        have heq : t_e = η₂ := le_antisymm hmin (not_lt.mp hle)
        rw [heq] at hbox_te
        have hpos := hno_f2 η₂ ⟨heq.le, le_max_right _ _⟩
        exact hpos.not_gt hexit₂
      exact (hno_f2 η₂ ⟨ht_lt_η₂.le, le_max_right _ _⟩).not_gt hexit₂
    · have hf₂_eq : f₂ t_e = 0 := le_antisymm h2_le hf_ge.2
      have hno_f1 : ∀ s ∈ Icc t_e η_max, 0 < f₁ s := by
        intro s hs
        by_contra hbad
        let S₁ : Set ℝ := Icc t_e η_max ∩ {u : ℝ | f₁ u ≤ 0}
        have hS₁_comp : IsCompact S₁ :=
          isCompact_Icc.inter_right (isClosed_le hf₁_cont continuous_const)
        obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS₁_comp.exists_isMinOn ⟨s, hs, not_lt.mp hbad⟩
          continuous_id.continuousOn
        have hf₁_te_pos : 0 < f₁ t_e := by
          by_contra hle
          have hbox_te' := hbox_max t_e hte_mem.1
          dsimp only [f₁] at hle
          dsimp only [f₂] at hf₂_eq
          have hQ_ge : lensPolyQ α m n (γ w₀ t_e).1 (q_e * (γ w₀ t_e).1) ≤
              lensPolyQ α m n (γ w₀ t_e).1 (γ w₀ t_e).2 := by
            rcases eq_or_lt_of_le (sub_nonpos.mp (not_lt.mp hle)) with heq | hlt
            · rw [heq]
            · exact (lensPolyQ_strictAnti_w hα0 hα1 hn hbox_te'.1.1.le hbox_te'.2.1.le
                (by nlinarith [hq0, hbox_te'.1.2]) hlt).le
          have hQ_qey_pos : 0 < lensPolyQ α m n (γ w₀ t_e).1 (q_e * (γ w₀ t_e).1) := by
            rw [lensPolyQ_at_qey m n hq0.ne']
            exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
              (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
                hbox_te'.1.1 hbox_te'.1.2)
          linarith
        have ht₁_gt : t_e < t₁ := by
          refine lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ ?_
          rw [← heq] at ht₁_mem; exact hf₁_te_pos.not_ge ht₁_mem.2
        have hf₁_t₁ : f₁ t₁ = 0 := by
          refine le_antisymm ht₁_mem.2 ?_
          by_contra hlt1
          obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' ht₁_gt.le hf₁_cont.continuousOn
            ⟨(not_le.mp hlt1).le, hf₁_te_pos.le⟩
          have hu_ne : u ≠ t₁ := fun h ↦ by linarith [h ▸ hu_eq]
          exact (lt_of_le_of_ne hu_mem.2 hu_ne).not_ge
            (ht₁_min ⟨⟨hu_mem.1, hu_mem.2.trans ht₁_mem.1.2⟩, hu_eq.le⟩)
        have hbox_t₁ := hbox_max t₁ ⟨hte_mem.1.1.trans ht₁_mem.1.1, ht₁_mem.1.2⟩
        have hf₂_t₁_pos : 0 < f₂ t₁ := by
          dsimp only [f₂]
          have hw_eq : (γ w₀ t₁).2 = q_e * (γ w₀ t₁).1 := by dsimp only [f₁] at hf₁_t₁; linarith
          rw [hw_eq, lensPolyQ_at_qey m n hq0.ne']
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
            (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
              hbox_t₁.1.1 hbox_t₁.1.2)
        let S₂ : Set ℝ := Icc t_e t₁ ∩ {u : ℝ | f₂ u ≤ 0}
        have hS₂_comp : IsCompact S₂ := isCompact_Icc.inter_right
          (isClosed_le hf₂_cont continuous_const)
        obtain ⟨u_last, hul_mem, hul_max⟩ := hS₂_comp.exists_isMaxOn
          ⟨t_e, left_mem_Icc.mpr ht₁_gt.le, hf₂_eq.le⟩ continuous_id.continuousOn
        have hul_lt : u_last < t₁ := by
          refine lt_of_le_of_ne hul_mem.1.2 fun heq ↦ ?_
          rw [heq] at hul_mem; exact hf₂_t₁_pos.not_ge hul_mem.2
        have hf₂_ul : f₂ u_last = 0 := by
          refine le_antisymm hul_mem.2 ?_
          by_contra hlt_ul
          obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hul_lt.le hf₂_cont.continuousOn
            ⟨(not_le.mp hlt_ul).le, hf₂_t₁_pos.le⟩
          have hu_ne : u ≠ u_last := fun h ↦ by linarith [h ▸ hu_eq]
          exact (lt_of_le_of_ne hu_mem.1 hu_ne.symm).not_ge
            (hul_max ⟨⟨hul_mem.1.1.trans hu_mem.1, hu_mem.2⟩, hu_eq.le⟩)
        have hul_in_max : u_last ∈ Icc (0 : ℝ) η_max :=
          ⟨hte_mem.1.1.trans hul_mem.1.1, hul_mem.1.2.trans ht₁_mem.1.2⟩
        have hf₁_ul_pos : 0 < f₁ u_last := by
          by_contra hle_ul
          have hul_ge_t₁ : t₁ ≤ u_last := ht₁_min
            ⟨⟨hul_mem.1.1, hul_mem.1.2.trans ht₁_mem.1.2⟩, not_lt.mp hle_ul⟩
          linarith
        have hbox_ul := hbox_max u_last hul_in_max
        have hd_ul := deriv_lensPolyQ_along_clamped m n hK (1 / 2, w₀) u_last
          (hγ_box_of_lens hbox_ul.1 hbox_ul.2)
        dsimp only at hd_ul
        have hv2_ul : (planarField Da PeInv α q_e m n (γ w₀ u_last)).2 = 0 := by
          rw [planarField_def]
          have : (1 - α) * (γ w₀ u_last).2 ^ n -
              α * (γ w₀ u_last).1 ^ m * (1 - (γ w₀ u_last).2) ^ n = -f₂ u_last := by
            dsimp only [f₂]; rw [lensPolyQ_def]; ring
          rw [this, hf₂_ul, neg_zero, mul_zero]
        have hv1_ul : (planarField Da PeInv α q_e m n (γ w₀ u_last)).1 < 0 := by
          rw [planarField_def]
          dsimp only [f₁] at hf₁_ul_pos
          exact mul_neg_of_pos_of_neg hc1_pos (by linarith)
        rw [hv2_ul] at hd_ul
        simp only [neg_zero, mul_zero, add_zero, sub_zero] at hd_ul
        have hd_ul_neg : α * ((m : ℝ) * (γ w₀ u_last).1 ^ (m - 1) *
            (planarField Da PeInv α q_e m n (γ w₀ u_last)).1) *
            (1 - (γ w₀ u_last).2) ^ n < 0 := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1 : (m : ℝ) * (γ w₀ u_last).1 ^ (m - 1) *
              (planarField Da PeInv α q_e m n (γ w₀ u_last)).1 < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hm_pos (pow_pos hbox_ul.1.1 _)) hv1_ul
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 h1)
            (pow_pos (by linarith [hbox_ul.2.2, hq1]) n)
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ul).mono_left
          (nhdsWithin_mono u_last fun x (hx : x ∈ Ioi u_last) ↦ ne_of_gt hx)
        have hne : (𝓝[>] u_last).NeBot := nhdsWithin_Ioi_neBot le_rfl
        obtain ⟨u, ⟨hsl_neg, hu_gt⟩, hu_lt⟩ :=
          (((hsl.eventually (Iio_mem_nhds hd_ul_neg)).and self_mem_nhdsWithin).and
            (nhdsWithin_le_nhds (Iio_mem_nhds hul_lt))).exists
        rw [slope_def_field] at hsl_neg
        have hfu_neg : f₂ u < 0 := by
          have hnum : f₂ u - f₂ u_last < 0 :=
            (div_neg_iff.mp hsl_neg).resolve_left (fun h ↦ (sub_pos.mpr hu_gt).not_gt h.2) |>.1
          linarith
        have hu_le_ul : u ≤ u_last := hul_max ⟨⟨hul_mem.1.1.trans hu_gt.le, hu_lt.le⟩, hfu_neg.le⟩
        linarith
      have ht_lt_η₁ : t_e < η₁ := by
        by_contra hle
        have hmin := hte_min ⟨⟨hη₁.le, le_max_left _ _⟩, Or.inl hexit₁.le⟩
        have heq : t_e = η₁ := le_antisymm hmin (not_lt.mp hle)
        have hpos := hno_f1 η₁ ⟨heq.le, le_max_left _ _⟩
        exact hpos.not_gt hexit₁
      exact (hno_f1 η₁ ⟨ht_lt_η₁.le, le_max_left _ _⟩).not_gt hexit₁
  have hex_w₀ : ∃ w₀ ∈ I_shoot, w₀ ∉ U_bot ∧ w₀ ∉ U_top := by
    by_contra hall
    push Not at hall
    have hsub : I_shoot ⊆ U_bot ∪ U_top := fun w hw ↦
      by_cases (fun hb : w ∈ U_bot ↦ Or.inl hb) (fun hnb ↦ Or.inr (hall w hw hnb))
    have hne1 : (I_shoot ∩ U_bot).Nonempty := by
      obtain ⟨w, hw⟩ := hU_bot_ne
      exact ⟨w, hw.1, hw⟩
    have hne2 : (I_shoot ∩ U_top).Nonempty := by
      obtain ⟨w, hw⟩ := hU_top_ne
      exact ⟨w, hw.1, hw⟩
    obtain ⟨w, _, hwb, hwt⟩ :=
      isPreconnected_Ioo U_bot U_top hU_bot_open hU_top_open hsub hne1 hne2
    exact Set.disjoint_left.mp hdisj hwb hwt
  obtain ⟨w₀, hw₀_I, hnot_bot, hnot_top⟩ := hex_w₀
  have h0_eq : γ w₀ 0 = (1 / 2, w₀) := ODE.globalSolution_zero V hK (1 / 2, w₀)
  have hw₀_gt : q_e / 2 < w₀ := hw₀_I.1
  have hw₀_lt : w₀ < q_e := hw₀_I.2.trans hw_star_lt
  have hQ₀ : 0 < lensPolyQ α m n (1 / 2) w₀ := hQ_pos_at_init w₀ hw₀_I
  have hfwd_lens := forward_stays_in_trappingLens hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips hK
    hw₀_gt hw₀_lt hQ₀
    (fun η hη hbox hexit ↦ hnot_bot ⟨hw₀_I, η, hη, hbox, hexit⟩)
    (fun η hη hbox hexit ↦ hnot_top ⟨hw₀_I, η, hη, hbox, hexit⟩)
  have hbwd_lens := backward_stays_in_trappingLens hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips hK
    hw₀_gt hw₀_lt hQ₀
  have hall_lens : ∀ η : ℝ, InTrappingLens α q_e m n (γ w₀ η) := fun η ↦
    le_total 0 η |>.elim (hfwd_lens η) (hbwd_lens η)
  refine ⟨fun η ↦ (γ w₀ η).1, fun η ↦ (γ w₀ η).2, ?_, hall_lens, ?_, ?_⟩
  · dsimp only; rw [h0_eq]
  · intro η
    have hin := (inTrappingLens_iff _ _ _ _ _).mp (hall_lens η)
    have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) η
    dsimp only [V] at hγ
    rw [clampedPlanarField_def,
      clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := γ w₀ η)).comp_hasDerivAt η hγ
  · intro η
    have hin := (inTrappingLens_iff _ _ _ _ _).mp (hall_lens η)
    have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) η
    dsimp only [V] at hγ
    rw [clampedPlanarField_def,
      clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := γ w₀ η)).comp_hasDerivAt η hγ

end PlanarConnectednessShooting

end Papers.arxiv_2507_16404
