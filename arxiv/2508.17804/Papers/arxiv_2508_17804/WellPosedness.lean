module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Sipione, Giacomo Como, "On the
   Stability of Dynamical Multi-Commodity Flow Networks", arXiv:2508.17804,
   https://arxiv.org/abs/2508.17804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2508_17804.FlowNetwork

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Forward Well-Posedness, Semiflow, and Stability Definitions

Global forward existence and uniqueness on `[0, ∞)` for multi-commodity dynamical flow networks
(Lemma 1), semiflow properties, and `ℓ₁`-stability / attraction
definitions.

## Main declarations

* `Papers.arxiv_2508_17804.DynamicalFlowNetwork.existsUnique_sol_on_Icc`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.semiflow`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.semiflow_add`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.continuousOn_semiflow`.
* `Papers.arxiv_2508_17804.TransportationNetwork.l1Ball`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.IsEquilibrium`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.IsStable`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.regionOfAttraction`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.IsAsymptoticallyStable`,
  `Papers.arxiv_2508_17804.DynamicalFlowNetwork.IsGloballyAsymptoticallyStable`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section II.B, Lemma 1 and Appendix A:
  `DynamicalFlowNetwork.existsUnique_sol_on_Icc`, `DynamicalFlowNetwork.semiflow`,
  `DynamicalFlowNetwork.hasDerivWithinAt_semiflow`,
  `DynamicalFlowNetwork.eq_semiflow_of_hasDerivWithinAt`,
  `DynamicalFlowNetwork.semiflow_add`, `DynamicalFlowNetwork.continuousOn_semiflow`.
* Section II.B stability definitions: `TransportationNetwork.l1Ball`,
  `DynamicalFlowNetwork.IsEquilibrium`, `DynamicalFlowNetwork.IsStable`,
  `DynamicalFlowNetwork.regionOfAttraction`, `DynamicalFlowNetwork.IsAsymptoticallyStable`,
  `DynamicalFlowNetwork.IsGloballyAsymptoticallyStable`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

namespace DynamicalFlowNetwork

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K]
variable {M : TransportationNetwork V E K}

private lemma hasDerivAt_sq_min_zero_local (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- **Bounded-interval well-posedness (Lemma 1)**: for every
`x₀ ∈ M.stateSpace` and `T ≥ 0`, there exists a unique continuous curve `x : ℝ → E × K → ℝ` on
`Icc 0 T` with `x 0 = x₀`, `x t ∈ M.stateSpace` for `t ∈ Icc 0 T`, and
`HasDerivAt x (N.vectorField (x t)) t` for `t ∈ Ioo 0 T`. -/
theorem existsUnique_sol_on_Icc (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → E × K → ℝ, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ M.stateSpace) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (N.vectorField (x t)) t) ∧
      ∀ y : ℝ → E × K → ℝ, ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Icc 0 T, y t ∈ M.stateSpace) →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (N.vectorField (y t)) t) → EqOn y x (Icc 0 T) := by
  let lamTot : ℝ := ∑ p, N.inflow p
  have hlam_nn : 0 ≤ lamTot := Finset.sum_nonneg fun p _ ↦ N.isExogenousInflow.nonneg p
  let R : ℝ := l1Norm x₀ + lamTot * T + 1
  have hR_pos : 0 < R := by linarith [l1Norm_nonneg x₀, mul_nonneg hlam_nn hT]
  obtain ⟨L, hL⟩ := N.exists_lipschitzOnWith_vectorField hR_pos.le
  let vR : ℝ → (E × K → ℝ) → (E × K → ℝ) := fun _ x ↦ N.vectorField (clampNonnegBox R x)
  have hvR_cont : ∀ x, ContinuousOn (fun t ↦ vR t x) (Icc 0 T) := fun _ ↦ continuousOn_const
  have hvR_lip : ∀ t ∈ Icc 0 T, LipschitzWith L (vR t) := fun _ _ ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hxB : clampNonnegBox R x ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ R} :=
      ⟨clampNonnegBox_nonneg R x, clampNonnegBox_le hR_pos.le x⟩
    have hyB : clampNonnegBox R y ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ R} :=
      ⟨clampNonnegBox_nonneg R y, clampNonnegBox_le hR_pos.le y⟩
    exact (hL.dist_le_mul _ hxB _ hyB).trans
      (mul_le_mul_of_nonneg_left ((lipschitzWith_one_clampNonnegBox R).dist_le_mul x y |>.trans_eq
        (by simp)) L.coe_nonneg)
  obtain ⟨x, hx_cont, hx0_eq, _, hx_deriv, _⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hT hvR_cont hvR_lip x₀
  have hx_nonneg : ∀ t ∈ Icc 0 T, x t ∈ M.stateSpace := by
    let Eneg : ℝ → ℝ := fun t ↦ ∑ p : E × K, (min (x t p) 0) ^ 2
    have hE_cont : ContinuousOn Eneg (Icc 0 T) := by
      have hcoord (p : E × K) : ContinuousOn (fun t ↦ x t p) (Icc 0 T) :=
        (continuous_apply p).comp_continuousOn hx_cont
      change ContinuousOn (fun t ↦ ∑ p : E × K, (min (x t p) 0) ^ 2) (Icc 0 T); fun_prop
    have hE0 : Eneg 0 = 0 := by
      simp only [Eneg, hx0_eq]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [min_eq_right (hx₀ p)]; norm_num
    let K_gron : ℝ := 2 * (Fintype.card (E × K) : ℝ) * (L : ℝ)
    have hK_nn : 0 ≤ K_gron := by positivity
    have hE_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt Eneg (∑ p, 2 * min (x t p) 0 * vR t (x t) p) t := by
      intro t ht
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hxp : HasDerivAt (fun s ↦ x s p) (vR t (x t) p) t :=
        (hasDerivAt_pi.mp (hx_deriv t ht)) p
      exact (hasDerivAt_sq_min_zero_local (x t p)).comp t hxp
    have hE_le : ∀ t ∈ Ioo 0 T, ∑ p, 2 * min (x t p) 0 * vR t (x t) p ≤ K_gron * Eneg t := by
      intro t ht
      let y : E × K → ℝ := fun p ↦ max (x t p) 0
      have hy_clamp : clampNonnegBox R y = clampNonnegBox R (x t) := by
        ext p; simp only [clampNonnegBox_def, y]
        rcases le_total (x t p) 0 with hle | hge
        · rw [max_eq_right hle, min_eq_right hR_pos.le, max_self,
            min_eq_right (hle.trans hR_pos.le), max_eq_left hle]
        · rw [max_eq_left hge]
      have hdiff_norm : ‖x t - y‖ ≤ Real.sqrt (Eneg t) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro p
        have hmin : x t p - y p = min (x t p) 0 := by
          simp only [y]
          rcases le_total (x t p) 0 with h | h
          · rw [min_eq_left h, max_eq_right h, sub_zero]
          · rw [min_eq_right h, max_eq_left h, sub_self]
        rw [Real.norm_eq_abs, Pi.sub_apply, hmin, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun q ↦ (min (x t q) 0) ^ 2) (fun q _ ↦ sq_nonneg _)
            (Finset.mem_univ p))
      calc ∑ p, 2 * min (x t p) 0 * vR t (x t) p
          ≤ ∑ p, 2 * |min (x t p) 0| * |vR t (x t) p - vR t y p| := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rcases le_or_gt (x t p) 0 with hle | hgt
            · have hy0 : y p = 0 := max_eq_right hle
              have hvRy_nn : 0 ≤ vR t y p := by
                change 0 ≤ N.vectorField (clampNonnegBox R y) p
                refine N.vectorField_nonneg_of_eq_zero (clampNonnegBox_nonneg R y) ?_
                rw [clampNonnegBox_def, hy0, min_eq_right hR_pos.le, max_self]
              have hmin_nonpos : min (x t p) 0 ≤ 0 := min_le_right _ _
              have habs_min : |min (x t p) 0| = -min (x t p) 0 := abs_of_nonpos hmin_nonpos
              have hprod : 2 * min (x t p) 0 * vR t (x t) p =
                  2 * |min (x t p) 0| * (vR t y p - vR t (x t) p) -
                    2 * |min (x t p) 0| * vR t y p := by rw [habs_min]; ring
              rw [hprod]
              have h1 : 2 * |min (x t p) 0| * (vR t y p - vR t (x t) p) ≤
                  2 * |min (x t p) 0| * |vR t (x t) p - vR t y p| := by
                rw [abs_sub_comm]
                exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
              have h2 : 0 ≤ 2 * |min (x t p) 0| * vR t y p := by positivity
              linarith
            · simp [min_eq_right hgt.le]
        _ ≤ ∑ p, 2 * |min (x t p) 0| * ((L : ℝ) * ‖x t - y‖) := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlip := (hvR_lip t ⟨ht.1.le, ht.2.le⟩).dist_le_mul (x t) y
            rw [dist_eq_norm] at hlip
            exact ((Real.norm_eq_abs _).symm.le.trans
              (norm_le_pi_norm (vR t (x t) - vR t y) p)).trans hlip
        _ ≤ ∑ _p : E × K, 2 * Real.sqrt (Eneg t) * ((L : ℝ) * Real.sqrt (Eneg t)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hmin_le : |min (x t p) 0| ≤ Real.sqrt (Eneg t) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt
                (Finset.single_le_sum (f := fun q ↦ (min (x t q) 0) ^ 2) (fun q _ ↦ sq_nonneg _)
                  (Finset.mem_univ p))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hmin_le zero_le_two)
              (mul_le_mul_of_nonneg_left hdiff_norm L.coe_nonneg) (by positivity) (by positivity)
        _ = K_gron * Eneg t := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K_gron]
            have hsq : Real.sqrt (Eneg t) * Real.sqrt (Eneg t) = Eneg t :=
              Real.mul_self_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
            calc (Fintype.card (E × K) : ℝ) *
                  (2 * Real.sqrt (Eneg t) * ((L : ℝ) * Real.sqrt (Eneg t)))
                = 2 * (Fintype.card (E × K) : ℝ) * (L : ℝ) *
                    (Real.sqrt (Eneg t) * Real.sqrt (Eneg t)) := by ring
              _ = 2 * (Fintype.card (E × K) : ℝ) * (L : ℝ) * Eneg t := by rw [hsq]
    have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE0
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun t ht ↦ by rw [(hE_deriv t ht).deriv]; exact hE_le t ht)
    intro t ht p
    have hEt0 : Eneg t = 0 := hE_zero ht
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hEt0
    have hsq0 : min (x t p) 0 = 0 := sq_eq_zero_iff.mp (hEt0 p (Finset.mem_univ p))
    exact min_eq_right_iff.mp hsq0
  have hx_le_R : ∀ t ∈ Icc 0 T, ∀ p, x t p ≤ R := by
    let S : ℝ → ℝ := fun t ↦ ∑ p : E × K, x t p
    have hS_cont : ContinuousOn S (Icc 0 T) := by
      have hcoord (p : E × K) : ContinuousOn (fun t ↦ x t p) (Icc 0 T) :=
        (continuous_apply p).comp_continuousOn hx_cont
      change ContinuousOn (fun t ↦ ∑ p : E × K, x t p) (Icc 0 T); fun_prop
    have hS_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt S (∑ p, vR t (x t) p) t := fun t ht ↦
      HasDerivAt.fun_sum fun p _ ↦ (hasDerivAt_pi.mp (hx_deriv t ht)) p
    have hS_bound : ∀ t ∈ Ioo 0 T, ∑ p, vR t (x t) p ≤ lamTot := by
      intro t _
      change ∑ p : E × K, N.vectorField (clampNonnegBox R (x t)) p ≤ ∑ p : E × K, N.inflow p
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      exact Finset.sum_le_sum fun k _ ↦
        N.sum_vectorField_le_sum_inflow (clampNonnegBox_nonneg R (x t)) k
    have hlin_cont : ContinuousOn (fun t ↦ S t - lamTot * t) (Icc 0 T) :=
      hS_cont.sub (continuous_const.mul continuous_id).continuousOn
    have hlin_deriv : ∀ t ∈ interior (Icc 0 T),
        HasDerivWithinAt (fun s ↦ S s - lamTot * s) (∑ p, vR t (x t) p - lamTot)
          (interior (Icc 0 T)) t := by
      intro t ht; rw [interior_Icc] at ht
      have h1 := (hS_deriv t ht).sub ((hasDerivAt_id t).const_mul lamTot)
      convert h1.hasDerivWithinAt using 1
      · ext u; simp [S]
      · ring
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ ∑ p, vR t (x t) p - lamTot) (convex_Icc 0 T) hlin_cont hlin_deriv
      (fun t ht ↦ by rw [interior_Icc] at ht; exact sub_nonpos.mpr (hS_bound t ht))
    have hS0 : S 0 = l1Norm x₀ := by
      simp only [S, hx0_eq, l1Norm_def]
      exact Finset.sum_congr rfl fun p _ ↦ (abs_of_nonneg (hx₀ p)).symm
    intro t ht p
    have hSt_le : S t ≤ R := by
      have h1 := hanti ⟨le_rfl, hT⟩ ht ht.1
      dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h1
      rw [hS0, mul_zero, sub_zero] at h1
      have h2 : lamTot * t ≤ lamTot * T := mul_le_mul_of_nonneg_left ht.2 hlam_nn
      dsimp [R]; linarith
    exact (Finset.single_le_sum (fun q _ ↦ hx_nonneg t ht q) (Finset.mem_univ p)).trans hSt_le
  have hx_unclamped : ∀ t ∈ Ioo 0 T, HasDerivAt x (N.vectorField (x t)) t := by
    intro t ht
    have hcl : clampNonnegBox R (x t) = x t :=
      clampNonnegBox_eq_self (hx_nonneg t ⟨ht.1.le, ht.2.le⟩) (hx_le_R t ⟨ht.1.le, ht.2.le⟩)
    simpa only [vR, hcl] using hx_deriv t ht
  refine ⟨x, hx_cont, hx0_eq, hx_nonneg, hx_unclamped, ?_⟩
  intro y hy_cont hy0 hy_nn hy_deriv
  by_cases hT0 : T = 0
  · subst hT0; intro t ht; obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hy0.trans hx0_eq.symm
  · obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.exists_norm_le
    let R' : ℝ := max R (max 0 M0)
    have hR'_nn : 0 ≤ R' := le_trans hR_pos.le (le_max_left R _)
    obtain ⟨L', hL'⟩ := N.exists_lipschitzOnWith_vectorField hR'_nn
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t ↦ y t - x t)
      (f' := fun t ↦ N.vectorField (y t) - N.vectorField (x t))
      (K := (L' : ℝ)) (ε := 0) (δ := 0)
      (hy_cont.sub hx_cont)
      (fun t ht ↦ ?_)
      (by rw [hy0, hx0_eq, sub_self, norm_zero])
      (fun t ht ↦ ?_)
    · intro t ht
      have hle := hgron t ht
      rw [gronwallBound_ε0_δ0] at hle
      exact dist_le_zero.mp (by simpa only [dist_eq_norm] using hle)
    · have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hy0_d : HasDerivWithinAt y (N.vectorField (y 0)) (Ici 0) 0 := by
          have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
          have hyd := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 T)
            (e := N.vectorField (y 0))
            (fun s hs ↦ ((hy_deriv s hs).differentiableAt).differentiableWithinAt)
            ((hy_cont 0 ⟨le_rfl, hT⟩).mono fun _ h ↦ ⟨le_of_lt h.1, le_of_lt h.2⟩)
            (Ioo_mem_nhdsGT hT_pos) ?_
          · exact hyd
          · have hcongr : EqOn (deriv y) (fun s ↦ N.vectorField (y s)) (Ioo 0 T) :=
              fun s hs ↦ (hy_deriv s hs).deriv
            have hlim : Tendsto (fun s ↦ N.vectorField (y s)) (𝓝[>] 0)
                (𝓝 (N.vectorField (y 0))) := by
              have hc : ContinuousOn (fun s ↦ N.vectorField (y s)) (Icc 0 T) :=
                hL'.continuousOn.comp hy_cont fun s hs ↦ ⟨hy_nn s hs, fun p ↦
                  (le_abs_self (y s p)).trans
                    (((Real.norm_eq_abs (y s p)).symm.le.trans (norm_le_pi_norm (y s) p)).trans
                      ((hM0 (y s) ⟨s, hs, rfl⟩).trans
                        ((le_max_right 0 M0).trans (le_max_right R _))))⟩
              exact (hc 0 ⟨le_rfl, hT⟩).mono_left
                (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT_pos))
            exact hlim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hT_pos) fun _ h ↦
              (hcongr h).symm)
        have hx0_d : HasDerivWithinAt x (N.vectorField (x 0)) (Ici 0) 0 := by
          have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
          have hxd := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 T)
            (e := N.vectorField (x 0))
            (fun s hs ↦ ((hx_unclamped s hs).differentiableAt).differentiableWithinAt)
            ((hx_cont 0 ⟨le_rfl, hT⟩).mono fun _ h ↦ ⟨le_of_lt h.1, le_of_lt h.2⟩)
            (Ioo_mem_nhdsGT hT_pos) ?_
          · exact hxd
          · have hcongr : EqOn (deriv x) (fun s ↦ N.vectorField (x s)) (Ioo 0 T) :=
              fun s hs ↦ (hx_unclamped s hs).deriv
            have hlim : Tendsto (fun s ↦ N.vectorField (x s)) (𝓝[>] 0)
                (𝓝 (N.vectorField (x 0))) := by
              have hc : ContinuousOn (fun s ↦ N.vectorField (x s)) (Icc 0 T) :=
                hL'.continuousOn.comp hx_cont fun s hs ↦ ⟨hx_nonneg s hs, fun p ↦
                  (hx_le_R s hs p).trans (le_max_left R _)⟩
              exact (hc 0 ⟨le_rfl, hT⟩).mono_left
                (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT_pos))
            exact hlim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hT_pos) fun _ h ↦
              (hcongr h).symm)
        exact hy0_d.sub hx0_d
      · have hs_ioo : t ∈ Ioo 0 T := ⟨ht_pos, ht.2⟩
        exact ((hy_deriv t hs_ioo).sub (hx_unclamped t hs_ioo)).hasDerivWithinAt
    · have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      have hy_box : y t ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ R'} := ⟨hy_nn t ht_mem, fun p ↦
        (le_abs_self (y t p)).trans
          (((Real.norm_eq_abs (y t p)).symm.le.trans (norm_le_pi_norm (y t) p)).trans
            ((hM0 (y t) ⟨t, ht_mem, rfl⟩).trans ((le_max_right 0 M0).trans (le_max_right R _))))⟩
      have hx_box : x t ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ R'} := ⟨hx_nonneg t ht_mem, fun p ↦
        (hx_le_R t ht_mem p).trans (le_max_left R _)⟩
      rw [← dist_eq_norm, ← dist_eq_norm, add_zero]
      exact hL'.dist_le_mul (y t) hy_box (x t) hx_box

/-- Global forward semiflow `φ : ℝ → (E × K → ℝ) → (E × K → ℝ)` (Lemma 1):
for `t ≥ 0` and `x₀ ∈ M.stateSpace`, `N.semiflow t x₀` is the unique forward solution at time `t`
starting at `x₀`. -/
noncomputable def semiflow (N : DynamicalFlowNetwork M) [DecidableEq V]
    (t : ℝ) (x₀ : E × K → ℝ) : E × K → ℝ :=
  if h : 0 ≤ t ∧ ∀ p, 0 ≤ x₀ p then
    (N.existsUnique_sol_on_Icc h.2 h.1).choose t
  else x₀

theorem semiflow_def (N : DynamicalFlowNetwork M) [DecidableEq V]
    (t : ℝ) (x₀ : E × K → ℝ) :
    N.semiflow t x₀ =
      if h : 0 ≤ t ∧ ∀ p, 0 ≤ x₀ p then
        (N.existsUnique_sol_on_Icc h.2 h.1).choose t
      else x₀ := by rfl

/-- On any interval `Icc 0 T`, `t ↦ N.semiflow t x₀` coincides with the unique solution from
`existsUnique_sol_on_Icc`. -/
theorem semiflow_eq_choose_on_Icc (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    N.semiflow t x₀ = (N.existsUnique_sol_on_Icc hx₀ hT).choose t := by
  have h1 := (N.existsUnique_sol_on_Icc hx₀ ht.1).choose_spec
  have h2 := (N.existsUnique_sol_on_Icc hx₀ hT).choose_spec
  rw [semiflow_def]
  split_ifs with h
  · exact (h1.2.2.2.2 _ (h2.1.mono (Icc_subset_Icc_right ht.2)) h2.2.1
      (fun s hs ↦ h2.2.2.1 s (Icc_subset_Icc_right ht.2 hs))
      (fun s hs ↦ h2.2.2.2.1 s (Ioo_subset_Ioo_right ht.2 hs)) ⟨ht.1, le_rfl⟩).symm
  · exact absurd ⟨ht.1, hx₀⟩ h

@[simp] theorem semiflow_zero (N : DynamicalFlowNetwork M) [DecidableEq V] (x₀ : E × K → ℝ) :
    N.semiflow 0 x₀ = x₀ := by
  rw [semiflow_def]
  split_ifs with h
  · exact (N.existsUnique_sol_on_Icc h.2 le_rfl).choose_spec.2.1
  · rfl

theorem semiflow_mem_stateSpace (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {t : ℝ} (ht : 0 ≤ t) :
    N.semiflow t x₀ ∈ M.stateSpace := by
  rw [semiflow_def]
  split_ifs with h
  · exact (N.existsUnique_sol_on_Icc h.2 ht).choose_spec.2.2.1 t ⟨ht, le_rfl⟩
  · exact absurd ⟨ht, hx₀⟩ h

theorem continuousOn_semiflow_time (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) :
    ContinuousOn (fun t ↦ N.semiflow t x₀) (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
  have hspec := (N.existsUnique_sol_on_Icc hx₀ hT).choose_spec
  have heq : EqOn (fun s ↦ N.semiflow s x₀) (N.existsUnique_sol_on_Icc hx₀ hT).choose
      (Icc 0 (t + 1)) := fun s hs ↦ N.semiflow_eq_choose_on_Icc hx₀ hT hs
  have hcont := (hspec.1.congr heq) t ⟨ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith : t < t + 1))
  exact hcont.mono_of_mem_nhdsWithin hmem

theorem hasDerivAt_semiflow (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ N.semiflow s x₀) (N.vectorField (N.semiflow t x₀)) t := by
  have hT : 0 ≤ t + 1 := by linarith
  have hspec := (N.existsUnique_sol_on_Icc hx₀ hT).choose_spec
  have hev : (fun s ↦ N.semiflow s x₀) =ᶠ[𝓝 t] (N.existsUnique_sol_on_Icc hx₀ hT).choose := by
    filter_upwards [Ioo_mem_nhds ht (lt_add_one t)] with s hs
    exact N.semiflow_eq_choose_on_Icc hx₀ hT (Ioo_subset_Icc_self hs)
  have hd := hspec.2.2.2.1 t ⟨ht, lt_add_one t⟩
  rw [← N.semiflow_eq_choose_on_Icc hx₀ hT ⟨ht.le, by linarith⟩] at hd
  exact hd.congr_of_eventuallyEq hev

theorem hasDerivWithinAt_semiflow (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ N.semiflow s x₀) (N.vectorField (N.semiflow t x₀)) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hspec := (N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose_spec
    let lamTot : ℝ := ∑ p, N.inflow p
    have hlam_nn : 0 ≤ lamTot := Finset.sum_nonneg fun p _ ↦ N.isExogenousInflow.nonneg p
    obtain ⟨_, hL⟩ := N.exists_lipschitzOnWith_vectorField (r := l1Norm x₀ + lamTot + 1)
      (by linarith [l1Norm_nonneg x₀])
    have hbox : ∀ s ∈ Icc (0 : ℝ) 1,
        N.semiflow s x₀ ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ l1Norm x₀ + lamTot + 1} := by
      intro s hs
      refine ⟨N.semiflow_mem_stateSpace hx₀ hs.1, fun p ↦ ?_⟩
      rw [N.semiflow_eq_choose_on_Icc hx₀ zero_le_one hs]
      have hS_le : ∑ q, (N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose s q ≤
          l1Norm x₀ + lamTot := by
        let S : ℝ → ℝ := fun r ↦ ∑ q, (N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose r q
        have hSc : ContinuousOn S (Icc 0 1) := by
          have hc (q : E × K) : ContinuousOn
              (fun r ↦ (N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose r q) (Icc 0 1) :=
            (continuous_apply q).comp_continuousOn hspec.1
          change ContinuousOn (fun r ↦ ∑ q, _) (Icc 0 1); fun_prop
        have hSd : ∀ r ∈ interior (Icc (0 : ℝ) 1),
            HasDerivWithinAt (fun u ↦ S u - lamTot * u)
              (∑ q, N.vectorField ((N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose r) q - lamTot)
              (interior (Icc 0 1)) r := by
          intro r hr; rw [interior_Icc] at hr
          have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
            (hasDerivAt_pi.mp (hspec.2.2.2.1 r hr)) q).sub ((hasDerivAt_id r).const_mul lamTot)
          convert h1.hasDerivWithinAt using 1
          · ext u; simp [S]
          · ring
        have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun r ↦
            ∑ q, N.vectorField ((N.existsUnique_sol_on_Icc hx₀ zero_le_one).choose r) q - lamTot)
          (convex_Icc 0 1) (hSc.sub (continuous_const.mul continuous_id).continuousOn) hSd
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            refine sub_nonpos.mpr ?_
            dsimp [lamTot]
            rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
            exact Finset.sum_le_sum fun k _ ↦
              N.sum_vectorField_le_sum_inflow (hspec.2.2.1 r (Ioo_subset_Icc_self hr)) k)
        have h1 := hanti ⟨le_rfl, zero_le_one⟩ hs hs.1
        have hS0 : S 0 = l1Norm x₀ := by
          simp only [S, hspec.2.1, l1Norm_def]
          exact Finset.sum_congr rfl fun q _ ↦ (abs_of_nonneg (hx₀ q)).symm
        dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h1
        rw [hS0, mul_zero, sub_zero] at h1
        have h2 : lamTot * s ≤ lamTot := mul_le_of_le_one_right hlam_nn hs.2
        linarith
      exact (Finset.single_le_sum (fun q _ ↦ hspec.2.2.1 s hs q) (Finset.mem_univ p)).trans
        (by linarith)
    have hcont_on : ContinuousOn (fun s ↦ N.vectorField (N.semiflow s x₀)) (Icc 0 1) :=
      hL.continuousOn.comp (N.continuousOn_semiflow_time hx₀ |>.mono Icc_subset_Ici_self) hbox
    have hd := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1)
      (e := N.vectorField (N.semiflow 0 x₀))
      (fun s hs ↦ ((N.hasDerivAt_semiflow hx₀ hs.1).differentiableAt).differentiableWithinAt)
      ((N.continuousOn_semiflow_time hx₀ 0 le_rfl).mono fun _ h ↦ le_of_lt h.1)
      (Ioo_mem_nhdsGT zero_lt_one) ?_
    · exact hd
    · have hcongr : EqOn (deriv fun s ↦ N.semiflow s x₀)
          (fun s ↦ N.vectorField (N.semiflow s x₀)) (Ioo 0 1) :=
        fun s hs ↦ (N.hasDerivAt_semiflow hx₀ hs.1).deriv
      have hlim : Tendsto (fun s ↦ N.vectorField (N.semiflow s x₀)) (𝓝[>] 0)
          (𝓝 (N.vectorField (N.semiflow 0 x₀))) :=
        (hcont_on 0 ⟨le_rfl, zero_le_one⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
      exact hlim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦
        (hcongr h).symm)
  · exact (N.hasDerivAt_semiflow hx₀ ht_pos).hasDerivWithinAt

/-- Uniqueness of forward solutions in `M.stateSpace` on `Ici 0`. -/
theorem eq_semiflow_of_hasDerivWithinAt (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {x : ℝ → E × K → ℝ} (hx0 : x 0 = x₀)
    (hx_mem : ∀ t ≥ 0, x t ∈ M.stateSpace)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (N.vectorField (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : x t = N.semiflow t x₀ := by
  have hspec := (N.existsUnique_sol_on_Icc hx₀ ht).choose_spec
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt x (N.vectorField (x s)) s := fun s hs ↦
    (hx_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have heq := hspec.2.2.2.2 x hcont hx0 (fun s hs ↦ hx_mem s hs.1) hder ⟨ht, le_rfl⟩
  exact heq.trans (N.semiflow_eq_choose_on_Icc hx₀ ht ⟨ht, le_rfl⟩).symm

/-- **Semiflow property (Lemma 1)**: `N.semiflow (s + t) x₀ =
N.semiflow t (N.semiflow s x₀)` for all `s, t ≥ 0` and `x₀ ∈ M.stateSpace`. -/
theorem semiflow_add (N : DynamicalFlowNetwork M) [DecidableEq V]
    {x₀ : E × K → ℝ} (hx₀ : x₀ ∈ M.stateSpace) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    N.semiflow (s + t) x₀ = N.semiflow t (N.semiflow s x₀) := by
  let y : ℝ → E × K → ℝ := fun r ↦ N.semiflow (s + r) x₀
  have hy0 : y 0 = N.semiflow s x₀ := by simp [y]
  have hy_mem : ∀ r ≥ 0, y r ∈ M.stateSpace := fun r hr ↦
    N.semiflow_mem_stateSpace hx₀ (add_nonneg hs hr)
  have hy_deriv : ∀ r ≥ 0, HasDerivWithinAt y (N.vectorField (y r)) (Ici 0) r := by
    intro r hr
    have hshift : HasDerivWithinAt (fun u : ℝ ↦ s + u) 1 (Ici 0) r := by
      have hd : HasDerivAt (fun u : ℝ ↦ s + u) 1 r := by
        simpa only [id_eq, zero_add] using (hasDerivAt_id r).const_add s
      exact hd.hasDerivWithinAt
    have hcomp := (N.hasDerivWithinAt_semiflow hx₀ (add_nonneg hs hr)).scomp r hshift
      (fun u hu ↦ mem_Ici.mpr (add_nonneg hs (mem_Ici.mp hu)))
    simpa only [Function.comp_def, one_smul, y] using hcomp
  exact N.eq_semiflow_of_hasDerivWithinAt (N.semiflow_mem_stateSpace hx₀ hs) hy0 hy_mem hy_deriv ht

/-- Continuity of the semiflow map `x ↦ N.semiflow t x` on `M.stateSpace` for every `t ≥ 0`. -/
theorem continuousOn_semiflow (N : DynamicalFlowNetwork M) [DecidableEq V]
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ N.semiflow t x) M.stateSpace := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let lamTot : ℝ := ∑ p, N.inflow p
  have hlam_nn : 0 ≤ lamTot := Finset.sum_nonneg fun p _ ↦ N.isExogenousInflow.nonneg p
  let R : ℝ := l1Norm x₀ + (Fintype.card (E × K) : ℝ) + lamTot * t + 1
  have hR_pos : 0 < R := by
    linarith [l1Norm_nonneg x₀, (Nat.cast_nonneg (Fintype.card (E × K)) : (0 : ℝ) ≤ _),
      mul_nonneg hlam_nn ht]
  obtain ⟨L, hL⟩ := N.exists_lipschitzOnWith_vectorField hR_pos.le
  let δ : ℝ := min 1 (ε / (2 * Real.exp ((L : ℝ) * t)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  have hx_le_R : ∀ y ∈ M.stateSpace, ‖y - x₀‖ < 1 → ∀ s ∈ Icc 0 t,
      N.semiflow s y ∈ {z ∈ M.stateSpace | ∀ p, z p ≤ R} := by
    intro y hy hynorm s hs
    refine ⟨N.semiflow_mem_stateSpace hy hs.1, fun p ↦ ?_⟩
    have hspec := (N.existsUnique_sol_on_Icc hy hs.1).choose_spec
    have hS_le : ∑ q, N.semiflow s y q ≤ l1Norm y + lamTot * s := by
      let S : ℝ → ℝ := fun r ↦ ∑ q, (N.existsUnique_sol_on_Icc hy hs.1).choose r q
      have hSc : ContinuousOn S (Icc 0 s) := by
        have hc (q : E × K) : ContinuousOn
            (fun r ↦ (N.existsUnique_sol_on_Icc hy hs.1).choose r q) (Icc 0 s) :=
          (continuous_apply q).comp_continuousOn hspec.1
        change ContinuousOn (fun r ↦ ∑ q, _) (Icc 0 s); fun_prop
      have hSd : ∀ r ∈ interior (Icc (0 : ℝ) s),
          HasDerivWithinAt (fun u ↦ S u - lamTot * u)
            (∑ q, N.vectorField ((N.existsUnique_sol_on_Icc hy hs.1).choose r) q - lamTot)
            (interior (Icc 0 s)) r := by
        intro r hr; rw [interior_Icc] at hr
        have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
          (hasDerivAt_pi.mp (hspec.2.2.2.1 r hr)) q).sub ((hasDerivAt_id r).const_mul lamTot)
        convert h1.hasDerivWithinAt using 1
        · ext u; simp [S]
        · ring
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun r ↦ ∑ q, N.vectorField ((N.existsUnique_sol_on_Icc hy hs.1).choose r) q - lamTot)
        (convex_Icc 0 s) (hSc.sub (continuous_const.mul continuous_id).continuousOn) hSd
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          refine sub_nonpos.mpr ?_
          dsimp [lamTot]
          rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
          exact Finset.sum_le_sum fun k _ ↦
            N.sum_vectorField_le_sum_inflow (hspec.2.2.1 r (Ioo_subset_Icc_self hr)) k)
      have h1 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
      have hS0 : S 0 = l1Norm y := by
        simp only [S, hspec.2.1, l1Norm_def]
        exact Finset.sum_congr rfl fun q _ ↦ (abs_of_nonneg (hy q)).symm
      dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h1
      rw [hS0, mul_zero, sub_zero] at h1
      rw [N.semiflow_eq_choose_on_Icc hy hs.1 ⟨hs.1, le_rfl⟩]
      linarith
    have hy_l1 : l1Norm y ≤ l1Norm x₀ + (Fintype.card (E × K) : ℝ) := by
      have hsub := l1Norm_add_le (y - x₀) x₀
      rw [sub_add_cancel] at hsub
      have h1 : l1Norm (y - x₀) ≤ (Fintype.card (E × K) : ℝ) :=
        (l1Norm_le_card_mul_norm (y - x₀)).trans
          (mul_le_of_le_one_right (Nat.cast_nonneg _) hynorm.le)
      linarith
    have hlam_s : lamTot * s ≤ lamTot * t := mul_le_mul_of_nonneg_left hs.2 hlam_nn
    exact (Finset.single_le_sum (fun q _ ↦ N.semiflow_mem_stateSpace hy hs.1 q)
      (Finset.mem_univ p)).trans (by dsimp [R]; linarith)
  have hsub_cont : ContinuousOn (fun s ↦ N.semiflow s x - N.semiflow s x₀) (Icc 0 t) :=
    (N.continuousOn_semiflow_time hx |>.mono Icc_subset_Ici_self).sub
      (N.continuousOn_semiflow_time hx₀ |>.mono Icc_subset_Ici_self)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ N.semiflow s x - N.semiflow s x₀)
    (f' := fun s ↦ N.vectorField (N.semiflow s x) - N.vectorField (N.semiflow s x₀))
    (K := (L : ℝ)) (ε := 0) (δ := dist x x₀)
    hsub_cont
    (fun s hs ↦ ((N.hasDerivWithinAt_semiflow hx hs.1).sub
      (N.hasDerivWithinAt_semiflow hx₀ hs.1)).mono (Ici_subset_Ici.mpr hs.1))
    (by rw [semiflow_zero, semiflow_zero, ← dist_eq_norm])
    (fun s hs ↦ ?_)
  · have ht_bound := hgron t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero, ← dist_eq_norm] at ht_bound
    have hdist_lt2 : dist x x₀ < ε / (2 * Real.exp ((L : ℝ) * t)) :=
      hdist.trans_le (min_le_right _ _)
    calc dist (N.semiflow t x) (N.semiflow t x₀)
        ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := ht_bound
      _ < (ε / (2 * Real.exp ((L : ℝ) * t))) * Real.exp ((L : ℝ) * t) :=
        mul_lt_mul_of_pos_right hdist_lt2 (Real.exp_pos _)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · have hs_mem : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have hx_box := hx_le_R x hx ((dist_eq_norm x x₀) ▸ (hdist.trans_le (min_le_left _ _))) s hs_mem
    have hx0_box := hx_le_R x₀ hx₀ (by simp) s hs_mem
    rw [← dist_eq_norm, ← dist_eq_norm, add_zero]
    exact hL.dist_le_mul _ hx_box _ hx0_box

/-! ### 4. Stability, region of attraction, and asymptotic stability -/

/-- An array `xStar ∈ M.stateSpace` is an equilibrium point if `N.semiflow t xStar = xStar` for all
`t ≥ 0`. -/
def IsEquilibrium (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) : Prop :=
  xStar ∈ M.stateSpace ∧ ∀ t ≥ 0, N.semiflow t xStar = xStar
theorem isEquilibrium_def (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) :
    N.IsEquilibrium xStar ↔ xStar ∈ M.stateSpace ∧ ∀ t ≥ 0, N.semiflow t xStar = xStar := by rfl

/-- Characterization of equilibria via `N.vectorField xStar = 0`. -/
theorem isEquilibrium_iff_vectorField_eq_zero (N : DynamicalFlowNetwork M) [DecidableEq V]
    {xStar : E × K → ℝ} :
    N.IsEquilibrium xStar ↔ xStar ∈ M.stateSpace ∧ N.vectorField xStar = 0 := by
  refine ⟨fun ⟨hx, hflow⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hv⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩⟩
  · have hconst : (fun s ↦ N.semiflow s xStar) = fun _ ↦ xStar := funext fun s ↦ by
      by_cases hs : 0 ≤ s
      · exact hflow s hs
      · rw [semiflow_def]; split_ifs with h
        · exact absurd h.1 hs
        · rfl
    have hd1 : HasDerivWithinAt (fun s ↦ N.semiflow s xStar) (N.vectorField xStar) (Ici 0) 0 := by
      simpa only [semiflow_zero] using N.hasDerivWithinAt_semiflow hx le_rfl
    have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ xStar) 0 (Ici 0) 0 := hasDerivWithinAt_const 0 _ xStar
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _
      (hd1.congr (fun s _ ↦ (congr_fun hconst s).symm) (congr_fun hconst 0).symm) hd2
  · symm
    refine N.eq_semiflow_of_hasDerivWithinAt hx rfl (fun _ _ ↦ hx) (fun s _ ↦ ?_) ht
    simpa only [hv] using hasDerivWithinAt_const s (Ici 0) xStar

end DynamicalFlowNetwork

section BallsAndStability

variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] {M : TransportationNetwork V E K}

/-- Open `ℓ₁`-ball `ℬ_δ(x^*) = {x ∈ M.stateSpace | l1Norm (x - x^*) < δ}` inside `M.stateSpace`. -/
def TransportationNetwork.l1Ball (M : TransportationNetwork V E K) (xStar : E × K → ℝ) (δ : ℝ) :
    Set (E × K → ℝ) :=
  {x ∈ M.stateSpace | l1Norm (x - xStar) < δ}
theorem TransportationNetwork.l1Ball_def (M : TransportationNetwork V E K)
    (xStar : E × K → ℝ) (δ : ℝ) :
    M.l1Ball xStar δ = {x ∈ M.stateSpace | l1Norm (x - xStar) < δ} := by rfl
@[grind =] theorem TransportationNetwork.mem_l1Ball_iff {M : TransportationNetwork V E K}
    {xStar x : E × K → ℝ} {δ : ℝ} :
    x ∈ M.l1Ball xStar δ ↔ x ∈ M.stateSpace ∧ l1Norm (x - xStar) < δ := Iff.rfl
theorem TransportationNetwork.convex_l1Ball (M : TransportationNetwork V E K)
    (xStar : E × K → ℝ) (δ : ℝ) : Convex ℝ (M.l1Ball xStar δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨M.convex_stateSpace hx.1 hy.1 ha hb hab, ?_⟩
  have hsub : (a • x + b • y) - xStar = a • (x - xStar) + b • (y - xStar) := by
    ext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc a * x p + b * y p - xStar p
        = a * x p + b * y p - (a + b) * xStar p := by rw [hab, one_mul]
      _ = a * (x p - xStar p) + b * (y p - xStar p) := by ring
  rw [hsub]
  calc l1Norm (a • (x - xStar) + b • (y - xStar))
      ≤ l1Norm (a • (x - xStar)) + l1Norm (b • (y - xStar)) := l1Norm_add_le _ _
    _ = a * l1Norm (x - xStar) + b * l1Norm (y - xStar) := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * δ + b * δ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hy.2
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha_pos)
            (mul_le_mul_of_nonneg_left hy.2.le hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

namespace DynamicalFlowNetwork

/-- Lyapunov stability of an equilibrium `xStar` in the `ℓ₁` metric on `M.stateSpace`. -/
def IsStable (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) : Prop :=
  N.IsEquilibrium xStar ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ M.l1Ball xStar δ, ∀ t ≥ 0,
    N.semiflow t x ∈ M.l1Ball xStar ε
theorem isStable_def (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) :
    N.IsStable xStar ↔ N.IsEquilibrium xStar ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ M.l1Ball xStar δ, ∀ t ≥ 0,
      N.semiflow t x ∈ M.l1Ball xStar ε := by rfl

/-- Region of attraction `𝒜(x^*) = {x ∈ M.stateSpace | Tendsto (fun t ↦ N.semiflow t x) atTop
(𝓝 x^*)}`. -/
def regionOfAttraction (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) :
    Set (E × K → ℝ) :=
  {x ∈ M.stateSpace | Tendsto (fun t ↦ N.semiflow t x) atTop (𝓝 xStar)}
theorem regionOfAttraction_def (N : DynamicalFlowNetwork M) [DecidableEq V] (xStar : E × K → ℝ) :
    N.regionOfAttraction xStar =
      {x ∈ M.stateSpace | Tendsto (fun t ↦ N.semiflow t x) atTop (𝓝 xStar)} := by rfl
@[grind =] theorem mem_regionOfAttraction_iff {N : DynamicalFlowNetwork M} [DecidableEq V]
    {xStar x : E × K → ℝ} :
    x ∈ N.regionOfAttraction xStar ↔
      x ∈ M.stateSpace ∧ Tendsto (fun t ↦ N.semiflow t x) atTop (𝓝 xStar) := Iff.rfl

/-- Local asymptotic stability of an equilibrium `xStar`. -/
def IsAsymptoticallyStable (N : DynamicalFlowNetwork M) [DecidableEq V]
    (xStar : E × K → ℝ) : Prop :=
  N.IsStable xStar ∧ ∃ δ > 0, M.l1Ball xStar δ ⊆ N.regionOfAttraction xStar
theorem isAsymptoticallyStable_def (N : DynamicalFlowNetwork M) [DecidableEq V]
    (xStar : E × K → ℝ) :
    N.IsAsymptoticallyStable xStar ↔
      N.IsStable xStar ∧ ∃ δ > 0, M.l1Ball xStar δ ⊆ N.regionOfAttraction xStar := by rfl

/-- Global asymptotic stability of an equilibrium `xStar` on `M.stateSpace`. -/
def IsGloballyAsymptoticallyStable (N : DynamicalFlowNetwork M) [DecidableEq V]
    (xStar : E × K → ℝ) : Prop :=
  N.IsStable xStar ∧ N.regionOfAttraction xStar = M.stateSpace
theorem isGloballyAsymptoticallyStable_def (N : DynamicalFlowNetwork M) [DecidableEq V]
    (xStar : E × K → ℝ) :
    N.IsGloballyAsymptoticallyStable xStar ↔
      N.IsStable xStar ∧ N.regionOfAttraction xStar = M.stateSpace := by rfl

end DynamicalFlowNetwork

end BallsAndStability

end Papers.arxiv_2508_17804
