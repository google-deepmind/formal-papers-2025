module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.VariationalProps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cone Nonemptiness, Positivity of $\lambda_q$, and Eigenvalue Positivity (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the nonemptiness of the sign-change cones
`\mathcal{C}_\theta \setminus \eta_\theta` and `\mathcal{C} \setminus \eta`, Proposition 7
(`Manuscript.tex:395`, `0 < \lambda_q` and `0 < \lambda_q^{\mathrm{constr}}`), and
Proposition 8 (`Manuscript.tex:426`, positivity of eigenvalues and their weight integrals).

## Main declarations

* `exists_mem_coneCTheta_diff_zeroWeightSet`, `exists_mem_coneC_diff_zeroWeightSet`:
  nonemptiness of `\mathcal{C}_\theta \setminus \eta_\theta` and `\mathcal{C} \setminus \eta`
  when `N \ge 2` and `(C2)` holds.
* `sphereC1Theta_diff_zeroWeightSet_eq`, `lambda_q_ennreal_eq_sInf_sphere`,
  `lambda_q_eq_sInf_sphere`, `lambda_q_constr_ennreal_eq_sInf_sphereC1Theta`,
  `lambda_q_constr_eq_sInf_sphereC1Theta`, `lambda_q_pos`, `lambda_q_constr_pos`: Proposition 7
  (`Manuscript.tex:395–424`, `\lambda_q = \inf_{w \in \mathcal{C}_{1,q} \setminus \eta}
  \|w\|_{c_2,q}^q > 0` and its unconstrained counterpart).
* `eigenvalue_pos_and_K_q_W_pos`, `isEigenvalue_pos_and_K_q_W_pos`: Proposition 8
  (`Manuscript.tex:426–435`, `\lambda > 0` and `K_q(u_\lambda) > 0` for any eigenvalue `\lambda`
  and any corresponding eigenfunction `u_\lambda`).

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Proposition 7 (`Manuscript.tex:395–424`).
* Proposition 8 (`Manuscript.tex:426–435`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

section SpectralPositivity

private theorem exists_cone_witness_in_W1r {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (r θ : ℝ≥0∞) [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (hθ1 : 1 < θ) (hθ_top : θ ≠ ⊤) :
    ∃ w : W1p volume Ω r,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value w x| ^ (θ.toReal - 2) * W1p.value w x)) +
        ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hr_top w x| ^ (θ.toReal - 2) *
          euclideanFrontierTraceLp hΩ hr_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value w x| ^ θ.toReal) +
        ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hr_top w x| ^ θ.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, hm_nn, hρ_nn, hmρ_pos⟩
  have hθ_gt : 1 < θ.toReal := by simpa using ENNReal.toReal_strict_mono hθ_top hθ1
  have hθ_pos : 0 < θ.toReal := zero_lt_one.trans hθ_gt
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨R, hR_pos, hΩ_sub⟩ := hΩ_bdd.subset_ball_lt 0 0
  have hcl_sub : closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ⊆ closedBall 0 R :=
    closure_minimal (hΩ_sub.trans ball_subset_closedBall) isClosed_closedBall
  have hsurf_fin :
      IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ⟨?_⟩
    have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
    rwa [euclideanSurfaceMeasure_univ]
  have hvol_fin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  let sgnPow : ℝ → ℝ := fun y ↦ |y| ^ (θ.toReal - 2) * y
  have hsgn_cont : Continuous sgnPow := by
    have h0 : Continuous fun y : ℝ ↦ |y| ^ (θ.toReal - 1) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hθ_gt.le)
    have heq : sgnPow = fun y : ℝ ↦
        if 0 ≤ y then |y| ^ (θ.toReal - 1) else -(|y| ^ (θ.toReal - 1)) := by
      ext y
      dsimp only [sgnPow]
      split_ifs with hy
      · rw [abs_of_nonneg hy, ← Real.rpow_add_one' hy (by linarith)]
        congr 1; ring
      · push Not at hy
        have habs : 0 < |y| := abs_pos.mpr hy.ne
        have hy_eq : y = -|y| := by rw [abs_of_neg hy, neg_neg]
        conv_lhs => rw [hy_eq]
        rw [abs_neg, abs_abs, mul_neg, ← Real.rpow_add_one habs.ne']
        congr 2; ring
    rw [heq]
    exact h0.if (fun y hy ↦ by
      have hy0 : y = 0 := by
        change y ∈ frontier (Ici (0 : ℝ)) at hy
        rw [frontier_Ici, mem_singleton_iff] at hy
        exact hy
      simp [hy0, Real.zero_rpow (by linarith : θ.toReal - 1 ≠ 0)]) h0.neg
  have hsgn_ge_one : ∀ {y : ℝ}, 1 ≤ y → 1 ≤ sgnPow y := by
    intro y hy
    have hy0 : 0 ≤ y := zero_le_one.trans hy
    dsimp only [sgnPow]
    rw [abs_of_nonneg hy0, ← Real.rpow_add_one' hy0 (by linarith)]
    have hexp : 0 ≤ θ.toReal - 2 + 1 := by linarith
    simpa using Real.rpow_le_rpow zero_le_one hy hexp
  have hsgn_le_neg_one : ∀ {y : ℝ}, y ≤ -1 → sgnPow y ≤ -1 := by
    intro y hy
    have hy_neg : y < 0 := by linarith
    have habs : 1 ≤ |y| := by rw [abs_of_neg hy_neg]; linarith
    have hy_eq : y = -|y| := by rw [abs_of_neg hy_neg, neg_neg]
    dsimp only [sgnPow]
    conv_lhs => rw [hy_eq]
    rw [abs_neg, abs_abs, mul_neg, ← Real.rpow_add_one (zero_lt_one.trans_le habs).ne']
    have hexp : 0 ≤ θ.toReal - 2 + 1 := by linarith
    have hpow : 1 ≤ |y| ^ (θ.toReal - 2 + 1) := by
      simpa using Real.rpow_le_rpow zero_le_one habs hexp
    linarith
  have hsgn_abs_le : ∀ y : ℝ, |sgnPow y| ≤ |y| ^ (θ.toReal - 1) := by
    intro y
    dsimp only [sgnPow]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    by_cases hy0 : y = 0
    · subst hy0; simp [Real.zero_rpow (by linarith : θ.toReal - 1 ≠ 0)]
    · rw [← Real.rpow_add_one (abs_pos.mpr hy0).ne']
      exact le_of_eq (congrArg _ (by ring))
  have hm_int0 : Integrable m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (integrable_const
      ((eLpNorm m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1)).mono'
      hm_mem.aestronglyMeasurable
      ((memLp_top_ae_abs_le hm_mem).mono fun x hx ↦ by rw [Real.norm_eq_abs]; linarith)
  have hρ_int0 : Integrable ρ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (integrable_const
      ((eLpNorm ρ ⊤
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1)).mono'
      hρ_mem.aestronglyMeasurable
      ((memLp_top_ae_abs_le hρ_mem).mono fun x hx ↦ by rw [Real.norm_eq_abs]; linarith)
  have h_dom_vol : ∀ (i : Fin N) (B : ℝ), 0 ≤ B →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ t : ℝ, |t| ≤ B → |x i - t| ≤ R + B) := by
    intro i B _
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ t ht
    have hxR : |x i| ≤ R :=
      (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp (hΩ_sub hxΩ)).le
    exact (abs_sub _ _).trans (add_le_add hxR ht)
  have hae_fr : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  have h_dom_surf : ∀ (i : Fin N) (B : ℝ), 0 ≤ B →
      (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ t : ℝ, |t| ≤ B → |x i - t| ≤ R + B) := by
    intro i B _
    filter_upwards [hae_fr] with x hxfr t ht
    have hxR : |x i| ≤ R := (PiLp.norm_apply_le x i).trans
      (by simpa [dist_zero_right] using hcl_sub (frontier_subset_closure hxfr))
    exact (abs_sub _ _).trans (add_le_add hxR ht)
  let Φ : Fin N → ℝ → ℝ := fun i t ↦
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * sgnPow (x i - t)) +
      ∫ x, ρ x * sgnPow (x i - t) ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hΦ_cont : ∀ i : Fin N, Continuous (Φ i) := by
    intro i
    refine Continuous.add ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
      let B : ℝ :=
        ((eLpNorm m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1) *
          (R + (|t₀| + 1)) ^ (θ.toReal - 1)
      refine continuousAt_of_dominated (bound := fun _ ↦ B)
        (Eventually.of_forall fun t ↦ (hm_mem.aestronglyMeasurable.mul
          (hsgn_cont.comp ((EuclideanSpace.proj i).continuous.sub
            continuous_const)).aestronglyMeasurable))
        ?_ (integrable_const B)
        (Eventually.of_forall fun x ↦ continuousAt_const.mul
          (hsgn_cont.comp (continuous_const.sub continuous_id)).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      filter_upwards [memLp_top_ae_abs_le hm_mem,
        h_dom_vol i (|t₀| + 1) (by positivity)] with x hmx hdom
      have htR : |t| ≤ |t₀| + 1 := by
        have h1 : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp ht).le
        linarith [abs_sub_abs_le_abs_sub t t₀]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hmx.trans (le_add_of_nonneg_right zero_le_one))
        ((hsgn_abs_le _).trans (Real.rpow_le_rpow (abs_nonneg _) (hdom t htR)
          (sub_nonneg.mpr hθ_gt.le))) (abs_nonneg _) (by positivity)
    · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
      let B : ℝ :=
        ((eLpNorm ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal + 1) *
          (R + (|t₀| + 1)) ^ (θ.toReal - 1)
      refine continuousAt_of_dominated (bound := fun _ ↦ B)
        (Eventually.of_forall fun t ↦ (hρ_mem.aestronglyMeasurable.mul
          (hsgn_cont.comp ((EuclideanSpace.proj i).continuous.sub
            continuous_const)).aestronglyMeasurable))
        ?_ (integrable_const B)
        (Eventually.of_forall fun x ↦ continuousAt_const.mul
          (hsgn_cont.comp (continuous_const.sub continuous_id)).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      filter_upwards [memLp_top_ae_abs_le hρ_mem,
        h_dom_surf i (|t₀| + 1) (by positivity)] with x hρx hdom
      have htR : |t| ≤ |t₀| + 1 := by
        have h1 : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp ht).le
        linarith [abs_sub_abs_le_abs_sub t t₀]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hρx.trans (le_add_of_nonneg_right zero_le_one))
        ((hsgn_abs_le _).trans (Real.rpow_le_rpow (abs_nonneg _) (hdom t htR)
          (sub_nonneg.mpr hθ_gt.le))) (abs_nonneg _) (by positivity)
  have hint_sgn_vol : ∀ (i : Fin N) (t : ℝ),
      Integrable (fun x ↦ m x * sgnPow (x i - t))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro i t
    refine (hm_int0.norm.const_mul ((R + |t|) ^ (θ.toReal - 1))).mono'
      (hm_mem.aestronglyMeasurable.mul
        (hsgn_cont.comp ((EuclideanSpace.proj i).continuous.sub
          continuous_const)).aestronglyMeasurable)
      ((h_dom_vol i |t| (abs_nonneg t)).mono fun x hdom ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hsgn_abs_le _).trans
      (Real.rpow_le_rpow (abs_nonneg _) (hdom t le_rfl) (sub_nonneg.mpr hθ_gt.le))) (abs_nonneg _)
  have hint_sgn_surf : ∀ (i : Fin N) (t : ℝ),
      Integrable (fun x ↦ ρ x * sgnPow (x i - t))
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    intro i t
    refine (hρ_int0.norm.const_mul ((R + |t|) ^ (θ.toReal - 1))).mono'
      (hρ_mem.aestronglyMeasurable.mul
        (hsgn_cont.comp ((EuclideanSpace.proj i).continuous.sub
          continuous_const)).aestronglyMeasurable)
      ((h_dom_surf i |t| (abs_nonneg t)).mono fun x hdom ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hsgn_abs_le _).trans
      (Real.rpow_le_rpow (abs_nonneg _) (hdom t le_rfl) (sub_nonneg.mpr hθ_gt.le))) (abs_nonneg _)
  have hΦ_zeros : ∀ i : Fin N, ∃ t ∈ Icc (-(R + 1)) (R + 1), Φ i t = 0 := by
    intro i
    have hlow : 0 < Φ i (-(R + 1)) := by
      have hm_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x ≤
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * sgnPow (x i - (-(R + 1))) := by
        refine integral_mono_ae hm_int0 (hint_sgn_vol i _) ?_
        filter_upwards [hm_nn, ae_restrict_mem Ω.isOpen.measurableSet] with x hmx hxΩ
        have hxR : |x i| ≤ R :=
          (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp (hΩ_sub hxΩ)).le
        exact le_mul_of_one_le_right hmx (hsgn_ge_one (by linarith [neg_le_of_abs_le hxR]))
      have hρ_int : ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) ≤
          ∫ x, ρ x * sgnPow (x i - (-(R + 1)))
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
        refine integral_mono_ae hρ_int0 (hint_sgn_surf i _) ?_
        filter_upwards [hρ_nn, hae_fr] with x hρx hxfr
        have hxR : |x i| ≤ R := (PiLp.norm_apply_le x i).trans
          (by simpa [dist_zero_right] using hcl_sub (frontier_subset_closure hxfr))
        exact le_mul_of_one_le_right hρx (hsgn_ge_one (by linarith [neg_le_of_abs_le hxR]))
      dsimp only [Φ]; linarith
    have hhigh : Φ i (R + 1) < 0 := by
      have hm_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * sgnPow (x i - (R + 1)) ≤
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), (-m x) := by
        refine integral_mono_ae (hint_sgn_vol i _) hm_int0.neg ?_
        filter_upwards [hm_nn, ae_restrict_mem Ω.isOpen.measurableSet] with x hmx hxΩ
        have hxR : |x i| ≤ R :=
          (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp (hΩ_sub hxΩ)).le
        nlinarith [hsgn_le_neg_one (by linarith [le_abs_self (x i)] : x i - (R + 1) ≤ -1)]
      have hρ_int : ∫ x, ρ x * sgnPow (x i - (R + 1))
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) ≤
          ∫ x, (-ρ x) ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
        refine integral_mono_ae (hint_sgn_surf i _) hρ_int0.neg ?_
        filter_upwards [hρ_nn, hae_fr] with x hρx hxfr
        have hxR : |x i| ≤ R := (PiLp.norm_apply_le x i).trans
          (by simpa [dist_zero_right] using hcl_sub (frontier_subset_closure hxfr))
        nlinarith [hsgn_le_neg_one (by linarith [le_abs_self (x i)] : x i - (R + 1) ≤ -1)]
      rw [integral_neg] at hm_int hρ_int
      dsimp only [Φ]; linarith
    obtain ⟨t, ht_mem, ht⟩ := intermediate_value_Icc' (by linarith : -(R + 1) ≤ R + 1)
      (hΦ_cont i).continuousOn ⟨hhigh.le, hlow.le⟩
    exact ⟨t, ht_mem, ht⟩
  choose t ht_mem ht using hΦ_zeros
  let w : Fin N → W1p volume Ω r := fun i ↦
    (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := r)
      hΩ_bdd (EuclideanSpace.proj i)).choose - constantW1p Ω hΩ_bdd (t i)
  have hw_val :
      ∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ x i - t i := by
    intro i
    have hv := (W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := r)
      hΩ_bdd (EuclideanSpace.proj i)).choose_spec.1
    have hc := value_constantW1p_ae (m := volume) (p := r) Ω hΩ_bdd (t i)
    filter_upwards [W1p.value_sub_ae (p := r) _ _, hv, hc] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; rfl
  have hw_tr : ∀ i : Fin N, (euclideanFrontierTraceLp hΩ hr_top (w i) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ x i - t i := fun i ↦
    euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hr_top
      ((EuclideanSpace.proj i).continuous.sub continuous_const).continuousOn (hw_val i)
  have hw_cone : ∀ i : Fin N,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * (|W1p.value (w i) x| ^ (θ.toReal - 2) * W1p.value (w i) x)) +
        ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hr_top (w i) x| ^ (θ.toReal - 2) *
          euclideanFrontierTraceLp hΩ hr_top (w i) x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
    intro i
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value (w i) x| ^ (θ.toReal - 2) * W1p.value (w i) x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * sgnPow (x i - t i) :=
      integral_congr_ae ((hw_val i).mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hr_top (w i) x| ^ (θ.toReal - 2) *
          euclideanFrontierTraceLp hΩ hr_top (w i) x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ∫ x, ρ x * sgnPow (x i - t i)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      integral_congr_ae ((hw_tr i).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, h2]; exact ht i
  by_contra hnone
  push Not at hnone
  let t₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 t
  have hm_zero_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), m x = 0 := by
    have hall : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * |x i - t i| ^ θ.toReal = 0 := by
      intro i
      have hK_le := hnone (w i) (hw_cone i)
      have hint0 :
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |x i - t i| ^ θ.toReal = 0 := by
        have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * |W1p.value (w i) x| ^ θ.toReal =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |x i - t i| ^ θ.toReal :=
          integral_congr_ae ((hw_val i).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hcongr] at hK_le
        have h1nn :
            0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |x i - t i| ^ θ.toReal :=
          integral_nonneg_of_ae
            (hm_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
        have h2nn : 0 ≤ ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hr_top (w i) x| ^ θ.toReal
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
          integral_nonneg_of_ae
            (hρ_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
        linarith
      have hint_eq : Integrable (fun x ↦ m x * |x i - t i| ^ θ.toReal)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
        refine (hm_int0.norm.const_mul ((R + (R + 1)) ^ θ.toReal)).mono'
          (hm_mem.aestronglyMeasurable.mul
            ((((EuclideanSpace.proj i).continuous.sub continuous_const).abs.rpow_const
              fun _ ↦ Or.inr hθ_pos.le).aestronglyMeasurable))
          ((h_dom_vol i (R + 1) (by positivity)).mono fun x hdom ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
          (hdom (t i) (abs_le.mpr (ht_mem i))) hθ_pos.le) (abs_nonneg _)
      exact (integral_eq_zero_iff_of_nonneg_ae
        (hm_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)) hint_eq).mp hint0
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have ht₀_null : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) {t₀} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t₀)
    have hne_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), x ≠ t₀ := by
      simp only [ae_iff, not_not]; exact ht₀_null
    filter_upwards [ae_all_iff.mpr hall, hne_ae] with x hxi hxne
    have hex : ∃ i : Fin N, x i ≠ t i := by
      by_contra hall_eq; push Not at hall_eq
      exact hxne (PiLp.ext hall_eq)
    obtain ⟨i, hi⟩ := hex
    have hpow : |x i - t i| ^ θ.toReal ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _).ne'
    exact (mul_eq_zero.mp (hxi i)).resolve_right hpow
  have hρ_zero_ae :
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), ρ x = 0 := by
    have hall : ∀ i : Fin N, ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ρ x * |x i - t i| ^ θ.toReal = 0 := by
      intro i
      have hK_le := hnone (w i) (hw_cone i)
      have hint0 : ∫ x, ρ x * |x i - t i| ^ θ.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
        have hcongr : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hr_top (w i) x| ^ θ.toReal
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
            ∫ x, ρ x * |x i - t i| ^ θ.toReal
              ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
          integral_congr_ae ((hw_tr i).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hcongr] at hK_le
        have h1nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * |W1p.value (w i) x| ^ θ.toReal :=
          integral_nonneg_of_ae
            (hm_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
        have h2nn : 0 ≤ ∫ x, ρ x * |x i - t i| ^ θ.toReal
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
          integral_nonneg_of_ae
            (hρ_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
        linarith
      have hint_eq : Integrable (fun x ↦ ρ x * |x i - t i| ^ θ.toReal)
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
        refine (hρ_int0.norm.const_mul ((R + (R + 1)) ^ θ.toReal)).mono'
          (hρ_mem.aestronglyMeasurable.mul
            ((((EuclideanSpace.proj i).continuous.sub continuous_const).abs.rpow_const
              fun _ ↦ Or.inr hθ_pos.le).aestronglyMeasurable))
          ((h_dom_surf i (R + 1) (by positivity)).mono fun x hdom ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
          (hdom (t i) (abs_le.mpr (ht_mem i))) hθ_pos.le) (abs_nonneg _)
      exact (integral_eq_zero_iff_of_nonneg_ae
        (hρ_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)) hint_eq).mp hint0
    have h0_lt : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsing : μH[((N - 1 : ℕ) : ℝ)] ({t₀} : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
      (Measure.hausdorffMeasure_zero_or_top h0_lt {t₀}).resolve_right (by
        rw [Measure.hausdorffMeasure_zero_singleton]; exact ENNReal.one_ne_top)
    have ht₀_null : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) {t₀} = 0 := by
      rw [euclideanSurfaceMeasure_def, Measure.euclideanHausdorffMeasure_def,
        Measure.restrict_apply (measurableSet_singleton t₀)]
      refine measure_mono_null Set.inter_subset_left ?_
      simp [smul_apply, hsing]
    have hne_ae : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), x ≠ t₀ := by
      simp only [ae_iff, not_not]; exact ht₀_null
    filter_upwards [ae_all_iff.mpr hall, hne_ae] with x hxi hxne
    have hex : ∃ i : Fin N, x i ≠ t i := by
      by_contra hall_eq; push Not at hall_eq
      exact hxne (PiLp.ext hall_eq)
    obtain ⟨i, hi⟩ := hex
    have hpow : |x i - t i| ^ θ.toReal ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _).ne'
    exact (mul_eq_zero.mp (hxi i)).resolve_right hpow
  have hm0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x = 0 :=
    integral_eq_zero_of_ae hm_zero_ae
  have hρ0 : ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
    integral_eq_zero_of_ae hρ_zero_ae
  linarith

/-- Nonemptiness of `\mathcal{C}_\theta \setminus \eta_\theta` when `N \ge 2` and `(C2)` holds. -/
theorem exists_mem_coneCTheta_diff_zeroWeightSet {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (θ : ℝ≥0∞) [Fact (1 ≤ θ)] (hθ1 : 1 < θ) (hθ_top : θ ≠ ⊤) :
    (coneCTheta hΩ m ρ θ hθ_top \ zeroWeightSet hΩ m ρ θ hθ_top).Nonempty := by
  obtain ⟨w, hw1, hw2⟩ := exists_cone_witness_in_W1r hN hΩ hc2 θ θ hθ_top hθ1 hθ_top
  refine ⟨w, (mem_coneCTheta_iff hΩ m ρ θ hθ_top w).mpr hw1, fun hZ ↦ hw2.ne' ?_⟩
  rw [← K_q_def]; exact (mem_zeroWeightSet_iff hΩ m ρ θ hθ_top w).mp hZ

/-- Nonemptiness of `\mathcal{C} \setminus \eta` in `W = W^{1,\max\{p,q\}}(\Omega)` when `N \ge 2`
and `(C2)` holds. -/
theorem exists_mem_coneC_diff_zeroWeightSet {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) :
    (coneC hΩ m ρ p q hq_top \ zeroWeightSet_W hΩ m ρ p q hq_top).Nonempty := by
  have hr_top : max p q ≠ ⊤ := (max_lt hp_top.lt_top hq_top.lt_top).ne
  obtain ⟨w, hw1, hw2⟩ := exists_cone_witness_in_W1r hN hΩ hc2 (max p q) q hr_top hq1 hq_top
  refine ⟨w, ?_, fun hZ ↦ hw2.ne' ?_⟩
  · rw [mem_coneC_iff]
    have htr : ∫ x, ρ x * (|traceLq hΩ p q hq_top w x| ^ (q.toReal - 2) *
          traceLq hΩ p q hq_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hr_top w x| ^ (q.toReal - 2) *
          euclideanFrontierTraceLp hΩ hr_top w x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      integral_congr_ae
        ((traceLq_ae_eq_frontierTraceLp hΩ hp_top hq_top w).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [htr]; exact hw1
  · have hK : K_q_W hΩ m ρ p q hq_top w = 0 :=
      (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top w).mp hZ
    rw [K_q_W_eq] at hK
    have htr : ∫ x, ρ x * |traceLq hΩ p q hq_top w x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hr_top w x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      integral_congr_ae
        ((traceLq_ae_eq_frontierTraceLp hΩ hp_top hq_top w).mono fun x hx ↦ by dsimp only; rw [hx])
    rwa [htr] at hK

private lemma coneCTheta_smul_of_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {t : ℝ} (ht_pos : 0 < t) {w : W1p volume Ω q}
    (hw : w ∈ coneCTheta hΩ m ρ q hq_top) :
    t • w ∈ coneCTheta hΩ m ρ q hq_top := by
  rw [mem_coneCTheta_iff] at hw ⊢
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * (|W1p.value (t • w) x| ^ (q.toReal - 2) * W1p.value (t • w) x) =
      t ^ (q.toReal - 1) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((W1p.value_smul_ae t w).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos,
      Real.mul_rpow ht_pos.le (abs_nonneg _)]
    have hpow : t ^ (q.toReal - 2) * t = t ^ (q.toReal - 1) := by
      rw [← Real.rpow_add_one ht_pos.ne']; congr 1; ring
    calc m x * (t ^ (q.toReal - 2) * |W1p.value w x| ^ (q.toReal - 2) * (t * W1p.value w x))
        = (t ^ (q.toReal - 2) * t) *
            (m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x)) := by ring
      _ = t ^ (q.toReal - 1) * (m x * (|W1p.value w x| ^ (q.toReal - 2) * W1p.value w x)) := by
          rw [hpow]
  have htr : (euclideanFrontierTraceLp hΩ hq_top (t • w) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ t * euclideanFrontierTraceLp hΩ hq_top w x := by
    rw [map_smul]
    exact (Lp.coeFn_smul t (euclideanFrontierTraceLp hΩ hq_top w)).mono fun x hx ↦ by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have h2 : ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hq_top (t • w) x| ^ (q.toReal - 2) *
        euclideanFrontierTraceLp hΩ hq_top (t • w) x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      t ^ (q.toReal - 1) * ∫ x, ρ x * (|euclideanFrontierTraceLp hΩ hq_top w x| ^ (q.toReal - 2) *
        euclideanFrontierTraceLp hΩ hq_top w x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (htr.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
    have hpow : t ^ (q.toReal - 2) * t = t ^ (q.toReal - 1) := by
      rw [← Real.rpow_add_one ht_pos.ne']; congr 1; ring
    calc ρ x * (t ^ (q.toReal - 2) * |euclideanFrontierTraceLp hΩ hq_top w x| ^ (q.toReal - 2) *
            (t * euclideanFrontierTraceLp hΩ hq_top w x))
        = (t ^ (q.toReal - 2) * t) * (ρ x *
            (|euclideanFrontierTraceLp hΩ hq_top w x| ^ (q.toReal - 2) *
              euclideanFrontierTraceLp hΩ hq_top w x)) := by ring
      _ = t ^ (q.toReal - 1) * (ρ x *
            (|euclideanFrontierTraceLp hΩ hq_top w x| ^ (q.toReal - 2) *
              euclideanFrontierTraceLp hΩ hq_top w x)) := by rw [hpow]
  rw [h1, h2, ← mul_add, hw, mul_zero]

private lemma ennreal_sInf_quotient_eq_sInf_unit_sphere {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {P : W1p volume Ω q → Prop}
    (hP_smul : ∀ {t : ℝ} {w : W1p volume Ω q}, 0 < t → P w → P (t • w)) :
    sInf {r : ℝ≥0∞ | ∃ w, P w ∧ w ∉ zeroWeightSet hΩ m ρ q hq_top ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} =
      sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) ''
        {w : W1p volume Ω q | P w ∧ K_q hΩ m ρ q hq_top w = 1}) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  apply le_antisymm
  · refine le_sInf ?_
    rintro r ⟨w, ⟨hwP, hwK⟩, rfl⟩
    have hw_nZ : w ∉ zeroWeightSet hΩ m ρ q hq_top := by
      rw [mem_zeroWeightSet_iff, hwK]; exact one_ne_zero
    refine sInf_le ⟨w, hwP, hw_nZ, ?_⟩
    rw [hwK, ENNReal.ofReal_one, div_one]
  · refine le_sInf ?_
    rintro r ⟨u, huP, hu_nZ, rfl⟩
    have huK_pos : 0 < K_q hΩ m ρ q hq_top u :=
      lt_of_le_of_ne (K_q_nonneg hΩ hc2 q hq_top u)
        (Ne.symm (mt (mem_zeroWeightSet_iff hΩ m ρ q hq_top u).mpr hu_nZ))
    let t : ℝ := (K_q hΩ m ρ q hq_top u) ^ (-1 / q.toReal)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos huK_pos _
    have ht_pow : |t| ^ q.toReal = (K_q hΩ m ρ q hq_top u)⁻¹ := by
      rw [abs_of_pos ht_pos, ← Real.rpow_mul huK_pos.le,
        show (-1 / q.toReal) * q.toReal = -1 from by field_simp [hq_pos.ne'], Real.rpow_neg_one]
    let w : W1p volume Ω q := t • u
    have hwP : P w := hP_smul ht_pos huP
    have hwK : K_q hΩ m ρ q hq_top w = 1 := by
      rw [K_q_smul, ht_pow, inv_mul_cancel₀ huK_pos.ne']
    have hwE : ENNReal.ofReal (weightedEnergy Ω c₂ q w) =
        ENNReal.ofReal (weightedEnergy Ω c₂ q u) / ENNReal.ofReal (K_q hΩ m ρ q hq_top u) := by
      rw [← ENNReal.ofReal_div_of_pos huK_pos]
      congr 1
      rw [weightedEnergy_smul, ht_pow, inv_mul_eq_div]
    rw [← hwE]
    exact sInf_le ⟨w, ⟨hwP, hwK⟩, rfl⟩

private lemma toReal_sInf_ofReal_image_eq_sInf {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c₂ : EuclideanSpace ℝ (Fin N) → ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    {T : Set (W1p volume Ω q)} (hT_ne : T.Nonempty) :
    (sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T)).toReal =
      sInf ((fun w ↦ weightedEnergy Ω c₂ q w) '' T) := by
  let S : Set ℝ := (fun w ↦ weightedEnergy Ω c₂ q w) '' T
  have hS_ne : S.Nonempty := hT_ne.image _
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact weightedEnergy_nonneg hc₂_nn w⟩
  let m : ℝ := sInf S
  have hm_nn : 0 ≤ m := le_csInf hS_ne fun y hy ↦ by
    obtain ⟨w, _, rfl⟩ := hy
    exact weightedEnergy_nonneg hc₂_nn w
  have heq : sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T) = ENNReal.ofReal m := by
    apply le_antisymm
    · obtain ⟨w₀, hw₀⟩ := hT_ne
      have hne_top : sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le ⟨w₀, hw₀, rfl⟩)
      have hle_all : ∀ y ∈ S,
          (sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T)).toReal ≤ y := by
        intro y hy
        obtain ⟨w, hwT, hy_eq⟩ := hy
        have h1 : sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T) ≤
            ENNReal.ofReal (weightedEnergy Ω c₂ q w) := sInf_le ⟨w, hwT, rfl⟩
        rw [← hy_eq]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (weightedEnergy_nonneg hc₂_nn w))
      have hm_ge : (sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) '' T)).toReal ≤ m :=
        le_csInf hS_ne hle_all
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hm_ge
    · refine le_sInf ?_
      rintro _ ⟨w, hwT, rfl⟩
      exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨w, hwT, rfl⟩)
  rw [heq, ENNReal.toReal_ofReal hm_nn]

/-- On `sphereC1Theta`, `K_q = 1`, so subtracting `zeroWeightSet` leaves `sphereC1Theta`
unchanged. -/
theorem sphereC1Theta_diff_zeroWeightSet_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    sphereC1Theta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top =
      sphereC1Theta hΩ m ρ q hq_top := by
  ext w
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun hZ ↦ ?_⟩⟩
  have h1 : K_q hΩ m ρ q hq_top w = 1 := ((mem_sphereC1Theta_iff hΩ m ρ q hq_top w).mp hw).2
  have h0 : K_q hΩ m ρ q hq_top w = 0 := (mem_zeroWeightSet_iff hΩ m ρ q hq_top w).mp hZ
  exact one_ne_zero (h1.symm.trans h0)

/-- Extended-real unit-sphere characterization of `lambda_q_ennreal`
(unconstrained counterpart to Proposition 7, `Manuscript.tex:395`). -/
theorem lambda_q_ennreal_eq_sInf_sphere {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q_ennreal hΩ c₂ m ρ q hq_top =
      sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) ''
        {w : W1p volume Ω q | K_q hΩ m ρ q hq_top w = 1}) := by
  rw [lambda_q_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos]
  have hq_eq :
      {r : ℝ≥0∞ | ∃ w ∉ zeroWeightSet hΩ m ρ q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} =
      {r : ℝ≥0∞ | ∃ w, True ∧ w ∉ zeroWeightSet hΩ m ρ q hq_top ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by
    simp
  have hsp_eq :
      {w : W1p volume Ω q | True ∧ K_q hΩ m ρ q hq_top w = 1} =
      {w : W1p volume Ω q | K_q hΩ m ρ q hq_top w = 1} := by
    simp
  rw [hq_eq, ennreal_sInf_quotient_eq_sInf_unit_sphere hΩ hc2 q hq_top
    (P := fun _ ↦ True) (fun _ _ ↦ trivial), hsp_eq]

/-- Real-valued unit-sphere characterization of `lambda_q`
(unconstrained counterpart to Eq. (23), `Manuscript.tex:397`). -/
theorem lambda_q_eq_sInf_sphere {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q hΩ c₂ m ρ q hq_top =
      sInf ((fun w ↦ weightedEnergy Ω c₂ q w) ''
        {w : W1p volume Ω q | K_q hΩ m ρ q hq_top w = 1}) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨_, _, _, _, hmρ_pos⟩
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  let u₁ : W1p volume Ω q := constantW1p Ω hΩ_bdd 1
  have hu₁_K : K_q hΩ m ρ q hq_top u₁ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) +
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [K_q_def]
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value u₁ x| ^ q.toReal =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x :=
      integral_congr_ae ((value_constantW1p_ae Ω hΩ_bdd 1).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx]; simp)
    have htr : (euclideanFrontierTraceLp hΩ hq_top u₁ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ (1 : ℝ) :=
      euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hq_top continuousOn_const
        (value_constantW1p_ae Ω hΩ_bdd 1)
    have h2 : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top u₁ x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      integral_congr_ae (htr.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; simp)
    rw [h1, h2]
  have hu₁_K_pos : 0 < K_q hΩ m ρ q hq_top u₁ := hu₁_K ▸ hmρ_pos
  let t : ℝ := (K_q hΩ m ρ q hq_top u₁) ^ (-1 / q.toReal)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hu₁_K_pos _
  have ht_pow : |t| ^ q.toReal = (K_q hΩ m ρ q hq_top u₁)⁻¹ := by
    rw [abs_of_pos ht_pos, ← Real.rpow_mul hu₁_K_pos.le,
      show (-1 / q.toReal) * q.toReal = -1 from by field_simp [hq_pos.ne'], Real.rpow_neg_one]
  have hT_ne : {w : W1p volume Ω q | K_q hΩ m ρ q hq_top w = 1}.Nonempty :=
    ⟨t • u₁, by rw [Set.mem_ofPred_eq, K_q_smul, ht_pow, inv_mul_cancel₀ hu₁_K_pos.ne']⟩
  rw [lambda_q_def, lambda_q_ennreal_eq_sInf_sphere hΩ hconn hc2 q hq_top hc₂ hc₂_nn hc₂_pos]
  exact toReal_sInf_ofReal_image_eq_sInf q hc₂_nn hT_ne

/-- Extended-real unit-sphere characterization of `lambda_q_constr_ennreal`
(Proposition 7, Eq. (23), `Manuscript.tex:395–399`). -/
theorem lambda_q_constr_ennreal_eq_sInf_sphereC1Theta {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top =
      sInf ((fun w ↦ ENNReal.ofReal (weightedEnergy Ω c₂ q w)) ''
        (sphereC1Theta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top)) := by
  rw [sphereC1Theta_diff_zeroWeightSet_eq,
    lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos]
  have hq_eq :
      {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top,
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} =
      {r : ℝ≥0∞ | ∃ w, w ∈ coneCTheta hΩ m ρ q hq_top ∧ w ∉ zeroWeightSet hΩ m ρ q hq_top ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := by
    ext r; constructor
    · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, h3⟩
    · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩
  have hsp_eq :
      {w : W1p volume Ω q | w ∈ coneCTheta hΩ m ρ q hq_top ∧ K_q hΩ m ρ q hq_top w = 1} =
      sphereC1Theta hΩ m ρ q hq_top := by
    ext w; exact (mem_sphereC1Theta_iff hΩ m ρ q hq_top w).symm
  rw [hq_eq, ennreal_sInf_quotient_eq_sInf_unit_sphere hΩ hc2 q hq_top
    (P := fun w ↦ w ∈ coneCTheta hΩ m ρ q hq_top)
    (fun ht_pos hw ↦ coneCTheta_smul_of_pos hΩ hq_top ht_pos hw), hsp_eq]

/-- Real-valued unit-sphere characterization of `lambda_q_constr` when `N \ge 2` and `1 < q`
(Proposition 7, Eq. (23), `Manuscript.tex:395–399`). -/
theorem lambda_q_constr_eq_sInf_sphereC1Theta {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    lambda_q_constr hΩ c₂ m ρ q hq_top =
      sInf ((fun w ↦ weightedEnergy Ω c₂ q w) ''
        (sphereC1Theta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top)) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  obtain ⟨u₀, hu₀_cone, hu₀_nZ⟩ := exists_mem_coneCTheta_diff_zeroWeightSet hN hΩ hc2 q hq1 hq_top
  have hu₀_K : 0 < K_q hΩ m ρ q hq_top u₀ :=
    lt_of_le_of_ne (K_q_nonneg hΩ hc2 q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_iff hΩ m ρ q hq_top u₀).mpr hu₀_nZ))
  let t : ℝ := (K_q hΩ m ρ q hq_top u₀) ^ (-1 / q.toReal)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hu₀_K _
  have ht_pow : |t| ^ q.toReal = (K_q hΩ m ρ q hq_top u₀)⁻¹ := by
    rw [abs_of_pos ht_pos, ← Real.rpow_mul hu₀_K.le,
      show (-1 / q.toReal) * q.toReal = -1 from by field_simp [hq_pos.ne'], Real.rpow_neg_one]
  have hw_mem : t • u₀ ∈ sphereC1Theta hΩ m ρ q hq_top \ zeroWeightSet hΩ m ρ q hq_top := by
    rw [sphereC1Theta_diff_zeroWeightSet_eq, mem_sphereC1Theta_iff]
    exact ⟨coneCTheta_smul_of_pos hΩ hq_top ht_pos hu₀_cone,
      by rw [K_q_smul, ht_pow, inv_mul_cancel₀ hu₀_K.ne']⟩
  rw [lambda_q_constr_def,
    lambda_q_constr_ennreal_eq_sInf_sphereC1Theta hΩ hconn hc2 q hq_top hc₂ hc₂_nn hc₂_pos]
  exact toReal_sInf_ofReal_image_eq_sInf q hc₂_nn ⟨t • u₀, hw_mem⟩

private lemma pos_of_sInf_quotient_eq_zero_contra {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x)
    {P : W1p volume Ω q → Prop}
    (hzero : sInf {r : ℝ≥0∞ | ∃ w, P w ∧ w ∉ zeroWeightSet hΩ m ρ q hq_top ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} = 0) : False := by
  obtain ⟨c₀, hc₀, hcoer⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos
  obtain ⟨C₁, hC₁, hK_bdd⟩ := exists_K_q_le_mul_norm_rpow hΩ hc2 q hq_top
  let ε : ℝ := c₀ / (2 * C₁)
  have hε_pos : 0 < ε := by positivity
  have hex : ∃ r ∈ {r : ℝ≥0∞ | ∃ w, P w ∧ w ∉ zeroWeightSet hΩ m ρ q hq_top ∧
      r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
        ENNReal.ofReal (K_q hΩ m ρ q hq_top w)}, r < ENNReal.ofReal ε := by
    by_contra hall; push Not at hall
    exact (ENNReal.ofReal_ne_zero_iff.mpr hε_pos) (le_antisymm (hzero ▸ le_sInf hall) bot_le)
  obtain ⟨r, ⟨w, _, hw_nZ, rfl⟩, hr_lt⟩ := hex
  have hwK_pos : 0 < K_q hΩ m ρ q hq_top w :=
    lt_of_le_of_ne (K_q_nonneg hΩ hc2 q hq_top w)
      (Ne.symm (mt (mem_zeroWeightSet_iff hΩ m ρ q hq_top w).mpr hw_nZ))
  have hquot_lt : weightedEnergy Ω c₂ q w / K_q hΩ m ρ q hq_top w < ε := by
    rw [← ENNReal.ofReal_div_of_pos hwK_pos] at hr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hr_lt
  have hnorm_le : ‖w‖ ^ q.toReal ≤ (ε / c₀) * K_q hΩ m ρ q hq_top w := by
    have h1 : c₀ * ‖w‖ ^ q.toReal ≤ ε * K_q hΩ m ρ q hq_top w :=
      (hcoer w).trans ((div_lt_iff₀ hwK_pos).mp hquot_lt).le
    calc ‖w‖ ^ q.toReal = (c₀ * ‖w‖ ^ q.toReal) / c₀ := (mul_div_cancel_left₀ _ hc₀.ne').symm
      _ ≤ (ε * K_q hΩ m ρ q hq_top w) / c₀ := div_le_div_of_nonneg_right h1 hc₀.le
      _ = (ε / c₀) * K_q hΩ m ρ q hq_top w := by ring
  have hcontr : K_q hΩ m ρ q hq_top w ≤ (1 / 2) * K_q hΩ m ρ q hq_top w := by
    calc K_q hΩ m ρ q hq_top w ≤ C₁ * ‖w‖ ^ q.toReal := hK_bdd w
      _ ≤ C₁ * ((ε / c₀) * K_q hΩ m ρ q hq_top w) := mul_le_mul_of_nonneg_left hnorm_le hC₁.le
      _ = (1 / 2) * K_q hΩ m ρ q hq_top w := by dsimp [ε]; field_simp
  linarith

/-- Proposition 7 (unconstrained, `Manuscript.tex:395`): `0 < \lambda_q(m,\rho)`. -/
theorem lambda_q_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    0 < lambda_q hΩ c₂ m ρ q hq_top := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨_, _, _, _, hmρ_pos⟩
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  let u₁ : W1p volume Ω q := constantW1p Ω hΩ_bdd 1
  have hu₁_K : K_q hΩ m ρ q hq_top u₁ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) +
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [K_q_def]
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x * |W1p.value u₁ x| ^ q.toReal =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x :=
      integral_congr_ae ((value_constantW1p_ae Ω hΩ_bdd 1).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx]; simp)
    have htr : (euclideanFrontierTraceLp hΩ hq_top u₁ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ (1 : ℝ) :=
      euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hq_top continuousOn_const
        (value_constantW1p_ae Ω hΩ_bdd 1)
    have h2 : ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top u₁ x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      integral_congr_ae (htr.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; simp)
    rw [h1, h2]
  have hu₁_ne : u₁ ≠ 0 := constantW1p_ne_zero (m := volume) (p := q) Ω hΩ_bdd
    (nonempty_of_condC2 hc2) one_ne_zero
  have hmem₁ : ENNReal.ofReal (weightedEnergy Ω c₂ q u₁) / ENNReal.ofReal (K_q hΩ m ρ q hq_top u₁) ∈
      {r : ℝ≥0∞ | ∃ w : W1p volume Ω q, w ≠ 0 ∧
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := ⟨u₁, hu₁_ne, rfl⟩
  have hlam_ne_top : lambda_q_ennreal hΩ c₂ m ρ q hq_top ≠ ⊤ := by
    rw [lambda_q_ennreal_def]
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr (hu₁_K ▸ hmρ_pos)))
      (sInf_le hmem₁)
  by_contra hle0
  push Not at hle0
  have hzero_enn : lambda_q_ennreal hΩ c₂ m ρ q hq_top = 0 := by
    rw [lambda_q_def] at hle0
    rw [← ENNReal.ofReal_toReal hlam_ne_top, le_antisymm hle0 ENNReal.toReal_nonneg,
      ENNReal.ofReal_zero]
  rw [lambda_q_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos] at hzero_enn
  exact pos_of_sInf_quotient_eq_zero_contra hΩ hconn hc2 q hq_top hc₂ hc₂_nn hc₂_pos
    (P := fun _ ↦ True) (by simpa using hzero_enn)

/-- Proposition 7 (constrained, `Manuscript.tex:395`):
`0 < \lambda_q^{\mathrm{constr}}(m,\rho)` when `N \ge 2`. -/
theorem lambda_q_constr_pos {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    0 < lambda_q_constr hΩ c₂ m ρ q hq_top := by
  obtain ⟨u₀, hu₀_cone, hu₀_nZ⟩ := exists_mem_coneCTheta_diff_zeroWeightSet hN hΩ hc2 q hq1 hq_top
  have hu₀_K : 0 < K_q hΩ m ρ q hq_top u₀ :=
    lt_of_le_of_ne (K_q_nonneg hΩ hc2 q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_iff hΩ m ρ q hq_top u₀).mpr hu₀_nZ))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_K.ne' (h0 ▸ K_q_zero hΩ m ρ q hq_top)
  have hmem₀ : ENNReal.ofReal (weightedEnergy Ω c₂ q u₀) / ENNReal.ofReal (K_q hΩ m ρ q hq_top u₀) ∈
      {r : ℝ≥0∞ | ∃ w ∈ coneCTheta hΩ m ρ q hq_top \ {0},
        r = ENNReal.ofReal (weightedEnergy Ω c₂ q w) /
          ENNReal.ofReal (K_q hΩ m ρ q hq_top w)} := ⟨u₀, ⟨hu₀_cone, hu₀_ne⟩, rfl⟩
  have hlam_ne_top : lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top ≠ ⊤ := by
    rw [lambda_q_constr_ennreal_def]
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hu₀_K))
      (sInf_le hmem₀)
  by_contra hle0
  push Not at hle0
  have hzero_enn : lambda_q_constr_ennreal hΩ c₂ m ρ q hq_top = 0 := by
    rw [lambda_q_constr_def] at hle0
    rw [← ENNReal.ofReal_toReal hlam_ne_top, le_antisymm hle0 ENNReal.toReal_nonneg,
      ENNReal.ofReal_zero]
  rw [lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂ hc₂_nn hc₂_pos]
    at hzero_enn
  exact pos_of_sInf_quotient_eq_zero_contra hΩ hconn hc2 q hq_top hc₂ hc₂_nn hc₂_pos
    (P := fun w ↦ w ∈ coneCTheta hΩ m ρ q hq_top)
    (by
      convert hzero_enn using 2
      ext r
      constructor
      · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩
      · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, h3⟩)

/-- Diagonal pairing identity for the RHS of Eq. (3) (`Manuscript.tex:142`): testing at `w = u`
recovers `K_q_W u`. -/
theorem eigen_rhs_self_eq_K_q_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value u x) +
      ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
        traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top u x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      K_q_W hΩ m ρ p q hq_top u := by
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  rw [K_q_W_eq]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, mul_assoc, ← sq (W1p.value u x), ← sq_abs (W1p.value u x)]
    by_cases hx0 : W1p.value u x = 0
    · simp [hx0, (zero_lt_one.trans hq_gt).ne']
    · rw [← Real.rpow_natCast |W1p.value u x| 2, ← Real.rpow_add (abs_pos.mpr hx0)]
      congr 2; ring
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, mul_assoc, ← sq (traceLq hΩ p q hq_top u x),
      ← sq_abs (traceLq hΩ p q hq_top u x)]
    by_cases hx0 : traceLq hΩ p q hq_top u x = 0
    · simp [hx0, (zero_lt_one.trans hq_gt).ne']
    · rw [← Real.rpow_natCast |traceLq hΩ p q hq_top u x| 2, ← Real.rpow_add (abs_pos.mpr hx0)]
      congr 2; ring

/-- Proposition 8 (`Manuscript.tex:426`): for any eigenvalue `\lambda` of `(2)` and any
corresponding eigenfunction `u` (`u ≠ 0` satisfying Eq. (3), `Manuscript.tex:142`), both
`\lambda > 0` and `K_q(u) > 0`. -/
theorem eigenvalue_pos_and_K_q_W_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam : ℝ} {u : W1p volume Ω (max p q)} (hu_ne : u ≠ 0)
    (hu_eig : ∀ w : W1p volume Ω (max p q),
      weakFormB hΩ c₁ c₂ p q u w =
        lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
          ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
              traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    0 < lam ∧ 0 < K_q_W hΩ m ρ p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, _, hc₁_nn, hc₂_nn, hc₁_pos, _⟩
  have hself := hu_eig u
  rw [weakFormB_self hΩ c₁ c₂ hp1 hp_top hq1 hq_top u,
    eigen_rhs_self_eq_K_q_W hΩ m ρ hq1 hq_top u] at hself
  have hup : toW1p hΩ p q u ≠ 0 :=
    fun h0 ↦ hu_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
  have hE1 := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hup
  have hE2 := weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q u)
  have hK_nn := K_q_W_nonneg hΩ hc2 p q hq_top u
  have hprod_pos : 0 < lam * K_q_W hΩ m ρ p q hq_top u := by linarith
  have hK_pos : 0 < K_q_W hΩ m ρ p q hq_top u := by
    rcases lt_or_eq_of_le hK_nn with hlt | heq0
    · exact hlt
    · rw [← heq0, mul_zero] at hprod_pos; exact absurd hprod_pos (lt_irrefl 0)
  have hlam_pos : 0 < lam := pos_of_mul_pos_left hprod_pos hK_nn
  exact ⟨hlam_pos, hK_pos⟩

/-- Universal `IsEigenvalue` form of Proposition 8 (`Manuscript.tex:426`): if `\lambda` is an
eigenvalue of `(2)`, then `\lambda > 0` and every corresponding eigenfunction `u` satisfies
`K_q(u) > 0`. -/
theorem isEigenvalue_pos_and_K_q_W_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam : ℝ} (heig : IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam) :
    0 < lam ∧ ∀ u : W1p volume Ω (max p q), u ≠ 0 →
      (∀ w : W1p volume Ω (max p q),
        weakFormB hΩ c₁ c₂ p q u w =
          lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
            ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
                traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
              ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))) →
      0 < K_q_W hΩ m ρ p q hq_top u := by
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := (isEigenvalue_iff hΩ c₁ c₂ m ρ p q hq_top lam).mp heig
  refine ⟨(eigenvalue_pos_and_K_q_W_pos hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hu₀_ne hu₀_eig).1,
    fun u hu_ne hu_eig ↦ ?_⟩
  exact (eigenvalue_pos_and_K_q_W_pos hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hu_ne hu_eig).2

end SpectralPositivity

end Papers.arxiv_2507_08229
