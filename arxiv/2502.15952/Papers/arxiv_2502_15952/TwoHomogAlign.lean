module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.TwoHomogLimit

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Near-Origin Alignment Lemma for 2-Homogeneous Neural Networks (`init_align_2hm`)

Formalization of Lemma `\label{init_align_2hm}` from Section 3.1 and Appendix B of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `init_align_twoHomog`: for `w₀ ∈ stableSet w_*` in a 2-homogeneous network at a
  $\Delta$-second-order positive KKT point `w_*`, gradient flow from `δ • w₀` aligns with `w_*` at
  `T₁ + 4 * log(1 / δtilde δ) / (Δ + 8 * N(w_*))` with scale `b δ * δtilde δ ^ (Δ / (Δ + 8 N(w_*)))`
  and error `O(δtilde δ ^ (3 Δ / (Δ + 8 N(w_*))))`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{init_align_2hm}`: `init_align_twoHomog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section TwoHomogAlign

variable {d k n : ℕ}

/-- Stage 1 of `init_align_twoHomog`: choose `T₁ > 0` where `z₁ = ncfSol w₀` enters the tight
cone `1 - γ^2 / 8 < ⟪w_*, ‖z₁ T₁‖⁻¹ • z₁ T₁⟫`, and establish the $O(\delta^2)$ rescaled closeness
`‖δ⁻¹ • gfSol (δ • w₀) T₁ - z₁ T₁‖ < A₁ * δ^2` for all `δ > 0`. -/
private lemma twoHomog_stage1_closeness
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar w₀ : EuclideanSpace ℝ (Fin k)} (hwstar : ‖wstar‖ = 1)
    (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) {γ : ℝ} (hγ : 0 < γ)
    {β : ℝ} (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ 3) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ),
      A₂ = ‖ncfSol H x y ℓ w₀ T₁‖ ∧
      1 - γ ^ 2 / 8 <
        ⟪wstar, ‖ncfSol H x y ℓ w₀ T₁‖⁻¹ • ncfSol H x y ℓ w₀ T₁⟫_ℝ ∧
      ∀ δ > (0 : ℝ),
        ‖δ⁻¹ • gfSol H x y ℓ (δ • w₀) T₁ - ncfSol H x y ℓ w₀ T₁‖ < A₁ * δ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hw₀_norm : ‖w₀‖ = 1 := hw₀.1
  have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀_norm; linarith
  let z₁ := ncfSol H x y ℓ w₀
  have hmax_z₁ : ncfMaxTime H x y ℓ w₀ = ⊤ := ncfMaxTime_eq_top_of_two hH x y ℓ w₀
  have hdir_lim : Tendsto (fun t ↦ ‖z₁ t‖⁻¹ • z₁ t) atTop (𝓝 wstar) := by
    have ht := hw₀.2
    rw [hmax_z₁, ncfApproachFilter_top] at ht
    exact ht
  have hinner_lim : Tendsto (fun t ↦ ⟪wstar, ‖z₁ t‖⁻¹ • z₁ t⟫_ℝ) atTop (𝓝 1) := by
    have hc : Tendsto (fun u : EuclideanSpace ℝ (Fin k) ↦ ⟪wstar, u⟫_ℝ) (𝓝 wstar) (𝓝 1) := by
      have h1 : ⟪wstar, wstar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hwstar, one_pow]
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦ ⟪wstar, u⟫_ℝ) :=
        continuous_const.inner continuous_id
      simpa only [h1] using hcont.continuousAt.tendsto (x := wstar)
    exact hc.comp hdir_lim
  have hev_T₁ : ∀ᶠ t : ℝ in atTop,
      (0 : ℝ) < t ∧ 1 - γ ^ 2 / 8 < ⟪wstar, ‖z₁ t‖⁻¹ • z₁ t⟫_ℝ :=
    (eventually_gt_atTop (0 : ℝ)).and
      (hinner_lim.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_pos hγ])))
  obtain ⟨T₁, hT₁_pos, hT₁_align⟩ := hev_T₁.exists
  let A₂ : ℝ := ‖z₁ T₁‖
  have hz₁_T₁_ne : z₁ T₁ ≠ 0 :=
    ncfSol_ne_zero hH x y ℓ hw₀_ne hT₁_pos.le (hmax_z₁ ▸ WithTop.coe_lt_top T₁)
  have hA₂_pos : 0 < A₂ := norm_pos_iff.mpr hz₁_T₁_ne
  have hz₁_loc :=
    ncfSol_isLocalForwardODESol hH x y ℓ w₀ hT₁_pos.le (hmax_z₁ ▸ WithTop.coe_lt_top T₁)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hz₁_loc.continuousOn.norm).bddAbove
  let B₁ : ℝ := max M₁ 0
  have hz₁_le : ∀ t ∈ Icc 0 T₁, ‖z₁ t‖ ≤ B₁ := fun t ht ↦
    (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left M₁ 0)
  obtain ⟨μ, hμ, hgf_norm⟩ := gfSol_norm_le_of_two hH hℓ x
  let B₂ : ℝ := Real.exp (2 * μ * T₁)
  let R : ℝ := max B₁ B₂ + 1
  obtain ⟨μ₂, hμ₂⟩ := (neuralCorrelation_locallyLipschitz_grad hH x y ℓ).locallyLipschitzOn
    (s := closedBall 0 R) |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  let C_f : ℝ := |β| * Real.exp (6 * μ * T₁)
  let rate_early : ℝ := 2 * (μ₂ : ℝ) + 1 + C_f ^ 2
  have hrate_nn : 0 ≤ rate_early := by positivity
  let A₁_raw : ℝ := Real.sqrt (Real.exp (rate_early * T₁))
  let A₁ : ℝ := A₁_raw + 1
  refine ⟨T₁, hT₁_pos, A₁, by positivity, A₂, hA₂_pos, rfl, hT₁_align, fun δ hδ ↦ ?_⟩
  let w := gfSol H x y ℓ (δ • w₀)
  have hmax_w : gfMaxTime H x y ℓ (δ • w₀) = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x (δ • w₀)
  have hw_loc := gfSol_isLocalForwardODESol hH hℓ x (δ • w₀) hT₁_pos.le
    (hmax_w ▸ WithTop.coe_lt_top T₁)
  let y_d : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ δ⁻¹ • w t - z₁ t
  let V : ℝ → ℝ := fun t ↦ ‖y_d t‖ ^ 2 + δ ^ 4
  have hy_cont : ContinuousOn y_d (Icc 0 T₁) :=
    (hw_loc.continuousOn.const_smul δ⁻¹).sub hz₁_loc.continuousOn
  have hV_cont : ContinuousOn V (Icc 0 T₁) := (hy_cont.norm.pow 2).add continuousOn_const
  let V' : ℝ → ℝ := fun t ↦
    2 * ⟪y_d t, δ⁻¹ • (-trainingLossGrad H x y ℓ (w t)) - ∇ N (z₁ t)⟫_ℝ
  have hV_d : ∀ t ∈ Ico 0 T₁, HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦ by
    have hyd : HasDerivWithinAt y_d (δ⁻¹ • (-trainingLossGrad H x y ℓ (w t)) - ∇ N (z₁ t))
        (Ici t) t :=
      ((hw_loc.hasDerivWithinAt_Ici ht).const_smul δ⁻¹).sub (hz₁_loc.hasDerivWithinAt_Ici ht)
    simpa only [add_zero] using (ODE.hasDerivWithinAt_norm_sq hyd).add_const (δ ^ 4)
  have hV_le : ∀ t ∈ Ico 0 T₁, V' t ≤ -(-rate_early) * V t := fun t ht ↦ by
    have hwt_bd : ‖w t‖ ≤ δ * Real.exp (2 * μ * T₁) := by
      have h1 := hgf_norm (δ • w₀) ht.1
      have hdw : ‖δ • w₀‖ = δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, hw₀_norm, mul_one]
      have hexp : Real.exp (2 * μ * t) ≤ Real.exp (2 * μ * T₁) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2, hμ])
      rw [hdw] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hδ.le)
    have hsw_mem : δ⁻¹ • w t ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      calc δ⁻¹ * ‖w t‖ ≤ δ⁻¹ * (δ * Real.exp (2 * μ * T₁)) :=
            mul_le_mul_of_nonneg_left hwt_bd (inv_nonneg.mpr hδ.le)
        _ = B₂ := by dsimp [B₂]; field_simp [hδ.ne']
        _ ≤ R := by dsimp [R]; linarith [le_max_right B₁ B₂]
    have hz_mem : z₁ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
      rw [mem_closedBall_zero_iff]
      calc ‖z₁ t‖ ≤ B₁ := hz₁_le t (Ico_subset_Icc_self ht)
        _ ≤ R := by dsimp [R]; linarith [le_max_left B₁ B₂]
    have hgrad_lip : ‖∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)‖ ≤ (μ₂ : ℝ) * ‖y_d t‖ := by
      simpa only [dist_eq_norm] using hμ₂.dist_le_mul (δ⁻¹ • w t) hsw_mem (z₁ t) hz_mem
    have hres_bd : ‖δ⁻¹ • lossResidual H x y ℓ (w t)‖ ≤ C_f * δ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hpow3 : ‖w t‖ ^ 3 ≤ (δ * Real.exp (2 * μ * T₁)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hwt_bd 3
      have hexp3 : (Real.exp (2 * μ * T₁)) ^ 3 = Real.exp (6 * μ * T₁) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hres_abs : ‖lossResidual H x y ℓ (w t)‖ ≤ |β| * ‖w t‖ ^ 3 :=
        (hβ_bd (w t)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self β) (pow_nonneg (norm_nonneg _) 3))
      calc δ⁻¹ * ‖lossResidual H x y ℓ (w t)‖
          ≤ δ⁻¹ * (|β| * ‖w t‖ ^ 3) := mul_le_mul_of_nonneg_left hres_abs (inv_nonneg.mpr hδ.le)
        _ ≤ δ⁻¹ * (|β| * (δ * Real.exp (2 * μ * T₁)) ^ 3) := by gcongr
        _ = C_f * δ ^ 2 := by dsimp [C_f]; rw [mul_pow, hexp3]; field_simp [hδ.ne']
    have hsplit : δ⁻¹ • (-trainingLossGrad H x y ℓ (w t)) - ∇ N (z₁ t) =
        (∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)) - δ⁻¹ • lossResidual H x y ℓ (w t) := by
      have hg := euler_gradient_smul hN_hom (inv_pos.mpr hδ) (w t)
      dsimp only [N] at hg ⊢
      rw [neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (w t), smul_sub, hg,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      abel
    have h1 : ⟪y_d t, ∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)⟫_ℝ ≤ (μ₂ : ℝ) * ‖y_d t‖ ^ 2 := by
      calc ⟪y_d t, ∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)⟫_ℝ
          ≤ ‖y_d t‖ * ‖∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)‖ := real_inner_le_norm _ _
        _ ≤ ‖y_d t‖ * ((μ₂ : ℝ) * ‖y_d t‖) := mul_le_mul_of_nonneg_left hgrad_lip (norm_nonneg _)
        _ = (μ₂ : ℝ) * ‖y_d t‖ ^ 2 := by ring
    have h2 : -⟪y_d t, δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ ≤ ‖y_d t‖ * (C_f * δ ^ 2) := by
      calc -⟪y_d t, δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ
          ≤ |⟪y_d t, δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖y_d t‖ * ‖δ⁻¹ • lossResidual H x y ℓ (w t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y_d t‖ * (C_f * δ ^ 2) := mul_le_mul_of_nonneg_left hres_bd (norm_nonneg _)
    have ham : 2 * (‖y_d t‖ * (C_f * δ ^ 2)) ≤ ‖y_d t‖ ^ 2 + C_f ^ 2 * δ ^ 4 := by
      nlinarith [sq_nonneg (‖y_d t‖ - C_f * δ ^ 2)]
    have hV'eq : V' t = 2 * (⟪y_d t, ∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)⟫_ℝ -
        ⟪y_d t, δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ) := by
      calc V' t = 2 * ⟪y_d t, δ⁻¹ • (-trainingLossGrad H x y ℓ (w t)) - ∇ N (z₁ t)⟫_ℝ := rfl
        _ = 2 * ⟪y_d t, (∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)) -
              δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ := by rw [hsplit]
        _ = 2 * (⟪y_d t, ∇ N (δ⁻¹ • w t) - ∇ N (z₁ t)⟫_ℝ -
              ⟪y_d t, δ⁻¹ • lossResidual H x y ℓ (w t)⟫_ℝ) := by rw [inner_sub_right]
    have hV' : V' t ≤ (2 * (μ₂ : ℝ) + 1) * ‖y_d t‖ ^ 2 + C_f ^ 2 * δ ^ 4 := by
      rw [hV'eq]; linarith only [h1, h2, ham]
    have hmu2_nn : 0 ≤ (μ₂ : ℝ) := μ₂.coe_nonneg
    have hnn1 : 0 ≤ (2 * (μ₂ : ℝ) + 1) * δ ^ 4 := by positivity
    have hnn2 : 0 ≤ C_f ^ 2 * ‖y_d t‖ ^ 2 := by positivity
    have hr : (2 * (μ₂ : ℝ) + 1) * ‖y_d t‖ ^ 2 + C_f ^ 2 * δ ^ 4 ≤
        -(-rate_early) * V t := by
      dsimp [V, rate_early]
      calc (2 * (μ₂ : ℝ) + 1) * ‖y_d t‖ ^ 2 + C_f ^ 2 * δ ^ 4
          ≤ (2 * (μ₂ : ℝ) + 1) * ‖y_d t‖ ^ 2 + C_f ^ 2 * δ ^ 4 +
              (2 * (μ₂ : ℝ) + 1) * δ ^ 4 + C_f ^ 2 * ‖y_d t‖ ^ 2 := by linarith only [hnn1, hnn2]
        _ = -(-(2 * (μ₂ : ℝ) + 1 + C_f ^ 2)) * (‖y_d t‖ ^ 2 + δ ^ 4) := by ring
    exact hV'.trans hr
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
    ⟨hT₁_pos.le, le_rfl⟩
  have hV0 : V 0 = δ ^ 4 := by
    dsimp [V, y_d, w, z₁]
    rw [gfSol_zero, ncfSol_zero, inv_smul_smul₀ hδ.ne', sub_self, norm_zero, sq, mul_zero,
      zero_add]
  simp only [hV0, sub_zero, neg_mul, neg_neg] at hgron
  have hsq : ‖y_d T₁‖ ^ 2 ≤ (A₁_raw * δ ^ 2) ^ 2 := by
    have hV_ge : ‖y_d T₁‖ ^ 2 ≤ V T₁ := le_add_of_nonneg_right (pow_nonneg hδ.le 4)
    have hA_sq : A₁_raw ^ 2 = Real.exp (rate_early * T₁) := Real.sq_sqrt (Real.exp_pos _).le
    calc ‖y_d T₁‖ ^ 2 ≤ V T₁ := hV_ge
      _ ≤ δ ^ 4 * Real.exp (rate_early * T₁) := hgron
      _ = (A₁_raw * δ ^ 2) ^ 2 := by rw [mul_pow, hA_sq]; ring
  have hle_raw : ‖y_d T₁‖ ≤ A₁_raw * δ ^ 2 := by
    have hrhs_nn : 0 ≤ A₁_raw * δ ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg (y_d T₁)]
  have hlt_A₁ : A₁_raw * δ ^ 2 < A₁ * δ ^ 2 := by dsimp [A₁]; nlinarith [sq_pos_of_pos hδ]
  exact hle_raw.trans_lt hlt_A₁

/-- Stage 2 of `init_align_twoHomog`: given an intermediate vector `a` inside the tight cone
`1 - γ < ⟪w_*, ‖a‖⁻¹ • a⟫` with `0 < ‖a‖ < 1` and `(β / (4 N(w_*))) ‖a‖^2 exp(4 Tbar N(w_*))
< min(1/2, γ)`, compare `(‖a‖⁻¹ • gfSol a)` against `z₃ = ncfSol (‖a‖⁻¹ • a)` on `[0, Tbar]`
to obtain the `O(‖a‖^(3 Δ / (Δ + 8 N(w_*))))` alignment estimate at `Tbar`. -/
private lemma twoHomog_stage2_alignment
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ γ₃ γ₄ κ₁ κ₂ β : ℝ} (hγ : 0 < γ) (hγ3 : γ ≤ γ₃) (hγ4 : γ ≤ γ₄) (hκ₁ : 0 < κ₁)
    (hκ₁₂ : κ₁ ≤ κ₂) (hβ : 0 < β)
    (hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      neuralCorrelation H x y ℓ u ≤ neuralCorrelation H x y ℓ wstar)
    (hcone_align : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ (neuralCorrelation H x y ℓ) u⟫_ℝ -
          2 * neuralCorrelation H x y ℓ u * ⟪wstar, u⟫_ℝ)
    (hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • u) - ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
            t₁ • u - t₂ • wstar⟫_ℝ ≤
          2 * neuralCorrelation H x y ℓ wstar * ‖t₁ • u - t₂ • wstar‖ ^ 2)
    (hrate : ∀ w₀ : EuclideanSpace ℝ (Fin k), ‖w₀‖ = 1 → 1 - γ₃ < ⟪wstar, w₀⟫_ℝ →
      let w := ncfSol H x y ℓ w₀
      let g := fun t : ℝ ↦ Real.exp (-2 * t * neuralCorrelation H x y ℓ wstar) • w t
      ncfMaxTime H x y ℓ w₀ = ⊤ ∧
        (∀ t : ℝ, 0 ≤ t → w t ≠ 0 ∧ 1 ≤ ‖w t‖ ∧
          1 - Real.exp (-t * Δ) * γ₃ ≤ ⟪wstar, w t⟫_ℝ / ‖w t‖ ∧
          w t = Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) • g t ∧
          κ₁ ≤ ‖g t‖ ∧ ‖g t‖ ≤ κ₂))
    (hhess : ∀ u v : EuclideanSpace ℝ (Fin k),
      u ≠ 0 → v ≠ 0 → (1 - γ₄) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ₄) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ (neuralCorrelation H x y ℓ) u - ∇ (neuralCorrelation H x y ℓ) v, u - v⟫_ℝ ≤
          (2 * (2 - 1) * neuralCorrelation H x y ℓ wstar + neuralCorrelation H x y ℓ wstar) *
            (max ‖u‖ ‖v‖) ^ ((2 : ℝ) - 2) * ‖u - v‖ ^ 2)
    (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ 3)
    {a : EuclideanSpace ℝ (Fin k)} (ha_pos : 0 < ‖a‖) (ha_lt1 : ‖a‖ < 1)
    (hw₁_in_cone : 1 - γ < ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ)
    (hsmall_u :
      ‖‖a‖⁻¹ • a - wstar‖ +
        (β / (4 * neuralCorrelation H x y ℓ wstar)) * ‖a‖ ^ 2 *
          Real.exp (4 * (4 * Real.log (1 / ‖a‖) / (Δ + 8 * neuralCorrelation H x y ℓ wstar)) *
            neuralCorrelation H x y ℓ wstar) <
        min (1 / 2 : ℝ) γ) :
    let N := neuralCorrelation H x y ℓ
    let w₁ := ‖a‖⁻¹ • a
    let Tbar := 4 * Real.log (1 / ‖a‖) / (Δ + 8 * N wstar)
    let bval := ‖Real.exp (-2 * Tbar * N wstar) • ncfSol H x y ℓ w₁ Tbar‖
    bval ∈ Icc κ₁ κ₂ ∧
      ‖gfSol H x y ℓ a Tbar - (bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar))) • wstar‖ ≤
        (β / (3 * N wstar) + κ₂ * Real.sqrt (2 * γ₃)) *
          ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
  intro N w₁ Tbar bval
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hΔ : 0 < Δ := hkkt.2.1
  have hκ₂_pos : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  have hw₁_norm : ‖w₁‖ = 1 := by
    dsimp [w₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_cancel₀ ha_pos.ne']
  have hTbar_pos : 0 < Tbar :=
    div_pos (mul_pos (by norm_num) (Real.log_pos ((one_lt_div ha_pos).mpr ha_lt1))) (by positivity)
  have hcomp := twoHomog_cone_comparison hH hℓ x hkkt hNpos hγ hN_cone hinn_cone hβ hβ_bd
    ha_ne hTbar_pos.le hsmall_u
  obtain ⟨hmax_z₃, hz₃_prop⟩ := hrate w₁ hw₁_norm (by linarith only [hw₁_in_cone, hγ3])
  let z₃ := ncfSol H x y ℓ w₁
  have hz₃_cone : ∀ s ∈ Icc 0 Tbar, 1 - γ < ⟪wstar, ‖z₃ s‖⁻¹ • z₃ s⟫_ℝ :=
    ncf_unit_cone_invariant_on hH x y ℓ hΔ hcone_align hw₁_norm hw₁_in_cone hTbar_pos.le
      (hmax_z₃ ▸ WithTop.coe_lt_top Tbar)
  let u := gfSol H x y ℓ a
  let e_u : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ ‖a‖⁻¹ • u s - z₃ s
  let V_u : ℝ → ℝ := fun s ↦ ‖e_u s‖
  have hmax_u : gfMaxTime H x y ℓ a = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x a
  have hu_loc := gfSol_isLocalForwardODESol hH hℓ x a hTbar_pos.le (hmax_u ▸ WithTop.coe_lt_top _)
  have hz₃_loc :=
    ncfSol_isLocalForwardODESol hH x y ℓ w₁ hTbar_pos.le (hmax_z₃ ▸ WithTop.coe_lt_top _)
  have heu_cont : ContinuousOn e_u (Icc 0 Tbar) :=
    (hu_loc.continuousOn.const_smul ‖a‖⁻¹).sub hz₃_loc.continuousOn
  let rhs_eu : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦
    ∇ N (‖a‖⁻¹ • u s) - ∇ N (z₃ s) - ‖a‖⁻¹ • lossResidual H x y ℓ (u s)
  have heu_deriv : ∀ s ∈ Ico 0 Tbar, HasDerivWithinAt e_u (rhs_eu s) (Ici s) s := fun s hs ↦ by
    have hd := ((hu_loc.hasDerivWithinAt_Ici hs).const_smul ‖a‖⁻¹).sub
      (hz₃_loc.hasDerivWithinAt_Ici hs)
    refine hd.congr_deriv ?_
    have hg : ‖a‖⁻¹ • ∇ (neuralCorrelation H x y ℓ) (u s) =
        ∇ (neuralCorrelation H x y ℓ) (‖a‖⁻¹ • u s) := by
      have h1 := (euler_gradient_smul hN_hom (inv_pos.mpr ha_pos) (u s)).symm
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h1
    rw [neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (u s), smul_sub, hg]
    dsimp only [rhs_eu, N, z₃]; abel
  let g_fn : ℝ → ℝ := fun _ ↦ 3 * N wstar
  let h_fn : ℝ → ℝ := fun s ↦ β * ‖a‖ ^ 2 * Real.exp (6 * s * N wstar)
  have hV_le : ∀ s ∈ Ico 0 Tbar,
      NormedSpace.normTangentPos (e_u s) (rhs_eu s) ≤ g_fn s * V_u s + h_fn s := fun s hs ↦ by
    have hs_icc := Ico_subset_Icc_self hs
    have hu_bd := (hcomp s hs_icc).2.1
    change ‖u s‖ ≤ ‖a‖ * Real.exp (2 * s * N wstar) at hu_bd
    have hres : ‖a‖⁻¹ * ‖lossResidual H x y ℓ (u s)‖ ≤ h_fn s := by
      have hpow3 : ‖u s‖ ^ 3 ≤ (‖a‖ * Real.exp (2 * s * N wstar)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_bd 3
      have hexp3 : (Real.exp (2 * s * N wstar)) ^ 3 = Real.exp (6 * s * N wstar) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc ‖a‖⁻¹ * ‖lossResidual H x y ℓ (u s)‖
          ≤ ‖a‖⁻¹ * (β * ‖u s‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hβ_bd _) (inv_nonneg.mpr ha_pos.le)
        _ ≤ ‖a‖⁻¹ * (β * (‖a‖ * Real.exp (2 * s * N wstar)) ^ 3) := by gcongr
        _ = h_fn s := by dsimp [h_fn]; rw [mul_pow, hexp3]; field_simp [ha_pos.ne']
    by_cases he0 : e_u s = 0
    · have hqz : ‖a‖⁻¹ • u s = z₃ s := sub_eq_zero.mp he0
      have hr0 : rhs_eu s = -(‖a‖⁻¹ • lossResidual H x y ℓ (u s)) := by
        dsimp [rhs_eu]; rw [hqz, sub_self, zero_sub]
      rw [he0, NormedSpace.normTangentPos_zero_left, hr0, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      dsimp [V_u]; rw [he0, norm_zero, mul_zero, zero_add]; exact hres
    · rw [ODE.normTangentPos_eq_inner_div_norm he0 _]
      have hus_ne : u s ≠ 0 :=
        gfSol_ne_zero hH hℓ x ha_ne hs.1 (hmax_u ▸ WithTop.coe_lt_top s)
      have hus_smul_ne : ‖a‖⁻¹ • u s ≠ 0 := smul_ne_zero (inv_pos.mpr ha_pos).ne' hus_ne
      have hz₃s_ne : z₃ s ≠ 0 := (hz₃_prop s hs.1).1
      have hus_cone : (1 - γ₄) * ‖‖a‖⁻¹ • u s‖ ≤ ⟪‖a‖⁻¹ • u s, wstar⟫_ℝ := by
        have hpos : 0 < ‖‖a‖⁻¹ • u s‖ := norm_pos_iff.mpr hus_smul_ne
        have hc := (hcomp s hs_icc).1
        have hunit_eq : ‖‖a‖⁻¹ • u s‖⁻¹ • (‖a‖⁻¹ • u s) = ‖u s‖⁻¹ • u s := by
          have hus_pos : 0 < ‖u s‖ := norm_pos_iff.mpr hus_ne
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), smul_smul]
          congr 1; field_simp [ha_pos.ne', hus_pos.ne']
        have h1 : 1 - γ₄ ≤ ⟪‖‖a‖⁻¹ • u s‖⁻¹ • (‖a‖⁻¹ • u s), wstar⟫_ℝ := by
          rw [hunit_eq, real_inner_comm]; linarith
        rw [real_inner_smul_left] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at h2
      have hz₃s_cone : (1 - γ₄) * ‖z₃ s‖ ≤ ⟪z₃ s, wstar⟫_ℝ := by
        have hpos : 0 < ‖z₃ s‖ := norm_pos_iff.mpr hz₃s_ne
        have hc := hz₃_cone s hs_icc
        have h1 : 1 - γ₄ ≤ ⟪‖z₃ s‖⁻¹ • z₃ s, wstar⟫_ℝ := by
          rw [real_inner_comm]; linarith
        rw [real_inner_smul_left] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at h2
      have hquad := hhess (‖a‖⁻¹ • u s) (z₃ s) hus_smul_ne hz₃s_ne hus_cone hz₃s_cone
      rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hquad
      have hleft : ⟪e_u s, ∇ N (‖a‖⁻¹ • u s) - ∇ N (z₃ s)⟫_ℝ ≤ 3 * N wstar * ‖e_u s‖ ^ 2 := by
        rw [real_inner_comm]; linarith only [hquad]
      have hcs : -⟪e_u s, ‖a‖⁻¹ • lossResidual H x y ℓ (u s)⟫_ℝ ≤ ‖e_u s‖ * h_fn s := by
        have h1 := neg_le_abs (⟪e_u s, ‖a‖⁻¹ • lossResidual H x y ℓ (u s)⟫_ℝ)
        have h2 := abs_real_inner_le_norm (e_u s) (‖a‖⁻¹ • lossResidual H x y ℓ (u s))
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)] at h2
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
      have hnum : ⟪e_u s, rhs_eu s⟫_ℝ ≤ ‖e_u s‖ * (g_fn s * V_u s + h_fn s) := by
        change ⟪e_u s, (∇ N (‖a‖⁻¹ • u s) - ∇ N (z₃ s)) -
          ‖a‖⁻¹ • lossResidual H x y ℓ (u s)⟫_ℝ ≤ ‖e_u s‖ * (3 * N wstar * ‖e_u s‖ + h_fn s)
        rw [inner_sub_right]
        nlinarith [hleft, hcs]
      exact (div_le_iff₀ (norm_pos_iff.mpr he0)).mpr (by rw [mul_comm] at hnum; exact hnum)
  have hgron := gronwall_linear_inhomog hTbar_pos.le heu_cont.norm
    (fun s hs ↦ ODE.hasDerivWithinAt_norm (heu_deriv s hs)) continuousOn_const
    ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn)
    hV_le Tbar ⟨hTbar_pos.le, le_rfl⟩
  dsimp only at hgron
  have hV0 : ‖e_u 0‖ = 0 := by
    dsimp [e_u, u, z₃, w₁]; rw [gfSol_zero, ncfSol_zero, sub_self, norm_zero]
  have hP_eq : ∀ r : ℝ, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) = Real.exp (-3 * r * N wstar) :=
    fun r ↦ by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 1; ring
  have hP_inv : (Real.exp (-∫ τ in (0 : ℝ)..Tbar, g_fn τ))⁻¹ = Real.exp (3 * Tbar * N wstar) := by
    rw [hP_eq Tbar, ← Real.exp_neg]; congr 1; ring
  have hint_bd : ∫ r in (0 : ℝ)..Tbar, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r ≤
      (β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (3 * Tbar * N wstar) := by
    have heq : (fun r ↦ Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r) =
        fun r ↦ β * ‖a‖ ^ 2 * Real.exp (3 * r * N wstar) := by
      funext r; rw [hP_eq r]; dsimp [h_fn]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [heq, intervalIntegral.integral_const_mul]
    let G : ℝ → ℝ := fun r ↦ Real.exp (3 * r * N wstar) / (3 * N wstar)
    have hG : ∀ r ∈ uIcc (0 : ℝ) Tbar, HasDerivAt G (Real.exp (3 * r * N wstar)) r := fun r _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 3 * τ * N wstar) (3 * N wstar) r := by
        simpa using ((hasDerivAt_id' r).const_mul (3 : ℝ)).mul_const (N wstar)
      exact ((Real.hasDerivAt_exp _).comp r hlin).div_const (3 * N wstar) |>.congr_deriv
        (mul_div_cancel_right₀ _ (by positivity))
    have hG_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable _ _)
    rw [hG_int]
    dsimp [G]; rw [mul_zero, zero_mul, Real.exp_zero]
    have hle : Real.exp (3 * Tbar * N wstar) / (3 * N wstar) - 1 / (3 * N wstar) ≤
        Real.exp (3 * Tbar * N wstar) / (3 * N wstar) := by
      linarith [div_pos one_pos (by positivity : (0 : ℝ) < 3 * N wstar)]
    calc β * ‖a‖ ^ 2 * (Real.exp (3 * Tbar * N wstar) / (3 * N wstar) - 1 / (3 * N wstar))
        ≤ β * ‖a‖ ^ 2 * (Real.exp (3 * Tbar * N wstar) / (3 * N wstar)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (3 * Tbar * N wstar) := by ring
  have hexp_Tbar_2 : Real.exp (2 * Tbar * N wstar) =
      ‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar))) := by
    have hlog : Real.log (1 / ‖a‖) = -Real.log ‖a‖ := by simp
    have hid : 2 * Tbar * N wstar = Real.log ‖a‖ * (-(8 * N wstar / (Δ + 8 * N wstar))) := by
      dsimp [Tbar]; rw [hlog]; ring
    rw [hid, ← Real.rpow_def_of_pos ha_pos]
  have hexp_Tbar_6 : Real.exp (6 * Tbar * N wstar) =
      ‖a‖ ^ (-(24 * N wstar / (Δ + 8 * N wstar))) := by
    have hid : 6 * Tbar * N wstar = ((3 : ℕ) : ℝ) * (2 * Tbar * N wstar) := by norm_num; ring
    rw [hid, Real.exp_nat_mul, hexp_Tbar_2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ha_pos.le]
    congr 1; ring
  have heu_Tbar : ‖u Tbar - ‖a‖ • z₃ Tbar‖ ≤
      (β / (3 * N wstar)) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
    have h1 : ‖e_u Tbar‖ ≤ (β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (6 * Tbar * N wstar) := by
      change ‖e_u Tbar‖ ≤ (Real.exp (-∫ τ in (0 : ℝ)..Tbar, g_fn τ))⁻¹ *
        (‖e_u 0‖ + ∫ r in (0 : ℝ)..Tbar, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r)
        at hgron
      rw [hV0, zero_add, hP_inv] at hgron
      calc ‖e_u Tbar‖ ≤ Real.exp (3 * Tbar * N wstar) *
            ((β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (3 * Tbar * N wstar)) :=
          hgron.trans (mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos _).le)
        _ = (β / (3 * N wstar)) * ‖a‖ ^ 2 *
            (Real.exp (3 * Tbar * N wstar) * Real.exp (3 * Tbar * N wstar)) := by ring
        _ = (β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (6 * Tbar * N wstar) := by
            rw [← Real.exp_add]; congr 2; ring
    have heq_u : u Tbar - ‖a‖ • z₃ Tbar = ‖a‖ • e_u Tbar := by
      dsimp [e_u]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hpow_u : ‖a‖ ^ 3 * Real.exp (6 * Tbar * N wstar) =
        ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
      rw [hexp_Tbar_6, ← Real.rpow_natCast ‖a‖ 3, ← Real.rpow_add ha_pos]
      have hden : Δ + 8 * N wstar ≠ 0 := by positivity
      have hexp_eq : ((3 : ℕ) : ℝ) + -(24 * N wstar / (Δ + 8 * N wstar)) =
          3 * Δ / (Δ + 8 * N wstar) := by
        rw [eq_div_iff hden, add_mul, neg_mul, div_mul_cancel₀ _ hden]; norm_num; ring
      rw [hexp_eq]
    rw [heq_u, norm_smul, Real.norm_of_nonneg ha_pos.le]
    calc ‖a‖ * ‖e_u Tbar‖
        ≤ ‖a‖ * ((β / (3 * N wstar)) * ‖a‖ ^ 2 * Real.exp (6 * Tbar * N wstar)) :=
          mul_le_mul_of_nonneg_left h1 ha_pos.le
      _ = (β / (3 * N wstar)) * (‖a‖ ^ 3 * Real.exp (6 * Tbar * N wstar)) := by ring
      _ = (β / (3 * N wstar)) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by rw [hpow_u]
  obtain ⟨hz₃_ne, _, hz₃_al, hz₃_g, hb_low, hb_high⟩ := hz₃_prop Tbar hTbar_pos.le
  have hden_ne : Δ + 8 * N wstar ≠ 0 := by linarith only [hΔ, hNpos]
  have hdt_z3_norm : ‖a‖ * ‖z₃ Tbar‖ = bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) := by
    have hz_n : ‖z₃ Tbar‖ = Real.exp (2 * Tbar * N wstar) * bval := by
      have hz_eq : z₃ Tbar = Real.exp (2 * Tbar * N wstar) •
          (Real.exp (-2 * Tbar * N wstar) • ncfSol H x y ℓ w₁ Tbar) := hz₃_g
      rw [hz_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hz_n, hexp_Tbar_2]
    have hpow_d : ‖a‖ * ‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar))) =
        ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) := by
      have hexp_sum : 1 + -(8 * N wstar / (Δ + 8 * N wstar)) = Δ / (Δ + 8 * N wstar) := by
        field_simp [hden_ne]; ring
      calc ‖a‖ * ‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar)))
          = ‖a‖ ^ (1 : ℝ) * ‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar))) := by rw [Real.rpow_one]
        _ = ‖a‖ ^ (1 + -(8 * N wstar / (Δ + 8 * N wstar))) := (Real.rpow_add ha_pos _ _).symm
        _ = ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) := by rw [hexp_sum]
    calc ‖a‖ * (‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar))) * bval)
        = bval * (‖a‖ * ‖a‖ ^ (-(8 * N wstar / (Δ + 8 * N wstar)))) := by ring
      _ = bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) := by rw [hpow_d]
  have hz3_wstar : ‖‖a‖ • z₃ Tbar - (bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar))) • wstar‖ ≤
      κ₂ * Real.sqrt (2 * γ₃) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
    have hz3_pos : 0 < ‖z₃ Tbar‖ := norm_pos_iff.mpr hz₃_ne
    have hunit_norm : ‖‖z₃ Tbar‖⁻¹ • z₃ Tbar‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz3_pos.le), inv_mul_cancel₀ hz3_pos.ne']
    have hdiff_sq : ‖‖z₃ Tbar‖⁻¹ • z₃ Tbar - wstar‖ ^ 2 ≤ 2 * γ₃ * Real.exp (-Tbar * Δ) := by
      have hid := one_sub_inner_unit_eq hunit_norm hwstar
      have hdiv : ⟪wstar, z₃ Tbar⟫_ℝ / ‖z₃ Tbar‖ = ⟪‖z₃ Tbar‖⁻¹ • z₃ Tbar, wstar⟫_ℝ := by
        rw [real_inner_comm, real_inner_smul_left, inv_mul_eq_div]
      rw [← hdiv] at hid
      linarith only [hid, hz₃_al]
    have hexp_dT : Real.exp (-Tbar * Δ) = ‖a‖ ^ (4 * Δ / (Δ + 8 * N wstar)) := by
      have hlog : Real.log (1 / ‖a‖) = -Real.log ‖a‖ := by simp
      have hid : -Tbar * Δ = Real.log ‖a‖ * (4 * Δ / (Δ + 8 * N wstar)) := by
        dsimp [Tbar]; rw [hlog]; ring
      rw [hid, ← Real.rpow_def_of_pos ha_pos]
    have hdiff_dir : ‖‖z₃ Tbar‖⁻¹ • z₃ Tbar - wstar‖ ≤
        Real.sqrt (2 * γ₃) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar)) := by
      rw [hexp_dT] at hdiff_sq
      have hrhs_sq : (Real.sqrt (2 * γ₃) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar))) ^ 2 =
          2 * γ₃ * ‖a‖ ^ (4 * Δ / (Δ + 8 * N wstar)) := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [hγ, hγ3]), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul ha_pos.le]
        congr 2; ring
      have hnn : 0 ≤ Real.sqrt (2 * γ₃) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha_pos.le _)
      by_contra hlt; push Not at hlt
      have hsq := pow_lt_pow_left₀ hlt hnn two_ne_zero
      linarith only [hdiff_sq, hrhs_sq, hsq]
    have heq_s : ‖a‖ • z₃ Tbar - (bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar))) • wstar =
        (‖a‖ * ‖z₃ Tbar‖) • (‖z₃ Tbar‖⁻¹ • z₃ Tbar - wstar) := by
      rw [hdt_z3_norm, smul_sub, smul_smul, ← hdt_z3_norm, mul_assoc,
        mul_inv_cancel₀ hz3_pos.ne', mul_one]
    rw [heq_s, norm_smul, Real.norm_of_nonneg (mul_nonneg ha_pos.le hz3_pos.le), hdt_z3_norm]
    have hpow_sum : ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar)) =
        ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; ring
    calc bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) * ‖‖z₃ Tbar‖⁻¹ • z₃ Tbar - wstar‖
        ≤ κ₂ * ‖a‖ ^ (Δ / (Δ + 8 * N wstar)) *
            (Real.sqrt (2 * γ₃) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb_high (Real.rpow_nonneg ha_pos.le _))
            hdiff_dir (norm_nonneg _) (mul_nonneg hκ₂_pos.le (Real.rpow_nonneg ha_pos.le _))
      _ = κ₂ * Real.sqrt (2 * γ₃) *
            (‖a‖ ^ (Δ / (Δ + 8 * N wstar)) * ‖a‖ ^ (2 * Δ / (Δ + 8 * N wstar))) := by ring
      _ = κ₂ * Real.sqrt (2 * γ₃) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by rw [hpow_sum]
  refine ⟨⟨hb_low, hb_high⟩, ?_⟩
  calc ‖u Tbar - (bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar))) • wstar‖
      ≤ ‖u Tbar - ‖a‖ • z₃ Tbar‖ +
          ‖‖a‖ • z₃ Tbar - (bval * ‖a‖ ^ (Δ / (Δ + 8 * N wstar))) • wstar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (β / (3 * N wstar)) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) +
          κ₂ * Real.sqrt (2 * γ₃) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) :=
        add_le_add heu_Tbar hz3_wstar
    _ = (β / (3 * N wstar) + κ₂ * Real.sqrt (2 * γ₃)) * ‖a‖ ^ (3 * Δ / (Δ + 8 * N wstar)) := by
        ring

/-- **Lemma `init_align_2hm`** (`sample.tex` `\label{init_align_2hm}`): if `w₀ ∈ stableSet w_*`
and `w_*` is a $\Delta$-second-order positive KKT point of `neuralCorrelation`, then there exist
constants `T₁, a₁, A₁, A₂, κ₁ > 0`, `κ₂ ≥ κ₁`, `δ₀ > 0`, and functions `δtilde b : ℝ → ℝ`
such that for every `δ ∈ (0, δ₀)`, `δtilde δ ∈ (A₂ δ - A₁ δ^3, A₂ δ + A₁ δ^3)`, `b δ ∈ [κ₁, κ₂]`,
and `gfSol (δ • w₀)` is aligned with `w_*` at `T₁ + 4 log(1 / δtilde δ) / (Δ + 8 N(w_*))`. -/
theorem init_align_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ∃ T₁ > (0 : ℝ), ∃ a₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ),
      ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁, ∃ δ₀ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧
          b δ ∈ Icc κ₁ κ₂ ∧
          ‖gfSol H x y ℓ (δ • w₀)
              (T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * neuralCorrelation H x y ℓ wstar)) -
            (b δ * δtilde δ ^ (Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar))) • wstar‖ ≤
            a₁ * δtilde δ ^ (3 * Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar)) := by
  let N := neuralCorrelation H x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hΔ : 0 < Δ := hkkt.2.1
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ₂, hγ₂, hcone2⟩ :=
    ncf_cone_one_sided_lipschitz_two_boundedRatio hH x y ℓ hkkt (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨γ₃, hγ₃, κ₁, hκ₁_pos, κ₂, hκ₁_le, hrate⟩ := ncf_rate_twoHomog hH x y ℓ hkkt hNpos
  obtain ⟨γ₄, hγ₄, hhess⟩ := ncf_hessian_cone_quad_le hH x y ℓ hkkt hNpos.le hNpos
  let γ : ℝ := min γ₁ (min γ₂ (min γ₃ (min γ₄ (1 / 4 : ℝ))))
  have hγ_pos : 0 < γ := lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ (by norm_num))))
  have hγ_le_quarter : γ ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N u ≤ N wstar := fun u hu hc ↦ by
    have h1 := (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.2
    have hsq : 0 ≤ (Δ / 4) * ‖u - wstar‖ ^ 2 := by positivity
    linarith
  have hcone_align : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ N u⟫_ℝ - 2 * N u * ⟪wstar, u⟫_ℝ := fun u hu hc ↦
    (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.1
  have hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ →
        ⟪∇ N (t₁ • u) - ∇ N (t₂ • wstar), t₁ • u - t₂ • wstar⟫_ℝ ≤
          2 * N wstar * ‖t₁ • u - t₂ • wstar‖ ^ 2 := fun u hu hc t₁ t₂ ht₁ ht₁₂ ht2 ↦
    hcone2 u hu (hc.trans' (sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) 1))
      t₁ t₂ ht₁ ht₁₂ ht2
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le_two hH hℓ x
  obtain ⟨T₁, hT₁_pos, A₁, hA₁_pos, A₂, hA₂_pos, hA₂_eq, hT₁_align, h_early_bd⟩ :=
    twoHomog_stage1_closeness hH hℓ x hwstar hw₀ hγ_pos hβ_bd
  let z₁ := ncfSol H x y ℓ w₀
  let p₂ : ℝ := 2 * Δ / (Δ + 8 * N wstar)
  have hp₂_pos : 0 < p₂ := by positivity
  let δ_cone : ℝ := ((γ * N wstar / β) ^ p₂⁻¹) / ((3 / 2 : ℝ) * A₂)
  let δ₀ : ℝ := min (Real.sqrt (γ ^ 2 * A₂ / (16 * A₁))) (min (1 / (3 * A₂)) δ_cone)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let δtilde : ℝ → ℝ := fun δ ↦ ‖gfSol H x y ℓ (δ • w₀) T₁‖
  let b : ℝ → ℝ := fun δ ↦
    let a := gfSol H x y ℓ (δ • w₀) T₁
    let w₁ := ‖a‖⁻¹ • a
    let Tbar := 4 * Real.log (1 / ‖a‖) / (Δ + 8 * N wstar)
    ‖Real.exp (-2 * Tbar * N wstar) • ncfSol H x y ℓ w₁ Tbar‖
  let a₁ : ℝ := β / (3 * N wstar) + κ₂ * Real.sqrt (2 * γ₃) + 1
  have hκ₂_pos : 0 < κ₂ := hκ₁_pos.trans_le hκ₁_le
  have ha₁_pos : 0 < a₁ := by positivity
  refine ⟨T₁, hT₁_pos, a₁, ha₁_pos, A₁, hA₁_pos, A₂, hA₂_pos, κ₁, hκ₁_pos, κ₂, hκ₁_le,
    δ₀, hδ₀_pos, δtilde, b, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_align_sq : A₁ * δ ^ 2 < γ ^ 2 * A₂ / 16 := by
    have hlt := hδ.2.trans_le (min_le_left _ _)
    have hsq : δ ^ 2 < γ ^ 2 * A₂ / (16 * A₁) := by
      calc δ ^ 2 < (Real.sqrt (γ ^ 2 * A₂ / (16 * A₁))) ^ 2 :=
            pow_lt_pow_left₀ hlt hδ_pos.le two_ne_zero
        _ = γ ^ 2 * A₂ / (16 * A₁) := Real.sq_sqrt (by positivity)
    calc A₁ * δ ^ 2 < A₁ * (γ ^ 2 * A₂ / (16 * A₁)) := mul_lt_mul_of_pos_left hsq hA₁_pos
      _ = γ ^ 2 * A₂ / 16 := by field_simp [hA₁_pos.ne']
  have hA₁δ_half : A₁ * δ ^ 2 < A₂ / 2 := by
    have hγ2 : γ ^ 2 < 8 := by nlinarith [hγ_pos, hγ_le_quarter]
    linarith [hδ_align_sq, show γ ^ 2 * A₂ / 16 < A₂ / 2 by nlinarith]
  let a := gfSol H x y ℓ (δ • w₀) T₁
  have hdiff_a : ‖δ⁻¹ • a - z₁ T₁‖ < A₁ * δ ^ 2 := h_early_bd δ hδ_pos
  have hdiff_mul : ‖a - δ • z₁ T₁‖ < A₁ * δ ^ 3 := by
    have heq : a - δ • z₁ T₁ = δ • (δ⁻¹ • a - z₁ T₁) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖δ⁻¹ • a - z₁ T₁‖ < δ * (A₁ * δ ^ 2) := mul_lt_mul_of_pos_left hdiff_a hδ_pos
      _ = A₁ * δ ^ 3 := by ring
  have hnorm_dz : ‖δ • z₁ T₁‖ = A₂ * δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, ← hA₂_eq, mul_comm]
  have habs_norm : |‖a‖ - A₂ * δ| < A₁ * δ ^ 3 := by
    rw [← hnorm_dz]
    exact (abs_norm_sub_norm_le a (δ • z₁ T₁)).trans_lt hdiff_mul
  have hdt_mem : δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) := by
    have h1 := abs_lt.mp habs_norm
    exact ⟨by dsimp [δtilde]; linarith, by dsimp [δtilde]; linarith⟩
  have hA₁δ₃_lt : A₁ * δ ^ 3 < (A₂ / 2) * δ := by
    calc A₁ * δ ^ 3 = (A₁ * δ ^ 2) * δ := by ring
      _ < (A₂ / 2) * δ := mul_lt_mul_of_pos_right hA₁δ_half hδ_pos
  have hdt_low : (A₂ / 2) * δ < δtilde δ := by linarith only [hdt_mem.1, hA₁δ₃_lt]
  have hdt_pos : 0 < δtilde δ := lt_trans (mul_pos (half_pos hA₂_pos) hδ_pos) hdt_low
  have hdt_high : δtilde δ < (3 / 2 : ℝ) * A₂ * δ := by linarith only [hdt_mem.2, hA₁δ₃_lt]
  have hdt_lt1 : δtilde δ < 1 := by
    have h1 : δ < 1 / (3 * A₂) := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : (3 / 2 : ℝ) * A₂ * δ < (3 / 2 : ℝ) * A₂ * (1 / (3 * A₂)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : (3 / 2 : ℝ) * A₂ * (1 / (3 * A₂)) = 1 / 2 := by field_simp [hA₂_pos.ne']
    linarith
  let w₁ : EuclideanSpace ℝ (Fin k) := ‖a‖⁻¹ • a
  have hw₁_norm : ‖w₁‖ = 1 := by
    dsimp [w₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt_pos.le),
      inv_mul_cancel₀ hdt_pos.ne']
  have hw₁_align : 1 - γ ^ 2 / 4 < ⟪wstar, w₁⟫_ℝ := by
    have hinner_dz : (1 - γ ^ 2 / 8) * A₂ < ⟪wstar, z₁ T₁⟫_ℝ := by
      have h1 := mul_lt_mul_of_pos_right hT₁_align hA₂_pos
      rw [← hA₂_eq] at h1
      rwa [real_inner_smul_right, mul_right_comm, inv_mul_cancel₀ hA₂_pos.ne', one_mul] at h1
    have herr_inner : |⟪wstar, δ⁻¹ • a - z₁ T₁⟫_ℝ| < A₁ * δ ^ 2 := by
      have h1 : |⟪wstar, δ⁻¹ • a - z₁ T₁⟫_ℝ| ≤ ‖δ⁻¹ • a - z₁ T₁‖ := by
        simpa only [hwstar, one_mul] using abs_real_inner_le_norm wstar (δ⁻¹ • a - z₁ T₁)
      exact h1.trans_lt hdiff_a
    have hinner_sa : (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ 2 < ⟪wstar, δ⁻¹ • a⟫_ℝ := by
      have hid : δ⁻¹ • a = z₁ T₁ + (δ⁻¹ • a - z₁ T₁) := by abel
      rw [hid, inner_add_right]
      linarith [(abs_lt.mp herr_inner).1]
    have hnorm_sa_le : ‖δ⁻¹ • a‖ ≤ A₂ + A₁ * δ ^ 2 := by
      have h1 : ‖δ⁻¹ • a‖ - A₂ < A₁ * δ ^ 2 := by
        rw [hA₂_eq]
        exact ((le_abs_self _).trans (abs_norm_sub_norm_le (δ⁻¹ • a) (z₁ T₁))).trans_lt hdiff_a
      linarith
    have hnorm_sa_pos : 0 < ‖δ⁻¹ • a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      exact mul_pos (inv_pos.mpr hδ_pos) hdt_pos
    have hw₁_eq : ⟪wstar, w₁⟫_ℝ = ⟪wstar, δ⁻¹ • a⟫_ℝ / ‖δ⁻¹ • a‖ := by
      dsimp [w₁]
      rw [real_inner_smul_right, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      field_simp [hδ_pos.ne', hdt_pos.ne']
    have hden_lt : (1 - γ ^ 2 / 4) * (A₂ + A₁ * δ ^ 2) < (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ 2 := by
      have hx2 : (2 - γ ^ 2 / 4) * (A₁ * δ ^ 2) < (γ ^ 2 * A₂) / 8 := by
        have hpos_x : 0 ≤ A₁ * δ ^ 2 := by positivity
        have h1 : (2 - γ ^ 2 / 4) * (A₁ * δ ^ 2) ≤ 2 * (A₁ * δ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg γ]) hpos_x
        have h2 : 2 * (A₁ * δ ^ 2) < (γ ^ 2 * A₂) / 8 := by linarith only [hδ_align_sq]
        exact h1.trans_lt h2
      linarith only [hx2]
    have hnum_gt : (1 - γ ^ 2 / 4) * ‖δ⁻¹ • a‖ < ⟪wstar, δ⁻¹ • a⟫_ℝ := by
      have hnonneg : 0 ≤ 1 - γ ^ 2 / 4 := by nlinarith only [hγ_pos, hγ_le_quarter]
      calc (1 - γ ^ 2 / 4) * ‖δ⁻¹ • a‖ ≤ (1 - γ ^ 2 / 4) * (A₂ + A₁ * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_sa_le hnonneg
        _ < (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ 2 := hden_lt
        _ < ⟪wstar, δ⁻¹ • a⟫_ℝ := hinner_sa
    rw [hw₁_eq]
    exact (lt_div_iff₀ hnorm_sa_pos).mpr hnum_gt
  have hw₁_in_cone : 1 - γ < ⟪wstar, w₁⟫_ℝ := by
    have h1 : γ ^ 2 / 4 < γ := by nlinarith only [hγ_pos, hγ_le_quarter]
    linarith only [hw₁_align, h1]
  have hw₁_dist : ‖w₁ - wstar‖ < (3 / 4 : ℝ) * γ := by
    have hid := one_sub_inner_unit_eq hw₁_norm hwstar
    rw [real_inner_comm] at hid
    have hsq : ‖w₁ - wstar‖ ^ 2 < ((3 / 4 : ℝ) * γ) ^ 2 := by
      nlinarith only [hid, hw₁_align, hγ_pos]
    have hnn : 0 ≤ (3 / 4 : ℝ) * γ := by positivity
    by_contra hle; push Not at hle
    have hle_sq : ((3 / 4 : ℝ) * γ) ^ 2 ≤ ‖w₁ - wstar‖ ^ 2 := pow_le_pow_left₀ hnn hle 2
    linarith only [hsq, hle_sq]
  let Tbar : ℝ := 4 * Real.log (1 / δtilde δ) / (Δ + 8 * N wstar)
  have hdt_pow_lt : (δtilde δ) ^ p₂ < γ * N wstar / β := by
    have hlt_cone : δ < δ_cone := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hprod_lt : δtilde δ < (γ * N wstar / β) ^ p₂⁻¹ := by
      have h1 : (3 / 2 : ℝ) * A₂ * δ < (3 / 2 : ℝ) * A₂ * δ_cone :=
        mul_lt_mul_of_pos_left hlt_cone (by positivity)
      have h2 : (3 / 2 : ℝ) * A₂ * δ_cone = (γ * N wstar / β) ^ p₂⁻¹ := by
        dsimp [δ_cone]; field_simp [hA₂_pos.ne']
      linarith only [hdt_high, h1, h2]
    have hpow := Real.rpow_lt_rpow hdt_pos.le hprod_lt hp₂_pos
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp₂_pos.ne', Real.rpow_one] at hpow
  have hexp_Tbar_2 : Real.exp (2 * Tbar * N wstar) =
      (δtilde δ) ^ (-(8 * N wstar / (Δ + 8 * N wstar))) := by
    have hlog : Real.log (1 / δtilde δ) = -Real.log (δtilde δ) := by simp
    have hid : 2 * Tbar * N wstar = Real.log (δtilde δ) * (-(8 * N wstar / (Δ + 8 * N wstar))) := by
      dsimp [Tbar]; rw [hlog]; ring
    rw [hid, ← Real.rpow_def_of_pos hdt_pos]
  have hexp_Tbar_4 : Real.exp (4 * Tbar * N wstar) =
      (δtilde δ) ^ (-(16 * N wstar / (Δ + 8 * N wstar))) := by
    have hid : 4 * Tbar * N wstar = ((2 : ℕ) : ℝ) * (2 * Tbar * N wstar) := by norm_num; ring
    rw [hid, Real.exp_nat_mul, hexp_Tbar_2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdt_pos.le]
    congr 1; ring
  have hsmall_u : ‖‖a‖⁻¹ • a - wstar‖ +
      (β / (4 * N wstar)) * ‖a‖ ^ 2 * Real.exp (4 * Tbar * N wstar) < min (1 / 2 : ℝ) γ := by
    have hpow_eq : (δtilde δ) ^ 2 * Real.exp (4 * Tbar * N wstar) = (δtilde δ) ^ p₂ := by
      rw [hexp_Tbar_4, ← Real.rpow_natCast (δtilde δ) 2, ← Real.rpow_add hdt_pos]
      have hden : Δ + 8 * N wstar ≠ 0 := by positivity
      have hexp_eq : ((2 : ℕ) : ℝ) + -(16 * N wstar / (Δ + 8 * N wstar)) = p₂ := by
        dsimp [p₂]; rw [eq_div_iff hden, add_mul, neg_mul, div_mul_cancel₀ _ hden]; ring
      rw [hexp_eq]
    have hterm2 : (β / (4 * N wstar)) * ‖a‖ ^ 2 * Real.exp (4 * Tbar * N wstar) < γ / 4 := by
      change (β / (4 * N wstar)) * (δtilde δ) ^ 2 * Real.exp (4 * Tbar * N wstar) < γ / 4
      rw [mul_assoc, hpow_eq]
      have h1 := mul_lt_mul_of_pos_left hdt_pow_lt (by positivity : 0 < β / (4 * N wstar))
      have hid : (β / (4 * N wstar)) * (γ * N wstar / β) = γ / 4 := by
        field_simp [hβ.ne', show N wstar ≠ 0 from hNpos.ne']
      rwa [hid] at h1
    have hw1_min : γ ≤ min (1 / 2 : ℝ) γ := le_min (by linarith only [hγ_le_quarter]) le_rfl
    change ‖w₁ - wstar‖ + _ < min (1 / 2 : ℝ) γ
    linarith only [hw₁_dist, hterm2, hw1_min]
  have hγ_le_γ₃ : γ ≤ γ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_le_γ₄ : γ ≤ γ₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hb_mem, hstage2⟩ := twoHomog_stage2_alignment hH hℓ x hkkt hNpos hγ_pos hγ_le_γ₃
    hγ_le_γ₄ hκ₁_pos hκ₁_le hβ hN_cone hcone_align hinn_cone hrate hhess hβ_bd hdt_pos hdt_lt1
    hw₁_in_cone hsmall_u
  have hTbar_pos : 0 < Tbar :=
    div_pos (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hdt_pos).mpr hdt_lt1)))
      (by positivity)
  have hshift_w : gfSol H x y ℓ (δ • w₀) (T₁ + Tbar) = gfSol H x y ℓ a Tbar := by
    have hmax0 : gfMaxTime H x y ℓ (δ • w₀) = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x (δ • w₀)
    exact (gfSol_shift hH hℓ x (δ • w₀) hT₁_pos.le hTbar_pos.le
      (hmax0 ▸ WithTop.coe_lt_top _)).2
  refine ⟨hdt_mem, hdt_pos, hb_mem, ?_⟩
  change ‖gfSol H x y ℓ (δ • w₀) (T₁ + Tbar) -
      (b δ * (δtilde δ) ^ (Δ / (Δ + 8 * N wstar))) • wstar‖ ≤
    a₁ * (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar))
  rw [hshift_w]
  calc ‖gfSol H x y ℓ a Tbar - (b δ * (δtilde δ) ^ (Δ / (Δ + 8 * N wstar))) • wstar‖
      ≤ (β / (3 * N wstar) + κ₂ * Real.sqrt (2 * γ₃)) *
          (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar)) := hstage2
    _ ≤ a₁ * (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar)) := by
        have hcoef : β / (3 * N wstar) + κ₂ * Real.sqrt (2 * γ₃) ≤ a₁ := by
          dsimp [a₁]; linarith only
        exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hdt_pos.le _)

end TwoHomogAlign

end Papers.arxiv_2502_15952
