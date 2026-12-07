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

public import Papers.arxiv_2502_15952.DeepHomogCore

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Early-Time Rescaled Closeness and Unit-Direction Calculus (`L ≥ 2`)

Unit-direction derivative identity, orthogonal-projection norm bound, and Stage-1 rescaled
approximation between `gfSol (δ • w₀)` and `ncfSol w₀` up to finite NCF time `T₁` (used in
Lemma `\label{init_align_Lhm}`) from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `norm_sub_inner_smul_unit_le_one`: orthogonal projection bound `‖w - ⟪w, u⟫_ℝ • u‖ ≤ 1` for unit
  vectors `w, u`.
* `hasDerivWithinAt_inner_unit_of_hasDerivWithinAt`: right-derivative formula for
  `τ ↦ ⟪w, ‖s τ‖⁻¹ • s τ⟫_ℝ` along any nonzero differentiable trajectory `s`.
* `deepHomog_stage1_closeness`: Stage-1 finite-time NCF approximation for `w₀ ∈ stableSet w_*`
  without boundedness below (`hbdd`), giving `‖δ⁻¹ • gfSol (δ • w₀) (T₁ / δ ^ (L - 2)) - z₁ T₁‖ <
  A₁ * δ ^ L` and maximal-time survival beyond `T₁ / δ ^ (L - 2)`.

## Source correspondence

* `sample.tex`:
  - First stage of Lem. `\label{init_align_Lhm}` (lines 2081–2133): `deepHomog_stage1_closeness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogEarly

variable {d k n : ℕ}

/-- Orthogonal projection `w - ⟪w, u⟫ u` of a unit vector `w` onto `u^⊥` has norm at most `1`. -/
theorem norm_sub_inner_smul_unit_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) :
    ‖w - ⟪w, u⟫_ℝ • u‖ ≤ 1 := by
  have hsq : ‖w - ⟪w, u⟫_ℝ • u‖ ^ 2 ≤ 1 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hw, hu,
      mul_one, sq_abs]
    nlinarith [sq_nonneg ⟪w, u⟫_ℝ]
  by_contra hgt
  push Not at hgt
  nlinarith [norm_nonneg (w - ⟪w, u⟫_ℝ • u)]

/-- Right-derivative formula for `τ ↦ ⟪w, ‖s τ‖⁻¹ • s τ⟫_ℝ` along any trajectory `s` that is
nonzero on `[a, b)` and has right-derivative `s' t` at `t ∈ [a, b)`. -/
theorem hasDerivWithinAt_inner_unit_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s s' : ℝ → E} {a b t : ℝ} (ht_mem : t ∈ Ico a b)
    (hs_ne : ∀ τ ∈ Ico a b, s τ ≠ 0) (hd : HasDerivWithinAt s (s' t) (Ici t) t) (w : E) :
    HasDerivWithinAt (fun τ ↦ ⟪w, ‖s τ‖⁻¹ • s τ⟫_ℝ)
      (‖s t‖⁻¹ * (⟪w, s' t⟫_ℝ - ⟪w, ‖s t‖⁻¹ • s t⟫_ℝ * ⟪‖s t‖⁻¹ • s t, s' t⟫_ℝ))
      (Ici t) t := by
  have hst_ne : s t ≠ 0 := hs_ne t ht_mem
  have hst_pos : 0 < ‖s t‖ := norm_pos_iff.mpr hst_ne
  have hsq_pos : 0 < ‖s t‖ ^ 2 := norm_sq_pos_of_ne_zero hst_ne
  have hd_sq : HasDerivWithinAt (fun τ ↦ ‖s τ‖ ^ 2) (2 * ⟪s t, s' t⟫_ℝ) (Ici t) t :=
    ODE.hasDerivWithinAt_norm_sq hd
  have hinv_d : HasDerivWithinAt (fun τ ↦ (‖s τ‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (‖s t‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (2 * ⟪s t, s' t⟫_ℝ)) (Ici t) t := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := ‖s t‖ ^ 2) (p := -(1 / 2 : ℝ))
        (Or.inl hsq_pos.ne')).comp_hasDerivWithinAt t hd_sq
  let L_lin : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪w, x⟫_ℝ
      map_add' := fun x y ↦ inner_add_right w x y
      map_smul' := fun c x ↦ by simp [real_inner_smul_right] }
  let hL_map : E →L[ℝ] ℝ :=
    L_lin.mkContinuous ‖w‖ fun x ↦ by
      simpa only [Real.norm_eq_abs, L_lin, LinearMap.coe_mk, AddHom.coe_mk] using
        abs_real_inner_le_norm w x
  have hinner_d : HasDerivWithinAt (fun τ ↦ ⟪w, s τ⟫_ℝ) ⟪w, s' t⟫_ℝ (Ici t) t := by
    simpa only [Function.comp_def, hL_map, L_lin, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using hL_map.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hprod := hinv_d.mul hinner_d
  have hfn_eq : (fun τ ↦ ⟪w, ‖s τ‖⁻¹ • s τ⟫_ℝ) =ᶠ[𝓝[Ici t] t]
      fun τ ↦ (‖s τ‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ⟪w, s τ⟫_ℝ := by
    have hmem : Ico a b ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht_mem.2, fun τ hτ ↦ ⟨ht_mem.1.trans hτ.2, hτ.1⟩⟩
    filter_upwards [hmem] with τ hτ
    rw [real_inner_smul_right, rpow_neg_half_norm_sq (hs_ne τ hτ)]
  have hfn_t : ⟪w, ‖s t‖⁻¹ • s t⟫_ℝ = (‖s t‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ⟪w, s t⟫_ℝ := by
    rw [real_inner_smul_right, rpow_neg_half_norm_sq hst_ne]
  refine (hprod.congr_of_eventuallyEq hfn_eq hfn_t).congr_deriv ?_
  have hpow3 : (‖s t‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖s t‖⁻¹) ^ 3 := by
    rw [rpow_norm_sq_eq hst_ne]
    calc ‖s t‖ ^ (2 * (-(1 / 2 : ℝ) - 1)) = ‖s t‖ ^ (-(3 : ℝ)) := by norm_num
      _ = (‖s t‖ ^ (3 : ℝ))⁻¹ := Real.rpow_neg hst_pos.le 3
      _ = (‖s t‖ ^ (3 : ℕ))⁻¹ := by rw [← Real.rpow_natCast]; norm_num
      _ = (‖s t‖⁻¹) ^ 3 := by rw [inv_pow]
  have hid_w : ⟪w, s t⟫_ℝ = ‖s t‖ * ⟪w, ‖s t‖⁻¹ • s t⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hst_pos.ne', one_mul]
  have hid_s : ⟪s t, s' t⟫_ℝ = ‖s t‖ * ⟪‖s t‖⁻¹ • s t, s' t⟫_ℝ := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hst_pos.ne', one_mul]
  rw [hpow3, rpow_neg_half_norm_sq hst_ne, hid_w, hid_s]
  field_simp [hst_pos.ne']
  ring

/-- Stage 1 of `init_align_Lhm`: for any `2 ≤ L` and `w₀ ∈ stableSet H x y ℓ w_*`, there exist
`T₁ > 0`, `A₁ > 0`, `A₂ = ‖ncfSol w₀ T₁‖ > 0`, and `δbar > 0` such that `ncfSol w₀ T₁` enters the
tight cone `1 - γ^2 / 8 < ⟪w_*, ‖ncfSol w₀ T₁‖⁻¹ • ncfSol w₀ T₁⟫_ℝ` and for every `δ ∈ (0, δbar)`,
`gfSol (δ • w₀)` exists past `T₁ / δ^(L - 2)` and satisfies
`‖δ⁻¹ • gfSol (δ • w₀) (T₁ / δ^(L - 2)) - ncfSol w₀ T₁‖ < A₁ * δ^L`. -/
theorem deepHomog_stage1_closeness
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar w₀ : EuclideanSpace ℝ (Fin k)} (hwstar : ‖wstar‖ = 1)
    (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) {γ : ℝ} (hγ : 0 < γ) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ δbar > (0 : ℝ),
      (T₁ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ ∧
      A₂ = ‖ncfSol H x y ℓ w₀ T₁‖ ∧
      1 - γ ^ 2 / 8 <
        ⟪wstar, ‖ncfSol H x y ℓ w₀ T₁‖⁻¹ • ncfSol H x y ℓ w₀ T₁⟫_ℝ ∧
      ∀ δ ∈ Ioo (0 : ℝ) δbar,
        ((T₁ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ (δ • w₀) ∧
        ‖δ⁻¹ • gfSol H x y ℓ (δ • w₀) (T₁ / δ ^ (L - 2)) - ncfSol H x y ℓ w₀ T₁‖ <
          A₁ * δ ^ L := by
  have hL_pos : 0 < L := by linarith [hH.deg_ge_two]
  have hw₀_ne : w₀ ≠ 0 := by
    rintro rfl
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hw₀.1.symm)
  let φ := ncfSol H x y ℓ w₀
  let Tφ := ncfMaxTime H x y ℓ w₀
  have hne_fil : (ncfApproachFilter Tφ).NeBot := ncfApproachFilter_neBot (ncfMaxTime_pos H x y ℓ w₀)
  let ε₁ : ℝ := min (γ / 4) (1 / 4)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hev_T : ∀ᶠ t : ℝ in ncfApproachFilter Tφ,
      ((0 : ℝ) < t ∧ (t : WithTop ℝ) < Tφ) ∧ dist (‖φ t‖⁻¹ • φ t) wstar < ε₁ :=
    (eventually_Ioo_ncfApproachFilter (ncfMaxTime_pos H x y ℓ w₀)).and
      (Metric.tendsto_nhds.mp hw₀.2 ε₁ hε₁_pos)
  obtain ⟨T₁, ⟨hT₁_pos, hT₁_lt⟩, hT₁_dist⟩ := hev_T.exists
  let A₂ : ℝ := ‖φ T₁‖
  have hφT₁_ne : φ T₁ ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hT₁_pos.le hT₁_lt
  have hA₂_pos : 0 < A₂ := norm_pos_iff.mpr hφT₁_ne
  have hT₁_align : 1 - γ ^ 2 / 8 < ⟪wstar, ‖φ T₁‖⁻¹ • φ T₁⟫_ℝ := by
    have hunit : ‖‖φ T₁‖⁻¹ • φ T₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA₂_pos.le), inv_mul_cancel₀ hA₂_pos.ne']
    have hid := one_sub_inner_unit_eq hunit hwstar
    rw [real_inner_comm] at hid
    rw [dist_eq_norm] at hT₁_dist
    have hsq : ‖‖φ T₁‖⁻¹ • φ T₁ - wstar‖ ^ 2 < (γ / 2) ^ 2 := by
      have h1 : ‖‖φ T₁‖⁻¹ • φ T₁ - wstar‖ < γ / 2 :=
        hT₁_dist.trans_le ((min_le_left _ _).trans (by linarith))
      exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    linarith
  have hφ_loc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hT₁_pos.le hT₁_lt
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.image_of_continuousOn hφ_loc.continuousOn.norm).bddAbove
  let R : ℝ := max Mφ 0 + 1
  have hφ_mem : ∀ τ ∈ Icc 0 T₁, ‖φ τ‖ + 1 ≤ R := fun τ hτ ↦ by
    have := hMφ ⟨τ, hτ, rfl⟩
    dsimp [R]; linarith [le_max_left Mφ 0]
  let K_set : Set (EuclideanSpace ℝ (Fin k)) := closedBall 0 R
  have hK_cpt : IsCompact K_set := isCompact_closedBall 0 R
  obtain ⟨KN, hKN⟩ := ((neuralCorrelation_locallyLipschitz_grad hH x y ℓ).locallyLipschitzOn
    (s := K_set)).exists_lipschitzOnWith_of_compact hK_cpt
  have hM_H_ex : ∀ i : Fin n, ∃ c ≥ (0 : ℝ), ∀ u ∈ K_set, |H (x i) u| ≤ c := fun i ↦ by
    obtain ⟨c, hc⟩ := (hK_cpt.image_of_continuousOn
      ((hH.contDiff_one (x i)).continuous.abs.continuousOn)).bddAbove
    exact ⟨max c 0, le_max_right _ _, fun u hu ↦ (hc ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  have hM_G_ex : ∀ i : Fin n, ∃ c ≥ (0 : ℝ), ∀ u ∈ K_set, ‖∇ (H (x i)) u‖ ≤ c := fun i ↦ by
    obtain ⟨c, hc⟩ := (hK_cpt.image_of_continuousOn
      ((hH.locallyLipschitz_grad (x i)).continuous.norm.continuousOn)).bddAbove
    exact ⟨max c 0, le_max_right _ _, fun u hu ↦ (hc ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  choose cH hcH_nn hcH using hM_H_ex
  choose cG hcG_nn hcG using hM_G_ex
  let M_H : ℝ := ∑ i : Fin n, cH i
  let M_G : ℝ := ∑ i : Fin n, cG i
  have hM_H_nn : 0 ≤ M_H := Finset.sum_nonneg fun i _ ↦ hcH_nn i
  have hM_G_nn : 0 ≤ M_G := Finset.sum_nonneg fun i _ ↦ hcG_nn i
  obtain ⟨K_ℓ, hK_ℓ, hK_ℓ_lip⟩ := hℓ.smooth_lip
  let C_err : ℝ := (n : ℝ) * K_ℓ * M_H * M_G
  have hC_err_nn : 0 ≤ C_err := by positivity
  let K1 : ℝ := (KN : ℝ) + 1
  have hK1_pos : 0 < K1 := by positivity
  let thresh : ℝ := (1 / 2 : ℝ) * K1 / ((C_err + 1) * Real.exp (K1 * T₁))
  have hthresh_pos : 0 < thresh := by positivity
  let δbar : ℝ := min 1 (thresh ^ L⁻¹)
  have hδbar_pos : 0 < δbar := lt_min one_pos (Real.rpow_pos_of_pos hthresh_pos _)
  let A₁ : ℝ := (C_err / K1) * Real.exp (K1 * T₁) + 1
  refine ⟨T₁, hT₁_pos, A₁, by positivity, A₂, hA₂_pos, δbar, hδbar_pos,
    hT₁_lt, rfl, hT₁_align, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδL_lt : δ ^ L < thresh := by
    have h1 : δ < thresh ^ L⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have h2 : δ ^ L < (thresh ^ L⁻¹) ^ L := Real.rpow_lt_rpow hδ_pos.le h1 hL_pos
    rwa [← Real.rpow_mul hthresh_pos.le, inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at h2
  have herr_small : (C_err * δ ^ L / K1) * Real.exp (K1 * T₁) < 1 / 2 := by
    have hC_lt : C_err < C_err + 1 := lt_add_one _
    calc (C_err * δ ^ L / K1) * Real.exp (K1 * T₁)
        ≤ (C_err * thresh / K1) * Real.exp (K1 * T₁) := by gcongr
      _ = (C_err / (C_err + 1)) * (1 / 2 : ℝ) := by dsimp [thresh]; field_simp [hK1_pos.ne']
      _ < 1 * (1 / 2 : ℝ) := by
          refine mul_lt_mul_of_pos_right ?_ (by norm_num)
          rw [div_lt_one (by positivity)]; exact hC_lt
      _ = 1 / 2 := one_mul _
  have hδL2_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ_pos _
  let ψ := gfSol H x y ℓ (δ • w₀)
  let Tψ := gfMaxTime H x y ℓ (δ • w₀)
  let s : ℝ → EuclideanSpace ℝ (Fin k) := fun τ ↦ δ⁻¹ • ψ (τ / δ ^ (L - 2))
  have hs0 : s 0 = w₀ := by dsimp [s, ψ]; rw [zero_div, gfSol_zero, inv_smul_smul₀ hδ_pos.ne']
  have hv_gf := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hres_err : ∀ u ∈ K_set,
      ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • u)) -
        ∇ (neuralCorrelation H x y ℓ) u‖ ≤ C_err * δ ^ L := fun u hu ↦ by
    have hsum_eq : δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • u)) -
        ∇ (neuralCorrelation H x y ℓ) u =
        ∑ i : Fin n, (-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
          deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u := by
      rw [trainingLossGrad_apply, neuralCorrelation_gradient_eq hH x y ℓ u,
        ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← neg_smul, hH.posHomog (x i) hδ_pos u, euler_gradient_smul (hH.posHomog (x i))
        hδ_pos u, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hpow1 : δ ^ (-(L - 1)) * δ ^ (L - 1) = 1 := by
        rw [← Real.rpow_add hδ_pos, neg_add_cancel, Real.rpow_zero]
      calc δ ^ (-(L - 1)) * (-deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u)) * δ ^ (L - 1) -
            (-deriv (fun p ↦ ℓ p (y i)) 0)
          = -(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u)) *
              (δ ^ (-(L - 1)) * δ ^ (L - 1)) + deriv (fun p ↦ ℓ p (y i)) 0 := by ring
        _ = -(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
              deriv (fun p ↦ ℓ p (y i)) 0) := by rw [hpow1]; ring
    rw [hsum_eq]
    have hterm_le : ∀ i : Fin n,
        ‖(-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
          deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖ ≤ K_ℓ * M_H * M_G * δ ^ L := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      have hlip := hK_ℓ_lip i (δ ^ L * H (x i) u) 0
      rw [sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ_pos L)] at hlip
      have hHi : |H (x i) u| ≤ M_H :=
        (hcH i u hu).trans (Finset.single_le_sum (fun j _ ↦ hcH_nn j) (Finset.mem_univ i))
      have hGi : ‖∇ (H (x i)) u‖ ≤ M_G :=
        (hcG i u hu).trans (Finset.single_le_sum (fun j _ ↦ hcG_nn j) (Finset.mem_univ i))
      calc |deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) - deriv (fun p ↦ ℓ p (y i)) 0| *
            ‖∇ (H (x i)) u‖
          ≤ (K_ℓ * (δ ^ L * |H (x i) u|)) * M_G :=
            mul_le_mul hlip hGi (norm_nonneg _) (by positivity)
        _ ≤ (K_ℓ * (δ ^ L * M_H)) * M_G := by gcongr
        _ = K_ℓ * M_H * M_G * δ ^ L := by ring
    calc ‖∑ i : Fin n, (-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
            deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖
        ≤ ∑ i : Fin n, ‖(-(deriv (fun p ↦ ℓ p (y i)) (δ ^ L * H (x i) u) -
            deriv (fun p ↦ ℓ p (y i)) 0)) • ∇ (H (x i)) u‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (K_ℓ * M_H * M_G * δ ^ L) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = C_err * δ ^ L := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_err]; ring
  have hsub_tau : ∀ τ₁ : ℝ, 0 ≤ τ₁ → τ₁ ≤ T₁ →
      ((τ₁ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ →
      ∀ τ ∈ Icc 0 τ₁,
        ‖s τ - φ τ‖ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τ) ∧
          ‖s τ - φ τ‖ < 1 / 2 := by
    intro τ₁ hτ₁_nn hτ₁_le hτ₁_lt
    have hψ_loc := gfSol_isLocalForwardODESol hH hℓ x (δ • w₀)
      (div_nonneg hτ₁_nn hδL2_pos.le) hτ₁_lt
    have hs_cont : ContinuousOn s (Icc 0 τ₁) := by
      have hdiv_maps : MapsTo (fun τ : ℝ ↦ τ / δ ^ (L - 2)) (Icc 0 τ₁)
          (Icc 0 (τ₁ / δ ^ (L - 2))) := fun τ hτ ↦
        ⟨div_nonneg hτ.1 hδL2_pos.le, div_le_div_of_nonneg_right hτ.2 hδL2_pos.le⟩
      exact (hψ_loc.continuousOn.comp
        ((continuous_id.div_const _).continuousOn) hdiv_maps).const_smul δ⁻¹
    have hs_deriv : ∀ τ ∈ Ico 0 τ₁,
        HasDerivWithinAt s (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)))
          (Ici τ) τ := fun τ hτ ↦ by
      have hmaps : MapsTo (fun u : ℝ ↦ u / δ ^ (L - 2)) (Ici τ) (Ici (τ / δ ^ (L - 2))) :=
        fun u hu ↦ div_le_div_of_nonneg_right hu hδL2_pos.le
      have ht_lt : ((τ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right hτ.2.le hδL2_pos.le))
          hτ₁_lt
      have hψd := maximalForwardSol_hasDerivWithinAt hv_gf (δ • w₀)
        (div_nonneg hτ.1 hδL2_pos.le) ht_lt
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ u / δ ^ (L - 2)) (δ ^ (-(L - 2))) (Ici τ) τ := by
        have hid : HasDerivAt (fun u : ℝ ↦ u / δ ^ (L - 2)) (1 / δ ^ (L - 2)) τ :=
          (hasDerivAt_id' τ).div_const (δ ^ (L - 2))
        refine hid.hasDerivWithinAt.congr_deriv ?_
        rw [one_div, ← Real.rpow_neg hδ_pos.le]
      have hcomp := (hψd.scomp τ hlin hmaps).const_smul δ⁻¹
      refine hcomp.congr_deriv ?_
      change δ⁻¹ • δ ^ (-(L - 2)) • (-trainingLossGrad H x y ℓ (ψ (τ / δ ^ (L - 2)))) =
        δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ))
      have hds : δ • s τ = ψ (τ / δ ^ (L - 2)) := by
        dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
      rw [hds, smul_smul]
      congr 1
      calc δ⁻¹ * δ ^ (-(L - 2)) = δ ^ (-1 : ℝ) * δ ^ (-(L - 2)) := by rw [Real.rpow_neg_one]
        _ = δ ^ (-(L - 1)) := by rw [← Real.rpow_add hδ_pos]; congr 1; ring
    have he_cont : ContinuousOn (fun τ ↦ s τ - φ τ) (Icc 0 τ₁) :=
      hs_cont.sub (hφ_loc.continuousOn.mono (Icc_subset_Icc_right hτ₁_le))
    have he_deriv : ∀ τ ∈ Ico 0 τ₁,
        HasDerivWithinAt (fun τ ↦ s τ - φ τ)
          (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)) (Ici τ) τ := fun τ hτ ↦
      (hs_deriv τ hτ).sub (maximalForwardSol_hasDerivWithinAt
        (neuralCorrelation_locallyLipschitz_grad hH x y ℓ) w₀ hτ.1
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hτ.2.le.trans hτ₁_le)) hT₁_lt))
    let S : Set ℝ := {τ ∈ Icc 0 τ₁ | (1 : ℝ) ≤ ‖s τ - φ τ‖}
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨τ', hτ'⟩ := nonempty_iff_ne_empty.mpr hne
      have hS_closed : IsClosed S :=
        he_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let τstar := sInf S
      have hmem : τstar ∈ S := hS_closed.csInf_mem ⟨τ', hτ'⟩ ⟨0, fun _ h ↦ h.1.1⟩
      have hτstar_pos : 0 < τstar := by
        refine lt_of_le_of_ne hmem.1.1 fun h0 ↦ ?_
        have := hmem.2
        dsimp only [φ] at this
        rw [← h0, hs0, ncfSol_zero, sub_self, norm_zero] at this
        linarith
      let V : ℝ → ℝ := fun τ ↦ ‖s τ - φ τ‖ + C_err * δ ^ L / K1
      have hV_cont : ContinuousOn V (Icc 0 τstar) :=
        (he_cont.mono (Icc_subset_Icc_right hmem.1.2)).norm.add continuousOn_const
      let V' : ℝ → ℝ := fun τ ↦ NormedSpace.normTangentPos (s τ - φ τ)
        (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ))
      have hV_d : ∀ τ ∈ Ico 0 τstar, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
        (ODE.hasDerivWithinAt_norm (he_deriv τ ⟨hτ.1, hτ.2.trans_le hmem.1.2⟩)).add_const _
      have hV_le : ∀ τ ∈ Ico 0 τstar, V' τ ≤ -(-K1) * V τ := fun τ hτ ↦ by
        have hlt_r : ‖s τ - φ τ‖ < 1 := by
          by_contra hge
          exact (not_le_of_gt hτ.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hτ.1, hτ.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
        have hτT : τ ∈ Icc 0 T₁ := ⟨hτ.1, hτ.2.le.trans (hmem.1.2.trans hτ₁_le)⟩
        have hφ_in : φ τ ∈ K_set := by rw [mem_closedBall_zero_iff]; linarith [hφ_mem τ hτT]
        have hs_in : s τ ∈ K_set := by
          rw [mem_closedBall_zero_iff]
          calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
            _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
            _ ≤ 1 + ‖φ τ‖ := add_le_add hlt_r.le le_rfl
            _ ≤ R := by linarith [hφ_mem τ hτT]
        have hlip_N : ‖∇ (neuralCorrelation H x y ℓ) (s τ) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ (KN : ℝ) * ‖s τ - φ τ‖ := by
          simpa only [dist_eq_norm] using hKN.dist_le_mul (s τ) hs_in (φ τ) hφ_in
        have herr : ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add (hres_err (s τ) hs_in) hlip_N)
        have hnt := NormedSpace.normTangentPos_le_norm (s τ - φ τ)
          (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
            ∇ (neuralCorrelation H x y ℓ) (φ τ))
        have h_eq : -(-K1) * V τ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := by
          dsimp [V]; rw [neg_neg, mul_add]; field_simp [hK1_pos.ne']
        rw [h_eq]
        have hkn_le : (KN : ℝ) ≤ K1 := by dsimp [K1]; linarith
        calc V' τ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := hnt.trans herr
          _ ≤ C_err * δ ^ L + K1 * ‖s τ - φ τ‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hkn_le (norm_nonneg _))
          _ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := add_comm _ _
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
        ⟨hτstar_pos.le, le_rfl⟩
      have hV0 : V 0 = C_err * δ ^ L / K1 := by
        dsimp [V, φ]; rw [hs0, ncfSol_zero, sub_self, norm_zero, zero_add]
      rw [hV0, sub_zero, neg_mul, neg_neg] at hgron
      have hexp_le : Real.exp (K1 * τstar) ≤ Real.exp (K1 * T₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmem.1.2.trans hτ₁_le) hK1_pos.le)
      have hbd : ‖s τstar - φ τstar‖ < 1 / 2 := by
        calc ‖s τstar - φ τstar‖ ≤ V τstar := le_add_of_nonneg_right (by positivity)
          _ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τstar) := hgron
          _ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * T₁) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ < 1 / 2 := herr_small
      linarith [hmem.2]
    have hlt_all : ∀ τ ∈ Icc 0 τ₁, ‖s τ - φ τ‖ < 1 := fun τ hτ ↦ by
      by_contra hge
      have hmem : τ ∈ S := ⟨hτ, not_lt.mp hge⟩
      rw [hS_empty] at hmem
      exact hmem
    let V : ℝ → ℝ := fun τ ↦ ‖s τ - φ τ‖ + C_err * δ ^ L / K1
    have hV_cont : ContinuousOn V (Icc 0 τ₁) := he_cont.norm.add continuousOn_const
    let V' : ℝ → ℝ := fun τ ↦ NormedSpace.normTangentPos (s τ - φ τ)
      (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
        ∇ (neuralCorrelation H x y ℓ) (φ τ))
    have hV_d : ∀ τ ∈ Ico 0 τ₁, HasDerivWithinAt V (V' τ) (Ici τ) τ := fun τ hτ ↦
      (ODE.hasDerivWithinAt_norm (he_deriv τ hτ)).add_const _
    have hV_le : ∀ τ ∈ Ico 0 τ₁, V' τ ≤ -(-K1) * V τ := fun τ hτ ↦ by
      have hlt_r := hlt_all τ (Ico_subset_Icc_self hτ)
      have hτT : τ ∈ Icc 0 T₁ := ⟨hτ.1, hτ.2.le.trans hτ₁_le⟩
      have hφ_in : φ τ ∈ K_set := by rw [mem_closedBall_zero_iff]; linarith [hφ_mem τ hτT]
      have hs_in : s τ ∈ K_set := by
        rw [mem_closedBall_zero_iff]
        calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
          _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
          _ ≤ 1 + ‖φ τ‖ := add_le_add hlt_r.le le_rfl
          _ ≤ R := by linarith [hφ_mem τ hτT]
      have hlip_N : ‖∇ (neuralCorrelation H x y ℓ) (s τ) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ (KN : ℝ) * ‖s τ - φ τ‖ := by
        simpa only [dist_eq_norm] using hKN.dist_le_mul (s τ) hs_in (φ τ) hφ_in
      have herr : ‖δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ)‖ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (hres_err (s τ) hs_in) hlip_N)
      have hnt := NormedSpace.normTangentPos_le_norm (s τ - φ τ)
        (δ ^ (-(L - 1)) • (-trainingLossGrad H x y ℓ (δ • s τ)) -
          ∇ (neuralCorrelation H x y ℓ) (φ τ))
      have h_eq : -(-K1) * V τ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := by
        dsimp [V]; rw [neg_neg, mul_add]; field_simp [hK1_pos.ne']
      rw [h_eq]
      have hkn_le : (KN : ℝ) ≤ K1 := by dsimp [K1]; linarith
      calc V' τ ≤ C_err * δ ^ L + (KN : ℝ) * ‖s τ - φ τ‖ := hnt.trans herr
        _ ≤ C_err * δ ^ L + K1 * ‖s τ - φ τ‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hkn_le (norm_nonneg _))
        _ = K1 * ‖s τ - φ τ‖ + C_err * δ ^ L := add_comm _ _
    intro τ hτ
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le hτ
    have hV0 : V 0 = C_err * δ ^ L / K1 := by
      dsimp [V, φ]; rw [hs0, ncfSol_zero, sub_self, norm_zero, zero_add]
    rw [hV0, sub_zero, neg_mul, neg_neg] at hgron
    have h1 : ‖s τ - φ τ‖ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * τ) :=
      (le_add_of_nonneg_right (by positivity)).trans hgron
    have hexp_le : Real.exp (K1 * τ) ≤ Real.exp (K1 * T₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.trans hτ₁_le) hK1_pos.le)
    have hlt_small : (C_err * δ ^ L / K1) * Real.exp (K1 * τ) < 1 / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt herr_small
    refine ⟨h1, h1.trans_lt hlt_small⟩
  have hTdiv_lt : ((T₁ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ := by
    by_contra hle
    cases hTψ : Tψ with
    | top => exact hle (hTψ ▸ WithTop.coe_lt_top _)
    | coe Tm =>
      rw [hTψ, WithTop.coe_lt_coe, not_lt] at hle
      obtain ⟨hTm_pos, _, _, hblow⟩ := maximalForwardSol_isIco hv_gf (δ • w₀) hTψ
      have hnot : ∀ t ∈ Ioo 0 Tm, ‖ψ t‖ ≤ R * δ := fun t ht ↦ by
        let τ := t * δ ^ (L - 2)
        have hτ_nn : 0 ≤ τ := mul_nonneg ht.1.le hδL2_pos.le
        have hτ_le : τ ≤ T₁ := by
          calc τ = t * δ ^ (L - 2) := rfl
            _ ≤ (T₁ / δ ^ (L - 2)) * δ ^ (L - 2) :=
                mul_le_mul_of_nonneg_right (ht.2.le.trans hle) hδL2_pos.le
            _ = T₁ := div_mul_cancel₀ T₁ hδL2_pos.ne'
        have hτ_div : τ / δ ^ (L - 2) = t := mul_div_cancel_right₀ t hδL2_pos.ne'
        have hτ_lt : ((τ / δ ^ (L - 2) : ℝ) : WithTop ℝ) < Tψ := by
          rw [hτ_div, hTψ, WithTop.coe_lt_coe]; exact ht.2
        have hdiff := (hsub_tau τ hτ_nn hτ_le hτ_lt τ ⟨hτ_nn, le_rfl⟩).2
        have hs_le_R : ‖s τ‖ ≤ R := by
          calc ‖s τ‖ = ‖(s τ - φ τ) + φ τ‖ := by rw [sub_add_cancel]
            _ ≤ ‖s τ - φ τ‖ + ‖φ τ‖ := norm_add_le _ _
            _ ≤ 1 / 2 + ‖φ τ‖ := add_le_add hdiff.le le_rfl
            _ ≤ 1 + ‖φ τ‖ := by linarith
            _ ≤ R := by linarith [hφ_mem τ ⟨hτ_nn, hτ_le⟩]
        have hψ_eq : ψ t = δ • s τ := by
          dsimp [s]; rw [hτ_div, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        rw [hψ_eq, norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hs_le_R hδ_pos.le
      have hmem : ∀ᶠ t in 𝓝[<] Tm, ‖ψ t‖ ≤ R * δ :=
        mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
      obtain ⟨t, ht1, ht2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop (R * δ)))).exists
      have ht1' :
          ‖maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • w₀) t‖ ≤ R * δ := ht1
      exact absurd ht2 ht1'.not_gt
  have hmain := (hsub_tau T₁ hT₁_pos.le le_rfl hTdiv_lt T₁ ⟨hT₁_pos.le, le_rfl⟩).1
  refine ⟨hTdiv_lt, ?_⟩
  calc ‖s T₁ - φ T₁‖ ≤ (C_err * δ ^ L / K1) * Real.exp (K1 * T₁) := hmain
    _ = ((C_err / K1) * Real.exp (K1 * T₁)) * δ ^ L := by ring
    _ < A₁ * δ ^ L := mul_lt_mul_of_pos_right (by dsimp [A₁]; linarith)
        (Real.rpow_pos_of_pos hδ_pos L)

end DeepHomogEarly

end Papers.arxiv_2502_15952
