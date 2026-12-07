/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20330.SpectralPreliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Spectral Fourier Density `F_\lambda` and Non-Compact-Support Lemma 2.1

This module establishes the full non-compact-support Pólya–Szegő symmetrization theorem
(Lemma 2.1) for all `1 \le p \le \infty` and constructs the Dirichlet spectral
Fourier density `F_\lambda(\xi) = \sum_{\lambda_k < \lambda} |\hat{\phi}_k(\xi)|^2`
(`dirichletSpectralFourierDensity`) together with all its pointwise, gradient, Lipschitz,
Riemann–Lebesgue, Sobolev, and Plancherel Riesz-mean identities from Section 2 of Zaihui Gan,
Renjin Jiang, and Fanghua Lin (`arXiv:2507.20330v2`).

## Main declarations

* `Papers.«arxiv-2507.20330».schwarzSymmetrization_memLp_and_grad_eLpNorm_le_of_tendsto_zero`:
  full `1 \le p \le \infty` Pólya–Szegő gradient inequality and `W^{1,p}` membership for
  nonnegative `C^1` functions decaying at infinity (without compact support).
* `Papers.«arxiv-2507.20330».dirichletSpectralFourierDensity`: the spectral Fourier sum
  `F_\lambda(\xi)` associated to an ordered Dirichlet eigenbasis.
* `Papers.«arxiv-2507.20330».dirichletSpectralFourierDensity_le`: pointwise bound
  (`BLYK_2025_.tex` lines 430 & 686).
* `Papers.«arxiv-2507.20330».dirichletSpectralFourierDensity_lipschitzWith` and
  `Papers.«arxiv-2507.20330».norm_gradient_dirichletSpectralFourierDensity_le`: Eq. (2.5).
* `Papers.«arxiv-2507.20330».integral_sub_norm_sq_mul_dirichletSpectralFourierDensity`: Eq. (2.7)
  (Plancherel Riesz-mean representation).
* `Papers.«arxiv-2507.20330».dirichletSpectralFourierDensity_symmetrization_memLp_and_grad_le` and
  `Papers.«arxiv-2507.20330».exists_dirichletSpectralFourierDensity_lemma_2_1`: full Lemma 2.1
  for `F_\lambda` and `F_\lambda^*` across all `1 \le p \le \infty`.

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Lemma 2.1 (lines 465–515): `dirichletSpectralFourierDensity`,
  `schwarzSymmetrization_memLp_and_grad_eLpNorm_le_of_tendsto_zero`,
  `dirichletSpectralFourierDensity_symmetrization_memLp_and_grad_le`,
  `exists_dirichletSpectralFourierDensity_lemma_2_1`.
* Eq. (2.5) (lines 452–454 & 682–686):
  `dirichletSpectralFourierDensity_le`, `dirichletSpectralFourierDensity_lipschitzWith`,
  `norm_gradient_dirichletSpectralFourierDensity_le`.
* Eq. (2.7) (lines 674–679):
  `integral_sub_norm_sq_mul_dirichletSpectralFourierDensity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Gradient InnerProductSpace NNReal Real Topology

attribute [local instance 101] secondCountableTopologyEither_of_left

/-! ### Part 1: Non-Compact-Support Lemma 2.1 (`1 \le p \le \infty`) -/

private lemma eLpNorm_eq_eLpNorm_ennreal_ofReal {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_meas : AEStronglyMeasurable g volume) (p : ℝ≥0∞) :
    eLpNorm g p volume = eLpNorm (fun x ↦ ENNReal.ofReal (g x)) p volume := by
  have hg_enn : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal (g x)) volume :=
    hg_meas.aemeasurable.ennreal_ofReal.aestronglyMeasurable
  have hen : ∀ x, ‖g x‖ₑ = ‖ENNReal.ofReal (g x)‖ₑ := fun x ↦ by
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg_meas, eLpNorm_exponent_zero hg_enn]
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hg_meas, eLpNorm_exponent_top hg_enn,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    simp_rw [hen]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_enn]
    simp_rw [hen]

private lemma lipschitzWith_max_sub_zero {n : ℕ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_lip : LipschitzWith K F) (ε : ℝ) :
    LipschitzWith K (fun x ↦ max (F x - ε) 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : dist (max (F x - ε) 0) (max (F y - ε) 0) ≤ dist (F x) (F y) := by
    simp only [Real.dist_eq]
    rcases le_total (F x - ε) 0 with hx | hx <;> rcases le_total (F y - ε) 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm]
      exact (by linarith : F y - ε ≤ F y - F x).trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      exact (by linarith : F x - ε ≤ F x - F y).trans (le_abs_self _)
    · rw [max_eq_left hx, max_eq_left hy, sub_sub_sub_cancel_right]
  exact h1.trans (hF_lip.dist_le_mul x y)

private lemma hasCompactSupport_max_sub_of_tendsto_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_tend : Tendsto F (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun x ↦ max (F x - ε) 0) := by
  have hmem : F ⁻¹' Iio ε ∈ cocompact (EuclideanSpace ℝ (Fin n)) :=
    hF_tend (Iio_mem_nhds hε)
  rw [mem_cocompact] at hmem
  obtain ⟨S, hS_cpt, hS_sub⟩ := hmem
  refine HasCompactSupport.of_support_subset_isCompact hS_cpt fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hxS
  have hlt : F x < ε := hS_sub hxS
  exact hx (max_eq_right (sub_nonpos.mpr hlt.le))

private lemma exists_upper_bound_of_tendsto_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F)
    (hF_tend : Tendsto F (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, F x ≤ M := by
  have hmem : F ⁻¹' Iio (1 : ℝ) ∈ cocompact (EuclideanSpace ℝ (Fin n)) :=
    hF_tend (Iio_mem_nhds one_pos)
  rw [mem_cocompact] at hmem
  obtain ⟨S, hS_cpt, hS_sub⟩ := hmem
  obtain ⟨M₀, hM₀⟩ := hS_cpt.exists_bound_of_continuousOn hF_cont.continuousOn
  refine ⟨max M₀ 1, ( zero_le_one.trans (le_max_right M₀ 1) ), fun x ↦ ?_⟩
  by_cases hxS : x ∈ S
  · exact (le_abs_self (F x)).trans ((hM₀ x hxS).trans (le_max_left M₀ 1))
  · exact (hS_sub hxS).le.trans (le_max_right M₀ 1)

private lemma ennreal_ofReal_max_sub_zero (a ε : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal (max (a - ε) 0) = ENNReal.ofReal a - ENNReal.ofReal ε := by
  rcases le_or_gt ε a with hle | hgt
  · rw [max_eq_left (sub_nonneg.mpr hle), ENNReal.ofReal_sub a hε]
  · rw [max_eq_right (sub_nonpos.mpr hgt.le), ENNReal.ofReal_zero]
    exact (tsub_eq_zero_iff_le.mpr (ENNReal.ofReal_le_ofReal hgt.le)).symm

/-- **Full Non-Compact-Support Lemma 2.1 (`BLYK_2025_.tex`)**: if `F \ge 0` on
`\mathbb{R}^n` is `C^1`, `K`-Lipschitz, and tends to `0` at infinity (`cocompact`), then for every
`1 \le p \le \infty`, `F \in L^p` and `\nabla F \in L^p` imply `F^* \in L^p`, `\nabla F^* \in L^p`,
and `\|\nabla F^*\|_{L^p(\mathbb{R}^n)} \le \|\nabla F\|_{L^p(\mathbb{R}^n)}`. -/
theorem schwarzSymmetrization_memLp_and_grad_eLpNorm_le_of_tendsto_zero {n : ℕ}
    {K : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hF_cd : ContDiff ℝ 1 F) (hF_lip : LipschitzWith K F)
    (hF_tend : Tendsto F (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hF_lp : MemLp F p volume) (hgrad_lp : MemLp (∇ F) p volume) :
    let Fstar := fun z ↦
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) z).toReal
    MemLp Fstar p volume ∧
      MemLp (∇ Fstar) p volume ∧
      eLpNorm (∇ Fstar) p volume ≤ eLpNorm (∇ F) p volume := by
  intro Fstar
  obtain ⟨M, hM_nn, hF_le⟩ := exists_upper_bound_of_tendsto_zero hF_lip.continuous hF_tend
  have hFstar_lip : LipschitzWith K Fstar := schwarzSymmetrization_lipschitzWith hF_lip
  have hFstar_nn : ∀ z, 0 ≤ Fstar z := fun _ ↦ ENNReal.toReal_nonneg
  have hrearr_le : ∀ z, TauCeti.schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (F y)) z ≤ ENNReal.ofReal M := fun z ↦ by
    rw [TauCeti.schwarzRearrangement_def]
    refine iSup₂_le fun t ht ↦ ?_
    have hne : {y : EuclideanSpace ℝ (Fin n) | t < ENNReal.ofReal (F y)}.Nonempty :=
      nonempty_of_measure_ne_zero (zero_le.trans_lt ht).ne'
    obtain ⟨y, hy⟩ := hne
    exact hy.le.trans (ENNReal.ofReal_le_ofReal (hF_le y))
  have hofReal_Fstar : ∀ z, ENNReal.ofReal (Fstar z) =
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F y)) z := fun z ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrearr_le z))
  have hFstar_lp : MemLp Fstar p volume := by
    rw [memLp_iff,
      eLpNorm_eq_eLpNorm_ennreal_ofReal hFstar_nn hFstar_lip.continuous.aestronglyMeasurable p]
    simp_rw [hofReal_Fstar]
    rw [TauCeti.eLpNorm_schwarzRearrangement volume
      hF_lip.continuous.measurable.aemeasurable.ennreal_ofReal p,
      ← eLpNorm_eq_eLpNorm_ennreal_ofReal hF_nn hF_lip.continuous.aestronglyMeasurable p]
    exact hF_lp.eLpNorm_lt_top
  have hFstar_grad_meas : Measurable (∇ Fstar) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ Fstar)
  have hgrad_le : eLpNorm (∇ Fstar) p volume ≤ eLpNorm (∇ F) p volume := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · set C_nn : ℝ≥0 := (eLpNorm (∇ F) ∞ volume).toNNReal
      have hC_coe : (C_nn : ℝ≥0∞) = eLpNorm (∇ F) ∞ volume :=
        ENNReal.coe_toNNReal hgrad_lp.eLpNorm_lt_top.ne
      have hgradF_cont : Continuous (∇ F) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hF_cd.continuous_fderiv (by simp))
      have hgradF_le : ∀ x, ‖fderiv ℝ F x‖₊ ≤ C_nn := by
        intro x
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hnorm_eq : ‖fderiv ℝ F x‖ = ‖∇ F x‖ := by
          rw [gradient, LinearIsometryEquiv.norm_map]
        rw [hnorm_eq]
        by_contra! hgt
        let U : Set (EuclideanSpace ℝ (Fin n)) := {y | (C_nn : ℝ) < ‖∇ F y‖}
        have hU_open : IsOpen U := isOpen_lt continuous_const hgradF_cont.norm
        have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hgt⟩
        have hae := MeasureTheory.eNorm_ae_le_eLpNormEssSup (∇ F) volume
        rw [← eLpNorm_exponent_top hgrad_lp.aestronglyMeasurable, ← hC_coe] at hae
        have hU_zero : volume U = 0 := by
          refine measure_mono_null (fun y (hy : (C_nn : ℝ) < ‖∇ F y‖) ↦ ?_) hae
          intro hle
          have hreal : ‖∇ F y‖ ≤ (C_nn : ℝ) := by
            have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
            simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using this
          linarith
        exact hU_pos.ne' hU_zero
      have hF_lip_C : LipschitzWith C_nn F :=
        lipschitzWith_of_nnNorm_fderiv_le (hF_cd.differentiable (by simp)) hgradF_le
      have hFstar_lip_C : LipschitzWith C_nn Fstar := schwarzSymmetrization_lipschitzWith hF_lip_C
      rw [← hC_coe, eLpNorm_exponent_top hFstar_grad_meas.aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
      rw [eNorm_le_coe]
      change ‖∇ Fstar x‖ ≤ (C_nn : ℝ)
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact norm_fderiv_le_of_lipschitz ℝ hFstar_lip_C
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      set q : ℝ := p.toReal
      have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hptop
      let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
      let F_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦ max (F x - ε m) 0
      let Fstar_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m z ↦
        (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_seq m y)) z).toReal
      have hFstar_seq_eq : ∀ m z, Fstar_seq m z = max (Fstar z - ε m) 0 := fun m z ↦ by
        have hε_nn : 0 ≤ ε m := by dsimp [ε]; positivity
        have hsub : (fun y ↦ ENNReal.ofReal (F_seq m y)) =
            fun y ↦ ENNReal.ofReal (F y) - ENNReal.ofReal (ε m) :=
          funext fun y ↦ ennreal_ofReal_max_sub_zero (F y) (ε m) hε_nn
        dsimp only [Fstar_seq]
        rw [hsub, schwarzRearrangement_sub_const _ ENNReal.ofReal_ne_top]
        dsimp only
        rw [← hofReal_Fstar z,
          ← ennreal_ofReal_max_sub_zero (Fstar z) (ε m) hε_nn,
          ENNReal.toReal_ofReal (le_max_right _ _)]
      have hm_le : ∀ m : ℕ, eLpNorm (∇ (Fstar_seq m)) p volume ≤ eLpNorm (∇ F) p volume := by
        intro m
        have hε_pos : 0 < ε m := by dsimp [ε]; positivity
        have h1 := schwarzSymmetrization_grad_eLpNorm_le_of_one_le hp1 hptop
          (fun _ ↦ le_max_right _ _) (lipschitzWith_max_sub_zero hF_lip (ε m))
          (hasCompactSupport_max_sub_of_tendsto_zero hF_tend hε_pos)
        refine h1.trans ?_
        have hmeas_seq : AEStronglyMeasurable (∇ (F_seq m)) volume :=
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
            (measurable_fderiv ℝ (F_seq m))).aestronglyMeasurable
        refine eLpNorm_mono hmeas_seq fun x ↦ ?_
        rw [gradient_max_sub_eq_ite hF_lip.continuous (ε m) x]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      have hlint_m : ∀ m : ℕ,
          (∫⁻ x, ‖∇ (Fstar_seq m) x‖ₑ ^ q) ≤ (eLpNorm (∇ F) p volume) ^ q := by
        intro m
        have hm_meas : AEStronglyMeasurable (∇ (Fstar_seq m)) volume :=
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
            (measurable_fderiv ℝ (Fstar_seq m))).aestronglyMeasurable
        have h := ENNReal.rpow_le_rpow (hm_le m) hq_pos.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm_meas,
          ← ENNReal.rpow_mul] at h
        change (∫⁻ x, ‖∇ (Fstar_seq m) x‖ₑ ^ q) ^ (1 / q * q) ≤ _ at h
        rwa [one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h
      have hpoint_sup : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖∇ Fstar x‖ₑ ^ q = ⨆ m : ℕ, ‖∇ (Fstar_seq m) x‖ₑ ^ q := by
        intro x
        have hrew : ∀ m : ℕ, ∇ (Fstar_seq m) x = if ε m < Fstar x then ∇ Fstar x else 0 := by
          intro m
          rw [show Fstar_seq m = fun z ↦ max (Fstar z - ε m) 0 from funext (hFstar_seq_eq m)]
          exact gradient_max_sub_eq_ite hFstar_lip.continuous (ε m) x
        rcases eq_or_lt_of_le (hFstar_nn x) with hx0 | hx_pos
        · have hmin : IsLocalMin Fstar x :=
            Filter.Eventually.of_forall fun y ↦ hx0.symm.trans_le (hFstar_nn y)
          have hg0 : ∇ Fstar x = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
          have hm0 : ∀ m : ℕ, ‖∇ (Fstar_seq m) x‖ₑ ^ q = 0 := fun m ↦ by
            have hnot : ¬ ε m < Fstar x := by
              rw [← hx0]; exact not_lt.mpr (by dsimp [ε]; positivity)
            rw [hrew m]
            simp [hnot, ENNReal.zero_rpow_of_pos hq_pos]
          simp_rw [hm0, hg0, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos, iSup_const]
        · refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
          · obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hx_pos
            have hm₀' : ε m₀ < Fstar x := hm₀
            refine le_iSup_of_le m₀ ?_
            rw [hrew m₀]
            split_ifs
            exact le_rfl
          · rw [hrew m]
            split_ifs
            · exact le_rfl
            · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]; exact bot_le
      have hmono_m : Monotone (fun (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) ↦
          ‖∇ (Fstar_seq m) x‖ₑ ^ q) := by
        intro m₁ m₂ hm₁₂ x
        dsimp only
        have hrew : ∀ m : ℕ, ∇ (Fstar_seq m) x = if ε m < Fstar x then ∇ Fstar x else 0 := by
          intro m
          rw [show Fstar_seq m = fun z ↦ max (Fstar z - ε m) 0 from funext (hFstar_seq_eq m)]
          exact gradient_max_sub_eq_ite hFstar_lip.continuous (ε m) x
        rw [hrew m₁, hrew m₂]
        have hε_anti : ε m₂ ≤ ε m₁ := by
          dsimp [ε]
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hm₁₂ 1)
        by_cases h1 : ε m₁ < Fstar x
        · have h2 : ε m₂ < Fstar x := hε_anti.trans_lt h1
          simp [h1, h2]
        · simp [h1, ENNReal.zero_rpow_of_pos hq_pos]
      have hmeas_m : ∀ m : ℕ, Measurable (fun x ↦ ‖∇ (Fstar_seq m) x‖ₑ ^ q) := fun m ↦
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
          (measurable_fderiv ℝ (Fstar_seq m))).eNorm).pow_const q
      have hlint_le : (∫⁻ x, ‖∇ Fstar x‖ₑ ^ q) ≤ (eLpNorm (∇ F) p volume) ^ q := by
        simp_rw [hpoint_sup]
        rw [lintegral_iSup hmeas_m hmono_m]
        exact iSup_le hlint_m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hFstar_grad_meas.aestronglyMeasurable]
      have hpow := ENNReal.rpow_le_rpow hlint_le (by positivity : 0 ≤ 1 / q)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
  exact ⟨hFstar_lp, memLp_iff.mpr (hgrad_le.trans_lt hgrad_lp.eLpNorm_lt_top), hgrad_le⟩

/-! ### Part 2: Spectral Fourier Density `F_\lambda` and Full Lemma 2.1 -/

/-- The **Dirichlet spectral Fourier density** (`BLYK_2025_.tex` line 466)
`F_\lambda(\xi) = \sum_{j : \lambda_{j+1}(\Omega) < \lambda} |\hat{\phi}_j(\xi)|^2`
associated to an ordered family `\phi : \mathbb{N} \to W^{1,2}_0(\Omega)`. -/
@[expose, nolint defsWithUnderscore]
def dirichletSpectralFourierDensity {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → TauCeti.W1p0 volume Ω 2) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' j : ℕ,
    if TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) < lam then
      ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2
    else 0

theorem dirichletSpectralFourierDensity_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → TauCeti.W1p0 volume Ω 2) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dirichletSpectralFourierDensity Ω φ lam ξ =
      ∑' j : ℕ,
        if TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) < lam then
          ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2
        else 0 := rfl

theorem dirichletSpectralFourierDensity_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → TauCeti.W1p0 volume Ω 2) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dirichletSpectralFourierDensity Ω φ lam ξ := by
  rw [dirichletSpectralFourierDensity_def]
  refine tsum_nonneg fun j ↦ ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Finiteness of `{j : \mathbb{N} \mid \lambda_{j+1}(\Omega) < \lambda}` on bounded nonempty open
domains (`n \ge 1`). -/
theorem finite_setOf_dirichletVariationalEigenvalue_succ_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (lam : ℝ) :
    {j : ℕ | TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) < lam}.Finite := by
  have : NeZero n := ⟨by omega⟩
  have htend : Tendsto (fun j : ℕ ↦ TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1))
      atTop atTop :=
    (TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne).comp (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend lam).exists_forall_of_atTop
  exact (Set.finite_Iio M).subset fun j hj ↦ by
    by_contra hge
    exact (not_le_of_gt hj) (hM j (not_lt.mp hge))

theorem dirichletSpectralFourierDensity_eq_sum {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (φ : ℕ → TauCeti.W1p0 volume Ω 2) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dirichletSpectralFourierDensity Ω φ lam ξ =
      ∑ j ∈ (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset,
        ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 := by
  let S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset
  rw [dirichletSpectralFourierDensity_def, tsum_eq_sum (s := S) fun j hj ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
    simp [hj]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
  simp [hj]

theorem dirichletRieszMean_eq_sum {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (lam : ℝ) :
    dirichletRieszMean Ω lam =
      ∑ j ∈ (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset,
        (lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1)) := by
  let S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset
  let S_succ : Finset ℕ := S.map ⟨Nat.succ, Nat.succ_injective⟩
  rw [dirichletRieszMean_def, tsum_eq_sum (s := S_succ) fun k hk ↦ by
    split_ifs with h
    · exfalso
      refine hk (Finset.mem_map.mpr ⟨k - 1, ?_, Nat.sub_add_cancel h.1⟩)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.sub_add_cancel h.1]
      exact h.2
    · rfl]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
  simp [hj]

private lemma w1p0ExtendByZero_ae_eq_indicator {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : TauCeti.W1p0 volume Ω 2) :
    w1p0ExtendByZero Ω u =ᵐ[volume] fun x ↦
      (((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) x : ℝ) :
        ℂ) := by
  have hval : ⇑(TauCeti.extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))
  filter_upwards [hval] with x hx
  rw [w1p0ExtendByZero_apply, TauCeti.W1p0.value_extendByZeroL (Omega' := ⊤) le_top u]
  exact congrArg Complex.ofReal hx

private lemma sum_norm_setIntegral_complex_sq_le_of_hilbertBasis {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (S : Finset ℕ) {c s : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_cont : Continuous c) (hs_cont : Continuous s) :
    ∑ j ∈ S, ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (((c x : ℂ) + (s x : ℂ) * Complex.I) *
          ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (c x ^ 2 + s x ^ 2) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ_bd.measure_lt_top⟩
  obtain ⟨Mc, hMc⟩ :=
    hΩ_bd.isCompact_closure.exists_bound_of_continuousOn hc_cont.continuousOn
  obtain ⟨Ms, hMs⟩ :=
    hΩ_bd.isCompact_closure.exists_bound_of_continuousOn hs_cont.continuousOn
  have hc_lp : MemLp c 2 μΩ :=
    (memLp_top_of_bound hc_cont.aestronglyMeasurable Mc
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        hMc x (subset_closure hx))).mono_exponent le_top
  have hs_lp : MemLp s 2 μΩ :=
    (memLp_top_of_bound hs_cont.aestronglyMeasurable Ms
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        hMs x (subset_closure hx))).mono_exponent le_top
  let C_lp : Lp ℝ 2 μΩ := hc_lp.toLp c
  let S_lp : Lp ℝ 2 μΩ := hs_lp.toLp s
  have hterm_eq (j : ℕ) :
      ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (((c x : ℂ) + (s x : ℂ) * Complex.I) *
            ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 =
        ⟪basis j, C_lp⟫_ℝ ^ 2 + ⟪basis j, S_lp⟫_ℝ ^ 2 := by
    have hb_lp : MemLp (basis j : EuclideanSpace ℝ (Fin n) → ℝ) 2 μΩ := Lp.memLp (basis j)
    have hcb_int : Integrable (fun x ↦ c x * (basis j : _ → ℝ) x) μΩ := hc_lp.integrable_mul hb_lp
    have hsb_int : Integrable (fun x ↦ s x * (basis j : _ → ℝ) x) μΩ := hs_lp.integrable_mul hb_lp
    have h1 : Integrable (fun x ↦ ((c x * (basis j : _ → ℝ) x : ℝ) : ℂ)) μΩ := hcb_int.ofReal
    have h2 : Integrable (fun x ↦ ((s x * (basis j : _ → ℝ) x : ℝ) : ℂ) * Complex.I) μΩ :=
      hsb_int.ofReal.mul_const Complex.I
    have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (((c x : ℂ) + (s x : ℂ) * Complex.I) * ((basis j : _ → ℝ) x : ℂ))) =
        fun x ↦ ((c x * (basis j : _ → ℝ) x : ℝ) : ℂ) +
          ((s x * (basis j : _ → ℝ) x : ℝ) : ℂ) * Complex.I := by
      ext x; push_cast; ring
    have hc_inn : ⟪basis j, C_lp⟫_ℝ = ∫ x, c x * (basis j : _ → ℝ) x ∂μΩ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hc_lp.coeFn_toLp] with x hx
      simp [C_lp, hx]
    have hs_inn : ⟪basis j, S_lp⟫_ℝ = ∫ x, s x * (basis j : _ → ℝ) x ∂μΩ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hs_lp.coeFn_toLp] with x hx
      simp [S_lp, hx]
    have hof1 : (∫ a, ((c a * (basis j : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, c a * (basis j : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ c a * (basis j : _ → ℝ) a)
    have hof2 : (∫ a, ((s a * (basis j : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, s a * (basis j : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ s a * (basis j : _ → ℝ) a)
    change ‖∫ x, (((c x : ℂ) + (s x : ℂ) * Complex.I) * ((basis j : _ → ℝ) x : ℂ)) ∂μΩ‖ ^ 2 = _
    rw [hrew, integral_add h1 h2, integral_mul_const, hof1, hof2,
      ← hc_inn, ← hs_inn, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    ring
  simp_rw [hterm_eq]
  rw [Finset.sum_add_distrib]
  have hb1 : ∑ j ∈ S, ⟪basis j, C_lp⟫_ℝ ^ 2 ≤ ‖C_lp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      basis.orthonormal.sum_inner_products_le (x := C_lp) (s := S)
  have hb2 : ∑ j ∈ S, ⟪basis j, S_lp⟫_ℝ ^ 2 ≤ ‖S_lp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      basis.orthonormal.sum_inner_products_le (x := S_lp) (s := S)
  have hC_sq : ‖C_lp‖ ^ 2 = ∫ x, c x ^ 2 ∂μΩ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc_lp.coeFn_toLp] with x hx
    simp [C_lp, hx, sq]
  have hS_sq : ‖S_lp‖ ^ 2 = ∫ x, s x ^ 2 ∂μΩ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs_lp.coeFn_toLp] with x hx
    simp [S_lp, hx, sq]
  refine (add_le_add hb1 hb2).trans_eq ?_
  rw [hC_sq, hS_sq, ← integral_add hc_lp.integrable_sq hs_lp.integrable_sq]

private lemma unitaryFourier_w1p0ExtendByZero_eq_setIntegral {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : TauCeti.W1p0 volume Ω 2}
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_val : TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) = g)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n (w1p0ExtendByZero Ω u) ξ =
      (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
            ((g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
  rw [unitaryFourier_apply]
  congr 1
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [w1p0ExtendByZero_ae_eq_indicator Ω u] with x hx
  rw [hx, hu_val]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hxΩ]

/-- **Pointwise bound (`BLYK_2025_.tex` lines 430 & 686)**:
`F_\lambda(\xi) \le (2\pi)^{-n} |\Omega|` for every `\xi \in \mathbb{R}^n`. -/
theorem dirichletSpectralFourierDensity_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {φ : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j)
    (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dirichletSpectralFourierDensity Ω φ lam ξ ≤
      (2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam ξ]
  set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset
  have hterm (j : ℕ) :
      ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 =
        (2 * Real.pi) ^ (-(n : ℝ)) *
          ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (((Real.cos ⟪x, ξ⟫_ℝ : ℂ) + ((-Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 := by
    rw [unitaryFourier_w1p0ExtendByZero_eq_setIntegral (hval j) ξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2, ← Real.rpow_mul (by positivity),
      show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
    congr 1
    refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
      (setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_)
    have hexp : Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
        (Real.cos ⟪x, ξ⟫_ℝ : ℂ) + ((-Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      have harg : -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_neg]
    rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪x, ξ⟫_ℝ) :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  have hs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ -Real.sin ⟪x, ξ⟫_ℝ) :=
    (Real.continuous_sin.comp (continuous_id.inner continuous_const)).neg
  refine (sum_norm_setIntegral_complex_sq_le_of_hilbertBasis hΩ_bd basis S hc_cont hs_cont).trans_eq
    ?_
  have hcs1 : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.cos ⟪x, ξ⟫_ℝ ^ 2 + (-Real.sin ⟪x, ξ⟫_ℝ) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext x; rw [neg_sq]; exact Real.cos_sq_add_sin_sq ⟪x, ξ⟫_ℝ
  rw [hcs1, setIntegral_const, smul_eq_mul, mul_one]

/-- **Eq. (2.5) (`BLYK_2025_.tex` lines 452–454 & 682–683)**: `F_\lambda` is Lipschitz
on `\mathbb{R}^n` with constant `2 (2\pi)^{-n} |\Omega|^{1/2} I(\Omega)^{1/2}`. -/
theorem dirichletSpectralFourierDensity_lipschitzWith {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {φ : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j)
    (lam : ℝ) :
    LipschitzWith
      ⟨2 * (2 * Real.pi) ^ (-(n : ℝ)) *
          Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
          Real.sqrt (momentOfInertia Ω), by positivity⟩
      (dirichletSpectralFourierDensity Ω φ lam) := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne'
    hΩ_bd.measure_lt_top.ne
  set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset
  refine LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_
  change dist (dirichletSpectralFourierDensity Ω φ lam ξ)
      (dirichletSpectralFourierDensity Ω φ lam η) ≤
    (2 * (2 * Real.pi) ^ (-(n : ℝ)) *
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
      Real.sqrt (momentOfInertia Ω)) * dist ξ η
  rw [Real.dist_eq]
  rcases eq_or_ne ξ η with rfl | hξη
  · simp
  have hd_pos : 0 < dist ξ η := dist_pos.mpr hξη
  suffices hforall_a : ∀ a : EuclideanSpace ℝ (Fin n),
      |dirichletSpectralFourierDensity Ω φ lam ξ - dirichletSpectralFourierDensity Ω φ lam η| ≤
        2 * (2 * Real.pi) ^ (-(n : ℝ)) * Real.sqrt V *
          Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η by
    set C_pos : ℝ := 2 * (2 * Real.pi) ^ (-(n : ℝ)) * Real.sqrt V * dist ξ η
    have hC_pos : 0 < C_pos := by dsimp [C_pos]; positivity
    have hle_inf :
        (|dirichletSpectralFourierDensity Ω φ lam ξ -
            dirichletSpectralFourierDensity Ω φ lam η| / C_pos) ^ 2 ≤ momentOfInertia Ω := by
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨a, rfl⟩
      have ha_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have ha_le :
          |dirichletSpectralFourierDensity Ω φ lam ξ -
              dirichletSpectralFourierDensity Ω φ lam η| / C_pos ≤
            Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) := by
        rw [div_le_iff₀ hC_pos]
        have h := hforall_a a
        dsimp [C_pos]
        linarith
      exact (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hC_pos.le) ha_le 2).trans_eq
        (Real.sq_sqrt ha_nn)
    have hsqrt_le :
        |dirichletSpectralFourierDensity Ω φ lam ξ -
            dirichletSpectralFourierDensity Ω φ lam η| / C_pos ≤
          Real.sqrt (momentOfInertia Ω) :=
      (Real.sqrt_sq (div_nonneg (abs_nonneg _) hC_pos.le)).symm.trans_le
        (Real.sqrt_le_sqrt hle_inf)
    rw [div_le_iff₀ hC_pos] at hsqrt_le
    dsimp [C_pos] at hsqrt_le
    linarith
  intro a
  rw [dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam ξ,
    dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam η, ← Finset.sum_sub_distrib]
  let g_shift : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun j ζ ↦
    Complex.exp (Complex.I * (⟪a, ζ⟫_ℝ : ℂ)) * unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ζ
  have hg_norm (j : ℕ) (ζ : EuclideanSpace ℝ (Fin n)) :
      ‖g_shift j ζ‖ = ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ζ‖ := by
    dsimp only [g_shift]
    rw [norm_mul, show Complex.I * (⟪a, ζ⟫_ℝ : ℂ) = (⟪a, ζ⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum_le :
      |∑ j ∈ S, (‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 -
          ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) η‖ ^ 2)| ≤
        ∑ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) * ‖g_shift j ξ - g_shift j η‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← hg_norm j ξ, ← hg_norm j η, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have hcs_fin :
      (∑ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) * ‖g_shift j ξ - g_shift j η‖) ^ 2 ≤
        (∑ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) ^ 2) *
          (∑ j ∈ S, ‖g_shift j ξ - g_shift j η‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have hfac1 : ∑ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) ^ 2 ≤
      4 * (2 * Real.pi) ^ (-(n : ℝ)) * V := by
    have hpt : ∀ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) ^ 2 ≤
        2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 +
          2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) η‖ ^ 2 := fun j _ ↦ by
      rw [hg_norm j ξ, hg_norm j η]
      nlinarith [sq_nonneg (‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ -
        ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) η‖)]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam ξ,
      ← dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam η]
    have hbξ := dirichletSpectralFourierDensity_le hn hΩ_bd hΩ_ne hval lam ξ
    have hbη := dirichletSpectralFourierDensity_le hn hΩ_bd hΩ_ne hval lam η
    linarith
  have hfac2 : ∑ j ∈ S, ‖g_shift j ξ - g_shift j η‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(n : ℝ)) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η ^ 2 := by
    let c_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      Real.cos ⟪x - a, ξ⟫_ℝ - Real.cos ⟪x - a, η⟫_ℝ
    let s_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      -Real.sin ⟪x - a, ξ⟫_ℝ + Real.sin ⟪x - a, η⟫_ℝ
    have hdiff_eq (j : ℕ) :
        ‖g_shift j ξ - g_shift j η‖ ^ 2 =
          (2 * Real.pi) ^ (-(n : ℝ)) *
            ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              (((c_fn x : ℂ) + (s_fn x : ℂ) * Complex.I) *
                ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 := by
      have hg_int (ζ : EuclideanSpace ℝ (Fin n)) :
          g_shift j ζ = (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) *
                ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
        dsimp only [g_shift]
        rw [unitaryFourier_w1p0ExtendByZero_eq_setIntegral (hval j) ζ, ← mul_assoc,
          mul_comm (Complex.exp _) _, mul_assoc, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        rw [inner_sub_left]
        push_cast
        ring
      have hint_ζ (ζ : EuclideanSpace ℝ (Fin n)) : IntegrableOn
          (fun x ↦ Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) *
            ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          ⟨by simpa using hΩ_bd.measure_lt_top⟩
        have hb1 : Integrable (basis j : EuclideanSpace ℝ (Fin n) → ℝ)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          (Lp.memLp (basis j)).integrable one_le_two
        refine hb1.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · have hexp_c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
              Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp
                ((continuous_id.sub continuous_const).inner continuous_const)))
          exact hexp_c.aestronglyMeasurable.mul hb1.ofReal.aestronglyMeasurable
        · rw [norm_mul, show -Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ) =
              ((-⟪x - a, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      rw [hg_int ξ, hg_int η, ← mul_sub, ← integral_sub (hint_ζ ξ) (hint_ζ η),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
        ← Real.rpow_mul (by positivity),
        show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
      congr 1
      refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_)
      have hexp (ζ : EuclideanSpace ℝ (Fin n)) :
          Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) =
            (Real.cos ⟪x - a, ζ⟫_ℝ : ℂ) - (Real.sin ⟪x - a, ζ⟫_ℝ : ℂ) * Complex.I := by
        rw [show -Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ) = ((-⟪x - a, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      dsimp only [c_fn, s_fn]
      rw [hexp ξ, hexp η]
      push_cast
      ring
    simp_rw [hdiff_eq, ← Finset.mul_sum]
    have hc_cont : Continuous c_fn :=
      (Real.continuous_cos.comp ((continuous_id.sub continuous_const).inner continuous_const)).sub
        (Real.continuous_cos.comp ((continuous_id.sub continuous_const).inner continuous_const))
    have hs_cont : Continuous s_fn :=
      (Real.continuous_sin.comp
        ((continuous_id.sub continuous_const).inner continuous_const)).neg.add
        (Real.continuous_sin.comp ((continuous_id.sub continuous_const).inner continuous_const))
    have hbessel := sum_norm_setIntegral_complex_sq_le_of_hilbertBasis hΩ_bd basis S hc_cont hs_cont
    have htrig_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (c_fn x ^ 2 + s_fn x ^ 2) ≤
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η ^ 2 := by
      rw [← integral_mul_const]
      have hint_cs : IntegrableOn (fun x ↦ c_fn x ^ 2 + s_fn x ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        (((hc_cont.pow 2).add (hs_cont.pow 2)).continuousOn.integrableOn_compact
          hΩ_bd.isCompact_closure).mono_set subset_closure
      have hint_rhs : IntegrableOn (fun x ↦ ‖x - a‖ ^ 2 * dist ξ η ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        ((((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
          hΩ_bd.isCompact_closure).mono_set subset_closure).mul_const _
      refine setIntegral_mono_on hint_cs hint_rhs Ω.isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [c_fn, s_fn]
      set u : ℝ := ⟪x - a, ξ⟫_ℝ
      set v : ℝ := ⟪x - a, η⟫_ℝ
      have htrig_id : (Real.cos u - Real.cos v) ^ 2 + (-Real.sin u + Real.sin v) ^ 2 =
          4 * Real.sin ((u - v) / 2) ^ 2 := by
        have h1 : (Real.cos u - Real.cos v) ^ 2 + (-Real.sin u + Real.sin v) ^ 2 =
            (Real.cos u ^ 2 + Real.sin u ^ 2) + (Real.cos v ^ 2 + Real.sin v ^ 2) -
              2 * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) := by ring
        have hc2 : Real.cos (u - v) = 1 - 2 * Real.sin ((u - v) / 2) ^ 2 := by
          have h2 : u - v = 2 * ((u - v) / 2) := by ring
          conv_lhs => rw [h2, Real.cos_two_mul', Real.cos_sq']
          ring
        rw [h1, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub, hc2]
        ring
      have hsin_le : 4 * Real.sin ((u - v) / 2) ^ 2 ≤ (u - v) ^ 2 := by
        have habs : |Real.sin ((u - v) / 2)| ≤ |(u - v) / 2| := Real.abs_sin_le_abs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, sq_abs] at hsq
        linarith
      have hcs_inn : (u - v) ^ 2 ≤ ‖x - a‖ ^ 2 * dist ξ η ^ 2 := by
        dsimp only [u, v]
        rw [← inner_sub_right, dist_eq_norm, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x - a) (ξ - η)) 2
      exact (htrig_id ▸ hsin_le).trans hcs_inn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbessel.trans htrig_le) (Real.rpow_nonneg (by positivity) _)
  have hprod_sq :
      (∑ j ∈ S, (‖g_shift j ξ‖ + ‖g_shift j η‖) * ‖g_shift j ξ - g_shift j η‖) ^ 2 ≤
        (2 * (2 * Real.pi) ^ (-(n : ℝ)) * Real.sqrt V *
          Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η) ^ 2 := by
    refine hcs_fin.trans ((mul_le_mul hfac1 hfac2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq ?_)
    have ha_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hV_pos.le, Real.sq_sqrt ha_nn]
    ring
  refine hsum_le.trans ?_
  exact ((Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt hprod_sq)).trans_eq (Real.sqrt_sq (by positivity))

/-- **Eq. (2.5) pointwise gradient form (`BLYK_2025_.tex` lines 452–454)**:
`\|\nabla F_\lambda(\xi)\| \le 2 (2\pi)^{-n} |\Omega|^{1/2} I(\Omega)^{1/2}` everywhere on
`\mathbb{R}^n`. -/
theorem norm_gradient_dirichletSpectralFourierDensity_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {φ : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j)
    (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (dirichletSpectralFourierDensity Ω φ lam) ξ‖ ≤
      2 * (2 * Real.pi) ^ (-(n : ℝ)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (momentOfInertia Ω) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ
    (dirichletSpectralFourierDensity_lipschitzWith hn hΩ_bd hΩ_ne hval lam)

/-- **Eq. (2.7) (`BLYK_2025_.tex` lines 674–679)**: integrability of `F_\lambda` and
`\|\xi\|^2 F_\lambda(\xi)`, together with the Plancherel Riesz-mean representation
`\int_{\mathbb{R}^n} (\lambda - \|\xi\|^2) F_\lambda(\xi)\,d\xi =
\sum_{\lambda_k < \lambda} (\lambda - \lambda_k)`. -/
theorem integral_sub_norm_sq_mul_dirichletSpectralFourierDensity {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {φ : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j)
    (heig : ∀ (j : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.dirichletBilin (φ j) v =
        TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) *
          TauCeti.PDE.dirichletL2Inner (φ j) v)
    (lam : ℝ) :
    Integrable (dirichletSpectralFourierDensity Ω φ lam) volume ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖ξ‖ ^ 2 * dirichletSpectralFourierDensity Ω φ lam ξ) volume ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n),
          (lam - ‖ξ‖ ^ 2) * dirichletSpectralFourierDensity Ω φ lam ξ =
        dirichletRieszMean Ω lam := by
  set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne lam).toFinset
  have hsum_fn : dirichletSpectralFourierDensity Ω φ lam =
      fun ξ ↦ ∑ j ∈ S, ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 :=
    funext (dirichletSpectralFourierDensity_eq_sum hn hΩ_bd hΩ_ne φ lam)
  have hj_int (j : ℕ) :
      Integrable (fun ξ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2) volume :=
    (memLp_unitaryFourier_two (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd (φ j))
      (memLp_w1p0ExtendByZero_two Ω (φ j))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    |>.congr (Filter.Eventually.of_forall fun ξ ↦ by simp)
  have hj_sq_int (j : ℕ) :
      Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2) volume :=
    integrable_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 hΩ_bd (φ j)
  have hF_int : Integrable (dirichletSpectralFourierDensity Ω φ lam) volume := by
    rw [hsum_fn]; exact integrable_finsetSum S fun j _ ↦ hj_int j
  have hF_sq_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * dirichletSpectralFourierDensity Ω φ lam ξ)
      volume := by
    have hmul : (fun ξ ↦ ‖ξ‖ ^ 2 * dirichletSpectralFourierDensity Ω φ lam ξ) =
        fun ξ ↦ ∑ j ∈ S, ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 := by
      ext ξ; rw [hsum_fn, Finset.mul_sum]
    rw [hmul]; exact integrable_finsetSum S fun j _ ↦ hj_sq_int j
  refine ⟨hF_int, hF_sq_int, ?_⟩
  have hrew : (fun ξ ↦ (lam - ‖ξ‖ ^ 2) * dirichletSpectralFourierDensity Ω φ lam ξ) =
      fun ξ ↦ ∑ j ∈ S, (lam * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 -
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2) := by
    ext ξ; rw [hsum_fn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, integral_finsetSum S
      (f := fun j ξ ↦ lam * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 -
        ‖ξ‖ ^ 2 * ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2)
      (fun j _ ↦ ((hj_int j).const_mul lam).sub (hj_sq_int j)),
    dirichletRieszMean_eq_sum hn hΩ_bd hΩ_ne lam]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_sub ((hj_int j).const_mul lam) (hj_sq_int j), integral_const_mul,
    unitaryFourier_plancherel (integrable_w1p0ExtendByZero_of_isBounded hΩ_bd (φ j))
      (memLp_w1p0ExtendByZero_two Ω (φ j)),
    integral_norm_w1p0ExtendByZero_sq Ω (φ j),
    integral_norm_sq_mul_norm_unitaryFourier_sq_of_w1p0 hΩ_bd (φ j),
    ← TauCeti.PDE.dirichletEnergy_eq_setIntegral]
  have hL2_one : TauCeti.PDE.dirichletL2NormSq (φ j) = 1 := by
    rw [TauCeti.PDE.dirichletL2NormSq_def, hval j, basis.orthonormal.1 j, one_pow]
  have hEn_eq : TauCeti.PDE.dirichletEnergy (φ j) =
      TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) := by
    have hself := heig j (φ j)
    rw [TauCeti.PDE.dirichletBilin_self, TauCeti.PDE.dirichletL2Inner_self, hL2_one, mul_one]
      at hself
    exact hself
  rw [hL2_one, hEn_eq, mul_one]

private lemma contDiff_and_integrable_grad_norm_unitaryFourier_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ContDiff ℝ 1 (fun ξ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2) ∧
      Tendsto (fun ξ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) ∧
      Integrable (∇ (fun ξ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω u) ξ‖ ^ 2)) volume := by
  let f := w1p0ExtendByZero Ω u
  have hf_int : Integrable f volume := integrable_w1p0ExtendByZero_of_isBounded hΩ_bd u
  have hf_lp2 : MemLp f 2 volume := memLp_w1p0ExtendByZero_two Ω u
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hΩ_bd
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hae0 := TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u
  have hpow_int : ∀ k : ℕ, Integrable (fun v ↦ ‖v‖ ^ k * ‖f v‖) volume := by
    intro k
    refine (hf_int.norm.const_mul (R ^ k)).mono'
      (((continuous_norm.pow k).aestronglyMeasurable).mul hf_int.norm.aestronglyMeasurable) ?_
    filter_upwards [hae0] with v hv
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hvΩ : v ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg v) ((hR₀ v hvΩ).trans (le_max_left R₀ 1)) k) (norm_nonneg _)
    · have hfv0 : f v = 0 := by simp [f, w1p0ExtendByZero_apply, hv hvΩ]
      simp [hfv0]
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f) := Real.contDiff_fourier fun k _ ↦ hpow_int k
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun η ↦ ‖𝓕 f η‖ ^ 2
  have hH_eq : H = fun η ↦ (Complex.reCLM (𝓕 f η)) ^ 2 + (Complex.imCLM (𝓕 f η)) ^ 2 := by
    ext η; dsimp [H]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := by
    rw [hH_eq]
    exact ((Complex.reCLM.contDiff.comp hF_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp hF_cd).pow 2)
  let scaleL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hfn_eq : (fun ξ ↦ ‖unitaryFourier n f ξ‖ ^ 2) =
      fun ξ ↦ (2 * Real.pi) ^ (-(n : ℝ)) * H (scaleL ξ) := by
    ext ξ
    rw [unitaryFourier_eq_fourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2, ← Real.rpow_mul (by positivity),
      show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
    rfl
  have hcd1 : ContDiff ℝ 1 (fun ξ ↦ ‖unitaryFourier n f ξ‖ ^ 2) := by
    rw [hfn_eq]
    exact (contDiff_const.mul (hH_cd.comp scaleL.contDiff)).of_le (by simp)
  have htend0 : Tendsto (fun ξ ↦ ‖unitaryFourier n f ξ‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    have hrl : Tendsto (𝓕 f) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
      simpa only [← Real.fourier_eq] using tendsto_integral_exp_inner_smul_cocompact f
    have hsc : Tendsto (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ)
        (cocompact (EuclideanSpace ℝ (Fin n))) (cocompact (EuclideanSpace ℝ (Fin n))) :=
      (Homeomorph.smulOfNeZero (2 * Real.pi : ℝ)⁻¹
        (by positivity)).toCocompactMap.cocompact_tendsto'
    have hH_tend : Tendsto (fun ξ ↦ H (scaleL ξ)) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
      simpa [H, scaleL] using ((hrl.comp hsc).norm.pow 2)
    rw [hfn_eq]
    simpa using hH_tend.const_mul ((2 * Real.pi) ^ (-(n : ℝ)))
  -- Integrability of `∇ H` via `L^2 * L^2 ⊆ L^1` on each coordinate derivative.
  have hvf_int : Integrable (fun v ↦ ‖v‖ * ‖f v‖) volume := by simpa using hpow_int 1
  let f_coord : Fin n → EuclideanSpace ℝ (Fin n) → ℂ := fun i v ↦
    -(2 * Real.pi * Complex.I) * (v i : ℂ) * f v
  have hf_coord_int (i : Fin n) : Integrable (f_coord i) volume := by
    refine (hf_int.norm.const_mul (2 * Real.pi * R)).mono' ?_ ?_
    · have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          -(2 * Real.pi * Complex.I) * (v i : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous)
      exact hc.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
    · filter_upwards [hae0] with v hv
      dsimp only [f_coord]
      rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
      by_cases hvΩ : v ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · have hvi : ‖v i‖ ≤ R := (PiLp.norm_apply_le v i).trans
          ((hR₀ v hvΩ).trans (le_max_left R₀ 1))
        calc 2 * Real.pi * ‖v i‖ * ‖f v‖ ≤ 2 * Real.pi * R * ‖f v‖ := by gcongr
          _ = 2 * Real.pi * R * ‖f v‖ := rfl
      · have hfv0 : f v = 0 := by simp [f, w1p0ExtendByZero_apply, hv hvΩ]
        simp [hfv0]
  have hf_coord_lp2 (i : Fin n) : MemLp (f_coord i) 2 volume := by
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
        -(2 * Real.pi * Complex.I) * (v i : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous)
    refine MemLp.of_le_mul hf_lp2 (hc.aestronglyMeasurable.mul hf_lp2.aestronglyMeasurable)
      (c := 2 * Real.pi * R) ?_
    filter_upwards [hae0] with v hv
    dsimp only [f_coord]
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
    by_cases hvΩ : v ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hvi : ‖v i‖ ≤ R := (PiLp.norm_apply_le v i).trans
        ((hR₀ v hvΩ).trans (le_max_left R₀ 1))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvi (by positivity))
        (norm_nonneg _)
    · have hfv0 : f v = 0 := by simp [f, w1p0ExtendByZero_apply, hv hvΩ]
      simp [hfv0]
  have hfd_apply (i : Fin n) (η : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (𝓕 f) η (EuclideanSpace.single i (1 : ℝ)) = 𝓕 (f_coord i) η := by
    have hsmul_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) f) volume :=
      (hvf_int.const_mul (2 * Real.pi * ‖innerSL (E := EuclideanSpace ℝ (Fin n)) ℝ‖)).mono'
        hf_int.aestronglyMeasurable.fourierSMulRight
        (Filter.Eventually.of_forall fun v ↦
          (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) f v).trans_eq (by ring))
    rw [Real.fderiv_fourier hf_int hvf_int, Real.fourier_continuousLinearMap_apply hsmul_int]
    refine congrArg (fun g : EuclideanSpace ℝ (Fin n) → ℂ ↦ 𝓕 g η) (funext fun v ↦ ?_)
    have hv_in : (innerSL ℝ v) (EuclideanSpace.single i (1 : ℝ)) = v i := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
    simp only [VectorFourier.fourierSMulRight_apply, hv_in, Complex.real_smul, f_coord]
    ring
  have hgradH_int : Integrable (∇ H) volume := by
    have hH_meas : AEStronglyMeasurable (∇ H) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hH_cd.continuous_fderiv (by simp))).aestronglyMeasurable
    have hdom_int : Integrable (fun η ↦ ∑ i : Fin n, 2 * ‖𝓕 f η‖ * ‖𝓕 (f_coord i) η‖) volume := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have h1 : MemLp (fun η ↦ 2 * ‖𝓕 f η‖) 2 volume :=
        ((hf_int.memLp_fourier_two hf_lp2).norm).const_mul 2
      have h2 : MemLp (fun η ↦ ‖𝓕 (f_coord i) η‖) 2 volume :=
        ((hf_coord_int i).memLp_fourier_two (hf_coord_lp2 i)).norm
      exact (h1.integrable_mul h2).congr (Filter.Eventually.of_forall fun η ↦ by dsimp)
    refine hdom_int.mono' hH_meas (Filter.Eventually.of_forall fun η ↦ ?_)
    have hH_fd : HasFDerivAt H
        ((2 : ℝ) • ((innerSL ℝ (𝓕 f η)).comp (fderiv ℝ (𝓕 f) η))) η := by
      have hg_fd : HasFDerivAt (𝓕 f) (fderiv ℝ (𝓕 f) η) η :=
        (hF_cd.differentiable (by simp) η).hasFDerivAt
      refine hg_fd.norm_sq.congr_fderiv ?_
      ext w; simp [two_smul]
    have hnorm_sum : ‖∇ H η‖ ≤
        ∑ i : Fin n, |fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ))| := by
      let g_vec := (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun i : Fin n ↦ fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ)))
      have heq_fd : fderiv ℝ H η = innerSL ℝ g_vec := by
        ext y
        have hy : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [EuclideanSpace.single, Pi.single_apply]
        conv_lhs => rw [hy]
        rw [map_sum, innerSL_apply_apply, PiLp.inner_apply]
        simp only [map_smul, smul_eq_mul, g_vec]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      have hsq_le : ‖∇ H η‖ ^ 2 ≤
          (∑ i : Fin n, |fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ))|) ^ 2 := by
        have h1 : ∑ i : Fin n, ‖g_vec i‖ ^ 2 =
            ∑ i : Fin n, |fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ))| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [g_vec, Real.norm_eq_abs]
        conv_lhs =>
          rw [gradient, LinearIsometryEquiv.norm_map, heq_fd, innerSL_apply_norm,
            EuclideanSpace.norm_sq_eq, h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg
          (s := Finset.univ)
          (f := fun i : Fin n ↦ |fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ))|)
          fun _ _ ↦ abs_nonneg _
      have hsum_nn : 0 ≤ ∑ i : Fin n, |fderiv ℝ H η (EuclideanSpace.single i (1 : ℝ))| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hsum_nn))
    refine hnorm_sum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hH_fd.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, abs_mul, abs_of_pos two_pos, hfd_apply i η]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two).trans_eq (by ring)
  have hgrad_int : Integrable (∇ (fun ξ ↦ ‖unitaryFourier n f ξ‖ ^ 2)) volume := by
    have hmeas : AEStronglyMeasurable (∇ (fun ξ ↦ ‖unitaryFourier n f ξ‖ ^ 2)) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hcd1.continuous_fderiv (by simp))).aestronglyMeasurable
    have hcomp_int : Integrable (fun ξ ↦ ‖∇ H (scaleL ξ)‖) volume :=
      hgradH_int.norm.comp_smul (R := (2 * Real.pi : ℝ)⁻¹) (by positivity)
    refine (hcomp_int.const_mul ((2 * Real.pi) ^ (-(n : ℝ)) * ‖scaleL‖)).mono' hmeas
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [gradient, LinearIsometryEquiv.norm_map, hfn_eq]
    have hH_diff : DifferentiableAt ℝ H (scaleL ξ) := hH_cd.differentiable (by simp) (scaleL ξ)
    have hcomp_fd : HasFDerivAt (fun ζ ↦ (2 * Real.pi) ^ (-(n : ℝ)) * H (scaleL ζ))
        ((2 * Real.pi) ^ (-(n : ℝ)) • ((fderiv ℝ H (scaleL ξ)).comp scaleL)) ξ :=
      (hH_diff.hasFDerivAt.comp ξ scaleL.hasFDerivAt).const_mul ((2 * Real.pi : ℝ) ^ (-(n : ℝ)))
    rw [hcomp_fd.fderiv, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hop := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ H (scaleL ξ)) scaleL
    have heq_n : ‖fderiv ℝ H (scaleL ξ)‖ = ‖∇ H (scaleL ξ)‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [heq_n] at hop
    calc (2 * Real.pi) ^ (-(n : ℝ)) * ‖(fderiv ℝ H (scaleL ξ)).comp scaleL‖
        ≤ (2 * Real.pi) ^ (-(n : ℝ)) * (‖∇ H (scaleL ξ)‖ * ‖scaleL‖) :=
          mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg (by positivity) _)
      _ = (2 * Real.pi) ^ (-(n : ℝ)) * ‖scaleL‖ * ‖∇ H (scaleL ξ)‖ := by ring
  exact ⟨hcd1, htend0, hgrad_int⟩

private lemma memLp_of_integrable_and_norm_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] {g : EuclideanSpace ℝ (Fin n) → E} (M : ℝ)
    (_hM : 0 ≤ M) (hg_int : Integrable g volume) (hg_le : ∀ x, ‖g x‖ ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    MemLp g p volume := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact memLp_top_of_bound hg_int.aestronglyMeasurable M (ae_of_all _ hg_le)
  rcases eq_or_lt_of_le hp1 with rfl | hgt1
  · exact memLp_one_iff_integrable.mpr hg_int
  have hp0 : p ≠ 0 := (zero_lt_one.trans hgt1).ne'
  set q : ℝ := p.toReal
  have hq_gt1 : 1 < q := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hptop hgt1
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hrpow_int : Integrable (fun x ↦ ‖g x‖ ^ q) volume := by
    refine (hg_int.norm.const_mul (M ^ (q - 1))).mono'
      (hg_int.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    rcases eq_or_lt_of_le (norm_nonneg (g x)) with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow hq_pos.ne', mul_zero]
    · have hexp : q = (q - 1) + 1 := by ring
      conv_lhs => rw [hexp, Real.rpow_add hx_pos, Real.rpow_one]
      have hq1_nn : 0 ≤ q - 1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx_pos.le (hg_le x) hq1_nn) hx_pos.le
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_int.aestronglyMeasurable]
  have hlint : (∫⁻ x, ‖g x‖ₑ ^ q) = ENNReal.ofReal (∫ x, ‖g x‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hrpow_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le])
  rw [hlint]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- **Lemma 2.1 (`BLYK_2025_.tex` lines 465–515)** for the spectral Fourier
density `F_\lambda` of an ordered Dirichlet eigenbasis on a bounded nonempty open domain
`\Omega \subseteq \mathbb{R}^n` (`n \ge 2`): for every `1 \le p \le \infty`, both `F_\lambda` and
`F_\lambda^*` belong to `W^{1,p}(\mathbb{R}^n)` (`MemLp · p` and `MemLp (∇ ·) p`), and
`\|\nabla F_\lambda^*\|_{L^p(\mathbb{R}^n)} \le \|\nabla F_\lambda\|_{L^p(\mathbb{R}^n)}`. -/
theorem dirichletSpectralFourierDensity_symmetrization_memLp_and_grad_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {φ : ℕ → TauCeti.W1p0 volume Ω 2}
    (hval : ∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j)
    (heig : ∀ (j : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.dirichletBilin (φ j) v =
        TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) *
          TauCeti.PDE.dirichletL2Inner (φ j) v)
    (lam : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    let F_lam := dirichletSpectralFourierDensity Ω φ lam
    let F_star := fun z ↦
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_lam y)) z).toReal
    MemLp F_lam p volume ∧
      MemLp (∇ F_lam) p volume ∧
      MemLp F_star p volume ∧
      MemLp (∇ F_star) p volume ∧
      eLpNorm (∇ F_star) p volume ≤ eLpNorm (∇ F_lam) p volume := by
  intro F_lam F_star
  have hn1 : 1 ≤ n := by omega
  set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn1 hΩ_bd hΩ_ne lam).toFinset
  have hsum_fn : F_lam =
      fun ξ ↦ ∑ j ∈ S, ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ξ‖ ^ 2 :=
    funext (dirichletSpectralFourierDensity_eq_sum hn1 hΩ_bd hΩ_ne φ lam)
  have hterm_reg := fun j : ℕ ↦ contDiff_and_integrable_grad_norm_unitaryFourier_sq hΩ_bd (φ j)
  have hF_cd : ContDiff ℝ 1 F_lam := by
    rw [hsum_fn]
    exact ContDiff.sum fun j _ ↦ (hterm_reg j).1
  have hF_tend : Tendsto F_lam (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    rw [hsum_fn]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum S fun j _ ↦ (hterm_reg j).2.1
  have hF_lip := dirichletSpectralFourierDensity_lipschitzWith hn1 hΩ_bd hΩ_ne hval lam
  obtain ⟨hF_int, _, _⟩ :=
    integral_sub_norm_sq_mul_dirichletSpectralFourierDensity hn1 hΩ_bd hΩ_ne hval heig lam
  have hgrad_int : Integrable (∇ F_lam) volume := by
    have hgrad_sum : ∇ F_lam =
        fun ξ ↦ ∑ j ∈ S, ∇ (fun ζ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ζ‖ ^ 2) ξ := by
      ext ξ : 1
      have hfd : HasFDerivAt F_lam
          (∑ j ∈ S, fderiv ℝ (fun ζ ↦ ‖unitaryFourier n (w1p0ExtendByZero Ω (φ j)) ζ‖ ^ 2) ξ)
          ξ := by
        rw [hsum_fn]
        exact HasFDerivAt.fun_sum fun j _ ↦ ((hterm_reg j).1.differentiable (by simp) ξ).hasFDerivAt
      rw [gradient, hfd.fderiv, map_sum]
      rfl
    rw [hgrad_sum]
    exact integrable_finsetSum S fun j _ ↦ (hterm_reg j).2.2
  have hF_lp : MemLp F_lam p volume :=
    memLp_of_integrable_and_norm_le
      ((2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (by positivity) hF_int
      (fun ξ ↦ by
        rw [Real.norm_of_nonneg (dirichletSpectralFourierDensity_nonneg Ω φ lam ξ)]
        exact dirichletSpectralFourierDensity_le hn1 hΩ_bd hΩ_ne hval lam ξ) hp1
  have hgrad_lp : MemLp (∇ F_lam) p volume :=
    memLp_of_integrable_and_norm_le
      (2 * (2 * Real.pi) ^ (-(n : ℝ)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (momentOfInertia Ω))
      (by positivity) hgrad_int
      (norm_gradient_dirichletSpectralFourierDensity_le hn1 hΩ_bd hΩ_ne hval lam) hp1
  obtain ⟨hFstar_lp, hgrad_star_lp, hle⟩ :=
    schwarzSymmetrization_memLp_and_grad_eLpNorm_le_of_tendsto_zero
      (dirichletSpectralFourierDensity_nonneg Ω φ lam) hF_cd hF_lip hF_tend hp1 hF_lp hgrad_lp
  exact ⟨hF_lp, hgrad_lp, hFstar_lp, hgrad_star_lp, hle⟩

/-- Standalone domain-only form of **Lemma 2.1 (`BLYK_2025_.tex` lines 465–515)**
constructing an orthonormal Dirichlet eigenbasis on any bounded nonempty open domain
`\Omega \subseteq \mathbb{R}^n` (`n \ge 2`). -/
theorem exists_dirichletSpectralFourierDensity_lemma_2_1 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (lam : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (φ : ℕ → TauCeti.W1p0 volume Ω 2),
      (∀ j, TauCeti.W1p.value (φ j : TauCeti.W1p volume Ω 2) = basis j) ∧
      (∀ (j : ℕ) (v : TauCeti.W1p0 volume Ω 2),
        TauCeti.PDE.dirichletBilin (φ j) v =
          TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) *
            TauCeti.PDE.dirichletL2Inner (φ j) v) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p →
        let F_lam := dirichletSpectralFourierDensity Ω φ lam
        let F_star := fun z ↦
          (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_lam y)) z).toReal
        MemLp F_lam p volume ∧
          MemLp (∇ F_lam) p volume ∧
          MemLp F_star p volume ∧
          MemLp (∇ F_star) p volume ∧
          eLpNorm (∇ F_star) p volume ≤ eLpNorm (∇ F_lam) p volume) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨basis, φ, hval, heig, _⟩ :=
    TauCeti.PDE.exists_hilbertBasis_dirichletVariationalEigenvalue hΩ_ne hΩ_bd.measure_lt_top.ne
  exact ⟨basis, φ, hval, heig, fun p hp1 ↦
    dirichletSpectralFourierDensity_symmetrization_memLp_and_grad_le
      hn hΩ_bd hΩ_ne hval heig lam hp1⟩

end Papers.arxiv_2507_20330
