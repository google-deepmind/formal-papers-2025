/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.OscillationBounds

/-!
# Weighted Poincaré Integral Estimate for `v` (`\label{eq3.26}`)

This module formalizes Section 3.7 (`\label{eq3.26}`) of Savchenko--Skrypnik--Yevgenieva
(`arXiv:2505.03381`), establishing the uniform upper bound on
`∫_{B₁} v ^ ((1 + λ)(p_N - 1))` when `v = shiftedInvW1p (θ / ω) hw_nonneg` vanishes on at least
half of `B₁ = openCube 0 1` by volume.

## Main declarations

* `integral_shiftedInvW1p_le_theta` (`\label{eq3.26}`).

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.7 (`\label{eq3.26}`): `integral_shiftedInvW1p_le_theta`.

## Formalization notes

See `Papers/arxiv-2505.03381/Errata.lean`: in Section 3.7 (`main.tex:594`) the weighted-Poincaré
change of variables produces `ω^{2 - N / p_i}` rather than `ω^{1 - N / p_i}`; since `pMin ≤ N`,
`0 < θ(ρ) ≤ ω`, and `θ(ρ) ≤ 1`, `\label{eq3.26}` holds with the exact printed `θ(ρ)` exponent.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Section 3.7: Weighted Poincaré Bound for `∫_{B₁} v^{(1+λ)(p_N-1)}` (`\label{eq3.26}`) -/

section IntegralBoundSection37

/-- **Section 3.7 Integral Bound (`\label{eq3.26}`).**
Whenever `v = shiftedInvW1p (θ / ω) hw_nonneg` vanishes on at least half of `B₁ = openCube 0 1` by
volume, `0 < θ ≤ ω ≤ max 1 (4 * M)`, `θ ≤ 1`, and `ρ ≤ ω`, `∫_{B₁} v^{(1+λ)(p_N-1)}` is bounded
by `oscIntegralConst * θ^{-(1+λ)(p_N-1) - N / p_1} * θ(ρ)^{γ₀}`. -/
theorem integral_shiftedInvW1p_le_theta (hN : 1 ≤ N) {Ω : Opens E}
    {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) (M : ℝ)
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℝ)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x)
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ 1) (hρω : ρ ≤ ω) (hθω : θ ≤ ω)
    (hωM : ω ≤ max 1 (4 * M))
    (hzero : (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
      volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) |
        W1p.value (shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg) x = 0})
    {f : E → ℝ} (htop : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) :
    let lam := oscLam hN p
    let v := shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg
    ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E), W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) ≤
      oscIntegralConst hN p M * θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) *
        (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
  dsimp only
  have hN2 : 2 ≤ N := hp.two_le_dim
  have hlam := oscLam_pos hN hp
  have hexp_gt1 : 1 < (1 + oscLam hN p) * (pMax hN p - 1) := one_lt_mul_pMax_sub_one hN2 hp hlam
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hM_max : 0 < max (1 : ℝ) (4 * M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let lam := oscLam hN p
  let α : ℝ := θ / ω
  have hα_pos : 0 < α := div_pos hθ (hθ.trans_le hθω)
  let w := anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u
  let v := shiftedInvW1p hα_pos hw_nonneg
  let B₁ : Opens E := openCube (0 : Fin N → ℝ) 1
  have hB1_meas : MeasurableSet (B₁ : Set E) := B₁.isOpen.measurableSet
  have _ : IsFiniteMeasure ((volume : Measure E).restrict (B₁ : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top.ne
  have hv_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E), 0 ≤ W1p.value v x := by
    filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg] with x hx
    rw [hx]; exact shiftedInvVal_nonneg _ _
  have hv_bdd_alpha : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E), W1p.value v x ≤ α⁻¹ := by
    filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg, hw_nonneg] with x hx hwn
    rw [hx]; exact shiftedInvVal_le hα_pos hwn
  have hα_inv_le : α⁻¹ ≤ max (1 : ℝ) (4 * M) / θ := by
    have heq : α⁻¹ = ω / θ := by dsimp only [α]; rw [inv_div]
    rw [heq]; exact div_le_div_of_nonneg_right hωM hθ.le
  have hv_bdd_Mθ : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
      W1p.value v x ≤ max (1 : ℝ) (4 * M) / θ :=
    hv_bdd_alpha.mono fun _ h ↦ h.trans hα_inv_le
  have hv_int_L1 : IntegrableOn (W1p.value v) (B₁ : Set E) volume :=
    (Lp.memLp (W1p.value v)).integrable le_rfl
  have hv_int_pow : IntegrableOn (fun x ↦ W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)))
      (B₁ : Set E) volume := by
    have hB1_fin : volume (B₁ : Set E) < ⊤ := (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top
    refine (integrableOn_const (C := α⁻¹ ^ ((1 + lam) * (pMax hN p - 1))) hB1_fin.ne).mono'
      (((Lp.stronglyMeasurable _).measurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hv_bdd_alpha, hv_nonneg] with x hxb hxn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hxn _)]
    exact Real.rpow_le_rpow hxn hxb (by linarith)
  have hpow_le_L1 : ∫ x in (B₁ : Set E), W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) ≤
      (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
        θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) * ∫ x in (B₁ : Set E), W1p.value v x := by
    rw [← integral_const_mul]
    refine integral_mono_ae hv_int_pow (hv_int_L1.const_mul _) ?_
    filter_upwards [hv_nonneg, hv_bdd_Mθ] with x hxn hxb
    have he1 : (1 + lam) * (pMax hN p - 1) = ((1 + lam) * (pMax hN p - 1) - 1) + 1 := by ring
    have he_sub : 0 ≤ (1 + lam) * (pMax hN p - 1) - 1 := by linarith
    have hpow_fac : W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) =
        W1p.value v x * W1p.value v x ^ ((1 + lam) * (pMax hN p - 1) - 1) := by
      conv_lhs => rw [he1, Real.rpow_add_one' hxn (by linarith), mul_comm]
    have hrhs_le : W1p.value v x ^ ((1 + lam) * (pMax hN p - 1) - 1) ≤
        (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
          θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) := by
      have h1 := Real.rpow_le_rpow hxn hxb he_sub
      rwa [Real.div_rpow hM_max.le hθ.le, div_eq_mul_inv, ← Real.rpow_neg hθ.le] at h1
    rw [hpow_fac, mul_comm (_ * _) (W1p.value v x)]
    exact mul_le_mul_of_nonneg_left hrhs_le hxn
  have hvol_B1 : volume (B₁ : Set E) = ENNReal.ofReal ((2 : ℝ) ^ N) := by
    simpa using volume_openCube (0 : Fin N → ℝ) one_pos
  have hvol_B1_pos : 0 < volume (B₁ : Set E) :=
    (openCube (0 : Fin N → ℝ) 1).isOpen.measure_pos volume ((openCube_nonempty_iff).2 one_pos)
  have hzero_pos : 0 < volume {x ∈ (B₁ : Set E) | W1p.value v x = 0} :=
    (ENNReal.mul_pos (by norm_num) hvol_B1_pos.ne').trans_le hzero
  have hpoinc := Sobolev.norm_value_le_openCube_of_pos hN2 (q := 1) ENNReal.one_ne_top 0 one_pos
    v hzero_pos
  have hnorm_v_eq : ‖W1p.value v‖ = ∫ x in (B₁ : Set E), W1p.value v x := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hcongr : ∫⁻ x in (B₁ : Set E), ‖W1p.value v x‖ₑ =
        ∫⁻ x in (B₁ : Set E), ENNReal.ofReal (W1p.value v x) :=
      lintegral_congr_ae (hv_nonneg.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_of_nonneg hx])
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hv_int_L1 hv_nonneg,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hv_nonneg)]
  have hnorm_grad_le : ‖W1p.gradient v‖ ≤
      ∑ i : Fin N, ∫ x in (B₁ : Set E), |partialDeriv i v x| := by
    have h1 := eLpNorm_gradient_le_sum_eLpNorm_partialDeriv (r := 1) le_rfl v
    have htop_sum :
        ∑ i : Fin N, eLpNorm (partialDeriv i v) 1 ((volume : Measure E).restrict B₁) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun i _ ↦ (Lp.eLpNorm_lt_top (partialDeriv i v)).ne
    have hreal := ENNReal.toReal_mono htop_sum h1
    rw [← Lp.norm_def, ENNReal.toReal_sum fun i _ ↦ (Lp.eLpNorm_lt_top (partialDeriv i v)).ne]
      at hreal
    refine hreal.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hpd_int : IntegrableOn (fun x ↦ |partialDeriv i v x|) (B₁ : Set E) volume :=
      (Lp.memLp (partialDeriv i v)).integrable le_rfl |>.abs
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (partialDeriv i v))]
    have hcongr : ∫⁻ x in (B₁ : Set E), ‖partialDeriv i v x‖ₑ =
        ∫⁻ x in (B₁ : Set E), ENNReal.ofReal |partialDeriv i v x| := by
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs]
    rw [hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hpd_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hB1_meas fun _ _ ↦ abs_nonneg _)]
  have hvol_ratio : volume.real (B₁ : Set E) /
      volume.real {x ∈ (B₁ : Set E) | W1p.value v x = 0} ^ (1 - (N : ℝ)⁻¹) ≤ (4 : ℝ) := by
    let Z : Set E := {x ∈ (B₁ : Set E) | W1p.value v x = 0}
    have hZ_sub : Z ⊆ (B₁ : Set E) := fun _ hx ↦ hx.1
    have hB1_top : volume (B₁ : Set E) ≠ ⊤ :=
      (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top.ne
    have hZ_top : volume Z ≠ ⊤ := ne_top_of_le_ne_top hB1_top (measure_mono hZ_sub)
    have hZ_real_ge : (1 / 2 : ℝ) * volume.real (B₁ : Set E) ≤ volume.real Z := by
      have h1 := ENNReal.toReal_mono hZ_top hzero
      rwa [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← measureReal_def,
        ← measureReal_def] at h1
    have hB1_real : volume.real (B₁ : Set E) = (2 : ℝ) ^ N := by
      rw [measureReal_def, hvol_B1, ENNReal.toReal_ofReal (by positivity)]
    have hexp_pos : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hN2))
    have hexp_le : 1 - (N : ℝ)⁻¹ ≤ 1 := sub_le_self _ (by positivity)
    have hZ_pow : ((1 / 2 : ℝ) * volume.real (B₁ : Set E)) ^ (1 - (N : ℝ)⁻¹) ≤
        volume.real Z ^ (1 - (N : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hZ_real_ge hexp_pos.le
    have hhalf_pow :
        (1 / 2 : ℝ) * (2 : ℝ) ^ (N - 1) ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ N) ^ (1 - (N : ℝ)⁻¹) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h12 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - (N : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
      rw [Real.rpow_one] at h12
      have hN1 : (2 : ℝ) ^ (N - 1) = ((2 : ℝ) ^ N) ^ (1 - (N : ℝ)⁻¹) := by
        have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
        have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) * (1 - (N : ℝ)⁻¹) := by
          rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hNr.ne']
        rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two, ← hNm1, Real.rpow_natCast]
      rw [hN1]
      exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (by positivity) _)
    have hZ_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (N - 1) ≤ volume.real Z ^ (1 - (N : ℝ)⁻¹) := by
      rw [hB1_real] at hZ_pow; exact hhalf_pow.trans hZ_pow
    have hdenom_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (N - 1) := by positivity
    calc volume.real (B₁ : Set E) / volume.real Z ^ (1 - (N : ℝ)⁻¹)
        ≤ (2 : ℝ) ^ N / ((1 / 2 : ℝ) * (2 : ℝ) ^ (N - 1)) := by
          rw [hB1_real]; exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hZ_ge
      _ = 4 := by
          have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
          rw [hpow, one_div]; field_simp; norm_num
  have hL1_poinc : ∫ x in (B₁ : Set E), W1p.value v x ≤
      cubePoincareConst N * 4 *
        ∑ i : Fin N, ∫ x in (B₁ : Set E), |partialDeriv i v x| := by
    rw [← hnorm_v_eq]
    have h1 : ‖W1p.value v‖ ≤ cubePoincareConst N * 4 * ‖W1p.gradient v‖ :=
      hpoinc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_ratio
        (cubePoincareConst_nonneg N)) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm_grad_le
      (mul_nonneg (cubePoincareConst_nonneg N) (by norm_num)))
  let V : Opens E := anisotropicBox hN p ω x₀ ρ
  have hV_sub_Q : (V : Set E) ⊆ (openCube x₀.ofLp ρ : Set E) ∩ (Ω : Set E) :=
    subset_inter (SetLike.coe_subset_coe.2 (anisotropicBox_subset_openCube hN hp x₀ hρ hρω))
      (SetLike.coe_subset_coe.2 hVΩ)
  have hpd_term_le : ∀ i : Fin N,
      ∫ x in (B₁ : Set E), |partialDeriv i v x| ≤
        (2 : ℝ) ^ N * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) *
          (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := fun i ↦ by
    have hpi : 0 < p i := hp.pos i
    have hpi1 : 1 < p i := hp.one_lt i
    have hpd_v : ∀ᵐ x ∂(volume : Measure E).restrict (B₁ : Set E),
        |partialDeriv i v x| ≤ α ^ (-2 : ℝ) * |partialDeriv i w x| := by
      filter_upwards [partialDeriv_shiftedInvW1p_ae hα_pos hw_nonneg i, hw_nonneg] with x hx hwn
      rw [hx]
      by_cases hx0 : 0 < shiftedInvVal α (W1p.value w x)
      · rw [indicator_of_mem hx0, abs_mul, abs_neg,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hα_pos (by linarith) (by norm_num)) (abs_nonneg _)
      · rw [indicator_of_notMem hx0, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hα_pos.le _) (abs_nonneg _)
    have hw_pd_int : IntegrableOn (fun x ↦ |partialDeriv i w x|) (B₁ : Set E) volume :=
      (Lp.memLp (partialDeriv i w)).integrable le_rfl |>.abs
    have hv_pd_int : IntegrableOn (fun x ↦ |partialDeriv i v x|) (B₁ : Set E) volume :=
      (Lp.memLp (partialDeriv i v)).integrable le_rfl |>.abs
    have hv_le_w : ∫ x in (B₁ : Set E), |partialDeriv i v x| ≤
        (θ / ω) ^ (-2 : ℝ) * ∫ x in (B₁ : Set E), |partialDeriv i w x| := by
      rw [← integral_const_mul]
      exact integral_mono_ae hv_pd_int (hw_pd_int.const_mul _) hpd_v
    have hw_pd_eq : ∫ x in (B₁ : Set E), |partialDeriv i w x| =
        (anisotropicBoxHalfSide hN p ω ρ i / ω) *
          (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
            ∫ y in (V : Set E), |partialDeriv i u y| := by
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hpd_ae : (fun x ↦ |partialDeriv i w x|) =ᵐ[(volume : Measure E).restrict (B₁ : Set E)]
          fun x ↦ (anisotropicBoxHalfSide hN p ω ρ i / ω) *
            |partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x)| := by
        filter_upwards [partialDeriv_anisotropicRescale_ae hN p ω hω x₀ ρ hρ hVΩ s μ i u]
          with x hx
        rw [hx, abs_mul, abs_mul, hsabs, one_mul,
          abs_of_pos (div_pos (anisotropicBoxHalfSide_pos hN p hω hρ i) hω)]
      have hcov := setIntegral_anisotropicBox_eq (hN := hN) hp hω x₀ hρ
        (fun y ↦ |partialDeriv i u y|)
      have hc_ne : ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ)) ≠ 0 :=
        (div_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hω _)).ne'
      have hB1_eq : ∫ x in (B₁ : Set E),
            |partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x)| =
          (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
            ∫ y in (V : Set E), |partialDeriv i u y| := by
        calc ∫ x in (B₁ : Set E), |partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x)|
            = (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
                ((ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ))) *
                  ∫ x in (B₁ : Set E),
                    |partialDeriv i u (anisotropicRescaleMap hN p ω x₀ ρ x)|) := by
              field_simp [hc_ne]
          _ = _ := by rw [← hcov]
      rw [integral_congr_ae hpd_ae, integral_const_mul, hB1_eq, mul_assoc]
    have hu_pd_mem : MemLp (partialDeriv i u) (ENNReal.ofReal (p i))
        ((volume : Measure E).restrict (V : Set E)) :=
      (hu.memLp_partialDeriv i).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ)
        le_rfl)
    have hV_fin : volume (V : Set E) ≠ ⊤ := (isBounded_anisotropicBox hN p ω x₀ ρ).measure_lt_top.ne
    have hV_vol : volume (V : Set E) =
        ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ))) :=
      volume_anisotropicBox hN hp hω x₀ hρ
    have hholder : ∫ y in (V : Set E), |partialDeriv i u y| ≤
        volume.real (V : Set E) ^ (1 - (p i)⁻¹) *
          (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            ((volume : Measure E).restrict (V : Set E))).toReal := by
      have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p i) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpi1.le
      have he1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 hu_pd_mem.aestronglyMeasurable
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hpi.le,
        div_one, one_div] at he1
      have he_top : eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
          ((volume : Measure E).restrict (V : Set E)) *
          volume (V : Set E) ^ (1 - (p i)⁻¹) ≠ ⊤ :=
        ENNReal.mul_ne_top hu_pd_mem.eLpNorm_lt_top.ne
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (hp.inv_lt_one i).le) hV_fin)
      have hreal := ENNReal.toReal_mono he_top he1
      rw [eLpNorm_one_eq_lintegral_eNorm hu_pd_mem.aestronglyMeasurable, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow, ← measureReal_def] at hreal
      have _ : IsFiniteMeasure ((volume : Measure E).restrict (V : Set E)) :=
        isFiniteMeasure_restrict.2 hV_fin
      have hint_u : IntegrableOn (fun y ↦ |partialDeriv i u y|) (V : Set E) volume :=
        (hu_pd_mem.integrable hp_ge1).abs
      have hcongr : ∫⁻ y in (V : Set E), ‖partialDeriv i u y‖ₑ =
          ∫⁻ y in (V : Set E), ENNReal.ofReal |partialDeriv i u y| := by
        refine lintegral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs]
      rw [hcongr,
        ← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg V.isOpen.measurableSet fun _ _ ↦ abs_nonneg _)] at hreal
      linarith
    have heLp_le_θ : (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
        ((volume : Measure E).restrict (V : Set E))).toReal ≤
        anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ ^ oscGamma0 hN p := by
      have h1 := eLpNorm_partialDeriv_le_anisotropicTheta_rpow
        (one_pos.trans (one_lt_oscGamma0 hN hp)).ne' x₀ htop i (f := f)
      have hmono : eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            ((volume : Measure E).restrict (V : Set E)) ≤
          eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            (((volume : Measure E).restrict (Ω : Set E)).restrict
              (openCube x₀.ofLp ρ : Set E)) := by
        refine eLpNorm_mono_measure _ ?_
        rw [Measure.restrict_restrict (openCube x₀.ofLp ρ).isOpen.measurableSet]
        exact Measure.restrict_mono hV_sub_Q le_rfl
      have htop_rhs : eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
          (((volume : Measure E).restrict (Ω : Set E)).restrict
            (openCube x₀.ofLp ρ : Set E)) ≠ ⊤ :=
        ((hu.memLp_partialDeriv i).mono_measure Measure.restrict_le_self).eLpNorm_lt_top.ne
      exact (ENNReal.toReal_mono htop_rhs hmono).trans h1
    have hV_real : volume.real (V : Set E) =
        (2 : ℝ) ^ N * ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ)) := by
      rw [measureReal_def, hV_vol, ENNReal.toReal_ofReal (by positivity)]
    have hprefac_comb : (anisotropicBoxHalfSide hN p ω ρ i / ω) *
        (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) * volume.real (V : Set E) ^ (1 - (p i)⁻¹) ≤
        (2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) := by
      rw [hV_real, anisotropicBoxHalfSide_def]
      have h2_le : ((2 : ℝ) ^ N) ^ (1 - (p i)⁻¹) ≤ (2 : ℝ) ^ N := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
        exact Real.rpow_le_self_of_one_le h1 (sub_le_self 1 (hp.inv_pos i).le)
      have hpow_split : ((2 : ℝ) ^ N * ρ ^ pMax hN p / ω ^ (pMax hN p - (N : ℝ))) ^ (1 - (p i)⁻¹) =
          ((2 : ℝ) ^ N) ^ (1 - (p i)⁻¹) * (ρ ^ (pMax hN p * (1 - (p i)⁻¹)) /
            ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹))) := by
        rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hω.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),
          ← Real.rpow_mul hρ.le, ← Real.rpow_mul hω.le]
        ring
      rw [hpow_split]
      have h_eq_clean : (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) / ω) *
            (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
            ((2 : ℝ) ^ N * (ρ ^ (pMax hN p * (1 - (p i)⁻¹)) /
              ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹)))) =
          (2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) := by
        have hρ_comb : ρ ^ (pMax hN p / p i) * (ρ ^ pMax hN p)⁻¹ *
            ρ ^ (pMax hN p * (1 - (p i)⁻¹)) = 1 := by
          rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
          have he : pMax hN p / p i + -pMax hN p + pMax hN p * (1 - (p i)⁻¹) = 0 := by
            field_simp [hpi.ne']; ring
          rw [he, Real.rpow_zero]
        have hω_comb : (ω ^ ((pMax hN p - p i) / p i))⁻¹ * ω⁻¹ * ω ^ (pMax hN p - (N : ℝ)) *
            (ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹)))⁻¹ = ω ^ (-(N : ℝ) / p i) := by
          rw [← Real.rpow_neg hω.le, ← Real.rpow_neg_one ω, ← Real.rpow_neg hω.le,
            ← Real.rpow_add hω, ← Real.rpow_add hω, ← Real.rpow_add hω]
          congr 1; field_simp [hpi.ne']; ring
        have hcalc : (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) / ω) *
              (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
              ((2 : ℝ) ^ N * (ρ ^ (pMax hN p * (1 - (p i)⁻¹)) /
                ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹)))) =
            (2 : ℝ) ^ N * (ρ ^ (pMax hN p / p i) * (ρ ^ pMax hN p)⁻¹ *
                ρ ^ (pMax hN p * (1 - (p i)⁻¹))) *
              ((ω ^ ((pMax hN p - p i) / p i))⁻¹ * ω⁻¹ * ω ^ (pMax hN p - (N : ℝ)) *
                (ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹)))⁻¹) := by
          simp only [div_eq_mul_inv]; ring
        rw [hcalc, hρ_comb, hω_comb, mul_one]
      calc (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) / ω) *
            (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
            (((2 : ℝ) ^ N) ^ (1 - (p i)⁻¹) * (ρ ^ (pMax hN p * (1 - (p i)⁻¹)) /
              ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹))))
          ≤ (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) / ω) *
              (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
              ((2 : ℝ) ^ N * (ρ ^ (pMax hN p * (1 - (p i)⁻¹)) /
                ω ^ ((pMax hN p - (N : ℝ)) * (1 - (p i)⁻¹)))) := by gcongr
        _ = (2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) := h_eq_clean
    have hθ_ω_pow : (θ / ω) ^ (-2 : ℝ) * ω ^ (-(N : ℝ) / p i) ≤
        (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) := by
      have hsplit : (θ / ω) ^ (-2 : ℝ) * ω ^ (-(N : ℝ) / p i) =
          θ ^ (-2 : ℝ) * ω ^ (2 - (N : ℝ) / p i) := by
        rw [Real.div_rpow hθ.le hω.le, Real.rpow_neg hω.le, div_inv_eq_mul,
          show (2 : ℝ) - (N : ℝ) / p i = 2 + (-(N : ℝ) / p i) by ring, Real.rpow_add hω,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      rw [hsplit]
      rcases le_or_gt (2 - (N : ℝ) / p i) 0 with hneg | hpos
      · have hω_le : ω ^ (2 - (N : ℝ) / p i) ≤ θ ^ (2 - (N : ℝ) / p i) :=
          Real.rpow_le_rpow_of_nonpos hθ hθω hneg
        have hθ_comb : θ ^ (-2 : ℝ) * θ ^ (2 - (N : ℝ) / p i) = θ ^ (-(N : ℝ) / p i) := by
          rw [← Real.rpow_add hθ]; congr 1; ring
        have hθ_mono : θ ^ (-(N : ℝ) / p i) ≤ θ ^ (-1 - (N : ℝ) / pMin hN p) := by
          refine Real.rpow_le_rpow_of_exponent_ge hθ hθ_le ?_
          have hdiv : (N : ℝ) / p i ≤ (N : ℝ) / pMin hN p :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) hp1_pos (pMin_le hN hp.monotone i)
          rw [neg_div]; linarith
        have h1_le_M2 : (1 : ℝ) ≤ (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) :=
          Real.one_le_rpow (le_max_left _ _) (by norm_num)
        calc θ ^ (-2 : ℝ) * ω ^ (2 - (N : ℝ) / p i)
            ≤ θ ^ (-2 : ℝ) * θ ^ (2 - (N : ℝ) / p i) :=
              mul_le_mul_of_nonneg_left hω_le (Real.rpow_nonneg hθ.le _)
          _ = θ ^ (-(N : ℝ) / p i) := hθ_comb
          _ ≤ θ ^ (-1 - (N : ℝ) / pMin hN p) := hθ_mono
          _ ≤ (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hθ.le _) h1_le_M2
      · have hω_le : ω ^ (2 - (N : ℝ) / p i) ≤ (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) :=
          (Real.rpow_le_rpow hω.le hωM hpos.le).trans
            (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
              (by linarith [div_nonneg (Nat.cast_nonneg N) hpi.le]))
        have hθ_mono : θ ^ (-2 : ℝ) ≤ θ ^ (-1 - (N : ℝ) / pMin hN p) := by
          refine Real.rpow_le_rpow_of_exponent_ge hθ hθ_le ?_
          have hdiv : 1 ≤ (N : ℝ) / pMin hN p := (one_le_div hp1_pos).2 (pMin_le_natCast hN hp)
          linarith
        calc θ ^ (-2 : ℝ) * ω ^ (2 - (N : ℝ) / p i)
            ≤ θ ^ (-2 : ℝ) * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left hω_le (Real.rpow_nonneg hθ.le _)
          _ ≤ θ ^ (-1 - (N : ℝ) / pMin hN p) * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right hθ_mono (Real.rpow_nonneg hM_max.le _)
          _ = (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) := by ring
    have heLp_nn : 0 ≤ (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
        ((volume : Measure E).restrict (V : Set E))).toReal := ENNReal.toReal_nonneg
    have hΘ_nn : 0 ≤ anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ ^ oscGamma0 hN p :=
      Real.rpow_nonneg (anisotropicTheta_nonneg _ _ _ _ _ _ _) _
    have hstep1 : ∫ x in (B₁ : Set E), |partialDeriv i w x| ≤
        (2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) *
          (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
      rw [hw_pd_eq]
      calc (anisotropicBoxHalfSide hN p ω ρ i / ω) *
            (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) * ∫ y in (V : Set E), |partialDeriv i u y|
          ≤ (anisotropicBoxHalfSide hN p ω ρ i / ω) *
              (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
              (volume.real (V : Set E) ^ (1 - (p i)⁻¹) *
                (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
                  ((volume : Measure E).restrict (V : Set E))).toReal) :=
              mul_le_mul_of_nonneg_left hholder (mul_nonneg
                (div_nonneg (anisotropicBoxHalfSide_pos hN p hω hρ i).le hω.le)
                (div_nonneg (Real.rpow_nonneg hω.le _) (Real.rpow_nonneg hρ.le _)))
        _ = ((anisotropicBoxHalfSide hN p ω ρ i / ω) *
              (ω ^ (pMax hN p - (N : ℝ)) / ρ ^ pMax hN p) *
              volume.real (V : Set E) ^ (1 - (p i)⁻¹)) *
              (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
                ((volume : Measure E).restrict (V : Set E))).toReal := by ring
        _ ≤ ((2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i)) *
              (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) :=
            mul_le_mul hprefac_comb heLp_le_θ heLp_nn (by positivity)
        _ = (2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) *
              (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by ring
    calc ∫ x in (B₁ : Set E), |partialDeriv i v x|
        ≤ (θ / ω) ^ (-2 : ℝ) * ∫ x in (B₁ : Set E), |partialDeriv i w x| := hv_le_w
      _ ≤ (θ / ω) ^ (-2 : ℝ) * ((2 : ℝ) ^ N * ω ^ (-(N : ℝ) / p i) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p)) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg (div_pos hθ hω).le _)
      _ = (2 : ℝ) ^ N * ((θ / ω) ^ (-2 : ℝ) * ω ^ (-(N : ℝ) / p i)) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by ring
      _ ≤ (2 : ℝ) ^ N * ((max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p)) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
          gcongr
      _ = (2 : ℝ) ^ N * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by ring
  have hsum_pd : ∑ i : Fin N, ∫ x in (B₁ : Set E), |partialDeriv i v x| ≤
      (N : ℝ) * (2 : ℝ) ^ N * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) * θ ^ (-1 - (N : ℝ) / pMin hN p) *
        (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
    calc ∑ i : Fin N, ∫ x in (B₁ : Set E), |partialDeriv i v x|
        ≤ ∑ _i : Fin N, (2 : ℝ) ^ N * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) *
            θ ^ (-1 - (N : ℝ) / pMin hN p) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) :=
          Finset.sum_le_sum fun i _ ↦ hpd_term_le i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hM_comb : (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
      (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) =
      (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) + 1) := by
    rw [← Real.rpow_add hM_max]; congr 1; ring
  have hθ_comb : θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) * θ ^ (-1 - (N : ℝ) / pMin hN p) =
      θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) := by
    rw [← Real.rpow_add hθ]; congr 1; ring
  have h4_2N : (4 : ℝ) * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * N) := by
    have h4 : (4 : ℝ) * (2 : ℝ) ^ N = (2 : ℝ) ^ (N + 2) := by
      rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
    rw [h4]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hc_pref_nn : 0 ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
      θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) := by positivity
  calc ∫ x in (B₁ : Set E), W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))
      ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
          θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) * ∫ x in (B₁ : Set E), W1p.value v x :=
        hpow_le_L1
    _ ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
          θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) *
          (cubePoincareConst N * 4 * ∑ i : Fin N, ∫ x in (B₁ : Set E), |partialDeriv i v x|) :=
        mul_le_mul_of_nonneg_left hL1_poinc hc_pref_nn
    _ ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
          θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) *
          (cubePoincareConst N * 4 * ((N : ℝ) * (2 : ℝ) ^ N * (max (1 : ℝ) (4 * M)) ^ (2 : ℝ) *
            θ ^ (-1 - (N : ℝ) / pMin hN p) *
            (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p))) := by
        gcongr; exact mul_nonneg (cubePoincareConst_nonneg N) (by norm_num)
    _ = ((max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) - 1) *
          (max (1 : ℝ) (4 * M)) ^ (2 : ℝ)) *
          (cubePoincareConst N * (4 * (2 : ℝ) ^ N)) * (N : ℝ) *
          (θ ^ (-((1 + lam) * (pMax hN p - 1) - 1)) * θ ^ (-1 - (N : ℝ) / pMin hN p)) *
          (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by ring
    _ ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) + 1) *
          (cubePoincareConst N * (2 : ℝ) ^ (2 * N)) * (N : ℝ) *
          θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) *
          (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
        rw [hM_comb, hθ_comb]
        have hθ_nn : 0 ≤ θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) :=
          Real.rpow_nonneg hθ.le _
        have hΘ_nn : 0 ≤ (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) :=
          Real.rpow_nonneg (anisotropicTheta_nonneg _ _ _ _ _ _ _) _
        have hM1_nn : 0 ≤ (max (1 : ℝ) (4 * M)) ^ ((1 + lam) * (pMax hN p - 1) + 1) :=
          Real.rpow_nonneg hM_max.le _
        gcongr; exact cubePoincareConst_nonneg N
    _ = oscIntegralConst hN p M * θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) *
          (anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ) ^ (oscGamma0 hN p) := by
        rw [oscIntegralConst_def]

end IntegralBoundSection37

end Papers.arxiv_2505_03381

end
