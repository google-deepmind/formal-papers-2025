module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00426.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2510_00426.KernelLemmas
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Shared Operator Integrability and Ball-Oscillation Estimates

Reusable ball-oscillation, local Minkowski $L^\ell$ integrability, dyadic tail convergence,
almost-everywhere integrability, local integrability, and bounded-support comparison estimates for
$\widetilde{T}_{\Omega,\alpha}$ and $T_{\Omega,\alpha}$ on $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2510_00426.lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm_conj`: unified Hölder
  inequality pairing $L^s$ and $L^{s'}$ for all $1 < s \le \infty$.
* `Papers.arxiv_2510_00426.setLAverage_rpow_sub_average_le`: ball $L^\ell$ oscillation bound in
  terms of the local $L^\ell$ norm.
* `Papers.arxiv_2510_00426.localKernel_ball_oscillation_le`: local $L^\ell$ integrability and
  ball oscillation bound for $T_{\Omega,\alpha}(f \chi_{4B})$.
* `Papers.arxiv_2510_00426.dyadicTailSum`: dyadic annulus kernel-against-$f$ tail sum.
* `Papers.arxiv_2510_00426.modifiedHomogFracIntegral_wellDefined_and_ball_oscillation`: a.e.
  integrability, local integrability, and two-term ball oscillation bound for
  $\widetilde{T}_{\Omega,\alpha} f$.
* `Papers.arxiv_2510_00426.homogFracIntegral_ae_eq_modified_add_const`: a.e. integrability
  and equivalence modulo an additive constant between $T_{\Omega,\alpha} f$ and
  $\widetilde{T}_{\Omega,\alpha} f$ for boundedly supported $f$.
* `Papers.arxiv_2510_00426.memCampanatoRespectWeight_and_seminorm_of_ae_eq_add_const` and
  `Papers.arxiv_2510_00426.memWeightedCampanato_and_seminorm_of_ae_eq_add_const`: local
  integrability and Campanato seminorm invariance under a.e. additive constants.

## Source correspondence

* `Yang2.tex`, Sections 4–5 (`Yang2.tex:459`, Eq. (4.2),
  local/tail decomposition on $4\mathcal{B}$ and $(4\mathcal{B})^\complement$).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. Hölder, Oscillation, and Congruence Helpers -/

/-- Unified $L^s$–$L^{s'}$ Hölder inequality for real-valued functions, covering $1 < s < \infty$
and $s = \infty$ ($s' = 1$). -/
theorem lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm_conj {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℝ≥0∞} (hs : 1 < s) {φ f : α → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖φ x * f x‖ₑ ∂μ ≤
      eLpNorm φ s μ * eLpNorm f (ENNReal.ofReal s.conjExponent.toReal) μ := by
  have hc : s.HolderConjugate s.conjExponent := ENNReal.HolderConjugate.conjExponent hs.le
  have hne_top : s.conjExponent ≠ ∞ := hc.symm.ne_top_iff_ne_one.mpr hs.ne'
  rw [← ENNReal.ofReal_toReal hne_top] at hc
  have _ : ENNReal.HolderTriple s (ENNReal.ofReal s.conjExponent.toReal) 1 := hc
  have hsm := eLpNorm_smul_le_mul_eLpNorm (p := s) (q := ENNReal.ofReal s.conjExponent.toReal)
    (r := 1) hφ hf
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    eLpNorm_one_eq_lintegral_eNorm (hφ.mul hf)] using hsm

/-- Ball $L^\ell$ oscillation bound on $B(x_0, r)$ ($n \ge 1$, $1 \le \ell$, $r > 0$):
$\bigl(\⨍_B |g - g_B|^\ell\bigr)^{1/\ell} \le 2 \, m(B)^{-1/\ell} \|g\|_{L^\ell(B)}$. -/
theorem setLAverage_rpow_sub_average_le {n : ℕ} (hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hg : AEStronglyMeasurable g (volume.restrict (Metric.ball x₀ r))) :
    (⨍⁻ x in Metric.ball x₀ r,
        ‖g x - ⨍ y in Metric.ball x₀ r, g y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
      2 * (volume (Metric.ball x₀ r)) ^ (-(1 / ℓ)) *
        (∫⁻ x in Metric.ball x₀ r, ‖g x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let B := Metric.ball x₀ r
  let μ := volume.restrict B
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hμ0 : μ ≠ 0 := by rw [Ne, Measure.restrict_eq_zero]; exact hB0
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hℓ_ne0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ0).ne'
  let c : ℝ := ⨍ y in B, g y ∂volume
  have hc_le : eLpNorm (fun _ ↦ c) (ENNReal.ofReal ℓ) μ ≤ eLpNorm g (ENNReal.ofReal ℓ) μ := by
    rw [eLpNorm_const _ hℓ_ne0 hμ0, Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hℓ0.le]
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hℓ
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1_le hg
    rw [eLpNorm_one_eq_lintegral_eNorm hg, Measure.restrict_apply_univ, ENNReal.toReal_one,
      div_one, ENNReal.toReal_ofReal hℓ0.le] at hcmp
    have hc_enorm : ‖c‖ₑ ≤ (volume B)⁻¹ * ∫⁻ y in B, ‖g y‖ₑ ∂volume := by
      dsimp only [c]
      rw [setAverage_eq, smul_eq_mul, eNorm_mul, Real.eNorm_eq_ofReal (by positivity),
        measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBtop),
        ENNReal.ofReal_toReal hBtop]
      gcongr
      exact eNorm_integral_le_lintegral_eNorm _
    have hc_bound : ‖c‖ₑ ≤ (volume B)⁻¹ *
        (eLpNorm g (ENNReal.ofReal ℓ) μ * (volume B) ^ (1 - 1 / ℓ)) :=
      hc_enorm.trans (by gcongr)
    calc ‖c‖ₑ * (volume B) ^ (1 / ℓ)
        ≤ ((volume B)⁻¹ * (eLpNorm g (ENNReal.ofReal ℓ) μ * (volume B) ^ (1 - 1 / ℓ))) *
            (volume B) ^ (1 / ℓ) := by gcongr
      _ = eLpNorm g (ENNReal.ofReal ℓ) μ *
            ((volume B)⁻¹ * ((volume B) ^ (1 - 1 / ℓ) * (volume B) ^ (1 / ℓ))) := by ring
      _ = eLpNorm g (ENNReal.ofReal ℓ) μ := by
          rw [← ENNReal.rpow_add _ _ hB0 hBtop, sub_add_cancel, ENNReal.rpow_one,
            ENNReal.inv_mul_cancel hB0 hBtop, mul_one]
  have hsub_le : eLpNorm (fun x ↦ g x - c) (ENNReal.ofReal ℓ) μ ≤
      2 * eLpNorm g (ENNReal.ofReal ℓ) μ := by
    calc eLpNorm (fun x ↦ g x - c) (ENNReal.ofReal ℓ) μ
        ≤ eLpNorm g (ENNReal.ofReal ℓ) μ + eLpNorm (fun _ ↦ c) (ENNReal.ofReal ℓ) μ :=
          eLpNorm_sub_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hℓ)
      _ ≤ eLpNorm g (ENNReal.ofReal ℓ) μ + eLpNorm g (ENNReal.ofReal ℓ) μ :=
          add_le_add le_rfl hc_le
      _ = 2 * eLpNorm g (ENNReal.ofReal ℓ) μ := (two_mul _).symm
  have hsub_meas : AEStronglyMeasurable (fun x ↦ g x - c) μ := hg.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top hsub_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hℓ0.le] at hsub_le
  rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (one_div_nonneg.mpr hℓ0.le),
    ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg]
  calc (volume B) ^ (-(1 / ℓ)) * (∫⁻ x in B, ‖g x - c‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ)
      ≤ (volume B) ^ (-(1 / ℓ)) * (2 * (∫⁻ x in B, ‖g x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ)) := by
        gcongr
    _ = 2 * (volume B) ^ (-(1 / ℓ)) * (∫⁻ x in B, ‖g x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := by ring

/-- Almost-everywhere congruence of `campanatoRespectWeightSeminorm`. -/
theorem campanatoRespectWeightSeminorm_congr_ae {n : ℕ} (γ ℓ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : h₁ =ᵐ[volume] h₂) :
    campanatoRespectWeightSeminorm γ ℓ ω h₁ = campanatoRespectWeightSeminorm γ ℓ ω h₂ := by
  rw [campanatoRespectWeightSeminorm_def, campanatoRespectWeightSeminorm_def]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hres : h₁ =ᵐ[volume.restrict (Metric.ball x₀ r)] h₂ := ae_restrict_of_ae h
  have havg : ⨍ y in Metric.ball x₀ r, h₁ y ∂volume = ⨍ y in Metric.ball x₀ r, h₂ y ∂volume := by
    simp_rw [setAverage_eq, integral_congr_ae hres]
  have hcongr : (fun x ↦ ‖h₁ x - ⨍ y in Metric.ball x₀ r, h₁ y ∂volume‖ₑ ^ ℓ) =ᵐ[
      volume.restrict (Metric.ball x₀ r)]
      (fun x ↦ ‖h₂ x - ⨍ y in Metric.ball x₀ r, h₂ y ∂volume‖ₑ ^ ℓ) := by
    filter_upwards [hres] with x hx; rw [hx, havg]
  rw [laverage_congr hcongr]

/-- Almost-everywhere congruence of `weightedCampanatoSeminorm`. -/
theorem weightedCampanatoSeminorm_congr_ae {n : ℕ} (γ ℓ : ℝ)
    (ν : EuclideanSpace ℝ (Fin n) → ℝ) {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : h₁ =ᵐ[volume] h₂) :
    weightedCampanatoSeminorm γ ℓ ν h₁ = weightedCampanatoSeminorm γ ℓ ν h₂ := by
  rw [weightedCampanatoSeminorm_def, weightedCampanatoSeminorm_def]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hres : h₁ =ᵐ[volume.restrict (Metric.ball x₀ r)] h₂ := ae_restrict_of_ae h
  have havg : ⨍ y in Metric.ball x₀ r, h₁ y ∂volume = ⨍ y in Metric.ball x₀ r, h₂ y ∂volume := by
    simp_rw [setAverage_eq, integral_congr_ae hres]
  have hcongr : (fun x ↦ ‖h₁ x - ⨍ y in Metric.ball x₀ r, h₁ y ∂volume‖ₑ ^ ℓ) =ᵐ[
      volume.restrict (Metric.ball x₀ r)]
      (fun x ↦ ‖h₂ x - ⨍ y in Metric.ball x₀ r, h₂ y ∂volume‖ₑ ^ ℓ) := by
    filter_upwards [hres] with x hx; rw [hx, havg]
  rw [laverage_congr hcongr]

/-! ### 2. Local Ball $L^\ell$ Estimate on $4B$ -/

private theorem localKernel_ball_lintegral_rpow_le {n : ℕ} {α ℓ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α)) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s)
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), LocallyIntegrable f volume →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      (∫⁻ x in Metric.ball x₀ r,
          (∫⁻ y in Metric.ball x₀ (4 * r),
            ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume) ^ ℓ ∂volume) ^ (1 / ℓ) ≤
        ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  obtain ⟨C₀, hC₀, hker⟩ := exists_setLIntegral_div_rpow_ball_rpow_le
    hΩ_homog hΩ_lp hα0 hαn hℓ1 hℓn hs
  let C₁ : ℝ := C₀ * (5 : ℝ) ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))
  refine ⟨C₁, mul_pos hC₀ (by positivity), fun f hf_loc x₀ {r} hr ↦ ?_⟩
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ_homog.exists_measurable_ae_eq hn hΩ_lp.aestronglyMeasurable
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := hf_loc.aestronglyMeasurable.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_loc.aestronglyMeasurable.aemeasurable.measurable_mk
  have hf₀_vol : f₀ =ᵐ[volume] f := hf_loc.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦
    ‖Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ * ‖f₀ y‖ₑ
  have hF_meas : Measurable (Function.uncurry F) := by
    have hK : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ω₀ (p.1 - p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) - α)) :=
      (hΩ₀_meas.comp (measurable_fst.sub measurable_snd)).div
        ((measurable_norm.comp (measurable_fst.sub measurable_snd)).pow_const _)
    exact hK.eNorm.mul (hf₀_meas.comp measurable_snd).eNorm
  have hinner_eq : ∀ x, ∫⁻ y in Metric.ball x₀ (4 * r),
      ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume =
      ∫⁻ y in Metric.ball x₀ (4 * r), F x y ∂volume := fun x ↦ by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    have hΩx : (fun y ↦ Ω (x - y)) =ᵐ[volume] (fun y ↦ Ω₀ (x - y)) :=
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
    filter_upwards [hΩx, hf₀_vol] with y hyΩ hyf
    dsimp only [F]
    rw [hyΩ, ← hyf, eNorm_mul]
  simp_rw [hinner_eq]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume.restrict (Metric.ball x₀ r))
    (ν := volume.restrict (Metric.ball x₀ (4 * r))) hF_meas.aemeasurable hℓ1
  refine hmink.trans ?_
  have hterm : ∀ y ∈ Metric.ball x₀ (4 * r),
      (∫⁻ x in Metric.ball x₀ r, F x y ^ ℓ ∂volume) ^ (1 / ℓ) ≤
        ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) * ‖f₀ y‖ₑ := fun y hy ↦ by
    have hsub_ball : Metric.ball x₀ r ⊆ Metric.ball y (5 * r) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx hy ⊢
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ < r + 4 * r := add_lt_add hx (dist_comm y x₀ ▸ hy)
        _ = 5 * r := by ring
    have hF_pow : ∀ x, F x y ^ ℓ =
        ‖Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ ^ ℓ * ‖f₀ y‖ₑ ^ ℓ := fun x ↦ by
      dsimp only [F]; rw [ENNReal.mul_rpow_of_nonneg _ _ hℓ0.le]
    simp_rw [hF_pow]
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hℓ0.le eNorm_lt_top.ne),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hℓ0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hℓ0.ne', ENNReal.rpow_one]
    have hcongr_x : (fun x ↦ ‖Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ ^ ℓ) =ᵐ[volume]
        (fun x ↦ ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ ^ ℓ) := by
      have hΩy := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol
      filter_upwards [hΩy] with x hx
      dsimp only [Function.comp_apply] at hx; rw [hx]
    have hball_le : (∫⁻ x in Metric.ball x₀ r,
        ‖Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
        ENNReal.ofReal C₀ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal ((5 * r) ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
      refine (ENNReal.rpow_le_rpow ((lintegral_mono_set hsub_ball).trans_eq
        (lintegral_congr_ae (ae_restrict_of_ae hcongr_x)))
        (one_div_nonneg.mpr hℓ0.le)).trans ?_
      exact hker y (by positivity)
    have h5r : ENNReal.ofReal C₀ * eLpNorm Ω s (sphereMeasure n) *
        ENNReal.ofReal ((5 * r) ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) =
        ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) := by
      dsimp only [C₁]
      rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC₀.le]
      ring
    rw [h5r] at hball_le
    gcongr
  calc ∫⁻ y in Metric.ball x₀ (4 * r),
        (∫⁻ x in Metric.ball x₀ r, F x y ^ ℓ ∂volume) ^ (1 / ℓ) ∂volume
      ≤ ∫⁻ y in Metric.ball x₀ (4 * r),
          (ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
            ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) * ‖f₀ y‖ₑ) ∂volume :=
        setLIntegral_mono' measurableSet_ball hterm
    _ = ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f₀ y‖ₑ ∂volume :=
        lintegral_const_mul _ hf₀_meas.eNorm
    _ = ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume := by
        rw [lintegral_congr_ae (ae_restrict_of_ae (hf₀_vol.mono fun y hy ↦ by rw [hy]))]

/-- Local ball $L^\ell$ integrability, a.e. kernel integrability, and oscillation bound on
$B(x_0, r)$ for $T_{\Omega,\alpha}(f \chi_{4B})$, with constant independent of $f$, $x_0$, $r$. -/
theorem localKernel_ball_oscillation_le {n : ℕ} {α ℓ : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α)) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s)
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n)) :
    ∃ C_loc : ℝ, 0 < C_loc ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), LocallyIntegrable f volume →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
        ∫ y in Metric.ball x₀ (4 * r), Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
        IntegrableOn (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y)
          (Metric.ball x₀ (4 * r)) volume) ∧
      MemLp g₁ (ENNReal.ofReal ℓ) (volume.restrict (Metric.ball x₀ r)) ∧
      IntegrableOn g₁ (Metric.ball x₀ r) volume ∧
      (⨍⁻ x in Metric.ball x₀ r,
          ‖g₁ x - ⨍ y in Metric.ball x₀ r, g₁ y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
        ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
          (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hℓ_ne0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ0).ne'
  obtain ⟨C₁, hC₁, hmink⟩ := localKernel_ball_lintegral_rpow_le hα0 hαn hℓ1 hℓn hs
    hΩ_homog hΩ_lp
  let v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne' measure_ball_lt_top.ne
  let C_loc : ℝ := 2 * C₁ * v₁ ^ (1 - α / (n : ℝ) - 1 / ℓ)
  refine ⟨C_loc, by positivity, fun f hf_loc x₀ {r} hr ↦ ?_⟩
  dsimp only
  let B := Metric.ball x₀ r
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∫ y in Metric.ball x₀ (4 * r), Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ_homog.exists_measurable_ae_eq hn hΩ_lp.aestronglyMeasurable
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := hf_loc.aestronglyMeasurable.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_loc.aestronglyMeasurable.aemeasurable.measurable_mk
  have hf₀_vol : f₀ =ᵐ[volume] f := hf_loc.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  have hg₁_eq : ∀ x, g₁ x = ∫ y in Metric.ball x₀ (4 * r),
      Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f₀ y ∂volume := fun x ↦ by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    have hΩx := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
    filter_upwards [hΩx, hf₀_vol] with y hyΩ hyf
    dsimp only [Function.comp_apply] at hyΩ
    rw [hyΩ, hyf]
  have hg₁_sm : StronglyMeasurable g₁ := by
    rw [show g₁ = fun x ↦ ∫ y in Metric.ball x₀ (4 * r),
        Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f₀ y ∂volume from funext hg₁_eq]
    have hK : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ω₀ (p.1 - p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) - α) * f₀ p.2) :=
      (((hΩ₀_meas.comp (measurable_fst.sub measurable_snd)).div
        ((measurable_norm.comp (measurable_fst.sub measurable_snd)).pow_const _)).mul
        (hf₀_meas.comp measurable_snd)).stronglyMeasurable
    exact hK.integral_prod_right'
  have hbound := hmink f hf_loc x₀ hr
  have hf_int_4B : ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume < ∞ :=
    (hf_loc.integrableOn_isCompact (isCompact_closedBall x₀ (4 * r))).mono_set
      ball_subset_closedBall |>.2
  have hRHS_lt : ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
      ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
      ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_lp.eLpNorm_lt_top)
        ENNReal.ofReal_lt_top)
      hf_int_4B
  have hLℓ_lt : (∫⁻ x in B,
      (∫⁻ y in Metric.ball x₀ (4 * r),
        ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume) ^ ℓ ∂volume) ^ (1 / ℓ) < ∞ :=
    hbound.trans_lt hRHS_lt
  have hpow_lt : ∫⁻ x in B,
      (∫⁻ y in Metric.ball x₀ (4 * r),
        ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume) ^ ℓ ∂volume < ∞ := by
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos (one_div_pos.mpr hℓ0)] at hLℓ_lt
    exact lt_irrefl ∞ hLℓ_lt
  have hae_int : ∀ᵐ x ∂volume.restrict B,
      IntegrableOn (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y)
        (Metric.ball x₀ (4 * r)) volume := by
    have hmeas_inner : AEMeasurable (fun x ↦
        (∫⁻ y in Metric.ball x₀ (4 * r),
          ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume) ^ ℓ) (volume.restrict B) := by
      have hcongr_in : ∀ x, ∫⁻ y in Metric.ball x₀ (4 * r),
          ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume =
          ∫⁻ y in Metric.ball x₀ (4 * r),
            ‖Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f₀ y‖ₑ ∂volume := fun x ↦ by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        have hΩx :=
          (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
        filter_upwards [hΩx, hf₀_vol] with y hyΩ hyf
        dsimp only [Function.comp_apply] at hyΩ; rw [hyΩ, hyf]
      simp_rw [hcongr_in]
      have hK : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖Ω₀ (p.1 - p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) - α) * f₀ p.2‖ₑ) :=
        (((hΩ₀_meas.comp (measurable_fst.sub measurable_snd)).div
          ((measurable_norm.comp (measurable_fst.sub measurable_snd)).pow_const _)).mul
          (hf₀_meas.comp measurable_snd)).eNorm
      exact (hK.lintegral_prod_right'.pow_const ℓ).aemeasurable.restrict
    filter_upwards [ae_lt_top' hmeas_inner hpow_lt.ne] with x hx
    have hfin_int : ∫⁻ y in Metric.ball x₀ (4 * r),
        ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume < ∞ := by
      by_contra hge; rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.top_rpow_of_pos hℓ0] at hx; exact lt_irrefl ∞ hx
    have hΩx := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
    have hmeas_y : AEStronglyMeasurable
        (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y)
        (volume.restrict (Metric.ball x₀ (4 * r))) := by
      have hm : Measurable (fun y ↦ Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f₀ y) :=
        (((hΩ₀_meas.comp ((measurable_const (a := x)).sub measurable_id)).div
          ((measurable_norm.comp ((measurable_const (a := x)).sub measurable_id)).pow_const _)).mul
          hf₀_meas)
      refine (hm.aestronglyMeasurable.congr ?_).restrict
      filter_upwards [hΩx, hf₀_vol] with y hyΩ hyf
      dsimp only [Function.comp_apply] at hyΩ; rw [hyΩ, hyf]
    exact ⟨hmeas_y, hfin_int⟩
  have hg₁_pw : ∀ x, ‖g₁ x‖ₑ ≤ ∫⁻ y in Metric.ball x₀ (4 * r),
      ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y‖ₑ ∂volume := fun x ↦
    eNorm_integral_le_lintegral_eNorm _
  have hg₁_norm_le : (∫⁻ x in B, ‖g₁ x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
      ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
        ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
        ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume :=
    (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_ball fun x _ ↦
      ENNReal.rpow_le_rpow (hg₁_pw x) hℓ0.le) (one_div_nonneg.mpr hℓ0.le)).trans hbound
  have hg₁_memLp : MemLp g₁ (ENNReal.ofReal ℓ) (volume.restrict B) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top
        hg₁_sm.aestronglyMeasurable.restrict,
      ENNReal.toReal_ofReal hℓ0.le]
    exact hg₁_norm_le.trans_lt hRHS_lt
  have _ : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, measure_ball_lt_top]⟩
  have hg₁_int : IntegrableOn g₁ B volume :=
    hg₁_memLp.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hℓ1)
  have hosc := setLAverage_rpow_sub_average_le hn hℓ1 x₀ hr hg₁_sm.aestronglyMeasurable.restrict
  have hvol_eq : volume B = ENNReal.ofReal (r ^ n * v₁) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
      show volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal v₁ by
        simp [v₁, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
      ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
  have hn0 : (0 : ℝ) < n := hα0.trans hαn
  have hrv_pos : 0 < r ^ n * v₁ := mul_pos (pow_pos hr n) hv₁_pos
  have hvol_pow : (volume B) ^ (-(1 / ℓ)) *
      ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) =
      ENNReal.ofReal (v₁ ^ (1 - α / (n : ℝ) - 1 / ℓ)) *
        (volume B) ^ (α / (n : ℝ) - 1) := by
    rw [hvol_eq, ENNReal.ofReal_rpow_of_pos hrv_pos, ENNReal.ofReal_rpow_of_pos hrv_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hrv_pos.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hv₁_pos.le _)]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hr.le n) hv₁_pos.le,
      Real.mul_rpow (pow_nonneg hr.le n) hv₁_pos.le, ← Real.rpow_natCast r n,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
    have hexp_r : (n : ℝ) * -(1 / ℓ) + ((n : ℝ) / ℓ - ((n : ℝ) - α)) =
        (n : ℝ) * (α / (n : ℝ) - 1) := by field_simp [hn0.ne', hℓ0.ne']; ring
    have hexp_v : 1 - α / (n : ℝ) - 1 / ℓ + (α / (n : ℝ) - 1) = -(1 / ℓ) := by ring
    calc r ^ ((n : ℝ) * -(1 / ℓ)) * v₁ ^ (-(1 / ℓ)) * r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))
        = (r ^ ((n : ℝ) * -(1 / ℓ)) * r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) * v₁ ^ (-(1 / ℓ)) := by
          ring
      _ = r ^ ((n : ℝ) * (α / (n : ℝ) - 1)) * v₁ ^ (-(1 / ℓ)) := by
          rw [← Real.rpow_add hr, hexp_r]
      _ = v₁ ^ (1 - α / (n : ℝ) - 1 / ℓ) * (r ^ ((n : ℝ) * (α / (n : ℝ) - 1)) *
            v₁ ^ (α / (n : ℝ) - 1)) := by
          rw [mul_left_comm, ← Real.rpow_add hv₁_pos, hexp_v]
  refine ⟨hae_int, hg₁_memLp, hg₁_int, ?_⟩
  calc (⨍⁻ x in B, ‖g₁ x - ⨍ y in B, g₁ y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ)
      ≤ 2 * (volume B) ^ (-(1 / ℓ)) * (∫⁻ x in B, ‖g₁ x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := hosc
    _ ≤ 2 * (volume B) ^ (-(1 / ℓ)) *
          (ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
            ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α))) *
            ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) := by gcongr
    _ = 2 * ENNReal.ofReal C₁ * eLpNorm Ω s (sphereMeasure n) *
          ((volume B) ^ (-(1 / ℓ)) * ENNReal.ofReal (r ^ ((n : ℝ) / ℓ - ((n : ℝ) - α)))) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume := by ring
    _ = ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) * (volume B) ^ (α / (n : ℝ) - 1) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume := by
        rw [hvol_pow]
        have hC_eq : ENNReal.ofReal C_loc =
            (2 : ℝ≥0∞) * ENNReal.ofReal C₁ * ENNReal.ofReal (v₁ ^ (1 - α / (n : ℝ) - 1 / ℓ)) := by
          dsimp only [C_loc]
          rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC₁.le),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [hC_eq]; ring

/-! ### 3. Dyadic Tail Bound and Global Well-Definedness of $\widetilde{T}_{\Omega,\alpha} f$ -/

/-- Dyadic tail sum controlling the exterior oscillation and convergence of
$\widetilde{T}_{\Omega,\alpha} f$ on $B(x_0, r)$. -/
noncomputable def dyadicTailSum {n : ℕ} (α β : ℝ) (s : ℝ≥0∞)
    (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ≥0∞ :=
  ∑' j : {j : ℕ // 2 ≤ j},
    eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
    ENNReal.ofReal ((2 ^ j.1 * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
    (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
      2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) *
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
          rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume)

/-- Definitional unfolding of `dyadicTailSum`. -/
theorem dyadicTailSum_def {n : ℕ} (α β : ℝ) (s : ℝ≥0∞)
    (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    dyadicTailSum α β s Ω f x₀ r =
      ∑' j : {j : ℕ // 2 ≤ j},
        eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
          (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
        ENNReal.ofReal ((2 ^ j.1 * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) *
            ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
              rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by rfl

private theorem compl_four_ball_eq_iUnion {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    (Metric.ball x₀ (4 * r))ᶜ =
      ⋃ j : {j : ℕ // 2 ≤ j},
        (Metric.ball x₀ (2 ^ (j.1 + 1) * r) \ Metric.ball x₀ (2 ^ j.1 * r)) := by
  ext z
  simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, Set.mem_iUnion,
    Set.mem_sdiff, Subtype.exists]
  constructor
  · intro hz
    have hex : ∃ k : ℕ, ‖z - x₀‖ < 2 ^ k * r := by
      obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (‖z - x₀‖ / r) one_lt_two
      exact ⟨k₀, (div_lt_iff₀ hr).mp hk₀⟩
    classical
    let k := Nat.find hex
    have hk_spec : ‖z - x₀‖ < 2 ^ k * r := Nat.find_spec hex
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk2 : 2 ^ k * r ≤ 4 * r := by
        have hpow : (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith
    refine ⟨k - 1, by omega, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (by omega)]
    · exact not_lt.mp (Nat.find_min hex (by omega : k - 1 < k))
  · rintro ⟨j, hj, _, hge⟩
    have h4 : 4 * r ≤ 2 ^ j * r := by
      have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
      nlinarith
    linarith

private theorem eLpNorm_conj_ball_lt_top_of_dyadicTailSum_lt_top {n : ℕ} {α β : ℝ} {s : ℝ≥0∞}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (htail : dyadicTailSum α β s Ω f x₀ r < ∞) :
    eLpNorm f (ENNReal.ofReal s.conjExponent.toReal) (volume.restrict (Metric.ball x₀ (8 * r))) <
      ∞ := by
  let j₂ : {j : ℕ // 2 ≤ j} := ⟨2, le_rfl⟩
  have hterm_le :
      eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
          (volume.restrict (Metric.ball x₀ (2 ^ (j₂.1 + 1) * r))) *
        ENNReal.ofReal ((2 ^ j₂.1 * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j₂.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j₂.1 : ℝ) * β)) *
            ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
              rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) ≤
        dyadicTailSum α β s Ω f x₀ r := by
    rw [dyadicTailSum_def]
    exact le_tsum (fun j : {j : ℕ // 2 ≤ j} ↦
      eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
          (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
        ENNReal.ofReal ((2 ^ j.1 * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) *
            ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
              rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume)) j₂
  have hterm_lt := hterm_le.trans_lt htail
  have hpow_pos : 0 < ENNReal.ofReal ((2 ^ j₂.1 * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hhalf_pos : 0 < ENNReal.ofReal ((1 : ℝ) / 2 ^ (j₂.1 - 1)) +
      2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j₂.1 : ℝ) * β)) *
        ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
          rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) le_self_add
  have h8 : (2 : ℝ) ^ (j₂.1 + 1) * r = 8 * r := by dsimp only [j₂]; norm_num
  rw [← h8]
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_mul hpow_pos.ne', ENNReal.top_mul hhalf_pos.ne'] at hterm_lt
  exact lt_irrefl ∞ hterm_lt

private theorem cutoff_kernel_integrableOn_ball {n : ℕ} {α : ℝ} {s : ℝ≥0∞}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hs : 1 < s)
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n))
    (hf_meas : AEStronglyMeasurable f volume)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hf_ball : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball x₀ R)) < ∞) :
    IntegrableOn
      (fun y ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
        (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y * f y)
      (Metric.ball x₀ R) volume := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ_homog.exists_measurable_ae_eq hn hΩ_lp.aestronglyMeasurable
  let Kcut : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α))
  let Kcut₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω₀ (-z) / ‖z‖ ^ ((n : ℝ) - α))
  have hΩ_neg : (fun z : EuclideanSpace ℝ (Fin n) ↦ Ω (-z)) =ᵐ[volume] fun z ↦ Ω₀ (-z) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
  have hK_ae : Kcut =ᵐ[volume] Kcut₀ := by
    filter_upwards [hΩ_neg] with z hz
    dsimp only [Kcut, Kcut₀]
    by_cases hzm : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
    · simp only [Set.indicator_of_mem hzm, hz]
    · simp only [Set.indicator_of_notMem hzm]
  have hK_meas : AEStronglyMeasurable Kcut (volume.restrict (Metric.ball x₀ R)) := by
    have h0 : Measurable Kcut₀ :=
      ((hΩ₀_meas.comp measurable_neg).div (measurable_norm.pow_const _)).indicator
        measurableSet_ball.compl
    exact (h0.aestronglyMeasurable.congr hK_ae.symm).restrict
  have hball_sub : Metric.ball x₀ R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x₀‖ + R) :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hz' : ‖z - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < ‖x₀‖ + R := by linarith
  have hK_eLp : eLpNorm Kcut s (volume.restrict (Metric.ball x₀ R)) < ∞ := by
    have hK_le : eLpNorm Kcut s (volume.restrict (Metric.ball x₀ R)) ≤
        eLpNorm (fun z ↦ Ω (-z)) s (volume.restrict (Metric.ball 0 (‖x₀‖ + R))) := by
      refine (eLpNorm_mono_ae hK_meas (Filter.Eventually.of_forall fun z ↦ ?_)).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hball_sub le_rfl))
      dsimp only [Kcut]
      by_cases hzm : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
      · rw [Set.indicator_of_mem hzm, norm_div]
        have hz1 : 1 ≤ ‖z‖ := by
          simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hzm
        have hpow1 : 1 ≤ ‖z‖ ^ ((n : ℝ) - α) := Real.one_le_rpow hz1 (sub_pos.mpr hαn).le
        rw [Real.norm_of_nonneg (zero_le_one.trans hpow1)]
        exact div_le_self (norm_nonneg _) hpow1
      · rw [Set.indicator_of_notMem hzm, norm_zero]; exact norm_nonneg _
    have hpre_neg : (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball 0 (‖x₀‖ + R) = Metric.ball 0 (‖x₀‖ + R) := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    have hneg_eq : eLpNorm (fun z ↦ Ω (-z)) s (volume.restrict (Metric.ball 0 (‖x₀‖ + R))) =
        eLpNorm Ω s (volume.restrict (Metric.ball 0 (‖x₀‖ + R))) := by
      have hmp := (Measure.measurePreserving_neg
          (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict_preimage
        (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := ‖x₀‖ + R))
      rw [hpre_neg] at hmp
      exact eLpNorm_comp_measurePreserving
        (AEStronglyMeasurable.aestronglyMeasurable_volume_of_isHomogeneousDegZero
          hn hΩ_homog hΩ_lp.aestronglyMeasurable).restrict hmp
    refine hK_le.trans_lt (hneg_eq ▸ ?_)
    refine (eLpNorm_ball_of_isHomogeneousDegZero_le hn hs.le hΩ_homog hΩ_lp.aestronglyMeasurable
      (by positivity)).trans_lt ?_
    exact ENNReal.mul_lt_top hΩ_lp.eLpNorm_lt_top ENNReal.ofReal_lt_top
  refine ⟨hK_meas.mul hf_meas.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm_conj hs hK_meas hf_meas.restrict).trans_lt ?_
  exact ENNReal.mul_lt_top hK_eLp hf_ball

private theorem outerKernel_in_ball_integrableOn {n : ℕ} {α : ℝ} {s : ℝ≥0∞}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hs : 1 < s)
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n))
    (hf_meas : AEStronglyMeasurable f volume)
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hx : x ∈ Metric.ball x₀ r) (hx_R : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (hf_ball : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R))) < ∞) :
    IntegrableOn (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y)
      ((Metric.ball x₀ (4 * r))ᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R)) volume := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let S_in : Set (EuclideanSpace ℝ (Fin n)) :=
    (Metric.ball x₀ (4 * r))ᶜ ∩ Metric.ball 0 (4 * R)
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ_homog.exists_measurable_ae_eq hn hΩ_lp.aestronglyMeasurable
  have hΩx := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
  have hK_meas : AEStronglyMeasurable
      (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) (volume.restrict S_in) := by
    have hm : Measurable (fun y ↦ Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) :=
      (hΩ₀_meas.comp (measurable_const.sub measurable_id)).div
        ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _)
    refine (hm.aestronglyMeasurable.congr ?_).restrict
    filter_upwards [hΩx] with y hy
    dsimp only [Function.comp_apply] at hy; rw [hy]
  have hf_S : AEStronglyMeasurable f (volume.restrict S_in) := hf_meas.restrict
  have hΩ_ball5 : eLpNorm (fun y ↦ Ω (x - y)) s (volume.restrict S_in) < ∞ := by
    have hS_sub : S_in ⊆ (fun y ↦ x - y) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 * R) :=
      fun y hy ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have hy4 : ‖y‖ < 4 * R := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
        have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx_R
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < 5 * R := by linarith
    have hmp := (volume.measurePreserving_sub_left x).restrict_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 5 * R))
    have hΩ_vol_meas : AEStronglyMeasurable Ω volume :=
      AEStronglyMeasurable.aestronglyMeasurable_volume_of_isHomogeneousDegZero
        hn hΩ_homog hΩ_lp.aestronglyMeasurable
    calc eLpNorm (fun y ↦ Ω (x - y)) s (volume.restrict S_in)
        ≤ eLpNorm (fun y ↦ Ω (x - y)) s
            (volume.restrict ((fun y ↦ x - y) ⁻¹' Metric.ball 0 (5 * R))) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hS_sub le_rfl)
      _ = eLpNorm Ω s (volume.restrict (Metric.ball 0 (5 * R))) :=
          eLpNorm_comp_measurePreserving hΩ_vol_meas.restrict hmp
      _ ≤ eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal ((5 * R) ^ ((n : ℝ) / s.toReal)) :=
          eLpNorm_ball_of_isHomogeneousDegZero_le hn hs.le hΩ_homog hΩ_lp.aestronglyMeasurable
            (by positivity)
      _ < ∞ := ENNReal.mul_lt_top hΩ_lp.eLpNorm_lt_top ENNReal.ofReal_lt_top
  let c : ℝ := (3 * r) ^ (-((n : ℝ) - α))
  have hc_nonneg : 0 ≤ c := by positivity
  have hK_eLp : eLpNorm (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) s
      (volume.restrict S_in) < ∞ := by
    have hS_meas : MeasurableSet S_in := measurableSet_ball.compl.inter measurableSet_ball
    have hle : eLpNorm (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) s (volume.restrict S_in) ≤
        ENNReal.ofReal c * eLpNorm (fun y ↦ Ω (x - y)) s (volume.restrict S_in) := by
      have hpw : ∀ y ∈ S_in, ‖Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)‖ ≤ c * ‖Ω (x - y)‖ := by
        intro y hy
        have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hy4 : 4 * r ≤ ‖y - x₀‖ := by
          simpa [S_in, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hy.1
        have hxy : 3 * r ≤ ‖x - y‖ := by
          have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
            calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
              _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          rw [norm_sub_rev y x] at htri; linarith
        have hden : (3 * r) ^ ((n : ℝ) - α) ≤ ‖x - y‖ ^ ((n : ℝ) - α) :=
          Real.rpow_le_rpow (by positivity) hxy (sub_pos.mpr hαn).le
        rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv,
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa only [c, Real.rpow_neg (by positivity : 0 ≤ 3 * r)] using
          inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hden
      have hmono : eLpNorm (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α)) s
            (volume.restrict S_in) ≤
          eLpNorm (c • fun y ↦ Ω (x - y)) s (volume.restrict S_in) := by
        refine eLpNorm_mono_ae hK_meas ?_
        filter_upwards [ae_restrict_mem hS_meas] with y hy
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hc_nonneg]
        exact hpw y hy
      refine hmono.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_nonneg]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_ball5)
  have hf_eLp : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal) (volume.restrict S_in) < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_right le_rfl)).trans_lt hf_ball
  refine ⟨hK_meas.mul hf_S, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm_conj hs hK_meas hf_S).trans_lt
    (ENNReal.mul_lt_top hK_eLp hf_eLp)

private theorem outerKernel_tail_integrable_and_diff_le {n : ℕ} {α β : ℝ} {s : ℝ≥0∞}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hs : 1 < s) (hβ0 : 0 < β) :
    ∃ C_ker : ℝ, 0 < C_ker ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), LocallyIntegrable f volume →
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r → dyadicTailSum α β s Ω f x₀ r < ∞) →
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
            ∫⁻ z in (Metric.ball x₀ (4 * r))ᶜ,
              ‖(Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
                Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) * f z‖ₑ ∂volume ≤
              ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r) ∧
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          ∀ x ∈ Metric.ball x₀ r,
            IntegrableOn (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
              (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
                (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y)
              (Metric.ball x₀ (4 * r))ᶜ volume) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C_ker, hC_ker, hdyad⟩ := exists_eLpNorm_kernel_sub_dyadicAnnulus_le hα0 hαn hΩ hs hβ0
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ.1.exists_measurable_ae_eq hn hΩ.2.1.aestronglyMeasurable
  refine ⟨C_ker, hC_ker, fun f hf_loc htail_all ↦ ?_⟩
  have hdiff_bound : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        ∫⁻ z in (Metric.ball x₀ (4 * r))ᶜ,
          ‖(Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
            Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) * f z‖ₑ ∂volume ≤
          ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r := by
    intro x₀ r hr x hx y hy
    rw [compl_four_ball_eq_iUnion x₀ hr]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [dyadicTailSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ⟨j, hj⟩ ↦ ?_
    let A_j := Metric.ball x₀ (2 ^ (j + 1) * r) \ Metric.ball x₀ (2 ^ j * r)
    have hdiff_meas : AEStronglyMeasurable
        (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α))
        (volume.restrict A_j) := by
      have hΩx :=
        (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
      have hΩy :=
        (volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
      have hm0 : Measurable (fun z ↦
          Ω₀ (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω₀ (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) :=
        ((hΩ₀_meas.comp (measurable_const.sub measurable_id)).div
          ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _)).sub
          ((hΩ₀_meas.comp (measurable_const.sub measurable_id)).div
            ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _))
      refine (hm0.aestronglyMeasurable.congr ?_).restrict
      filter_upwards [hΩx, hΩy] with z hzx hzy
      dsimp only [Function.comp_apply] at hzx hzy; rw [hzx, hzy]
    have hhold := lintegral_enorm_mul_le_eLpNorm_mul_eLpNorm_conj hs hdiff_meas
      hf_loc.aestronglyMeasurable.restrict
    have hf_mono : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal) (volume.restrict A_j) ≤
        eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
          (volume.restrict (Metric.ball x₀ (2 ^ (j + 1) * r))) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono Set.sdiff_subset le_rfl)
    have hker_j := hdyad x₀ hr x hx y hy hj
    have hx_sub : Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)) ⊆
        Set.Ioo (0 : ℝ) 1 := fun δ hδ ↦ by
      have hx_lt : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h4 : (4 : ℝ) ≤ 2 ^ j := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
      have hdiv : ‖x - x₀‖ / (2 ^ j * r) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact ⟨lt_of_le_of_lt (by positivity) hδ.1, hδ.2.trans hdiv⟩
    have hy_sub : Set.Ioo (‖y - x₀‖ / (2 ^ (j + 1) * r)) (‖y - x₀‖ / (2 ^ j * r)) ⊆
        Set.Ioo (0 : ℝ) 1 := fun δ hδ ↦ by
      have hy_lt : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h4 : (4 : ℝ) ≤ 2 ^ j := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
      have hdiv : ‖y - x₀‖ / (2 ^ j * r) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact ⟨lt_of_le_of_lt (by positivity) hδ.1, hδ.2.trans hdiv⟩
    have hIx := lintegral_mono_set (μ := volume) (f := fun δ ↦
        rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β))) hx_sub
    have hIy := lintegral_mono_set (μ := volume) (f := fun δ ↦
        rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β))) hy_sub
    have hker_simp : eLpNorm (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
          Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) s (volume.restrict A_j) ≤
        ENNReal.ofReal C_ker *
          ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
            2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
              ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
                rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
      refine hker_j.trans ?_
      have hsum :
          ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
              ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                (∫⁻ δ in Set.Ioo (‖x - x₀‖ / (2 ^ (j + 1) * r)) (‖x - x₀‖ / (2 ^ j * r)),
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) +
              ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                (∫⁻ δ in Set.Ioo (‖y - x₀‖ / (2 ^ (j + 1) * r)) (‖y - x₀‖ / (2 ^ j * r)),
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) ≤
            ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume := by
        calc _ ≤ ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
              ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                (∫⁻ δ in Set.Ioo (0 : ℝ) 1,
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) +
              ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                (∫⁻ δ in Set.Ioo (0 : ℝ) 1,
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume) := by
              gcongr
          _ = _ := by ring
      gcongr
    calc ∫⁻ z in A_j, ‖(Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
            Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) * f z‖ₑ ∂volume
        ≤ eLpNorm (fun z ↦ Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
              Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) s (volume.restrict A_j) *
            eLpNorm f (ENNReal.ofReal s.conjExponent.toReal) (volume.restrict A_j) := hhold
      _ ≤ (ENNReal.ofReal C_ker *
            ENNReal.ofReal ((2 ^ j * r) ^ ((n : ℝ) / s.toReal - ((n : ℝ) - α))) *
            (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j : ℝ) * β)) *
                ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
                  rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume)) *
          eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
            (volume.restrict (Metric.ball x₀ (2 ^ (j + 1) * r))) := by gcongr
      _ = _ := by ring
  refine ⟨hdiff_bound, fun x₀ r hr x hx ↦ ?_⟩
  let R₁ : ℝ := max (‖x‖ + 1) 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₁_ge1 : 1 ≤ R₁ := le_max_right _ _
  have hx_R₁ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (lt_add_one ‖x‖) (le_max_left _ _)
  have h0_R₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
    rwa [Metric.mem_ball, dist_zero_right, norm_zero]
  have hf_ball4R₁ : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁))) < ∞ := by
    have h8 : 8 * (R₁ / 2) = 4 * R₁ := by ring
    rw [← h8]
    exact eLpNorm_conj_ball_lt_top_of_dyadicTailSum_lt_top (half_pos hR₁_pos)
      (htail_all 0 (half_pos hR₁_pos))
  let Kcut : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α))
  let g_mod : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y
  have hΩ_neg : (fun z : EuclideanSpace ℝ (Fin n) ↦ Ω (-z)) =ᵐ[volume] fun z ↦ Ω₀ (-z) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
  have hΩx := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
  have hg_meas : AEStronglyMeasurable g_mod volume := by
    let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := hf_loc.aestronglyMeasurable.aemeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf_loc.aestronglyMeasurable.aemeasurable.measurable_mk
    have hf₀_vol : f₀ =ᵐ[volume] f := hf_loc.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
    let Kcut₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
        (fun z ↦ Ω₀ (-z) / ‖z‖ ^ ((n : ℝ) - α))
    have hm0 : Measurable (fun y ↦
        (Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut₀ y) * f₀ y) :=
      (((hΩ₀_meas.comp (measurable_const.sub measurable_id)).div
        ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _)).sub
        (((hΩ₀_meas.comp measurable_neg).div (measurable_norm.pow_const _)).indicator
          measurableSet_ball.compl)).mul hf₀_meas
    refine hm0.aestronglyMeasurable.congr ?_
    filter_upwards [hΩx, hΩ_neg, hf₀_vol] with y hyx hyneg hyf
    dsimp only [Function.comp_apply] at hyx
    have hKeq : Kcut₀ y = Kcut y := by
      dsimp only [Kcut₀, Kcut]
      by_cases hy1 : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
      · simp only [Set.indicator_of_mem hy1]; rw [hyneg]
      · simp only [Set.indicator_of_notMem hy1]
    dsimp only [g_mod]; rw [hyx, hKeq, hyf]
  have hint_in : IntegrableOn g_mod
      ((Metric.ball x₀ (4 * r))ᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁)) volume := by
    have h1 := outerKernel_in_ball_integrableOn hα0 hαn hs hΩ.1 hΩ.2.1
      hf_loc.aestronglyMeasurable hr hR₁_pos hx hx_R₁ hf_ball4R₁
    have h2 : IntegrableOn (fun y ↦ Kcut y * f y)
        ((Metric.ball x₀ (4 * r))ᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁)) volume :=
      (cutoff_kernel_integrableOn_ball hα0 hαn hs hΩ.1 hΩ.2.1 hf_loc.aestronglyMeasurable
        (by positivity) hf_ball4R₁).mono_set Set.inter_subset_right
    have hsub : (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) -
        (fun y ↦ Kcut y * f y) = g_mod := by
      ext y; dsimp only [Pi.sub_apply, g_mod]; ring
    exact hsub ▸ h1.sub h2
  have hint_out : IntegrableOn g_mod
      ((Metric.ball x₀ (4 * r))ᶜ ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁))ᶜ)
      volume := by
    have hdiff_lt : ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁))ᶜ,
        ‖(Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
          Ω (0 - z) / ‖0 - z‖ ^ ((n : ℝ) - α)) * f z‖ₑ ∂volume < ∞ :=
      (hdiff_bound 0 hR₁_pos x hx_R₁ 0 h0_R₁).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htail_all 0 hR₁_pos))
    have hcongr_out :
        (fun z ↦ ‖g_mod z‖ₑ) =ᶠ[ae (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
          (4 * R₁))ᶜ)]
        fun z ↦ ‖(Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) -
          Ω (0 - z) / ‖0 - z‖ ^ ((n : ℝ) - α)) * f z‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
      have hz1 : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz ⊢
        linarith
      dsimp only [g_mod, Kcut]
      rw [Set.indicator_of_mem hz1, zero_sub, norm_neg]
    refine IntegrableOn.mono_set
      (t := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁))ᶜ) ?_ Set.inter_subset_right
    refine ⟨hg_meas.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hcongr_out]
    exact hdiff_lt
  have hunion : (Metric.ball x₀ (4 * r))ᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁) ∪
      (Metric.ball x₀ (4 * r))ᶜ ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R₁))ᶜ =
      (Metric.ball x₀ (4 * r))ᶜ := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  exact hunion ▸ (hint_in.union hint_out)

/-! ### 4. Global Well-Definedness, Oscillation of $\widetilde{T}_{\Omega,\alpha}$, Support -/

private lemma setLAverage_rpow_add_le {n : ℕ} (hn : 1 ≤ n) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (_hr : 0 < r)
    (hu : AEStronglyMeasurable u (volume.restrict (Metric.ball x₀ r)))
    (hv : AEStronglyMeasurable v (volume.restrict (Metric.ball x₀ r))) :
    (⨍⁻ x in Metric.ball x₀ r, ‖u x + v x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤
      (⨍⁻ x in Metric.ball x₀ r, ‖u x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) +
      (⨍⁻ x in Metric.ball x₀ r, ‖v x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let B := Metric.ball x₀ r
  let μ := volume.restrict B
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hℓ_ne0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ0).ne'
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hℓ
  have hadd := eLpNorm_add_le (f := u) (g := v) (p := ENNReal.ofReal ℓ) (μ := μ) h1_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top (hu.add hv),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hℓ_ne0 ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal hℓ0.le] at hadd
  have hm := mul_le_mul_right hadd ((volume B) ^ (-(1 / ℓ)))
  have hconv : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (⨍⁻ x in B, ‖f x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) =
        (volume B) ^ (-(1 / ℓ)) * (∫⁻ x in B, ‖f x‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := fun f ↦ by
    rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (one_div_nonneg.mpr hℓ0.le),
      ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg]
  rw [mul_add] at hm
  simp_rw [Pi.add_apply] at hm
  rw [← hconv (fun x ↦ u x + v x), ← hconv u, ← hconv v] at hm
  exact hm

/-- Global a.e. integrability, local integrability, and unified ball $L^\ell$ oscillation estimate
for the modified homogeneous fractional integral operator $\widetilde{T}_{\Omega,\alpha} f$, with
constants independent of $f$, $x_0$, and $r$. -/
theorem modifiedHomogFracIntegral_wellDefined_and_ball_oscillation {n : ℕ} {α β ℓ : ℝ}
    {s : ℝ≥0∞} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs_ker : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hβ0 : 0 < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) :
    ∃ C_loc C_ker : ℝ, 0 < C_loc ∧ 0 < C_ker ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), LocallyIntegrable f volume →
        (∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r → dyadicTailSum α β s Ω f x₀ r < ∞) →
        (∀ᵐ x ∂volume, Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
            (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y) volume) ∧
        LocallyIntegrable (modifiedHomogFracIntegral Ω α f) volume ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          (⨍⁻ x in Metric.ball x₀ r,
              ‖modifiedHomogFracIntegral Ω α f x -
                ⨍ y in Metric.ball x₀ r, modifiedHomogFracIntegral Ω α f y ∂volume‖ₑ ^ ℓ
              ∂volume) ^ (1 / ℓ) ≤
            ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
              ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume +
            ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hs : 1 < s :=
    (ENNReal.one_lt_ofReal.mpr ((one_lt_div hsub_pos).mpr (by linarith))).trans_le hs_ker
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  obtain ⟨C_loc, hC_loc, hloc_osc⟩ :=
    localKernel_ball_oscillation_le hα0 hαn hℓ1 hℓn hs_ker hΩ.1 hΩ.2.1
  obtain ⟨C_ker, hC_ker, htail_est⟩ :=
    outerKernel_tail_integrable_and_diff_le hα0 hαn hΩ hs hβ0
  obtain ⟨Ω₀, hΩ₀_meas, _, _, hΩ₀_vol⟩ :=
    hΩ.1.exists_measurable_ae_eq hn hΩ.2.1.aestronglyMeasurable
  refine ⟨C_loc, C_ker, hC_loc, hC_ker, fun f hf_loc htail_all ↦ ?_⟩
  obtain ⟨hdiff_bound, houter_int⟩ := htail_est f hf_loc htail_all
  let Kcut : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α))
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := hf_loc.aestronglyMeasurable.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_loc.aestronglyMeasurable.aemeasurable.measurable_mk
  have hf₀_vol : f₀ =ᵐ[volume] f := hf_loc.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  let Kcut₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω₀ (-z) / ‖z‖ ^ ((n : ℝ) - α))
  have hΩ_neg : (fun z : EuclideanSpace ℝ (Fin n) ↦ Ω (-z)) =ᵐ[volume] fun z ↦ Ω₀ (-z) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
  have hKcut_int : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ Kcut y * f y) (Metric.ball x₀ (4 * r)) volume := by
    intro x₀ r hr
    have h8 : 8 * (r / 2) = 4 * r := by ring
    have hf_ball := eLpNorm_conj_ball_lt_top_of_dyadicTailSum_lt_top (half_pos hr)
      (htail_all x₀ (half_pos hr))
    rw [h8] at hf_ball
    exact cutoff_kernel_integrableOn_ball hα0 hαn hs hΩ.1 hΩ.2.1 hf_loc.aestronglyMeasurable
      (by positivity) hf_ball
  have hae_ball : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
        Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y) volume := by
    intro x₀ r hr
    obtain ⟨hae_loc, _⟩ := hloc_osc f hf_loc x₀ hr
    filter_upwards [hae_loc, ae_restrict_mem measurableSet_ball] with x hx_loc hx_mem
    have hin : IntegrableOn (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y)
        (Metric.ball x₀ (4 * r)) volume := by
      have hsub : (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) -
          (fun y ↦ Kcut y * f y) =
          fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y := by
        ext y; dsimp only [Pi.sub_apply]; ring
      exact hsub ▸ hx_loc.sub (hKcut_int x₀ hr)
    have hout : IntegrableOn (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y)
        (Metric.ball x₀ (4 * r))ᶜ volume := houter_int x₀ hr x hx_mem
    exact integrableOn_univ.mp (Set.union_compl_self (Metric.ball x₀ (4 * r)) ▸ hin.union hout)
  have hae_global : ∀ᵐ x ∂volume,
      Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y) volume := by
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ¬ Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y) volume}
    have hcov : (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr
        (let ⟨k, hk⟩ := exists_nat_gt ‖x‖
        ⟨k, by simpa only [Metric.mem_ball, dist_zero_right] using hk.trans (lt_add_one _)⟩)
    rw [ae_iff]; change volume S = 0
    rw [show S = ⋃ k : ℕ, S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) by
      rw [← Set.inter_iUnion, hcov, Set.inter_univ]]
    refine measure_iUnion_null fun k ↦ ?_
    have hk_null : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))) S =
        0 := ae_iff.mp (hae_ball 0 (by positivity : (0 : ℝ) < (k : ℝ) + 1))
    rwa [Measure.restrict_apply' measurableSet_ball] at hk_null
  have hball_analysis : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      IntegrableOn (modifiedHomogFracIntegral Ω α f) (Metric.ball x₀ r) volume ∧
      (⨍⁻ x in Metric.ball x₀ r,
          ‖modifiedHomogFracIntegral Ω α f x -
            ⨍ y in Metric.ball x₀ r, modifiedHomogFracIntegral Ω α f y ∂volume‖ₑ ^ ℓ ∂volume) ^
          (1 / ℓ) ≤
        ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
          (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume +
        ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r := by
    intro x₀ r hr
    let B := Metric.ball x₀ r
    have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
    have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
    obtain ⟨hae_loc, _, hg₁_int, hg₁_osc⟩ := hloc_osc f hf_loc x₀ hr
    let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      ∫ y in Metric.ball x₀ (4 * r), Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume
    let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      ∫ y in (Metric.ball x₀ (4 * r))ᶜ,
        (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y ∂volume
    let c₀ : ℝ := ∫ y in Metric.ball x₀ (4 * r), Kcut y * f y ∂volume
    have hg₂_eq : ∀ x, g₂ x = ∫ y in (Metric.ball x₀ (4 * r))ᶜ,
        (Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut₀ y) * f₀ y ∂volume := fun x ↦ by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      have hΩx :=
        (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hΩ₀_vol.symm
      filter_upwards [hΩx, hΩ_neg, hf₀_vol] with y hyx hyneg hyf
      dsimp only [Function.comp_apply] at hyx
      have hKeq : Kcut₀ y = Kcut y := by
        dsimp only [Kcut₀, Kcut]
        by_cases hy1 : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
        · simp only [Set.indicator_of_mem hy1]; rw [hyneg]
        · simp only [Set.indicator_of_notMem hy1]
      rw [hyx, hKeq, hyf]
    have hg₂_sm : StronglyMeasurable g₂ := by
      rw [show g₂ = fun x ↦ ∫ y in (Metric.ball x₀ (4 * r))ᶜ,
          (Ω₀ (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut₀ y) * f₀ y ∂volume from funext hg₂_eq]
      have hK : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (Ω₀ (p.1 - p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) - α) - Kcut₀ p.2) * f₀ p.2) :=
        ((((hΩ₀_meas.comp (measurable_fst.sub measurable_snd)).div
          ((measurable_norm.comp (measurable_fst.sub measurable_snd)).pow_const _)).sub
          (((hΩ₀_meas.comp measurable_neg).div (measurable_norm.pow_const _)).indicator
            measurableSet_ball.compl |>.comp measurable_snd)).mul
          (hf₀_meas.comp measurable_snd)).stronglyMeasurable
      exact hK.integral_prod_right'
    let M : ℝ≥0∞ := ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r
    have hM_lt : M < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htail_all x₀ hr)
    have hg₂_diff : ∀ x ∈ B, ∀ y ∈ B, ‖g₂ x - g₂ y‖ₑ ≤ M := fun x hx y hy ↦ by
      have hx_int := houter_int x₀ hr x hx
      have hy_int := houter_int x₀ hr y hy
      have hsub_eq : g₂ x - g₂ y = ∫ z in (Metric.ball x₀ (4 * r))ᶜ,
          (Ω (x - z) / ‖x - z‖ ^ ((n : ℝ) - α) - Ω (y - z) / ‖y - z‖ ^ ((n : ℝ) - α)) * f z
          ∂volume := by
        dsimp only [g₂]; rw [← integral_sub hx_int hy_int]
        refine integral_congr_ae (ae_restrict_of_ae (.of_forall fun z ↦ ?_)); ring
      rw [hsub_eq]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (hdiff_bound x₀ hr x hx y hy)
    have hg₂_int : IntegrableOn g₂ B volume := by
      have hx₀_mem : x₀ ∈ B := Metric.mem_ball_self hr
      have hbound : ∀ x ∈ B, ‖g₂ x‖ ≤ M.toReal + ‖g₂ x₀‖ := fun x hx ↦ by
        have hle := hg₂_diff x hx x₀ hx₀_mem
        have h1 : ‖g₂ x - g₂ x₀‖ ≤ M.toReal := by
          simpa only [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
            ENNReal.ofReal_toReal hM_lt.ne] using hle
        calc ‖g₂ x‖ = ‖(g₂ x - g₂ x₀) + g₂ x₀‖ := by abel_nf
          _ ≤ ‖g₂ x - g₂ x₀‖ + ‖g₂ x₀‖ := norm_add_le _ _
          _ ≤ M.toReal + ‖g₂ x₀‖ := by linarith
      refine (integrableOn_const (C := M.toReal + ‖g₂ x₀‖) hBtop).mono'
        hg₂_sm.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hbound x hx
    have hTf_ae : modifiedHomogFracIntegral Ω α f =ᵐ[volume.restrict B]
        fun x ↦ (g₁ x + g₂ x) - c₀ := by
      filter_upwards [hae_loc, ae_restrict_mem measurableSet_ball] with x hx_loc hx_mem
      have hK := hKcut_int x₀ hr
      have hin : IntegrableOn (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y)
          (Metric.ball x₀ (4 * r)) volume := by
        have hsub : (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) -
            (fun y ↦ Kcut y * f y) =
            fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y := by
          ext y; dsimp only [Pi.sub_apply]; ring
        exact hsub ▸ hx_loc.sub hK
      have hout := houter_int x₀ hr x hx_mem
      have hfull_int :
          Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y) volume :=
        integrableOn_univ.mp (Set.union_compl_self (Metric.ball x₀ (4 * r)) ▸ hin.union hout)
      rw [modifiedHomogFracIntegral_def]
      change ∫ y, (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y ∂volume = _
      rw [← integral_add_compl (measurableSet_ball (x := x₀) (ε := 4 * r)) hfull_int,
        show ∫ y in Metric.ball x₀ (4 * r),
            (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y ∂volume = g₁ x - c₀ from by
          simpa only [sub_mul] using integral_sub hx_loc hK]
      dsimp only [g₂]; ring
    have hTf_int : IntegrableOn (modifiedHomogFracIntegral Ω α f) B volume := by
      have hc₀_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) B volume :=
        integrableOn_const hBtop
      exact ((hg₁_int.add hg₂_int).sub hc₀_int).congr_fun_ae hTf_ae.symm
    refine ⟨hTf_int, ?_⟩
    have havg_Tf : ⨍ y in B, modifiedHomogFracIntegral Ω α f y ∂volume =
        ((⨍ y in B, g₁ y ∂volume) + ⨍ y in B, g₂ y ∂volume) - c₀ := by
      have h1 : ⨍ y in B, modifiedHomogFracIntegral Ω α f y ∂volume =
          ⨍ y in B, ((g₁ y + g₂ y) - c₀) ∂volume := by
        simp_rw [setAverage_eq, integral_congr_ae hTf_ae]
      have hc₀_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) B volume :=
        integrableOn_const hBtop
      have havg12 : ⨍ y in B, (g₁ y + g₂ y - c₀) ∂volume =
          (⨍ y in B, g₁ y + g₂ y ∂volume) - ⨍ y in B, c₀ ∂volume :=
        average_sub (hg₁_int.add hg₂_int) hc₀_int
      have havg_add : ⨍ y in B, (g₁ y + g₂ y) ∂volume =
          (⨍ y in B, g₁ y ∂volume) + ⨍ y in B, g₂ y ∂volume :=
        average_add hg₁_int hg₂_int
      rw [h1, havg12, havg_add, setAverage_const hB0 hBtop]
    have hsub_ae : (fun x ↦ modifiedHomogFracIntegral Ω α f x -
          ⨍ y in B, modifiedHomogFracIntegral Ω α f y ∂volume) =ᵐ[volume.restrict B]
        fun x ↦ (g₁ x - ⨍ y in B, g₁ y ∂volume) + (g₂ x - ⨍ y in B, g₂ y ∂volume) := by
      filter_upwards [hTf_ae] with x hx
      rw [hx, havg_Tf]; ring
    have hcongr : (⨍⁻ x in B, ‖modifiedHomogFracIntegral Ω α f x -
            ⨍ y in B, modifiedHomogFracIntegral Ω α f y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) =
        (⨍⁻ x in B, ‖(g₁ x - ⨍ y in B, g₁ y ∂volume) +
            (g₂ x - ⨍ y in B, g₂ y ∂volume)‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) := by
      congr 1; refine laverage_congr ?_
      filter_upwards [hsub_ae] with x hx; rw [hx]
    have hg₁_meas : AEStronglyMeasurable (fun x ↦ g₁ x - ⨍ y in B, g₁ y ∂volume)
        (volume.restrict B) := hg₁_int.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hg₂_meas : AEStronglyMeasurable (fun x ↦ g₂ x - ⨍ y in B, g₂ y ∂volume)
        (volume.restrict B) := hg₂_int.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hmink_osc := setLAverage_rpow_add_le hn hℓ1 x₀ hr hg₁_meas hg₂_meas
    have hg₂_osc : (⨍⁻ x in B, ‖g₂ x - ⨍ y in B, g₂ y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ) ≤ M := by
      have hg₂_pw : ∀ x ∈ B, ‖g₂ x - ⨍ y in B, g₂ y ∂volume‖ₑ ≤ M := fun x hx ↦ by
        have hx_const_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ g₂ x) B volume :=
          integrableOn_const hBtop
        have hdiff_avg : g₂ x - ⨍ y in B, g₂ y ∂volume = ⨍ y in B, (g₂ x - g₂ y) ∂volume := by
          simpa only [Pi.sub_apply, setAverage_const hB0 hBtop] using
            (average_sub hx_const_int hg₂_int).symm
        rw [hdiff_avg, setAverage_eq, smul_eq_mul, eNorm_mul,
          Real.eNorm_eq_ofReal (by positivity), measureReal_def,
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBtop), ENNReal.ofReal_toReal hBtop]
        calc (volume B)⁻¹ * ‖∫ y in B, (g₂ x - g₂ y) ∂volume‖ₑ
            ≤ (volume B)⁻¹ * ∫⁻ y in B, ‖g₂ x - g₂ y‖ₑ ∂volume := by
              gcongr; exact eNorm_integral_le_lintegral_eNorm _
          _ = ⨍⁻ y in B, ‖g₂ x - g₂ y‖ₑ ∂volume := by rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          _ ≤ ⨍⁻ _y in B, M ∂volume :=
              laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
                hg₂_diff x hx y hy)
          _ = M := setLAverage_const hB0 hBtop M
      have hpow_le : ⨍⁻ x in B, ‖g₂ x - ⨍ y in B, g₂ y ∂volume‖ₑ ^ ℓ ∂volume ≤ M ^ ℓ := by
        calc ⨍⁻ x in B, ‖g₂ x - ⨍ y in B, g₂ y ∂volume‖ₑ ^ ℓ ∂volume
            ≤ ⨍⁻ _x in B, M ^ ℓ ∂volume :=
              laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
                ENNReal.rpow_le_rpow (hg₂_pw x hx) hℓ0.le)
          _ = M ^ ℓ := setLAverage_const hB0 hBtop _
      calc (⨍⁻ x in B, ‖g₂ x - ⨍ y in B, g₂ y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ)
          ≤ (M ^ ℓ) ^ (1 / ℓ) := ENNReal.rpow_le_rpow hpow_le (one_div_nonneg.mpr hℓ0.le)
        _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hℓ0.ne', ENNReal.rpow_one]
    rw [hcongr]
    exact hmink_osc.trans (add_le_add hg₁_osc hg₂_osc)
  refine ⟨hae_global, ?_, fun x₀ r hr ↦ (hball_analysis x₀ hr).2⟩
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hRsub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact (hball_analysis 0 (lt_max_of_lt_right zero_lt_one)).1.mono_set
    (hRsub.trans (Metric.ball_subset_ball (le_max_left R 1)))

/-- For a boundedly supported function $f$ satisfying local $L^{s'}$ integrability and a.e.
integrability of the modified kernel, the unmodified homogeneous fractional integral
`homogFracIntegral Ω α f` is a.e. well-defined and agrees a.e. with
`modifiedHomogFracIntegral Ω α f + c` for an additive constant `c`. -/
theorem homogFracIntegral_ae_eq_modified_add_const {n : ℕ} {α : ℝ} {s : ℝ≥0∞}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hs : 1 < s)
    (hΩ_homog : IsHomogeneousDegZero Ω) (hΩ_lp : MemLp Ω s (sphereMeasure n))
    (hf_meas : AEStronglyMeasurable f volume)
    {R₀ : ℝ} (hsupp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀, f y = 0)
    (hf_ball : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (max R₀ 1))) < ∞)
    (hae_mod : ∀ᵐ x ∂volume, Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
        (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y) volume) :
    (∀ᵐ x ∂volume,
      Integrable (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) volume) ∧
    ∃ c : ℝ, homogFracIntegral Ω α f =ᵐ[volume]
      fun x ↦ modifiedHomogFracIntegral Ω α f x + c := by
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Kcut : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α))
  have hKcut_on : IntegrableOn (fun y ↦ Kcut y * f y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) volume :=
    cutoff_kernel_integrableOn_ball hα0 hαn hs hΩ_homog hΩ_lp hf_meas hR₁_pos hf_ball
  have hKcut_glob : Integrable (fun y ↦ Kcut y * f y) volume := by
    rw [← integrable_indicator_iff measurableSet_ball] at hKcut_on
    have heq : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁).indicator (fun y ↦ Kcut y * f y) =
        fun y ↦ Kcut y * f y := by
      ext y
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁
      · simp [hy]
      · have hy0 : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
          fun h ↦ hy (Metric.ball_subset_ball (le_max_left R₀ 1) h)
        simp [hy, hsupp y hy0]
    rwa [heq] at hKcut_on
  let c : ℝ := ∫ y, Kcut y * f y ∂volume
  have hae_int : ∀ᵐ x ∂volume,
      Integrable (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) volume := by
    filter_upwards [hae_mod] with x hx
    have hsplit : (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) =
        fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y + Kcut y * f y := by
      ext y; ring
    rw [hsplit]
    exact hx.add hKcut_glob
  refine ⟨hae_int, c, ?_⟩
  filter_upwards [hae_mod] with x hx
  rw [homogFracIntegral_def, modifiedHomogFracIntegral_def]
  change ∫ y, Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y ∂volume =
    (∫ y, (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y ∂volume) + c
  have hsplit : (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) =
      fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) - Kcut y) * f y + Kcut y * f y := by
    ext y; ring
  rw [hsplit, integral_add hx hKcut_glob]

/-- Membership and seminorm equality in $\mathcal{C}^{\gamma,\ell}_\omega$ when $h_1$ agrees
almost everywhere with $h_2 + c$ for a locally integrable $h_2$. -/
theorem memCampanatoRespectWeight_and_seminorm_of_ae_eq_add_const {n : ℕ} (γ : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (ω : EuclideanSpace ℝ (Fin n) → ℝ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hh₂ : LocallyIntegrable h₂ volume) (c : ℝ)
    (hae : h₁ =ᵐ[volume] fun x ↦ h₂ x + c) :
    LocallyIntegrable h₁ volume ∧
    campanatoRespectWeightSeminorm γ ℓ ω h₁ = campanatoRespectWeightSeminorm γ ℓ ω h₂ := by
  have hh₁ : LocallyIntegrable h₁ volume :=
    (hh₂.add (locallyIntegrable_const c)).congr hae.symm
  have hsem : campanatoRespectWeightSeminorm γ ℓ ω h₁ = campanatoRespectWeightSeminorm γ ℓ ω h₂ :=
    (campanatoRespectWeightSeminorm_congr_ae γ ℓ ω hae).trans
      (campanatoRespectWeightSeminorm_add_const γ hℓ ω hh₂ c)
  exact ⟨hh₁, hsem⟩

/-- Membership and seminorm equality in $\mathcal{C}^{\gamma,\ell}(\nu)$ when $h_1$ agrees
almost everywhere with $h_2 + c$ for a locally integrable $h_2$. -/
theorem memWeightedCampanato_and_seminorm_of_ae_eq_add_const {n : ℕ} (γ : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (ν : EuclideanSpace ℝ (Fin n) → ℝ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hh₂ : LocallyIntegrable h₂ volume) (c : ℝ)
    (hae : h₁ =ᵐ[volume] fun x ↦ h₂ x + c) :
    LocallyIntegrable h₁ volume ∧
    weightedCampanatoSeminorm γ ℓ ν h₁ = weightedCampanatoSeminorm γ ℓ ν h₂ := by
  have hh₁ : LocallyIntegrable h₁ volume :=
    (hh₂.add (locallyIntegrable_const c)).congr hae.symm
  have hsem : weightedCampanatoSeminorm γ ℓ ν h₁ = weightedCampanatoSeminorm γ ℓ ν h₂ :=
    (weightedCampanatoSeminorm_congr_ae γ ℓ ν hae).trans
      (weightedCampanatoSeminorm_add_const γ hℓ ν hh₂ c)
  exact ⟨hh₁, hsem⟩

end Papers.arxiv_2510_00426

end
