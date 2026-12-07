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

public import Papers.arxiv_2502_15952.DeepHomogLimit
public import Papers.arxiv_2502_15952.DeepHomogEarly

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stage-2 Exit Estimates for Deep Homogeneous Near-Origin Alignment

Auxiliary alignment-drop and Grönwall norm-difference estimates on `[0, τstar]` used in Stage 2
of Lemma `\label{init_align_Lhm}` from Appendix C of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `deepHomog_stage2_align_exit`: shows the unit-direction inner product `⟪w_*, ‖s_u τstar‖⁻¹ •
  s_u τstar⟫` remains strictly above `1 - γ / 2` on any valid Stage-2 exit time `τstar ≤ Tbar`.
* `deepHomog_stage2_diff_exit`: proves `‖s_u τstar - z₂ τstar‖ < C₁ * dt ^ L * ‖z₂ τstar‖^(L+1)`
  via a constant-exponent `(1 - s / T) ^ μ_pow` Grönwall integrating factor (`μ_pow <
  (L + 1) / (L - 2)`).

## Source correspondence

* `sample.tex`:
  - Eq. `\label{ineq1_Lhm}` (lines 2191–2210): `deepHomog_stage2_align_exit`.
  - Eq. `\label{ineq2_Lhm}` (lines 2211–2258): `deepHomog_stage2_diff_exit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogStage2Exits

variable {d k n : ℕ}

/-- Stage-2 alignment-exit contradiction bound (`ineq1_Lhm`): under the Stage-2 cone and tube
hypotheses on `[0, τstar] ⊆ [0, Tbar]`, `⟪w_*, ‖s_u τstar‖⁻¹ • s_u τstar⟫ > 1 - γ / 2`. -/
theorem deepHomog_stage2_align_exit
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hwstar : ‖wstar‖ = 1) (hΔ : 0 < Δ)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ α_cone β T T_max Tbar dt η_exp dt_max τstar : ℝ}
    (hγ : 0 < γ) (hγ_half : γ ≤ 1 / 2) (hα_pos : 0 < α_cone) (hβ : 0 < β)
    (hT_pos : 0 < T) (hT_up : T ≤ T_max) (hTbar_lt : Tbar < T)
    (hτstar_pos : 0 < τstar) (hτstar_le_Tbar : τstar ≤ Tbar)
    (ha_pos : 0 < dt) (ha_le : dt ≤ dt_max)
    (hη_exp : η_exp = 2 * (L - 2) * L ^ 2 * neuralCorrelation H x y ℓ wstar /
      (2 * L ^ 2 * neuralCorrelation H x y ℓ wstar + Δ))
    (h1mT_bar : 1 - Tbar / T = dt ^ η_exp)
    {s_u z₂ : ℝ → EuclideanSpace ℝ (Fin k)}
    (hsu_ne : ∀ s ∈ Icc 0 τstar, s_u s ≠ 0)
    (hus_cont : ContinuousOn (fun s ↦ ‖s_u s‖⁻¹ • s_u s) (Icc 0 τstar))
    (hsu_deriv : ∀ s ∈ Ico 0 τstar, HasDerivWithinAt s_u
      (∇ (neuralCorrelation H x y ℓ) (s_u s) -
        dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)) (Ici s) s)
    (hcone_clo : ∀ s ∈ Icc 0 τstar, 1 - γ ≤ ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ)
    (hnorm_su_bd : ∀ s ∈ Icc 0 τstar, ‖s_u s‖ ≤ (1 + α_cone) * ‖z₂ s‖)
    (hz₂_norm_le : ∀ s ∈ Ico 0 T, ‖z₂ s‖ ≤ (1 - s / T) ^ (-(1 / (L - 2))))
    (hcone_align : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ (neuralCorrelation H x y ℓ) u⟫_ℝ -
          L * neuralCorrelation H x y ℓ u * ⟪wstar, u⟫_ℝ)
    (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1))
    (hdt_small_align :
      β * (1 + α_cone) ^ (2 * L - 2) * T_max * ((L - 2) / L) *
          dt_max ^ (L * Δ / (2 * L ^ 2 * neuralCorrelation H x y ℓ wstar + Δ)) < γ / 4)
    (h0_align : 1 - γ ^ 2 / 4 < ⟪wstar, ‖s_u 0‖⁻¹ • s_u 0⟫_ℝ) :
    1 - γ / 2 < ⟪wstar, ‖s_u τstar‖⁻¹ • s_u τstar⟫_ℝ := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have h1pα_pos : 0 < 1 + α_cone := by linarith only [hα_pos]
  have hT_max_pos : 0 < T_max := hT_pos.trans_le hT_up
  have hN_pos : 0 < N wstar := hNpos
  have hτstar_lt_T : τstar < T := hτstar_le_Tbar.trans_lt hTbar_lt
  let u_s : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ ‖s_u s‖⁻¹ • s_u s
  let V : ℝ → ℝ := fun s ↦ 1 - ⟪wstar, u_s s⟫_ℝ
  let s_u' : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦
    ∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)
  let V' : ℝ → ℝ := fun s ↦
    -(‖s_u s‖⁻¹ * (⟪wstar, s_u' s⟫_ℝ - ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, s_u' s⟫_ℝ))
  have hV_cont : ContinuousOn V (Icc 0 τstar) :=
    continuousOn_const.sub (continuousOn_const.inner hus_cont)
  have hV_d : ∀ s ∈ Ico 0 τstar, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hinner_d := hasDerivWithinAt_inner_unit_of_hasDerivWithinAt (s' := s_u') hs
      (fun t ht ↦ hsu_ne t (Ico_subset_Icc_self ht)) (hsu_deriv s hs) wstar
    exact hinner_d.const_sub 1
  let c_al : ℝ := β * (1 + α_cone) ^ (2 * L - 2) * dt ^ L
  let h_al : ℝ → ℝ := fun s ↦ c_al * (1 - s / T) ^ (-((2 * L - 2) / (L - 2)))
  have h_al_cont : ContinuousOn h_al (Icc 0 τstar) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub (continuousOn_id.div_const T)) fun s hs ↦ Or.inl ?_)
    have h1 : s < T := hs.2.trans_lt hτstar_lt_T
    have hpos : 0 < 1 - s / T := by rw [sub_pos, div_lt_one hT_pos]; exact h1
    exact hpos.ne'
  have hV_le : ∀ s ∈ Ico 0 τstar, V' s ≤ (0 : ℝ) * V s + h_al s := fun s hs ↦ by
    have hs_icc := Ico_subset_Icc_self hs
    have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans hτstar_lt_T⟩
    have hsu_p : 0 < ‖s_u s‖ := norm_pos_iff.mpr (hsu_ne s hs_icc)
    have hus_norm : ‖u_s s‖ = 1 := by
      dsimp [u_s]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsu_p.le), inv_mul_cancel₀ hsu_p.ne']
    have hcone_s := hcone_align (u_s s) hus_norm (by rw [real_inner_comm]; exact hcone_clo s hs_icc)
    have hsu_eq : s_u s = ‖s_u s‖ • u_s s := by
      dsimp [u_s]; rw [smul_smul, mul_inv_cancel₀ hsu_p.ne', one_smul]
    have hgrad_scale : ∇ N (s_u s) = ‖s_u s‖ ^ (L - 1) • ∇ N (u_s s) := by
      conv_lhs => rw [hsu_eq]
      exact euler_gradient_smul hN_hom hsu_p (u_s s)
    have heul_s : ⟪u_s s, ∇ N (u_s s)⟫_ℝ = L * N (u_s s) :=
      euler_inner_gradient_self hN_hom (neuralCorrelation_differentiable hH x y ℓ _)
    have hmain_part :
        0 ≤ ‖s_u s‖⁻¹ * (⟪wstar, ∇ N (s_u s)⟫_ℝ - ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, ∇ N (s_u s)⟫_ℝ) := by
      have hinner_diff : ⟪wstar, ‖s_u s‖ ^ (L - 1) • ∇ N (u_s s)⟫_ℝ -
            ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, ‖s_u s‖ ^ (L - 1) • ∇ N (u_s s)⟫_ℝ =
          ‖s_u s‖ ^ (L - 1) *
            (⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ) := by
        rw [real_inner_smul_right wstar (∇ N (u_s s)),
          real_inner_smul_right (u_s s) (∇ N (u_s s)), heul_s]
        ring
      have hpow_fac : ‖s_u s‖⁻¹ * (‖s_u s‖ ^ (L - 1) *
          (⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ)) =
          ‖s_u s‖ ^ (L - 2) *
            (⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ) := by
        have hid : ‖s_u s‖⁻¹ * ‖s_u s‖ ^ (L - 1) = ‖s_u s‖ ^ (L - 2) := by
          rw [← Real.rpow_neg_one ‖s_u s‖, ← Real.rpow_add hsu_p]; congr 1; ring
        rw [← mul_assoc, hid]
      have h1 : 0 ≤ ⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ := by
        linarith [mul_nonneg (by linarith only [hΔ] : 0 ≤ Δ / 2) (sq_nonneg ‖u_s s - wstar‖)]
      calc (0 : ℝ) ≤ ‖s_u s‖ ^ (L - 2) *
            (⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ) :=
          mul_nonneg (Real.rpow_nonneg hsu_p.le _) h1
        _ = ‖s_u s‖⁻¹ * (‖s_u s‖ ^ (L - 1) *
            (⟪wstar, ∇ N (u_s s)⟫_ℝ - L * N (u_s s) * ⟪wstar, u_s s⟫_ℝ)) := hpow_fac.symm
        _ = ‖s_u s‖⁻¹ * (⟪wstar, ‖s_u s‖ ^ (L - 1) • ∇ N (u_s s)⟫_ℝ -
            ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, ‖s_u s‖ ^ (L - 1) • ∇ N (u_s s)⟫_ℝ) := by
          rw [hinner_diff]
        _ = ‖s_u s‖⁻¹ * (⟪wstar, ∇ N (s_u s)⟫_ℝ -
            ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, ∇ N (s_u s)⟫_ℝ) := by
          rw [hgrad_scale]
    have hres_part :
        |‖s_u s‖⁻¹ * (⟪wstar, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ -
          ⟪wstar, u_s s⟫_ℝ *
            ⟪u_s s, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ)| ≤
          h_al s := by
      let rvec := dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)
      have hid_proj : ⟪wstar, rvec⟫_ℝ - ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, rvec⟫_ℝ =
          ⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left (u_s s) rvec]
      have hproj_norm : ‖wstar - ⟪wstar, u_s s⟫_ℝ • u_s s‖ ≤ 1 :=
        norm_sub_inner_smul_unit_le_one hwstar hus_norm
      have hrvec_bd : ‖rvec‖ ≤ β * dt ^ L * ‖s_u s‖ ^ (2 * L - 1) := by
        dsimp [rvec]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
        have hdt_norm : ‖dt • s_u s‖ = dt * ‖s_u s‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
        have hdt_pow : dt ^ (-(L - 1)) * dt ^ (2 * L - 1) = dt ^ L := by
          rw [← Real.rpow_add ha_pos]; congr 1; ring
        calc dt ^ (-(L - 1)) * ‖lossResidual H x y ℓ (dt • s_u s)‖
            ≤ dt ^ (-(L - 1)) * (β * ‖dt • s_u s‖ ^ (2 * L - 1)) :=
              mul_le_mul_of_nonneg_left (hβ_bd _) (Real.rpow_nonneg ha_pos.le _)
          _ = dt ^ (-(L - 1)) * (β * (dt ^ (2 * L - 1) * ‖s_u s‖ ^ (2 * L - 1))) := by
              rw [hdt_norm, Real.mul_rpow ha_pos.le hsu_p.le]
          _ = β * (dt ^ (-(L - 1)) * dt ^ (2 * L - 1)) * ‖s_u s‖ ^ (2 * L - 1) := by ring
          _ = β * dt ^ L * ‖s_u s‖ ^ (2 * L - 1) := by rw [hdt_pow]
      have hcs : |‖s_u s‖⁻¹ * ⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ| ≤
          β * dt ^ L * ‖s_u s‖ ^ (2 * L - 2) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsu_p)]
        have h1 : |⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ| ≤ ‖rvec‖ := by
          calc |⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ|
              ≤ ‖wstar - ⟪wstar, u_s s⟫_ℝ • u_s s‖ * ‖rvec‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖rvec‖ := mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)
            _ = ‖rvec‖ := one_mul _
        have hsu_pow : ‖s_u s‖⁻¹ * ‖s_u s‖ ^ (2 * L - 1) = ‖s_u s‖ ^ (2 * L - 2) := by
          rw [← Real.rpow_neg_one ‖s_u s‖, ← Real.rpow_add hsu_p]; congr 1; ring
        calc ‖s_u s‖⁻¹ * |⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ|
            ≤ ‖s_u s‖⁻¹ * (β * dt ^ L * ‖s_u s‖ ^ (2 * L - 1)) :=
              mul_le_mul_of_nonneg_left (h1.trans hrvec_bd) (inv_nonneg.mpr hsu_p.le)
          _ = β * dt ^ L * (‖s_u s‖⁻¹ * ‖s_u s‖ ^ (2 * L - 1)) := by ring
          _ = β * dt ^ L * ‖s_u s‖ ^ (2 * L - 2) := by rw [hsu_pow]
      have hsu_2L2 : ‖s_u s‖ ^ (2 * L - 2) ≤ (1 + α_cone) ^ (2 * L - 2) *
          (1 - s / T) ^ (-((2 * L - 2) / (L - 2))) := by
        have h2L2_nn : 0 ≤ 2 * L - 2 := by linarith only [hL]
        have h1 := Real.rpow_le_rpow hsu_p.le (hnorm_su_bd s hs_icc) h2L2_nn
        have hz_le := hz₂_norm_le s hs_T
        have h2 := Real.rpow_le_rpow (norm_nonneg _) hz_le h2L2_nn
        have hexp_eq : -(1 / (L - 2)) * (2 * L - 2) = -((2 * L - 2) / (L - 2)) := by ring
        have h1ms_pos : 0 < 1 - s / T := by rw [sub_pos, div_lt_one hT_pos]; exact hs_T.2
        rw [← Real.rpow_mul h1ms_pos.le, hexp_eq] at h2
        rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      change |‖s_u s‖⁻¹ * (⟪wstar, rvec⟫_ℝ - ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, rvec⟫_ℝ)| ≤ h_al s
      rw [hid_proj]
      calc |‖s_u s‖⁻¹ * ⟪wstar - ⟪wstar, u_s s⟫_ℝ • u_s s, rvec⟫_ℝ|
          ≤ β * dt ^ L * ‖s_u s‖ ^ (2 * L - 2) := hcs
        _ ≤ β * dt ^ L * ((1 + α_cone) ^ (2 * L - 2) *
              (1 - s / T) ^ (-((2 * L - 2) / (L - 2)))) :=
            mul_le_mul_of_nonneg_left hsu_2L2 (by positivity)
        _ = h_al s := by dsimp [h_al, c_al]; ring
    have hsplit_V' : V' s =
        -(‖s_u s‖⁻¹ * (⟪wstar, ∇ N (s_u s)⟫_ℝ - ⟪wstar, u_s s⟫_ℝ * ⟪u_s s, ∇ N (s_u s)⟫_ℝ)) +
        ‖s_u s‖⁻¹ * (⟪wstar, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ -
          ⟪wstar, u_s s⟫_ℝ *
            ⟪u_s s, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ) := by
      dsimp [V', s_u']
      rw [inner_sub_right, inner_sub_right]
      ring
    rw [hsplit_V', zero_mul, zero_add]
    linarith [hmain_part, (abs_le.mp hres_part).2]
  have hgron := gronwall_linear_inhomog hτstar_pos.le hV_cont hV_d continuousOn_const
    h_al_cont hV_le τstar ⟨hτstar_pos.le, le_rfl⟩
  have hP_one : ∀ r : ℝ, Real.exp (-∫ x in (0 : ℝ)..r, (0 : ℝ)) = 1 := fun r ↦ by simp
  simp only [hP_one, inv_one, one_mul] at hgron
  have hdtη_pos : 0 < dt ^ η_exp := Real.rpow_pos_of_pos ha_pos _
  have hint_al : ∫ s in (0 : ℝ)..τstar, h_al s ≤ γ / 4 := by
    let G₁ : ℝ → ℝ := fun s ↦ (T * (L - 2) / L) * (1 - s / T) ^ (-(L / (L - 2)))
    have hG₁_d : ∀ s ∈ uIcc (0 : ℝ) τstar,
        HasDerivAt G₁ ((1 - s / T) ^ (-((2 * L - 2) / (L - 2)))) s := fun s hs ↦ by
      rw [uIcc_of_le hτstar_pos.le] at hs
      have h1ms : 0 < 1 - s / T := by
        rw [sub_pos, div_lt_one hT_pos]; exact hs.2.trans_lt hτstar_lt_T
      have hlin : HasDerivAt (fun r : ℝ ↦ 1 - r / T) (-1 / T) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).div_const T)).congr_deriv (by ring)
      have hrp := (Real.hasDerivAt_rpow_const (x := 1 - s / T) (p := -(L / (L - 2)))
        (Or.inl h1ms.ne')).comp s hlin
      refine (hrp.const_mul (T * (L - 2) / L)).congr_deriv ?_
      have hexp : -(L / (L - 2)) - 1 = -((2 * L - 2) / (L - 2)) := by
        field_simp [hLm2_pos.ne']; ring
      have hcf : (T * (L - 2) / L) * (-(L / (L - 2)) * (-1 / T)) = 1 := by
        field_simp [hT_pos.ne', hLm2_pos.ne', hL_pos.ne']
      rw [hexp]
      calc (T * (L - 2) / L) * (-(L / (L - 2)) * (1 - s / T) ^ (-((2 * L - 2) / (L - 2))) *
            (-1 / T))
          = (T * (L - 2) / L) * (-(L / (L - 2)) * (-1 / T)) *
              (1 - s / T) ^ (-((2 * L - 2) / (L - 2))) := by ring
        _ = (1 - s / T) ^ (-((2 * L - 2) / (L - 2))) := by rw [hcf, one_mul]
    have hint_G₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt hG₁_d
      ((ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.div_const T))
        fun s hs ↦ Or.inl (by
          rw [sub_pos, div_lt_one hT_pos]; exact hs.2.trans_lt hτstar_lt_T :
          0 < 1 - s / T).ne').intervalIntegrable_of_Icc hτstar_pos.le)
    have heq_al : ∫ s in (0 : ℝ)..τstar, h_al s = c_al * (G₁ τstar - G₁ 0) := by
      dsimp [h_al]; rw [intervalIntegral.integral_const_mul, hint_G₁]
    have hG₁_0 : 0 ≤ G₁ 0 := by
      dsimp [G₁]; rw [zero_div, sub_zero, Real.one_rpow, mul_one]; positivity
    have h1mτ_ge : dt ^ η_exp ≤ 1 - τstar / T := by
      rw [← h1mT_bar]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hτstar_le_Tbar hT_pos.le) 1
    have hG₁_bd : G₁ τstar - G₁ 0 ≤ T_max * ((L - 2) / L) *
        dt ^ (-(L * η_exp / (L - 2))) := by
      have hpow_le : (1 - τstar / T) ^ (-(L / (L - 2))) ≤
          (dt ^ η_exp) ^ (-(L / (L - 2))) :=
        Real.rpow_le_rpow_of_nonpos hdtη_pos h1mτ_ge (by linarith only [div_pos hL_pos hLm2_pos])
      have hdt_eq : (dt ^ η_exp) ^ (-(L / (L - 2))) = dt ^ (-(L * η_exp / (L - 2))) := by
        rw [← Real.rpow_mul ha_pos.le]; congr 1; ring
      rw [hdt_eq] at hpow_le
      have h1mτ_nn : 0 ≤ 1 - τstar / T := by
        rw [sub_nonneg, div_le_one hT_pos]; exact hτstar_lt_T.le
      calc G₁ τstar - G₁ 0 ≤ G₁ τstar := sub_le_self _ hG₁_0
        _ = (T * ((L - 2) / L)) * (1 - τstar / T) ^ (-(L / (L - 2))) := by dsimp [G₁]; ring
        _ ≤ (T_max * ((L - 2) / L)) * dt ^ (-(L * η_exp / (L - 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hT_up (div_nonneg hLm2_pos.le hL_pos.le))
              hpow_le (Real.rpow_nonneg h1mτ_nn _) (by positivity)
    have hdt_comb : dt ^ L * dt ^ (-(L * η_exp / (L - 2))) =
        dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      rw [← Real.rpow_add ha_pos]
      congr 1
      have hden : 2 * L ^ 2 * N wstar + Δ ≠ 0 := by positivity
      dsimp only [N] at hden ⊢
      rw [hη_exp]; field_simp [hLm2_pos.ne', hden]; ring
    have hdt_max_pow : dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) ≤
        dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      have hq_nn : 0 ≤ L * Δ / (2 * L ^ 2 * N wstar + Δ) := by positivity
      exact Real.rpow_le_rpow ha_pos.le ha_le hq_nn
    rw [heq_al]
    have hlt : c_al * (G₁ τstar - G₁ 0) < γ / 4 := by
      calc c_al * (G₁ τstar - G₁ 0)
          ≤ c_al * (T_max * ((L - 2) / L) * dt ^ (-(L * η_exp / (L - 2)))) :=
            mul_le_mul_of_nonneg_left hG₁_bd (by positivity)
        _ = β * (1 + α_cone) ^ (2 * L - 2) * T_max * ((L - 2) / L) *
              (dt ^ L * dt ^ (-(L * η_exp / (L - 2)))) := by dsimp [c_al]; ring
        _ = β * (1 + α_cone) ^ (2 * L - 2) * T_max * ((L - 2) / L) *
              dt ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) := by rw [hdt_comb]
        _ ≤ β * (1 + α_cone) ^ (2 * L - 2) * T_max * ((L - 2) / L) *
              dt_max ^ (L * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
            mul_le_mul_of_nonneg_left hdt_max_pow (by positivity)
        _ < γ / 4 := hdt_small_align
    exact hlt.le
  have hV0_lt : V 0 < γ ^ 2 / 4 := by dsimp [V, u_s]; linarith
  have hV_tau_lt : V τstar < γ / 2 := by
    have h1 : γ ^ 2 / 4 + γ / 4 ≤ γ / 2 := by nlinarith only [hγ, hγ_half]
    linarith only [hgron, hint_al, hV0_lt, h1]
  dsimp [V, u_s] at hV_tau_lt
  linarith

/-- Stage-2 norm-difference exit contradiction bound (`ineq2_Lhm` with constant-exponent Grönwall
integrating factor): under Stage-2 cone and tube hypotheses on `[0, τstar] ⊆ [0, Tbar]` and initial
closeness `‖s_u 0 - z₂ 0‖ ≤ C₀ * dt ^ L`,
`‖s_u τstar - z₂ τstar‖ < C₁ * dt ^ L * ‖z₂ τstar‖ ^ (L + 1)`. -/
theorem deepHomog_stage2_diff_exit
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)}
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ γ_hess α_cone α₀ N₀ β T T_max Tbar dt C₀ C₁ τstar : ℝ}
    (hγ_hess : γ ≤ γ_hess)
    (hα_pos : 0 < α_cone) (hα₀ : 0 < α₀) (hN₀_pos : 0 < N₀)
    (hβ : 0 < β) (hT_pos : 0 < T) (hT_up : T ≤ T_max) (hT_max : T_max = 1 / (L * (L - 2) * N₀))
    (hTbar_lt : Tbar < T) (hτstar_pos : 0 < τstar) (hτstar_le_Tbar : τstar ≤ Tbar)
    (ha_pos : 0 < dt) (hC₀_nn : 0 ≤ C₀)
    (hμ_lt : (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
        (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) < (L + 1) / (L - 2))
    (hC₁_eq : C₁ =
      C₀ + 2 * ((C₀ +
          (β * (1 + α_cone) ^ (2 * L - 1) /
            ((L + 1) / (L - 2) -
              (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
                (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀))) * T_max) *
          T_max ^ ((L + 1) / (L - 2)) *
          (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ^ ((L + 1) / (L - 2)) + 1))
    {s_u z₂ : ℝ → EuclideanSpace ℝ (Fin k)} {g : ℝ → EuclideanSpace ℝ (Fin k)}
    (hsu_ne : ∀ s ∈ Icc 0 τstar, s_u s ≠ 0)
    (hz₂_ne : ∀ s ∈ Ico 0 T, z₂ s ≠ 0)
    (hsu_cont : ContinuousOn s_u (Icc 0 τstar))
    (hz₂_cont : ContinuousOn z₂ (Icc 0 τstar))
    (hsu_deriv : ∀ s ∈ Ico 0 τstar, HasDerivWithinAt s_u
      (∇ (neuralCorrelation H x y ℓ) (s_u s) -
        dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)) (Ici s) s)
    (hz₂_deriv : ∀ s ∈ Ico 0 τstar,
      HasDerivWithinAt z₂ (∇ (neuralCorrelation H x y ℓ) (z₂ s)) (Ici s) s)
    (hs0_le : ‖s_u 0 - z₂ 0‖ ≤ C₀ * dt ^ L)
    (hcone_clo : ∀ s ∈ Icc 0 τstar, 1 - γ ≤ ⟪wstar, ‖s_u s‖⁻¹ • s_u s⟫_ℝ)
    (hnorm_su_bd : ∀ s ∈ Icc 0 τstar, ‖s_u s‖ ≤ (1 + α_cone) * ‖z₂ s‖)
    (hz₂_norm_le : ∀ s ∈ Ico 0 T, ‖z₂ s‖ ≤ (1 - s / T) ^ (-(1 / (L - 2))))
    (hz₂_norm_eq : ∀ s ∈ Ico 0 T, ‖z₂ s‖ = ‖g s‖ / (T - s) ^ (1 / (L - 2)))
    (hz₂_norm_low : ∀ s ∈ Ico 0 T,
      (1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) ^ (1 / (L - 2)) /
        (T - s) ^ (1 / (L - 2)) ≤ ‖z₂ s‖)
    (hz₂_cone : ∀ s ∈ Ico 0 T, (1 - γ_hess) * ‖z₂ s‖ ≤ ⟪z₂ s, wstar⟫_ℝ)
    (hg_anti : AntitoneOn (fun t : ℝ ↦ ‖g t‖) (Ico 0 T))
    (hg0_pow : ‖g 0‖ ^ (L - 2) = T)
    (hhess : ∀ u v : EuclideanSpace ℝ (Fin k),
      u ≠ 0 → v ≠ 0 → (1 - γ_hess) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ_hess) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ (neuralCorrelation H x y ℓ) u - ∇ (neuralCorrelation H x y ℓ) v, u - v⟫_ℝ ≤
          (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α₀) *
            (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2)
    (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1)) :
    ‖s_u τstar - z₂ τstar‖ < C₁ * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) := by
  let N := neuralCorrelation H x y ℓ
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm1_pos : 0 < L - 1 := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have hLp1_pos : 0 < L + 1 := by linarith only [hL]
  have h1pα_pos : 0 < 1 + α_cone := by linarith only [hα_pos]
  have hT_max_pos : 0 < T_max := hT_pos.trans_le hT_up
  have hN_pos : 0 < N wstar := hNpos
  have hτstar_lt_T : τstar < T := hτstar_le_Tbar.trans_lt hTbar_lt
  let μ_upper : ℝ := (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2)
  let μ_pow : ℝ := μ_upper / (L * (L - 2) * N₀)
  let ε_pow : ℝ := (L + 1) / (L - 2) - μ_pow
  have hε_pow_pos : 0 < ε_pow := sub_pos.mpr hμ_lt
  let β₁ : ℝ := β * (1 + α_cone) ^ (2 * L - 1)
  let e : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ s_u s - z₂ s
  let V : ℝ → ℝ := fun s ↦ ‖e s‖
  have hV_cont : ContinuousOn V (Icc 0 τstar) := (hsu_cont.sub hz₂_cont).norm
  have hV_d : ∀ s ∈ Ico 0 τstar, HasDerivWithinAt V
      (NormedSpace.normTangentPos (e s)
        (∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) - ∇ N (z₂ s)))
      (Ici s) s := fun s hs ↦ ODE.hasDerivWithinAt_norm ((hsu_deriv s hs).sub (hz₂_deriv s hs))
  let g_fn : ℝ → ℝ := fun s ↦ μ_pow / (T - s)
  let h_fn : ℝ → ℝ := fun s ↦ β₁ * dt ^ L * (1 - s / T) ^ (-((2 * L - 1) / (L - 2)))
  have hg_fn_cont : ContinuousOn g_fn (Icc 0 τstar) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦
      (sub_pos.mpr (hs.2.trans_lt hτstar_lt_T)).ne'
  have hh_fn_cont : ContinuousOn h_fn (Icc 0 τstar) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub (continuousOn_id.div_const T)) fun s hs ↦ Or.inl ?_)
    exact (by rw [sub_pos, div_lt_one hT_pos]; exact hs.2.trans_lt hτstar_lt_T :
      0 < 1 - s / T).ne'
  have hV_le : ∀ s ∈ Ico 0 τstar,
      NormedSpace.normTangentPos (e s)
        (∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) - ∇ N (z₂ s)) ≤
        g_fn s * V s + h_fn s := fun s hs ↦ by
    have hs_icc := Ico_subset_Icc_self hs
    have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans hτstar_lt_T⟩
    have h1ms : 0 < 1 - s / T := by rw [sub_pos, div_lt_one hT_pos]; exact hs_T.2
    have hres : ‖dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)‖ ≤ h_fn s := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
      have h2Lm1_nn : 0 ≤ 2 * L - 1 := by linarith only [hL]
      have hdt_norm : ‖dt • s_u s‖ = dt * ‖s_u s‖ := by
        rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
      have hdt_pow : dt ^ (-(L - 1)) * dt ^ (2 * L - 1) = dt ^ L := by
        rw [← Real.rpow_add ha_pos]; congr 1; ring
      have hsu_pow : ‖s_u s‖ ^ (2 * L - 1) ≤ (1 + α_cone) ^ (2 * L - 1) *
          (1 - s / T) ^ (-((2 * L - 1) / (L - 2))) := by
        have h1 := Real.rpow_le_rpow (norm_nonneg _) (hnorm_su_bd s hs_icc) h2Lm1_nn
        have h2 := Real.rpow_le_rpow (norm_nonneg _) (hz₂_norm_le s hs_T) h2Lm1_nn
        rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
        rw [← Real.rpow_mul h1ms.le,
          show -(1 / (L - 2)) * (2 * L - 1) = -((2 * L - 1) / (L - 2)) by ring] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc dt ^ (-(L - 1)) * ‖lossResidual H x y ℓ (dt • s_u s)‖
          ≤ dt ^ (-(L - 1)) * (β * ‖dt • s_u s‖ ^ (2 * L - 1)) :=
            mul_le_mul_of_nonneg_left (hβ_bd _) (Real.rpow_nonneg ha_pos.le _)
        _ = β * (dt ^ (-(L - 1)) * dt ^ (2 * L - 1)) * ‖s_u s‖ ^ (2 * L - 1) := by
            rw [hdt_norm, Real.mul_rpow ha_pos.le (norm_nonneg _)]; ring
        _ = β * dt ^ L * ‖s_u s‖ ^ (2 * L - 1) := by rw [hdt_pow]
        _ ≤ β * dt ^ L * ((1 + α_cone) ^ (2 * L - 1) *
              (1 - s / T) ^ (-((2 * L - 1) / (L - 2)))) :=
            mul_le_mul_of_nonneg_left hsu_pow (by positivity)
        _ = h_fn s := by dsimp [h_fn, β₁]; ring
    by_cases he0 : e s = 0
    · have hqz : s_u s = z₂ s := sub_eq_zero.mp he0
      have hdiff_eq :
          ∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) - ∇ N (z₂ s) =
            -(dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)) := by
        rw [hqz]; abel
      rw [he0, NormedSpace.normTangentPos_zero_left, hdiff_eq, norm_neg]
      dsimp [V]; rw [he0, norm_zero, mul_zero, zero_add]; exact hres
    · rw [ODE.normTangentPos_eq_inner_div_norm he0 _]
      have hsu_ne_s := hsu_ne s hs_icc
      have hsu_p : 0 < ‖s_u s‖ := norm_pos_iff.mpr hsu_ne_s
      have hz₂_ne_s := hz₂_ne s hs_T
      have hz₂_p : 0 < ‖z₂ s‖ := norm_pos_iff.mpr hz₂_ne_s
      have hsu_cone : (1 - γ_hess) * ‖s_u s‖ ≤ ⟪s_u s, wstar⟫_ℝ := by
        have hc := hcone_clo s hs_icc
        have h1 : 1 - γ_hess ≤ ⟪‖s_u s‖⁻¹ • s_u s, wstar⟫_ℝ := by
          rw [real_inner_comm]; linarith
        rw [real_inner_smul_left] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hsu_p.le
        rwa [mul_right_comm, inv_mul_cancel₀ hsu_p.ne', one_mul] at h2
      have hz₂_cone_s : (1 - γ_hess) * ‖z₂ s‖ ≤ ⟪z₂ s, wstar⟫_ℝ := hz₂_cone s hs_T
      have hquad := hhess (s_u s) (z₂ s) hsu_ne_s hz₂_ne_s hsu_cone hz₂_cone_s
      have hmax_le : (max ‖s_u s‖ ‖z₂ s‖) ^ (L - 2) ≤
          (1 + α_cone) ^ (L - 2) * ‖z₂ s‖ ^ (L - 2) := by
        have hm : max ‖s_u s‖ ‖z₂ s‖ ≤ (1 + α_cone) * ‖z₂ s‖ :=
          max_le (hnorm_su_bd s hs_icc) (by nlinarith only [hα_pos, hz₂_p])
        have hpow := Real.rpow_le_rpow (le_max_of_le_right hz₂_p.le) hm hLm2_pos.le
        rwa [Real.mul_rpow (by positivity) hz₂_p.le] at hpow
      have hz₂_rpow_le : ‖z₂ s‖ ^ (L - 2) ≤ 1 / (L * (L - 2) * N₀ * (T - s)) := by
        have hgs_pow_le : ‖g s‖ ^ (L - 2) ≤ T := by
          rw [← hg0_pow]
          exact Real.rpow_le_rpow (norm_nonneg _)
            (hg_anti ⟨le_rfl, hT_pos⟩ hs_T hs.1) hLm2_pos.le
        have hTs : 0 < T - s := sub_pos.mpr hs_T.2
        have hz_eq : ‖z₂ s‖ ^ (L - 2) = ‖g s‖ ^ (L - 2) / (T - s) := by
          rw [hz₂_norm_eq s hs_T, Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg hTs.le _),
            ← Real.rpow_mul hTs.le, one_div_mul_cancel hLm2_pos.ne', Real.rpow_one]
        rw [hz_eq]
        have hT_div : T / (T - s) ≤ 1 / (L * (L - 2) * N₀ * (T - s)) := by
          have h1 : T ≤ 1 / (L * (L - 2) * N₀) := hT_max ▸ hT_up
          calc T / (T - s) ≤ (1 / (L * (L - 2) * N₀)) / (T - s) :=
                div_le_div_of_nonneg_right h1 hTs.le
            _ = 1 / (L * (L - 2) * N₀ * (T - s)) := div_div _ _ _
        exact (div_le_div_of_nonneg_right hgs_pow_le hTs.le).trans hT_div
      have hcoef_le : (L * (L - 1) * N wstar + α₀) * (max ‖s_u s‖ ‖z₂ s‖) ^ (L - 2) ≤
          g_fn s := by
        have hcoeff_nn : 0 ≤ L * (L - 1) * N wstar + α₀ := by positivity
        have h1 : (L * (L - 1) * N wstar + α₀) *
            ((1 + α_cone) ^ (L - 2) * ‖z₂ s‖ ^ (L - 2)) ≤
            μ_upper * (1 / (L * (L - 2) * N₀ * (T - s))) := by
          calc (L * (L - 1) * N wstar + α₀) *
                ((1 + α_cone) ^ (L - 2) * ‖z₂ s‖ ^ (L - 2))
              ≤ (L * (L - 1) * N wstar + α₀) *
                  ((1 + α_cone) ^ (L - 2) * (1 / (L * (L - 2) * N₀ * (T - s)))) := by gcongr
            _ = μ_upper * (1 / (L * (L - 2) * N₀ * (T - s))) := by dsimp [μ_upper]; ring
        have h2 : μ_upper * (1 / (L * (L - 2) * N₀ * (T - s))) = g_fn s := by
          dsimp [g_fn, μ_pow]
          have hTs_ne : T - s ≠ 0 := (sub_pos.mpr hs_T.2).ne'
          field_simp [hL_pos.ne', hLm2_pos.ne', hN₀_pos.ne', hTs_ne]
        calc (L * (L - 1) * N wstar + α₀) * (max ‖s_u s‖ ‖z₂ s‖) ^ (L - 2)
            ≤ (L * (L - 1) * N wstar + α₀) *
                ((1 + α_cone) ^ (L - 2) * ‖z₂ s‖ ^ (L - 2)) :=
              mul_le_mul_of_nonneg_left hmax_le hcoeff_nn
          _ ≤ μ_upper * (1 / (L * (L - 2) * N₀ * (T - s))) := h1
          _ = g_fn s := h2
      have hleft : ⟪e s, ∇ N (s_u s) - ∇ N (z₂ s)⟫_ℝ ≤ g_fn s * ‖e s‖ ^ 2 := by
        rw [real_inner_comm]
        exact hquad.trans (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _))
      have hcs : -⟪e s, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ ≤
          ‖e s‖ * h_fn s := by
        have h1 := neg_le_abs (⟪e s, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ)
        have h2 := abs_real_inner_le_norm (e s)
          (dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s))
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
      have hsplit_vf :
          ∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) - ∇ N (z₂ s) =
            (∇ N (s_u s) - ∇ N (z₂ s)) -
              dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) := by abel
      have hnum : ⟪e s, ∇ N (s_u s) - dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s) -
            ∇ N (z₂ s)⟫_ℝ ≤ ‖e s‖ * (g_fn s * V s + h_fn s) := by
        rw [hsplit_vf, inner_sub_right]
        calc ⟪e s, ∇ N (s_u s) - ∇ N (z₂ s)⟫_ℝ -
                ⟪e s, dt ^ (-(L - 1)) • lossResidual H x y ℓ (dt • s_u s)⟫_ℝ
            ≤ g_fn s * ‖e s‖ ^ 2 + ‖e s‖ * h_fn s := by linarith only [hleft, hcs]
          _ = ‖e s‖ * (g_fn s * V s + h_fn s) := by dsimp [V]; ring
      exact (div_le_iff₀ (norm_pos_iff.mpr he0)).mpr (by rw [mul_comm] at hnum; exact hnum)
  have hgron := gronwall_linear_inhomog hτstar_pos.le hV_cont hV_d hg_fn_cont hh_fn_cont hV_le
    τstar ⟨hτstar_pos.le, le_rfl⟩
  dsimp only at hgron
  have hP_eq : ∀ r ∈ Icc 0 τstar,
      Real.exp (-∫ x in (0 : ℝ)..r, g_fn x) = (1 - r / T) ^ μ_pow := fun r hr ↦
    exp_neg_integral_div_sub hT_pos μ_pow ⟨hr.1, hr.2.trans_lt hτstar_lt_T⟩
  have h1mτ_pos : 0 < 1 - τstar / T := by rw [sub_pos, div_lt_one hT_pos]; exact hτstar_lt_T
  have h1mτ_le1 : 1 - τstar / T ≤ 1 := sub_le_self 1 (div_nonneg hτstar_pos.le hT_pos.le)
  have h1_le_pow : 1 ≤ (1 - τstar / T) ^ (-ε_pow) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mτ_pos h1mτ_le1 (neg_nonpos.mpr hε_pow_pos.le)
  have hV0_bd : V 0 ≤ (C₀ * dt ^ L) * (1 - τstar / T) ^ (-ε_pow) := by
    calc V 0 = ‖s_u 0 - z₂ 0‖ := rfl
      _ ≤ C₀ * dt ^ L := hs0_le
      _ = (C₀ * dt ^ L) * 1 := (mul_one _).symm
      _ ≤ (C₀ * dt ^ L) * (1 - τstar / T) ^ (-ε_pow) :=
          mul_le_mul_of_nonneg_left h1_le_pow
            (mul_nonneg hC₀_nn (Real.rpow_nonneg ha_pos.le L))
  have hP_inv : (Real.exp (-∫ x in (0 : ℝ)..τstar, g_fn x))⁻¹ =
      (1 - τstar / T) ^ (-μ_pow) := by
    rw [hP_eq τstar ⟨hτstar_pos.le, le_rfl⟩, Real.rpow_neg h1mτ_pos.le]
  have hint_bd : ∫ r in (0 : ℝ)..τstar, Real.exp (-∫ x in (0 : ℝ)..r, g_fn x) * h_fn r ≤
      (β₁ * dt ^ L * (T / ε_pow)) * (1 - τstar / T) ^ (-ε_pow) := by
    have heq_int : EqOn (fun r ↦ Real.exp (-∫ x in (0 : ℝ)..r, g_fn x) * h_fn r)
        (fun r ↦ β₁ * dt ^ L * (1 - r / T) ^ (-ε_pow - 1)) (uIcc 0 τstar) := fun r hr ↦ by
      rw [uIcc_of_le hτstar_pos.le] at hr
      have h1mr : 0 < 1 - r / T := by
        rw [sub_pos, div_lt_one hT_pos]; exact hr.2.trans_lt hτstar_lt_T
      dsimp only
      rw [hP_eq r hr]
      dsimp [h_fn]
      have hexp_sum : μ_pow + -((2 * L - 1) / (L - 2)) = -ε_pow - 1 := by
        dsimp [ε_pow]; field_simp [hLm2_pos.ne']; ring
      calc (1 - r / T) ^ μ_pow * (β₁ * dt ^ L * (1 - r / T) ^ (-((2 * L - 1) / (L - 2))))
          = β₁ * dt ^ L * ((1 - r / T) ^ μ_pow *
              (1 - r / T) ^ (-((2 * L - 1) / (L - 2)))) := by ring
        _ = β₁ * dt ^ L * (1 - r / T) ^ (-ε_pow - 1) := by
            rw [← Real.rpow_add h1mr, hexp_sum]
    rw [intervalIntegral.integral_congr heq_int, intervalIntegral.integral_const_mul]
    let G₂ : ℝ → ℝ := fun s ↦ (T / ε_pow) * (1 - s / T) ^ (-ε_pow)
    have hG₂_d : ∀ s ∈ uIcc (0 : ℝ) τstar,
        HasDerivAt G₂ ((1 - s / T) ^ (-ε_pow - 1)) s := fun s hs ↦ by
      rw [uIcc_of_le hτstar_pos.le] at hs
      have h1ms : 0 < 1 - s / T := by
        rw [sub_pos, div_lt_one hT_pos]; exact hs.2.trans_lt hτstar_lt_T
      have hlin : HasDerivAt (fun r : ℝ ↦ 1 - r / T) (-1 / T) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).div_const T)).congr_deriv (by ring)
      have hrp := (Real.hasDerivAt_rpow_const (x := 1 - s / T) (p := -ε_pow)
        (Or.inl h1ms.ne')).comp s hlin
      refine (hrp.const_mul (T / ε_pow)).congr_deriv ?_
      have hcf : (T / ε_pow) * (-ε_pow * (-1 / T)) = 1 := by
        field_simp [hT_pos.ne', hε_pow_pos.ne']
      calc (T / ε_pow) * (-ε_pow * (1 - s / T) ^ (-ε_pow - 1) * (-1 / T))
          = (T / ε_pow) * (-ε_pow * (-1 / T)) * (1 - s / T) ^ (-ε_pow - 1) := by ring
        _ = (1 - s / T) ^ (-ε_pow - 1) := by rw [hcf, one_mul]
    have hint_G₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt hG₂_d
      ((ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.div_const T))
        fun s hs ↦ Or.inl (by
          rw [sub_pos, div_lt_one hT_pos]; exact hs.2.trans_lt hτstar_lt_T :
          0 < 1 - s / T).ne').intervalIntegrable_of_Icc hτstar_pos.le)
    have hG₂_0 : 0 ≤ G₂ 0 := by
      dsimp [G₂]; rw [zero_div, sub_zero, Real.one_rpow, mul_one]; positivity
    rw [hint_G₂]
    have hsub_le : G₂ τstar - G₂ 0 ≤ (T / ε_pow) * (1 - τstar / T) ^ (-ε_pow) :=
      sub_le_self _ hG₂_0
    calc (β₁ * dt ^ L) * (G₂ τstar - G₂ 0)
        ≤ (β₁ * dt ^ L) * ((T / ε_pow) * (1 - τstar / T) ^ (-ε_pow)) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = (β₁ * dt ^ L * (T / ε_pow)) * (1 - τstar / T) ^ (-ε_pow) := by ring
  have hV_bd1 : V τstar ≤ (C₀ + (β₁ / ε_pow) * T) * dt ^ L *
      (1 - τstar / T) ^ (-((L + 1) / (L - 2))) := by
    rw [hP_inv] at hgron
    have hsum_bd : V 0 + ∫ r in (0 : ℝ)..τstar, Real.exp (-∫ x in (0 : ℝ)..r, g_fn x) * h_fn r ≤
        (C₀ + (β₁ / ε_pow) * T) * dt ^ L * (1 - τstar / T) ^ (-ε_pow) := by
      calc V 0 + ∫ r in (0 : ℝ)..τstar, Real.exp (-∫ x in (0 : ℝ)..r, g_fn x) * h_fn r
          ≤ (C₀ * dt ^ L) * (1 - τstar / T) ^ (-ε_pow) +
              (β₁ * dt ^ L * (T / ε_pow)) * (1 - τstar / T) ^ (-ε_pow) :=
            add_le_add hV0_bd hint_bd
        _ = (C₀ + (β₁ / ε_pow) * T) * dt ^ L * (1 - τstar / T) ^ (-ε_pow) := by ring
    have hpow_comb : (1 - τstar / T) ^ (-μ_pow) * (1 - τstar / T) ^ (-ε_pow) =
        (1 - τstar / T) ^ (-((L + 1) / (L - 2))) := by
      rw [← Real.rpow_add h1mτ_pos]; congr 1; dsimp [ε_pow]; ring
    calc V τstar ≤ (1 - τstar / T) ^ (-μ_pow) *
          ((C₀ + (β₁ / ε_pow) * T) * dt ^ L * (1 - τstar / T) ^ (-ε_pow)) :=
          hgron.trans (mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg h1mτ_pos.le _))
      _ = (C₀ + (β₁ / ε_pow) * T) * dt ^ L *
            ((1 - τstar / T) ^ (-μ_pow) * (1 - τstar / T) ^ (-ε_pow)) := by ring
      _ = (C₀ + (β₁ / ε_pow) * T) * dt ^ L * (1 - τstar / T) ^ (-((L + 1) / (L - 2))) := by
          rw [hpow_comb]
  have h1mτ_pow : (1 - τstar / T) ^ (-((L + 1) / (L - 2))) ≤
      T ^ ((L + 1) / (L - 2)) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) *
        ‖z₂ τstar‖ ^ (L + 1) := by
    have hz_low := hz₂_norm_low τstar ⟨hτstar_pos.le, hτstar_lt_T⟩
    have hz_rpow := Real.rpow_le_rpow (by positivity) hz_low hLp1_pos.le
    have hTτ_pos : 0 < T - τstar := sub_pos.mpr hτstar_lt_T
    have hTτ_div : (1 - τstar / T) ^ (-((L + 1) / (L - 2))) =
        T ^ ((L + 1) / (L - 2)) / (T - τstar) ^ ((L + 1) / (L - 2)) := by
      have hid : 1 - τstar / T = (T - τstar) / T := by field_simp [hT_pos.ne']
      rw [hid, Real.rpow_neg (div_nonneg hTτ_pos.le hT_pos.le),
        Real.div_rpow hTτ_pos.le hT_pos.le, inv_div]
    have hrhs_eq :
        ((1 / (L * (L - 2) * N wstar)) ^ (1 / (L - 2)) / (T - τstar) ^ (1 / (L - 2))) ^
            (L + 1) =
          (1 / (T - τstar) ^ ((L + 1) / (L - 2))) /
            (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) := by
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hTτ_pos.le _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hTτ_pos.le,
        show (1 / (L - 2)) * (L + 1) = (L + 1) / (L - 2) by ring,
        one_div, Real.inv_rpow (by positivity), one_div, div_eq_mul_inv,
        mul_comm (((L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)))⁻¹) _]
      rfl
    rw [hrhs_eq, div_le_iff₀ (by positivity)] at hz_rpow
    have hinv_le : 1 / (T - τstar) ^ ((L + 1) / (L - 2)) ≤
        ‖z₂ τstar‖ ^ (L + 1) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) := hz_rpow
    rw [hTτ_div, div_eq_mul_inv]
    calc T ^ ((L + 1) / (L - 2)) * ((T - τstar) ^ ((L + 1) / (L - 2)))⁻¹
        = T ^ ((L + 1) / (L - 2)) * (1 / (T - τstar) ^ ((L + 1) / (L - 2))) := by rw [one_div]
      _ ≤ T ^ ((L + 1) / (L - 2)) *
            (‖z₂ τstar‖ ^ (L + 1) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2))) :=
          mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hT_pos.le _)
      _ = T ^ ((L + 1) / (L - 2)) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) *
            ‖z₂ τstar‖ ^ (L + 1) := by ring
  have hT_pow_le : T ^ ((L + 1) / (L - 2)) ≤ T_max ^ ((L + 1) / (L - 2)) :=
    Real.rpow_le_rpow hT_pos.le hT_up (div_nonneg hLp1_pos.le hLm2_pos.le)
  have hT_fac_le : (C₀ + (β₁ / ε_pow) * T) * T ^ ((L + 1) / (L - 2)) ≤
      (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) := by
    gcongr
  have hz_pos_tau : 0 < ‖z₂ τstar‖ ^ (L + 1) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (hz₂_ne τstar ⟨hτstar_pos.le, hτstar_lt_T⟩)) _
  have hC₁_half : (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) *
      (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) < C₁ := by
    have hnn : 0 ≤ (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) *
        (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) := by positivity
    rw [hC₁_eq]
    have heq : (C₀ + (β * (1 + α_cone) ^ (2 * L - 1) /
          ((L + 1) / (L - 2) -
            (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀))) *
          T_max) * T_max ^ ((L + 1) / (L - 2)) *
          (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) =
        (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) *
          (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) := by
      dsimp only [β₁, μ_upper, μ_pow, ε_pow, N]
    rw [heq]
    linarith only [hC₀_nn, hnn]
  have hstrict_lt : (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) *
      (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) <
      C₁ * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hC₁_half (Real.rpow_pos_of_pos ha_pos L)) hz_pos_tau
  calc ‖s_u τstar - z₂ τstar‖ = V τstar := rfl
    _ ≤ (C₀ + (β₁ / ε_pow) * T) * dt ^ L * (1 - τstar / T) ^ (-((L + 1) / (L - 2))) := hV_bd1
    _ ≤ (C₀ + (β₁ / ε_pow) * T) * dt ^ L *
          (T ^ ((L + 1) / (L - 2)) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) *
            ‖z₂ τstar‖ ^ (L + 1)) :=
        mul_le_mul_of_nonneg_left h1mτ_pow (by positivity)
    _ = ((C₀ + (β₁ / ε_pow) * T) * T ^ ((L + 1) / (L - 2))) *
          (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) := by ring
    _ ≤ ((C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2))) *
          (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) := by
        gcongr
    _ = (C₀ + (β₁ / ε_pow) * T_max) * T_max ^ ((L + 1) / (L - 2)) *
          (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) := by ring
    _ < C₁ * dt ^ L * ‖z₂ τstar‖ ^ (L + 1) := hstrict_lt

end DeepHomogStage2Exits

end Papers.arxiv_2502_15952
