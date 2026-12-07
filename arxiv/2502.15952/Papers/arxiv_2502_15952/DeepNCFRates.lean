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

public import Papers.arxiv_2502_15952.NCFRates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NCF Gradient Flow Rate Estimates for Deep Homogeneous Networks (`rate_ineq`)

Formalization of Lemma `\label{rate_ineq}` for $L > 2$ from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `ncf_rate_deepHomog`: for `L > 2`, NCF gradient flow initialized in `1 - γ < ⟪w_*, w₀⟫` blows up
  at a finite time `T ∈ [1 / (L(L-2)N(w_*)), 1 / (L(L-2)N(w₀))]`, maintains strict radial growth
  and alignment rate `1 - γ (1 - t/T)^{Δ / (L(L-2)N(w_*))}`, and admits
  `w(t) = (T - t)^{-1/(L-2)} • g(t)` with `‖g(t)‖` antitone, `‖g(0)‖^{L-2} = T`, and
  `‖g(t)‖^{L-2} → 1 / (L(L-2)N(w_*))`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{rate_ineq}`: `ncf_rate_deepHomog`.

## Formalization Notes

* Inside the proof of Lemma `\label{rate_ineq}`, line 1173 reverses the equality for `t = 0` as
  `‖g(0)‖_2^{L-2} = 1/T` instead of `T` (matching the theorem statement `‖g(0)‖_2^{L-2} = T`).
  `ncf_rate_deepHomog` formalizes the theorem statement with an elementary monotonicity proof of
  `‖g(t)‖` avoiding L'Hôpital and second derivatives of `h`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section NCFRateDeep

variable {d k n : ℕ}

private lemma ncf_norm_rpow_neg_sub_hasDerivAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b : ℝ}
    (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) :
    let w := ncfSol H x y ℓ w₀
    let u := fun τ ↦ ‖w τ‖⁻¹ • w τ
    ∀ t ∈ Icc 0 b,
      ‖w t‖ ^ (-(L - 2)) =
        ‖w₀‖ ^ (-(L - 2)) -
          ∫ τ in (0 : ℝ)..t, L * (L - 2) * neuralCorrelation H x y ℓ (u τ) := by
  intro w u t ht
  let N := neuralCorrelation H x y ℓ
  let φ : ℝ → ℝ := fun τ ↦ (‖w τ‖ ^ 2) ^ (-((L - 2) / 2))
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ ht.1
    (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hb_max)
  have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hb_max
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    refine ContinuousOn.rpow_const (hloc.continuousOn.norm.pow 2) fun τ hτ ↦ Or.inl ?_
    have hτ_max : (τ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2) ht_max
    exact (norm_sq_pos_of_ne_zero (ncfSol_ne_zero hH x y ℓ hw₀ hτ.1 hτ_max)).ne'
  have hφ_d : ∀ s ∈ Ioo 0 t, HasDerivAt φ (-L * (L - 2) * N (u s)) s := fun s hs ↦ by
    have hd := ncf_norm_sq_rpow_hasDerivAt hH x y ℓ hw₀ ht.1 ht_max hs (-((L - 2) / 2))
    refine hd.congr_deriv ?_
    have hpow0 : 2 * -((L - 2) / 2) + L - 2 = 0 := by ring
    rw [hpow0, Real.rpow_zero, mul_one]
    change (2 * -((L - 2) / 2) * L) * N (u s) = _
    ring
  have hu_cont : ContinuousOn u (Icc 0 t) := ncf_unit_continuousOn hH x y ℓ hw₀ ht.1 ht_max
  have hf_cont : ContinuousOn (fun τ ↦ -L * (L - 2) * N (u τ)) (Icc 0 t) :=
    continuousOn_const.mul ((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn
      hu_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hφ_cont hφ_d
    (hf_cont.intervalIntegrable_of_Icc ht.1)
  have hφt : φ t = ‖w t‖ ^ (-(L - 2)) := by
    dsimp [φ]; rw [rpow_norm_sq_eq (ncfSol_ne_zero hH x y ℓ hw₀ ht.1 ht_max)]; congr 1; ring
  have hφ0 : φ 0 = ‖w₀‖ ^ (-(L - 2)) := by
    dsimp [φ, w]; rw [ncfSol_zero, rpow_norm_sq_eq hw₀]; congr 1; ring
  have hint_neg : ∫ τ in (0 : ℝ)..t, -L * (L - 2) * N (u τ) =
      -∫ τ in (0 : ℝ)..t, L * (L - 2) * N (u τ) := by
    have heq : (fun τ ↦ -L * (L - 2) * N (u τ)) = fun τ ↦ -(L * (L - 2) * N (u τ)) := by
      funext τ; ring
    rw [heq, intervalIntegral.integral_neg]
  rw [hφt, hφ0, hint_neg] at hftc
  linarith

private lemma ncf_norm_strictMonoOn_of_pos
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0)
    (hN₀ : 0 < neuralCorrelation H x y ℓ (‖w₀‖⁻¹ • w₀)) {b : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) :
    StrictMonoOn (fun t ↦ ‖ncfSol H x y ℓ w₀ t‖) (Icc 0 b) := by
  let w := ncfSol H x y ℓ w₀
  let u := fun τ ↦ ‖w τ‖⁻¹ • w τ
  let N := neuralCorrelation H x y ℓ
  have hmono_u := ncf_unit_mono_ncf_on hH x y ℓ hw₀ hb hb_max
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  have hL_pos : 0 < L := by linarith [hH.deg_ge_two]
  have hstrict_sq : StrictMonoOn (fun t ↦ ‖w t‖ ^ 2) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) (hloc.continuousOn.norm.pow 2)
    intro s hs
    have hs_oo : s ∈ Ioo 0 b := by rwa [interior_Icc] at hs
    have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs_oo.2.le) hb_max
    have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs_oo.1.le hs_max
    have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
    have hNus : N (u 0) ≤ N (u s) :=
      hmono_u ⟨le_rfl, hb⟩ ⟨hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1.le
    have hu0 : u 0 = ‖w₀‖⁻¹ • w₀ := by dsimp [u, w]; rw [ncfSol_zero]
    have hNus_pos : 0 < N (u s) := hN₀.trans_le (hu0 ▸ hNus)
    have hw_eq : w s = ‖w s‖ • u s := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
    have hNw : N (w s) = ‖w s‖ ^ L * N (u s) := by
      have hh := neuralCorrelation_isPosHomog hH x y ℓ hws_pos (u s)
      dsimp only [N]; rw [← hw_eq] at hh; exact hh
    have hd := ncf_norm_sq_hasDerivAt hH x y ℓ hb hb_max hs_oo
    have hderiv : deriv ((fun τ ↦ ‖w τ‖) ^ 2) s = 2 * L * N (w s) := hd.deriv
    rw [hderiv, hNw]
    exact mul_pos (mul_pos (by norm_num) hL_pos)
      (mul_pos (Real.rpow_pos_of_pos hws_pos L) hNus_pos)
  intro s hs t ht hst
  have hlt := hstrict_sq hs ht hst
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt

/-- **Lemma `rate_ineq`**: for an $L$-homogeneous network with $L > 2$ and a $\Delta$-second-order
positive KKT point `w_*`, there exists `γ > 0` such that for any unit-norm `w₀` with
`1 - γ < ⟪w_*, w₀⟫_ℝ`:
* `0 < N(w₀)`,
* the NCF gradient flow blows up at a finite time `T ∈ [1 / (L(L-2)N(w_*)), 1 / (L(L-2)N(w₀))]`,
* `‖w(t)‖` is strictly increasing on `[0, T)`,
* `1 - γ * (1 - t / T)^{Δ / (L(L-2)N(w_*))} ≤ ⟪w_*, w(t)⟫_ℝ / ‖w(t)‖` for `t ∈ [0, T)`, and
* writing `g(t) = (T - t)^{1/(L-2)} • w(t)`, `‖g(t)‖` is antitone on `[0, T)`, `‖g(0)‖^{L-2} = T`,
  and `lim_{t → T⁻} ‖g(t)‖^{L-2} = 1 / (L(L-2)N(w_*))`. -/
theorem ncf_rate_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ γ > (0 : ℝ), ∀ w₀ : EuclideanSpace ℝ (Fin k), ‖w₀‖ = 1 → 1 - γ < ⟪wstar, w₀⟫_ℝ →
      let w := ncfSol H x y ℓ w₀
      0 < neuralCorrelation H x y ℓ w₀ ∧
        ∃ T : ℝ, 0 < T ∧ ncfMaxTime H x y ℓ w₀ = (T : WithTop ℝ) ∧
          1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
          T ≤ 1 / (L * (L - 2) * neuralCorrelation H x y ℓ w₀) ∧
          Tendsto (fun t : ℝ ↦ ‖w t‖) (𝓝[<] T) atTop ∧
          StrictMonoOn (fun t : ℝ ↦ ‖w t‖) (Ico 0 T) ∧
          (∀ t ∈ Ico (0 : ℝ) T,
            1 - γ * (1 - t / T) ^ (Δ / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)) ≤
              ⟪wstar, w t⟫_ℝ / ‖w t‖) ∧
          let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • w t
          (∀ t ∈ Ico (0 : ℝ) T, w t = ((T - t) ^ (1 / (L - 2)))⁻¹ • g t) ∧
          AntitoneOn (fun t : ℝ ↦ ‖g t‖) (Ico 0 T) ∧
          ‖g 0‖ ^ (L - 2) = T ∧
          Tendsto (fun t : ℝ ↦ ‖g t‖ ^ (L - 2)) (𝓝[<] T)
            (𝓝 (1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar))) := by
  let N := neuralCorrelation H x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  obtain ⟨γ, hγ_pos, hcone_all⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  refine ⟨γ, hγ_pos, fun w₀ hw₀ hinit ↦ ?_⟩
  dsimp only
  let w := ncfSol H x y ℓ w₀
  let u := fun t : ℝ ↦ ‖w t‖⁻¹ • w t
  have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀; linarith
  have hN₀_all := hcone_all w₀ hw₀ (by rw [real_inner_comm]; exact hinit.le)
  have hN₀_pos : 0 < N w₀ := hN₀_all.1
  have hinv_cone : ∀ b : ℝ, 0 ≤ b → (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ →
      ∀ t ∈ Icc 0 b, 1 - γ < ⟪wstar, u t⟫_ℝ := fun b hb hb_max ↦
    ncf_unit_cone_invariant_on hH x y ℓ hΔ
      (fun v hv hc ↦ (hcone_all v hv hc).2.1) hw₀ hinit hb hb_max
  have hu_bound : ∀ {b : ℝ}, 0 ≤ b → (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ →
      ∀ t ∈ Icc 0 b, N w₀ ≤ N (u t) ∧ N (u t) ≤ N wstar := fun {b} hb hb_max t ht ↦ by
    have hmono := ncf_unit_mono_ncf_on hH x y ℓ hw₀_ne hb hb_max
    have hu0 : u 0 = w₀ := by dsimp [u, w]; rw [ncfSol_zero, hw₀, inv_one, one_smul]
    have hlow : N w₀ ≤ N (u t) := hu0 ▸ hmono ⟨le_rfl, hb⟩ ht ht.1
    have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hb_max
    have hwt_ne : w t ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne ht.1 ht_max
    have hwt_pos : 0 < ‖w t‖ := norm_pos_iff.mpr hwt_ne
    have hut_norm : ‖u t‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwt_pos.le),
        inv_mul_cancel₀ hwt_pos.ne']
    have hup_all := hcone_all (u t) hut_norm
      (by rw [real_inner_comm]; exact (hinv_cone b hb hb_max t ht).le)
    have hsq_nn : 0 ≤ (Δ / 4) * ‖u t - wstar‖ ^ 2 := by positivity
    exact ⟨hlow, by linarith [hup_all.2.2]⟩
  have hTmax_fin : ncfMaxTime H x y ℓ w₀ ≠ ⊤ := by
    intro htop
    let b : ℝ := 2 / (L * (L - 2) * N w₀)
    have hb_pos : 0 < b := by positivity
    have hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := htop ▸ WithTop.coe_lt_top b
    have hftc := ncf_norm_rpow_neg_sub_hasDerivAt hH x y ℓ hw₀_ne hb_max b ⟨hb_pos.le, le_rfl⟩
    rw [hw₀, Real.one_rpow] at hftc
    have hmono_int : ∫ τ in (0 : ℝ)..b, L * (L - 2) * N w₀ ≤
        ∫ τ in (0 : ℝ)..b, L * (L - 2) * N (u τ) := by
      have hu_cont : ContinuousOn u (Icc 0 b) :=
        ncf_unit_continuousOn hH x y ℓ hw₀_ne hb_pos.le hb_max
      have hf_cont : ContinuousOn (fun τ ↦ L * (L - 2) * N (u τ)) (Icc 0 b) :=
        continuousOn_const.mul
          ((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont)
      refine intervalIntegral.integral_mono_on hb_pos.le intervalIntegrable_const
        (hf_cont.intervalIntegrable_of_Icc hb_pos.le) fun τ hτ ↦ ?_
      have hbd := (hu_bound hb_pos.le hb_max τ hτ).1
      exact mul_le_mul_of_nonneg_left hbd (mul_pos hL_pos hLm2_pos).le
    have hconst_int : ∫ τ in (0 : ℝ)..b, L * (L - 2) * N w₀ = 2 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [b]; field_simp [hL_pos.ne', hLm2_pos.ne', hN₀_pos.ne']
    have hwb_ne : w b ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hb_pos.le hb_max
    have hwb_pos : 0 < ‖w b‖ ^ (-(L - 2)) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hwb_ne) _
    linarith [hftc, hmono_int, hconst_int]
  cases hTmax : ncfMaxTime H x y ℓ w₀ with
  | top => exact absurd hTmax hTmax_fin
  | coe T =>
    have hmax_iff : ∀ {t : ℝ}, (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ ↔ t < T := fun {t} ↦ by
      rw [hTmax, WithTop.coe_lt_coe]
    obtain ⟨hT_pos, _, _, hblow⟩ :=
      maximalForwardSol_isIco (neuralCorrelation_locallyLipschitz_grad hH x y ℓ) w₀ hTmax
    have hftc_T : ∀ t ∈ Ico (0 : ℝ) T,
        ‖w t‖ ^ (-(L - 2)) = 1 - ∫ τ in (0 : ℝ)..t, L * (L - 2) * N (u τ) := fun t ht ↦ by
      have h := ncf_norm_rpow_neg_sub_hasDerivAt hH x y ℓ hw₀_ne (hmax_iff.mpr ht.2) t
        ⟨ht.1, le_rfl⟩
      rwa [hw₀, Real.one_rpow] at h
    have hneg_rpow_lim : Tendsto (fun t : ℝ ↦ ‖w t‖ ^ (-(L - 2))) (𝓝[<] T) (𝓝 0) := by
      have hneg_pow : Tendsto (fun r : ℝ ↦ r ^ (-(L - 2))) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hLm2_pos)).congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact (Real.rpow_neg (zero_le_one.trans hr) _).symm
      exact hneg_pow.comp hblow
    have hT_bounds :
        1 / (L * (L - 2) * N wstar) ≤ T ∧ T ≤ 1 / (L * (L - 2) * N w₀) := by
      have hbd_t : ∀ t ∈ Ioo (0 : ℝ) T,
          1 - t * (L * (L - 2) * N wstar) ≤ ‖w t‖ ^ (-(L - 2)) ∧
            ‖w t‖ ^ (-(L - 2)) ≤ 1 - t * (L * (L - 2) * N w₀) := fun t ht ↦ by
        have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
        have hu_cont : ContinuousOn u (Icc 0 t) :=
          ncf_unit_continuousOn hH x y ℓ hw₀_ne ht.1.le ht_max
        have hf_cont : ContinuousOn (fun τ ↦ L * (L - 2) * N (u τ)) (Icc 0 t) :=
          continuousOn_const.mul
            ((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont)
        have hlow_int : ∫ τ in (0 : ℝ)..t, L * (L - 2) * N w₀ ≤
            ∫ τ in (0 : ℝ)..t, L * (L - 2) * N (u τ) := by
          refine intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const
            (hf_cont.intervalIntegrable_of_Icc ht.1.le) fun τ hτ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hu_bound ht.1.le ht_max τ hτ).1
            (mul_pos hL_pos hLm2_pos).le
        have hup_int : ∫ τ in (0 : ℝ)..t, L * (L - 2) * N (u τ) ≤
            ∫ τ in (0 : ℝ)..t, L * (L - 2) * N wstar := by
          refine intervalIntegral.integral_mono_on ht.1.le
            (hf_cont.intervalIntegrable_of_Icc ht.1.le) intervalIntegrable_const fun τ hτ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hu_bound ht.1.le ht_max τ hτ).2
            (mul_pos hL_pos hLm2_pos).le
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow_int hup_int
        rw [hftc_T t ⟨ht.1.le, ht.2⟩]
        exact ⟨by linarith, by linarith⟩
      have h1 : 1 - T * (L * (L - 2) * N wstar) ≤ 0 := by
        have hlim : Tendsto (fun t : ℝ ↦ 1 - t * (L * (L - 2) * N wstar)) (𝓝[<] T)
            (𝓝 (1 - T * (L * (L - 2) * N wstar))) :=
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).const_sub 1
        exact le_of_tendsto_of_tendsto hlim hneg_rpow_lim
          (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun t ht ↦ (hbd_t t ht).1)
      have h2 : 0 ≤ 1 - T * (L * (L - 2) * N w₀) := by
        have hlim : Tendsto (fun t : ℝ ↦ 1 - t * (L * (L - 2) * N w₀)) (𝓝[<] T)
            (𝓝 (1 - T * (L * (L - 2) * N w₀))) :=
          ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).const_sub 1
        exact le_of_tendsto_of_tendsto hneg_rpow_lim hlim
          (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun t ht ↦ (hbd_t t ht).2)
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [le_div_iff₀ (by positivity)]
        linarith
    have hstrict_norm : StrictMonoOn (fun t : ℝ ↦ ‖w t‖) (Ico 0 T) := fun s hs t ht hst ↦ by
      have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
      have hN₀_u : 0 < N (‖w₀‖⁻¹ • w₀) := by rwa [hw₀, inv_one, one_smul]
      exact ncf_norm_strictMonoOn_of_pos hH x y ℓ hw₀_ne hN₀_u ht.1 ht_max
        ⟨hs.1, hst.le⟩ ⟨ht.1, le_rfl⟩ hst
    -- Sandwich `‖w t‖ ^ (-(L - 2))` vs `f t := L * (L - 2) * N (u t)` and `h t`
    let f : ℝ → ℝ := fun t ↦ L * (L - 2) * N (u t)
    let h : ℝ → ℝ := fun t ↦ ‖w t‖ ^ (-(L - 2)) / (T - t)
    have hf_mono : MonotoneOn f (Ico 0 T) := fun s hs t ht hst ↦ by
      have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
      exact mul_le_mul_of_nonneg_left
        (ncf_unit_mono_ncf_on hH x y ℓ hw₀_ne ht.1 ht_max ⟨hs.1, hst⟩ ⟨ht.1, le_rfl⟩ hst)
        (mul_pos hL_pos hLm2_pos).le
    have hint_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ico 0 T → t₂ ∈ Ico 0 T → t₁ ≤ t₂ →
        ‖w t₁‖ ^ (-(L - 2)) - ‖w t₂‖ ^ (-(L - 2)) = ∫ τ in t₁..t₂, f τ :=
      fun {t₁ t₂} ht₁ ht₂ h12 ↦ by
        have ht2_max : (t₂ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht₂.2
        have hu_cont : ContinuousOn u (Icc 0 t₂) :=
          ncf_unit_continuousOn hH x y ℓ hw₀_ne ht₂.1 ht2_max
        have hf_cont : ContinuousOn f (Icc 0 t₂) :=
          continuousOn_const.mul
            ((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont)
        have hint12 : IntervalIntegrable f volume t₁ t₂ :=
          (hf_cont.mono (Icc_subset_Icc_left ht₁.1)).intervalIntegrable_of_Icc h12
        have hint_01 : IntervalIntegrable f volume 0 t₁ :=
          (hf_cont.mono (Icc_subset_Icc_right h12)).intervalIntegrable_of_Icc ht₁.1
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_01 hint12
        rw [hftc_T t₁ ht₁, hftc_T t₂ ht₂]
        dsimp only [f] at hadd ⊢
        linarith
    have hh_sandwich : ∀ t ∈ Ico (0 : ℝ) T, f t ≤ h t ∧ h t ≤ L * (L - 2) * N wstar := fun t ht ↦ by
      have hTt : 0 < T - t := sub_pos.mpr ht.2
      have hsub_bd : ∀ t' ∈ Ioo t T,
          (t' - t) * f t ≤ ‖w t‖ ^ (-(L - 2)) - ‖w t'‖ ^ (-(L - 2)) ∧
            ‖w t‖ ^ (-(L - 2)) - ‖w t'‖ ^ (-(L - 2)) ≤
              (t' - t) * (L * (L - 2) * N wstar) := fun t' ht' ↦ by
        have ht'_ico : t' ∈ Ico 0 T := ⟨ht.1.trans ht'.1.le, ht'.2⟩
        have ht'_max : (t' : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht'.2
        have hu_cont : ContinuousOn u (Icc 0 t') :=
          ncf_unit_continuousOn hH x y ℓ hw₀_ne ht'_ico.1 ht'_max
        have hf_cont : ContinuousOn f (Icc t t') :=
          continuousOn_const.mul
            (((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont).mono
              (Icc_subset_Icc_left ht.1))
        have hlow : ∫ _ in t..t', f t ≤ ∫ τ in t..t', f τ := by
          refine intervalIntegral.integral_mono_on ht'.1.le intervalIntegrable_const
            (hf_cont.intervalIntegrable_of_Icc ht'.1.le) fun τ hτ ↦ ?_
          exact hf_mono ht ⟨ht.1.trans hτ.1, hτ.2.trans_lt ht'.2⟩ hτ.1
        have hup : ∫ τ in t..t', f τ ≤ ∫ _ in t..t', L * (L - 2) * N wstar := by
          refine intervalIntegral.integral_mono_on ht'.1.le
            (hf_cont.intervalIntegrable_of_Icc ht'.1.le) intervalIntegrable_const fun τ hτ ↦ ?_
          have hbd := (hu_bound ht'_ico.1 ht'_max τ ⟨ht.1.trans hτ.1, hτ.2⟩).2
          exact mul_le_mul_of_nonneg_left hbd (mul_pos hL_pos hLm2_pos).le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlow hup
        rw [hint_diff ht ht'_ico ht'.1.le]
        exact ⟨hlow, hup⟩
      have hlim_sub : Tendsto (fun t' : ℝ ↦ ‖w t‖ ^ (-(L - 2)) - ‖w t'‖ ^ (-(L - 2)))
          (𝓝[<] T) (𝓝 (‖w t‖ ^ (-(L - 2)))) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hneg_rpow_lim
      have hlim_l : Tendsto (fun t' : ℝ ↦ (t' - t) * f t) (𝓝[<] T) (𝓝 ((T - t) * f t)) :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t).mul_const (f t)
      have hlim_r : Tendsto (fun t' : ℝ ↦ (t' - t) * (L * (L - 2) * N wstar)) (𝓝[<] T)
          (𝓝 ((T - t) * (L * (L - 2) * N wstar))) :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t).mul_const _
      have hl : (T - t) * f t ≤ ‖w t‖ ^ (-(L - 2)) := le_of_tendsto_of_tendsto hlim_l hlim_sub
        (mem_of_superset (Ioo_mem_nhdsLT ht.2) fun t' ht' ↦ (hsub_bd t' ht').1)
      have hr : ‖w t‖ ^ (-(L - 2)) ≤ (T - t) * (L * (L - 2) * N wstar) :=
        le_of_tendsto_of_tendsto hlim_sub hlim_r
          (mem_of_superset (Ioo_mem_nhdsLT ht.2) fun t' ht' ↦ (hsub_bd t' ht').2)
      refine ⟨?_, ?_⟩
      · dsimp [h]; rw [le_div_iff₀ hTt]; linarith
      · dsimp [h]; rw [div_le_iff₀ hTt]; linarith
    have hh_mono : MonotoneOn h (Ico 0 T) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      have ht1_pos : 0 < T - t₁ := sub_pos.mpr ht₁.2
      have ht2_max : (t₂ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht₂.2
      have hu_cont : ContinuousOn u (Icc 0 t₂) :=
        ncf_unit_continuousOn hH x y ℓ hw₀_ne ht₂.1 ht2_max
      have hf_cont : ContinuousOn f (Icc t₁ t₂) :=
        continuousOn_const.mul
          (((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont).mono
            (Icc_subset_Icc_left ht₁.1))
      have hint_le : ∫ τ in t₁..t₂, f τ ≤ (t₂ - t₁) * h t₂ := by
        calc ∫ τ in t₁..t₂, f τ ≤ ∫ _ in t₁..t₂, h t₂ := by
              refine intervalIntegral.integral_mono_on h12
                (hf_cont.intervalIntegrable_of_Icc h12) intervalIntegrable_const fun τ hτ ↦ ?_
              have hτ_ico : τ ∈ Ico 0 T := ⟨ht₁.1.trans hτ.1, hτ.2.trans_lt ht₂.2⟩
              exact (hf_mono hτ_ico ht₂ hτ.2).trans (hh_sandwich t₂ ht₂).1
          _ = (t₂ - t₁) * h t₂ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have h1 : (T - t₁) * h t₁ = ‖w t₁‖ ^ (-(L - 2)) := by
        dsimp [h]; field_simp [ht1_pos.ne']
      have h2 : (T - t₂) * h t₂ = ‖w t₂‖ ^ (-(L - 2)) := by
        dsimp [h]; field_simp [(sub_pos.mpr ht₂.2).ne']
      have hmul : (T - t₁) * h t₁ ≤ (T - t₁) * h t₂ := by
        calc (T - t₁) * h t₁ = ‖w t₁‖ ^ (-(L - 2)) := h1
          _ = ‖w t₂‖ ^ (-(L - 2)) + ∫ τ in t₁..t₂, f τ := by
              linarith [hint_diff ht₁ ht₂ h12]
          _ = (T - t₂) * h t₂ + ∫ τ in t₁..t₂, f τ := by rw [h2]
          _ ≤ (T - t₂) * h t₂ + (t₂ - t₁) * h t₂ := add_le_add le_rfl hint_le
          _ = (T - t₁) * h t₂ := by ring
      exact le_of_mul_le_mul_left hmul ht1_pos
    have hh_pos : ∀ t ∈ Ico (0 : ℝ) T, 0 < h t := fun t ht ↦ by
      have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
      have hwt_ne : w t ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne ht.1 ht_max
      exact div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hwt_ne) _) (sub_pos.mpr ht.2)
    -- Alignment rate via Gronwall
    have halign_rate : ∀ t ∈ Ico (0 : ℝ) T,
        1 - γ * (1 - t / T) ^ (Δ / (L * (L - 2) * N wstar)) ≤ ⟪wstar, w t⟫_ℝ / ‖w t‖ :=
      fun t ht ↦ by
        have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
        have hu_cont : ContinuousOn u (Icc 0 t) :=
          ncf_unit_continuousOn hH x y ℓ hw₀_ne ht.1 ht_max
        let V : ℝ → ℝ := fun s ↦ 1 - ⟪wstar, u s⟫_ℝ
        let V' : ℝ → ℝ := fun s ↦
          -(‖w s‖ ^ (L - 2) * (⟪wstar, ∇ N (u s)⟫_ℝ - L * N (u s) * ⟪wstar, u s⟫_ℝ))
        let α : ℝ := 1 / (L * (L - 2) * N wstar)
        have hα_pos : 0 < α := by positivity
        let gr : ℝ → ℝ := fun s ↦ -(α * Δ) / (T - s)
        have hV_cont : ContinuousOn V (Icc 0 t) :=
          continuousOn_const.sub (continuousOn_const.inner hu_cont)
        have hV_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
          ((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).sub
            (ncf_unit_align_hasDerivWithinAt hH x y ℓ hw₀_ne ht.1 ht_max hs)).congr_deriv (by ring)
        have hgr_cont : ContinuousOn gr (Icc 0 t) := by
          refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
          linarith [hs.2, ht.2]
        have hV_le : ∀ s ∈ Ico 0 t, V' s ≤ gr s * V s + 0 := fun s hs ↦ by
          have hs_ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr hs_ico.2
          have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max
          have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
          have hus : ‖u s‖ = 1 := by
            dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
              inv_mul_cancel₀ hws_pos.ne']
          have hinner_s : 1 - γ ≤ ⟪u s, wstar⟫_ℝ := by
            rw [real_inner_comm]
            exact (hinv_cone t ht.1 ht_max s (Ico_subset_Icc_self hs)).le
          have hcone_s := (hcone_all (u s) hus hinner_s).2.1
          have hdist : ‖u s - wstar‖ ^ 2 = 2 * V s := by
            dsimp [V]
            have h1 := one_sub_inner_unit_eq hus hwstar
            rw [real_inner_comm] at h1
            linarith
          have hVs_nn : 0 ≤ V s := by dsimp [V]; linarith [hdist, sq_nonneg ‖u s - wstar‖]
          have hhs_le : h s ≤ 1 / α := by
            simpa only [α, one_div_one_div] using (hh_sandwich s hs_ico).2
          have hws_rpow_ge : α / (T - s) ≤ ‖w s‖ ^ (L - 2) := by
            have hTs : 0 < T - s := sub_pos.mpr hs_ico.2
            have hs_neg : ‖w s‖ ^ (-(L - 2)) ≤ (T - s) / α := by
              have h1 : ‖w s‖ ^ (-(L - 2)) ≤ (1 / α) * (T - s) := (div_le_iff₀ hTs).mp hhs_le
              calc ‖w s‖ ^ (-(L - 2)) ≤ (1 / α) * (T - s) := h1
                _ = (T - s) / α := by ring
            have hinv_eq : ((T - s) / α)⁻¹ = α / (T - s) := by field_simp
            have hrpow_inv : (‖w s‖ ^ (-(L - 2)))⁻¹ = ‖w s‖ ^ (L - 2) := by
              rw [Real.rpow_neg hws_pos.le, inv_inv]
            rw [← hinv_eq, ← hrpow_inv]
            exact inv_anti₀ (Real.rpow_pos_of_pos hws_pos _) hs_neg
          have hinner_ge : Δ * V s ≤ ⟪wstar, ∇ N (u s)⟫_ℝ - L * N (u s) * ⟪wstar, u s⟫_ℝ := by
            rw [hdist] at hcone_s
            linarith [real_inner_comm (u s) wstar]
          have hΔV_nn : 0 ≤ Δ * V s := mul_nonneg hΔ.le hVs_nn
          have hprod : (α / (T - s)) * (Δ * V s) ≤
              ‖w s‖ ^ (L - 2) * (⟪wstar, ∇ N (u s)⟫_ℝ - L * N (u s) * ⟪wstar, u s⟫_ℝ) :=
            mul_le_mul hws_rpow_ge hinner_ge hΔV_nn (Real.rpow_nonneg hws_pos.le _)
          have heq_lhs : (α / (T - s)) * (Δ * V s) = -gr s * V s := by
            dsimp [gr]; ring
          dsimp [V']
          linarith
        have hgron := gronwall_linear_inhomog ht.1 hV_cont hV_d hgr_cont continuousOn_const hV_le
          t ⟨ht.1, le_rfl⟩
        dsimp only at hgron
        have hint0 : ∫ s in (0 : ℝ)..t,
            Real.exp (-∫ r in (0 : ℝ)..s, gr r) * (0 : ℝ) = 0 := by simp
        have hexp_eval : Real.exp (-∫ s in (0 : ℝ)..t, gr s) = (1 - t / T) ^ (-(α * Δ)) :=
          exp_neg_integral_div_sub hT_pos (-(α * Δ)) ht
        have hP_inv : (Real.exp (-∫ s in (0 : ℝ)..t, gr s))⁻¹ = (1 - t / T) ^ (α * Δ) := by
          have h1mt_pos : 0 < 1 - t / T := by
            rw [sub_pos, div_lt_one hT_pos]; exact ht.2
          rw [hexp_eval, Real.rpow_neg h1mt_pos.le, inv_inv]
        have hV0 : V 0 ≤ γ := by
          dsimp [V, u, w]; rw [ncfSol_zero, hw₀, inv_one, one_smul]; linarith
        have h1mt_nn : 0 ≤ (1 - t / T) ^ (α * Δ) :=
          Real.rpow_nonneg (by rw [sub_nonneg, div_le_one hT_pos]; exact ht.2.le) _
        have hVt : V t ≤ γ * (1 - t / T) ^ (Δ / (L * (L - 2) * N wstar)) := by
          have hexp_eq : α * Δ = Δ / (L * (L - 2) * N wstar) := by dsimp [α]; ring
          calc V t ≤ (Real.exp (-∫ s in (0 : ℝ)..t, gr s))⁻¹ * V 0 := by
                rw [hint0, add_zero] at hgron; exact hgron
            _ = (1 - t / T) ^ (α * Δ) * V 0 := by rw [hP_inv]
            _ ≤ (1 - t / T) ^ (α * Δ) * γ := mul_le_mul_of_nonneg_left hV0 h1mt_nn
            _ = γ * (1 - t / T) ^ (Δ / (L * (L - 2) * N wstar)) := by rw [hexp_eq, mul_comm]
        have hdiv : ⟪wstar, w t⟫_ℝ / ‖w t‖ = ⟪wstar, u t⟫_ℝ := by
          dsimp [u]; rw [real_inner_smul_right, inv_mul_eq_div]
        rw [hdiv]; dsimp [V] at hVt; linarith
    -- Properties of `g(t) := (T - t)^(1/(L-2)) • w(t)`
    let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • w t
    have hg_eq : ∀ t ∈ Ico (0 : ℝ) T, w t = ((T - t) ^ (1 / (L - 2)))⁻¹ • g t := fun t ht ↦ by
      have hpow_pos : 0 < (T - t) ^ (1 / (L - 2)) :=
        Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
      dsimp [g]; rw [smul_smul, inv_mul_cancel₀ hpow_pos.ne', one_smul]
    have hg_pow_eq : ∀ t ∈ Ico (0 : ℝ) T, ‖g t‖ ^ (L - 2) = (h t)⁻¹ := fun t ht ↦ by
      have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
      have hpow_pos : 0 < (T - t) ^ (1 / (L - 2)) := Real.rpow_pos_of_pos hTt_pos _
      have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
      have hwt_pos : 0 < ‖w t‖ := norm_pos_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₀_ne ht.1 ht_max)
      dsimp [g, h]
      rw [norm_smul, Real.norm_of_nonneg hpow_pos.le,
        Real.mul_rpow hpow_pos.le hwt_pos.le, ← Real.rpow_mul hTt_pos.le,
        one_div_mul_cancel hLm2_pos.ne', Real.rpow_one, inv_div, div_eq_mul_inv,
        Real.rpow_neg hwt_pos.le, inv_inv]
    have hg_anti : AntitoneOn (fun t : ℝ ↦ ‖g t‖) (Ico 0 T) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
      have hinv_le : (h t₂)⁻¹ ≤ (h t₁)⁻¹ := inv_anti₀ (hh_pos t₁ ht₁) (hh_mono ht₁ ht₂ h12)
      rw [← hg_pow_eq t₁ ht₁, ← hg_pow_eq t₂ ht₂] at hinv_le
      have h1 : (‖g t₂‖ ^ (L - 2)) ^ (1 / (L - 2)) ≤ (‖g t₁‖ ^ (L - 2)) ^ (1 / (L - 2)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hinv_le (one_div_pos.mpr hLm2_pos).le
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hLm2_pos.ne', Real.rpow_one, Real.rpow_one] at h1
    have hg0 : ‖g 0‖ ^ (L - 2) = T := by
      rw [hg_pow_eq 0 ⟨le_rfl, hT_pos⟩]
      dsimp [h, w]; rw [ncfSol_zero, hw₀, Real.one_rpow, sub_zero, one_div, inv_inv]
    have hu_lim : Tendsto u (𝓝[<] T) (𝓝 wstar) := by
      have hpow_lim : Tendsto (fun t : ℝ ↦ γ * (1 - t / T) ^ (Δ / (L * (L - 2) * N wstar)))
          (𝓝[<] T) (𝓝 0) := by
        have hbase : Tendsto (fun t : ℝ ↦ 1 - t / T) (𝓝[<] T) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ 1 - t / T) (𝓝[<] T) (𝓝 (1 - T / T)) :=
            ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const T).const_sub 1
          rwa [div_self hT_pos.ne', sub_self] at h1
        have hexp_pos : 0 < Δ / (L * (L - 2) * N wstar) := by positivity
        have hrp := hbase.rpow_const (Or.inr hexp_pos.le)
        rw [Real.zero_rpow hexp_pos.ne'] at hrp
        simpa only [mul_zero] using hrp.const_mul γ
      have hnorm_sq_lim : Tendsto (fun t : ℝ ↦ ‖u t - wstar‖ ^ 2) (𝓝[<] T) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [mul_zero] using hpow_lim.const_mul 2)
          (Eventually.of_forall fun t ↦ sq_nonneg _) ?_
        filter_upwards [Ico_mem_nhdsLT hT_pos] with t ht
        have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax_iff.mpr ht.2
        have hwt_ne : w t ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne ht.1 ht_max
        have hwt_pos : 0 < ‖w t‖ := norm_pos_iff.mpr hwt_ne
        have hut : ‖u t‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwt_pos.le),
            inv_mul_cancel₀ hwt_pos.ne']
        have h1 := one_sub_inner_unit_eq hut hwstar
        have hrate := halign_rate t ht
        have hdiv : ⟪wstar, w t⟫_ℝ / ‖w t‖ = ⟪u t, wstar⟫_ℝ := by
          rw [real_inner_comm]; dsimp [u]; rw [real_inner_smul_left, inv_mul_eq_div]
        rw [hdiv] at hrate
        linarith
      have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖u t - wstar‖) (𝓝[<] T) (𝓝 0) := by
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_lim
        simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
    have hh_lim : Tendsto h (𝓝[<] T) (𝓝 (L * (L - 2) * N wstar)) := by
      have hN_tend : Tendsto (fun t ↦ N (u t)) (𝓝[<] T) (𝓝 (N wstar)) :=
        ((neuralCorrelation_differentiable hH x y ℓ).continuous.tendsto wstar).comp hu_lim
      have hf_lim : Tendsto f (𝓝[<] T) (𝓝 (L * (L - 2) * N wstar)) :=
        hN_tend.const_mul (L * (L - 2))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_lim tendsto_const_nhds
        (mem_of_superset (Ico_mem_nhdsLT hT_pos) fun t ht ↦ (hh_sandwich t ht).1)
        (mem_of_superset (Ico_mem_nhdsLT hT_pos) fun t ht ↦ (hh_sandwich t ht).2)
    have hg_lim : Tendsto (fun t : ℝ ↦ ‖g t‖ ^ (L - 2)) (𝓝[<] T)
        (𝓝 (1 / (L * (L - 2) * N wstar))) := by
      have hinv := hh_lim.inv₀ (by positivity)
      rw [← one_div] at hinv
      refine hinv.congr' ?_
      filter_upwards [Ico_mem_nhdsLT hT_pos] with t ht
      exact (hg_pow_eq t ht).symm
    exact ⟨hN₀_pos, T, hT_pos, rfl, hT_bounds.1, hT_bounds.2, hblow, hstrict_norm,
      halign_rate, hg_eq, hg_anti, hg0, hg_lim⟩

end NCFRateDeep

end Papers.arxiv_2502_15952
