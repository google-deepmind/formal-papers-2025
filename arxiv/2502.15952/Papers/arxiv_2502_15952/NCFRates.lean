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

public import Papers.arxiv_2502_15952.FlowEstimates
public import Papers.arxiv_2502_15952.KKTLocal

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NCF Gradient Flow Rate Estimates for Two-Homogeneous Networks (`rate_ineq_2hm`)

Formalization of the shared NCF spherical-flow calculus lemmas and Lemma `\label{rate_ineq_2hm}`
from Kumar & Haupt, `arXiv:2502.15952v3`. (Lemma `\label{rate_ineq}` for `L > 2` lives in
`Papers.arxiv_2502_15952.DeepNCFRates`.)

## Main declarations

* `ncf_norm_sq_deriv`, `ncf_norm_sq_hasDerivAt`, `ncf_norm_sq_rpow_hasDerivWithinAt`,
  `ncf_norm_sq_rpow_hasDerivAt`, `ncf_unit_align_hasDerivWithinAt`, `ncf_unit_continuousOn`,
  `ncf_unit_cone_invariant_on`, `ncf_unit_mono_ncf_on`: calculus, cone-invariance, and
  normalized-NCF monotonicity along `ncfSol`.
* `ncf_rate_twoHomog`: Lemma `\label{rate_ineq_2hm}` for 2-homogeneous networks near a
  $\Delta$-second-order positive KKT point `w_*`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{rate_ineq_2hm}`: `ncf_rate_twoHomog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section NCFRateHelpers

variable {d k n : ℕ}

lemma norm_sq_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] {v : E} (hv : v ≠ 0) :
    0 < ‖v‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr hv)

lemma rpow_neg_half_norm_sq {E : Type*} [NormedAddCommGroup E] {v : E} (hv : v ≠ 0) :
    (‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖v‖⁻¹ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc (‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) = (‖v‖ ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_two]
    _ = ‖v‖ ^ ((2 : ℝ) * -(1 / 2 : ℝ)) := (Real.rpow_mul hpos.le _ _).symm
    _ = ‖v‖ ^ (-1 : ℝ) := by norm_num
    _ = ‖v‖⁻¹ := Real.rpow_neg_one ‖v‖

lemma rpow_norm_sq_eq {E : Type*} [NormedAddCommGroup E] {v : E} (hv : v ≠ 0) (p : ℝ) :
    (‖v‖ ^ 2) ^ p = ‖v‖ ^ (2 * p) := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc (‖v‖ ^ 2) ^ p = (‖v‖ ^ (2 : ℝ)) ^ p := by rw [Real.rpow_two]
    _ = ‖v‖ ^ ((2 : ℝ) * p) := (Real.rpow_mul hpos.le _ _).symm

lemma ncf_norm_sq_deriv {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {L : ℝ} (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} {b s : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) (hs : s ∈ Ico 0 b) :
    HasDerivWithinAt (fun τ ↦ ‖ncfSol H x y ℓ w₀ τ‖ ^ 2)
      (2 * L * neuralCorrelation H x y ℓ (ncfSol H x y ℓ w₀ s)) (Ici s) s := by
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  have hsq := ODE.hasDerivWithinAt_norm_sq (hloc.hasDerivWithinAt_Ici hs)
  have heul := euler_inner_gradient_self (neuralCorrelation_isPosHomog hH x y ℓ)
    (neuralCorrelation_differentiable hH x y ℓ (ncfSol H x y ℓ w₀ s))
  refine hsq.congr_deriv ?_
  rw [heul]; ring

lemma ncf_norm_sq_hasDerivAt {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {L : ℝ} (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} {b s : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) (hs : s ∈ Ioo 0 b) :
    HasDerivAt (fun τ ↦ ‖ncfSol H x y ℓ w₀ τ‖ ^ 2)
      (2 * L * neuralCorrelation H x y ℓ (ncfSol H x y ℓ w₀ s)) s := by
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  have h1 : HasDerivAt (fun τ ↦ innerSL ℝ (ncfSol H x y ℓ w₀ τ))
      (innerSL ℝ (∇ (neuralCorrelation H x y ℓ) (ncfSol H x y ℓ w₀ s))) s :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin k) →L[ℝ]
      EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hloc.hasDerivAt hs)
  have hsq : HasDerivAt (fun τ ↦ ‖ncfSol H x y ℓ w₀ τ‖ ^ 2)
      (⟪∇ (neuralCorrelation H x y ℓ) (ncfSol H x y ℓ w₀ s), ncfSol H x y ℓ w₀ s⟫_ℝ +
        ⟪ncfSol H x y ℓ w₀ s, ∇ (neuralCorrelation H x y ℓ) (ncfSol H x y ℓ w₀ s)⟫_ℝ) s := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      h1.clm_apply (hloc.hasDerivAt hs)
  have heul := euler_inner_gradient_self (neuralCorrelation_isPosHomog hH x y ℓ)
    (neuralCorrelation_differentiable hH x y ℓ (ncfSol H x y ℓ w₀ s))
  refine hsq.congr_deriv ?_
  have hc : ⟪∇ (neuralCorrelation H x y ℓ) (ncfSol H x y ℓ w₀ s),
      ncfSol H x y ℓ w₀ s⟫_ℝ = L * neuralCorrelation H x y ℓ (ncfSol H x y ℓ w₀ s) := by
    rw [real_inner_comm]; exact heul
  rw [hc, heul]; ring

lemma ncf_norm_sq_rpow_hasDerivWithinAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b s : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) (hs : s ∈ Ico 0 b)
    (p : ℝ) :
    HasDerivWithinAt (fun τ ↦ (‖ncfSol H x y ℓ w₀ τ‖ ^ 2) ^ p)
      (2 * p * L * ‖ncfSol H x y ℓ w₀ s‖ ^ (2 * p + L - 2) *
        neuralCorrelation H x y ℓ
          (‖ncfSol H x y ℓ w₀ s‖⁻¹ • ncfSol H x y ℓ w₀ s)) (Ici s) s := by
  let w := ncfSol H x y ℓ w₀
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hb_max
  have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs.1 hs_max
  have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
  have hsq_pos : 0 < ‖w s‖ ^ 2 := norm_sq_pos_of_ne_zero hws_ne
  have hder := (Real.hasDerivAt_rpow_const (x := ‖w s‖ ^ 2) (p := p)
    (Or.inl hsq_pos.ne')).comp_hasDerivWithinAt s (ncf_norm_sq_deriv hH x y ℓ hb hb_max hs)
  refine hder.congr_deriv ?_
  have hpow1 : (‖w s‖ ^ 2) ^ (p - 1) = ‖w s‖ ^ (2 * p - 2) := by
    rw [rpow_norm_sq_eq hws_ne]; congr 1; ring
  have hw_eq : w s = ‖w s‖ • (‖w s‖⁻¹ • w s) := by
    rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
  have hNw : N (w s) = ‖w s‖ ^ L * N (‖w s‖⁻¹ • w s) := by
    have hh := hN_hom hws_pos (‖w s‖⁻¹ • w s)
    dsimp only [N]; rw [← hw_eq] at hh; exact hh
  have hpow2 : ‖w s‖ ^ (2 * p - 2) * ‖w s‖ ^ L = ‖w s‖ ^ (2 * p + L - 2) := by
    rw [← Real.rpow_add hws_pos]; congr 1; ring
  calc p * (‖w s‖ ^ 2) ^ (p - 1) * (2 * L * N (w s))
      = 2 * p * L * (‖w s‖ ^ (2 * p - 2) * (‖w s‖ ^ L * N (‖w s‖⁻¹ • w s))) := by
          rw [hpow1, hNw]; ring
    _ = 2 * p * L * (‖w s‖ ^ (2 * p - 2) * ‖w s‖ ^ L) * N (‖w s‖⁻¹ • w s) := by ring
    _ = 2 * p * L * ‖w s‖ ^ (2 * p + L - 2) * N (‖w s‖⁻¹ • w s) := by rw [hpow2]

lemma ncf_norm_sq_rpow_hasDerivAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b s : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) (hs : s ∈ Ioo 0 b)
    (p : ℝ) :
    HasDerivAt (fun τ ↦ (‖ncfSol H x y ℓ w₀ τ‖ ^ 2) ^ p)
      (2 * p * L * ‖ncfSol H x y ℓ w₀ s‖ ^ (2 * p + L - 2) *
        neuralCorrelation H x y ℓ
          (‖ncfSol H x y ℓ w₀ s‖⁻¹ • ncfSol H x y ℓ w₀ s)) s := by
  let w := ncfSol H x y ℓ w₀
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hb_max
  have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs.1.le hs_max
  have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
  have hsq_pos : 0 < ‖w s‖ ^ 2 := norm_sq_pos_of_ne_zero hws_ne
  have hder := (Real.hasDerivAt_rpow_const (x := ‖w s‖ ^ 2) (p := p)
    (Or.inl hsq_pos.ne')).comp s (ncf_norm_sq_hasDerivAt hH x y ℓ hb hb_max hs)
  refine hder.congr_deriv ?_
  have hpow1 : (‖w s‖ ^ 2) ^ (p - 1) = ‖w s‖ ^ (2 * p - 2) := by
    rw [rpow_norm_sq_eq hws_ne]; congr 1; ring
  have hw_eq : w s = ‖w s‖ • (‖w s‖⁻¹ • w s) := by
    rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
  have hNw : N (w s) = ‖w s‖ ^ L * N (‖w s‖⁻¹ • w s) := by
    have hh := hN_hom hws_pos (‖w s‖⁻¹ • w s)
    dsimp only [N]; rw [← hw_eq] at hh; exact hh
  have hpow2 : ‖w s‖ ^ (2 * p - 2) * ‖w s‖ ^ L = ‖w s‖ ^ (2 * p + L - 2) := by
    rw [← Real.rpow_add hws_pos]; congr 1; ring
  calc p * (‖w s‖ ^ 2) ^ (p - 1) * (2 * L * N (w s))
      = 2 * p * L * (‖w s‖ ^ (2 * p - 2) * (‖w s‖ ^ L * N (‖w s‖⁻¹ • w s))) := by
          rw [hpow1, hNw]; ring
    _ = 2 * p * L * (‖w s‖ ^ (2 * p - 2) * ‖w s‖ ^ L) * N (‖w s‖⁻¹ • w s) := by ring
    _ = 2 * p * L * ‖w s‖ ^ (2 * p + L - 2) * N (‖w s‖⁻¹ • w s) := by rw [hpow2]

lemma ncf_unit_align_hasDerivWithinAt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ wstar : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b s : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) (hs : s ∈ Ico 0 b) :
    let w := ncfSol H x y ℓ w₀
    let u := fun τ ↦ ‖w τ‖⁻¹ • w τ
    let N := neuralCorrelation H x y ℓ
    HasDerivWithinAt (fun τ ↦ ⟪wstar, u τ⟫_ℝ)
      (‖w s‖ ^ (L - 2) * (⟪wstar, ∇ N (u s)⟫_ℝ - L * N (u s) * ⟪wstar, u s⟫_ℝ)) (Ici s) s := by
  intro w u N
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hb_max
  have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs.1 hs_max
  have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
  have hinv_d := ncf_norm_sq_rpow_hasDerivWithinAt hH x y ℓ hw₀ hb hb_max hs (-(1 / 2 : ℝ))
  have hfn_eq : (fun τ ↦ ⟪wstar, u τ⟫_ℝ) =ᶠ[𝓝[Ici s] s]
      fun τ ↦ (‖w τ‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ⟪wstar, w τ⟫_ℝ := by
    have hmem : Ico 0 b ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs.2, fun τ hτ ↦ ⟨hs.1.trans hτ.2, hτ.1⟩⟩
    filter_upwards [hmem] with τ hτ
    have hτ_max : (τ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2.le) hb_max
    have hne : w τ ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hτ.1 hτ_max
    dsimp only [u]
    rw [real_inner_smul_right, rpow_neg_half_norm_sq hne]
  have hinner_d : HasDerivWithinAt (fun τ ↦ ⟪wstar, w τ⟫_ℝ) ⟪wstar, ∇ N (w s)⟫_ℝ (Ici s) s := by
    let phi := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) wstar
    exact phi.hasFDerivAt.comp_hasDerivWithinAt s (hloc.hasDerivWithinAt_Ici hs)
  have hprod := hinv_d.mul hinner_d
  refine (hprod.congr_of_eventuallyEq hfn_eq ?_).congr_deriv ?_
  · dsimp only [u]
    change ⟪wstar, ‖w s‖⁻¹ • w s⟫_ℝ = (‖w s‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ⟪wstar, w s⟫_ℝ
    rw [real_inner_smul_right, rpow_neg_half_norm_sq hws_ne]
  · have hpow_m : 2 * -(1 / 2 : ℝ) + L - 2 = L - 3 := by ring
    have hw_eq : w s = ‖w s‖ • u s := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
    have hpow_g : ∇ N (w s) = ‖w s‖ ^ (L - 1) • ∇ N (u s) := by
      have hg := euler_gradient_smul hN_hom hws_pos (u s)
      dsimp only [N]; rw [← hw_eq] at hg; exact hg
    have hpow_a : ‖w s‖ ^ (L - 3) * ⟪wstar, w s⟫_ℝ = ‖w s‖ ^ (L - 2) * ⟪wstar, u s⟫_ℝ := by
      have h1 : ⟪wstar, w s⟫_ℝ = ‖w s‖ * ⟪wstar, u s⟫_ℝ := by
        conv_lhs => rw [hw_eq]
        rw [real_inner_smul_right]
      calc ‖w s‖ ^ (L - 3) * ⟪wstar, w s⟫_ℝ
          = ‖w s‖ ^ (L - 3) * (‖w s‖ * ⟪wstar, u s⟫_ℝ) := by rw [h1]
        _ = (‖w s‖ ^ (L - 3) * ‖w s‖ ^ (1 : ℝ)) * ⟪wstar, u s⟫_ℝ := by
            rw [Real.rpow_one]; ring
        _ = ‖w s‖ ^ (L - 2) * ⟪wstar, u s⟫_ℝ := by
            rw [← Real.rpow_add hws_pos]; congr 2; ring
    have hpow_b : ‖w s‖⁻¹ * ‖w s‖ ^ (L - 1) = ‖w s‖ ^ (L - 2) := by
      rw [← Real.rpow_neg_one ‖w s‖, ← Real.rpow_add hws_pos]; congr 1; ring
    change (2 * -(1 / 2 : ℝ) * L * ‖w s‖ ^ (2 * -(1 / 2 : ℝ) + L - 2) * N (u s)) *
        ⟪wstar, w s⟫_ℝ + (‖w s‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ⟪wstar, ∇ N (w s)⟫_ℝ = _
    rw [hpow_m, rpow_neg_half_norm_sq hws_ne, hpow_g, real_inner_smul_right]
    calc (2 * -(1 / 2 : ℝ) * L * ‖w s‖ ^ (L - 3) * N (u s)) * ⟪wstar, w s⟫_ℝ +
            ‖w s‖⁻¹ * (‖w s‖ ^ (L - 1) * ⟪wstar, ∇ N (u s)⟫_ℝ)
        = -(L * N (u s) * (‖w s‖ ^ (L - 3) * ⟪wstar, w s⟫_ℝ)) +
            (‖w s‖⁻¹ * ‖w s‖ ^ (L - 1)) * ⟪wstar, ∇ N (u s)⟫_ℝ := by ring
      _ = -(L * N (u s) * (‖w s‖ ^ (L - 2) * ⟪wstar, u s⟫_ℝ)) +
            ‖w s‖ ^ (L - 2) * ⟪wstar, ∇ N (u s)⟫_ℝ := by rw [hpow_a, hpow_b]
      _ = ‖w s‖ ^ (L - 2) * (⟪wstar, ∇ N (u s)⟫_ℝ - L * N (u s) * ⟪wstar, u s⟫_ℝ) := by ring

lemma ncf_unit_continuousOn
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) :
    ContinuousOn (fun τ ↦ ‖ncfSol H x y ℓ w₀ τ‖⁻¹ • ncfSol H x y ℓ w₀ τ) (Icc 0 b) := by
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  refine (ContinuousOn.inv₀ hloc.continuousOn.norm fun τ hτ ↦ ?_).smul hloc.continuousOn
  have hτ_max : (τ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2) hb_max
  exact norm_ne_zero_iff.mpr (ncfSol_ne_zero hH x y ℓ hw₀ hτ.1 hτ_max)

lemma ncf_unit_cone_invariant_on
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ γ : ℝ}
    (hΔ : 0 < Δ)
    (hcone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ (neuralCorrelation H x y ℓ) u⟫_ℝ -
          L * neuralCorrelation H x y ℓ u * ⟪wstar, u⟫_ℝ)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : ‖w₀‖ = 1) (hinit : 1 - γ < ⟪wstar, w₀⟫_ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) :
    ∀ t ∈ Icc 0 b, 1 - γ < ⟪wstar, ‖ncfSol H x y ℓ w₀ t‖⁻¹ • ncfSol H x y ℓ w₀ t⟫_ℝ := by
  let w := ncfSol H x y ℓ w₀
  let u := fun τ ↦ ‖w τ‖⁻¹ • w τ
  let q : ℝ → ℝ := fun τ ↦ ⟪wstar, u τ⟫_ℝ
  have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀; linarith
  have hu_cont : ContinuousOn u (Icc 0 b) := ncf_unit_continuousOn hH x y ℓ hw₀_ne hb hb_max
  have hq_cont : ContinuousOn q (Icc 0 b) := continuousOn_const.inner hu_cont
  let S : Set ℝ := {t ∈ Icc 0 b | q t ≤ 1 - γ}
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨t', ht'⟩ := nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S := hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let Tbar := sInf S
    have hmem : Tbar ∈ S := hS_closed.csInf_mem ⟨t', ht'⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hTbar_pos : 0 < Tbar := by
      refine lt_of_le_of_ne hmem.1.1 fun h0 ↦ ?_
      have hq0 : q 0 = ⟪wstar, w₀⟫_ℝ := by
        dsimp [q, u, w]; rw [ncfSol_zero, hw₀, inv_one, one_smul]
      have := hmem.2
      rw [← h0, hq0] at this
      linarith
    have hTbar_max : (Tbar : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmem.1.2) hb_max
    have hq_neg_cont : ContinuousOn (fun τ ↦ -q τ) (Icc 0 Tbar) :=
      (hq_cont.mono (Icc_subset_Icc_right hmem.1.2)).neg
    have hq_neg_d : ∀ s ∈ Ico 0 Tbar, HasDerivWithinAt (fun τ ↦ -q τ)
        (-(‖w s‖ ^ (L - 2) * (⟪wstar, ∇ (neuralCorrelation H x y ℓ) (u s)⟫_ℝ -
          L * neuralCorrelation H x y ℓ (u s) * ⟪wstar, u s⟫_ℝ))) (Ici s) s :=
      fun s hs ↦ (ncf_unit_align_hasDerivWithinAt hH x y ℓ hw₀_ne hTbar_pos.le hTbar_max hs).neg
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      hq_neg_cont hq_neg_d
      (fun s hs ↦ by
        have hlt_s : 1 - γ < q s := by
          by_contra hle_s
          exact (not_le_of_gt hs.2)
            (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle_s⟩)
        have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.le.trans hmem.1.2)) hb_max
        have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max
        have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
        have hus_norm : ‖u s‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
            inv_mul_cancel₀ hws_pos.ne']
        have hcone_s := hcone (u s) hus_norm (by rw [real_inner_comm]; exact hlt_s.le)
        have hpos_rhs : 0 ≤ ⟪wstar, ∇ (neuralCorrelation H x y ℓ) (u s)⟫_ℝ -
            L * neuralCorrelation H x y ℓ (u s) * ⟪wstar, u s⟫_ℝ := by
          have hsq : 0 ≤ (Δ / 2) * ‖u s - wstar‖ ^ 2 := by positivity
          linarith [hcone_s, real_inner_comm (u s) wstar]
        have hpow_nn : 0 ≤ ‖w s‖ ^ (L - 2) := Real.rpow_nonneg hws_pos.le _
        have hmul_nn : 0 ≤ ‖w s‖ ^ (L - 2) *
            (⟪wstar, ∇ (neuralCorrelation H x y ℓ) (u s)⟫_ℝ -
              L * neuralCorrelation H x y ℓ (u s) * ⟪wstar, u s⟫_ℝ) :=
          mul_nonneg hpow_nn hpos_rhs
        simpa only [zero_mul, neg_zero] using neg_nonpos.mpr hmul_nn)
      ⟨hTbar_pos.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    have hq0 : q 0 = ⟪wstar, w₀⟫_ℝ := by
      dsimp [q, u, w]; rw [ncfSol_zero, hw₀, inv_one, one_smul]
    have := hmem.2
    linarith
  intro t ht
  by_contra hle_t
  have hmem : t ∈ S := ⟨ht, not_lt.mp hle_t⟩
  rw [hS_empty] at hmem
  exact hmem

lemma ncf_unit_mono_ncf_on
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (hb_max : (b : WithTop ℝ) < ncfMaxTime H x y ℓ w₀) :
    MonotoneOn (fun t ↦ neuralCorrelation H x y ℓ (‖ncfSol H x y ℓ w₀ t‖⁻¹ • ncfSol H x y ℓ w₀ t))
      (Icc 0 b) := by
  let w := ncfSol H x y ℓ w₀
  let u := fun τ ↦ ‖w τ‖⁻¹ • w τ
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hN_diff := neuralCorrelation_differentiable hH x y ℓ
  have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ hb hb_max
  have hu_cont : ContinuousOn u (Icc 0 b) := ncf_unit_continuousOn hH x y ℓ hw₀ hb hb_max
  have hNu_cont : ContinuousOn (fun τ ↦ N (u τ)) (Icc 0 b) :=
    (neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hneg_cont : ContinuousOn (fun τ ↦ -N (u τ)) (Icc t₁ t₂) :=
    (hNu_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)).neg
  have hneg_d : ∀ s ∈ Ico t₁ t₂, HasDerivWithinAt (fun τ ↦ -N (u τ))
      (-(‖w s‖ ^ (L - 2) * (‖∇ N (u s)‖ ^ 2 - ⟪u s, ∇ N (u s)⟫_ℝ ^ 2))) (Ici s) s :=
    fun s hs ↦ by
      have hs0b : s ∈ Ico 0 b := ⟨ht₁.1.trans hs.1, hs.2.trans_le ht₂.2⟩
      have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs0b.2.le) hb_max
      have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs0b.1 hs_max
      have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
      have hpow_d := ncf_norm_sq_rpow_hasDerivWithinAt hH x y ℓ hw₀ hb hb_max hs0b (-(L / 2))
      have hN_d : HasDerivWithinAt (fun τ ↦ N (w τ)) (‖∇ N (w s)‖ ^ 2) (Ici s) s := by
        have hg_eq := neuralCorrelation_gradient_eq hH x y ℓ (w s)
        have hgrad : HasGradientAt (neuralCorrelation H x y ℓ) (∇ N (w s)) (w s) := by
          dsimp only [N]; rw [hg_eq]; exact neuralCorrelation_hasGradientAt hH x y ℓ (w s)
        have hd := (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp_hasDerivWithinAt s
          (hloc.hasDerivWithinAt_Ici hs0b)
        refine hd.congr_deriv ?_
        change InnerProductSpace.toDual ℝ _ (∇ N (w s)) (∇ N (w s)) = _
        rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
      have hfn_eq : (fun τ ↦ N (u τ)) =ᶠ[𝓝[Ici s] s]
          fun τ ↦ (‖w τ‖ ^ 2) ^ (-(L / 2)) * N (w τ) := by
        have hmem : Ico 0 b ∈ 𝓝[Ici s] s :=
          mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs0b.2, fun τ hτ ↦ ⟨hs0b.1.trans hτ.2, hτ.1⟩⟩
        filter_upwards [hmem] with τ hτ
        have hτ_max : (τ : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2.le) hb_max
        have hne : w τ ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hτ.1 hτ_max
        have hτ_pos : 0 < ‖w τ‖ := norm_pos_iff.mpr hne
        have hpowL : (‖w τ‖ ^ 2) ^ (-(L / 2)) = ‖w τ‖ ^ (-L) := by
          rw [rpow_norm_sq_eq hne]; congr 1; ring
        have hhom := hN_hom (inv_pos.mpr hτ_pos) (w τ)
        dsimp only [u, N]
        rw [hpowL, Real.rpow_neg hτ_pos.le, ← Real.inv_rpow hτ_pos.le, ← hhom]
      have hfn_s : N (u s) = (‖w s‖ ^ 2) ^ (-(L / 2)) * N (w s) := by
        have hpowL : (‖w s‖ ^ 2) ^ (-(L / 2)) = ‖w s‖ ^ (-L) := by
          rw [rpow_norm_sq_eq hws_ne]; congr 1; ring
        have hhom := hN_hom (inv_pos.mpr hws_pos) (w s)
        dsimp only [u, N]
        rw [hpowL, Real.rpow_neg hws_pos.le, ← Real.inv_rpow hws_pos.le, ← hhom]
      have hprod := (hpow_d.mul hN_d).congr_of_eventuallyEq hfn_eq hfn_s
      refine hprod.neg.congr_deriv ?_
      have hpow1 : 2 * -(L / 2) + L - 2 = -2 := by ring
      have hw_eq : w s = ‖w s‖ • u s := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
      have hNw : N (w s) = ‖w s‖ ^ L * N (u s) := by
        have hh := hN_hom hws_pos (u s)
        dsimp only [N]; rw [← hw_eq] at hh; exact hh
      have hLNu : L * N (u s) = ⟪u s, ∇ N (u s)⟫_ℝ :=
        (euler_inner_gradient_self hN_hom (hN_diff (u s))).symm
      have hgrad_w : ‖∇ N (w s)‖ ^ 2 = ‖w s‖ ^ (2 * L - 2) * ‖∇ N (u s)‖ ^ 2 := by
        have hg := euler_gradient_smul hN_hom hws_pos (u s)
        dsimp only [N]
        rw [← hw_eq] at hg
        rw [hg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hws_pos.le _), mul_pow,
          ← Real.rpow_natCast (‖w s‖ ^ (L - 1)) 2, ← Real.rpow_mul hws_pos.le]
        congr 2; ring
      have hpowL : (‖w s‖ ^ 2) ^ (-(L / 2)) = ‖w s‖ ^ (-L) := by
        rw [rpow_norm_sq_eq hws_ne]; congr 1; ring
      have hpa : ‖w s‖ ^ (-2 : ℝ) * ‖w s‖ ^ L = ‖w s‖ ^ (L - 2) := by
        rw [← Real.rpow_add hws_pos]; congr 1; ring
      have hpb : ‖w s‖ ^ (-L) * ‖w s‖ ^ (2 * L - 2) = ‖w s‖ ^ (L - 2) := by
        rw [← Real.rpow_add hws_pos]; congr 1; ring
      change -((2 * -(L / 2) * L * ‖w s‖ ^ (2 * -(L / 2) + L - 2) * N (u s)) * N (w s) +
          (‖w s‖ ^ 2) ^ (-(L / 2)) * ‖∇ N (w s)‖ ^ 2) = _
      rw [hpow1, hpowL, hNw, hgrad_w]
      calc -((2 * -(L / 2) * L * ‖w s‖ ^ (-2 : ℝ) * N (u s)) * (‖w s‖ ^ L * N (u s)) +
              ‖w s‖ ^ (-L) * (‖w s‖ ^ (2 * L - 2) * ‖∇ N (u s)‖ ^ 2))
          = -(-(‖w s‖ ^ (-2 : ℝ) * ‖w s‖ ^ L) * (L * N (u s)) ^ 2 +
              (‖w s‖ ^ (-L) * ‖w s‖ ^ (2 * L - 2)) * ‖∇ N (u s)‖ ^ 2) := by ring
        _ = -(‖w s‖ ^ (L - 2) * (‖∇ N (u s)‖ ^ 2 - (L * N (u s)) ^ 2)) := by
            rw [hpa, hpb]; ring
        _ = -(‖w s‖ ^ (L - 2) * (‖∇ N (u s)‖ ^ 2 - ⟪u s, ∇ N (u s)⟫_ℝ ^ 2)) := by rw [hLNu]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hneg_cont hneg_d
    (fun s hs ↦ by
      have hs0b : s ∈ Ico 0 b := ⟨ht₁.1.trans hs.1, hs.2.trans_le ht₂.2⟩
      have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs0b.2.le) hb_max
      have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀ hs0b.1 hs_max
      have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
      have hus : ‖u s‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
          inv_mul_cancel₀ hws_pos.ne']
      have hcs : |⟪u s, ∇ N (u s)⟫_ℝ| ≤ ‖∇ N (u s)‖ := by
        simpa only [hus, one_mul] using abs_real_inner_le_norm (u s) (∇ N (u s))
      have hsq : ⟪u s, ∇ N (u s)⟫_ℝ ^ 2 ≤ ‖∇ N (u s)‖ ^ 2 := by
        rw [← sq_abs ⟪u s, ∇ N (u s)⟫_ℝ]
        exact sq_le_sq' (by linarith [abs_nonneg ⟪u s, ∇ N (u s)⟫_ℝ]) hcs
      have hnn : 0 ≤ ‖w s‖ ^ (L - 2) * (‖∇ N (u s)‖ ^ 2 - ⟪u s, ∇ N (u s)⟫_ℝ ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hws_pos.le _) (sub_nonneg.mpr hsq)
      simpa only [zero_mul, neg_zero] using neg_nonpos.mpr hnn)
    ⟨ht₁₂, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  change -N (u t₂) ≤ -N (u t₁) at hle
  linarith

end NCFRateHelpers

section NCFRateTwo

variable {d k n : ℕ}

/-- **Lemma `rate_ineq_2hm`**: for a 2-homogeneous network and a $\Delta$-second-order positive KKT
point `w_*`, there exist `γ > 0` and uniform bounds `0 < κ₁ ≤ κ₂` such that any unit-norm
initialization `w₀` in the spherical cap `1 - γ < ⟪w_*, w₀⟫_ℝ` satisfies for all `t ≥ 0`:
`1 - exp (-t * Δ) * γ ≤ ⟪w_*, w(t)⟫_ℝ / ‖w(t)‖`, and `w(t) = exp(2 * t * N(w_*)) • g(t)` with
`‖g(t)‖ ∈ [κ₁, κ₂]`. -/
theorem ncf_rate_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ γ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∀ w₀ : EuclideanSpace ℝ (Fin k), ‖w₀‖ = 1 → 1 - γ < ⟪wstar, w₀⟫_ℝ →
        let w := ncfSol H x y ℓ w₀
        let g := fun t : ℝ ↦ Real.exp (-2 * t * neuralCorrelation H x y ℓ wstar) • w t
        ncfMaxTime H x y ℓ w₀ = ⊤ ∧
          (∀ t : ℝ, 0 ≤ t → w t ≠ 0 ∧ 1 ≤ ‖w t‖ ∧
            1 - Real.exp (-t * Δ) * γ ≤ ⟪wstar, w t⟫_ℝ / ‖w t‖ ∧
            w t = Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) • g t ∧
            κ₁ ≤ ‖g t‖ ∧ ‖g t‖ ≤ κ₂) := by
  let N := neuralCorrelation H x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  obtain ⟨γ, hγ_pos, hcone_all⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  have hN_lip : LocallyLipschitz N := by
    have hcdN : ContDiff ℝ 1 N := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨neuralCorrelation_differentiable hH x y ℓ, ?_⟩
      let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv
      have hcomp : fderiv ℝ N = e.toContinuousLinearMap ∘ (fun w ↦ ∇ N w) := by
        ext w v; simp [e, toDual_gradient]
      rw [hcomp]
      exact e.continuous.comp (neuralCorrelation_locallyLipschitz_grad hH x y ℓ).continuous
    exact hcdN.locallyLipschitz
  have hN_lipOn : LocallyLipschitzOn (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) N :=
    hN_lip.locallyLipschitzOn
  obtain ⟨μ, hμ⟩ := hN_lipOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 1)
  let κ₁ : ℝ := Real.exp (-4 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ)
  let κ₂ : ℝ := 1
  have hκ₁_pos : 0 < κ₁ := Real.exp_pos _
  have hκ₁_le : κ₁ ≤ κ₂ := by
    dsimp [κ₁, κ₂]
    rw [Real.exp_le_one_iff]
    have hnum_nn : 0 ≤ 4 * (μ : ℝ) * Real.sqrt (2 * γ) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
  refine ⟨γ, hγ_pos, κ₁, hκ₁_pos, κ₂, hκ₁_le, fun w₀ hw₀ hinit ↦ ?_⟩
  dsimp only
  let w := ncfSol H x y ℓ w₀
  let g := fun t : ℝ ↦ Real.exp (-2 * t * N wstar) • w t
  let u := fun t : ℝ ↦ ‖w t‖⁻¹ • w t
  have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀; linarith
  have hmax : ncfMaxTime H x y ℓ w₀ = ⊤ := ncfMaxTime_eq_top_of_two hH x y ℓ w₀
  have hinv_cone : ∀ t : ℝ, 0 ≤ t → 1 - γ < ⟪wstar, u t⟫_ℝ := fun t ht ↦ by
    have hb_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top t
    exact ncf_unit_cone_invariant_on hH x y ℓ hΔ
      (fun v hv hc ↦ (hcone_all v hv hc).2.1) hw₀ hinit ht hb_max t ⟨ht, le_rfl⟩
  have hw_ge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ‖w t‖ := fun t ht ↦ by
    have hb_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top t
    have hloc := ncfSol_isLocalForwardODESol hH x y ℓ w₀ ht hb_max
    have hcont : ContinuousOn (fun τ ↦ -(‖w τ‖ ^ 2)) (Icc 0 t) :=
      (hloc.continuousOn.norm.pow 2).neg
    have hd : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun τ ↦ -(‖w τ‖ ^ 2)) (-(4 * N (w s))) (Ici s) s := fun s hs ↦ by
      have hs' := (ncf_norm_sq_deriv hH x y ℓ ht hb_max hs).neg
      refine hs'.congr_deriv ?_; ring
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hd
      (fun s hs ↦ by
        have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
        have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max
        have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
        have hus : ‖u s‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
            inv_mul_cancel₀ hws_pos.ne']
        have hNus := (hcone_all (u s) hus (by rw [real_inner_comm]; exact (hinv_cone s hs.1).le)).1
        have hw_eq : w s = ‖w s‖ • u s := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
        have hNw : N (w s) = ‖w s‖ ^ (2 : ℝ) * N (u s) := by
          have hh := neuralCorrelation_isPosHomog hH x y ℓ hws_pos (u s)
          dsimp only [N]; rw [← hw_eq] at hh; exact hh
        have hnn : 0 ≤ 4 * N (w s) := by
          rw [hNw]
          exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hws_pos.le _) hNus.le)
        simpa only [zero_mul, neg_zero] using neg_nonpos.mpr hnn)
      ⟨ht, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    have hw0_norm : ‖w 0‖ = 1 := by dsimp [w]; rw [ncfSol_zero, hw₀]
    have hsq : 1 ≤ ‖w t‖ ^ 2 := by rw [hw0_norm, one_pow] at hle; linarith
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (w t)]
  refine ⟨hmax, fun t ht ↦ ?_⟩
  have ht_max : (t : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top t
  have hwt_ne : w t ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne ht ht_max
  have hwt_ge1 : 1 ≤ ‖w t‖ := hw_ge1 t ht
  have hu_cont : ContinuousOn u (Icc 0 t) := ncf_unit_continuousOn hH x y ℓ hw₀_ne ht ht_max
  have halign_all : ∀ s ∈ Icc 0 t,
      1 - Real.exp (-s * Δ) * γ ≤ ⟪wstar, u s⟫_ℝ := fun s hs ↦ by
    have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
    have hu_cont_s : ContinuousOn u (Icc 0 s) := ncf_unit_continuousOn hH x y ℓ hw₀_ne hs.1 hs_max
    let V : ℝ → ℝ := fun τ ↦ 1 - ⟪wstar, u τ⟫_ℝ
    have hV_cont : ContinuousOn V (Icc 0 s) :=
      continuousOn_const.sub (continuousOn_const.inner hu_cont_s)
    have hV_d : ∀ r ∈ Ico 0 s, HasDerivWithinAt V
        (-(‖w r‖ ^ ((2 : ℝ) - 2) * (⟪wstar, ∇ N (u r)⟫_ℝ - 2 * N (u r) * ⟪wstar, u r⟫_ℝ)))
        (Ici r) r := fun r hr ↦
      (hasDerivWithinAt_const r (Ici r) (1 : ℝ)).sub
        (ncf_unit_align_hasDerivWithinAt hH x y ℓ hw₀_ne hs.1 hs_max hr) |>.congr_deriv (by ring)
    have hV_le : ∀ r ∈ Ico 0 s,
        -(‖w r‖ ^ ((2 : ℝ) - 2) * (⟪wstar, ∇ N (u r)⟫_ℝ - 2 * N (u r) * ⟪wstar, u r⟫_ℝ)) ≤
          -Δ * V r := fun r hr ↦ by
      have hr_max : (r : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top r
      have hwr_ne : w r ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hr.1 hr_max
      have hwr_pos : 0 < ‖w r‖ := norm_pos_iff.mpr hwr_ne
      have hur : ‖u r‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwr_pos.le),
          inv_mul_cancel₀ hwr_pos.ne']
      have hpow0 : ‖w r‖ ^ ((2 : ℝ) - 2) = 1 := by rw [sub_self, Real.rpow_zero]
      have hc := (hcone_all (u r) hur (by rw [real_inner_comm]; exact (hinv_cone r hr.1).le)).2.1
      have hdist : ‖u r - wstar‖ ^ 2 = 2 * V r := by
        dsimp [V]
        have h1 := one_sub_inner_unit_eq hur hwstar
        rw [real_inner_comm] at h1
        linarith
      rw [hdist] at hc
      rw [hpow0, one_mul]
      linarith [real_inner_comm (u r) wstar]
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
      ⟨hs.1, le_rfl⟩
    have hV0 : V 0 ≤ γ := by
      dsimp [V, u, w]; rw [ncfSol_zero, hw₀, inv_one, one_smul]; linarith
    have hle : V s ≤ γ * Real.exp (-s * Δ) := by
      calc V s ≤ V 0 * Real.exp (-Δ * (s - 0)) := by simpa only [neg_mul] using hgron
        _ ≤ γ * Real.exp (-Δ * (s - 0)) :=
            mul_le_mul_of_nonneg_right hV0 (Real.exp_pos _).le
        _ = γ * Real.exp (-s * Δ) := by ring_nf
    dsimp [V] at hle; linarith
  have halign : 1 - Real.exp (-t * Δ) * γ ≤ ⟪wstar, w t⟫_ℝ / ‖w t‖ := by
    have hdiv : ⟪wstar, w t⟫_ℝ / ‖w t‖ = ⟪wstar, u t⟫_ℝ := by
      dsimp [u]; rw [real_inner_smul_right, inv_mul_eq_div]
    rw [hdiv]
    exact halign_all t ⟨ht, le_rfl⟩
  have hw_eq_g : w t = Real.exp (2 * t * N wstar) • g t := by
    dsimp [g]
    have hexp : 2 * t * N wstar + -2 * t * N wstar = 0 := by ring
    rw [smul_smul, ← Real.exp_add, hexp, Real.exp_zero, one_smul]
  -- FTC for log ‖w s‖^2 - 4 s N wstar
  let F : ℝ → ℝ := fun s ↦ Real.log (‖w s‖ ^ 2) - 4 * s * N wstar
  have hloc_t := ncfSol_isLocalForwardODESol hH x y ℓ w₀ ht ht_max
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.log (hloc_t.continuousOn.norm.pow 2) fun s hs ↦ ?_
    have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
    exact (norm_sq_pos_of_ne_zero (ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max)).ne'
  have hF_d : ∀ s ∈ Ioo 0 t, HasDerivAt F (4 * (N (u s) - N wstar)) s := fun s hs ↦ by
    have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
    have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1.le hs_max
    have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
    have hsq_pos : 0 < ‖w s‖ ^ 2 := norm_sq_pos_of_ne_zero hws_ne
    have hlog := (ncf_norm_sq_hasDerivAt hH x y ℓ ht ht_max hs).log hsq_pos.ne'
    have hlin := ((hasDerivAt_id' s).const_mul (4 : ℝ)).mul_const (N wstar)
    refine (hlog.sub hlin).congr_deriv ?_
    have hw_eq : w s = ‖w s‖ • u s := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hws_pos.ne', one_smul]
    have hNw : N (w s) = ‖w s‖ ^ 2 * N (u s) := by
      have hh := neuralCorrelation_isPosHomog hH x y ℓ hws_pos (u s)
      dsimp only [N]; rw [← hw_eq] at hh; rw [hh, Real.rpow_two]
    change 2 * 2 * N (w s) / ‖w s‖ ^ 2 - 4 * 1 * N wstar = 4 * (N (u s) - N wstar)
    rw [hNw]
    field_simp [hsq_pos.ne']
    ring
  have hintegrand_cont : ContinuousOn (fun s ↦ 4 * (N (u s) - N wstar)) (Icc 0 t) :=
    continuousOn_const.mul
      (((neuralCorrelation_differentiable hH x y ℓ).continuous.comp_continuousOn hu_cont).sub
        continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_d
    (hintegrand_cont.intervalIntegrable_of_Icc ht)
  have hF0 : F 0 = 0 := by
    dsimp [F, w]; rw [ncfSol_zero, hw₀, one_pow, Real.log_one]; ring
  rw [hF0, sub_zero] at hftc
  have hg_sq_exp : ‖g t‖ ^ 2 = Real.exp (F t) := by
    have hwt_sq_pos : 0 < ‖w t‖ ^ 2 := norm_sq_pos_of_ne_zero hwt_ne
    have hexp_eq : ((2 : ℕ) : ℝ) * (-2 * t * N wstar) = -(4 * t * N wstar) := by
      norm_num; ring
    dsimp [g, F]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
      hexp_eq, Real.exp_neg, mul_comm, ← div_eq_mul_inv, Real.exp_sub, Real.exp_log hwt_sq_pos]
  have hg_le_κ₂ : ‖g t‖ ≤ κ₂ := by
    have hFt_nonpos : F t ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, -(4 * (N (u s) - N wstar)) := by
        refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
        have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
        have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max
        have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
        have hus : ‖u s‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
            inv_mul_cancel₀ hws_pos.ne']
        have hinner : 1 - γ ≤ ⟪u s, wstar⟫_ℝ := by
          rw [real_inner_comm]; exact (hinv_cone s hs.1).le
        have hNle := (hcone_all (u s) hus hinner).2.2
        have hsq : 0 ≤ (Δ / 4) * ‖u s - wstar‖ ^ 2 := by positivity
        change 0 ≤ -(4 * (N (u s) - N wstar))
        linarith
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    have hsq1 : ‖g t‖ ^ 2 ≤ 1 := by rw [hg_sq_exp]; exact Real.exp_le_one_iff.mpr hFt_nonpos
    by_contra hlt
    push Not at hlt
    have : 1 < ‖g t‖ ^ 2 := one_lt_pow₀ hlt two_ne_zero
    linarith
  have hg_ge_κ₁ : κ₁ ≤ ‖g t‖ := by
    let ψ_bd : ℝ → ℝ := fun s ↦ -4 * (μ : ℝ) * Real.sqrt (2 * γ) * Real.exp (-s * Δ / 2)
    have hψ_cont : ContinuousOn ψ_bd (Icc 0 t) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.neg.mul continuous_const).div_const 2))).continuousOn
    have hle_int : ∫ s in (0 : ℝ)..t, ψ_bd s ≤ ∫ s in (0 : ℝ)..t, 4 * (N (u s) - N wstar) := by
      refine intervalIntegral.integral_mono_on ht (hψ_cont.intervalIntegrable_of_Icc ht)
        (hintegrand_cont.intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
      have hs_max : (s : WithTop ℝ) < ncfMaxTime H x y ℓ w₀ := hmax ▸ WithTop.coe_lt_top s
      have hws_ne : w s ≠ 0 := ncfSol_ne_zero hH x y ℓ hw₀_ne hs.1 hs_max
      have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
      have hus : ‖u s‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hws_pos.le),
          inv_mul_cancel₀ hws_pos.ne']
      have hu_mem : u s ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
        rw [mem_closedBall_zero_iff]; exact hus.le
      have hwstar_mem : wstar ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
        rw [mem_closedBall_zero_iff]; exact hwstar.le
      have hdist_N : |N wstar - N (u s)| ≤ (μ : ℝ) * ‖wstar - u s‖ := by
        have h1 := hμ.dist_le_mul wstar hwstar_mem (u s) hu_mem
        rwa [Real.dist_eq, dist_eq_norm] at h1
      have hdiff_norm : ‖wstar - u s‖ ≤ Real.sqrt (2 * γ) * Real.exp (-s * Δ / 2) := by
        have h1 : ‖u s - wstar‖ ^ 2 = 2 - 2 * ⟪wstar, u s⟫_ℝ := by
          have h0 := one_sub_inner_unit_eq hus hwstar
          rw [real_inner_comm] at h0
          linarith
        have h2 : ‖wstar - u s‖ ^ 2 ≤ 2 * γ * Real.exp (-s * Δ) := by
          rw [norm_sub_rev, h1]
          linarith [halign_all s hs]
        have h3 : Real.sqrt (2 * γ * Real.exp (-s * Δ)) =
            Real.sqrt (2 * γ) * Real.exp (-s * Δ / 2) := by
          have hexp_sq : Real.exp (-s * Δ) = (Real.exp (-s * Δ / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [Real.sqrt_mul (by positivity), hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
        rw [← h3]
        exact Real.le_sqrt_of_sq_le h2
      have hNsub : N wstar - N (u s) ≤ (μ : ℝ) * (Real.sqrt (2 * γ) * Real.exp (-s * Δ / 2)) :=
        (le_abs_self _).trans (hdist_N.trans (mul_le_mul_of_nonneg_left hdiff_norm μ.coe_nonneg))
      dsimp [ψ_bd]
      linarith
    have hprim_eq : ∫ s in (0 : ℝ)..t, ψ_bd s =
        (8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ) * (Real.exp (-t * Δ / 2) - 1) := by
      let G : ℝ → ℝ := fun s ↦ (8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ) * Real.exp (-s * Δ / 2)
      have hG : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt G (ψ_bd s) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -τ * Δ / 2) (-Δ / 2) s := by
          have h := ((hasDerivAt_id' s).neg.mul_const Δ).div_const 2
          simpa using h
        have hexp := (Real.hasDerivAt_exp _).comp s hlin
        refine (hexp.const_mul (8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ)).congr_deriv ?_
        dsimp [ψ_bd]
        field_simp [hΔ.ne']
        ring
      have hG0 : G 0 = 8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ := by simp [G]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hψ_cont.intervalIntegrable_of_Icc ht),
        hG0]
      dsimp [G]; ring
    have hlow : -8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ ≤ F t := by
      have hexp_ge : -1 ≤ Real.exp (-t * Δ / 2) - 1 := by
        linarith [(Real.exp_pos (-t * Δ / 2)).le]
      have hcoeff_nn : 0 ≤ 8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ := by positivity
      have h1 : -8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ ≤ ∫ s in (0 : ℝ)..t, ψ_bd s := by
        rw [hprim_eq]
        calc -8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ
            = (8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ) * (-1) := by ring
          _ ≤ (8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ) * (Real.exp (-t * Δ / 2) - 1) :=
              mul_le_mul_of_nonneg_left hexp_ge hcoeff_nn
      linarith
    have hsq_ge : κ₁ ^ 2 ≤ ‖g t‖ ^ 2 := by
      have hκ_sq : κ₁ ^ 2 = Real.exp (-8 * (μ : ℝ) * Real.sqrt (2 * γ) / Δ) := by
        dsimp [κ₁]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hκ_sq, hg_sq_exp]
      exact Real.exp_le_exp.mpr hlow
    by_contra hlt
    push Not at hlt
    have : ‖g t‖ ^ 2 < κ₁ ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    linarith
  exact ⟨hwt_ne, hwt_ge1, halign, hw_eq_g, hg_ge_κ₁, hg_le_κ₂⟩

end NCFRateTwo

end Papers.arxiv_2502_15952
