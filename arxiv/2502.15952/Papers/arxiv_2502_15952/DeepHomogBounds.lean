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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Trajectory Bounds and Perturbed Cone Difference for Deep Flows (`L > 2`)

Finite-horizon norm bounds along gradient flows of lower-bounded losses and the core perturbed
cone-difference Grönwall estimate needed for Lemma `\label{init_dl3_Lhm}` in Section 3.2 and
Appendix C of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `gfSol_norm_le_of_bddBelow`, `gfSol_uniform_norm_le_of_bddBelow`: explicit finite-time trajectory
  norm bounds for any `L ≥ 2` when each training loss term `p ↦ ℓ p (y i)` is bounded below.
* `rpow_one_add_sub_one_le`: mean-value upper bound for `(1 + x)^p - 1` on `[0, 1]`.
* `deepHomog_perturb_cone_diff`: Grönwall comparison inside the cone up to the exit time `t_bar`
  between a `O(δ^(L+1))`-perturbed trajectory `a` and the reference trajectory `δ • w_*`.

## Source correspondence

* `sample.tex`:
  - First stage of Lem. `\label{init_dl3_Lhm}`: `deepHomog_perturb_cone_diff`.

## Formalization Notes

* For `L > 2`, global forward existence and boundedness of `gfSol` on arbitrary horizons require
  each loss term `p ↦ ℓ p (y i)` to be bounded below (unlike `L = 2`), made explicit via `hbdd`.
* Eq. `\label{diff_s_z}` writes `\delta_2^L` for `\delta^L`, and line 1826 references
  `inn_pd_2hm` instead of `inn_pd_ineq`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogBounds

variable {d k n : ℕ}

/-- Explicit finite-time norm bound along `gfSol` for any `L ≥ 2` when each loss term
`p ↦ ℓ p (y i)` is bounded below. -/
theorem gfSol_norm_le_of_bddBelow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin k))
    {t : ℝ} (ht : 0 ≤ t) :
    let m := ∑ i : Fin n, sInf (Set.range fun p ↦ ℓ p (y i))
    ‖gfSol H x y ℓ w₀ t‖ ≤
      ‖w₀‖ + Real.sqrt t * Real.sqrt (max (trainingLoss H x y ℓ w₀ - m) 0) := by
  intro m
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [gfSol_zero]
  have hmax : gfMaxTime H x y ℓ w₀ = ⊤ := gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x w₀
  have hloc := gfSol_isLocalForwardODESol hH hℓ x w₀ ht (hmax ▸ WithTop.coe_lt_top t)
  have hm_le : ∀ w, m ≤ trainingLoss H x y ℓ w := fun w ↦
    Finset.sum_le_sum fun i _ ↦ csInf_le (hbdd i) ⟨H (x i) w, rfl⟩
  let D : ℝ := max (trainingLoss H x y ℓ w₀ - m) 0
  let z := gfSol H x y ℓ w₀
  have hv := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hcont_z : ContinuousOn z (Icc 0 t) := hloc.continuousOn
  have hcont_v : ContinuousOn (fun s ↦ -trainingLossGrad H x y ℓ (z s)) (Icc 0 t) :=
    hv.continuous.comp_continuousOn hcont_z
  have hv_int : IntervalIntegrable (fun s ↦ -trainingLossGrad H x y ℓ (z s)) volume 0 t :=
    hcont_v.intervalIntegrable_of_Icc ht
  have hftc_z : ∫ s in (0 : ℝ)..t, -trainingLossGrad H x y ℓ (z s) = z t - w₀ := by
    have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
    rw [← hz0]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_z
      (fun s hs ↦ hloc.hasDerivAt hs) hv_int
  have hnorm_diff : ‖z t - w₀‖ ≤ ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ := by
    rw [← hftc_z]; exact intervalIntegral.norm_integral_le_integral_norm ht
  have hcont_loss : ContinuousOn (fun s ↦ trainingLoss H x y ℓ (z s)) (Icc 0 t) :=
    (trainingLoss_differentiable hH hℓ x).continuous.comp_continuousOn hcont_z
  have hcont_sq : ContinuousOn (fun s ↦ -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2) (Icc 0 t) :=
    (hcont_v.norm.pow 2).neg
  have hftc_loss : ∫ s in (0 : ℝ)..t, -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 =
      trainingLoss H x y ℓ (z t) - trainingLoss H x y ℓ w₀ := by
    have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
    rw [← hz0]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_loss
      (fun s hs ↦ ?_) (hcont_sq.intervalIntegrable_of_Icc ht)
    have hg := (hasGradientAt_iff_hasFDerivAt.mp
      (trainingLoss_hasGradientAt hH hℓ x (z s))).comp_hasDerivAt s (hloc.hasDerivAt hs)
    refine hg.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply]
    change ⟪trainingLossGrad H x y ℓ (z s), -trainingLossGrad H x y ℓ (z s)⟫_ℝ =
      -‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
  have hsq_int : ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 ≤ D := by
    have heq : ∫ s in (0 : ℝ)..t, ‖-trainingLossGrad H x y ℓ (z s)‖ ^ 2 =
        trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t) := by
      rw [← neg_neg (trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t)),
        show -(trainingLoss H x y ℓ w₀ - trainingLoss H x y ℓ (z t)) =
          trainingLoss H x y ℓ (z t) - trainingLoss H x y ℓ w₀ by ring,
        ← hftc_loss, ← intervalIntegral.integral_neg]
      simp only [neg_neg]
    rw [heq]
    exact (sub_le_sub_left (hm_le (z t)) _).trans (le_max_left _ _)
  let g : ℝ → ℝ := fun s ↦ ‖-trainingLossGrad H x y ℓ (z s)‖
  let A : ℝ := ∫ s in (0 : ℝ)..t, g s
  let c : ℝ := A / t
  have hcont_g : ContinuousOn g (Icc 0 t) := hcont_v.norm
  have hg1 : IntervalIntegrable g volume 0 t := hcont_g.intervalIntegrable_of_Icc ht
  have hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 t :=
    (hcont_g.pow 2).intervalIntegrable_of_Icc ht
  have hcs_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (g s - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hcs_expand :
      ∫ s in (0 : ℝ)..t, (g s - c) ^ 2 = (∫ s in (0 : ℝ)..t, g s ^ 2) - A ^ 2 / t := by
    have hfn : (fun s ↦ (g s - c) ^ 2) = fun s ↦ g s ^ 2 - 2 * c * g s + c ^ 2 := funext fun _ ↦ by
      ring
    rw [hfn, intervalIntegral.integral_add (hg2.sub (hg1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    change (∫ s in (0 : ℝ)..t, g s ^ 2) - 2 * c * A + t * c ^ 2 =
      (∫ s in (0 : ℝ)..t, g s ^ 2) - A ^ 2 / t
    dsimp [c]; field_simp [ht_pos.ne']; ring
  have hA_sq : A ^ 2 ≤ t * D := by
    have hAt : A ^ 2 / t ≤ ∫ s in (0 : ℝ)..t, g s ^ 2 := by linarith
    have hA2 : A ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g s ^ 2 := by
      rw [div_le_iff₀ ht_pos, mul_comm] at hAt; exact hAt
    exact hA2.trans (mul_le_mul_of_nonneg_left hsq_int ht)
  have hA_le : A ≤ Real.sqrt t * Real.sqrt D := by
    rw [← Real.sqrt_mul ht D]; exact Real.le_sqrt_of_sq_le hA_sq
  calc ‖z t‖ = ‖w₀ + (z t - w₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w₀‖ + ‖z t - w₀‖ := norm_add_le _ _
    _ ≤ ‖w₀‖ + A := add_le_add le_rfl hnorm_diff
    _ ≤ ‖w₀‖ + Real.sqrt t * Real.sqrt D := add_le_add le_rfl hA_le

/-- Uniform finite-time trajectory norm bound over `closedBall 0 M × Icc 0 T` when each training
loss term `p ↦ ℓ p (y i)` is bounded below. -/
theorem gfSol_uniform_norm_le_of_bddBelow
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (M T : ℝ) :
    ∃ R ≥ (0 : ℝ), ∀ w₀ : EuclideanSpace ℝ (Fin k), ‖w₀‖ ≤ M → ∀ t ∈ Icc 0 T,
      ‖gfSol H x y ℓ w₀ t‖ ≤ R := by
  let m : ℝ := ∑ i : Fin n, sInf (Set.range fun p ↦ ℓ p (y i))
  obtain ⟨L_max, hL_max⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (max M 0)).image
    (trainingLoss_differentiable hH hℓ x).continuous).bddAbove
  let D_max : ℝ := max (L_max - m) 0
  let R : ℝ := max M 0 + Real.sqrt T * Real.sqrt D_max
  refine ⟨R, by positivity, fun w₀ hw₀ t ht ↦ ?_⟩
  have hw_mem : w₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) (max M 0) := by
    rw [mem_closedBall_zero_iff]; exact hw₀.trans (le_max_left M 0)
  have hLw : trainingLoss H x y ℓ w₀ ≤ L_max := hL_max ⟨w₀, hw_mem, rfl⟩
  have hD : max (trainingLoss H x y ℓ w₀ - m) 0 ≤ D_max :=
    max_le_max (sub_le_sub_right hLw m) le_rfl
  have hsqrt_t : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt ht.2
  have hsqrt_D : Real.sqrt (max (trainingLoss H x y ℓ w₀ - m) 0) ≤ Real.sqrt D_max :=
    Real.sqrt_le_sqrt hD
  have hbd := gfSol_norm_le_of_bddBelow hH hℓ hbdd x w₀ ht.1
  calc ‖gfSol H x y ℓ w₀ t‖
      ≤ ‖w₀‖ + Real.sqrt t * Real.sqrt (max (trainingLoss H x y ℓ w₀ - m) 0) := hbd
    _ ≤ max M 0 + Real.sqrt T * Real.sqrt D_max := by
        gcongr; exact hw₀.trans (le_max_left M 0)

/-- Mean-value upper bound `(1 + x) ^ p - 1 ≤ max p (p * 2 ^ (p - 1)) * x` for `p > 0`,
`0 ≤ x ≤ 1`. -/
theorem rpow_one_add_sub_one_le {p x : ℝ} (hp : 0 < p) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ p - 1 ≤ max p (p * (2 : ℝ) ^ (p - 1)) * x := by
  let M : ℝ := max p (p * (2 : ℝ) ^ (p - 1))
  have hM_nn : 0 ≤ M := le_trans hp.le (le_max_left _ _)
  have hmvt := (convex_Icc (1 : ℝ) (1 + x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ t ^ p) (f' := fun t : ℝ ↦ p * t ^ (p - 1)) (C := M)
    (fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hz.1]))).hasDerivWithinAt)
    (fun z hz ↦ by
      have hz_ge1 : 1 ≤ z := hz.1
      have hz_le2 : z ≤ 2 := by linarith [hz.2, hx1]
      have hz_pos : 0 < z := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
      rcases le_or_gt (p - 1) 0 with hpm1 | hpm1
      · have hle1 : z ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz_ge1 hpm1
        calc p * z ^ (p - 1) ≤ p * 1 := mul_le_mul_of_nonneg_left hle1 hp.le
          _ = p := mul_one p
          _ ≤ M := le_max_left _ _
      · have hle2 : z ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow hz_pos.le hz_le2 hpm1.le
        calc p * z ^ (p - 1) ≤ p * (2 : ℝ) ^ (p - 1) := mul_le_mul_of_nonneg_left hle2 hp.le
          _ ≤ M := le_max_right _ _)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [Real.one_rpow, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) hp.le)),
    show (1 + x) - 1 = x by ring, Real.norm_of_nonneg hx0] at hmvt
  exact hmvt

/-- Cone-difference Grönwall estimate comparing `gfSol H x y ℓ a` and `gfSol H x y ℓ (δ • w_*)`
at the rescaled intermediate exit time `t_bar = (1 - C₅ * δ ^ (L - 2)) / (r_* * δ ^ (L - 2))`. -/
theorem deepHomog_perturb_cone_diff
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ β ζ C₅ C₁ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 0 < β) (hζ : 0 < ζ)
    (hC₅ : 0 < C₅) (hC₁ : 0 < C₁)
    (hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      neuralCorrelation H x y ℓ u ≤ neuralCorrelation H x y ℓ wstar)
    (hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • u) - ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
            t₁ • u - t₂ • wstar⟫_ℝ ≤
          L * (L - 1) * neuralCorrelation H x y ℓ wstar * t₂ ^ (L - 2) * ‖t₁ • u - t₂ • wstar‖ ^ 2)
    (hhess : ∀ u v : EuclideanSpace ℝ (Fin k), u ≠ 0 → v ≠ 0 →
      (1 - γ) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ (neuralCorrelation H x y ℓ) u - ∇ (neuralCorrelation H x y ℓ) v, u - v⟫_ℝ ≤
          (L * (L - 1) * neuralCorrelation H x y ℓ wstar +
              (L / 2) * neuralCorrelation H x y ℓ wstar) *
            (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2)
    (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1))
    (hζ_bd : ∀ w₁ w₂, ‖lossResidual H x y ℓ w₁ - lossResidual H x y ℓ w₂‖ ≤
      ζ * (max ‖w₁‖ ‖w₂‖) ^ (2 * L - 2) * ‖w₁ - w₂‖)
    (hC₅_ζ : ζ * (4 / C₅) ^ (L / (L - 2)) ≤ (L / 2) * neuralCorrelation H x y ℓ wstar)
    (hC₅_cone :
      2 * C₁ + β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * neuralCorrelation H x y ℓ wstar) <
      γ * (C₅ / 2) ^ (L / (L - 2)))
    {δ : ℝ} (hδ : 0 < δ) (hC₅_δ : C₅ * δ ^ (L - 2) ≤ 1 / 2)
    (hC₁_δ : C₁ * δ ^ L ≤ 1 / 2)
    (hC₁_γ : 2 * (C₁ * δ ^ L) ^ 2 < γ)
    (hη_bd : (1 + C₁ * δ ^ L) ^ (L - 2) ≤ 2)
    (hη_sub : (1 + C₁ * δ ^ L) ^ (L - 2) - 1 ≤ (C₅ / 2) * δ ^ (L - 2))
    {a : EuclideanSpace ℝ (Fin k)} (ha_bd : ‖a - δ • wstar‖ ≤ C₁ * δ ^ (L + 1)) :
    let N := neuralCorrelation H x y ℓ
    let rstar := L * (L - 2) * N wstar
    let Tbar := (1 - C₅ * δ ^ (L - 2)) / rstar
    let t_bar := Tbar / δ ^ (L - 2)
    0 ≤ t_bar ∧
      ‖gfSol H x y ℓ a t_bar‖ ≤ (4 / C₅) ^ (1 / (L - 2)) ∧
      ‖gfSol H x y ℓ (δ • wstar) t_bar‖ ≤ (4 / C₅) ^ (1 / (L - 2)) ∧
      ‖gfSol H x y ℓ a t_bar - gfSol H x y ℓ (δ • wstar) t_bar‖ ≤
        (C₁ / (C₅ / 2) ^ (L / (L - 2))) * δ := by
  intro N rstar Tbar t_bar
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have hrstar_pos : 0 < rstar := by positivity
  have hδLm2_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ _
  have hTbar_nn : 0 ≤ Tbar := div_nonneg (by linarith only [hC₅_δ]) hrstar_pos.le
  have ht_bar_nn : 0 ≤ t_bar := div_nonneg hTbar_nn hδLm2_pos.le
  let η : ℝ := (1 + C₁ * δ ^ L) ^ (L - 2)
  have hC₁δL_nn : 0 ≤ C₁ * δ ^ L := mul_nonneg hC₁.le (Real.rpow_nonneg hδ.le L)
  have hη_ge1 : 1 ≤ η := Real.one_le_rpow (by linarith) hLm2_pos.le
  have hη_pos : 0 < η := zero_lt_one.trans_le hη_ge1
  have hη_pow : η ^ (1 / (L - 2)) = 1 + C₁ * δ ^ L := by
    dsimp [η]
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hLm2_pos.ne', Real.rpow_one]
  have hnorm_dw : ‖δ • wstar‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, hwstar, mul_one]
  have hpowL1 : δ * (C₁ * δ ^ L) = C₁ * δ ^ (L + 1) := by
    calc δ * (C₁ * δ ^ L) = C₁ * (δ ^ (1 : ℝ) * δ ^ L) := by rw [Real.rpow_one]; ring
      _ = C₁ * δ ^ (L + 1) := by rw [← Real.rpow_add hδ, add_comm]
  have ha_norm_diff : |‖a‖ - δ| ≤ C₁ * δ ^ (L + 1) := by
    calc |‖a‖ - δ| = |‖a‖ - ‖δ • wstar‖| := by rw [hnorm_dw]
      _ ≤ ‖a - δ • wstar‖ := abs_norm_sub_norm_le a (δ • wstar)
      _ ≤ C₁ * δ ^ (L + 1) := ha_bd
  have ha_low : δ / 2 ≤ ‖a‖ := by
    have h1 : C₁ * δ ^ (L + 1) ≤ δ / 2 := by
      rw [← hpowL1]
      calc δ * (C₁ * δ ^ L) ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hC₁_δ hδ.le
        _ = δ / 2 := by ring
    linarith only [(abs_le.mp ha_norm_diff).1, h1]
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hδ, ha_low])
  have ha_high : ‖a‖ ≤ δ * η ^ (1 / (L - 2)) := by
    rw [hη_pow, mul_add, mul_one, hpowL1]
    linarith only [(abs_le.mp ha_norm_diff).2]
  have hdw_ne : δ • wstar ≠ 0 :=
    smul_ne_zero hδ.ne' (norm_ne_zero_iff.mp (by linarith only [hwstar]))
  have hdw_norm : ‖δ • wstar‖ ≤ δ * (1 : ℝ) ^ (1 / (L - 2)) := by
    rw [hnorm_dw, Real.one_rpow, mul_one]
  have ha_cone : 1 - γ < ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ := by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hunit_a : ‖‖a‖⁻¹ • a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    have hdw_unit : ‖δ • wstar‖⁻¹ • (δ • wstar) = wstar := by
      rw [hnorm_dw, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    have hdist_u : ‖‖a‖⁻¹ • a - wstar‖ ≤ 2 * (C₁ * δ ^ L) := by
      have h1 := norm_inv_smul_sub_le ha_ne hdw_ne
      rw [hdw_unit, hnorm_dw] at h1
      calc ‖‖a‖⁻¹ • a - wstar‖ ≤ 2 * ‖a - δ • wstar‖ / δ := h1
        _ ≤ 2 * (C₁ * δ ^ (L + 1)) / δ := by gcongr
        _ = 2 * (C₁ * δ ^ L) := by rw [← hpowL1]; field_simp [hδ.ne']
    have hid := one_sub_inner_unit_eq hunit_a hwstar
    rw [real_inner_comm] at hid
    have hsq : ‖‖a‖⁻¹ • a - wstar‖ ^ 2 ≤ (2 * (C₁ * δ ^ L)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist_u 2
    linarith only [hid, hsq, hC₁_γ]
  have hdw_cone : 1 - γ < ⟪wstar, ‖δ • wstar‖⁻¹ • (δ • wstar)⟫_ℝ := by
    have hdw_unit : ‖δ • wstar‖⁻¹ • (δ • wstar) = wstar := by
      rw [hnorm_dw, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [hdw_unit, real_inner_self_eq_norm_sq, hwstar, one_pow]
    linarith only [hγ]
  have hN_ne : N wstar ≠ 0 := hNpos.ne'
  have hden_a_low : (C₅ / 2) * δ ^ (L - 2) ≤ 1 - Tbar * (η * L * (L - 2) * N wstar) := by
    have h1 : Tbar * (η * L * (L - 2) * N wstar) = η * (1 - C₅ * δ ^ (L - 2)) := by
      dsimp [Tbar, rstar]; field_simp [hL_pos.ne', hLm2_pos.ne', hN_ne]
    rw [h1]
    have hmul_ge : C₅ * δ ^ (L - 2) ≤ η * (C₅ * δ ^ (L - 2)) :=
      le_mul_of_one_le_left (mul_nonneg hC₅.le hδLm2_pos.le) hη_ge1
    have heq : 1 - η * (1 - C₅ * δ ^ (L - 2)) = η * (C₅ * δ ^ (L - 2)) - (η - 1) := by ring
    linarith only [heq, hmul_ge, hη_sub]
  have hT_lt_a : Tbar * (η * L * (L - 2) * N wstar) < 1 := by
    have hpos : 0 < (C₅ / 2) * δ ^ (L - 2) := by positivity
    linarith only [hden_a_low, hpos]
  have hT_lt_dw : Tbar * (1 * L * (L - 2) * N wstar) < 1 := by
    have h1 : Tbar * (1 * L * (L - 2) * N wstar) = 1 - C₅ * δ ^ (L - 2) := by
      dsimp [Tbar, rstar]; field_simp [hL_pos.ne', hLm2_pos.ne', hN_ne]
    have hpos : 0 < C₅ * δ ^ (L - 2) := by positivity
    linarith only [h1, hpos]
  have hmax_a : gfMaxTime H x y ℓ a = ⊤ := gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x a
  have hmax_dw : gfMaxTime H x y ℓ (δ • wstar) = ⊤ :=
    gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ • wstar)
  have hsmall_a :
      (‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ +
          β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) <
        γ * η ^ (1 / (L - 2)) *
          (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
    have hterm1 : ‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ ≤ 2 * C₁ * δ ^ L := by
      have hid : δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar =
          (δ⁻¹ • a - wstar) - (C₁ * δ ^ L) • wstar := by
        rw [hη_pow, add_smul, one_smul]; abel
      have h1 : ‖δ⁻¹ • a - wstar‖ ≤ C₁ * δ ^ L := by
        have heq : δ⁻¹ • a - wstar = δ⁻¹ • (a - δ • wstar) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        calc δ⁻¹ * ‖a - δ • wstar‖ ≤ δ⁻¹ * (C₁ * δ ^ (L + 1)) := by gcongr
          _ = C₁ * δ ^ L := by rw [← hpowL1]; field_simp [hδ.ne']
      have h2 : ‖(C₁ * δ ^ L) • wstar‖ = C₁ * δ ^ L := by
        rw [norm_smul, Real.norm_of_nonneg hC₁δL_nn, hwstar, mul_one]
      calc ‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖
          ≤ ‖δ⁻¹ • a - wstar‖ + ‖(C₁ * δ ^ L) • wstar‖ := hid ▸ norm_sub_le _ _
        _ ≤ C₁ * δ ^ L + C₁ * δ ^ L := add_le_add h1 h2.le
        _ = 2 * C₁ * δ ^ L := by ring
    have hterm2 : β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L ≤
        β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L := by
      have hexp_nn : 0 ≤ (L + 1) / (L - 2) := by positivity
      gcongr
    have hrhs_low : γ * (C₅ / 2) ^ (L / (L - 2)) * δ ^ L ≤
        γ * η ^ (1 / (L - 2)) * (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
      have h1 : 1 ≤ η ^ (1 / (L - 2)) := by rw [hη_pow]; linarith only [hC₁δL_nn]
      have h2 : (C₅ / 2) ^ (L / (L - 2)) * δ ^ L ≤
          (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
        have hid : (C₅ / 2) ^ (L / (L - 2)) * δ ^ L =
            ((C₅ / 2) * δ ^ (L - 2)) ^ (L / (L - 2)) := by
          rw [Real.mul_rpow (by positivity) hδLm2_pos.le, ← Real.rpow_mul hδ.le]
          congr 2; field_simp [hLm2_pos.ne']
        rw [hid]
        exact Real.rpow_le_rpow (by positivity) hden_a_low (by positivity)
      calc γ * (C₅ / 2) ^ (L / (L - 2)) * δ ^ L
          = γ * ((C₅ / 2) ^ (L / (L - 2)) * δ ^ L) := by ring
        _ ≤ γ * (1 * (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 hγ.le
        _ ≤ γ * (η ^ (1 / (L - 2)) *
              (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2))) := by
            gcongr
        _ = γ * η ^ (1 / (L - 2)) *
              (1 - Tbar * (η * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
            ring
    have hmul_strict := mul_lt_mul_of_pos_right hC₅_cone (Real.rpow_pos_of_pos hδ L)
    linarith only [hterm1, hterm2, hrhs_low, hmul_strict]
  have hsmall_dw :
      (‖δ⁻¹ • (δ • wstar) - (1 : ℝ) ^ (1 / (L - 2)) • wstar‖ +
          β * (1 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) <
        γ * (1 : ℝ) ^ (1 / (L - 2)) *
          (1 - Tbar * (1 * L * (L - 2) * N wstar)) ^ (L / (L - 2)) := by
    rw [inv_smul_smul₀ hδ.ne', Real.one_rpow, one_smul, sub_self, norm_zero, zero_add,
      Real.one_rpow, mul_one, mul_one]
    have h1 : Tbar * (1 * L * (L - 2) * N wstar) = 1 - C₅ * δ ^ (L - 2) := by
      dsimp [Tbar, rstar]; field_simp [hL_pos.ne', hLm2_pos.ne', hN_ne]
    rw [h1, show 1 - (1 - C₅ * δ ^ (L - 2)) = C₅ * δ ^ (L - 2) by ring,
      Real.mul_rpow hC₅.le hδLm2_pos.le, ← Real.rpow_mul hδ.le,
      show (L - 2) * (L / (L - 2)) = L by field_simp [hLm2_pos.ne']]
    have h2 : β / (2 * L * N wstar) < γ * C₅ ^ (L / (L - 2)) := by
      have hpow_le : (C₅ / 2) ^ (L / (L - 2)) ≤ C₅ ^ (L / (L - 2)) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hC₅]) (by positivity)
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((L + 1) / (L - 2)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hmid : β / (2 * L * N wstar) <
          2 * C₁ + β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) := by
        have hpos1 : 0 < 2 * C₁ := by positivity
        have hle2 : β / (2 * L * N wstar) ≤
            β * (2 : ℝ) ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) := by
          gcongr
          calc β = β * 1 := (mul_one β).symm
            _ ≤ β * (2 : ℝ) ^ ((L + 1) / (L - 2)) := mul_le_mul_of_nonneg_left h2_ge hβ.le
        linarith only [hpos1, hle2]
      have h3 : γ * (C₅ / 2) ^ (L / (L - 2)) ≤ γ * C₅ ^ (L / (L - 2)) :=
        mul_le_mul_of_nonneg_left hpow_le hγ.le
      linarith only [hmid, hC₅_cone, h3]
    calc β / (2 * L * N wstar) * δ ^ L < (γ * C₅ ^ (L / (L - 2))) * δ ^ L :=
          mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hδ L)
      _ = γ * (C₅ ^ (L / (L - 2)) * δ ^ L) := by ring
  have hcomp_a := deepHomog_cone_comparison hH hL hℓ x hkkt hNpos hγ hγ1 hN_cone hinn_cone
    hβ hβ_bd ha_ne hδ hη_ge1 hTbar_nn hT_lt_a (hmax_a ▸ WithTop.coe_lt_top _) ha_cone ha_high
    hsmall_a
  have hcomp_dw := deepHomog_cone_comparison hH hL hℓ x hkkt hNpos hγ hγ1 hN_cone hinn_cone
    hβ hβ_bd hdw_ne hδ le_rfl hTbar_nn hT_lt_dw (hmax_dw ▸ WithTop.coe_lt_top _) hdw_cone
    hdw_norm hsmall_dw
  let r : ℝ := η * L * (L - 2) * N wstar
  let s_q : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ δ⁻¹ • gfSol H x y ℓ a (s / δ ^ (L - 2))
  let s_u : ℝ → EuclideanSpace ℝ (Fin k) :=
    fun s ↦ δ⁻¹ • gfSol H x y ℓ (δ • wstar) (s / δ ^ (L - 2))
  let g_rad : ℝ → ℝ := fun s ↦ (η / (1 - s * r)) ^ (1 / (L - 2))
  have hden_pos : ∀ s ∈ Icc 0 Tbar, 0 < 1 - s * r := fun s hs ↦ by
    have hr_pos : 0 < r := by positivity
    have hmul : s * r ≤ Tbar * r := mul_le_mul_of_nonneg_right hs.2 hr_pos.le
    linarith only [hmul, hT_lt_a]
  have hg_Tbar_le : δ * g_rad Tbar ≤ (4 / C₅) ^ (1 / (L - 2)) := by
    have hden_bar : 0 < 1 - Tbar * r := hden_pos Tbar ⟨hTbar_nn, le_rfl⟩
    have hfrac : η / (1 - Tbar * r) ≤ (4 / C₅) * δ ^ (-(L - 2)) := by
      calc η / (1 - Tbar * r) ≤ 2 / ((C₅ / 2) * δ ^ (L - 2)) :=
            div_le_div₀ zero_le_two hη_bd (by positivity) hden_a_low
        _ = (4 / C₅) * δ ^ (-(L - 2)) := by
            rw [Real.rpow_neg hδ.le, div_eq_mul_inv]; field_simp [hC₅.ne', hδLm2_pos.ne']; ring
    have hpow := Real.rpow_le_rpow (div_pos hη_pos hden_bar).le hfrac (one_div_pos.mpr hLm2_pos).le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
      show -(L - 2) * (1 / (L - 2)) = -1 by field_simp [hLm2_pos.ne'], Real.rpow_neg_one] at hpow
    calc δ * g_rad Tbar ≤ δ * ((4 / C₅) ^ (1 / (L - 2)) * δ⁻¹) :=
          mul_le_mul_of_nonneg_left hpow hδ.le
      _ = (4 / C₅) ^ (1 / (L - 2)) := by field_simp [hδ.ne']
  have hsq_bd : ∀ s ∈ Icc 0 Tbar, ‖s_q s‖ ≤ g_rad s := fun s hs ↦ (hcomp_a s hs).2.1
  have hsu_bd : ∀ s ∈ Icc 0 Tbar, ‖s_u s‖ ≤ g_rad s := fun s hs ↦ by
    have h1 := (hcomp_dw s hs).2.1
    have hden_s : 0 < 1 - s * r := hden_pos s hs
    have hr_le : 1 * L * (L - 2) * N wstar ≤ r := by
      dsimp [r]; rw [one_mul]
      calc L * (L - 2) * N wstar = 1 * (L * (L - 2) * N wstar) := (one_mul _).symm
        _ ≤ η * (L * (L - 2) * N wstar) := mul_le_mul_of_nonneg_right hη_ge1 (by positivity)
        _ = η * L * (L - 2) * N wstar := by ring
    have hle_den : 1 - s * r ≤ 1 - s * (1 * L * (L - 2) * N wstar) := by
      have hmul : s * (1 * L * (L - 2) * N wstar) ≤ s * r :=
        mul_le_mul_of_nonneg_left hr_le hs.1
      linarith only [hmul]
    have hfrac : 1 / (1 - s * (1 * L * (L - 2) * N wstar)) ≤ η / (1 - s * r) :=
      div_le_div₀ hη_pos.le hη_ge1 hden_s hle_den
    exact h1.trans (Real.rpow_le_rpow (div_nonneg zero_le_one (by linarith only [hden_s, hle_den]))
      hfrac (one_div_pos.mpr hLm2_pos).le)
  have hgrad_mono : ∀ s ∈ Icc 0 Tbar, g_rad s ≤ g_rad Tbar := fun s hs ↦ by
    have hden_bar : 0 < 1 - Tbar * r := hden_pos Tbar ⟨hTbar_nn, le_rfl⟩
    have hr_pos : 0 < r := by positivity
    have hmul : s * r ≤ Tbar * r := mul_le_mul_of_nonneg_right hs.2 hr_pos.le
    have hfrac : η / (1 - s * r) ≤ η / (1 - Tbar * r) :=
      div_le_div_of_nonneg_left hη_pos.le hden_bar (by linarith only [hmul])
    exact Real.rpow_le_rpow (div_pos hη_pos (hden_pos s hs)).le hfrac
      (one_div_pos.mpr hLm2_pos).le
  have hq_loc := gfSol_isLocalForwardODESol hH hℓ x a ht_bar_nn (hmax_a ▸ WithTop.coe_lt_top _)
  have hu_loc :=
    gfSol_isLocalForwardODESol hH hℓ x (δ • wstar) ht_bar_nn (hmax_dw ▸ WithTop.coe_lt_top _)
  have hmaps : MapsTo (fun s : ℝ ↦ s / δ ^ (L - 2)) (Icc 0 Tbar) (Icc 0 t_bar) := fun s hs ↦
    ⟨div_nonneg hs.1 hδLm2_pos.le, div_le_div_of_nonneg_right hs.2 hδLm2_pos.le⟩
  have hsq_cont : ContinuousOn s_q (Icc 0 Tbar) :=
    (hq_loc.continuousOn.comp (continuousOn_id.div_const _) hmaps).const_smul δ⁻¹
  have hsu_cont : ContinuousOn s_u (Icc 0 Tbar) :=
    (hu_loc.continuousOn.comp (continuousOn_id.div_const _) hmaps).const_smul δ⁻¹
  have hsq_deriv : ∀ s ∈ Ico 0 Tbar, HasDerivWithinAt s_q
      (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) (Ici s) s := fun s hs ↦ by
    have hs_res : s / δ ^ (L - 2) ∈ Ico 0 t_bar :=
      ⟨div_nonneg hs.1 hδLm2_pos.le, div_lt_div_of_pos_right hs.2 hδLm2_pos⟩
    have hdiv : HasDerivWithinAt (fun t : ℝ ↦ t / δ ^ (L - 2)) (δ ^ (-(L - 2))) (Ici s) s :=
      ((hasDerivAt_id' s).div_const (δ ^ (L - 2))).hasDerivWithinAt.congr_deriv
        (by rw [one_div, Real.rpow_neg hδ.le])
    have hmaps_s : MapsTo (fun t : ℝ ↦ t / δ ^ (L - 2)) (Ici s) (Ici (s / δ ^ (L - 2))) :=
      fun _ ht ↦ div_le_div_of_nonneg_right ht hδLm2_pos.le
    refine (((hq_loc.hasDerivWithinAt_Ici hs_res).scomp s hdiv hmaps_s).const_smul
      δ⁻¹).congr_deriv ?_
    have hscale_c : δ⁻¹ * δ ^ (-(L - 2)) = δ ^ (-(L - 1)) := by
      rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; congr 1; ring
    have hqs_eq : gfSol H x y ℓ a (s / δ ^ (L - 2)) = δ • s_q s := by
      dsimp [s_q]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    have hgrad_eq : ∇ N (gfSol H x y ℓ a (s / δ ^ (L - 2))) = δ ^ (L - 1) • ∇ N (s_q s) := by
      rw [hqs_eq, euler_gradient_smul hN_hom hδ (s_q s)]
    rw [smul_smul, hscale_c, neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ _,
      smul_sub, hgrad_eq, smul_smul, ← Real.rpow_add hδ,
      show -(L - 1) + (L - 1) = 0 by ring, Real.rpow_zero, one_smul, hqs_eq]
  have hsu_deriv : ∀ s ∈ Ico 0 Tbar, HasDerivWithinAt s_u
      (∇ N (s_u s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_u s)) (Ici s) s := fun s hs ↦ by
    have hs_res : s / δ ^ (L - 2) ∈ Ico 0 t_bar :=
      ⟨div_nonneg hs.1 hδLm2_pos.le, div_lt_div_of_pos_right hs.2 hδLm2_pos⟩
    have hdiv : HasDerivWithinAt (fun t : ℝ ↦ t / δ ^ (L - 2)) (δ ^ (-(L - 2))) (Ici s) s :=
      ((hasDerivAt_id' s).div_const (δ ^ (L - 2))).hasDerivWithinAt.congr_deriv
        (by rw [one_div, Real.rpow_neg hδ.le])
    have hmaps_s : MapsTo (fun t : ℝ ↦ t / δ ^ (L - 2)) (Ici s) (Ici (s / δ ^ (L - 2))) :=
      fun _ ht ↦ div_le_div_of_nonneg_right ht hδLm2_pos.le
    refine (((hu_loc.hasDerivWithinAt_Ici hs_res).scomp s hdiv hmaps_s).const_smul
      δ⁻¹).congr_deriv ?_
    have hscale_c : δ⁻¹ * δ ^ (-(L - 2)) = δ ^ (-(L - 1)) := by
      rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; congr 1; ring
    have hus_eq : gfSol H x y ℓ (δ • wstar) (s / δ ^ (L - 2)) = δ • s_u s := by
      dsimp [s_u]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    have hgrad_eq :
        ∇ N (gfSol H x y ℓ (δ • wstar) (s / δ ^ (L - 2))) = δ ^ (L - 1) • ∇ N (s_u s) := by
      rw [hus_eq, euler_gradient_smul hN_hom hδ (s_u s)]
    rw [smul_smul, hscale_c, neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ _,
      smul_sub, hgrad_eq, smul_smul, ← Real.rpow_add hδ,
      show -(L - 1) + (L - 1) = 0 by ring, Real.rpow_zero, one_smul, hus_eq]
  let e : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ s_q s - s_u s
  let V : ℝ → ℝ := fun s ↦ ‖e s‖
  let b_c : ℝ := η * L ^ 2 * N wstar
  let g_fn : ℝ → ℝ := fun s ↦ b_c / (1 - s * r)
  have hg_cont : ContinuousOn g_fn (Icc 0 Tbar) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun s hs ↦ (hden_pos s hs).ne'
  have hV_le : ∀ s ∈ Ico 0 Tbar,
      NormedSpace.normTangentPos (e s)
          ((∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) -
            (∇ N (s_u s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_u s))) ≤
        g_fn s * V s + 0 := fun s hs ↦ by
    have hs_icc := Ico_subset_Icc_self hs
    have hden_s : 0 < 1 - s * r := hden_pos s hs_icc
    by_cases he0 : e s = 0
    · have hqu : s_q s = s_u s := sub_eq_zero.mp he0
      have hr0 : (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) -
          (∇ N (s_u s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_u s)) = 0 := by
        rw [hqu, sub_self]
      rw [he0, hr0, NormedSpace.normTangentPos_zero_left]
      dsimp [V]; rw [he0, norm_zero, mul_zero, add_zero]
    · rw [ODE.normTangentPos_eq_inner_div_norm he0 _]
      have hs_res_nn : 0 ≤ s / δ ^ (L - 2) := div_nonneg hs.1 hδLm2_pos.le
      have hsq_ne : s_q s ≠ 0 := smul_ne_zero (inv_pos.mpr hδ).ne'
        (gfSol_ne_zero hH hℓ x ha_ne hs_res_nn (hmax_a ▸ WithTop.coe_lt_top _))
      have hsu_ne : s_u s ≠ 0 := smul_ne_zero (inv_pos.mpr hδ).ne'
        (gfSol_ne_zero hH hℓ x hdw_ne hs_res_nn (hmax_dw ▸ WithTop.coe_lt_top _))
      have hsq_cone : (1 - γ) * ‖s_q s‖ ≤ ⟪s_q s, wstar⟫_ℝ := by
        have hpos : 0 < ‖s_q s‖ := norm_pos_iff.mpr hsq_ne
        have h1 : 1 - γ < ⟪‖s_q s‖⁻¹ • s_q s, wstar⟫_ℝ := by
          rw [real_inner_comm]; exact (hcomp_a s hs_icc).1
        rw [real_inner_smul_left] at h1
        have h2 := mul_le_mul_of_nonneg_right h1.le hpos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at h2
      have hsu_cone : (1 - γ) * ‖s_u s‖ ≤ ⟪s_u s, wstar⟫_ℝ := by
        have hpos : 0 < ‖s_u s‖ := norm_pos_iff.mpr hsu_ne
        have h1 : 1 - γ < ⟪‖s_u s‖⁻¹ • s_u s, wstar⟫_ℝ := by
          rw [real_inner_comm]; exact (hcomp_dw s hs_icc).1
        rw [real_inner_smul_left] at h1
        have h2 := mul_le_mul_of_nonneg_right h1.le hpos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at h2
      have hmax_le : max ‖s_q s‖ ‖s_u s‖ ≤ g_rad s := max_le (hsq_bd s hs_icc) (hsu_bd s hs_icc)
      have hmax_pos : 0 < max ‖s_q s‖ ‖s_u s‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr hsq_ne) (le_max_left _ _)
      have hg_Lm2 : g_rad s ^ (L - 2) = η / (1 - s * r) := by
        dsimp [g_rad]
        rw [← Real.rpow_mul (div_pos hη_pos hden_s).le, one_div_mul_cancel hLm2_pos.ne',
          Real.rpow_one]
      have hN_quad : ⟪e s, ∇ N (s_q s) - ∇ N (s_u s)⟫_ℝ ≤
          (L * (L - 1 / 2) * N wstar * (η / (1 - s * r))) * ‖e s‖ ^ 2 := by
        have h1 := hhess (s_q s) (s_u s) hsq_ne hsu_ne hsq_cone hsu_cone
        have hpow_le : (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) ≤ g_rad s ^ (L - 2) :=
          Real.rpow_le_rpow hmax_pos.le hmax_le hLm2_pos.le
        rw [hg_Lm2] at hpow_le
        have hlin : L * (L - 1) * N wstar + L / 2 * N wstar = L * (L - 1 / 2) * N wstar := by ring
        rw [hlin] at h1
        rw [real_inner_comm]
        calc ⟪∇ N (s_q s) - ∇ N (s_u s), e s⟫_ℝ
            ≤ L * (L - 1 / 2) * N wstar * (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * ‖e s‖ ^ 2 := h1
          _ ≤ L * (L - 1 / 2) * N wstar * (η / (1 - s * r)) * ‖e s‖ ^ 2 := by
              have hLm_nn : 0 ≤ L * (L - 1 / 2) * N wstar := by
                have hhalf : 0 < L - 1 / 2 := by linarith only [hL]
                positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le hLm_nn) (sq_nonneg _)
      have hres_bd : -⟪e s, δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
            lossResidual H x y ℓ (δ • s_u s))⟫_ℝ ≤
          ((L / 2) * N wstar * (η / (1 - s * r))) * ‖e s‖ ^ 2 := by
        have hcs1 : -⟪e s, δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
              lossResidual H x y ℓ (δ • s_u s))⟫_ℝ ≤
            ‖e s‖ * (δ ^ (-(L - 1)) * ‖lossResidual H x y ℓ (δ • s_q s) -
              lossResidual H x y ℓ (δ • s_u s)‖) := by
          have h1 := neg_le_abs (⟪e s, δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
              lossResidual H x y ℓ (δ • s_u s))⟫_ℝ)
          have h2 := abs_real_inner_le_norm (e s)
            (δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
              lossResidual H x y ℓ (δ • s_u s)))
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)] at h2
          exact h1.trans h2
        have hmax_δ : max ‖δ • s_q s‖ ‖δ • s_u s‖ = δ * max ‖s_q s‖ ‖s_u s‖ := by
          rw [norm_smul δ (s_q s), norm_smul δ (s_u s), Real.norm_of_nonneg hδ.le,
            mul_max_of_nonneg _ _ hδ.le]
        have hdiff_δ : ‖δ • s_q s - δ • s_u s‖ = δ * ‖e s‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hδ.le]
        have hpow_split : δ ^ (-(L - 1)) * (δ * max ‖s_q s‖ ‖s_u s‖) ^ (2 * L - 2) * δ =
            (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * (δ * max ‖s_q s‖ ‖s_u s‖) ^ L := by
          rw [Real.mul_rpow hδ.le hmax_pos.le, Real.mul_rpow hδ.le hmax_pos.le]
          have hδ_pow : δ ^ (-(L - 1)) * δ ^ (2 * L - 2) * δ = δ ^ L := by
            conv_lhs => rhs; rw [← Real.rpow_one δ]
            rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
            congr 1; ring
          have hm_pow : (max ‖s_q s‖ ‖s_u s‖) ^ (2 * L - 2) =
              (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * (max ‖s_q s‖ ‖s_u s‖) ^ L := by
            rw [← Real.rpow_add hmax_pos]; congr 1; ring
          rw [hm_pow]
          calc δ ^ (-(L - 1)) * (δ ^ (2 * L - 2) *
                  ((max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * (max ‖s_q s‖ ‖s_u s‖) ^ L)) * δ
              = (δ ^ (-(L - 1)) * δ ^ (2 * L - 2) * δ) *
                  ((max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * (max ‖s_q s‖ ‖s_u s‖) ^ L) := by ring
            _ = (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) *
                  (δ ^ L * (max ‖s_q s‖ ‖s_u s‖) ^ L) := by rw [hδ_pow]; ring
        have hm_pow_L : (δ * max ‖s_q s‖ ‖s_u s‖) ^ L ≤ (4 / C₅) ^ (L / (L - 2)) := by
          have hm_le_T : δ * max ‖s_q s‖ ‖s_u s‖ ≤ (4 / C₅) ^ (1 / (L - 2)) :=
            (mul_le_mul_of_nonneg_left (hmax_le.trans (hgrad_mono s hs_icc)) hδ.le).trans
              hg_Tbar_le
          have h1 := Real.rpow_le_rpow (mul_nonneg hδ.le hmax_pos.le) hm_le_T hL_pos.le
          rwa [← Real.rpow_mul (by positivity),
            show (1 / (L - 2)) * L = L / (L - 2) by ring] at h1
        have hm_pow_Lm2 : (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) ≤ η / (1 - s * r) := by
          rw [← hg_Lm2]; exact Real.rpow_le_rpow hmax_pos.le hmax_le hLm2_pos.le
        have hζ_prod : ζ * (δ ^ (-(L - 1)) * (δ * max ‖s_q s‖ ‖s_u s‖) ^ (2 * L - 2) * δ) ≤
            (L / 2) * N wstar * (η / (1 - s * r)) := by
          rw [hpow_split]
          calc ζ * ((max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) * (δ * max ‖s_q s‖ ‖s_u s‖) ^ L)
              = (ζ * (δ * max ‖s_q s‖ ‖s_u s‖) ^ L) * (max ‖s_q s‖ ‖s_u s‖) ^ (L - 2) := by ring
            _ ≤ (ζ * (4 / C₅) ^ (L / (L - 2))) * (η / (1 - s * r)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hm_pow_L hζ.le) hm_pow_Lm2
                  (Real.rpow_nonneg hmax_pos.le _)
                  (mul_nonneg hζ.le (Real.rpow_nonneg (by positivity) _))
            _ ≤ ((L / 2) * N wstar) * (η / (1 - s * r)) :=
                mul_le_mul_of_nonneg_right hC₅_ζ (div_pos hη_pos hden_s).le
        calc -⟪e s, δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
                lossResidual H x y ℓ (δ • s_u s))⟫_ℝ
            ≤ ‖e s‖ * (δ ^ (-(L - 1)) * ‖lossResidual H x y ℓ (δ • s_q s) -
                lossResidual H x y ℓ (δ • s_u s)‖) := hcs1
          _ ≤ ‖e s‖ * (δ ^ (-(L - 1)) *
                (ζ * (max ‖δ • s_q s‖ ‖δ • s_u s‖) ^ (2 * L - 2) *
                  ‖δ • s_q s - δ • s_u s‖)) := by
              gcongr; exact hζ_bd _ _
          _ = (ζ * (δ ^ (-(L - 1)) * (δ * max ‖s_q s‖ ‖s_u s‖) ^ (2 * L - 2) * δ)) *
                ‖e s‖ ^ 2 := by
              rw [hmax_δ, hdiff_δ]; ring
          _ ≤ ((L / 2) * N wstar * (η / (1 - s * r))) * ‖e s‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hζ_prod (sq_nonneg _)
      have hsplit : (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) -
            (∇ N (s_u s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_u s)) =
          (∇ N (s_q s) - ∇ N (s_u s)) -
            δ ^ (-(L - 1)) • (lossResidual H x y ℓ (δ • s_q s) -
              lossResidual H x y ℓ (δ • s_u s)) := by
        rw [smul_sub]; abel
      have hnum : ⟪e s, (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) -
            (∇ N (s_u s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_u s))⟫_ℝ ≤
          ‖e s‖ * (g_fn s * V s + 0) := by
        rw [hsplit, inner_sub_right]
        have hadd := add_le_add hN_quad hres_bd
        have hgf_eq : (L * (L - 1 / 2) * N wstar * (η / (1 - s * r))) * ‖e s‖ ^ 2 +
            ((L / 2) * N wstar * (η / (1 - s * r))) * ‖e s‖ ^ 2 =
            ‖e s‖ * (g_fn s * V s + 0) := by
          dsimp [g_fn, b_c, V]; ring
        linarith only [hadd, hgf_eq]
      exact (div_le_iff₀ (norm_pos_iff.mpr he0)).mpr (by rw [mul_comm] at hnum; exact hnum)
  have hgron := gronwall_linear_inhomog hTbar_nn (hsq_cont.sub hsu_cont).norm
    (fun s hs ↦ ODE.hasDerivWithinAt_norm ((hsq_deriv s hs).sub (hsu_deriv s hs)))
    hg_cont continuousOn_const hV_le Tbar ⟨hTbar_nn, le_rfl⟩
  dsimp only at hgron
  have hP_eq : Real.exp (-∫ x in (0 : ℝ)..Tbar, g_fn x) = (1 - Tbar * r) ^ (L / (L - 2)) := by
    have hr_pos : 0 < r := by positivity
    have hTbar_lt : Tbar < 1 / r := by
      rw [lt_div_iff₀ hr_pos]; linarith only [hT_lt_a]
    have heq_g : (fun x ↦ g_fn x) = fun x ↦ b_c / (1 - r * x) := funext fun _ ↦ by
      dsimp [g_fn]; ring
    rw [heq_g, exp_neg_integral_div_one_sub hr_pos b_c ⟨hTbar_nn, hTbar_lt⟩]
    have hbr : b_c / r = L / (L - 2) := by
      have hN_ne : N wstar ≠ 0 := hNpos.ne'
      dsimp [b_c, r]; field_simp [hη_pos.ne', hL_pos.ne', hLm2_pos.ne', hN_ne]
    rw [hbr, mul_comm Tbar r]
  have hint0 : ∫ s in (0 : ℝ)..Tbar, Real.exp (-∫ x in (0 : ℝ)..s, g_fn x) * (0 : ℝ) = 0 := by
    simp
  rw [hP_eq, hint0, add_zero] at hgron
  have hP_low : (C₅ / 2) ^ (L / (L - 2)) * δ ^ L ≤ (1 - Tbar * r) ^ (L / (L - 2)) := by
    have hid : (C₅ / 2) ^ (L / (L - 2)) * δ ^ L = ((C₅ / 2) * δ ^ (L - 2)) ^ (L / (L - 2)) := by
      rw [Real.mul_rpow (by positivity) hδLm2_pos.le, ← Real.rpow_mul hδ.le]
      congr 2; field_simp [hLm2_pos.ne']
    rw [hid]
    exact Real.rpow_le_rpow (by positivity) hden_a_low (by positivity)
  have hV0_le : ‖e 0‖ ≤ C₁ * δ ^ L := by
    have he0_eq : e 0 = δ⁻¹ • (a - δ • wstar) := by
      dsimp [e, s_q, s_u]
      rw [zero_div, gfSol_zero, gfSol_zero, smul_sub]
    rw [he0_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    calc δ⁻¹ * ‖a - δ • wstar‖ ≤ δ⁻¹ * (C₁ * δ ^ (L + 1)) := by gcongr
      _ = C₁ * δ ^ L := by rw [← hpowL1]; field_simp [hδ.ne']
  have he_Tbar : ‖e Tbar‖ ≤ C₁ / (C₅ / 2) ^ (L / (L - 2)) := by
    have hP_pos : 0 < (C₅ / 2) ^ (L / (L - 2)) * δ ^ L := by positivity
    have hinv_le : ((1 - Tbar * r) ^ (L / (L - 2)))⁻¹ ≤
        ((C₅ / 2) ^ (L / (L - 2)) * δ ^ L)⁻¹ :=
      inv_anti₀ hP_pos hP_low
    calc ‖e Tbar‖ ≤ ((1 - Tbar * r) ^ (L / (L - 2)))⁻¹ * ‖e 0‖ := hgron
      _ ≤ ((C₅ / 2) ^ (L / (L - 2)) * δ ^ L)⁻¹ * (C₁ * δ ^ L) :=
          mul_le_mul hinv_le hV0_le (norm_nonneg _) (by positivity)
      _ = C₁ / (C₅ / 2) ^ (L / (L - 2)) := by
          have h1 : (C₅ / 2) ^ (L / (L - 2)) ≠ 0 := by positivity
          have h2 : δ ^ L ≠ 0 := (Real.rpow_pos_of_pos hδ L).ne'
          field_simp [h1, h2]
  have hnorm_q : ‖gfSol H x y ℓ a t_bar‖ ≤ (4 / C₅) ^ (1 / (L - 2)) := by
    have hq_eq : gfSol H x y ℓ a t_bar = δ • s_q Tbar := by
      dsimp [s_q, t_bar]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hq_eq, norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (hsq_bd Tbar ⟨hTbar_nn, le_rfl⟩) hδ.le).trans hg_Tbar_le
  have hnorm_u : ‖gfSol H x y ℓ (δ • wstar) t_bar‖ ≤ (4 / C₅) ^ (1 / (L - 2)) := by
    have hu_eq : gfSol H x y ℓ (δ • wstar) t_bar = δ • s_u Tbar := by
      dsimp [s_u, t_bar]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [hu_eq, norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (hsu_bd Tbar ⟨hTbar_nn, le_rfl⟩) hδ.le).trans hg_Tbar_le
  have hdiff_fin : ‖gfSol H x y ℓ a t_bar - gfSol H x y ℓ (δ • wstar) t_bar‖ ≤
      (C₁ / (C₅ / 2) ^ (L / (L - 2))) * δ := by
    have hqu_eq : gfSol H x y ℓ a t_bar - gfSol H x y ℓ (δ • wstar) t_bar = δ • e Tbar := by
      dsimp [e, s_q, s_u, t_bar]
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, one_smul]
    rw [hqu_eq, norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right he_Tbar hδ.le
  exact ⟨ht_bar_nn, hnorm_q, hnorm_u, hdiff_fin⟩

end DeepHomogBounds

end Papers.arxiv_2502_15952
