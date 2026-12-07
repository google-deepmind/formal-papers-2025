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

public import PaperLib.Analysis.ODE.LocalDependence
public import Papers.arxiv_2502_15952.TwoHomogPerturb

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Global ODE Structure of the 2-Homogeneous Escaped Limiting Flow

Formalization of Lemma `\label{lim_exists_2hm}` and the two-sided gradient-flow properties of
`escapeLimitTwoHomog` from Section 3.1 and Appendix B of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `escapeLimitTwoHomog`: limiting escaped trajectory
  $\mathbf{p}(t) = \lim_{\delta \to 0^+} \bm{\psi}(t + \ln(1/\delta)/(2\mathcal{N}(w_*)),
  \delta w_*)$.
* `lim_exists_twoHomog_on`, `lim_exists_twoHomog`: Cauchy rate $C\delta_2$, uniform convergence to
  `escapeLimitTwoHomog`, and strict loss drop $\mathcal{L}(\mathbf{p}(0)) \le \mathcal{L}(0) - \eta$
  (`lim_exists_2hm`).
* `hasDerivAt_of_tendsto_gfSol_Icc`: uniform convergence of shifted gradient-flow trajectories on
  $[-T, T]$ preserves the gradient-flow ODE in the limit.
* `escapeLimitTwoHomog_isGlobalODESol`, `escapeLimitTwoHomog_eq_gfSol`,
  `escapeLimitTwoHomog_ne_zero_and_loss_le`: global two-sided gradient flow property and non-origin
  invariance of $\mathbf{p}(t)$.

## Source correspondence

* `sample.tex`:
  - Eq. (`p(t)` def.): `escapeLimitTwoHomog`.
  - Lem. `\label{lim_exists_2hm}`: `lim_exists_twoHomog_on`, `lim_exists_twoHomog`.
  - Key properties (`sample.tex` lines 253-257): `escapeLimitTwoHomog_isGlobalODESol`,
    `escapeLimitTwoHomog_eq_gfSol`, `escapeLimitTwoHomog_ne_zero_and_loss_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section TwoHomogLimit

variable {d k n : ℕ}

/-- Limiting escaped gradient-flow trajectory in the 2-homogeneous case:
`p(t) := lim_{δ → 0⁺} gfSol H x y ℓ (δ • w_*) (t + log (1 / δ) / (2 * N(w_*)))`. -/
noncomputable def escapeLimitTwoHomog
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) (t : ℝ) : EuclideanSpace ℝ (Fin k) :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
    gfSol H x y ℓ (δ • wstar)
      (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))

theorem escapeLimitTwoHomog_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (wstar : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    escapeLimitTwoHomog H x y ℓ wstar t =
      limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar)
          (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))) := rfl

/-- Uniform version of **Lemma `lim_exists_2hm`** on `[-Ttilde, Ttilde]`: gives the Cauchy bound
`C * δ₂`, uniform convergence to `escapeLimitTwoHomog`, uniform approximation error `C * δ`, and
a uniform loss drop `η > 0` at `t = 0`. -/
theorem lim_exists_twoHomog_on
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ η > (0 : ℝ),
      (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Ttilde) Ttilde,
        ‖gfSol H x y ℓ (δ₁ • wstar)
            (t + Real.log (1 / δ₁) / (2 * neuralCorrelation H x y ℓ wstar)) -
            gfSol H x y ℓ (δ₂ • wstar)
              (t + Real.log (1 / δ₂) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤ C * δ₂) ∧
      (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar)))
        (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitTwoHomog H x y ℓ wstar t))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
        ‖escapeLimitTwoHomog H x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar)
              (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤ C * δ) ∧
      trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) ≤ trainingLoss H x y ℓ 0 - η := by
  let N := neuralCorrelation H x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ₂, hγ₂, hcone2⟩ :=
    ncf_cone_one_sided_lipschitz_two_boundedRatio hH x y ℓ hkkt (by norm_num : (1 : ℝ) ≤ 2)
  let γ : ℝ := min γ₁ γ₂
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le_two hH hℓ x
  let C₁ : ℝ := β / (4 * N wstar) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N u ≤ N wstar := fun u hu hc ↦ by
    have h1 := (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.2
    have hsq : 0 ≤ (Δ / 4) * ‖u - wstar‖ ^ 2 := mul_nonneg (by linarith [hkkt.2.1]) (sq_nonneg _)
    linarith
  have hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ →
        ⟪∇ N (t₁ • u) - ∇ N (t₂ • wstar), t₁ • u - t₂ • wstar⟫_ℝ ≤
          2 * N wstar * ‖t₁ • u - t₂ • wstar‖ ^ 2 := fun u hu hc t₁ t₂ ht₁ ht₁₂ ht2 ↦
    hcone2 u hu (hc.trans' (sub_le_sub_left (min_le_right _ _) 1)) t₁ t₂ ht₁ ht₁₂ ht2
  have hshift_cone : ∀ (T₀ : ℝ), 0 ≤ T₀ →
      ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ →
        (β / (4 * N wstar)) * δ₂ ^ 2 < min (1 / 2 : ℝ) γ →
        ‖gfSol H x y ℓ (δ₁ • wstar) (Real.log (δ₂ / δ₁) / (2 * N wstar)) - δ₂ • wstar‖ ≤
          (β / (4 * N wstar)) * δ₂ ^ 3 := fun _ _ δ₁ δ₂ hδ₁ hδ₁₂ hsmall_2 ↦ by
    let T_d : ℝ := Real.log (δ₂ / δ₁) / (2 * N wstar)
    have hT_d : 0 ≤ T_d :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ₁).mpr hδ₁₂)) (by positivity)
    have hdw1_ne : δ₁ • wstar ≠ 0 := smul_ne_zero hδ₁.ne' (norm_ne_zero_iff.mp (by linarith))
    have hdw1_norm : ‖δ₁ • wstar‖ = δ₁ := by
      rw [norm_smul, Real.norm_of_nonneg hδ₁.le, hwstar, mul_one]
    have hdw1_dir : ‖‖δ₁ • wstar‖⁻¹ • (δ₁ • wstar) - wstar‖ = 0 := by
      rw [hdw1_norm, smul_smul, inv_mul_cancel₀ hδ₁.ne', one_smul, sub_self, norm_zero]
    have hexp2 : Real.exp (2 * T_d * N wstar) = δ₂ / δ₁ := by
      have hid : 2 * T_d * N wstar = Real.log (δ₂ / δ₁) := by
        dsimp [T_d]; field_simp [show N wstar ≠ 0 from hNpos.ne']
      rw [hid, Real.exp_log (div_pos (hδ₁.trans_le hδ₁₂) hδ₁)]
    have hexp4 : Real.exp (4 * T_d * N wstar) = (δ₂ / δ₁) ^ 2 := by
      have hid : 4 * T_d * N wstar = ((2 : ℕ) : ℝ) * (2 * T_d * N wstar) := by norm_num; ring
      rw [hid, Real.exp_nat_mul, hexp2]
    have hsmall : ‖‖δ₁ • wstar‖⁻¹ • (δ₁ • wstar) - wstar‖ +
        (β / (4 * N wstar)) * ‖δ₁ • wstar‖ ^ 2 * Real.exp (4 * T_d * N wstar) <
          min (1 / 2 : ℝ) γ := by
      rw [hdw1_dir, zero_add, hdw1_norm, hexp4]
      have hid : δ₁ ^ 2 * (δ₂ / δ₁) ^ 2 = δ₂ ^ 2 := by field_simp [hδ₁.ne']
      rwa [mul_assoc, hid]
    have hcomp := (twoHomog_cone_comparison hH hℓ x hkkt hNpos hγ hN_cone hinn_cone hβ hβ_bd
      hdw1_ne hT_d hsmall T_d ⟨hT_d, le_rfl⟩).2.2.2
    rw [hdw1_dir, zero_add, hdw1_norm, hexp2, hexp4] at hcomp
    have hmul := mul_le_mul_of_nonneg_left hcomp hδ₁.le
    have hlhs : δ₁ * ‖δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) T_d - (δ₂ / δ₁) • wstar‖ =
        ‖gfSol H x y ℓ (δ₁ • wstar) T_d - δ₂ • wstar‖ := by
      calc δ₁ * ‖δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) T_d - (δ₂ / δ₁) • wstar‖
          = ‖δ₁ • (δ₁⁻¹ • gfSol H x y ℓ (δ₁ • wstar) T_d - (δ₂ / δ₁) • wstar)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hδ₁.le]
        _ = ‖gfSol H x y ℓ (δ₁ • wstar) T_d - δ₂ • wstar‖ := by
              rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hδ₁.ne',
                mul_div_cancel₀ _ hδ₁.ne', one_smul]
    have hrhs : δ₁ * ((δ₂ / δ₁) * ((β / (4 * N wstar)) * δ₁ ^ 2 * (δ₂ / δ₁) ^ 2)) =
        (β / (4 * N wstar)) * δ₂ ^ 3 := by
      field_simp [hδ₁.ne']
    rwa [hlhs, hrhs] at hmul
  have hcauchy_T : ∀ Tbar : ℝ, 0 ≤ Tbar →
      ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Tbar) Tbar,
          ‖gfSol H x y ℓ (δ₁ • wstar) (t + Real.log (1 / δ₁) / (2 * N wstar)) -
              gfSol H x y ℓ (δ₂ • wstar) (t + Real.log (1 / δ₂) / (2 * N wstar))‖ ≤ C * δ₂) :=
    fun Tbar _ ↦ by
      obtain ⟨C, hC, δ_u, hδ_u, hunif⟩ := init_dl3_twoHomog_uniform hH hℓ x hkkt hNpos hC₁ Tbar
      let δ_cone : ℝ := Real.sqrt (min (1 / 2 : ℝ) γ / (β / (4 * N wstar)))
      let δ_time : ℝ := Real.exp (-2 * N wstar * Tbar)
      let δ₀ : ℝ := min δ_u (min δ_cone δ_time)
      have hδ_cone : 0 < δ_cone :=
        Real.sqrt_pos.mpr (div_pos (lt_min (by norm_num) hγ) (by positivity))
      have hδ₀ : 0 < δ₀ := lt_min hδ_u (lt_min hδ_cone (Real.exp_pos _))
      refine ⟨C, hC, δ₀, hδ₀, fun δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ht ↦ ?_⟩
      have hsmall2 : (β / (4 * N wstar)) * δ₂ ^ 2 < min (1 / 2 : ℝ) γ := by
        have hlt : δ₂ < δ_cone := hδ₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hsq : δ₂ ^ 2 < min (1 / 2 : ℝ) γ / (β / (4 * N wstar)) := by
          calc δ₂ ^ 2 < δ_cone ^ 2 := pow_lt_pow_left₀ hlt (hδ₁.trans_le hδ₁₂).le two_ne_zero
            _ = min (1 / 2 : ℝ) γ / (β / (4 * N wstar)) := Real.sq_sqrt (by positivity)
        calc (β / (4 * N wstar)) * δ₂ ^ 2
            < (β / (4 * N wstar)) * (min (1 / 2 : ℝ) γ / (β / (4 * N wstar))) :=
              mul_lt_mul_of_pos_left hsq (by positivity)
          _ = min (1 / 2 : ℝ) γ := mul_div_cancel₀ _ (by positivity)
      have ha_diff : ‖gfSol H x y ℓ (δ₁ • wstar) (Real.log (δ₂ / δ₁) / (2 * N wstar)) -
            δ₂ • wstar‖ ≤ C₁ * δ₂ ^ 3 := by
        have hbd := hshift_cone 0 le_rfl δ₁ δ₂ hδ₁ hδ₁₂ hsmall2
        have hC₁_ge : β / (4 * N wstar) ≤ C₁ := by dsimp [C₁]; linarith
        exact hbd.trans (mul_le_mul_of_nonneg_right hC₁_ge (pow_nonneg (hδ₁.trans_le hδ₁₂).le 3))
      have ht_shift_nn : 0 ≤ t + Real.log (1 / δ₂) / (2 * N wstar) := by
        have hδ_lt_exp : δ₂ < Real.exp (-2 * N wstar * Tbar) :=
          hδ₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hlog : Real.log δ₂ < -2 * N wstar * Tbar := by
          simpa only [Real.log_exp] using Real.log_lt_log (hδ₁.trans_le hδ₁₂) hδ_lt_exp
        have hlog_inv : Real.log (1 / δ₂) = -Real.log δ₂ := by simp
        have h1 : Tbar ≤ -Real.log δ₂ / (2 * N wstar) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N wstar)).mpr (by linarith)
        rw [hlog_inv]
        linarith [ht.1]
      have hTd_nn : 0 ≤ Real.log (δ₂ / δ₁) / (2 * N wstar) :=
        div_nonneg (Real.log_nonneg ((one_le_div hδ₁).mpr hδ₁₂)) (by positivity)
      have hsum_eq : Real.log (δ₂ / δ₁) / (2 * N wstar) +
          (t + Real.log (1 / δ₂) / (2 * N wstar)) =
          t + Real.log (1 / δ₁) / (2 * N wstar) := by
        have hlog_add : Real.log (δ₂ / δ₁) + Real.log (1 / δ₂) = Real.log (1 / δ₁) := by
          rw [← Real.log_mul (div_pos (hδ₁.trans_le hδ₁₂) hδ₁).ne'
            (div_pos one_pos (hδ₁.trans_le hδ₁₂)).ne']
          congr 1; field_simp [(hδ₁.trans_le hδ₁₂).ne', hδ₁.ne']
        calc Real.log (δ₂ / δ₁) / (2 * N wstar) + (t + Real.log (1 / δ₂) / (2 * N wstar))
            = t + (Real.log (δ₂ / δ₁) + Real.log (1 / δ₂)) / (2 * N wstar) := by ring
          _ = t + Real.log (1 / δ₁) / (2 * N wstar) := by rw [hlog_add]
      have hmax1 : gfMaxTime H x y ℓ (δ₁ • wstar) = ⊤ :=
        gfMaxTime_eq_top_of_two hH hℓ x (δ₁ • wstar)
      have hsh := (gfSol_shift hH hℓ x (δ₁ • wstar) hTd_nn ht_shift_nn
        (hmax1 ▸ WithTop.coe_lt_top _)).2
      rw [hsum_eq] at hsh
      rw [hsh]
      exact hunif δ₂ ⟨hδ₁.trans_le hδ₁₂, hδ₂.trans_le (min_le_left _ _)⟩ _ ha_diff t ht
  have htend : ∀ t : ℝ, Tendsto (fun δ : ℝ ↦
      gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * N wstar)))
      (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitTwoHomog H x y ℓ wstar t)) := fun t ↦ by
    obtain ⟨Ct, hCt, δt, hδt, hcau⟩ := hcauchy_T |t| (abs_nonneg t)
    have hmem_t : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    have hcau_fil : Cauchy (Filter.map (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * N wstar))) (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      let δ_eps : ℝ := min δt (ε / (Ct + 1))
      have hδ_eps : 0 < δ_eps := lt_min hδt (div_pos hε (by positivity))
      refine ⟨_, Filter.image_mem_map (Ioo_mem_nhdsGT hδ_eps), fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      rcases hx₁ with ⟨δ₁, hδ₁_mem, rfl⟩
      rcases hx₂ with ⟨δ₂, hδ₂_mem, rfl⟩
      rw [dist_eq_norm]
      rcases le_total δ₁ δ₂ with hle | hle
      · have h1 := hcau δ₁ δ₂ hδ₁_mem.1 hle (hδ₂_mem.2.trans_le (min_le_left _ _)) t hmem_t
        have h2 : Ct * δ₂ < Ct * (ε / (Ct + 1)) :=
          mul_lt_mul_of_pos_left (hδ₂_mem.2.trans_le (min_le_right _ _)) hCt
        have h3 : Ct * (ε / (Ct + 1)) < ε := by
          calc Ct * (ε / (Ct + 1)) = (Ct / (Ct + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity : (0 : ℝ) < Ct + 1)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact h1.trans_lt (h2.trans h3)
      · rw [norm_sub_rev]
        have h1 := hcau δ₂ δ₁ hδ₂_mem.1 hle (hδ₁_mem.2.trans_le (min_le_left _ _)) t hmem_t
        have h2 : Ct * δ₁ < Ct * (ε / (Ct + 1)) :=
          mul_lt_mul_of_pos_left (hδ₁_mem.2.trans_le (min_le_right _ _)) hCt
        have h3 : Ct * (ε / (Ct + 1)) < ε := by
          calc Ct * (ε / (Ct + 1)) = (Ct / (Ct + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity : (0 : ℝ) < Ct + 1)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact h1.trans_lt (h2.trans h3)
    obtain ⟨p_t, hp_t⟩ := CompleteSpace.complete hcau_fil
    exact tendsto_nhds_limUnder ⟨p_t, hp_t⟩
  obtain ⟨C, hC, δ₀, hδ₀, hcau_unif⟩ := hcauchy_T (max Ttilde 0) (le_max_right _ _)
  have hcau_sub : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ → ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖gfSol H x y ℓ (δ₁ • wstar) (t + Real.log (1 / δ₁) / (2 * N wstar)) -
          gfSol H x y ℓ (δ₂ • wstar) (t + Real.log (1 / δ₂) / (2 * N wstar))‖ ≤ C * δ₂ :=
    fun δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ht ↦
      hcau_unif δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ t ⟨by linarith [ht.1, le_max_left Ttilde (0 : ℝ)],
        ht.2.trans (le_max_left _ _)⟩
  have hlim_err : ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖escapeLimitTwoHomog H x y ℓ wstar t -
          gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * N wstar))‖ ≤ C * δ :=
    fun δ hδ t ht ↦ by
      have htend_norm : Tendsto (fun δ₁ : ℝ ↦
          ‖gfSol H x y ℓ (δ₁ • wstar) (t + Real.log (1 / δ₁) / (2 * N wstar)) -
            gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * N wstar))‖)
          (𝓝[>] (0 : ℝ))
          (𝓝 ‖escapeLimitTwoHomog H x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * N wstar))‖) :=
        ((htend t).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend_norm ?_
      filter_upwards [Ioo_mem_nhdsGT hδ.1] with δ₁ hδ₁
      exact hcau_sub δ₁ δ hδ₁.1 hδ₁.2.le hδ.2 t ht
  obtain ⟨C_loss, hC_loss, hloss_ub⟩ := trainingLoss_le_zero_add_sub_ncf hH hℓ x
  obtain ⟨r_N, hr_N, hN_nhds⟩ := Metric.continuousAt_iff.mp
    ((neuralCorrelation_differentiable hH x y ℓ).continuous.continuousAt (x := wstar))
    (N wstar / 2) (half_pos hNpos)
  let b_ep : ℝ := (β / (4 * N wstar)) + C_loss + 1
  have hb_ep : 0 < b_ep := by positivity
  let ε : ℝ :=
    min (1 / 2 : ℝ) (Real.sqrt (min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) / b_ep))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr
    (div_pos (lt_min (lt_min (lt_min (by norm_num) hγ) hr_N) (by positivity)) hb_ep))
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_sq : ε ^ 2 ≤ min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) / b_ep := by
    have hle : ε ≤ Real.sqrt (min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) / b_ep) :=
      min_le_right _ _
    have hsq := pow_le_pow_left₀ hε_pos.le hle 2
    rwa [Real.sq_sqrt (div_nonneg
      (lt_min (lt_min (lt_min (by norm_num) hγ) hr_N) (by positivity)).le hb_ep.le)] at hsq
  have hε_cone : (β / (4 * N wstar)) * ε ^ 2 < min (min (1 / 2 : ℝ) γ) r_N := by
    have h1 : β / (4 * N wstar) < b_ep := by dsimp [b_ep]; linarith
    calc (β / (4 * N wstar)) * ε ^ 2
        < b_ep * ε ^ 2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hε_pos)
      _ ≤ b_ep * (min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) / b_ep) :=
          mul_le_mul_of_nonneg_left hε_sq hb_ep.le
      _ = min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) := mul_div_cancel₀ _ hb_ep.ne'
      _ ≤ min (min (1 / 2 : ℝ) γ) r_N := min_le_left _ _
  have hε_Closs : C_loss * ε ^ 2 ≤ N wstar / 4 := by
    have h1 : C_loss ≤ b_ep := by
      dsimp [b_ep]; linarith [div_nonneg hβ.le (by positivity : (0 : ℝ) ≤ 4 * N wstar)]
    calc C_loss * ε ^ 2 ≤ b_ep * ε ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ b_ep * (min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) / b_ep) :=
          mul_le_mul_of_nonneg_left hε_sq hb_ep.le
      _ = min (min (min (1 / 2 : ℝ) γ) r_N) (N wstar / 4) := mul_div_cancel₀ _ hb_ep.ne'
      _ ≤ N wstar / 4 := min_le_right _ _
  let η : ℝ := ε ^ 2 * (N wstar / 4)
  have hη : 0 < η := by positivity
  have hdrop_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      trainingLoss H x y ℓ (gfSol H x y ℓ (δ • wstar) (Real.log (1 / δ) / (2 * N wstar))) ≤
        trainingLoss H x y ℓ 0 - η := by
    filter_upwards [Ioo_mem_nhdsGT hε_pos] with δ hδ
    let T₂ : ℝ := Real.log (ε / δ) / (2 * N wstar)
    have hT₂_pos : 0 < T₂ := div_pos (Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)) (by positivity)
    have hT₂_le : T₂ ≤ Real.log (1 / δ) / (2 * N wstar) := by
      dsimp [T₂]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Real.log_le_log (div_pos hε_pos hδ.1) (div_le_div_of_nonneg_right hε_lt1.le hδ.1.le)
    have hdw_ne : δ • wstar ≠ 0 := smul_ne_zero hδ.1.ne' (norm_ne_zero_iff.mp (by linarith))
    have hdw_norm : ‖δ • wstar‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg hδ.1.le, hwstar, mul_one]
    have hdw_dir : ‖‖δ • wstar‖⁻¹ • (δ • wstar) - wstar‖ = 0 := by
      rw [hdw_norm, smul_smul, inv_mul_cancel₀ hδ.1.ne', one_smul, sub_self, norm_zero]
    have hexp2 : Real.exp (2 * T₂ * N wstar) = ε / δ := by
      have hid : 2 * T₂ * N wstar = Real.log (ε / δ) := by
        dsimp [T₂]; field_simp [show N wstar ≠ 0 from hNpos.ne']
      rw [hid, Real.exp_log (div_pos hε_pos hδ.1)]
    have hexp4 : Real.exp (4 * T₂ * N wstar) = (ε / δ) ^ 2 := by
      have hid : 4 * T₂ * N wstar = ((2 : ℕ) : ℝ) * (2 * T₂ * N wstar) := by norm_num; ring
      rw [hid, Real.exp_nat_mul, hexp2]
    have hsmall_ε : ‖‖δ • wstar‖⁻¹ • (δ • wstar) - wstar‖ +
        (β / (4 * N wstar)) * ‖δ • wstar‖ ^ 2 * Real.exp (4 * T₂ * N wstar) <
          min (1 / 2 : ℝ) γ := by
      rw [hdw_dir, zero_add, hdw_norm, hexp4]
      have hid : δ ^ 2 * (ε / δ) ^ 2 = ε ^ 2 := by field_simp [hδ.1.ne']
      rw [mul_assoc, hid]
      exact hε_cone.trans_le (min_le_left _ _)
    have hcomp := twoHomog_cone_comparison hH hℓ x hkkt hNpos hγ hN_cone hinn_cone hβ hβ_bd
      hdw_ne hT₂_pos.le hsmall_ε T₂ ⟨hT₂_pos.le, le_rfl⟩
    let w := gfSol H x y ℓ (δ • wstar) T₂
    have hw_norm_le : ‖w‖ ≤ ε := by
      have h1 := hcomp.2.1
      rw [hdw_norm, hexp2] at h1
      calc ‖w‖ ≤ δ * (ε / δ) := h1
        _ = ε := mul_div_cancel₀ _ hδ.1.ne'
    have hw_dir : dist (ε⁻¹ • w) wstar < r_N := by
      rw [dist_eq_norm]
      have h1 := hcomp.2.2.2
      rw [hdw_dir, zero_add, hdw_norm, hexp2, hexp4] at h1
      have hid : δ ^ 2 * (ε / δ) ^ 2 = ε ^ 2 := by field_simp [hδ.1.ne']
      rw [mul_assoc, hid] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ.1.le hε_pos.le)
      have hlhs : (δ / ε) * ‖δ⁻¹ • w - (ε / δ) • wstar‖ = ‖ε⁻¹ • w - wstar‖ := by
        calc (δ / ε) * ‖δ⁻¹ • w - (ε / δ) • wstar‖
            = ‖(δ / ε) • (δ⁻¹ • w - (ε / δ) • wstar)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.1.le hε_pos.le)]
          _ = ‖ε⁻¹ • w - wstar‖ := by
                rw [smul_sub, smul_smul, smul_smul,
                  show (δ / ε) * δ⁻¹ = ε⁻¹ by field_simp [hδ.1.ne', hε_pos.ne'],
                  show (δ / ε) * (ε / δ) = 1 by field_simp [hδ.1.ne', hε_pos.ne'], one_smul]
      have hrhs : (δ / ε) * ((ε / δ) * ((β / (4 * N wstar)) * ε ^ 2)) =
          (β / (4 * N wstar)) * ε ^ 2 := by field_simp [hδ.1.ne', hε_pos.ne']
      rw [hlhs, hrhs] at h2
      exact h2.trans_lt (hε_cone.trans_le (min_le_right _ _))
    have hNw_ge : ε ^ 2 * (N wstar / 2) ≤ N w := by
      have hNdiff := hN_nhds hw_dir
      rw [Real.dist_eq, abs_lt] at hNdiff
      have hN_u : N wstar / 2 ≤ N (ε⁻¹ • w) := by linarith
      have hhom := neuralCorrelation_isPosHomog hH x y ℓ hε_pos (ε⁻¹ • w)
      have hid : ε • (ε⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      rw [hid, Real.rpow_two] at hhom
      change ε ^ 2 * (N wstar / 2) ≤ neuralCorrelation H x y ℓ w
      rw [hhom]
      exact mul_le_mul_of_nonneg_left hN_u (sq_nonneg _)
    have hloss_T₂ : trainingLoss H x y ℓ w ≤ trainingLoss H x y ℓ 0 - η := by
      have h4 : ‖w‖ ^ (2 * (2 : ℝ)) ≤ ε ^ 4 := by
        rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) hw_norm_le 4
      have h1 : trainingLoss H x y ℓ w ≤
          trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * (2 : ℝ)) - N w := hloss_ub w
      have h2 : C_loss * ε ^ 4 ≤ η := by
        calc C_loss * ε ^ 4 = ε ^ 2 * (C_loss * ε ^ 2) := by ring
          _ ≤ ε ^ 2 * (N wstar / 4) := mul_le_mul_of_nonneg_left hε_Closs (sq_nonneg _)
          _ = η := rfl
      have h3 : C_loss * ‖w‖ ^ (2 * (2 : ℝ)) ≤ C_loss * ε ^ 4 :=
        mul_le_mul_of_nonneg_left h4 hC_loss
      calc trainingLoss H x y ℓ w
          ≤ trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * (2 : ℝ)) - N w := h1
        _ ≤ trainingLoss H x y ℓ 0 + C_loss * ε ^ 4 - ε ^ 2 * (N wstar / 2) :=
            sub_le_sub (add_le_add le_rfl h3) hNw_ge
        _ ≤ trainingLoss H x y ℓ 0 + η - ε ^ 2 * (N wstar / 2) := by linarith only [h2]
        _ = trainingLoss H x y ℓ 0 - η := by dsimp [η]; ring
    have hanti := trainingLoss_gfSol_antitoneOn hH hℓ x (δ • wstar) hT₂_pos.le hT₂_le
      (gfMaxTime_eq_top_of_two hH hℓ x (δ • wstar) ▸ WithTop.coe_lt_top _)
    exact hanti.trans hloss_T₂
  have hloss_tend : Tendsto (fun δ : ℝ ↦
      trainingLoss H x y ℓ (gfSol H x y ℓ (δ • wstar) (Real.log (1 / δ) / (2 * N wstar))))
      (𝓝[>] (0 : ℝ)) (𝓝 (trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0))) := by
    have hcont := (trainingLoss_differentiable hH hℓ x).continuous.continuousAt.tendsto
      (x := escapeLimitTwoHomog H x y ℓ wstar 0)
    have h0 := htend 0
    simp only [zero_add] at h0
    exact hcont.comp h0
  have hloss_p0 : trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) ≤
      trainingLoss H x y ℓ 0 - η := le_of_tendsto hloss_tend (by simpa using hdrop_ev)
  exact ⟨C, hC, δ₀, hδ₀, η, hη, hcau_sub, htend, hlim_err, hloss_p0⟩

/-- **Lemma `lim_exists_2hm`** (`sample.tex` `\label{lim_exists_2hm}`): pointwise Cauchy estimate,
existence of `escapeLimitTwoHomog`, approximation error `C * δ`, and strict loss drop at `t = 0`. -/
theorem lim_exists_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) (t : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ η > (0 : ℝ),
      (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < δ₀ →
        ‖gfSol H x y ℓ (δ₁ • wstar)
            (t + Real.log (1 / δ₁) / (2 * neuralCorrelation H x y ℓ wstar)) -
            gfSol H x y ℓ (δ₂ • wstar)
              (t + Real.log (1 / δ₂) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤ C * δ₂) ∧
      Tendsto (fun δ : ℝ ↦
        gfSol H x y ℓ (δ • wstar) (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar)))
        (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitTwoHomog H x y ℓ wstar t)) ∧
      (∀ δ ∈ Ioo (0 : ℝ) δ₀,
        ‖escapeLimitTwoHomog H x y ℓ wstar t -
            gfSol H x y ℓ (δ • wstar)
              (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤ C * δ) ∧
      trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) ≤ trainingLoss H x y ℓ 0 - η := by
  obtain ⟨C, hC, δ₀, hδ₀, η, hη, hcau, htend, herr, hdrop⟩ :=
    lim_exists_twoHomog_on hH hℓ x hkkt hNpos |t|
  have ht_mem : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  exact ⟨C, hC, δ₀, hδ₀, η, hη,
    fun δ₁ δ₂ h1 h12 h2 ↦ hcau δ₁ δ₂ h1 h12 h2 t ht_mem, htend t,
    fun δ hδ ↦ herr δ hδ t ht_mem, hdrop⟩

/-- Uniform convergence on `Icc (-T) T` of continuous forward gradient-flow slices `u_δ` implies
the limit solves the gradient-flow ODE on `Ioo (-T) T`. -/
theorem hasDerivAt_of_tendsto_gfSol_Icc
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {p : ℝ → EuclideanSpace ℝ (Fin k)} {T C δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin k)}
    (hu_sol : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ContinuousOn (u δ) (Icc (-T) T) ∧
      ∀ s ∈ Icc (-T) T, HasDerivAt (u δ) (-trainingLossGrad H x y ℓ (u δ s)) s)
    (hu_close : ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ s ∈ Icc (-T) T, ‖p s - u δ s‖ ≤ C * δ)
    (t : ℝ) (ht : t ∈ Ioo (-T) T) :
    HasDerivAt p (-trainingLossGrad H x y ℓ (p t)) t := by
  have hp_cont : ContinuousOn p (Icc (-T) T) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    let δ : ℝ := min (δ₀ / 2) (ε / (3 * (|C| + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos hε (by positivity))
    have hδ_mem : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩
    obtain ⟨r, hr, hcont_u⟩ :=
      Metric.continuousOn_iff.mp (hu_sol δ hδ_mem).1 s hs (ε / 3) (by linarith)
    refine ⟨r, hr, fun y hy hyd ↦ ?_⟩
    have h1 : ‖p y - u δ y‖ ≤ |C| * δ := (hu_close δ hδ_mem y hy).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le)
    have h2 : ‖u δ y - u δ s‖ < ε / 3 := by simpa [dist_eq_norm] using hcont_u y hy hyd
    have h3 : ‖u δ s - p s‖ ≤ |C| * δ := by
      rw [norm_sub_rev]
      exact (hu_close δ hδ_mem s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le)
    have hCd : |C| * δ < ε / 3 := by
      have hle : δ ≤ ε / (3 * (|C| + 1)) := min_le_right _ _
      calc |C| * δ ≤ |C| * (ε / (3 * (|C| + 1))) := mul_le_mul_of_nonneg_left hle (abs_nonneg C)
        _ = (|C| / (|C| + 1)) * (ε / 3) := by field_simp
        _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith))
            (by linarith)
        _ = ε / 3 := one_mul _
    rw [dist_eq_norm]
    calc ‖p y - p s‖ = ‖(p y - u δ y) + (u δ y - u δ s) + (u δ s - p s)‖ := by congr 1; abel
      _ ≤ ‖p y - u δ y‖ + ‖u δ y - u δ s‖ + ‖u δ s - p s‖ := by
          linarith [norm_add_le (p y - u δ y) (u δ y - u δ s),
            norm_add_le ((p y - u δ y) + (u δ y - u δ s)) (u δ s - p s)]
      _ < ε := by linarith
  let v := fun w : EuclideanSpace ℝ (Fin k) ↦ -trainingLossGrad H x y ℓ w
  have hv_lip : LocallyLipschitz v := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hp_cont.norm).bddAbove
  let R : ℝ := max M 0 + |C| * δ₀ + 1
  obtain ⟨Kv, hKv⟩ :=
    (hv_lip.locallyLipschitzOn (s := closedBall 0 R)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 R)
  have hp_mem : ∀ s ∈ Icc (-T) T, p s ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := fun s hs ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)
    have hCδ : 0 ≤ |C| * δ₀ := mul_nonneg (abs_nonneg C) hδ₀.le
    dsimp [R]; linarith
  have hv_p_cont : ContinuousOn (fun s ↦ v (p s)) (Icc (-T) T) :=
    hv_lip.continuous.comp_continuousOn hp_cont
  have hftc_p : ∀ s ∈ Icc (-T) T, p s - p 0 = ∫ τ in (0 : ℝ)..s, v (p τ) := fun s hs ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
    have hlim_lhs : Tendsto (fun δ : ℝ ↦ u δ s - u δ 0) (𝓝[>] (0 : ℝ)) (𝓝 (p s - p 0)) := by
      have hconv : ∀ (r : ℝ), r ∈ Icc (-T) T →
          Tendsto (fun δ : ℝ ↦ u δ r) (𝓝[>] (0 : ℝ)) (𝓝 (p r)) := fun r hr ↦ by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (div_pos hε (by positivity : 0 < |C| + 1)))]
          with δ hδ
        have hδ_mem : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
        rw [dist_eq_norm, norm_sub_rev]
        have hbd := (hu_close δ hδ_mem r hr).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) hδ.1.le)
        have hlt : |C| * δ < ε := by
          have h2 : δ < ε / (|C| + 1) := hδ.2.trans_le (min_le_right _ _)
          calc |C| * δ ≤ (|C| + 1) * δ :=
                mul_le_mul_of_nonneg_right (by linarith) hδ.1.le
            _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ε := mul_div_cancel₀ _ (by positivity)
        exact hbd.trans_lt hlt
      exact (hconv s hs).sub (hconv 0 h0_mem)
    have hlim_rhs : Tendsto (fun δ : ℝ ↦ ∫ τ in (0 : ℝ)..s, v (u δ τ))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in (0 : ℝ)..s, v (p τ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let Ktot : ℝ := ((Kv : ℝ) + 1) * (|C| + 1) * (T + 1)
      have hKtot : 0 < Ktot := by positivity
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (div_pos hε hKtot))] with δ hδ
      have hδ_mem : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hu_mem : ∀ τ ∈ Icc (-T) T, u δ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R :=
        fun τ hτ ↦ by
          rw [mem_closedBall_zero_iff]
          have hpu := hu_close δ hδ_mem τ hτ
          have hp_b := (hM ⟨τ, hτ, rfl⟩).trans (le_max_left M 0)
          have hCδ_le : C * δ ≤ |C| * δ₀ :=
            mul_le_mul (le_abs_self C) hδ_mem.2.le hδ.1.le (abs_nonneg C)
          calc ‖u δ τ‖ ≤ ‖u δ τ - p τ‖ + ‖p τ‖ := by
                simpa only [sub_add_cancel] using norm_add_le (u δ τ - p τ) (p τ)
            _ ≤ C * δ + max M 0 := by rw [norm_sub_rev]; linarith
            _ ≤ |C| * δ₀ + max M 0 := by linarith
            _ ≤ R := by dsimp [R]; linarith
      have hu_cont_v : ContinuousOn (fun τ ↦ v (u δ τ)) (Icc (-T) T) :=
        hv_lip.continuous.comp_continuousOn (hu_sol δ hδ_mem).1
      have hsub_icc : uIcc 0 s ⊆ Icc (-T) T := Set.uIcc_subset_Icc h0_mem hs
      have hdiff_int :
          (∫ τ in (0 : ℝ)..s, v (u δ τ)) - (∫ τ in (0 : ℝ)..s, v (p τ)) =
            ∫ τ in (0 : ℝ)..s, (v (u δ τ) - v (p τ)) :=
        (intervalIntegral.integral_sub
          ((hu_cont_v.mono hsub_icc).intervalIntegrable)
          ((hv_p_cont.mono hsub_icc).intervalIntegrable)).symm
      rw [dist_eq_norm, hdiff_int]
      have hnorm_bd : ∀ τ ∈ uIcc 0 s, ‖v (u δ τ) - v (p τ)‖ ≤ (Kv : ℝ) * (|C| + 1) * δ :=
        fun τ hτ ↦ by
          have hτ_icc := hsub_icc hτ
          have h1 : ‖v (u δ τ) - v (p τ)‖ ≤ (Kv : ℝ) * ‖u δ τ - p τ‖ := by
            simpa only [dist_eq_norm] using
              hKv.dist_le_mul (u δ τ) (hu_mem τ hτ_icc) (p τ) (hp_mem τ hτ_icc)
          have h2 : ‖u δ τ - p τ‖ ≤ (|C| + 1) * δ := by
            rw [norm_sub_rev]
            calc ‖p τ - u δ τ‖ ≤ C * δ := hu_close δ hδ_mem τ hτ_icc
              _ ≤ (|C| + 1) * δ :=
                  mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hδ.1.le
          calc ‖v (u δ τ) - v (p τ)‖ ≤ (Kv : ℝ) * ((|C| + 1) * δ) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 Kv.coe_nonneg)
            _ = (Kv : ℝ) * (|C| + 1) * δ := by ring
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun τ hτ ↦ hnorm_bd τ (Set.uIoc_subset_uIcc hτ))
      have hs_abs : |s - 0| ≤ T := by
        rw [sub_zero, abs_le]; exact ⟨hs.1, hs.2⟩
      calc ‖∫ τ in (0 : ℝ)..s, (v (u δ τ) - v (p τ))‖
          ≤ (Kv : ℝ) * (|C| + 1) * δ * |s - 0| := hni
        _ ≤ (Kv : ℝ) * (|C| + 1) * δ * T :=
            mul_le_mul_of_nonneg_left hs_abs
              (mul_nonneg (mul_nonneg Kv.coe_nonneg (by positivity)) hδ.1.le)
        _ = (Kv : ℝ) * (|C| + 1) * T * δ := by ring
        _ ≤ Ktot * δ := by
            dsimp [Ktot]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (by linarith) hT.le (by positivity))
              hδ.1.le
        _ < ε := by
            have h2 : δ < ε / Ktot := hδ.2.trans_le (min_le_right _ _)
            calc Ktot * δ < Ktot * (ε / Ktot) := mul_lt_mul_of_pos_left h2 hKtot
              _ = ε := mul_div_cancel₀ _ hKtot.ne'
    have heq_δ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), u δ s - u δ 0 = ∫ τ in (0 : ℝ)..s, v (u δ τ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      have hu_cont_v : ContinuousOn (fun τ ↦ v (u δ τ)) (Icc (-T) T) :=
        hv_lip.continuous.comp_continuousOn (hu_sol δ hδ).1
      have hsub_icc : uIcc 0 s ⊆ Icc (-T) T := Set.uIcc_subset_Icc h0_mem hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ (hu_sol δ hδ).2 τ (hsub_icc hτ))
        ((hu_cont_v.mono hsub_icc).intervalIntegrable)
      exact hftc.symm
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq_δ.mono fun _ h ↦ h.symm))
  have hmem_nhds : Icc (-T) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hsub_t : uIcc 0 t ⊆ Icc (-T) T :=
    Set.uIcc_subset_Icc ⟨by linarith, hT.le⟩ (Ioo_subset_Icc_self ht)
  have hint_deriv := intervalIntegral.integral_hasDerivAt_right
    ((hv_p_cont.mono hsub_t).intervalIntegrable)
    ((hv_p_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (le_inf le_rfl (le_principal_iff.mpr hmem_nhds)))
    ((hv_p_cont t (Ioo_subset_Icc_self ht)).continuousAt hmem_nhds)
  have hderiv_p : HasDerivAt (fun s ↦ p 0 + ∫ τ in (0 : ℝ)..s, v (p τ)) (v (p t)) t := by
    simpa only [zero_add] using hint_deriv.const_add (p 0)
  refine hderiv_p.congr_of_eventuallyEq (eventually_of_mem hmem_nhds fun s hs ↦ ?_)
  dsimp only
  rw [← hftc_p s hs]; abel

/-- Global two-sided ODE solution property of `escapeLimitTwoHomog`. -/
theorem escapeLimitTwoHomog_isGlobalODESol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ODE.IsGlobalODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ
      (escapeLimitTwoHomog H x y ℓ wstar 0) (escapeLimitTwoHomog H x y ℓ wstar) := by
  refine ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
  let N := neuralCorrelation H x y ℓ
  let T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  obtain ⟨C, _, δ₀, hδ₀, _, _, _, _, herr, _⟩ :=
    lim_exists_twoHomog_on hH hℓ x hkkt hNpos T
  let δ_time : ℝ := Real.exp (-2 * N wstar * T)
  let δ₀' : ℝ := min δ₀ δ_time
  have hδ₀' : 0 < δ₀' := lt_min hδ₀ (Real.exp_pos _)
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin k) := fun δ s ↦
    gfSol H x y ℓ (δ • wstar) (s + Real.log (1 / δ) / (2 * N wstar))
  have hu_sol : ∀ δ ∈ Ioo (0 : ℝ) δ₀', ContinuousOn (u δ) (Icc (-T) T) ∧
      ∀ s ∈ Icc (-T) T, HasDerivAt (u δ) (-trainingLossGrad H x y ℓ (u δ s)) s := fun δ hδ ↦ by
    have hδ_exp : δ < Real.exp (-2 * N wstar * T) := hδ.2.trans_le (min_le_right _ _)
    have hlog : Real.log δ < -2 * N wstar * T := by
      simpa only [Real.log_exp] using Real.log_lt_log hδ.1 hδ_exp
    have hTbase_gt : T < Real.log (1 / δ) / (2 * N wstar) := by
      have h1 : Real.log (1 / δ) = -Real.log δ := by simp
      rw [h1, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N wstar)]
      linarith
    have hmax : gfMaxTime H x y ℓ (δ • wstar) = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x (δ • wstar)
    have hlt_max : ((T + Real.log (1 / δ) / (2 * N wstar) : ℝ) : WithTop ℝ) <
        gfMaxTime H x y ℓ (δ • wstar) := hmax ▸ WithTop.coe_lt_top _
    have hloc := gfSol_isLocalForwardODESol hH hℓ x (δ • wstar)
      (by linarith : 0 ≤ T + Real.log (1 / δ) / (2 * N wstar)) hlt_max
    have hmaps : MapsTo (fun s : ℝ ↦ s + Real.log (1 / δ) / (2 * N wstar)) (Icc (-T) T)
        (Icc 0 (T + Real.log (1 / δ) / (2 * N wstar))) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨hloc.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
      fun s hs ↦ ?_⟩
    have hs_pos : 0 < s + Real.log (1 / δ) / (2 * N wstar) := by linarith [hs.1]
    have hs_max : ((s + Real.log (1 / δ) / (2 * N wstar) : ℝ) : WithTop ℝ) <
        maximalForwardTime (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • wstar) := by
      change ((s + Real.log (1 / δ) / (2 * N wstar) : ℝ) : WithTop ℝ) <
        gfMaxTime H x y ℓ (δ • wstar)
      rw [hmax]
      exact WithTop.coe_lt_top _
    have hd : HasDerivAt (gfSol H x y ℓ (δ • wstar))
        (-trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • wstar)
          (s + Real.log (1 / δ) / (2 * N wstar))))
        (s + Real.log (1 / δ) / (2 * N wstar)) :=
      maximalForwardSol_hasDerivAt (trainingLossGrad_locallyLipschitz hH hℓ x).neg
        (δ • wstar) hs_pos hs_max
    have hadd : HasDerivAt (fun τ : ℝ ↦ τ + Real.log (1 / δ) / (2 * N wstar)) 1 s :=
      (hasDerivAt_id' s).add_const _
    simpa only [Function.comp_def, one_smul] using hd.scomp s hadd
  have hu_close : ∀ δ ∈ Ioo (0 : ℝ) δ₀', ∀ s ∈ Icc (-T) T,
      ‖escapeLimitTwoHomog H x y ℓ wstar s - u δ s‖ ≤ C * δ := fun δ hδ s hs ↦
    herr δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ s hs
  exact hasDerivAt_of_tendsto_gfSol_Icc hH hℓ x hT hδ₀' hu_sol hu_close t
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Forward agreement `escapeLimitTwoHomog t = gfSol (p 0) t` for all `t ≥ 0`. -/
theorem escapeLimitTwoHomog_eq_gfSol
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) {t : ℝ} (ht : 0 ≤ t) :
    escapeLimitTwoHomog H x y ℓ wstar t =
      gfSol H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) t := by
  have hglob := escapeLimitTwoHomog_isGlobalODESol hH hℓ x hkkt hNpos
  have hmax : gfMaxTime H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) = ⊤ :=
    gfMaxTime_eq_top_of_two hH hℓ x _
  have hloc := (gfSol_isLocalForwardODESol hH hℓ x (escapeLimitTwoHomog H x y ℓ wstar 0) ht
    (hmax ▸ WithTop.coe_lt_top _)).to_isLocalODESolIcc
  have hp_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ 0 t
      (escapeLimitTwoHomog H x y ℓ wstar) :=
    ⟨ht, fun _ _ ↦ mem_univ _, fun s _ ↦ (hglob.hasDerivAt s).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn_left
    (trainingLossGrad_locallyLipschitz hH hℓ x).neg.locallyLipschitzOn
    hp_sol hloc (by rw [gfSol_zero]) ⟨ht, le_rfl⟩

/-- `escapeLimitTwoHomog t ≠ 0` and `trainingLoss (p t) ≤ trainingLoss 0 - η` for all `t ≥ 0`,
with `p t ≠ 0` globally for all `t : ℝ`. -/
theorem escapeLimitTwoHomog_ne_zero_and_loss_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ η > (0 : ℝ),
      (∀ t : ℝ, escapeLimitTwoHomog H x y ℓ wstar t ≠ 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar t) ≤
          trainingLoss H x y ℓ 0 - η) := by
  obtain ⟨_, _, _, _, η, hη, _, _, _, hdrop0⟩ := lim_exists_twoHomog hH hℓ x hkkt hNpos 0
  have hglob := escapeLimitTwoHomog_isGlobalODESol hH hℓ x hkkt hNpos
  have hloss_ge : ∀ t : ℝ, 0 ≤ t →
      trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar t) ≤
        trainingLoss H x y ℓ 0 - η := fun t ht ↦ by
    rw [escapeLimitTwoHomog_eq_gfSol hH hℓ x hkkt hNpos ht]
    have hanti := trainingLoss_gfSol_antitoneOn hH hℓ x (escapeLimitTwoHomog H x y ℓ wstar 0)
      le_rfl ht (gfMaxTime_eq_top_of_two hH hℓ x _ ▸ WithTop.coe_lt_top _)
    rw [gfSol_zero] at hanti
    exact hanti.trans hdrop0
  refine ⟨η, hη, fun t ht0 ↦ ?_, hloss_ge⟩
  rcases le_or_gt 0 t with ht | ht
  · have h1 := hloss_ge t ht
    rw [ht0] at h1
    linarith
  · have hp_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ t 0
        (escapeLimitTwoHomog H x y ℓ wstar) :=
      ⟨ht.le, fun _ _ ↦ mem_univ _, fun s _ ↦ (hglob.hasDerivAt s).hasDerivWithinAt⟩
    have h0_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ t 0
        (fun _ ↦ 0) :=
      ⟨ht.le, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        have hv0 : -trainingLossGrad H x y ℓ 0 = 0 := by
          rw [gradient_trainingLoss_zero_eq_zero hH ℓ x y, neg_zero]
        simpa only [hv0] using (hasDerivWithinAt_const s (Icc t 0) (0 : EuclideanSpace ℝ (Fin k)))⟩
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn_left
      (trainingLossGrad_locallyLipschitz hH hℓ x).neg.locallyLipschitzOn
      hp_sol h0_sol ht0
    have hp0 := heq ⟨ht.le, le_rfl⟩
    dsimp only at hp0
    rw [hp0] at hdrop0
    linarith

end TwoHomogLimit

end Papers.arxiv_2502_15952
