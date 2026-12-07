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

public import Papers.arxiv_2502_15952.TwoHomogCore

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Perturbed Escape Stability and Loss Upper Bounds (2-Homogeneous Case)

Formalization of Lemma `\label{init_dl3_2hm}` and the convex-smoothness loss upper bound
(`\label{loss_ub_2hm}` / `\label{loss_ub_Lhm}`) from Section 3 and Appendix B of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `init_dl3_twoHomog_uniform`, `init_dl3_twoHomog`: $O(\delta^3)$-perturbed initializations near
  $\delta w_*$ stay within $O(\delta)$ of $\bm{\psi}(t + \ln(1/\delta)/(2\mathcal{N}(w_*)),
  \delta w_*)$ uniformly on $[-\widetilde{T}, \widetilde{T}]$ (`init_dl3_2hm`).
* `trainingLoss_le_zero_add_sub_ncf`: convex-smoothness upper bound
  $\mathcal{L}(w) \le \mathcal{L}(0) + C_{\text{loss}} \|w\|^{2L} - \mathcal{N}(w)$ valid for
  any degree $L \ge 2$ (`loss_ub_2hm`, `loss_ub_Lhm`).

## Source correspondence

* `sample.tex`:
  - Lem. `\label{init_dl3_2hm}`: `init_dl3_twoHomog_uniform`, `init_dl3_twoHomog`.
  - Eq. `\label{loss_ub_2hm}`, `\label{loss_ub_Lhm}`: `trainingLoss_le_zero_add_sub_ncf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section TwoHomogPerturb

variable {d k n : ℕ}

private lemma norm_inv_smul_sub_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a wstar : E} {δ C₁ : ℝ} (hδ : 0 < δ) (hwstar : ‖wstar‖ = 1) (hC₁ : 0 < C₁)
    (hC₁_bd : C₁ * δ ^ 2 ≤ 1 / 2) (ha : ‖a - δ • wstar‖ ≤ C₁ * δ ^ 3) :
    (1 / 2 : ℝ) * δ ≤ ‖a‖ ∧ ‖a‖ ≤ (3 / 2 : ℝ) * δ ∧ a ≠ 0 ∧
      ‖‖a‖⁻¹ • a - wstar‖ ≤ 4 * C₁ * δ ^ 2 := by
  have hnorm_dw : ‖δ • wstar‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, hwstar, mul_one]
  have hdiff_abs : |‖a‖ - δ| ≤ C₁ * δ ^ 3 := by
    calc |‖a‖ - δ| = |‖a‖ - ‖δ • wstar‖| := by rw [hnorm_dw]
      _ ≤ ‖a - δ • wstar‖ := abs_norm_sub_norm_le a (δ • wstar)
      _ ≤ C₁ * δ ^ 3 := ha
  have hlow : (1 / 2 : ℝ) * δ ≤ ‖a‖ := by
    have h1 := (abs_le.mp hdiff_abs).1
    have h2 : C₁ * δ ^ 3 = (C₁ * δ ^ 2) * δ := by ring
    nlinarith
  have hhigh : ‖a‖ ≤ (3 / 2 : ℝ) * δ := by
    have h1 := (abs_le.mp hdiff_abs).2
    have h2 : C₁ * δ ^ 3 = (C₁ * δ ^ 2) * δ := by ring
    nlinarith
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hdir : ‖‖a‖⁻¹ • a - wstar‖ ≤ 4 * C₁ * δ ^ 2 := by
    have hid : ‖a‖⁻¹ • a - wstar = ‖a‖⁻¹ • (a - ‖a‖ • wstar) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
    have htri : ‖a - ‖a‖ • wstar‖ ≤ ‖a - δ • wstar‖ + ‖δ • wstar - ‖a‖ • wstar‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub a (δ • wstar) (‖a‖ • wstar)
    have hsm : ‖δ • wstar - ‖a‖ • wstar‖ ≤ C₁ * δ ^ 3 := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hwstar, mul_one, abs_sub_comm]
      exact hdiff_abs
    rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    calc ‖a‖⁻¹ * ‖a - ‖a‖ • wstar‖
        ≤ ((1 / 2 : ℝ) * δ)⁻¹ * (2 * C₁ * δ ^ 3) := by
          refine mul_le_mul (inv_anti₀ (by positivity) hlow) (by linarith)
            (norm_nonneg _) (by positivity)
      _ = 4 * C₁ * δ ^ 2 := by field_simp [hδ.ne']; ring
  exact ⟨hlow, hhigh, ha_ne, hdir⟩

/-- **Lemma `init_dl3_2hm` (uniform over `a`)**: there exist `C > 0` and `δ₀ > 0` independent of
`a` such that whenever `0 < δ < δ₀` and `‖a - δ • w_*‖ ≤ C₁ * δ ^ 3`, the trajectories from `a`
and `δ • w_*` remain within `C * δ` on `[-\widetilde{T}, \widetilde{T}]` after shifting by
`log (1 / δ) / (2 * N(w_*))`. -/
theorem init_dl3_twoHomog_uniform
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      ∀ a : EuclideanSpace ℝ (Fin k), ‖a - δ • wstar‖ ≤ C₁ * δ ^ 3 →
        ∀ t ∈ Icc (-Ttilde) Ttilde,
          ‖gfSol H x y ℓ a (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar)) -
              gfSol H x y ℓ (δ • wstar)
                (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤
            C * δ := by
  let N := neuralCorrelation H x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  let T_pos : ℝ := max Ttilde 0
  have hT_pos_nn : 0 ≤ T_pos := le_max_right _ _
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ₂, hγ₂, hcone2⟩ :=
    ncf_cone_one_sided_lipschitz_two_boundedRatio hH x y ℓ hkkt (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨γ₃, hγ₃, hhess⟩ := ncf_hessian_cone_quad_le hH x y ℓ hkkt hNpos.le hNpos
  let γ : ℝ := min γ₁ (min γ₂ (min γ₃ (1 / 4)))
  have hγ : 0 < γ := lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (by norm_num)))
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le_two hH hℓ x
  obtain ⟨ζ, hζ, hζ_bd⟩ := norm_lossResidual_sub_le_two hH hℓ x
  obtain ⟨μ, hμ, hnorm_gf⟩ := gfSol_norm_le_of_two hH hℓ x
  let m_cone : ℝ := min (1 / 2 : ℝ) γ
  have hm_pos : 0 < m_cone := lt_min (by norm_num) hγ
  let B_quad : ℝ := (β / (4 * N wstar)) * (9 / 4 : ℝ) + ζ * (9 / 4 : ℝ) + 1
  have hB_pos : 0 < B_quad := by positivity
  let C₄ : ℝ := min (Real.exp (-2 * N wstar * T_pos))
    (Real.sqrt (min (m_cone / 2) (N wstar) / B_quad))
  have hC₄_pos : 0 < C₄ :=
    lt_min (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos (lt_min (half_pos hm_pos) hNpos) hB_pos))
  have hC₄_exp : C₄ ≤ Real.exp (-2 * N wstar * T_pos) := min_le_left _ _
  have hC₄_sq : C₄ ^ 2 ≤ min (m_cone / 2) (N wstar) / B_quad := by
    have hle : C₄ ≤ Real.sqrt (min (m_cone / 2) (N wstar) / B_quad) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hC₄_pos.le hle 2
    rwa [Real.sq_sqrt (div_nonneg (lt_min (half_pos hm_pos) hNpos).le hB_pos.le)] at hsq
  have hC₄_small : (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2 < m_cone / 2 := by
    have h1 : (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2 =
        ((β / (4 * N wstar)) * (9 / 4 : ℝ)) * C₄ ^ 2 := by ring
    have h2 : (β / (4 * N wstar)) * (9 / 4 : ℝ) < B_quad := by
      dsimp [B_quad]; linarith [mul_nonneg hζ.le (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    calc (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2
        = ((β / (4 * N wstar)) * (9 / 4 : ℝ)) * C₄ ^ 2 := h1
      _ < B_quad * C₄ ^ 2 := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hC₄_pos)
      _ ≤ B_quad * (min (m_cone / 2) (N wstar) / B_quad) :=
          mul_le_mul_of_nonneg_left hC₄_sq hB_pos.le
      _ = min (m_cone / 2) (N wstar) := mul_div_cancel₀ _ hB_pos.ne'
      _ ≤ m_cone / 2 := min_le_left _ _
  have hC₄_ζ : ζ * ((3 / 2 : ℝ) * C₄) ^ 2 ≤ N wstar := by
    have h1 : ζ * ((3 / 2 : ℝ) * C₄) ^ 2 = (ζ * (9 / 4 : ℝ)) * C₄ ^ 2 := by ring
    have h2 : ζ * (9 / 4 : ℝ) ≤ B_quad := by
      dsimp [B_quad]
      have hnn : 0 ≤ β / (4 * N wstar) * (9 / 4) := by positivity
      linarith only [hnn]
    calc ζ * ((3 / 2 : ℝ) * C₄) ^ 2 = (ζ * (9 / 4 : ℝ)) * C₄ ^ 2 := h1
      _ ≤ B_quad * C₄ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ B_quad * (min (m_cone / 2) (N wstar) / B_quad) :=
          mul_le_mul_of_nonneg_left hC₄_sq hB_pos.le
      _ = min (m_cone / 2) (N wstar) := mul_div_cancel₀ _ hB_pos.ne'
      _ ≤ N wstar := min_le_right _ _
  let t₀ : ℝ := Real.log C₄ / (2 * N wstar)
  have ht₀_le : t₀ ≤ -T_pos := by
    have hlog : Real.log C₄ ≤ -2 * N wstar * T_pos := by
      simpa only [Real.log_exp] using Real.log_le_log hC₄_pos hC₄_exp
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N wstar)]
    linarith
  let R : ℝ := (3 / 2 : ℝ) * C₄ * Real.exp (2 * μ * (T_pos - t₀)) + 1
  have ht₀_le_T : t₀ ≤ T_pos := ht₀_le.trans (by linarith)
  obtain ⟨C_lip, hC_lip, hshift_lip⟩ := gfSol_lipschitz_on_shift hH hℓ x (a := t₀) (t₀ := t₀)
    (b := T_pos) (R := R) le_rfl ht₀_le_T
  let C : ℝ := C_lip * (C₁ * C₄ ^ 2) + 1
  let δ₀ : ℝ := min (C₄ / 2) (min (Real.sqrt (1 / (2 * C₁))) (Real.sqrt (m_cone / (9 * C₁))))
  have hC_pos : 0 < C := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨C, hC_pos, δ₀, hδ₀_pos, fun δ hδ a ha t ht ↦ ?_⟩
  have hδ_lt_C₄ : δ < C₄ := hδ.2.trans_le ((min_le_left _ _).trans (by linarith))
  have hC₁δ₂_half : C₁ * δ ^ 2 ≤ 1 / 2 := by
    have hlt : δ < Real.sqrt (1 / (2 * C₁)) :=
      hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : δ ^ 2 < 1 / (2 * C₁) := by
      calc δ ^ 2 < (Real.sqrt (1 / (2 * C₁))) ^ 2 := pow_lt_pow_left₀ hlt hδ.1.le two_ne_zero
        _ = 1 / (2 * C₁) := Real.sq_sqrt (by positivity)
    calc C₁ * δ ^ 2 ≤ C₁ * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left hsq.le hC₁.le
      _ = 1 / 2 := by field_simp [hC₁.ne']
  have h4C₁δ₂ : 4 * C₁ * δ ^ 2 < m_cone / 2 := by
    have hlt : δ < Real.sqrt (m_cone / (9 * C₁)) :=
      hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : δ ^ 2 < m_cone / (9 * C₁) := by
      calc δ ^ 2 < (Real.sqrt (m_cone / (9 * C₁))) ^ 2 :=
            pow_lt_pow_left₀ hlt hδ.1.le two_ne_zero
        _ = m_cone / (9 * C₁) := Real.sq_sqrt (by positivity)
    calc 4 * C₁ * δ ^ 2 < 4 * C₁ * (m_cone / (9 * C₁)) := by gcongr
      _ = (4 / 9 : ℝ) * m_cone := by field_simp [hC₁.ne']
      _ < m_cone / 2 := by linarith
  obtain ⟨ha_low, ha_high, ha_ne, ha_dir⟩ :=
    norm_inv_smul_sub_of_ball hδ.1 hwstar hC₁ hC₁δ₂_half ha
  let T_cap : ℝ := Real.log (C₄ / δ) / (2 * N wstar)
  have hC₄_div_gt1 : 1 < C₄ / δ := (one_lt_div hδ.1).mpr hδ_lt_C₄
  have hT_cap_pos : 0 < T_cap := div_pos (Real.log_pos hC₄_div_gt1) (by positivity)
  have hNw_ne : N wstar ≠ 0 := hNpos.ne'
  have hexp_Tcap : Real.exp (2 * T_cap * N wstar) = C₄ / δ := by
    have hid : 2 * T_cap * N wstar = Real.log (C₄ / δ) := by
      dsimp [T_cap]; field_simp [hNw_ne]
    rw [hid, Real.exp_log (div_pos hC₄_pos hδ.1)]
  have hexp4_Tcap : Real.exp (4 * T_cap * N wstar) = (C₄ / δ) ^ 2 := by
    have hid : 4 * T_cap * N wstar = ((2 : ℕ) : ℝ) * (2 * T_cap * N wstar) := by norm_num; ring
    rw [hid, Real.exp_nat_mul, hexp_Tcap]
  have hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N u ≤ N wstar := fun u hu hc ↦ by
    have h1 := (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.2
    have hsq : 0 ≤ (Δ / 4) * ‖u - wstar‖ ^ 2 := mul_nonneg (by linarith [hkkt.2.1]) (sq_nonneg _)
    linarith
  have hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ →
        ⟪∇ N (t₁ • u) - ∇ N (t₂ • wstar), t₁ • u - t₂ • wstar⟫_ℝ ≤
          2 * N wstar * ‖t₁ • u - t₂ • wstar‖ ^ 2 := fun u hu hc t₁ t₂ ht₁ ht₁₂ ht2 ↦
    hcone2 u hu (hc.trans' (sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) 1))
      t₁ t₂ ht₁ ht₁₂ ht2
  have hsmall_a : ‖‖a‖⁻¹ • a - wstar‖ +
      (β / (4 * N wstar)) * ‖a‖ ^ 2 * Real.exp (4 * T_cap * N wstar) < m_cone := by
    have h2 : (β / (4 * N wstar)) * ‖a‖ ^ 2 * Real.exp (4 * T_cap * N wstar) ≤
        (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2 := by
      rw [hexp4_Tcap]
      have hsq_le : ‖a‖ ^ 2 * (C₄ / δ) ^ 2 ≤ ((3 / 2 : ℝ) * C₄) ^ 2 := by
        have hle1 : ‖a‖ ^ 2 ≤ ((3 / 2 : ℝ) * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_high 2
        calc ‖a‖ ^ 2 * (C₄ / δ) ^ 2 ≤ ((3 / 2 : ℝ) * δ) ^ 2 * (C₄ / δ) ^ 2 := by gcongr
          _ = ((3 / 2 : ℝ) * C₄) ^ 2 := by field_simp [hδ.1.ne']
      calc (β / (4 * N wstar)) * ‖a‖ ^ 2 * (C₄ / δ) ^ 2
          = (β / (4 * N wstar)) * (‖a‖ ^ 2 * (C₄ / δ) ^ 2) := by ring
        _ ≤ (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2 := by gcongr
    linarith [ha_dir, h4C₁δ₂, hC₄_small]
  have hdw_ne : δ • wstar ≠ 0 := smul_ne_zero hδ.1.ne' (norm_ne_zero_iff.mp (by linarith))
  have hdw_norm : ‖δ • wstar‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.1.le, hwstar, mul_one]
  have hdw_dir : ‖‖δ • wstar‖⁻¹ • (δ • wstar) - wstar‖ = 0 := by
    rw [hdw_norm, smul_smul, inv_mul_cancel₀ hδ.1.ne', one_smul, sub_self, norm_zero]
  have hsmall_dw : ‖‖δ • wstar‖⁻¹ • (δ • wstar) - wstar‖ +
      (β / (4 * N wstar)) * ‖δ • wstar‖ ^ 2 * Real.exp (4 * T_cap * N wstar) < m_cone := by
    rw [hdw_dir, zero_add, hdw_norm, hexp4_Tcap]
    have hsq_le : (β / (4 * N wstar)) * δ ^ 2 * (C₄ / δ) ^ 2 ≤
        (β / (4 * N wstar)) * ((3 / 2 : ℝ) * C₄) ^ 2 := by
      have hid : δ ^ 2 * (C₄ / δ) ^ 2 = C₄ ^ 2 := by field_simp [hδ.1.ne']
      rw [mul_assoc, hid]
      have hc : C₄ ^ 2 ≤ ((3 / 2 : ℝ) * C₄) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg C₄]
      gcongr
    linarith [hC₄_small]
  have hcomp_a := twoHomog_cone_comparison hH hℓ x hkkt hNpos hγ hN_cone hinn_cone hβ hβ_bd
    ha_ne hT_cap_pos.le hsmall_a
  have hcomp_u := twoHomog_cone_comparison hH hℓ x hkkt hNpos hγ hN_cone hinn_cone hβ hβ_bd
    hdw_ne hT_cap_pos.le hsmall_dw
  let q := gfSol H x y ℓ a
  let u := gfSol H x y ℓ (δ • wstar)
  have hmax_a : gfMaxTime H x y ℓ a = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x a
  have hmax_u : gfMaxTime H x y ℓ (δ • wstar) = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x (δ • wstar)
  have hloc_a := gfSol_isLocalForwardODESol hH hℓ x a hT_cap_pos.le (hmax_a ▸ WithTop.coe_lt_top _)
  have hloc_u :=
    gfSol_isLocalForwardODESol hH hℓ x (δ • wstar) hT_cap_pos.le (hmax_u ▸ WithTop.coe_lt_top _)
  have hq_norm_Tcap : ‖q T_cap‖ ≤ (3 / 2 : ℝ) * C₄ := by
    have h1 := (hcomp_a T_cap ⟨hT_cap_pos.le, le_rfl⟩).2.1
    rw [hexp_Tcap] at h1
    calc ‖q T_cap‖ ≤ ‖a‖ * (C₄ / δ) := h1
      _ ≤ ((3 / 2 : ℝ) * δ) * (C₄ / δ) := by gcongr
      _ = (3 / 2 : ℝ) * C₄ := by field_simp [hδ.1.ne']
  have hu_norm_Tcap : ‖u T_cap‖ ≤ C₄ := by
    have h1 := (hcomp_u T_cap ⟨hT_cap_pos.le, le_rfl⟩).2.1
    rw [hdw_norm, hexp_Tcap] at h1
    calc ‖u T_cap‖ ≤ δ * (C₄ / δ) := h1
      _ = C₄ := by field_simp [hδ.1.ne']
  have hdiff_Tcap : ‖q T_cap - u T_cap‖ ≤ C₁ * C₄ ^ 2 * δ := by
    have hV_cont : ContinuousOn (fun s ↦ ‖q s - u s‖ ^ 2) (Icc 0 T_cap) :=
      (hloc_a.continuousOn.sub hloc_u.continuousOn).norm.pow 2
    have hV_d : ∀ s ∈ Ico 0 T_cap, HasDerivWithinAt (fun s ↦ ‖q s - u s‖ ^ 2)
        (2 * ⟪q s - u s, -trainingLossGrad H x y ℓ (q s) - (-trainingLossGrad H x y ℓ (u s))⟫_ℝ)
        (Ici s) s := fun s hs ↦
      ODE.hasDerivWithinAt_norm_sq ((hloc_a.hasDerivWithinAt_Ici hs).sub
        (hloc_u.hasDerivWithinAt_Ici hs))
    have hV_le : ∀ s ∈ Ico 0 T_cap,
        2 * ⟪q s - u s, -trainingLossGrad H x y ℓ (q s) - (-trainingLossGrad H x y ℓ (u s))⟫_ℝ ≤
          -(-8 * N wstar) * ‖q s - u s‖ ^ 2 := fun s hs ↦ by
      have hs_icc := Ico_subset_Icc_self hs
      have hqs_ne : q s ≠ 0 := gfSol_ne_zero hH hℓ x ha_ne hs.1 (hmax_a ▸ WithTop.coe_lt_top _)
      have hus_ne : u s ≠ 0 := gfSol_ne_zero hH hℓ x hdw_ne hs.1 (hmax_u ▸ WithTop.coe_lt_top _)
      have hqs_cone : (1 - γ₃) * ‖q s‖ ≤ ⟪q s, wstar⟫_ℝ := by
        have h1 := (hcomp_a s hs_icc).1
        rw [real_inner_comm, real_inner_smul_left] at h1
        have hqs_pos : 0 < ‖q s‖ := norm_pos_iff.mpr hqs_ne
        have h2 : 1 - γ₃ ≤ ‖q s‖⁻¹ * ⟪q s, wstar⟫_ℝ :=
          (sub_le_sub_left ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _))) 1).trans h1.le
        have h3 := mul_le_mul_of_nonneg_right h2 hqs_pos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hqs_pos.ne', one_mul] at h3
      have hus_cone : (1 - γ₃) * ‖u s‖ ≤ ⟪u s, wstar⟫_ℝ := by
        have h1 := (hcomp_u s hs_icc).1
        rw [real_inner_comm, real_inner_smul_left] at h1
        have hus_pos : 0 < ‖u s‖ := norm_pos_iff.mpr hus_ne
        have h2 : 1 - γ₃ ≤ ‖u s‖⁻¹ * ⟪u s, wstar⟫_ℝ :=
          (sub_le_sub_left ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _))) 1).trans h1.le
        have h3 := mul_le_mul_of_nonneg_right h2 hus_pos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hus_pos.ne', one_mul] at h3
      have hN_quad : ⟪∇ N (q s) - ∇ N (u s), q s - u s⟫_ℝ ≤ 3 * N wstar * ‖q s - u s‖ ^ 2 := by
        have h1 := hhess (q s) (u s) hqs_ne hus_ne hqs_cone hus_cone
        rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one] at h1
        linarith only [h1]
      have hexp_s : Real.exp (2 * s * N wstar) ≤ C₄ / δ := by
        rw [← hexp_Tcap]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le zero_le_two) hNpos.le)
      have hqs_le : ‖q s‖ ≤ (3 / 2 : ℝ) * C₄ := by
        calc ‖q s‖ ≤ ‖a‖ * Real.exp (2 * s * N wstar) := (hcomp_a s hs_icc).2.1
          _ ≤ ((3 / 2 : ℝ) * δ) * (C₄ / δ) :=
              mul_le_mul ha_high hexp_s (Real.exp_pos _).le (mul_nonneg (by norm_num) hδ.1.le)
          _ = (3 / 2 : ℝ) * C₄ := by field_simp [hδ.1.ne']
      have hus_le : ‖u s‖ ≤ (3 / 2 : ℝ) * C₄ := by
        calc ‖u s‖ ≤ ‖δ • wstar‖ * Real.exp (2 * s * N wstar) := (hcomp_u s hs_icc).2.1
          _ ≤ δ * (C₄ / δ) := by
              rw [hdw_norm]; exact mul_le_mul_of_nonneg_left hexp_s hδ.1.le
          _ = C₄ := by field_simp [hδ.1.ne']
          _ ≤ (3 / 2 : ℝ) * C₄ := by linarith only [hC₄_pos]
      have hmax_le : max ‖q s‖ ‖u s‖ ≤ (3 / 2 : ℝ) * C₄ := max_le hqs_le hus_le
      have hres_le : |⟪q s - u s, lossResidual H x y ℓ (q s) - lossResidual H x y ℓ (u s)⟫_ℝ| ≤
          N wstar * ‖q s - u s‖ ^ 2 := by
        calc |⟪q s - u s, lossResidual H x y ℓ (q s) - lossResidual H x y ℓ (u s)⟫_ℝ|
            ≤ ‖q s - u s‖ * ‖lossResidual H x y ℓ (q s) - lossResidual H x y ℓ (u s)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖q s - u s‖ * (ζ * (max ‖q s‖ ‖u s‖) ^ 2 * ‖q s - u s‖) :=
              mul_le_mul_of_nonneg_left (hζ_bd (q s) (u s)) (norm_nonneg _)
          _ = (ζ * (max ‖q s‖ ‖u s‖) ^ 2) * ‖q s - u s‖ ^ 2 := by ring
          _ ≤ (ζ * ((3 / 2 : ℝ) * C₄) ^ 2) * ‖q s - u s‖ ^ 2 := by gcongr
          _ ≤ N wstar * ‖q s - u s‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hC₄_ζ (sq_nonneg _)
      have hsplit : ⟪q s - u s,
            -trainingLossGrad H x y ℓ (q s) - (-trainingLossGrad H x y ℓ (u s))⟫_ℝ =
          ⟪∇ N (q s) - ∇ N (u s), q s - u s⟫_ℝ -
            ⟪q s - u s, lossResidual H x y ℓ (q s) - lossResidual H x y ℓ (u s)⟫_ℝ := by
        rw [neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (q s),
          neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (u s),
          show (∇ N (q s) - lossResidual H x y ℓ (q s)) - (∇ N (u s) - lossResidual H x y ℓ (u s)) =
            (∇ N (q s) - ∇ N (u s)) - (lossResidual H x y ℓ (q s) - lossResidual H x y ℓ (u s)) by
              abel,
          inner_sub_right, real_inner_comm (q s - u s) (∇ N (q s) - ∇ N (u s))]
      have hres_low := (abs_le.mp hres_le).1
      linarith only [hN_quad, hres_low, hsplit]
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
      ⟨hT_cap_pos.le, le_rfl⟩
    have h0 : q 0 - u 0 = a - δ • wstar := by dsimp [q, u]; rw [gfSol_zero, gfSol_zero]
    rw [h0, sub_zero] at hgron
    simp only [neg_mul, neg_neg] at hgron
    have hexp8 : Real.exp (8 * N wstar * T_cap) = (C₄ / δ) ^ 4 := by
      have hid : 8 * N wstar * T_cap = ((4 : ℕ) : ℝ) * (2 * T_cap * N wstar) := by norm_num; ring
      rw [hid, Real.exp_nat_mul, hexp_Tcap]
    rw [hexp8] at hgron
    have hsq_le : ‖q T_cap - u T_cap‖ ^ 2 ≤ (C₁ * C₄ ^ 2 * δ) ^ 2 := by
      calc ‖q T_cap - u T_cap‖ ^ 2 ≤ ‖a - δ • wstar‖ ^ 2 * (C₄ / δ) ^ 4 := hgron
        _ ≤ (C₁ * δ ^ 3) ^ 2 * (C₄ / δ) ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2)
              (pow_nonneg (div_nonneg hC₄_pos.le hδ.1.le) 4)
        _ = (C₁ * C₄ ^ 2 * δ) ^ 2 := by field_simp [hδ.1.ne']
    have hrhs_nn : 0 ≤ C₁ * C₄ ^ 2 * δ :=
      mul_nonneg (mul_nonneg hC₁.le (sq_nonneg C₄)) hδ.1.le
    by_contra hlt
    push Not at hlt
    nlinarith only [hsq_le, hrhs_nn, hlt, norm_nonneg (q T_cap - u T_cap)]
  let Tbase : ℝ := Real.log (1 / δ) / (2 * N wstar)
  have hTbase_eq : Tbase + t₀ = T_cap := by
    dsimp [Tbase, t₀, T_cap]
    rw [← add_div, ← Real.log_mul (div_pos one_pos hδ.1).ne' hC₄_pos.ne', one_div_mul_eq_div]
  have hTa : 0 ≤ Tbase + t₀ := hTbase_eq ▸ hT_cap_pos.le
  have hbdd_shift : ∀ s ∈ Icc t₀ T_pos, ‖q (Tbase + s)‖ ≤ R ∧ ‖u (Tbase + s)‖ ≤ R := fun s hs ↦ by
    have hτ : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1
    have hτ_le : s - t₀ ≤ T_pos - t₀ := sub_le_sub_right hs.2 t₀
    have heq_t : Tbase + s = T_cap + (s - t₀) := by linarith only [hTbase_eq]
    have ha_sh := (gfSol_shift hH hℓ x a hT_cap_pos.le hτ
      (hmax_a ▸ WithTop.coe_lt_top _)).2
    have hu_sh := (gfSol_shift hH hℓ x (δ • wstar) hT_cap_pos.le hτ
      (hmax_u ▸ WithTop.coe_lt_top _)).2
    have hexp_le : Real.exp (2 * μ * (s - t₀)) ≤ Real.exp (2 * μ * (T_pos - t₀)) :=
      Real.exp_le_exp.mpr (by gcongr)
    refine ⟨?_, ?_⟩
    · calc ‖q (Tbase + s)‖ = ‖gfSol H x y ℓ (q T_cap) (s - t₀)‖ := by
            rw [heq_t]; exact congrArg norm ha_sh
        _ ≤ ‖q T_cap‖ * Real.exp (2 * μ * (s - t₀)) := hnorm_gf (q T_cap) hτ
        _ ≤ ((3 / 2 : ℝ) * C₄) * Real.exp (2 * μ * (T_pos - t₀)) := by gcongr
        _ ≤ R := by dsimp [R]; linarith only
    · calc ‖u (Tbase + s)‖ = ‖gfSol H x y ℓ (u T_cap) (s - t₀)‖ := by
            rw [heq_t]; exact congrArg norm hu_sh
        _ ≤ ‖u T_cap‖ * Real.exp (2 * μ * (s - t₀)) := hnorm_gf (u T_cap) hτ
        _ ≤ C₄ * Real.exp (2 * μ * (T_pos - t₀)) := by gcongr
        _ ≤ (3 / 2 : ℝ) * C₄ * Real.exp (2 * μ * (T_pos - t₀)) := by
            gcongr; linarith only [hC₄_pos]
        _ ≤ R := by dsimp [R]; linarith only
  have ht_in : t ∈ Icc t₀ T_pos :=
    ⟨ht₀_le.trans (by linarith only [ht.1, le_max_left Ttilde (0 : ℝ)]),
      ht.2.trans (le_max_left _ _)⟩
  have hlip := hshift_lip a (δ • wstar) Tbase hTa (hmax_a ▸ WithTop.coe_lt_top _)
    (hmax_u ▸ WithTop.coe_lt_top _) hbdd_shift t ht_in
  rw [hTbase_eq] at hlip
  rw [add_comm t Tbase]
  calc ‖q (Tbase + t) - u (Tbase + t)‖ ≤ C_lip * ‖q T_cap - u T_cap‖ := hlip
    _ ≤ C_lip * (C₁ * C₄ ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left hdiff_Tcap (by linarith only [hC_lip])
    _ ≤ C * δ := by dsimp [C]; nlinarith only [hδ.1]

/-- **Lemma `init_dl3_2hm`** (`sample.tex` `\label{init_dl3_2hm}`): if `‖a_δ - δ • w_*‖ ≤ C₁ * δ^3`
for all `δ > 0`, then for any `Ttilde : ℝ`, `‖gfSol (a δ) (t + log(1/δ)/(2 N(w_*))) -
gfSol (δ • w_*) (t + log(1/δ)/(2 N(w_*)))‖ ≤ C * δ` for all sufficiently small `δ > 0` and all
`t ∈ [-Ttilde, Ttilde]`. -/
theorem init_dl3_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {C₁ : ℝ} (hC₁ : 0 < C₁) {a : ℝ → EuclideanSpace ℝ (Fin k)}
    (ha : ∀ δ > (0 : ℝ), ‖a δ - δ • wstar‖ ≤ C₁ * δ ^ 3) (Ttilde : ℝ) :
    ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
      ‖gfSol H x y ℓ (a δ) (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar)) -
          gfSol H x y ℓ (δ • wstar)
            (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar))‖ ≤
        C * δ := by
  obtain ⟨C, hC, δ₀, hδ₀, hunif⟩ := init_dl3_twoHomog_uniform hH hℓ x hkkt hNpos hC₁ Ttilde
  exact ⟨C, hC, δ₀, hδ₀, fun δ hδ t ht ↦ hunif δ hδ (a δ) (ha δ hδ.1) t ht⟩

/-- Convex-smoothness training loss upper bound relative to `0`:
`trainingLoss w ≤ trainingLoss 0 + C_loss * ‖w‖^(2 * L) - neuralCorrelation w`. -/
theorem trainingLoss_le_zero_add_sub_ncf
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ C_loss ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k),
      trainingLoss H x y ℓ w ≤
        trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * L) - neuralCorrelation H x y ℓ w := by
  obtain ⟨K_ℓ, hK_ℓ, hK_ℓ_lip⟩ := hℓ.smooth_lip
  have hH_ex : ∀ i : Fin n, ∃ μ ≥ (0 : ℝ), ∀ w, |H (x i) w| ≤ μ * ‖w‖ ^ L :=
    fun i ↦ hH.abs_le_mul_rpow (x i)
  choose μH hμH_nn hμH using hH_ex
  let C_loss : ℝ := K_ℓ * ∑ i : Fin n, μH i ^ 2
  have hC_nn : 0 ≤ C_loss := mul_nonneg hK_ℓ.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  refine ⟨C_loss, hC_nn, fun w ↦ ?_⟩
  have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
  have hterm : ∀ i : Fin n, ℓ (H (x i) w) (y i) ≤
      ℓ 0 (y i) + K_ℓ * μH i ^ 2 * ‖w‖ ^ (2 * L) -
        (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w := fun i ↦ by
    have hconv := hℓ.le_sub_deriv_mul i 0 (H (x i) w)
    have hlip := hK_ℓ_lip i (H (x i) w) 0
    rw [sub_zero] at hlip
    have hdiff_mul : (deriv (fun u ↦ ℓ u (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) *
        H (x i) w ≤ K_ℓ * (H (x i) w) ^ 2 := by
      calc (deriv (fun u ↦ ℓ u (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w
          ≤ |deriv (fun u ↦ ℓ u (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0| *
              |H (x i) w| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (K_ℓ * |H (x i) w|) * |H (x i) w| := mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = K_ℓ * (H (x i) w) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hsq_le : (H (x i) w) ^ 2 ≤ μH i ^ 2 * ‖w‖ ^ (2 * L) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hμH i w) 2
      rw [sq_abs, mul_pow] at h1
      have hpow : (‖w‖ ^ L) ^ 2 = ‖w‖ ^ (2 * L) := by
        rw [← Real.rpow_natCast (‖w‖ ^ L) 2, ← Real.rpow_mul (norm_nonneg w)]
        congr 1; push_cast; ring
      rwa [hpow] at h1
    have hK_le := mul_le_mul_of_nonneg_left hsq_le hK_ℓ.le
    linarith
  calc trainingLoss H x y ℓ w
      ≤ ∑ i : Fin n, (ℓ 0 (y i) + K_ℓ * μH i ^ 2 * ‖w‖ ^ (2 * L) -
          (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ i : Fin n, ℓ 0 (y i) + ∑ i : Fin n, K_ℓ * μH i ^ 2 * ‖w‖ ^ (2 * L) -
          ∑ i : Fin n, (-deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = trainingLoss H x y ℓ 0 + C_loss * ‖w‖ ^ (2 * L) - neuralCorrelation H x y ℓ w := by
        have h0 : ∀ i : Fin n, H (x i) 0 = 0 := fun i ↦ hH.zero_value (x i)
        simp only [trainingLoss_apply, h0, neuralCorrelation_apply, C_loss, Finset.sum_mul,
          Finset.mul_sum]

end TwoHomogPerturb

end Papers.arxiv_2502_15952
