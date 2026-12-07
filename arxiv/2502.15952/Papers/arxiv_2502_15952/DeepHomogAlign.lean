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

public import Papers.arxiv_2502_15952.DeepHomogStage2

/-!
# Near-Origin Alignment Lemma for Deep Homogeneous Neural Networks (`init_align_Lhm`)

Formalization of Lemma `\label{init_align_Lhm}` from Section 3.2 and Appendix C of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `init_align_deepHomog`: for `w₀ ∈ stableSet w_*` in a deep $L$-homogeneous network (`L > 2`)
  at a $\Delta$-second-order positive KKT point `w_*` (without boundedness below `hbdd`), gradient
  flow from `δ • w₀` exists up to and aligns with `w_*` at
  `T₁ / δ ^ (L - 2) + (T / δtilde δ ^ (L - 2)) * (1 - δtilde δ ^ η_exp)` with a constant `T ≥
  1 / (L(L-2)N(w_*))`, scale `b δ * δtilde δ ^ (Δ / (2 L^2 N(w_*) + Δ))` (`0 < b δ`,
  `b δ ^ (L - 2) ∈ [1 / (T L(L-2)N(w_*)), 1]`), and error
  `O(δtilde δ ^ ((L + 1) Δ / (2 L^2 N(w_*) + Δ)))`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{init_align_Lhm}` (lines 2052–2340): `init_align_deepHomog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogAlign

variable {d k n : ℕ}

/-- **Lemma `init_align_Lhm`** (`sample.tex` `\label{init_align_Lhm}`): if `L > 2`,
`w₀ ∈ stableSet H x y ℓ w_*`, and `w_*` is a $\Delta$-second-order positive KKT point of
`neuralCorrelation`, then there exist `T₁, a₁, A₁, A₂ > 0`, a constant `T ≥ 1 / (L(L-2)N(w_*))`,
`δ₀ > 0`, and functions `δtilde, b : ℝ → ℝ` such that for every `δ ∈ (0, δ₀)`,
`δtilde δ ∈ (A₂ δ - A₁ δ^(L+1), A₂ δ + A₁ δ^(L+1))`, `0 < b δ`,
`b δ ^ (L - 2) ∈ [1 / (T * L(L-2)N(w_*)), 1]`, `gfSol (δ • w₀)` exists up to
`T_align = T₁ / δ^(L-2) + (T / δtilde δ^(L-2)) * (1 - δtilde δ ^ η_exp)` (without `hbdd`),
and satisfies `‖gfSol (δ • w₀) T_align - (b δ * δtilde δ ^ (Δ / (2 L^2 N(w_*) + Δ))) • w_*‖ ≤
a₁ * δtilde δ ^ ((L + 1) * Δ / (2 L^2 N(w_*) + Δ))`. -/
theorem init_align_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ∃ T₁ > (0 : ℝ), ∃ a₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ),
      ∃ T : ℝ, ∃ δ₀ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
        ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          let Nstar := neuralCorrelation H x y ℓ wstar
          let T_align : ℝ := T₁ / δ ^ (L - 2) +
            (T / δtilde δ ^ (L - 2)) *
              (1 - δtilde δ ^ (2 * (L - 2) * L ^ 2 * Nstar / (2 * L ^ 2 * Nstar + Δ)))
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nstar)) 1 ∧
          (T_align : WithTop ℝ) < gfMaxTime H x y ℓ (δ • w₀) ∧
          ‖gfSol H x y ℓ (δ • w₀) T_align -
              (b δ * δtilde δ ^ (Δ / (2 * L ^ 2 * Nstar + Δ))) • wstar‖ ≤
            a₁ * δtilde δ ^ ((L + 1) * Δ / (2 * L ^ 2 * Nstar + Δ)) := by
  let N := neuralCorrelation H x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hΔ : 0 < Δ := hkkt.2.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  let N₀ : ℝ := ((2 * L + 1) / (2 * L + 2)) * N wstar
  have hN₀_pos : 0 < N₀ := by positivity
  let α₀ : ℝ := (L / 2) * N wstar
  have hα₀ : 0 < α₀ := by positivity
  let α_cone : ℝ := min (1 / 2 : ℝ) (((2 * L) / (2 * L - 1)) ^ (1 / (L - 2)) - 1)
  have h2L_gt1 : 1 < (2 * L) / (2 * L - 1) :=
    (one_lt_div (by linarith only [hL])).mpr (by linarith)
  have hα_pos : 0 < α_cone :=
    lt_min (by norm_num) (sub_pos.mpr (Real.one_lt_rpow h2L_gt1 (one_div_pos.mpr hLm2_pos)))
  have hα_pow : (1 + α_cone) ^ (L - 2) ≤ (2 * L) / (2 * L - 1) := by
    have h1 : 1 + α_cone ≤ ((2 * L) / (2 * L - 1)) ^ (1 / (L - 2)) := by
      have hle := min_le_right (1 / 2 : ℝ) (((2 * L) / (2 * L - 1)) ^ (1 / (L - 2)) - 1)
      dsimp [α_cone]; linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 hLm2_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow
  have hμ_lt : (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) <
      (L + 1) / (L - 2) := by
    have h2Lm1_pos : 0 < 2 * L - 1 := by linarith only [hL]
    have hnum_eq : L * (L - 1) * N wstar + α₀ = (L / 2) * (2 * L - 1) * N wstar := by
      dsimp [α₀]; ring
    have hnum_le : (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) ≤ L ^ 2 * N wstar := by
      rw [hnum_eq]
      calc (L / 2) * (2 * L - 1) * N wstar * (1 + α_cone) ^ (L - 2)
          ≤ (L / 2) * (2 * L - 1) * N wstar * ((2 * L) / (2 * L - 1)) :=
            mul_le_mul_of_nonneg_left hα_pow (by positivity)
        _ = L ^ 2 * N wstar := by
            have hmul : (2 * L - 1) * ((2 * L) / (2 * L - 1)) = 2 * L :=
              mul_div_cancel₀ _ h2Lm1_pos.ne'
            calc (L / 2) * (2 * L - 1) * N wstar * ((2 * L) / (2 * L - 1))
                = (L / 2) * ((2 * L - 1) * ((2 * L) / (2 * L - 1))) * N wstar := by ring
              _ = (L / 2) * (2 * L) * N wstar := by rw [hmul]
              _ = L ^ 2 * N wstar := by ring
    have hdiv_le : (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) ≤
        (2 * L ^ 2 + 2 * L) / ((L - 2) * (2 * L + 1)) := by
      have hrhs_eq : L ^ 2 * N wstar / (L * (L - 2) * N₀) =
          (2 * L ^ 2 + 2 * L) / ((L - 2) * (2 * L + 1)) := by
        dsimp [N₀]
        have hNne : N wstar ≠ 0 := hNpos.ne'
        field_simp [hL_pos.ne', hLm2_pos.ne', hNne, (by positivity : 2 * L + 1 ≠ 0)]
      calc (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀)
          ≤ L ^ 2 * N wstar / (L * (L - 2) * N₀) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (2 * L ^ 2 + 2 * L) / ((L - 2) * (2 * L + 1)) := hrhs_eq
    have hlt_frac : (2 * L ^ 2 + 2 * L) / ((L - 2) * (2 * L + 1)) < (L + 1) / (L - 2) := by
      rw [div_lt_div_iff₀ (by positivity) hLm2_pos]
      nlinarith only [hL]
    exact hdiv_le.trans_lt hlt_frac
  obtain ⟨γ₁, hγ₁, hcone1⟩ := ncf_local_kkt_cone_bounds hH x y ℓ hkkt hNpos
  obtain ⟨γ_rate, hγ_rate, hrate⟩ := ncf_rate_deepHomog hH hL x y ℓ hkkt hNpos
  obtain ⟨γ_hess, hγ_hess, hhess⟩ := ncf_hessian_cone_quad_le hH x y ℓ hkkt hNpos.le hα₀
  have hcontN : ContinuousAt N wstar :=
    (neuralCorrelation_differentiable hH x y ℓ wstar).continuousAt
  obtain ⟨r_N, hr_N, hN_nhds⟩ := Metric.continuousAt_iff.mp hcontN
    (N wstar / (2 * L + 2)) (by positivity)
  let γ : ℝ := min γ₁ (min γ_rate (min γ_hess (min (1 / 2 : ℝ) (r_N ^ 2 / 4))))
  have hγ_pos : 0 < γ :=
    lt_min hγ₁ (lt_min hγ_rate (lt_min hγ_hess (lt_min (by norm_num) (by positivity))))
  have hγ_half : γ ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hγ_rate_le : γ ≤ γ_rate := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_hess_le : γ ≤ γ_hess :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcone_align : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      (Δ / 2) * ‖u - wstar‖ ^ 2 ≤ ⟪wstar, ∇ N u⟫_ℝ - L * N u * ⟪wstar, u⟫_ℝ :=
    fun u hu hc ↦ (hcone1 u hu (hc.trans' (sub_le_sub_left (min_le_left _ _) 1))).2.1
  have hN_low : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      N₀ ≤ N u := fun u hu hc ↦ by
    have hsq : ‖u - wstar‖ ^ 2 < r_N ^ 2 := by
      have hid := one_sub_inner_unit_eq hu hwstar
      have hr : γ ≤ r_N ^ 2 / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
      have h2m : 2 - 2 * ⟪u, wstar⟫_ℝ ≤ 2 * γ := by linarith
      nlinarith only [hid, h2m, hr, sq_pos_of_pos hr_N]
    have hdist : dist u wstar < r_N := by
      rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hr_N.le hsq
    have h1 := (abs_lt.mp (by simpa only [Real.dist_eq] using hN_nhds hdist)).1
    dsimp [N₀]
    have heq : ((2 * L + 1) / (2 * L + 2)) * N wstar = N wstar - N wstar / (2 * L + 2) := by
      field_simp [(by positivity : 2 * L + 2 ≠ 0)]; ring
    linarith only [h1, heq]
  obtain ⟨β, hβ, hβ_bd⟩ := norm_lossResidual_le hH hℓ x
  let T_top : ℝ := 1 / (L * (L - 2) * N₀)
  obtain ⟨T₁, hT₁_pos, A₁, hA₁_pos, A₂, hA₂_pos, δbar, hδbar_pos, _, hA₂_eq, hT₁_align,
      hstage1⟩ := deepHomog_stage1_closeness hH hℓ x hwstar hw₀ hγ_pos
  let w₁_ref : EuclideanSpace ℝ (Fin k) := A₂⁻¹ • ncfSol H x y ℓ w₀ T₁
  have hw₁_ref_norm : ‖w₁_ref‖ = 1 := by
    dsimp [w₁_ref]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA₂_pos.le), ← hA₂_eq,
      inv_mul_cancel₀ hA₂_pos.ne']
  have hw₁_ref_cone : 1 - γ < ⟪wstar, w₁_ref⟫_ℝ := by
    have h1 : 1 - γ ^ 2 / 8 < ⟪wstar, w₁_ref⟫_ℝ := by
      dsimp [w₁_ref]; rwa [hA₂_eq]
    have h2 : γ ^ 2 / 8 < γ := by nlinarith only [hγ_pos, hγ_half]
    linarith only [h1, h2]
  let C₀ : ℝ := (2 * A₁ / A₂) * (2 / A₂) ^ L
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let C₁ : ℝ :=
    C₀ + 2 * ((C₀ +
        (β * (1 + α_cone) ^ (2 * L - 1) /
          ((L + 1) / (L - 2) -
            (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀))) *
        T_top) *
      T_top ^ ((L + 1) / (L - 2)) * (L * (L - 2) * N wstar) ^ ((L + 1) / (L - 2)) + 1)
  have hC₁_pos : 0 < C₁ := by
    have hden : 0 < (L + 1) / (L - 2) -
        (L * (L - 1) * N wstar + α₀) * (1 + α_cone) ^ (L - 2) / (L * (L - 2) * N₀) :=
      sub_pos.mpr hμ_lt
    positivity
  let q_exp : ℝ := L * Δ / (2 * L ^ 2 * N wstar + Δ)
  have hq_pos : 0 < q_exp := by positivity
  let dt_1 : ℝ := (α_cone / C₁) ^ q_exp⁻¹
  let dt_2 : ℝ := (γ / (8 * (β * (1 + α_cone) ^ (2 * L - 2) * T_top * ((L - 2) / L) + 1))) ^
    q_exp⁻¹
  let dt_max : ℝ := min (1 / 2 : ℝ) (min dt_1 dt_2)
  have hdt_max_pos : 0 < dt_max := by positivity
  have hdt_max_lt1 : dt_max < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hdt_small_cone : C₁ * dt_max ^ q_exp ≤ α_cone := by
    have h1 : dt_max ≤ dt_1 := (min_le_right _ _).trans (min_le_left _ _)
    have hpow := Real.rpow_le_rpow hdt_max_pos.le h1 hq_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one] at hpow
    calc C₁ * dt_max ^ q_exp ≤ C₁ * (α_cone / C₁) := mul_le_mul_of_nonneg_left hpow hC₁_pos.le
      _ = α_cone := mul_div_cancel₀ _ hC₁_pos.ne'
  have hdt_small_align :
      β * (1 + α_cone) ^ (2 * L - 2) * T_top * ((L - 2) / L) * dt_max ^ q_exp < γ / 4 := by
    let c_fac : ℝ := β * (1 + α_cone) ^ (2 * L - 2) * T_top * ((L - 2) / L)
    have hc_fac_nn : 0 ≤ c_fac := by positivity
    have h1 : dt_max ≤ dt_2 := (min_le_right _ _).trans (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hdt_max_pos.le h1 hq_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one] at hpow
    calc c_fac * dt_max ^ q_exp
        ≤ c_fac * (γ / (8 * (c_fac + 1))) := mul_le_mul_of_nonneg_left hpow hc_fac_nn
      _ = (c_fac / (c_fac + 1)) * (γ / 8) := by
          field_simp [(by positivity : c_fac + 1 ≠ 0)]
      _ ≤ 1 * (γ / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = γ / 8 := one_mul _
      _ < γ / 4 := by linarith only [hγ_pos]
  obtain ⟨T, hT_mem, hstage2_all⟩ :=
    deepHomog_stage2_alignment hH hL hℓ x hkkt hNpos
      hγ_pos hγ_half hγ_rate_le hγ_hess_le hα_pos hα₀ hN₀_pos hβ rfl hC₀_nn
      hμ_lt rfl hcone_align hN_low hrate hhess hβ_bd hdt_max_lt1
      hdt_small_cone hdt_small_align hw₁_ref_norm hw₁_ref_cone
  let δ_half : ℝ := (A₂ / (2 * A₁)) ^ L⁻¹
  let δ_align : ℝ := (γ ^ 2 * A₂ / (16 * A₁)) ^ L⁻¹
  let δ_dt : ℝ := dt_max / ((3 / 2 : ℝ) * A₂)
  let δ₀ : ℝ := min δbar (min δ_half (min δ_align δ_dt))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let a₁ : ℝ := C₁ + Real.sqrt (2 * γ_rate) + 1
  have ha₁_pos : 0 < a₁ := by positivity
  let δtilde_scaled : ℝ → ℝ := fun δ ↦ ‖gfSol H x y ℓ (δ • w₀) (T₁ / δ ^ (L - 2))‖
  let b_choice : ℝ → ℝ := fun δ ↦
    let a := gfSol H x y ℓ (δ • w₀) (T₁ / δ ^ (L - 2))
    let η_exp := 2 * (L - 2) * L ^ 2 * N wstar / (2 * L ^ 2 * N wstar + Δ)
    let Tbar := T * (1 - ‖a‖ ^ η_exp)
    let g := fun t : ℝ ↦ (T - t) ^ (1 / (L - 2)) • ncfSol H x y ℓ w₁_ref t
    ‖g Tbar‖ / T ^ (1 / (L - 2))
  refine ⟨T₁, hT₁_pos, a₁, ha₁_pos, A₁, hA₁_pos, A₂, hA₂_pos, T, δ₀, hδ₀_pos,
    δtilde_scaled, b_choice, hT_mem.1, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_bar : δ ∈ Ioo 0 δbar := ⟨hδ_pos, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hT₁_lt_gf, hstage1_bd⟩ := hstage1 δ hδ_bar
  let z₁ := ncfSol H x y ℓ w₀
  let a := gfSol H x y ℓ (δ • w₀) (T₁ / δ ^ (L - 2))
  have hdiff_a : ‖δ⁻¹ • a - z₁ T₁‖ < A₁ * δ ^ L := hstage1_bd
  have hdiff_mul : ‖a - δ • z₁ T₁‖ < A₁ * δ ^ (L + 1) := by
    have heq : a - δ • z₁ T₁ = δ • (δ⁻¹ • a - z₁ T₁) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    have hpow : δ * δ ^ L = δ ^ (L + 1) := by
      rw [Real.rpow_add hδ_pos, Real.rpow_one, mul_comm]
    rw [heq, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖δ⁻¹ • a - z₁ T₁‖ < δ * (A₁ * δ ^ L) := mul_lt_mul_of_pos_left hdiff_a hδ_pos
      _ = A₁ * (δ * δ ^ L) := by ring
      _ = A₁ * δ ^ (L + 1) := by rw [hpow]
  have hnorm_dz : ‖δ • z₁ T₁‖ = A₂ * δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, ← hA₂_eq, mul_comm]
  have habs_norm : |‖a‖ - A₂ * δ| < A₁ * δ ^ (L + 1) := by
    rw [← hnorm_dz]
    exact (abs_norm_sub_norm_le a (δ • z₁ T₁)).trans_lt hdiff_mul
  have hdt_mem : δtilde_scaled δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) := by
    have h1 := abs_lt.mp habs_norm
    exact ⟨by dsimp [δtilde_scaled, a]; linarith, by dsimp [δtilde_scaled, a]; linarith⟩
  have hA₁δL_half : A₁ * δ ^ L < A₂ / 2 := by
    have hlt : δ < δ_half := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpow := Real.rpow_lt_rpow hδ_pos.le hlt hL_pos
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
    calc A₁ * δ ^ L < A₁ * (A₂ / (2 * A₁)) := mul_lt_mul_of_pos_left hpow hA₁_pos
      _ = A₂ / 2 := by field_simp [hA₁_pos.ne']
  have hA₁δL1_lt : A₁ * δ ^ (L + 1) < (A₂ / 2) * δ := by
    have hpow : δ ^ (L + 1) = δ ^ L * δ := by rw [Real.rpow_add hδ_pos, Real.rpow_one]
    calc A₁ * δ ^ (L + 1) = (A₁ * δ ^ L) * δ := by rw [hpow]; ring
      _ < (A₂ / 2) * δ := mul_lt_mul_of_pos_right hA₁δL_half hδ_pos
  have hdt_low : (A₂ / 2) * δ < ‖a‖ := by
    change (A₂ / 2) * δ < δtilde_scaled δ; linarith only [hdt_mem.1, hA₁δL1_lt]
  have ha_pos : 0 < ‖a‖ := lt_trans (mul_pos (half_pos hA₂_pos) hδ_pos) hdt_low
  have hdt_high : ‖a‖ < (3 / 2 : ℝ) * A₂ * δ := by
    change δtilde_scaled δ < (3 / 2 : ℝ) * A₂ * δ; linarith only [hdt_mem.2, hA₁δL1_lt]
  have ha_le : ‖a‖ ≤ dt_max := by
    have hlt : δ < δ_dt :=
      hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 : (3 / 2 : ℝ) * A₂ * δ < (3 / 2 : ℝ) * A₂ * δ_dt :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : (3 / 2 : ℝ) * A₂ * δ_dt = dt_max := by
      dsimp [δ_dt]; field_simp [hA₂_pos.ne']
    linarith only [hdt_high, h1, h2]
  have hw₁_align : 1 - γ ^ 2 / 4 < ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ := by
    have hδ_align_L : A₁ * δ ^ L < γ ^ 2 * A₂ / 16 := by
      have hlt : δ < δ_align :=
        hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hpow := Real.rpow_lt_rpow hδ_pos.le hlt hL_pos
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
      calc A₁ * δ ^ L < A₁ * (γ ^ 2 * A₂ / (16 * A₁)) := mul_lt_mul_of_pos_left hpow hA₁_pos
        _ = γ ^ 2 * A₂ / 16 := by field_simp [hA₁_pos.ne']
    have hinner_dz : (1 - γ ^ 2 / 8) * A₂ < ⟪wstar, z₁ T₁⟫_ℝ := by
      have h1 := mul_lt_mul_of_pos_right hT₁_align hA₂_pos
      rw [← hA₂_eq] at h1
      rwa [real_inner_smul_right, mul_right_comm, inv_mul_cancel₀ hA₂_pos.ne', one_mul] at h1
    have herr_inner : |⟪wstar, δ⁻¹ • a - z₁ T₁⟫_ℝ| < A₁ * δ ^ L := by
      have h1 : |⟪wstar, δ⁻¹ • a - z₁ T₁⟫_ℝ| ≤ ‖δ⁻¹ • a - z₁ T₁‖ := by
        simpa only [hwstar, one_mul] using abs_real_inner_le_norm wstar (δ⁻¹ • a - z₁ T₁)
      exact h1.trans_lt hdiff_a
    have hinner_sa : (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ L < ⟪wstar, δ⁻¹ • a⟫_ℝ := by
      have hid : δ⁻¹ • a = z₁ T₁ + (δ⁻¹ • a - z₁ T₁) := by abel
      rw [hid, inner_add_right]
      linarith [(abs_lt.mp herr_inner).1]
    have hnorm_sa_le : ‖δ⁻¹ • a‖ ≤ A₂ + A₁ * δ ^ L := by
      have h1 : ‖δ⁻¹ • a‖ - A₂ < A₁ * δ ^ L := by
        rw [hA₂_eq]
        exact ((le_abs_self _).trans (abs_norm_sub_norm_le (δ⁻¹ • a) (z₁ T₁))).trans_lt hdiff_a
      linarith
    have hnorm_sa_pos : 0 < ‖δ⁻¹ • a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      exact mul_pos (inv_pos.mpr hδ_pos) ha_pos
    have hw₁_eq : ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ = ⟪wstar, δ⁻¹ • a⟫_ℝ / ‖δ⁻¹ • a‖ := by
      rw [real_inner_smul_right, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      field_simp [hδ_pos.ne', ha_pos.ne']
    have hden_lt : (1 - γ ^ 2 / 4) * (A₂ + A₁ * δ ^ L) < (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ L := by
      have hx2 : (2 - γ ^ 2 / 4) * (A₁ * δ ^ L) < (γ ^ 2 * A₂) / 8 := by
        have hpos_x : 0 ≤ A₁ * δ ^ L := by positivity
        have h1 : (2 - γ ^ 2 / 4) * (A₁ * δ ^ L) ≤ 2 * (A₁ * δ ^ L) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg γ]) hpos_x
        have h2 : 2 * (A₁ * δ ^ L) < (γ ^ 2 * A₂) / 8 := by linarith only [hδ_align_L]
        exact h1.trans_lt h2
      linarith only [hx2]
    have hnum_gt : (1 - γ ^ 2 / 4) * ‖δ⁻¹ • a‖ < ⟪wstar, δ⁻¹ • a⟫_ℝ := by
      have hnonneg : 0 ≤ 1 - γ ^ 2 / 4 := by nlinarith only [hγ_pos, hγ_half]
      calc (1 - γ ^ 2 / 4) * ‖δ⁻¹ • a‖ ≤ (1 - γ ^ 2 / 4) * (A₂ + A₁ * δ ^ L) :=
            mul_le_mul_of_nonneg_left hnorm_sa_le hnonneg
        _ < (1 - γ ^ 2 / 8) * A₂ - A₁ * δ ^ L := hden_lt
        _ < ⟪wstar, δ⁻¹ • a⟫_ℝ := hinner_sa
    rw [hw₁_eq]
    exact (lt_div_iff₀ hnorm_sa_pos).mpr hnum_gt
  have ha_w₁ : ‖‖a‖⁻¹ • a - w₁_ref‖ ≤ C₀ * ‖a‖ ^ L := by
    let u_a : EuclideanSpace ℝ (Fin k) := ‖a‖⁻¹ • a
    have hu_a_norm : ‖u_a‖ = 1 := by
      dsimp [u_a]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    have hv_eq : δ⁻¹ • a = ‖δ⁻¹ • a‖ • u_a := by
      dsimp [u_a]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), smul_smul, mul_assoc,
        mul_inv_cancel₀ ha_pos.ne', mul_one]
    have hcoef : A₂⁻¹ * ‖δ⁻¹ • a‖ + (A₂ - ‖δ⁻¹ • a‖) / A₂ = 1 := by
      field_simp [hA₂_pos.ne']; ring
    have hsplit : u_a - w₁_ref =
        A₂⁻¹ • (δ⁻¹ • a - z₁ T₁) + ((A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a := by
      calc u_a - w₁_ref
          = (1 : ℝ) • u_a - A₂⁻¹ • z₁ T₁ := by rw [one_smul]
        _ = (A₂⁻¹ * ‖δ⁻¹ • a‖ + (A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a - A₂⁻¹ • z₁ T₁ := by rw [← hcoef]
        _ = A₂⁻¹ • ((‖δ⁻¹ • a‖ • u_a) - z₁ T₁) + ((A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a := by
            rw [add_smul, smul_sub, mul_smul]; abel
        _ = A₂⁻¹ • (δ⁻¹ • a - z₁ T₁) + ((A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a := by rw [← hv_eq]
    have habs_v : |A₂ - ‖δ⁻¹ • a‖| ≤ ‖δ⁻¹ • a - z₁ T₁‖ := by
      rw [hA₂_eq, abs_sub_comm]
      exact abs_norm_sub_norm_le (δ⁻¹ • a) (z₁ T₁)
    have hnorm_two : ‖u_a - w₁_ref‖ ≤ (2 / A₂) * ‖δ⁻¹ • a - z₁ T₁‖ := by
      rw [hsplit]
      calc ‖A₂⁻¹ • (δ⁻¹ • a - z₁ T₁) + ((A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a‖
          ≤ ‖A₂⁻¹ • (δ⁻¹ • a - z₁ T₁)‖ + ‖((A₂ - ‖δ⁻¹ • a‖) / A₂) • u_a‖ := norm_add_le _ _
        _ = A₂⁻¹ * ‖δ⁻¹ • a - z₁ T₁‖ + |A₂ - ‖δ⁻¹ • a‖| / A₂ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA₂_pos.le),
              Real.norm_eq_abs, abs_div, abs_of_pos hA₂_pos, hu_a_norm, mul_one]
        _ ≤ A₂⁻¹ * ‖δ⁻¹ • a - z₁ T₁‖ + ‖δ⁻¹ • a - z₁ T₁‖ / A₂ :=
            add_le_add_right (div_le_div_of_nonneg_right habs_v hA₂_pos.le) _
        _ = (2 / A₂) * ‖δ⁻¹ • a - z₁ T₁‖ := by ring
    have hδ_le_a : δ ≤ (2 / A₂) * ‖a‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA₂_pos]
      linarith only [hdt_low]
    have hδ_pow_le : δ ^ L ≤ (2 / A₂) ^ L * ‖a‖ ^ L := by
      calc δ ^ L ≤ ((2 / A₂) * ‖a‖) ^ L := Real.rpow_le_rpow hδ_pos.le hδ_le_a hL_pos.le
        _ = (2 / A₂) ^ L * ‖a‖ ^ L := Real.mul_rpow (by positivity) (norm_nonneg a)
    calc ‖u_a - w₁_ref‖ ≤ (2 / A₂) * ‖δ⁻¹ • a - z₁ T₁‖ := hnorm_two
      _ ≤ (2 / A₂) * (A₁ * δ ^ L) := mul_le_mul_of_nonneg_left hdiff_a.le (by positivity)
      _ = (2 * A₁ / A₂) * δ ^ L := by ring
      _ ≤ (2 * A₁ / A₂) * ((2 / A₂) ^ L * ‖a‖ ^ L) :=
          mul_le_mul_of_nonneg_left hδ_pow_le (by positivity)
      _ = C₀ * ‖a‖ ^ L := by dsimp [C₀]; ring
  obtain ⟨hTbar_pos, _, hb_pos, hb_pow_mem, _, hTbar_lt_gf, hstage2⟩ :=
    hstage2_all ha_pos ha_le hw₁_align ha_w₁
  let dt := δtilde_scaled δ
  let η_exp := 2 * (L - 2) * L ^ 2 * N wstar / (2 * L ^ 2 * N wstar + Δ)
  let Tbar := T * (1 - dt ^ η_exp)
  have hdt_lt1 : dt < 1 := ha_le.trans_lt hdt_max_lt1
  have hdtLm2_pos : 0 < dt ^ (L - 2) := Real.rpow_pos_of_pos ha_pos _
  have hδLm2_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ_pos _
  let t₁ : ℝ := T₁ / δ ^ (L - 2)
  let t₂ : ℝ := Tbar / dt ^ (L - 2)
  have ht₁_nn : 0 ≤ t₁ := div_nonneg hT₁_pos.le hδLm2_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg hTbar_pos.le hdtLm2_pos.le
  have hv_gf := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hx₁ := gfSol_isLocalForwardODESol hH hℓ x (δ • w₀) ht₁_nn hT₁_lt_gf
  have hx₂ := gfSol_isLocalForwardODESol hH hℓ x a ht₂_nn hTbar_lt_gf
  have hglue := hx₁.glue hx₂
  obtain ⟨hglue_lt_gf, hglue_eq⟩ := maximalForwardSol_eqOn_of_isLocalForwardODESol hv_gf hglue
  have ht₁₂_mem : t₁ + t₂ ∈ Icc 0 (t₁ + t₂) := ⟨add_nonneg ht₁_nn ht₂_nn, le_rfl⟩
  have hshift_w : gfSol H x y ℓ (δ • w₀) (t₁ + t₂) = gfSol H x y ℓ a t₂ := by
    have h1 : maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • w₀) (t₁ + t₂) =
        ODE.glueForward t₁ (gfSol H x y ℓ (δ • w₀)) (gfSol H x y ℓ a) (t₁ + t₂) :=
      (hglue_eq ht₁₂_mem).symm
    have h2 : ODE.glueForward t₁ (gfSol H x y ℓ (δ • w₀)) (gfSol H x y ℓ a) (t₁ + t₂) =
        gfSol H x y ℓ a ((t₁ + t₂) - t₁) :=
      ODE.glueForward_eq_right (gfSol_zero H x y ℓ a) (by linarith only [ht₂_nn])
    have h3 : (t₁ + t₂) - t₁ = t₂ := by ring
    change maximalForwardSol (fun w ↦ -trainingLossGrad H x y ℓ w) (δ • w₀) (t₁ + t₂) = _
    rw [h1, h2, h3]
  have htime_eq : T₁ / δ ^ (L - 2) + (T / dt ^ (L - 2)) * (1 - dt ^ η_exp) = t₁ + t₂ := by
    dsimp [t₁, t₂, Tbar]; ring
  refine ⟨hdt_mem, ha_pos, hdt_lt1, hb_pos, hb_pow_mem, ?_, ?_⟩
  · change ((T₁ / δ ^ (L - 2) + (T / dt ^ (L - 2)) * (1 - dt ^ η_exp) : ℝ) : WithTop ℝ) <
      gfMaxTime H x y ℓ (δ • w₀)
    rwa [htime_eq]
  · change ‖gfSol H x y ℓ (δ • w₀)
          (T₁ / δ ^ (L - 2) + (T / dt ^ (L - 2)) * (1 - dt ^ η_exp)) -
        (b_choice δ * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖ ≤
      a₁ * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ))
    rw [htime_eq, hshift_w]
    calc ‖gfSol H x y ℓ a t₂ - (b_choice δ * dt ^ (Δ / (2 * L ^ 2 * N wstar + Δ))) • wstar‖
        ≤ (C₁ + Real.sqrt (2 * γ_rate)) * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
          hstage2
      _ ≤ a₁ * dt ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
          have hcoef : C₁ + Real.sqrt (2 * γ_rate) ≤ a₁ := by dsimp [a₁]; linarith
          exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ha_pos.le _)

end DeepHomogAlign

end Papers.arxiv_2502_15952
