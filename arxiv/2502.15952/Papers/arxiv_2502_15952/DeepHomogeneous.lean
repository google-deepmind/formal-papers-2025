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

public import Papers.arxiv_2502_15952.DeepHomogAlign

/-!
# Post-Escape Gradient Flow Dynamics for Deep Homogeneous Neural Networks (`L > 2`)

Formalization of Theorem `\label{main_thm_Lhm}`, Corollary `\label{cor_sq_loss_Lhm}`, and
Corollary `\label{cor_log_loss_Lhm}` from Section 3.2 and Appendix C of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `main_thm_deepHomog_with_init`, `main_thm_deepHomog`: uniform post-escape convergence of
  $\bm{\psi}(t + T_1 / \delta^{L-2} + ((1 / b_\delta^{L-2})/(L(L-2)\mathcal{N}(w_*)) - T)
  \widetilde{\delta}^{-(L-2)\Delta/(2L^2\mathcal{N}(w_*)+\Delta)} + T / \widetilde{\delta}^{L-2},
  \delta w_0)$ to `escapeLimitDeepHomog` on $[-\widetilde{T}, \widetilde{T}]$ at rate
  $O(\delta^{\Delta / (2 L^2 \mathcal{N}(w_*) + \Delta)})$.
* `cor_sq_loss_deepHomog`: bounded-trajectory convergence to finite stationary/saddle points.
* `cor_log_loss_deepHomog`: unbounded-trajectory directional alignment and vanishing gradient toward
  stationary directions at infinity (`\label{cor_log_loss_Lhm}`, omitting the unused
  `lim_{α → ∞} ∇ L(α p_*) = 0` assumption from the source statement).

## Source correspondence

* `sample.tex`:
  - Thm. `\label{main_thm_Lhm}`: `main_thm_deepHomog`.
  - Cor. `\label{cor_sq_loss_Lhm}`: `cor_sq_loss_deepHomog`.
  - Cor. `\label{cor_log_loss_Lhm}`: `cor_log_loss_deepHomog`.

## Formalization Notes

* Global forward existence and boundedness of `gfSol` and `escapeLimitDeepHomog` for `L > 2`
  require each loss term `p ↦ ℓ p (y i)` to be bounded below (`hbdd`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogMain

variable {d k n : ℕ}

/-- Helper deriving the post-escape convergence conclusion of **Theorem `main_thm_Lhm`** from any
fixed parameters satisfying the alignment guarantee of `init_align_deepHomog`. -/
theorem main_thm_deepHomog_with_init
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)}
    {T₁ a₁ A₁ A₂ T δ_al : ℝ} {δtilde b : ℝ → ℝ}
    (hT₁ : 0 < T₁) (ha₁ : 0 < a₁) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hT_ge : 1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T)
    (hδ_al : 0 < δ_al)
    (halign : ∀ δ ∈ Ioo (0 : ℝ) δ_al,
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
        a₁ * δtilde δ ^ ((L + 1) * Δ / (2 * L ^ 2 * Nstar + Δ))) :
    ∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) δ_al,
      ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
        let Nstar := neuralCorrelation H x y ℓ wstar
        ‖gfSol H x y ℓ (δ • w₀)
            (t + T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nstar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nstar + Δ)) +
              T / δtilde δ ^ (L - 2)) -
          escapeLimitDeepHomog H L x y ℓ wstar t‖ ≤
          Ctilde * δ ^ (Δ / (2 * L ^ 2 * Nstar + Δ)) := by
  intro Ttilde
  let N := neuralCorrelation H x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  let rstar : ℝ := L * (L - 2) * N wstar
  have hrstar_pos : 0 < rstar := by positivity
  have hT_pos : 0 < T := (one_div_pos.mpr hrstar_pos).trans_le hT_ge
  let κ₁ : ℝ := (1 / (T * L * (L - 2) * N wstar)) ^ (1 / (L - 2))
  have hκ₁ : 0 < κ₁ := Real.rpow_pos_of_pos (by positivity) _
  let q_exp : ℝ := Δ / (2 * L ^ 2 * N wstar + Δ)
  have hq_pos : 0 < q_exp := by positivity
  let a₂ : ℝ := a₁ / κ₁ ^ (L + 1)
  have ha₂_pos : 0 < a₂ := by positivity
  obtain ⟨C_dl, hC_dl, δ₀_dl, hδ₀_dl, hdl3⟩ :=
    init_dl3_deepHomog_uniform hH hL hℓ hbdd x hkkt hNpos ha₂_pos Ttilde
  obtain ⟨C_lim, hC_lim, δ₀_lim, hδ₀_lim, _, _, _, _, hlim_err, _⟩ :=
    lim_exists_deepHomog_on hH hL hℓ hbdd x hkkt hNpos Ttilde
  let δ_time : ℝ := (1 / (max Ttilde 0 * rstar + 1)) ^ (1 / (L - 2))
  let M_bar : ℝ := min δ₀_dl (min δ₀_lim δ_time)
  have hM_bar : 0 < M_bar := lt_min hδ₀_dl (lt_min hδ₀_lim (by positivity))
  let δ₀ : ℝ := min (δ_al / 2)
    (min ((A₂ / A₁) ^ L⁻¹) (min (1 / (2 * A₂)) (M_bar ^ q_exp⁻¹ / (2 * A₂))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < δ_al := (min_le_left _ _).trans_lt (half_lt_self hδ_al)
  let Ctilde : ℝ := (C_dl + C_lim) * (2 * A₂) ^ q_exp + 1
  have hCtilde_pos : 0 < Ctilde := by positivity
  refine ⟨Ctilde, hCtilde_pos, δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, fun δ hδ t ht ↦ ?_⟩
  have hδ_al_mem : δ ∈ Ioo 0 δ_al := ⟨hδ.1, hδ.2.trans hδ₀_lt⟩
  obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, _, hinit_bd⟩ := halign δ hδ_al_mem
  have hb_mem : b δ ∈ Icc κ₁ 1 := by
    have hlow := Real.rpow_le_rpow (by positivity) hbp_mem.1 (one_div_pos.mpr hLm2_pos).le
    rw [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hLm2_pos.ne', Real.rpow_one] at hlow
    have hup := Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le _) hbp_mem.2
      (one_div_pos.mpr hLm2_pos).le
    rw [Real.one_rpow, ← Real.rpow_mul hb_pos.le, mul_one_div_cancel hLm2_pos.ne',
      Real.rpow_one] at hup
    exact ⟨hlow, hup⟩
  have hdt_lt : δtilde δ < 2 * A₂ * δ := by
    have hlt_A : δ < (A₂ / A₁) ^ L⁻¹ :=
      hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpow := Real.rpow_lt_rpow hδ.1.le hlt_A hL_pos
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
    have h1 : A₁ * δ ^ L < A₂ := by
      calc A₁ * δ ^ L < A₁ * (A₂ / A₁) := mul_lt_mul_of_pos_left hpow hA₁
        _ = A₂ := mul_div_cancel₀ _ hA₁.ne'
    have hL1 : A₁ * δ ^ (L + 1) < A₂ * δ := by
      have hpow1 : δ ^ (L + 1) = δ ^ L * δ := by rw [Real.rpow_add hδ.1, Real.rpow_one]
      rw [hpow1]
      calc A₁ * (δ ^ L * δ) = (A₁ * δ ^ L) * δ := by ring
        _ < A₂ * δ := mul_lt_mul_of_pos_right h1 hδ.1
    linarith [hdt_mem.2]
  let dbar : ℝ := b δ * δtilde δ ^ q_exp
  have hdbar_pos : 0 < dbar := mul_pos hb_pos (Real.rpow_pos_of_pos hdt_pos q_exp)
  have hdbar_lt_M : dbar < M_bar := by
    have hlt_M : δ < M_bar ^ q_exp⁻¹ / (2 * A₂) :=
      hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hdt_lt_M : δtilde δ < M_bar ^ q_exp⁻¹ := by
      have h1 : 2 * A₂ * δ < 2 * A₂ * (M_bar ^ q_exp⁻¹ / (2 * A₂)) :=
        mul_lt_mul_of_pos_left hlt_M (by positivity)
      have h2 : 2 * A₂ * (M_bar ^ q_exp⁻¹ / (2 * A₂)) = M_bar ^ q_exp⁻¹ := by
        field_simp [hA₂.ne']
      linarith
    have hpow := Real.rpow_lt_rpow hdt_pos.le hdt_lt_M hq_pos
    rw [← Real.rpow_mul hM_bar.le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one] at hpow
    calc b δ * δtilde δ ^ q_exp ≤ 1 * δtilde δ ^ q_exp :=
          mul_le_mul_of_nonneg_right hb_mem.2 (Real.rpow_nonneg hdt_pos.le q_exp)
      _ = δtilde δ ^ q_exp := one_mul _
      _ < M_bar := hpow
  have hdbar_dl : dbar ∈ Ioo 0 δ₀_dl := ⟨hdbar_pos, hdbar_lt_M.trans_le (min_le_left _ _)⟩
  have hdbar_lim : dbar ∈ Ioo 0 δ₀_lim :=
    ⟨hdbar_pos, hdbar_lt_M.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  let η_exp : ℝ := 2 * (L - 2) * L ^ 2 * N wstar / (2 * L ^ 2 * N wstar + Δ)
  let T_init : ℝ := T₁ / δ ^ (L - 2) + (T / δtilde δ ^ (L - 2)) * (1 - δtilde δ ^ η_exp)
  let a_init := gfSol H x y ℓ (δ • w₀) T_init
  have ha_init_bd : ‖a_init - dbar • wstar‖ ≤ a₂ * dbar ^ (L + 1) := by
    have hpow_d : dbar ^ (L + 1) =
        b δ ^ (L + 1) * δtilde δ ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      dsimp [dbar, q_exp]
      rw [Real.mul_rpow hb_pos.le (Real.rpow_nonneg hdt_pos.le _), ← Real.rpow_mul hdt_pos.le]
      congr 2; ring
    have ha₁_le : a₁ ≤ a₂ * b δ ^ (L + 1) := by
      dsimp [a₂]
      have hpow := Real.rpow_le_rpow hκ₁.le hb_mem.1 (by positivity : 0 ≤ L + 1)
      calc a₁ = (a₁ / κ₁ ^ (L + 1)) * κ₁ ^ (L + 1) := by
            field_simp [(Real.rpow_pos_of_pos hκ₁ (L + 1)).ne']
        _ ≤ (a₁ / κ₁ ^ (L + 1)) * b δ ^ (L + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ‖a_init - dbar • wstar‖
        ≤ a₁ * δtilde δ ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) := hinit_bd
      _ ≤ (a₂ * b δ ^ (L + 1)) * δtilde δ ^ ((L + 1) * Δ / (2 * L ^ 2 * N wstar + Δ)) :=
          mul_le_mul_of_nonneg_right ha₁_le (Real.rpow_nonneg hdt_pos.le _)
      _ = a₂ * dbar ^ (L + 1) := by rw [hpow_d]; ring
  have hdl := hdl3 dbar hdbar_dl a_init ha_init_bd t ht
  have hlim := hlim_err dbar hdbar_lim t ht
  have hT_init_nn : 0 ≤ T_init := by
    have hη_pos : 0 < η_exp := by positivity
    have hdtη_le : δtilde δ ^ η_exp ≤ 1 := Real.rpow_le_one hdt_pos.le hdt_lt1.le hη_pos.le
    have hδLm2_nn : 0 ≤ δ ^ (L - 2) := Real.rpow_nonneg hδ.1.le _
    have hdtLm2_nn : 0 ≤ δtilde δ ^ (L - 2) := Real.rpow_nonneg hdt_pos.le _
    have hterm1 : 0 ≤ T₁ / δ ^ (L - 2) := div_nonneg hT₁.le hδLm2_nn
    have hterm2 : 0 ≤ (T / δtilde δ ^ (L - 2)) * (1 - δtilde δ ^ η_exp) :=
      mul_nonneg (div_nonneg hT_pos.le hdtLm2_nn) (sub_nonneg.mpr hdtη_le)
    exact add_nonneg hterm1 hterm2
  have hT_rem_nn : 0 ≤ t + (1 / dbar ^ (L - 2)) / rstar := by
    have hlt_time : dbar < δ_time :=
      hdbar_lt_M.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpow := Real.rpow_lt_rpow hdbar_pos.le hlt_time hLm2_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at hpow
    have hinv : max Ttilde 0 * rstar + 1 < 1 / dbar ^ (L - 2) := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hdbar_pos _)]
      rw [lt_div_iff₀ (by positivity)] at hpow
      linarith
    have h1 : max Ttilde 0 < (1 / dbar ^ (L - 2)) / rstar := by
      rw [lt_div_iff₀ hrstar_pos]; linarith
    linarith [ht.1, le_max_left Ttilde (0 : ℝ)]
  have htime_eq : T_init + (t + (1 / dbar ^ (L - 2)) / rstar) =
      t + T₁ / δ ^ (L - 2) +
        ((1 / b δ ^ (L - 2)) / rstar - T) *
          δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) +
        T / δtilde δ ^ (L - 2) := by
    have hdbar_pow : dbar ^ (L - 2) =
        b δ ^ (L - 2) * δtilde δ ^ ((L - 2) * Δ / (2 * L ^ 2 * N wstar + Δ)) := by
      dsimp [dbar, q_exp]
      rw [Real.mul_rpow hb_pos.le (Real.rpow_nonneg hdt_pos.le _), ← Real.rpow_mul hdt_pos.le]
      congr 2; ring
    have hinv_dbar : 1 / dbar ^ (L - 2) =
        (1 / b δ ^ (L - 2)) * δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) := by
      rw [hdbar_pow]
      calc 1 / (b δ ^ (L - 2) * δtilde δ ^ ((L - 2) * Δ / (2 * L ^ 2 * N wstar + Δ)))
          = (1 / b δ ^ (L - 2)) *
              (δtilde δ ^ ((L - 2) * Δ / (2 * L ^ 2 * N wstar + Δ)))⁻¹ := by
            rw [div_eq_mul_inv, one_mul, mul_inv, one_div]
        _ = (1 / b δ ^ (L - 2)) * δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) := by
            rw [← Real.rpow_neg hdt_pos.le]; congr 2; ring
    have hdt_comb : δtilde δ ^ (-(L - 2)) * δtilde δ ^ η_exp =
        δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) := by
      rw [← Real.rpow_add hdt_pos]
      congr 1
      have hden : 2 * L ^ 2 * N wstar + Δ ≠ 0 := by positivity
      dsimp only [η_exp, N] at hden ⊢; field_simp [hden]; ring
    have hdiv_dt : (T / δtilde δ ^ (L - 2)) * (1 - δtilde δ ^ η_exp) =
        T / δtilde δ ^ (L - 2) -
          T * δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) := by
      calc (T / δtilde δ ^ (L - 2)) * (1 - δtilde δ ^ η_exp)
          = (T * δtilde δ ^ (-(L - 2))) * (1 - δtilde δ ^ η_exp) := by
            rw [div_eq_mul_inv, Real.rpow_neg hdt_pos.le]
        _ = T * δtilde δ ^ (-(L - 2)) -
              T * (δtilde δ ^ (-(L - 2)) * δtilde δ ^ η_exp) := by ring
        _ = T / δtilde δ ^ (L - 2) -
              T * δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) := by
            rw [hdt_comb, Real.rpow_neg hdt_pos.le, ← div_eq_mul_inv]
    dsimp [T_init]
    rw [hdiv_dt, hinv_dbar, div_mul_eq_mul_div, mul_div_right_comm]
    ring
  have hmax0 : gfMaxTime H x y ℓ (δ • w₀) = ⊤ :=
    gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ • w₀)
  have hsh := (gfSol_shift hH hℓ x (δ • w₀) hT_init_nn hT_rem_nn
    (hmax0 ▸ WithTop.coe_lt_top _)).2
  rw [htime_eq] at hsh
  have hdbar_le_delta : dbar ≤ (2 * A₂) ^ q_exp * δ ^ q_exp := by
    have hpow_le : δtilde δ ^ q_exp ≤ (2 * A₂ * δ) ^ q_exp :=
      Real.rpow_le_rpow hdt_pos.le hdt_lt.le hq_pos.le
    calc b δ * δtilde δ ^ q_exp ≤ 1 * (2 * A₂ * δ) ^ q_exp :=
          mul_le_mul hb_mem.2 hpow_le (Real.rpow_nonneg hdt_pos.le q_exp) zero_le_one
      _ = (2 * A₂) ^ q_exp * δ ^ q_exp := by
          rw [one_mul, Real.mul_rpow (by positivity) hδ.1.le]
  rw [norm_sub_rev (escapeLimitDeepHomog H L x y ℓ wstar t)] at hlim
  calc ‖gfSol H x y ℓ (δ • w₀)
          (t + T₁ / δ ^ (L - 2) +
            ((1 / b δ ^ (L - 2)) / rstar - T) *
              δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) +
            T / δtilde δ ^ (L - 2)) -
          escapeLimitDeepHomog H L x y ℓ wstar t‖
      = ‖gfSol H x y ℓ a_init (t + (1 / dbar ^ (L - 2)) / rstar) -
          escapeLimitDeepHomog H L x y ℓ wstar t‖ := by rw [← hsh]
    _ ≤ ‖gfSol H x y ℓ a_init (t + (1 / dbar ^ (L - 2)) / rstar) -
            gfSol H x y ℓ (dbar • wstar) (t + (1 / dbar ^ (L - 2)) / rstar)‖ +
          ‖gfSol H x y ℓ (dbar • wstar) (t + (1 / dbar ^ (L - 2)) / rstar) -
            escapeLimitDeepHomog H L x y ℓ wstar t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_dl * dbar + C_lim * dbar := add_le_add hdl hlim
    _ = (C_dl + C_lim) * dbar := by ring
    _ ≤ (C_dl + C_lim) * ((2 * A₂) ^ q_exp * δ ^ q_exp) :=
        mul_le_mul_of_nonneg_left hdbar_le_delta (by positivity)
    _ ≤ Ctilde * δ ^ q_exp := by
        dsimp [Ctilde]
        nlinarith [Real.rpow_nonneg hδ.1.le q_exp]

/-- **Theorem `main_thm_Lhm`** (`sample.tex` `\label{main_thm_Lhm}`): for a deep $L$-homogeneous
network (`L > 2`) initialized in `w₀ ∈ stableSet H x y ℓ w_*` at a $\Delta$-second-order positive
KKT point `w_*` with training loss bounded below (`hbdd`), for every finite horizon
`[-Ttilde, Ttilde]`, `gfSol (δ • w₀)` remains within `Ctilde * δ ^ (Δ / (2 L^2 N(w_*) + Δ))`
of `escapeLimitDeepHomog` on `[-Ttilde, Ttilde]` after the Stage-1+Stage-2 escape offset with
constant `T ≥ 1 / (L(L-2)N(w_*))`; moreover `escapeLimitDeepHomog` exists globally, is a global
gradient-flow ODE solution agreeing with `gfSol (p 0)` on `[0, ∞)`, and drops the training loss
below `trainingLoss 0 - η`. -/
theorem main_thm_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ η > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
        (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
          gfSol H x y ℓ (δ • wstar)
            (t + (1 / δ ^ (L - 2)) / (L * (L - 2) * neuralCorrelation H x y ℓ wstar)))
          (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitDeepHomog H L x y ℓ wstar t))) ∧
        ODE.IsGlobalODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ
          (escapeLimitDeepHomog H L x y ℓ wstar 0) (escapeLimitDeepHomog H L x y ℓ wstar) ∧
        (∀ t : ℝ, 0 ≤ t →
          escapeLimitDeepHomog H L x y ℓ wstar t =
            gfSol H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) t) ∧
        (∀ t : ℝ, escapeLimitDeepHomog H L x y ℓ wstar t ≠ 0) ∧
        trainingLoss H x y ℓ (escapeLimitDeepHomog H L x y ℓ wstar 0) ≤
          trainingLoss H x y ℓ 0 - η ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          let Nstar := neuralCorrelation H x y ℓ wstar
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nstar)) 1 ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖gfSol H x y ℓ (δ • w₀)
                (t + T₁ / δ ^ (L - 2) +
                  ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nstar) - T) *
                    δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nstar + Δ)) +
                  T / δtilde δ ^ (L - 2)) -
              escapeLimitDeepHomog H L x y ℓ wstar t‖ ≤
              Ctilde * δ ^ (Δ / (2 * L ^ 2 * Nstar + Δ))) := by
  obtain ⟨T₁, hT₁, a₁, ha₁, A₁, hA₁, A₂, hA₂, T, δ_al, hδ_al,
    δtilde, b, hT_ge, halign⟩ :=
    init_align_deepHomog hH hL hℓ x hkkt hNpos hw₀
  obtain ⟨_, _, _, _, _, _, _, htend, _, _⟩ :=
    lim_exists_deepHomog_on hH hL hℓ hbdd x hkkt hNpos 0
  have hglob := escapeLimitDeepHomog_isGlobalODESol hH hL hℓ hbdd x hkkt hNpos
  obtain ⟨η, hη, hp_ne, hloss⟩ :=
    escapeLimitDeepHomog_ne_zero_and_loss_le hH hL hℓ hbdd x hkkt hNpos
  have hmain := main_thm_deepHomog_with_init hH hL hℓ hbdd x hkkt hNpos hT₁ ha₁ hA₁ hA₂
    hT_ge hδ_al halign
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, η, hη, δtilde, b, hT_ge,
    htend, hglob, fun _ ht ↦ escapeLimitDeepHomog_eq_gfSol hH hL hℓ hbdd x hkkt hNpos ht,
    hp_ne, hloss 0 le_rfl, fun Ttilde ↦ ?_⟩
  obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
  refine ⟨Ctilde, hCtilde, δ₀, hδ₀.1, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, _, _⟩ :=
    halign δ ⟨hδ.1, hδ.2.trans hδ₀.2⟩
  exact ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, hbd δ hδ⟩

/-- **Corollary `cor_sq_loss_Lhm`** (`sample.tex` `\label{cor_sq_loss_Lhm}`): if
`escapeLimitDeepHomog` stays bounded on `[0, ∞)` and converges to a stationary point `p_*`, then
for every `ε > 0` there is a fixed post-escape offset `T_ε > 0` such that for all sufficiently
small `δ > 0`, `gfSol (δ • w₀)` visits the `ε`-ball of `p_*` with gradient norm `≤ ε`. -/
theorem cor_sq_loss_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar)
    {pstar : EuclideanSpace ℝ (Fin k)} {B : ℝ}
    (hp_bdd : ∀ t : ℝ, 0 ≤ t → ‖escapeLimitDeepHomog H L x y ℓ wstar t‖ ≤ B)
    (hp_lim : Tendsto (escapeLimitDeepHomog H L x y ℓ wstar) atTop (𝓝 pstar))
    (hp_stat : trainingLossGrad H x y ℓ pstar = 0) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ δtilde b : ℝ → ℝ,
        1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
        ∀ ε > (0 : ℝ), ∃ T_ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) δ₀,
            let Nstar := neuralCorrelation H x y ℓ wstar
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
            0 < δtilde δ ∧ δtilde δ < 1 ∧
            0 < b δ ∧
            b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nstar)) 1 ∧
            let T_δ := T_ε + T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nstar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nstar + Δ)) +
              T / δtilde δ ^ (L - 2)
            ‖gfSol H x y ℓ (δ • w₀) T_δ - pstar‖ ≤ ε ∧
            ‖trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • w₀) T_δ)‖ ≤ ε := by
  let N := neuralCorrelation H x y ℓ
  let p := escapeLimitDeepHomog H L x y ℓ wstar
  have hΔ : 0 < Δ := hkkt.2.1
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, _, _, δtilde, b, hT_ge,
    _, _, _, _, _, hmain⟩ := main_thm_deepHomog hH hL hℓ hbdd x hkkt hNpos hw₀
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, δtilde, b, hT_ge, fun ε hε ↦ ?_⟩
  let R : ℝ := B + ‖pstar‖ + ε + 1
  obtain ⟨K_L, hK_L⟩ := (trainingLossGrad_locallyLipschitz hH hℓ x).locallyLipschitzOn
    (s := closedBall 0 R) |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  have hgrad_lim : Tendsto (fun t ↦ trainingLossGrad H x y ℓ (p t)) atTop (𝓝 0) := by
    have hc := (trainingLossGrad_locallyLipschitz hH hℓ x).continuous.continuousAt.tendsto
      (x := pstar)
    rw [hp_stat] at hc
    exact hc.comp hp_lim
  have hev1 : ∀ᶠ t : ℝ in atTop, ‖p t - pstar‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.mp hp_lim (ε / 2) (half_pos hε)).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ t : ℝ in atTop, ‖trainingLossGrad H x y ℓ (p t)‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.mp hgrad_lim (ε / 2) (half_pos hε)).mono fun _ h ↦ by
      simpa only [dist_zero_right] using h.le
  have hev : ∀ᶠ t : ℝ in atTop,
      (0 : ℝ) < t ∧ ‖p t - pstar‖ ≤ ε / 2 ∧ ‖trainingLossGrad H x y ℓ (p t)‖ ≤ ε / 2 :=
    (eventually_gt_atTop (0 : ℝ)).and (hev1.and hev2)
  obtain ⟨T_ε, hTε_pos, hp_dist, hgrad_p⟩ := hev.exists
  obtain ⟨Ctilde, hCtilde, δ₁, hδ₁, hbd⟩ := hmain T_ε
  let q_exp : ℝ := Δ / (2 * L ^ 2 * N wstar + Δ)
  have hq_pos : 0 < q_exp := by positivity
  let target : ℝ := min (ε / 2) (ε / (2 * ((K_L : ℝ) + 1)))
  have htarget_pos : 0 < target := lt_min (half_pos hε) (div_pos hε (by positivity))
  let δ₀ : ℝ := min δ₁ ((target / Ctilde) ^ q_exp⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (Real.rpow_pos_of_pos (div_pos htarget_pos hCtilde) _)
  refine ⟨T_ε, hTε_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, hdiff_all⟩ :=
    hbd δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hdiff := hdiff_all T_ε ⟨by linarith, le_rfl⟩
  have hpow_le : Ctilde * δ ^ q_exp ≤ target := by
    have hlt : δ < (target / Ctilde) ^ q_exp⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hδ.1.le hlt.le hq_pos.le
    rw [← Real.rpow_mul (div_pos htarget_pos hCtilde).le, inv_mul_cancel₀ hq_pos.ne',
      Real.rpow_one] at hpow
    calc Ctilde * δ ^ q_exp ≤ Ctilde * (target / Ctilde) :=
          mul_le_mul_of_nonneg_left hpow hCtilde.le
      _ = target := mul_div_cancel₀ _ hCtilde.ne'
  let T_δ := T_ε + T₁ / δ ^ (L - 2) +
    ((1 / b δ ^ (L - 2)) / (L * (L - 2) * N wstar) - T) *
      δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) +
    T / δtilde δ ^ (L - 2)
  let w := gfSol H x y ℓ (δ • w₀) T_δ
  have herr_le : ‖w - p T_ε‖ ≤ target := hdiff.trans hpow_le
  have hpt_mem : p T_ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
    rw [mem_closedBall_zero_iff]
    have hpos_nn : 0 ≤ ‖pstar‖ + ε + 1 := by positivity
    dsimp [R]; linarith only [hp_bdd T_ε hTε_pos.le, hpos_nn]
  have hw_mem : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
    rw [mem_closedBall_zero_iff]
    have h1 := herr_le.trans (min_le_left _ _)
    have h2 : ‖w‖ ≤ ‖w - p T_ε‖ + ‖p T_ε‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - p T_ε) (p T_ε)
    have hpos_nn : 0 ≤ ‖pstar‖ + 1 := by positivity
    dsimp [R]; linarith only [h1, h2, hp_bdd T_ε hTε_pos.le, hpos_nn, hε]
  have hgrad_diff : ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ ≤ ε / 2 := by
    have h1 : ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ ≤
        (K_L : ℝ) * ‖w - p T_ε‖ := by
      simpa only [dist_eq_norm] using hK_L.dist_le_mul w hw_mem (p T_ε) hpt_mem
    have h2 := herr_le.trans (min_le_right _ _)
    have hK_nn : 0 ≤ (K_L : ℝ) := K_L.coe_nonneg
    calc ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖
        ≤ (K_L : ℝ) * (ε / (2 * ((K_L : ℝ) + 1))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)
      _ = ((K_L : ℝ) / ((K_L : ℝ) + 1)) * (ε / 2) := by
          field_simp [(by positivity : (K_L : ℝ) + 1 ≠ 0)]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
      _ = ε / 2 := one_mul _
  refine ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, ?_, ?_⟩
  · calc ‖w - pstar‖
        ≤ ‖w - p T_ε‖ + ‖p T_ε - pstar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (herr_le.trans (min_le_left _ _)) hp_dist
      _ = ε := add_halves ε
  · calc ‖trainingLossGrad H x y ℓ w‖
        = ‖(trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)) +
            trainingLossGrad H x y ℓ (p T_ε)‖ := by rw [sub_add_cancel]
      _ ≤ ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ +
            ‖trainingLossGrad H x y ℓ (p T_ε)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hgrad_diff hgrad_p
      _ = ε := add_halves ε

/-- **Corollary `cor_log_loss_Lhm`** (`sample.tex` `\label{cor_log_loss_Lhm}`): if
`escapeLimitDeepHomog` diverges in norm while converging in direction to `p_*` with vanishing
gradient, then for any `ε > 0` there is a fixed offset `T_ε > 0` such that for all sufficiently
small `δ > 0`, `gfSol (δ • w₀)` reaches norm `≥ 1 / (2 ε)`, alignment `≥ 1 - ε`, and gradient
norm `≤ ε`. -/
theorem cor_log_loss_deepHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun p ↦ ℓ p (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar)
    {pstar : EuclideanSpace ℝ (Fin k)}
    (hp_dir : Tendsto (fun t ↦ ‖escapeLimitDeepHomog H L x y ℓ wstar t‖⁻¹ •
      escapeLimitDeepHomog H L x y ℓ wstar t) atTop (𝓝 pstar))
    (hp_inf : Tendsto (fun t ↦ ‖escapeLimitDeepHomog H L x y ℓ wstar t‖) atTop atTop)
    (hp_grad : Tendsto (fun t ↦ trainingLossGrad H x y ℓ
      (escapeLimitDeepHomog H L x y ℓ wstar t)) atTop (𝓝 0)) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ δtilde b : ℝ → ℝ,
        1 / (L * (L - 2) * neuralCorrelation H x y ℓ wstar) ≤ T ∧
        ∀ ε > (0 : ℝ), ∃ T_ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
          ∀ δ ∈ Ioo (0 : ℝ) δ₀,
            let Nstar := neuralCorrelation H x y ℓ wstar
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
            0 < δtilde δ ∧ δtilde δ < 1 ∧
            0 < b δ ∧
            b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nstar)) 1 ∧
            let T_δ := T_ε + T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nstar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nstar + Δ)) +
              T / δtilde δ ^ (L - 2)
            1 / (2 * ε) ≤ ‖gfSol H x y ℓ (δ • w₀) T_δ‖ ∧
            1 - ε ≤ ⟪gfSol H x y ℓ (δ • w₀) T_δ, pstar⟫_ℝ /
              ‖gfSol H x y ℓ (δ • w₀) T_δ‖ ∧
            ‖trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • w₀) T_δ)‖ ≤ ε := by
  let N := neuralCorrelation H x y ℓ
  let p := escapeLimitDeepHomog H L x y ℓ wstar
  have hΔ : 0 < Δ := hkkt.2.1
  have hpstar_norm : ‖pstar‖ = 1 := by
    have hnorm_lim : Tendsto (fun t ↦ ‖‖p t‖⁻¹ • p t‖) atTop (𝓝 ‖pstar‖) :=
      continuous_norm.continuousAt.tendsto.comp hp_dir
    have hev : ∀ᶠ t : ℝ in atTop, ‖‖p t‖⁻¹ • p t‖ = 1 := by
      filter_upwards [hp_inf.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne']
    exact tendsto_nhds_unique hnorm_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hinner_lim : Tendsto (fun t ↦ ⟪p t, pstar⟫_ℝ / ‖p t‖) atTop (𝓝 1) := by
    have hc : Tendsto (fun u : EuclideanSpace ℝ (Fin k) ↦ ⟪u, pstar⟫_ℝ) (𝓝 pstar) (𝓝 1) := by
      have h1 : ⟪pstar, pstar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hpstar_norm, one_pow]
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦ ⟪u, pstar⟫_ℝ) :=
        continuous_id.inner continuous_const
      simpa only [h1] using hcont.continuousAt.tendsto (x := pstar)
    refine (hc.comp hp_dir).congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [real_inner_smul_left, inv_mul_eq_div]
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, _, _, δtilde, b, hT_ge,
    _, _, _, _, _, hmain⟩ := main_thm_deepHomog hH hL hℓ hbdd x hkkt hNpos hw₀
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, δtilde, b, hT_ge, fun ε hε ↦ ?_⟩
  let η : ℝ := min ε (1 / 2 : ℝ)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have hη_le : η ≤ ε := min_le_left _ _
  have hev_grad : ∀ᶠ t : ℝ in atTop, ‖trainingLossGrad H x y ℓ (p t)‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.mp hp_grad (ε / 2) (half_pos hε)).mono fun _ h ↦ by
      simpa only [dist_zero_right] using h.le
  have hev : ∀ᶠ t : ℝ in atTop,
      (0 : ℝ) < t ∧ 1 / ε ≤ ‖p t‖ ∧ 1 - η / 2 ≤ ⟪p t, pstar⟫_ℝ / ‖p t‖ ∧
        ‖trainingLossGrad H x y ℓ (p t)‖ ≤ ε / 2 :=
    (eventually_gt_atTop (0 : ℝ)).and
      ((hp_inf.eventually (eventually_ge_atTop (1 / ε))).and
        ((hinner_lim.eventually (Ici_mem_nhds (by linarith))).and hev_grad))
  obtain ⟨T_ε, hTε_pos, hp_norm_ge, hp_align, hp_grad_bd⟩ := hev.exists
  have hp_pos : 0 < ‖p T_ε‖ := lt_of_lt_of_le (one_div_pos.mpr hε) hp_norm_ge
  let R : ℝ := ‖p T_ε‖ + 1 / (2 * ε) + 1
  obtain ⟨K_L, hK_L⟩ := (trainingLossGrad_locallyLipschitz hH hℓ x).locallyLipschitzOn
    (s := closedBall 0 R) |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  obtain ⟨Ctilde, hCtilde, δ₁, hδ₁, hbd⟩ := hmain T_ε
  let q_exp : ℝ := Δ / (2 * L ^ 2 * N wstar + Δ)
  have hq_pos : 0 < q_exp := by positivity
  let target : ℝ := min (1 / (2 * ε)) (min (η * ‖p T_ε‖ / 4) (ε / (2 * ((K_L : ℝ) + 1))))
  have htarget_pos : 0 < target :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos hε (by positivity)))
  let δ₀ : ℝ := min δ₁ ((target / Ctilde) ^ q_exp⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (Real.rpow_pos_of_pos (div_pos htarget_pos hCtilde) _)
  refine ⟨T_ε, hTε_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, hdiff_all⟩ :=
    hbd δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hdiff := hdiff_all T_ε ⟨by linarith, le_rfl⟩
  have hpow_le : Ctilde * δ ^ q_exp ≤ target := by
    have hlt : δ < (target / Ctilde) ^ q_exp⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hδ.1.le hlt.le hq_pos.le
    rw [← Real.rpow_mul (div_pos htarget_pos hCtilde).le, inv_mul_cancel₀ hq_pos.ne',
      Real.rpow_one] at hpow
    calc Ctilde * δ ^ q_exp ≤ Ctilde * (target / Ctilde) :=
          mul_le_mul_of_nonneg_left hpow hCtilde.le
      _ = target := mul_div_cancel₀ _ hCtilde.ne'
  let T_δ := T_ε + T₁ / δ ^ (L - 2) +
    ((1 / b δ ^ (L - 2)) / (L * (L - 2) * N wstar) - T) *
      δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * N wstar + Δ)) +
    T / δtilde δ ^ (L - 2)
  let w := gfSol H x y ℓ (δ • w₀) T_δ
  have herr_le : ‖w - p T_ε‖ ≤ target := hdiff.trans hpow_le
  have hnorm_low : 1 / (2 * ε) ≤ ‖w‖ := by
    have h1 : ‖p T_ε‖ - ‖w‖ ≤ ‖w - p T_ε‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h2 := herr_le.trans (min_le_left _ _)
    have hhid : 1 / ε - 1 / (2 * ε) = 1 / (2 * ε) := by field_simp [hε.ne']; ring
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hnorm_low
  have halign_w : 1 - ε ≤ ⟪w, pstar⟫_ℝ / ‖w‖ := by
    have hinner_p : (1 - η / 2) * ‖p T_ε‖ ≤ ⟪p T_ε, pstar⟫_ℝ :=
      (le_div_iff₀ hp_pos).mp hp_align
    have hinner_diff : |⟪w - p T_ε, pstar⟫_ℝ| ≤ ‖w - p T_ε‖ := by
      simpa only [hpstar_norm, mul_one] using abs_real_inner_le_norm (w - p T_ε) pstar
    have hinner_w : (1 - η / 2) * ‖p T_ε‖ - ‖w - p T_ε‖ ≤ ⟪w, pstar⟫_ℝ := by
      have hid : ⟪p T_ε, pstar⟫_ℝ + ⟪w - p T_ε, pstar⟫_ℝ = ⟪w, pstar⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith only [hinner_p, (abs_le.mp hinner_diff).1, hid]
    have hnorm_w_le : ‖w‖ ≤ ‖p T_ε‖ + ‖w - p T_ε‖ := by
      simpa only [add_sub_cancel] using norm_add_le (p T_ε) (w - p T_ε)
    have herr_eta : ‖w - p T_ε‖ ≤ η * ‖p T_ε‖ / 4 :=
      herr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hnum_ge : (1 - η) * ‖w‖ ≤ ⟪w, pstar⟫_ℝ := by
      have h1_eta : 0 ≤ 1 - η := by linarith [min_le_right ε (1 / 2 : ℝ)]
      calc (1 - η) * ‖w‖ ≤ (1 - η) * (‖p T_ε‖ + ‖w - p T_ε‖) :=
            mul_le_mul_of_nonneg_left hnorm_w_le h1_eta
        _ = (1 - η / 2) * ‖p T_ε‖ - ‖w - p T_ε‖ -
              (η / 2 * ‖p T_ε‖ - (2 - η) * ‖w - p T_ε‖) := by ring
        _ ≤ (1 - η / 2) * ‖p T_ε‖ - ‖w - p T_ε‖ := by
            have h2w : (2 - η) * ‖w - p T_ε‖ ≤ 2 * (η * ‖p T_ε‖ / 4) :=
              mul_le_mul (by linarith only [hη_pos]) herr_eta (norm_nonneg _) zero_le_two
            linarith only [h2w]
        _ ≤ ⟪w, pstar⟫_ℝ := hinner_w
    have h1 : 1 - η ≤ ⟪w, pstar⟫_ℝ / ‖w‖ := (le_div_iff₀ hw_pos).mpr hnum_ge
    linarith
  have hpt_mem : p T_ε ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
    rw [mem_closedBall_zero_iff]
    have hpos_nn : 0 ≤ 1 / (2 * ε) + 1 := by positivity
    dsimp [R]; linarith only [hpos_nn]
  have hw_mem : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖w‖ ≤ ‖w - p T_ε‖ + ‖p T_ε‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - p T_ε) (p T_ε)
    have h2 := herr_le.trans (min_le_left _ _)
    dsimp [R]; linarith only [h1, h2]
  have hgrad_w : ‖trainingLossGrad H x y ℓ w‖ ≤ ε := by
    have h1 : ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ ≤
        (K_L : ℝ) * ‖w - p T_ε‖ := by
      simpa only [dist_eq_norm] using hK_L.dist_le_mul w hw_mem (p T_ε) hpt_mem
    have h2 : ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ ≤ ε / 2 := by
      have h3 := herr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖
          ≤ (K_L : ℝ) * (ε / (2 * ((K_L : ℝ) + 1))) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 K_L.coe_nonneg)
        _ = ((K_L : ℝ) / ((K_L : ℝ) + 1)) * (ε / 2) := by
            field_simp [(by positivity : (K_L : ℝ) + 1 ≠ 0)]
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
        _ = ε / 2 := one_mul _
    calc ‖trainingLossGrad H x y ℓ w‖
        = ‖(trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)) +
            trainingLossGrad H x y ℓ (p T_ε)‖ := by rw [sub_add_cancel]
      _ ≤ ‖trainingLossGrad H x y ℓ w - trainingLossGrad H x y ℓ (p T_ε)‖ +
            ‖trainingLossGrad H x y ℓ (p T_ε)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h2 hp_grad_bd
      _ = ε := add_halves ε
  exact ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, hnorm_low, halign_w, hgrad_w⟩

end DeepHomogMain

end Papers.arxiv_2502_15952
