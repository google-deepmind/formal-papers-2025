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

public import Papers.arxiv_2502_15952.TwoHomogAlign

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Post-Escape Gradient Flow Dynamics for Two-Homogeneous Neural Networks

Formalization of Theorem `\label{main_thm_2hm}`, Corollary `\label{cor_sq_loss_2hm}`, and
Corollary `\label{cor_log_loss_2hm}` from Section 3.1 and Appendix B of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `main_thm_twoHomog_with_init`, `main_thm_twoHomog`: uniform post-escape convergence of
  $\bm{\psi}(t + T_1 + \ln(1/b_\delta)/(2\mathcal{N}(w_*)) +
  \ln(1/\widetilde{\delta})/(2\mathcal{N}(w_*)), \delta w_0)$ to `escapeLimitTwoHomog` on
  $[-\widetilde{T}, \widetilde{T}]$ at rate $O(\delta^{\Delta / (\Delta + 8\mathcal{N}(w_*))})$.
* `cor_sq_loss_twoHomog`: bounded-trajectory convergence to finite stationary/saddle points.
* `cor_log_loss_twoHomog`: unbounded-trajectory directional alignment and vanishing gradient toward
  stationary directions at infinity (`\label{cor_log_loss_2hm}`, omitting the unused
  `lim_{α → ∞} ∇ L(α p_*) = 0` assumption from the source statement).

## Source correspondence

* `sample.tex`:
  - Thm. `\label{main_thm_2hm}`: `main_thm_twoHomog`.
  - Cor. `\label{cor_sq_loss_2hm}`: `cor_sq_loss_twoHomog`.
  - Cor. `\label{cor_log_loss_2hm}`: `cor_log_loss_twoHomog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section TwoHomogMain

variable {d k n : ℕ}

/-- Helper deriving the post-escape convergence conclusion of **Theorem `main_thm_2hm`** from any
fixed witness tuple satisfying the alignment guarantee of `init_align_twoHomog`. -/
theorem main_thm_twoHomog_with_init
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)}
    {T₁ a₁ A₁ A₂ κ₁ κ₂ δ_al : ℝ} {δtilde b : ℝ → ℝ}
    (hT₁ : 0 < T₁) (ha₁ : 0 < a₁) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hκ₁ : 0 < κ₁)
    (hκ₁₂ : κ₁ ≤ κ₂) (hδ_al : 0 < δ_al)
    (halign : ∀ δ ∈ Ioo (0 : ℝ) δ_al,
      δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
      0 < δtilde δ ∧
      b δ ∈ Icc κ₁ κ₂ ∧
      ‖gfSol H x y ℓ (δ • w₀)
          (T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * neuralCorrelation H x y ℓ wstar)) -
        (b δ * δtilde δ ^ (Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar))) • wstar‖ ≤
        a₁ * δtilde δ ^ (3 * Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar))) :
    ∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) δ_al,
      ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Icc (-Ttilde) Ttilde,
        ‖gfSol H x y ℓ (δ • w₀)
            (t + T₁ + Real.log (1 / b δ) / (2 * neuralCorrelation H x y ℓ wstar) +
              Real.log (1 / δtilde δ) / (2 * neuralCorrelation H x y ℓ wstar)) -
          escapeLimitTwoHomog H x y ℓ wstar t‖ ≤
          Ctilde * δ ^ (Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar)) := by
  intro Ttilde
  let N := neuralCorrelation H x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  let p : ℝ := Δ / (Δ + 8 * N wstar)
  have hp_pos : 0 < p := by positivity
  let a₂ : ℝ := a₁ / κ₁ ^ 3
  have ha₂_pos : 0 < a₂ := by positivity
  obtain ⟨C_dl, hC_dl, δ₀_dl, hδ₀_dl, hdl3⟩ :=
    init_dl3_twoHomog_uniform hH hℓ x hkkt hNpos ha₂_pos Ttilde
  obtain ⟨C_lim, hC_lim, δ₀_lim, hδ₀_lim, _, _, _, _, hlim_err, _⟩ :=
    lim_exists_twoHomog_on hH hℓ x hkkt hNpos Ttilde
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  let δ_time : ℝ := Real.exp (-2 * N wstar * max Ttilde 0)
  let M_bar : ℝ := min δ₀_dl (min δ₀_lim δ_time)
  have hM_bar : 0 < M_bar := lt_min hδ₀_dl (lt_min hδ₀_lim (Real.exp_pos _))
  let δ₀ : ℝ := min (δ_al / 2)
    (min (Real.sqrt (A₂ / A₁)) (min (1 / (2 * A₂)) ((M_bar / κ₂) ^ p⁻¹ / (2 * A₂))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ < δ_al := (min_le_left _ _).trans_lt (half_lt_self hδ_al)
  let Ctilde : ℝ := (C_dl + C_lim) * κ₂ * (2 * A₂) ^ p + 1
  have hCtilde_pos : 0 < Ctilde := by positivity
  refine ⟨Ctilde, hCtilde_pos, δ₀, ⟨hδ₀_pos, hδ₀_le⟩, fun δ hδ t ht ↦ ?_⟩
  have hδ_al_mem : δ ∈ Ioo 0 δ_al := ⟨hδ.1, hδ.2.trans hδ₀_le⟩
  obtain ⟨hdt_mem, hdt_pos, hb_mem, hinit_bd⟩ := halign δ hδ_al_mem
  have hdt_lt : δtilde δ < 2 * A₂ * δ := by
    have hlt_sq : δ < Real.sqrt (A₂ / A₁) :=
      hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : δ ^ 2 < A₂ / A₁ := by
      calc δ ^ 2 < (Real.sqrt (A₂ / A₁)) ^ 2 := pow_lt_pow_left₀ hlt_sq hδ.1.le two_ne_zero
        _ = A₂ / A₁ := Real.sq_sqrt (by positivity)
    have h1 : A₁ * δ ^ 3 < A₂ * δ := by
      have h2 : A₁ * δ ^ 2 < A₂ := by
        calc A₁ * δ ^ 2 < A₁ * (A₂ / A₁) := mul_lt_mul_of_pos_left hsq hA₁
          _ = A₂ := by field_simp [hA₁.ne']
      nlinarith [hδ.1]
    linarith [hdt_mem.2]
  have hdt_le1 : δtilde δ ≤ 1 := by
    have hlt_inv : δ < 1 / (2 * A₂) :=
      hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : 2 * A₂ * δ < 2 * A₂ * (1 / (2 * A₂)) :=
      mul_lt_mul_of_pos_left hlt_inv (by positivity)
    have h2 : 2 * A₂ * (1 / (2 * A₂)) = 1 := by field_simp [hA₂.ne']
    linarith
  let dbar : ℝ := b δ * (δtilde δ) ^ p
  have hb_pos : 0 < b δ := hκ₁.trans_le hb_mem.1
  have hdbar_pos : 0 < dbar := mul_pos hb_pos (Real.rpow_pos_of_pos hdt_pos p)
  have hdbar_lt_M : dbar < M_bar := by
    have hlt_M : δ < (M_bar / κ₂) ^ p⁻¹ / (2 * A₂) :=
      hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hdt_lt_M : δtilde δ < (M_bar / κ₂) ^ p⁻¹ := by
      have h1 : 2 * A₂ * δ < 2 * A₂ * ((M_bar / κ₂) ^ p⁻¹ / (2 * A₂)) :=
        mul_lt_mul_of_pos_left hlt_M (by positivity)
      have h2 : 2 * A₂ * ((M_bar / κ₂) ^ p⁻¹ / (2 * A₂)) = (M_bar / κ₂) ^ p⁻¹ := by
        field_simp [hA₂.ne']
      linarith
    have hpow := Real.rpow_lt_rpow hdt_pos.le hdt_lt_M hp_pos
    rw [← Real.rpow_mul (by positivity : 0 ≤ M_bar / κ₂), inv_mul_cancel₀ hp_pos.ne',
      Real.rpow_one] at hpow
    calc b δ * (δtilde δ) ^ p ≤ κ₂ * (δtilde δ) ^ p :=
          mul_le_mul_of_nonneg_right hb_mem.2 (Real.rpow_nonneg hdt_pos.le p)
      _ < κ₂ * (M_bar / κ₂) := mul_lt_mul_of_pos_left hpow hκ₂
      _ = M_bar := mul_div_cancel₀ _ hκ₂.ne'
  have hdbar_dl : dbar ∈ Ioo 0 δ₀_dl := ⟨hdbar_pos, hdbar_lt_M.trans_le (min_le_left _ _)⟩
  have hdbar_lim : dbar ∈ Ioo 0 δ₀_lim :=
    ⟨hdbar_pos, hdbar_lt_M.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  let T_init : ℝ := T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * N wstar)
  let a_init := gfSol H x y ℓ (δ • w₀) T_init
  have ha_init_bd : ‖a_init - dbar • wstar‖ ≤ a₂ * dbar ^ 3 := by
    have hcube : dbar ^ 3 = (b δ) ^ 3 * (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar)) := by
      dsimp [dbar, p]
      rw [mul_pow, ← Real.rpow_natCast ((δtilde δ) ^ (Δ / (Δ + 8 * N wstar))) 3,
        ← Real.rpow_mul hdt_pos.le]
      congr 2; ring
    have ha₁_le : a₁ ≤ a₂ * (b δ) ^ 3 := by
      dsimp [a₂]
      have hpow : κ₁ ^ 3 ≤ (b δ) ^ 3 := pow_le_pow_left₀ hκ₁.le hb_mem.1 3
      calc a₁ = (a₁ / κ₁ ^ 3) * κ₁ ^ 3 := by field_simp [hκ₁.ne']
        _ ≤ (a₁ / κ₁ ^ 3) * (b δ) ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ‖a_init - dbar • wstar‖
        ≤ a₁ * (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar)) := hinit_bd
      _ ≤ (a₂ * (b δ) ^ 3) * (δtilde δ) ^ (3 * Δ / (Δ + 8 * N wstar)) :=
          mul_le_mul_of_nonneg_right ha₁_le (Real.rpow_nonneg hdt_pos.le _)
      _ = a₂ * dbar ^ 3 := by rw [hcube]; ring
  have hdl := hdl3 dbar hdbar_dl a_init ha_init_bd t ht
  have hlim := hlim_err dbar hdbar_lim t ht
  have hT_init_nn : 0 ≤ T_init := by
    have hlog_nn : 0 ≤ Real.log (1 / δtilde δ) :=
      Real.log_nonneg ((one_le_div hdt_pos).mpr hdt_le1)
    positivity
  have hT_rem_nn : 0 ≤ t + Real.log (1 / dbar) / (2 * N wstar) := by
    have hlt_time : dbar < δ_time :=
      hdbar_lt_M.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hlog : Real.log dbar < -2 * N wstar * max Ttilde 0 := by
      simpa only [δ_time, Real.log_exp] using Real.log_lt_log hdbar_pos hlt_time
    have hlog_inv : Real.log (1 / dbar) = -Real.log dbar := by simp
    have h1 : max Ttilde 0 ≤ -Real.log dbar / (2 * N wstar) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N wstar)).mpr (by linarith)
    rw [hlog_inv]
    linarith [ht.1, le_max_left Ttilde 0]
  have htime_eq : T_init + (t + Real.log (1 / dbar) / (2 * N wstar)) =
      t + T₁ + Real.log (1 / b δ) / (2 * N wstar) + Real.log (1 / δtilde δ) / (2 * N wstar) := by
    have h1_dbar : 1 / dbar = (1 / b δ) * (1 / (δtilde δ) ^ p) := by dsimp [dbar]; ring
    have hlog_pow : Real.log (1 / (δtilde δ) ^ p) = p * Real.log (1 / δtilde δ) := by
      rw [one_div, Real.log_inv, Real.log_rpow hdt_pos, one_div, Real.log_inv]; ring
    have hlog_split : Real.log (1 / dbar) = Real.log (1 / b δ) + p * Real.log (1 / δtilde δ) := by
      rw [h1_dbar, Real.log_mul (one_div_pos.mpr hb_pos).ne'
        (one_div_pos.mpr (Real.rpow_pos_of_pos hdt_pos p)).ne', hlog_pow]
    dsimp [T_init]
    rw [hlog_split]
    dsimp [p]
    have hN_ne : N wstar ≠ 0 := hNpos.ne'
    have hden_ne : Δ + 8 * N wstar ≠ 0 := by positivity
    field_simp [hN_ne, hden_ne]
    ring
  have hmax0 : gfMaxTime H x y ℓ (δ • w₀) = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x (δ • w₀)
  have hsh := (gfSol_shift hH hℓ x (δ • w₀) hT_init_nn hT_rem_nn
    (hmax0 ▸ WithTop.coe_lt_top _)).2
  rw [htime_eq] at hsh
  have hdbar_le_delta : dbar ≤ κ₂ * (2 * A₂) ^ p * δ ^ p := by
    have hpow_le : (δtilde δ) ^ p ≤ (2 * A₂ * δ) ^ p :=
      Real.rpow_le_rpow hdt_pos.le hdt_lt.le hp_pos.le
    calc b δ * (δtilde δ) ^ p ≤ κ₂ * (2 * A₂ * δ) ^ p :=
          mul_le_mul hb_mem.2 hpow_le (Real.rpow_nonneg hdt_pos.le p) hκ₂.le
      _ = κ₂ * (2 * A₂) ^ p * δ ^ p := by
          rw [Real.mul_rpow (by positivity) hδ.1.le]; ring
  rw [norm_sub_rev (escapeLimitTwoHomog H x y ℓ wstar t)] at hlim
  calc ‖gfSol H x y ℓ (δ • w₀)
          (t + T₁ + Real.log (1 / b δ) / (2 * N wstar) +
            Real.log (1 / δtilde δ) / (2 * N wstar)) -
          escapeLimitTwoHomog H x y ℓ wstar t‖
      = ‖gfSol H x y ℓ a_init (t + Real.log (1 / dbar) / (2 * N wstar)) -
          escapeLimitTwoHomog H x y ℓ wstar t‖ := by rw [← hsh]
    _ ≤ ‖gfSol H x y ℓ a_init (t + Real.log (1 / dbar) / (2 * N wstar)) -
            gfSol H x y ℓ (dbar • wstar) (t + Real.log (1 / dbar) / (2 * N wstar))‖ +
          ‖gfSol H x y ℓ (dbar • wstar) (t + Real.log (1 / dbar) / (2 * N wstar)) -
            escapeLimitTwoHomog H x y ℓ wstar t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_dl * dbar + C_lim * dbar := add_le_add hdl hlim
    _ = (C_dl + C_lim) * dbar := by ring
    _ ≤ (C_dl + C_lim) * (κ₂ * (2 * A₂) ^ p * δ ^ p) :=
        mul_le_mul_of_nonneg_left hdbar_le_delta (by positivity)
    _ ≤ Ctilde * δ ^ p := by
        dsimp [Ctilde]
        nlinarith [Real.rpow_nonneg hδ.1.le p]

/-- **Theorem `main_thm_2hm`** (`sample.tex` `\label{main_thm_2hm}`): for a 2-homogeneous network
initialized in `w₀ ∈ stableSet H x y ℓ w_*` at a $\Delta$-second-order positive KKT point `w_*`,
for every finite horizon `[-Ttilde, Ttilde]`, `gfSol (δ • w₀)` remains within
`Ctilde * δ ^ (Δ / (Δ + 8 * N(w_*)))` of `escapeLimitTwoHomog` on `[-Ttilde, Ttilde]` after time
`T₁ + log(1 / b δ) / (2 N(w_*)) + log(1 / δtilde δ) / (2 N(w_*))`; moreover `escapeLimitTwoHomog`
exists globally, is a global gradient-flow ODE solution agreeing with `gfSol (p 0)` on `[0, ∞)`,
and drops the training loss below `trainingLoss 0 - η`. -/
theorem main_thm_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∃ η > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
          gfSol H x y ℓ (δ • wstar)
            (t + Real.log (1 / δ) / (2 * neuralCorrelation H x y ℓ wstar)))
          (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitTwoHomog H x y ℓ wstar t))) ∧
        ODE.IsGlobalODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ
          (escapeLimitTwoHomog H x y ℓ wstar 0) (escapeLimitTwoHomog H x y ℓ wstar) ∧
        (∀ t : ℝ, 0 ≤ t →
          escapeLimitTwoHomog H x y ℓ wstar t =
            gfSol H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) t) ∧
        (∀ t : ℝ, escapeLimitTwoHomog H x y ℓ wstar t ≠ 0) ∧
        trainingLoss H x y ℓ (escapeLimitTwoHomog H x y ℓ wstar 0) ≤
          trainingLoss H x y ℓ 0 - η ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧
          b δ ∈ Icc κ₁ κ₂ ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖gfSol H x y ℓ (δ • w₀)
                (t + T₁ + Real.log (1 / b δ) / (2 * neuralCorrelation H x y ℓ wstar) +
                  Real.log (1 / δtilde δ) / (2 * neuralCorrelation H x y ℓ wstar)) -
              escapeLimitTwoHomog H x y ℓ wstar t‖ ≤
              Ctilde * δ ^ (Δ / (Δ + 8 * neuralCorrelation H x y ℓ wstar))) := by
  obtain ⟨T₁, hT₁, a₁, ha₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, δ_al, hδ_al, δtilde, b, halign⟩ :=
    init_align_twoHomog hH hℓ x hkkt hNpos hw₀
  obtain ⟨_, _, _, _, _, _, _, htend, _, _⟩ := lim_exists_twoHomog_on hH hℓ x hkkt hNpos 0
  have hglob := escapeLimitTwoHomog_isGlobalODESol hH hℓ x hkkt hNpos
  obtain ⟨η, hη, hp_ne, hloss⟩ := escapeLimitTwoHomog_ne_zero_and_loss_le hH hℓ x hkkt hNpos
  have hmain := main_thm_twoHomog_with_init hH hℓ x hkkt hNpos hT₁ ha₁ hA₁ hA₂ hκ₁ hκ₁₂
    hδ_al halign
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, η, hη, δtilde, b,
    htend, hglob, fun _ ht ↦ escapeLimitTwoHomog_eq_gfSol hH hℓ x hkkt hNpos ht,
    hp_ne, hloss 0 le_rfl, fun Ttilde ↦ ?_⟩
  obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
  refine ⟨Ctilde, hCtilde, δ₀, hδ₀.1, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hb_mem, _⟩ := halign δ ⟨hδ.1, hδ.2.trans hδ₀.2⟩
  exact ⟨hdt_mem, hdt_pos, hb_mem, hbd δ hδ⟩

/-- **Corollary `cor_sq_loss_2hm`** (`sample.tex` `\label{cor_sq_loss_2hm}`): if
`escapeLimitTwoHomog` stays bounded on `[0, ∞)` and converges to a stationary point `p_*`, then for
every `ε > 0` there is a fixed post-escape offset `T_ε > 0` such that for all sufficiently small
`δ > 0`, `gfSol (δ • w₀)` visits the `ε`-ball of `p_*` with gradient norm `≤ ε`. -/
theorem cor_sq_loss_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar)
    {pstar : EuclideanSpace ℝ (Fin k)} {B : ℝ}
    (hp_bdd : ∀ t : ℝ, 0 ≤ t → ‖escapeLimitTwoHomog H x y ℓ wstar t‖ ≤ B)
    (hp_lim : Tendsto (escapeLimitTwoHomog H x y ℓ wstar) atTop (𝓝 pstar))
    (hp_stat : trainingLossGrad H x y ℓ pstar = 0) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∃ δtilde b : ℝ → ℝ, ∀ ε > (0 : ℝ), ∃ T_ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧
          b δ ∈ Icc κ₁ κ₂ ∧
          let T_δ := T_ε + T₁ + Real.log (1 / b δ) / (2 * neuralCorrelation H x y ℓ wstar) +
            Real.log (1 / δtilde δ) / (2 * neuralCorrelation H x y ℓ wstar)
          ‖gfSol H x y ℓ (δ • w₀) T_δ - pstar‖ ≤ ε ∧
          ‖trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • w₀) T_δ)‖ ≤ ε := by
  let N := neuralCorrelation H x y ℓ
  let p := escapeLimitTwoHomog H x y ℓ wstar
  have hΔ : 0 < Δ := hkkt.2.1
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, _, _, δtilde, b,
    _, _, _, _, _, hmain⟩ := main_thm_twoHomog hH hℓ x hkkt hNpos hw₀
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, δtilde, b, fun ε hε ↦ ?_⟩
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hp_bdd 0 le_rfl)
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
  let q_exp : ℝ := Δ / (Δ + 8 * N wstar)
  have hq_pos : 0 < q_exp := by positivity
  let target : ℝ := min (ε / 2) (ε / (2 * ((K_L : ℝ) + 1)))
  have htarget_pos : 0 < target := lt_min (half_pos hε) (div_pos hε (by positivity))
  let δ₀ : ℝ := min δ₁ ((target / Ctilde) ^ q_exp⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (Real.rpow_pos_of_pos (div_pos htarget_pos hCtilde) _)
  refine ⟨T_ε, hTε_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hb_mem, hdiff_all⟩ := hbd δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hdiff := hdiff_all T_ε ⟨by linarith, le_rfl⟩
  have hpow_le : Ctilde * δ ^ q_exp ≤ target := by
    have hlt : δ < (target / Ctilde) ^ q_exp⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hδ.1.le hlt.le hq_pos.le
    rw [← Real.rpow_mul (div_pos htarget_pos hCtilde).le, inv_mul_cancel₀ hq_pos.ne',
      Real.rpow_one] at hpow
    calc Ctilde * δ ^ q_exp ≤ Ctilde * (target / Ctilde) :=
          mul_le_mul_of_nonneg_left hpow hCtilde.le
      _ = target := mul_div_cancel₀ _ hCtilde.ne'
  let w := gfSol H x y ℓ (δ • w₀)
    (T_ε + T₁ + Real.log (1 / b δ) / (2 * N wstar) + Real.log (1 / δtilde δ) / (2 * N wstar))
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
  refine ⟨hdt_mem, hdt_pos, hb_mem, ?_, ?_⟩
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

/-- **Corollary `cor_log_loss_2hm`** (`sample.tex` `\label{cor_log_loss_2hm}`): if
`escapeLimitTwoHomog` diverges in norm while converging in direction to `p_*` with vanishing
gradient, then for any `ε > 0` there is a fixed offset `T_ε > 0` such that for all sufficiently
small `δ > 0`, `gfSol (δ • w₀)` reaches norm `≥ 1 / (2 ε)`, alignment `≥ 1 - ε`, and gradient
norm `≤ ε`. -/
theorem cor_log_loss_twoHomog
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hw₀ : w₀ ∈ stableSet H x y ℓ wstar)
    {pstar : EuclideanSpace ℝ (Fin k)}
    (hp_dir : Tendsto (fun t ↦ ‖escapeLimitTwoHomog H x y ℓ wstar t‖⁻¹ •
      escapeLimitTwoHomog H x y ℓ wstar t) atTop (𝓝 pstar))
    (hp_inf : Tendsto (fun t ↦ ‖escapeLimitTwoHomog H x y ℓ wstar t‖) atTop atTop)
    (hp_grad : Tendsto (fun t ↦ trainingLossGrad H x y ℓ
      (escapeLimitTwoHomog H x y ℓ wstar t)) atTop (𝓝 0)) :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∃ δtilde b : ℝ → ℝ, ∀ ε > (0 : ℝ), ∃ T_ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧
          b δ ∈ Icc κ₁ κ₂ ∧
          let T_δ := T_ε + T₁ + Real.log (1 / b δ) / (2 * neuralCorrelation H x y ℓ wstar) +
            Real.log (1 / δtilde δ) / (2 * neuralCorrelation H x y ℓ wstar)
          1 / (2 * ε) ≤ ‖gfSol H x y ℓ (δ • w₀) T_δ‖ ∧
          1 - ε ≤ ⟪gfSol H x y ℓ (δ • w₀) T_δ, pstar⟫_ℝ /
            ‖gfSol H x y ℓ (δ • w₀) T_δ‖ ∧
          ‖trainingLossGrad H x y ℓ (gfSol H x y ℓ (δ • w₀) T_δ)‖ ≤ ε := by
  let N := neuralCorrelation H x y ℓ
  let p := escapeLimitTwoHomog H x y ℓ wstar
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
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, _, _, δtilde, b,
    _, _, _, _, _, hmain⟩ := main_thm_twoHomog hH hℓ x hkkt hNpos hw₀
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, δtilde, b, fun ε hε ↦ ?_⟩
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
  let q_exp : ℝ := Δ / (Δ + 8 * N wstar)
  have hq_pos : 0 < q_exp := by positivity
  let target : ℝ := min (1 / (2 * ε)) (min (η * ‖p T_ε‖ / 4) (ε / (2 * ((K_L : ℝ) + 1))))
  have htarget_pos : 0 < target :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos hε (by positivity)))
  let δ₀ : ℝ := min δ₁ ((target / Ctilde) ^ q_exp⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (Real.rpow_pos_of_pos (div_pos htarget_pos hCtilde) _)
  refine ⟨T_ε, hTε_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨hdt_mem, hdt_pos, hb_mem, hdiff_all⟩ := hbd δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hdiff := hdiff_all T_ε ⟨by linarith, le_rfl⟩
  have hpow_le : Ctilde * δ ^ q_exp ≤ target := by
    have hlt : δ < (target / Ctilde) ^ q_exp⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hδ.1.le hlt.le hq_pos.le
    rw [← Real.rpow_mul (div_pos htarget_pos hCtilde).le, inv_mul_cancel₀ hq_pos.ne',
      Real.rpow_one] at hpow
    calc Ctilde * δ ^ q_exp ≤ Ctilde * (target / Ctilde) :=
          mul_le_mul_of_nonneg_left hpow hCtilde.le
      _ = target := mul_div_cancel₀ _ hCtilde.ne'
  let w := gfSol H x y ℓ (δ • w₀)
    (T_ε + T₁ + Real.log (1 / b δ) / (2 * N wstar) + Real.log (1 / δtilde δ) / (2 * N wstar))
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
  exact ⟨hdt_mem, hdt_pos, hb_mem, hnorm_low, halign_w, hgrad_w⟩

end TwoHomogMain

end Papers.arxiv_2502_15952
