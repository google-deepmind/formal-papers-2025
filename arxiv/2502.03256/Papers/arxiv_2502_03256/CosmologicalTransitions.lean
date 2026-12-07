module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.Model1ConstantAttractors
public import Papers.arxiv_2502_03256.Model2LinearH
public import Papers.arxiv_2502_03256.Model3QuadraticHAttractors
public import Papers.arxiv_2502_03256.Model4InverseHAttractors
public import Papers.arxiv_2502_03256.Model5InvSqHAttractors
public import Papers.arxiv_2502_03256.Model6LogHSingular
public import Papers.arxiv_2502_03256.Model7SingularH
public import Papers.arxiv_2502_03256.AppendixModels8_9
public import Papers.arxiv_2502_03256.AppendixModels10
public import Papers.arxiv_2502_03256.AppendixModels11
public import Papers.arxiv_2502_03256.AppendixModel12
public import Papers.arxiv_2502_03256.AppendixModel13

/-!
# Summary of Cosmological Transitions and Unified Discrepancy Registry

Synthesis of Section 4 (`\label{sec-summary}`, lines 949–987), Appendix A
(`\label{sec-appendix}`, lines 996–1209), and unified source discrepancy registry across Models
1–13 of Halder, de Haro, Pan, Saha, and Chakraborty (*Matter Creation Cosmologies and
Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `summary_w_nonneg_models1_4_5`: `w ≥ 0` synthesis for `Γ = Γ₀, Γ₀ H⁻¹, Γ₀ H⁻²` (global
  de Sitter attractors `A₄, D₄, E₄`, past saddles `A₁, D₁, E₁`, dust lines `A₇, D₇, E₇`, and
  Appendix A attractors `F₄, G₄`).
* `summary_w_nonneg_models2_6_7`: `w ≥ 0` synthesis for `Γ = Γ₀ H`, logarithmic `Hdot / H`, and
  rational `Hdot / (H(H² - H₀²))` (accelerating attractors `B₃, N₄, S₃`, no DM saddles).
* `summary_w_nonneg_model3`: `w ≥ 0, β > 0` coexistence of super-accelerating `C₁` and `C₃`/`C₇`.
* `summary_quintessence_regime`: `-1 < w < 0` attractors across Models 1–7.
* `summary_lambda_coincidence_regime`: `w = -1` scaling lines `A₆, D₆, E₆, S₆`, DE attractors,
  and Appendix A phantom scaling line `F₇` (`3w + β = 0, β > 1`).
* `summary_phantom_regime`: `w < -1` phantom attractors `A₀, B₀, D₀, E₀, N₁, S₁, F₀, G₀` vs `C₁`.
* `summary_paper_errata`: unified registry of 11 verified source discrepancies across Models 1,
  4, 6, 8, and 9.
* `summary_appendix_models_synthesis`, `summary_appendix_errata`: Appendix A synthesis across
  Models 10–13 (`I₁, I₄+, J₁, J₂, J₃, J₇, L₀, L₁, L₄, L₇, M₁, M₄+`), including quintessence
  and phantom coincidence-solving scaling lines `J₇` and `L₇`, and unified Appendix A Models 10,
  12, and 13 discrepancy registry.
* `summary_cosmological_regimes_nonempty`, `summary_appendix_regimes_nonempty`: joint rational
  parameter witnesses across all main-text and Appendix A regimes.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 4
  (`\label{sec-summary}`, lines 949–987), Sections 3.1–3.7, and Appendix A (Tables 8–9).
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric ODE Set Topology

private theorem set_Ioc_prod_Ioo :
    {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1} = Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  ext p; simp [Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, and_assoc]

/-! ### 1. Non-Negative Second-Fluid Equation of State (`w ≥ 0`, Section 4.1) -/

/-- Section 4.1 synthesis (`w ≥ 0`) for `Γ = Γ₀`, `Γ₀ H⁻¹`, and `Γ₀ H⁻²`: global asymptotic
stability of DM-dominated `q = -1` attractors `A₄, D₄, E₄` on `(0, 1] × (0, 1)`, past saddles
`A₁, D₁, E₁` (`w > 0`) and dust lines `A₇, D₇, E₇` (`w = 0`), plus Appendix A `F₄, G₄`. -/
theorem summary_w_nonneg_models1_4_5 {w α γ μ : ℝ} (hw : 0 ≤ w)
    (hα : 0 < α) (hγ : 0 < γ) (hμ : 0 < μ) :
    ((model1A₄ α).1 = 1 ∧ 1 - (model1A₄ α).1 = 0 ∧
      model1Decel w α (model1A₄ α).1 (model1A₄ α).2 = -1 ∧
      ODE.IsGloballyAsymptoticallyStableIn (model1Reg w α)
        (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model1A₄ α)) ∧
    ((model4D₄ γ).1 = 1 ∧ 1 - (model4D₄ γ).1 = 0 ∧
      model4Decel w γ (model4D₄ γ).1 (model4D₄ γ).2 = -1 ∧
      ODE.IsGloballyAsymptoticallyStableIn (model4Reg w γ)
        (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model4D₄ γ)) ∧
    ((model5E₄ μ).1 = 1 ∧ 1 - (model5E₄ μ).1 = 0 ∧
      model5Decel w μ (model5E₄ μ).1 (model5E₄ μ).2 = -1 ∧
      ODE.IsGloballyAsymptoticallyStableIn (model5Reg w μ)
        (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model5E₄ μ)) ∧
    (0 < w → (model1A₁.1 = 1 ∧ model1Decel w α model1A₁.1 model1A₁.2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model1Reg w α) unitSquare model1A₁) ∧
      (model4D₁.1 = 1 ∧ model4Decel w γ model4D₁.1 model4D₁.2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model4Reg w γ) unitSquare model4D₁) ∧
      (model5E₁.1 = 1 ∧ model5Decel w μ model5E₁.1 model5E₁.2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model5Reg w μ) unitSquare model5E₁)) ∧
    (∀ x_c ∈ Icc (0 : ℝ) 1,
      ((model1A₇ x_c).1 = x_c ∧ 1 - (model1A₇ x_c).1 = 1 - x_c ∧
        model1Decel 0 α (model1A₇ x_c).1 (model1A₇ x_c).2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model1Reg 0 α) unitSquare (model1A₇ x_c)) ∧
      ((model4D₇ x_c).1 = x_c ∧ 1 - (model4D₇ x_c).1 = 1 - x_c ∧
        model4Decel 0 γ (model4D₇ x_c).1 (model4D₇ x_c).2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model4Reg 0 γ) unitSquare (model4D₇ x_c)) ∧
      ((model5E₇ x_c).1 = x_c ∧ 1 - (model5E₇ x_c).1 = 1 - x_c ∧
        model5Decel 0 μ (model5E₇ x_c).1 (model5E₇ x_c).2 = 1 / 2 ∧
        ¬ ODE.IsLyapunovStableIn (model5Reg 0 μ) unitSquare (model5E₇ x_c))) ∧
    ((∀ {β : ℝ}, β < 3 → IsLocallyAsymptoticallyStable (model8Reg w α β) (model8F₄ α β)) ∧
      IsLocallyAsymptoticallyStable (model9Reg w α μ) (model9G₄ α μ)) := by
  have hw1 : -1 < w := by linarith
  have hd1 := model1_table1_decel_values (w := w) (x_c := 0) (z_c := 0) hα zero_ne_one
  have hd4 := model4_table4_decel_values (w := w) (x_c := 0) (z_c := 0) hγ zero_ne_one
  have hd5 := model5_table5_decel_values (w := w) (x_c := 0) (z_c := 0) hμ zero_ne_one
  refine ⟨⟨by simp [model1A₄_apply], by simp [model1A₄_apply], hd1.2.2.2.2.1,
      model1_A₄_isGloballyAsymptoticallyStableIn hw1 hα⟩,
    ⟨by simp [model4D₄_apply], by simp [model4D₄_apply], hd4.2.2.2.2.1,
      set_Ioc_prod_Ioo ▸ model4_D₄_isGloballyAsymptoticallyStableIn hw1 hγ⟩,
    ⟨by simp [model5E₄_apply], by simp [model5E₄_apply], hd5.2.2.2.2.1,
      model5_E₄_isGloballyAsymptoticallyStableIn hw1 hμ⟩,
    fun _ ↦ ⟨⟨by simp [model1A₁_def], hd1.2.2.1, model1_A₁_not_isLyapunovStableIn w α⟩,
      ⟨by simp [model4D₁_def], hd4.2.2.1, model4_D₁_not_isLyapunovStableIn w γ⟩,
      ⟨by simp [model5E₁_def], hd5.2.2.1, model5_E₁_not_isLyapunovStableIn w μ⟩⟩,
    fun x_c hx_c ↦ ?_,
    ⟨fun hβ3 ↦ (model8_table8_stability w α _ 0 0).2.2.2.2.2.2.2.1 hα hβ3 hw1,
      (model9_table8_stability w α μ 0 0).2.2.2.2.2.2.1 hα hμ hw1⟩⟩
  have hd1x := model1_table1_decel_values (w := 0) (x_c := x_c) (z_c := 0) hα zero_ne_one
  have hd4x := model4_table4_decel_values (w := 0) (x_c := x_c) (z_c := 0) hγ zero_ne_one
  have hd5x := model5_table5_decel_values (w := 0) (x_c := x_c) (z_c := 0) hμ zero_ne_one
  exact ⟨⟨by simp [model1A₇_apply], by simp [model1A₇_apply], hd1x.2.2.2.2.2.2.2,
      model1_A₇_not_isLyapunovStableIn α hx_c.1 hx_c.2⟩,
    ⟨by simp [model4D₇_apply], by simp [model4D₇_apply], hd4x.2.2.2.2.2.2.2,
      model4_D₇_not_isLyapunovStableIn γ hx_c.1 hx_c.2⟩,
    ⟨by simp [model5E₇_apply], by simp [model5E₇_apply], hd5x.2.2.2.2.2.2.2,
      model5_E₇_not_isLyapunovStableIn μ hx_c.1 hx_c.2⟩⟩

/-- Section 4.1 synthesis (`w ≥ 0`) for `Γ = Γ₀ H`, logarithmic `Hdot / H`, and rational
`Hdot / (H(H² - H₀²))`: accelerating attractors `B₃, N₄, S₃`, no DM saddles, and sources
`B₀, N₁, S₁`. -/
theorem summary_w_nonneg_models2_6_7 {w : ℝ} (hw : 0 ≤ w) :
    (∀ {Γ₀ : ℝ}, 1 < Γ₀ → Γ₀ < 3 → model2B₃.1 = 1 ∧ 1 - model2B₃.1 = 0 ∧
      model2Decel w Γ₀ model2B₃.1 = (1 - Γ₀) / 2 ∧ model2Decel w Γ₀ model2B₃.1 < 0 ∧
      ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₃ ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {γ : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ → Tendsto γ atTop (𝓝 model2B₃) ∧
          0 < model2Decel w Γ₀ 0 ∧ ∃ T ≥ 0, ∀ t ≥ T, model2Decel w Γ₀ (γ t).1 < 0) ∧
      model2B₁.1 = 1 ∧ model2Decel w Γ₀ model2B₁.1 < 0 ∧
      ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₁ ∧
      model2B₀.1 = 0 ∧ 0 < model2Decel w Γ₀ model2B₀.1 ∧
      ¬ ODE.IsLyapunovStableIn (model2RHS w Γ₀) unitSquare model2B₀) ∧
    (∀ {ξ : ℝ}, 0 < ξ → ξ < min (1 + w) (2 / 3) → model6N₄.1 = 1 ∧ 1 - model6N₄.1 = 0 ∧
      model6Decel w ξ model6N₄.1 = 3 * ξ / 2 - 1 ∧ model6Decel w ξ model6N₄.1 < 0 ∧
      ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ)
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) model6N₄ ∧
      model6N₂.1 = 1 ∧ model6Decel w ξ model6N₂.1 < 0 ∧
      ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₂ ∧
      model6N₁.1 = 0 ∧ 0 < model6Decel w ξ model6N₁.1 ∧
      ¬ ODE.IsLyapunovStableIn (model6RHS w ξ) unitSquare model6N₁) ∧
    (model7S₃.1 = 1 ∧ 1 - model7S₃.1 = 0 ∧ model7Decel w model7S₃ = -1 ∧
      model7Decel w model7S₃ < 0 ∧ ODE.IsLocallyAsymptoticallyStable (model7RegPos w) model7S₃ ∧
      model7S₂.1 = 1 ∧ model7Decel w model7S₂ = -(1 / 3) ∧ model7Decel w model7S₂ < 0 ∧
      ¬ ODE.IsLyapunovStableIn (model7RegPos w) unitSquare model7S₂ ∧
      model7S₁.1 = 0 ∧ 0 < model7Decel w model7S₁ ∧
      ¬ ODE.IsLyapunovStableIn (model7RegPos w) unitSquare model7S₁) := by
  refine ⟨fun {Γ₀} hΓ1 hΓ3 ↦ ?_, fun {ξ} hξ0 hξm ↦ ?_, ?_⟩
  · have hsum : 0 < 3 * w + Γ₀ := by linarith
    have hw3 : -(1 / 3 : ℝ) < w := by linarith
    have hp3 := model2_params_B₃ w Γ₀
    have hp1 := model2_params_B₁ w Γ₀
    have hp0 := model2_params_B₀ w Γ₀
    refine ⟨hp3.2.1, hp3.1, hp3.2.2.1, hp3.2.2.2.mpr hΓ1,
      model2B₃_isLocallyAsymptoticallyStable hsum hΓ3, fun {p₀} hp₀ {γ} hγ ↦ ?_,
      hp1.2.1, hp1.2.2.2.mpr hΓ1, model2B₁_not_isLyapunovStableIn_unitSquare (Or.inr hΓ3),
      hp0.2.1, by linarith [hp0.2.2.1], model2B₀_not_isLyapunovStableIn_unitSquare (Or.inl hsum)⟩
    have htr := model2_decel_to_accel_transition_pos hsum hw3 hΓ1 hp₀ hγ
    exact ⟨model2_globalAttractor_B₃ hsum hΓ3 hp₀ hγ, htr.1, htr.2.2.2⟩
  · have h1w : ξ < 1 + w := lt_of_lt_of_le hξm (min_le_left _ _)
    have h23 : ξ < 2 / 3 := lt_of_lt_of_le hξm (min_le_right _ _)
    have hp := model6_table6_pos_params (w := w) (x_c := 0) (z_c := 0) hξ0 le_rfl zero_le_one
    exact ⟨hp.2.2.2.1.2.1, hp.2.2.2.1.1, hp.2.2.2.1.2.2.1, hp.2.2.2.1.2.2.2.mpr h23,
      model6_N₄_isGloballyAsymptoticallyStableIn hξ0 h1w,
      hp.2.1.2.1, hp.2.1.2.2.2.mpr h23, model6_N₂_not_isLyapunovStableIn_unitSquare hξ0,
      hp.1.2.1, by linarith [hp.1.2.2.1],
      model6_N₁_not_isLyapunovStableIn_unitSquare hξ0 (Or.inl h1w)⟩
  · have hd7 := model7_table7_decel_values (w := w) (x_c := 1) (z_c := 0)
      one_ne_zero (by norm_num) zero_le_one
    have hn7 := model7_table7_densities 1 0
    exact ⟨hn7.2.2.1.2, hn7.2.2.1.1, hd7.2.2.2.1, by linarith [hd7.2.2.2.1],
      model7_S₃_isLocallyAsymptoticallyStable (by linarith),
      hn7.2.1.2, hd7.2.2.1, by linarith [hd7.2.2.1], model7_S₂_not_isLyapunovStableIn w,
      hn7.1.2, by linarith [hd7.1], model7_S₁_not_isLyapunovStableIn (by linarith)⟩

/-- Section 4.1 synthesis (`w ≥ 0, β > 0`) for `Γ = Γ₀ H²`: coexistence of super-accelerating
attractor `C₁` (`q →
  -∞`) with decelerating (`q = 1/2`) attractor `C₃` (`w > 0`) or `C₇` (`w = 0`). -/
theorem summary_w_nonneg_model3 {w β : ℝ} (hw : 0 ≤ w) (hβ : 0 < β) :
    (model3C₁.1 = 1 ∧ 1 - model3C₁.1 = 0 ∧
      Tendsto (fun z : ℝ ↦ model3Decel w β 1 z) (𝓝[>] 0) atBot ∧
      ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₁ ∧
      ∀ {p₀ : ℝ × ℝ}, p₀ ∈ unitSquare → 0 < p₀.1 → p₀.2 < 1 →
        (1 + w * (1 - p₀.1)) * p₀.2 < β * p₀.1 * (1 - p₀.2) / 3 →
        ∀ {γ : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ →
        Tendsto γ atTop (𝓝 model3C₁)) ∧
    (0 < w → model3C₃.1 = 1 ∧ 1 - model3C₃.1 = 0 ∧
      model3Decel w β model3C₃.1 model3C₃.2 = 1 / 2 ∧
      0 < model3Decel w β model3C₃.1 model3C₃.2 ∧
      ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₃ ∧
      ∀ {p₀ : ℝ × ℝ}, p₀ ∈ unitSquare → 0 < p₀.1 →
        (β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) →
        ∀ {γ : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ →
        Tendsto γ atTop (𝓝 model3C₃)) ∧
    ((∀ x_c ∈ Icc (0 : ℝ) 1, (model3C₇ x_c).1 = x_c ∧ 1 - (model3C₇ x_c).1 = 1 - x_c ∧
        model3Decel 0 β (model3C₇ x_c).1 (model3C₇ x_c).2 = 1 / 2 ∧
        0 < model3Decel 0 β (model3C₇ x_c).1 (model3C₇ x_c).2 ∧
        ODE.IsLyapunovStable (model3Reg 0 β) (model3C₇ x_c)) ∧
      ∀ {p₀ : ℝ × ℝ}, p₀ ∈ unitSquare →
        (β / (β + 3) < p₀.2 ∨ (β / (β + 3) ≤ p₀.2 ∧ p₀.1 < 1)) →
        ∀ {γ : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model3Reg 0 β) univ p₀ γ →
        ∃ x_c ∈ Icc p₀.1 1, (p₀.1 < 1 → x_c < 1) ∧ Tendsto γ atTop (𝓝 (model3C₇ x_c))) := by
  have hp1 := model3_params_C₁ w hβ
  have hp3 := model3_params_C₃ w β
  refine ⟨⟨hp1.2.1, hp1.1, hp1.2.2, model3_C₁_isLocallyAsymptoticallyStable w hβ,
      fun {p₀} hp₀ hx₀ hz₀ hsub {γ} hγ ↦
        model3_C₁_basin_tendsto (by linarith) hβ hp₀ hx₀ hz₀ hsub hγ⟩,
    fun hw_pos ↦ ⟨hp3.2.1, hp3.1, hp3.2.2.1, by linarith [hp3.2.2.1],
      model3_C₃_isLocallyAsymptoticallyStable hw_pos β,
      fun {p₀} hp₀ hx₀ hz₀ {γ} hγ ↦ model3_pos_w_C₃_basin_tendsto hw_pos hβ hp₀ hx₀ hz₀ hγ⟩,
    ⟨fun x_c _ ↦ ?_, fun {p₀} hp₀ hz₀ {γ} hγ ↦ model3_zero_w_C₇_basin_tendsto hβ hp₀ hz₀ hγ⟩⟩
  have hp7 := model3_params_C₇ β x_c
  exact ⟨hp7.2.1, hp7.1, hp7.2.2.1, by linarith [hp7.2.2.1], model3_C₇_isLyapunovStable β x_c⟩

/-! ### 2. Negative Second-Fluid Equation of State (`w < 0`, Section 4.2) -/

/-- Section 4.2 synthesis in the quintessence regime (`-1 < w < 0`) across Models 1–7. -/
theorem summary_quintessence_regime {w : ℝ} (hw1 : -1 < w) (hw0 : w < 0) :
    (∀ {α γ μ : ℝ}, 0 < α → 0 < γ → 0 < μ →
      (model1Decel w α (model1A₄ α).1 (model1A₄ α).2 = -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model1Reg w α)
          (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model1A₄ α)) ∧
      (model4Decel w γ (model4D₄ γ).1 (model4D₄ γ).2 = -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model4Reg w γ)
          (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model4D₄ γ)) ∧
      (model5Decel w μ (model5E₄ μ).1 (model5E₄ μ).2 = -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model5Reg w μ)
          (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model5E₄ μ))) ∧
    (∀ {Γ₀ : ℝ}, 0 < Γ₀ → Γ₀ < 3 →
      (3 * w + Γ₀ < 0 → model2B₂.1 = 0 ∧ 1 - model2B₂.1 = 1 ∧
        model2Decel w Γ₀ model2B₂.1 = (1 + 3 * w) / 2 ∧
        (model2Decel w Γ₀ model2B₂.1 < 0 ↔ w < -(1 / 3)) ∧
        ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₂ ∧
        ∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {γ : ℝ → ℝ × ℝ},
          ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ → Tendsto γ atTop (𝓝 model2B₂)) ∧
      (0 < 3 * w + Γ₀ → model2B₃.1 = 1 ∧ 1 - model2B₃.1 = 0 ∧
        model2Decel w Γ₀ model2B₃.1 = (1 - Γ₀) / 2 ∧
        ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₃ ∧
        ∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {γ : ℝ → ℝ × ℝ},
          ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ → Tendsto γ atTop (𝓝 model2B₃))) ∧
    (∀ {β : ℝ}, 0 < β → model3C₂.1 = 0 ∧ 1 - model3C₂.1 = 1 ∧
      model3Decel w β model3C₂.1 model3C₂.2 = (1 + 3 * w) / 2 ∧
      (model3Decel w β model3C₂.1 model3C₂.2 < 0 ↔ w < -(1 / 3)) ∧
      ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₂ ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ unitSquare → p₀.1 < 1 → β / (β - 3 * w) < p₀.2 →
        ∀ {γ : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ →
        Tendsto γ atTop (𝓝 model3C₂)) ∧
          ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₁) ∧
    (∀ {ξ : ℝ}, 0 < ξ →
      (1 + w < ξ → model6N₃.1 = 0 ∧ 1 - model6N₃.1 = 1 ∧
        model6Decel w ξ model6N₃.1 = (1 + 3 * w) / 2 ∧
        (model6Decel w ξ model6N₃.1 < 0 ↔ w < -(1 / 3)) ∧
        ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ)
          (Ico (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) model6N₃) ∧
      (ξ < 1 + w → model6N₄.1 = 1 ∧ 1 - model6N₄.1 = 0 ∧
        model6Decel w ξ model6N₄.1 = 3 * ξ / 2 - 1 ∧
        (model6Decel w ξ model6N₄.1 < 0 ↔ ξ < 2 / 3) ∧
        ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ)
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) model6N₄)) ∧
    (model7S₃.1 = 1 ∧ model7Decel w model7S₃ = -1 ∧
      ODE.IsLocallyAsymptoticallyStable (model7RegPos w) model7S₃ ∧ model7S₄.1 = 0 ∧
      model7Decel w model7S₄ = (1 + 3 * w) / 2 ∧
      ODE.IsLocallyAsymptoticallyStable (model7RegNeg w) model7S₄) := by
  refine ⟨fun {α γ μ} hα hγ hμ ↦ ?_, fun {Γ₀} _ hΓ3 ↦ ?_, fun {β} hβ ↦ ?_,
    fun {ξ} hξ ↦ ?_, ?_⟩
  · have hd1 := model1_table1_decel_values (w := w) (x_c := 0) (z_c := 0) hα zero_ne_one
    have hd4 := model4_table4_decel_values (w := w) (x_c := 0) (z_c := 0) hγ zero_ne_one
    have hd5 := model5_table5_decel_values (w := w) (x_c := 0) (z_c := 0) hμ zero_ne_one
    exact ⟨⟨hd1.2.2.2.2.1, model1_A₄_isGloballyAsymptoticallyStableIn hw1 hα⟩,
      ⟨hd4.2.2.2.2.1, set_Ioc_prod_Ioo ▸ model4_D₄_isGloballyAsymptoticallyStableIn hw1 hγ⟩,
      ⟨hd5.2.2.2.2.1, model5_E₄_isGloballyAsymptoticallyStableIn hw1 hμ⟩⟩
  · have hp2 := model2_params_B₂ w Γ₀
    have hp3 := model2_params_B₃ w Γ₀
    exact ⟨fun hsum ↦ ⟨hp2.2.1, hp2.1, hp2.2.2.1, hp2.2.2.2,
        model2B₂_isLocallyAsymptoticallyStable hsum hw1,
        fun {p₀} hp₀ {γ} hγ ↦ model2_globalAttractor_B₂ hsum hw1 hp₀ hγ⟩,
      fun hsum ↦ ⟨hp3.2.1, hp3.1, hp3.2.2.1, model2B₃_isLocallyAsymptoticallyStable hsum hΓ3,
        fun {p₀} hp₀ {γ} hγ ↦ model2_globalAttractor_B₃ hsum hΓ3 hp₀ hγ⟩⟩
  · have hp2 := model3_params_C₂ w β
    exact ⟨hp2.2.1, hp2.1, hp2.2.2.1, hp2.2.2.2, model3_C₂_isLocallyAsymptoticallyStable hw1 hw0 β,
      fun {p₀} hp₀ hx₀ hz₀ {γ} hγ ↦
        model3_neg_unit_interval_C₂_basin_tendsto hw1 hw0 hβ hp₀ hx₀ hz₀ hγ,
      model3_C₁_isLocallyAsymptoticallyStable w hβ⟩
  · have hp6 := model6_table6_pos_params (w := w) (x_c := 0) (z_c := 0) hξ le_rfl zero_le_one
    exact ⟨fun hlt ↦ ⟨hp6.2.2.1.2.1, hp6.2.2.1.1, hp6.2.2.1.2.2.1, hp6.2.2.1.2.2.2,
        model6_N₃_isGloballyAsymptoticallyStableIn hξ hlt hw1⟩,
      fun hlt ↦ ⟨hp6.2.2.2.1.2.1, hp6.2.2.2.1.1, hp6.2.2.2.1.2.2.1, hp6.2.2.2.1.2.2.2,
        model6_N₄_isGloballyAsymptoticallyStableIn hξ hlt⟩⟩
  · have hd7 := model7_table7_decel_values (w := w) (x_c := 1) (z_c := 0)
      one_ne_zero (by norm_num) zero_le_one
    have hn7 := model7_table7_densities 1 0
    exact ⟨hn7.2.2.1.2, hd7.2.2.2.1, model7_S₃_isLocallyAsymptoticallyStable hw1,
      hn7.2.2.2.1.2, hd7.2.2.2.2.1, model7_S₄_isLocallyAsymptoticallyStable hw1⟩

/-- Section 4.2 synthesis for `w = -1` scaling lines `A₆, D₆, E₆, S₆`, DE-dominated `w = -1`
attractors, and Appendix A phantom scaling line `F₇` (`3w + β = 0, β > 1`). -/
theorem summary_lambda_coincidence_regime :
    (∀ {α γ μ : ℝ}, 0 < α → 0 < γ → 0 < μ →
      (∀ x_c ∈ Ioo (0 : ℝ) 1,
        ((model1A₆ α x_c).1 = x_c ∧ 1 - (model1A₆ α x_c).1 = 1 - x_c ∧
          model1Decel (-1) α (model1A₆ α x_c).1 (model1A₆ α x_c).2 = -1 ∧
          ODE.IsLyapunovStable (model1Reg (-1) α) (model1A₆ α x_c)) ∧
        ((model4D₆ γ x_c).1 = x_c ∧ 1 - (model4D₆ γ x_c).1 = 1 - x_c ∧
          model4Decel (-1) γ (model4D₆ γ x_c).1 (model4D₆ γ x_c).2 = -1 ∧
          ODE.IsLyapunovStable (model4Reg (-1) γ) (model4D₆ γ x_c)) ∧
        ((model5E₆ μ x_c).1 = x_c ∧ 1 - (model5E₆ μ x_c).1 = 1 - x_c ∧
          model5Decel (-1) μ (model5E₆ μ x_c).1 (model5E₆ μ x_c).2 = -1 ∧
          ODE.IsLyapunovStable (model5Reg (-1) μ) (model5E₆ μ x_c))) ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → 3 / α < model1Separatrix p₀ →
        ∀ {s : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model1Reg (-1) α) univ p₀ s →
        ∃ x_c ∈ Ioo (0 : ℝ) 1, Tendsto s atTop (𝓝 (model1A₆ α x_c))) ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → Real.sqrt (3 / γ) < model4Separatrix p₀ →
        ∀ {s : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model4Reg (-1) γ) univ p₀ s →
        ∃ x_c ∈ Ioo (0 : ℝ) 1, Tendsto s atTop (𝓝 (model4D₆ γ x_c))) ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → (3 / μ) ^ (1 / 3 : ℝ) < model5Separatrix p₀ →
        ∀ {s : ℝ → ℝ × ℝ}, ODE.IsGlobalForwardODESol (model5Reg (-1) μ) univ p₀ s →
        ∃ x_c ∈ Ioo (0 : ℝ) 1, Tendsto s atTop (𝓝 (model5E₆ μ x_c)))) ∧
    (∀ {Γ₀ β ξ x_c : ℝ}, 0 < Γ₀ → Γ₀ < 3 → 0 < β → 0 < ξ → x_c ∈ Ioo (0 : ℝ) 1 →
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {s : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model2RHS (-1) Γ₀) univ p₀ s →
        ∃ z_c ∈ Ioo (0 : ℝ) 1, Tendsto s atTop (𝓝 (model2B₄ z_c))) ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → β / (β + 3) < p₀.2 → ∀ {s : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model3Reg (-1) β) univ p₀ s →
        ∃ z_c ∈ Ioo (β / (β + 3)) 1, Tendsto s atTop (𝓝 (model3C₅ z_c))) ∧
      (∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {s : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model6RHS (-1) ξ) univ p₀ s →
        ∃ z_c ∈ Ioo (0 : ℝ) 1, Tendsto s atTop (𝓝 (model6N₅ z_c))) ∧
      ((model7S₆ x_c).1 = x_c ∧ 1 - (model7S₆ x_c).1 = 1 - x_c ∧
        model7Decel (-1) (model7S₆ x_c) = -1 ∧
        ODE.IsLyapunovStable (model7RegPos (-1)) (model7S₆ x_c))) ∧
    (∀ {w α β x_c : ℝ}, 3 * w + β = 0 → 1 < β → x_c ∈ Ioo (0 : ℝ) 1 →
      (model8F₇ x_c).1 = x_c ∧ 1 - (model8F₇ x_c).1 = 1 - x_c ∧
      model8Decel w α β (model8F₇ x_c).1 (model8F₇ x_c).2 = (1 - β) / 2 ∧
      model8Decel w α β (model8F₇ x_c).1 (model8F₇ x_c).2 < 0 ∧
      (3 < β → IsLyapunovStable (model8Reg w α β) (model8F₇ x_c))) := by
  refine ⟨fun {α γ μ} hα hγ hμ ↦ ⟨fun x_c hx_c ↦ ?_, fun {p₀} hp₀ hab {s} hsol ↦ ?_,
      fun {p₀} hp₀ hab {s} hsol ↦ ?_, fun {p₀} hp₀ hab {s} hsol ↦ ?_⟩,
    fun {Γ₀ β ξ x_c} _ hΓ3 hβ hξ hx_c ↦ ⟨fun {p₀} hp₀ {s} hsol ↦ ?_,
      fun {p₀} hp₀ hz {s} hsol ↦ ?_, fun {p₀} hp₀ {s} hsol ↦ ?_, ?_⟩,
    fun {w α β x_c} h3w hβ1 _ ↦ ?_⟩
  · have hd1 := model1_table1_decel_values (w := -1) (x_c := x_c) (z_c := 0) hα zero_ne_one
    have hd4 := model4_table4_decel_values (w := -1) (x_c := x_c) (z_c := 0) hγ zero_ne_one
    have hd5 := model5_table5_decel_values (w := -1) (x_c := x_c) (z_c := 0) hμ zero_ne_one
    exact ⟨⟨by simp [model1A₆_apply], by simp [model1A₆_apply], hd1.2.2.2.2.2.2.1,
        model1_A₆_isLyapunovStable hα hx_c.1⟩,
      ⟨by simp [model4D₆_apply], by simp [model4D₆_apply], hd4.2.2.2.2.2.2.1,
        model4_D₆_isLyapunovStable hγ hx_c.1⟩,
      ⟨by simp [model5E₆_apply], by simp [model5E₆_apply], hd5.2.2.2.2.2.2.1,
        model5_E₆_isLyapunovStable hμ hx_c.1⟩⟩
  · have hp' := mem_interiorUnitSquare_iff.mp hp₀
    obtain ⟨h1, h2, h3⟩ := model1_tendsto_A₆_of_above_separatrix hα
      ⟨⟨hp'.1, hp'.2.1⟩, ⟨hp'.2.2.1, hp'.2.2.2⟩⟩ hab hsol
    exact ⟨_, ⟨h1, h2⟩, h3⟩
  · have hp' := mem_interiorUnitSquare_iff.mp hp₀
    have hsq : 3 / γ < model4Separatrix p₀ ^ 2 := by
      have hm := mul_self_lt_mul_self (Real.sqrt_nonneg (3 / γ)) hab
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hm
    have hγΦ : 3 < γ * model4Separatrix p₀ ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hsq hγ; rwa [mul_div_cancel₀ _ hγ.ne'] at hm
    have h3pos : 0 < 3 / (γ * model4Separatrix p₀ ^ 2) := by positivity
    have h3lt : 3 / (γ * model4Separatrix p₀ ^ 2) < 1 := (div_lt_one (by positivity)).mpr hγΦ
    exact ⟨1 - 3 / (γ * model4Separatrix p₀ ^ 2), ⟨sub_pos.mpr h3lt, sub_lt_self 1 h3pos⟩,
      model4_tendsto_D₆_of_above_separatrix hγ hp'.1 hp'.2.1 hp'.2.2.1.le hp'.2.2.2 hab hsol⟩
  · have hp' := mem_interiorUnitSquare_iff.mp hp₀
    obtain ⟨h1, h2, h3⟩ := model5_tendsto_E₆_of_above_separatrix hμ
      ⟨⟨hp'.1, hp'.2.1⟩, ⟨hp'.2.2.1, hp'.2.2.2⟩⟩ hab hsol
    exact ⟨_, ⟨h1, h2⟩, h3⟩
  · obtain ⟨_, _, hz_mem, _, hlim⟩ := model2_converge_B₄_of_w_eq_neg_one hΓ3 hp₀ hsol
    exact ⟨_, hz_mem, hlim⟩
  · have hp' := mem_interiorUnitSquare_iff.mp hp₀
    obtain ⟨_, z_c, hz_mem, _, hlim⟩ := model3_neg_one_above_zstar_invariant_and_tendsto_C₅
      hβ (interiorUnitSquare_subset_unitSquare hp₀) hp'.2.1 hz hp'.2.2.2 hsol
    exact ⟨z_c, hz_mem, hlim⟩
  · obtain ⟨_, hz_mem, _, hlim⟩ := model6_converge_N₅_of_w_eq_neg_one hξ hp₀ hsol
    exact ⟨_, hz_mem, hlim⟩
  · have hd7 := model7_table7_decel_values (w := -1) (x_c := x_c) (z_c := 0)
      hx_c.1.ne' (by norm_num) hx_c.1.le
    exact ⟨by simp [model7S₆_apply], by simp [model7S₆_apply], hd7.2.2.2.2.2.2.2.1,
      model7_S₆_isLyapunovStable hx_c.1⟩
  · have hq8 : model8Decel w α β (model8F₇ x_c).1 (model8F₇ x_c).2 = (1 - β) / 2 := by
      simp [model8F₇_apply, model8Decel_apply, show β = -3 * w by linarith]; ring
    exact ⟨by simp [model8F₇_apply], by simp [model8F₇_apply], hq8, by linarith, fun hβ3 ↦
      (model8_table8_stability w α β x_c 0).2.2.2.2.2.2.2.2.2.2.2.2.1 h3w (by linarith)⟩

/-- Section 4.2 synthesis (`w < -1`): DE-dominated phantom attractors (`A₀, B₀, D₀, E₀, N₁, S₁,`
`F₀, G₀`) vs Model 3's DM-dominated super-accelerating attractor `C₁` (`q → -∞`). -/
theorem summary_phantom_regime {w : ℝ} (hw : w < -1) :
    (∀ {α γ μ ξ : ℝ}, 0 < α → 0 < γ → 0 < μ → 0 < ξ →
      (model1A₀.1 = 0 ∧ 1 - model1A₀.1 = 1 ∧
        model1Decel w α model1A₀.1 model1A₀.2 = (1 + 3 * w) / 2 ∧
        model1Decel w α model1A₀.1 model1A₀.2 < -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model1Reg w α)
          (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model1A₀) ∧
      (model4D₀.1 = 0 ∧ 1 - model4D₀.1 = 1 ∧
        model4Decel w γ model4D₀.1 model4D₀.2 = (1 + 3 * w) / 2 ∧
        model4Decel w γ model4D₀.1 model4D₀.2 < -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model4Reg w γ)
          (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model4D₀) ∧
      (model5E₀.1 = 0 ∧ 1 - model5E₀.1 = 1 ∧
        model5Decel w μ model5E₀.1 model5E₀.2 = (1 + 3 * w) / 2 ∧
        model5Decel w μ model5E₀.1 model5E₀.2 < -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model5Reg w μ)
          (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model5E₀) ∧
      (model6N₁.1 = 0 ∧ 1 - model6N₁.1 = 1 ∧ model6Decel w ξ model6N₁.1 = (1 + 3 * w) / 2 ∧
        model6Decel w ξ model6N₁.1 < -1 ∧
        ODE.IsGloballyAsymptoticallyStableIn (model6RHS w ξ)
          (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model6N₁) ∧
      (model7S₁.1 = 0 ∧ 1 - model7S₁.1 = 1 ∧ model7Decel w model7S₁ = (1 + 3 * w) / 2 ∧
        model7Decel w model7S₁ < -1 ∧
        ODE.IsLocallyAsymptoticallyStable (model7RegPos w) model7S₁)) ∧
    (∀ {Γ₀ : ℝ}, 3 * w + Γ₀ < 0 → model2B₀.1 = 0 ∧ 1 - model2B₀.1 = 1 ∧
      model2Decel w Γ₀ model2B₀.1 = (1 + 3 * w) / 2 ∧ model2Decel w Γ₀ model2B₀.1 < -1 ∧
      ODE.IsLocallyAsymptoticallyStable (model2RHS w Γ₀) model2B₀ ∧
      ∀ {p₀ : ℝ × ℝ}, p₀ ∈ interiorUnitSquare → ∀ {γ : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model2RHS w Γ₀) univ p₀ γ → Tendsto γ atTop (𝓝 model2B₀)) ∧
    (∀ {α β μ : ℝ}, IsLocallyAsymptoticallyStable (model9Reg w α μ) model9G₀ ∧
      (3 * w + β < 0 → IsLocallyAsymptoticallyStable (model8Reg w α β) model8F₀)) ∧
    (∀ {β : ℝ}, 0 < β →
      ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₀ ∧
      ¬ ODE.IsLyapunovStableIn (model3Reg w β) unitSquare model3C₂ ∧
      model3C₁.1 = 1 ∧ 1 - model3C₁.1 = 0 ∧
      Tendsto (fun z : ℝ ↦ model3Decel w β 1 z) (𝓝[>] 0) atBot ∧
      ODE.IsLocallyAsymptoticallyStable (model3Reg w β) model3C₁ ∧
      ∀ {p₀ : ℝ × ℝ}, p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ × ℝ},
        ODE.IsGlobalForwardODESol (model3Reg w β) univ p₀ γ → Tendsto γ atTop (𝓝 model3C₁)) := by
  have hdom4 : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1} =
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext p; simp [Set.mem_prod, Set.mem_Ico, and_assoc]
  refine ⟨fun {α γ μ ξ} hα hγ hμ hξ ↦ ?_, fun {Γ₀} hsum ↦ ?_,
    fun {α β μ} ↦ ⟨(model9_table8_stability w α μ 0 0).1 hw,
      fun hsum ↦ (model8_table8_stability w α β 0 0).1 hsum hw⟩, fun {β} hβ ↦ ?_⟩
  · have hd1 := model1_table1_decel_values (w := w) (x_c := 0) (z_c := 0) hα zero_ne_one
    have hd4 := model4_table4_decel_values (w := w) (x_c := 0) (z_c := 0) hγ zero_ne_one
    have hd5 := model5_table5_decel_values (w := w) (x_c := 0) (z_c := 0) hμ zero_ne_one
    have hd6 := model6_table6_pos_params (w := w) (x_c := 0) (z_c := 0) hξ le_rfl zero_le_one
    have hd7 := model7_table7_decel_values (w := w) (x_c := 1) (z_c := 0)
      one_ne_zero (by norm_num) zero_le_one
    have hn7 := model7_table7_densities 1 0
    exact ⟨⟨by simp [model1A₀_def], by simp [model1A₀_def], hd1.1, by linarith [hd1.1],
        model1_A₀_isGloballyAsymptoticallyStableIn hw hα⟩,
      ⟨by simp [model4D₀_def], by simp [model4D₀_def], hd4.1, by linarith [hd4.1],
        hdom4 ▸ model4_D₀_isGloballyAsymptoticallyStableIn hw hγ⟩,
      ⟨by simp [model5E₀_def], by simp [model5E₀_def], hd5.1, by linarith [hd5.1],
        model5_E₀_isGloballyAsymptoticallyStableIn hw hμ⟩,
      ⟨hd6.1.2.1, hd6.1.1, hd6.1.2.2.1, by linarith [hd6.1.2.2.1],
        model6_N₁_isGloballyAsymptoticallyStableIn hξ (by linarith) hw⟩,
      ⟨hn7.1.2, hn7.1.1, hd7.1, by linarith [hd7.1], model7_S₁_isLocallyAsymptoticallyStable hw⟩⟩
  · have hp2 := model2_params_B₀ w Γ₀
    exact ⟨hp2.2.1, hp2.1, hp2.2.2.1, by linarith [hp2.2.2.1],
      model2B₀_isLocallyAsymptoticallyStable hsum hw,
      fun {p₀} hp₀ {γ} hγ ↦ model2_globalAttractor_B₀ hsum hw hp₀ hγ⟩
  · have hp1 := model3_params_C₁ w hβ
    refine ⟨model3_C₀_not_isLyapunovStableIn w hβ, model3_C₂_not_isLyapunovStableIn_of_lt hw β,
      hp1.2.1, hp1.1, hp1.2.2, model3_C₁_isLocallyAsymptoticallyStable w hβ,
      fun {p₀} hp₀ {γ} hγ ↦ ?_⟩
    have hp_sq : p₀ ∈ unitSquare :=
      mem_unitSquare_iff.mpr ⟨hp₀.1.1.le, hp₀.1.2.le, hp₀.2.1, hp₀.2.2.le⟩
    exact model3_lt_neg_one_global_tendsto_C₁ hw hβ hp_sq hp₀.1.1 hp₀.1.2 hp₀.2.2 hγ

/-! ### 3. Unified Source Discrepancies Registry and Regime Non-Vacuity -/

/-- Unified registry bundling verified source discrepancies across Models 1, 4, 6, 8, and 9. -/
theorem summary_paper_errata :
    (∀ {α : ℝ}, 0 < α → ¬ ODE.IsLyapunovStableIn (model1Reg 0 α) unitSquare model1A₃ ∧
      ¬ ODE.IsGloballyAsymptoticallyStableIn (model1Reg 0 α) unitSquare model1A₃) ∧
    (∀ {γ : ℝ}, 0 < γ → 1 / Real.sqrt (γ / 3) ≠ model4Z₄ γ ∧
      (γ < 3 → 1 < 1 / Real.sqrt (γ / 3)) ∧ (let z_prose := 1 / Real.sqrt (γ / 3);
        z_prose ≠ Real.sqrt (3 / γ) * (1 - z_prose) * Real.sqrt (1 - 0)) ∧
      model4Z₄ γ = Real.sqrt (3 / γ) * (1 - model4Z₄ γ) * Real.sqrt (1 - 0)) ∧
    (let proseDecel : ℝ → ℝ → ℝ → ℝ := fun w ξ x ↦
      (ξ + 2 * (ξ - 1) * x + 3 * w * (1 - x)) / (2 * (ξ - (ξ - 1) * x));
      proseDecel 1 2 0 = 5 / 4 ∧ model6Decel 1 2 0 = 2 ∧
      proseDecel 1 2 0 ≠ model6Decel 1 2 0) ∧
    ((1 - model6P₁.1 = 1 ∧ model6P₁.1 = 0) ∧ (1 - model6P₃.1 = 1 ∧ model6P₃.1 = 0) ∧
      (1 - model6P₂.1 = 0 ∧ model6P₂.1 = 1) ∧ (1 - model6P₄.1 = 0 ∧ model6P₄.1 = 1)) ∧
    (∀ {ξ : ℝ}, ξ < 0 → model6P₃ ≠ (1, 1) ∧ model6P₃ ∉ model6RightDomain ξ ∧
      model6P₄ = (1, 1) ∧ model6P₄ ∈ model6RightDomain ξ) ∧
    ((∀ w ξ : ℝ, ξ < 0 → ξ < 1 + w →
        ODE.IsLocallyAsymptoticallyStable (model6RegRight w ξ) model6P₂ ∧
        3 * (1 + w - ξ) / (ξ - 1) < 0 ∧ 0 < 3 * ξ / (2 * (ξ - 1)) ∧
        ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₄) ∧
      (∀ w ξ : ℝ, ξ < 0 → 1 + w < ξ →
        0 < 3 * (1 + w - ξ) / (ξ - 1) ∧ 3 * ξ / (2 * (1 - ξ)) < 0 ∧
        ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₂ ∧
        0 < 3 * ξ / (2 * (ξ - 1)) ∧
        ¬ ODE.IsLyapunovStableIn (model6RegRight w ξ) (model6RightDomain ξ) model6P₄) ∧
      (let w₀ : ℝ := 1 / 10; let ξ₀ : ℝ := -(7 / 10);
        ξ₀ < 0 ∧ ξ₀ < 1 + w₀ ∧ ¬ w₀ < -1 ∧
        ODE.IsLocallyAsymptoticallyStable (model6RegRight w₀ ξ₀) model6P₂)) ∧
    (∀ α β : ℝ, (∀ w : ℝ, model8Decel w α β model8F₀.1 model8F₀.2 < 0 ↔ w < -(1 / 3)) ∧
      (-(1 : ℝ) < -(1 / 2) ∧ model8Decel (-(1 / 2)) α β model8F₀.1 model8F₀.2 = -(1 / 4) ∧
        model8Decel (-(1 / 2)) α β model8F₀.1 model8F₀.2 < 0)) ∧
    ((∀ {α β z_c : ℝ}, 0 < β - 3 + (3 - β + α) * z_c → z_c ∈ Icc 0 1 →
        ¬ IsLyapunovStableIn (model8Reg (-1) α β) unitSquare (model8F₅ z_c)) ∧
      (∀ {α β z_c : ℝ}, β - 3 + (3 - β + α) * z_c < 0 →
        IsLyapunovStable (model8Reg (-1) α β) (model8F₅ z_c)) ∧
      (0 < (1 : ℝ) - 3 + (3 - 1 + 1) * 1 ∧
        ¬ IsLyapunovStableIn (model8Reg (-1) 1 1) unitSquare (model8F₅ 1)) ∧
      ((1 : ℝ) - 3 + (3 - 1 + 1) * 0 < 0 ∧ IsLyapunovStable (model8Reg (-1) 1 1) (model8F₅ 0))) ∧
    (∀ {α x_c : ℝ}, 0 < α → 0 ≤ x_c → x_c < 1 → model8F₆ α 3 x_c = (x_c, 0) ∧
      model8Reg (-1) α 3 (model8F₆ α 3 x_c) = 0 ∧
      ¬ IsLyapunovStableIn (model8Reg (-1) α 3) unitSquare (model8F₆ α 3 x_c)) ∧
    ((∀ {w α μ : ℝ}, 0 < α → 0 < μ → w < -1 →
        ¬ IsLyapunovStableIn (model9Reg w α μ) unitSquare (model9G₄ α μ) ∧
        ¬ IsLyapunovStable (model9Reg w α μ) (model9G₄ α μ)) ∧
      (¬ IsLyapunovStableIn (model9Reg (-2) 1 1) unitSquare (model9G₄ 1 1) ∧
        ¬ IsLyapunovStable (model9Reg (-2) 1 1) (model9G₄ 1 1))) ∧
    ((∀ {α μ z_c : ℝ}, 0 < α → 0 < μ → 0 ≤ z_c → z_c < model9Z₄ α μ →
        IsLyapunovStable (model9Reg (-1) α μ) (model9G₇ z_c)) ∧
      (∀ {α μ z_c : ℝ}, 0 < α → 0 < μ → model9Z₄ α μ < z_c → z_c ≤ 1 →
        ¬ IsLyapunovStableIn (model9Reg (-1) α μ) unitSquare (model9G₇ z_c)) ∧
      (0 < (3 : ℝ) + 1 - 1 ∧ (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < model9Z₄ 1 1 ∧
          IsLyapunovStable (model9Reg (-1) 1 1) (model9G₇ (1 / 2))) ∧
        (model9Z₄ 1 1 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧
          ¬ IsLyapunovStableIn (model9Reg (-1) 1 1) unitSquare (model9G₇ (3 / 4))))) :=
  ⟨fun hα ↦ model1_A₃_not_globallyStable_w_zero hα,
   fun hγ ↦ model4_separatrix_endpoint_erratum hγ,
   model6_paper_decel_erratum, model6_neg_prose_dominance_erratum,
   fun hξ ↦ model6_neg_prose_P3_typo_erratum hξ, model6_neg_prose_P4_stability_erratum,
   model8_F0_accel_erratum, model8_F5_stability_sign_erratum,
   fun hα hx0 hx1 ↦ model8_F6_boundary_beta3_erratum hα hx0 hx1,
   model9_G4_always_stable_erratum, model9_G7_stability_condition_erratum⟩

/-- Non-vacuity witness theorem: rational parameters inhabit every regime (`w > 0`, `w = 0`,
`-1 < w < 0`, `w = -1`, `w < -1`, and phantom scaling `3w + β = 0, β > 3`). -/
theorem summary_cosmological_regimes_nonempty :
    (∃ w α β γ μ Γ₀ ξ : ℝ, 0 < w ∧ 0 < α ∧ 0 < β ∧ β < 3 ∧ 0 < γ ∧ 0 < μ ∧
      1 < Γ₀ ∧ Γ₀ < 3 ∧ 0 < ξ ∧ ξ < min (1 + w) (2 / 3)) ∧
    (∃ α β γ μ Γ₀ ξ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < μ ∧
      1 < Γ₀ ∧ Γ₀ < 3 ∧ 0 < ξ ∧ ξ < min (1 + (0 : ℝ)) (2 / 3)) ∧
    (∃ w α β γ μ Γ₀₁ Γ₀₂ ξ₁ ξ₂ : ℝ, -1 < w ∧ w < 0 ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < μ ∧
      0 < Γ₀₁ ∧ Γ₀₁ < 3 ∧ 3 * w + Γ₀₁ < 0 ∧ 0 < Γ₀₂ ∧ Γ₀₂ < 3 ∧ 0 < 3 * w + Γ₀₂ ∧
      1 + w < ξ₁ ∧ 0 < ξ₂ ∧ ξ₂ < 1 + w) ∧
    (∃ w α β γ μ Γ₀ ξ x_c : ℝ, w < -1 ∧ 0 < α ∧ 0 < β ∧ 3 < β ∧ 3 * w + β = 0 ∧
      0 < γ ∧ 0 < μ ∧ 3 * w + Γ₀ < 0 ∧ 0 < ξ ∧ x_c ∈ Ioo (0 : ℝ) 1) := by
  refine ⟨⟨1 / 3, 1, 2, 1, 1, 2, 1 / 2, by norm_num⟩, ⟨1, 1, 1, 1, 2, 1 / 2, by norm_num⟩,
    ⟨-(1 / 2), 1, 1, 1, 1, 1, 2, 1, 1 / 4, by norm_num⟩,
    ⟨-2, 1, 6, 1, 1, 1, 1, 1 / 2, by norm_num⟩⟩

/-! ### 4. Appendix A Models 10–13 Synthesis, Errata Registry, and Regime Non-Vacuity -/

/-- Section 4 and Appendix A synthesis (`Main_Rev.tex:982, 1040-1209`) for Models 10–13:
attractors `I₁, I₄+, I₅+` (Model 10), `J₁, J₂, J₃` and quintessence coincidence-solving scaling
line `J₇` (`β + 3w = 0, 1 < β < 3`, Model 11), `L₀, L₁, L₄` and phantom scaling line `L₇`
(`3w + β = 0, w < -1`, Model 12), and `M₁, M₄+, M₅+, M₆` (Model 13). -/
theorem summary_appendix_models_synthesis :
    (∀ {w α γ x_c : ℝ}, 0 < α → 0 < γ →
      IsLocallyAsymptoticallyStable (model10Reg w α γ) model10I₁ ∧
      Tendsto (fun z ↦ model10Decel w α γ 1 z) (𝓝[>] 0) atBot ∧
      (4 * α * γ < 9 → -1 < w →
        model10Decel w α γ (model10I₄Plus α γ).1 (model10I₄Plus α γ).2 = -1 ∧
        IsLocallyAsymptoticallyStable (model10Reg w α γ) (model10I₄Plus α γ)) ∧
      (4 * α * γ < 9 → 0 < x_c →
        IsLyapunovStable (model10Reg (-1) α γ) (model10I₅Plus α γ x_c))) ∧
    (∀ {w β γ x_c : ℝ}, 0 < γ →
      IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₁ ∧
      (3 * w + β < 0 → -1 < w →
        IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₂) ∧
      (0 < 3 * w + β → β < 3 →
        IsLocallyAsymptoticallyStable (model11Reg w β γ) model11J₃) ∧
      (β + 3 * w = 0 → -1 < w → w < -(1 / 3) → x_c ∈ Ioo (0 : ℝ) 1 →
        1 < β ∧ β < 3 ∧
        (model11J₇ x_c).1 = x_c ∧ 1 - (model11J₇ x_c).1 = 1 - x_c ∧
        model11Decel w β γ (model11J₇ x_c).1 (model11J₇ x_c).2 = (1 - β) / 2 ∧
        model11Decel w β γ (model11J₇ x_c).1 (model11J₇ x_c).2 < 0 ∧
        IsLyapunovStable (model11Reg w β γ) (model11J₇ x_c))) ∧
    (∀ {w β μ x_c : ℝ}, 0 < μ →
      (3 * w + β < 0 → w < -1 → IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₀) ∧
      (0 < 3 * w + β → 3 < β → IsLocallyAsymptoticallyStable (model12Reg w β μ) model12L₁) ∧
      (β < 3 → -1 < w →
        model12Decel w β μ (model12L₄ β μ).1 (model12L₄ β μ).2 = -1 ∧
        IsLocallyAsymptoticallyStable (model12Reg w β μ) (model12L₄ β μ)) ∧
      (3 * w + β = 0 → w < -1 → x_c ∈ Ioo (0 : ℝ) 1 →
        3 < β ∧ (model12L₇ x_c).1 = x_c ∧ 1 - (model12L₇ x_c).1 = 1 - x_c ∧
        model12Decel w β μ (model12L₇ x_c).1 (model12L₇ x_c).2 = (1 - β) / 2 ∧
        model12Decel w β μ (model12L₇ x_c).1 (model12L₇ x_c).2 < 0 ∧
        IsLyapunovStable (model12Reg w β μ) (model12L₇ x_c))) ∧
    (∀ {w α β γ x_c z_c : ℝ}, 0 < α → 0 < γ →
      IsLocallyAsymptoticallyStable (model13Reg w α β γ) model13M₁ ∧
      Tendsto (fun z ↦ model13Decel w α β γ 1 z) (𝓝[>] 0) atBot ∧
      (β < 3 → 4 * α * γ < (3 - β) ^ 2 → -1 < w →
        model13Decel w α β γ (model13M₄Plus α β γ).1 (model13M₄Plus α β γ).2 = -1 ∧
        IsLocallyAsymptoticallyStable (model13Reg w α β γ) (model13M₄Plus α β γ)) ∧
      (β < 3 → 4 * α * γ < (3 - β) ^ 2 → 0 < x_c →
        IsLyapunovStable (model13Reg (-1) α β γ) (model13M₅Plus α β γ x_c)) ∧
      (β < 3 → 4 * α * γ < (3 - β) ^ 2 →
        model13Z₄Minus α β γ < z_c → z_c < model13Z₄Plus α β γ →
        IsLyapunovStable (model13Reg (-1) α β γ) (model13M₆ z_c))) := by
  refine ⟨fun {w α γ x_c} hα hγ ↦ ?_, fun {w β γ x_c} hγ ↦ ?_,
    fun {w β μ x_c} hμ ↦ ?_, fun {w α β γ x_c z_c} hα hγ ↦ ?_⟩
  · have st := model10_table8_stability w α γ x_c 0
    exact ⟨st.2.1 hγ, model10Decel_model10I₁_tendsto_atBot hγ,
      fun hΔ hw ↦ ⟨(model10_table8_params (x_c := 0) (z_c := 0) hα hγ).1.2.2.2.2.1 hΔ.le,
        st.2.2.2.2.1 hα hγ hΔ hw⟩,
      fun hΔ hx ↦ st.2.2.2.2.2.2.2.1 hα hγ hΔ hx⟩
  · have st := model11_table9_stability w β γ x_c 0
    refine ⟨st.2.1 hγ, st.2.2.1, st.2.2.2.2.2.1, fun h3w hw1 hw3 _ ↦ ?_⟩
    have hβ1 : 1 < β := by linarith
    have hβ3 : β < 3 := by linarith
    have hp := (model11_table9_params (w := w) (x_c := x_c) (z_c := 0) hγ).1.2.2.2.2.2.2.2.2.2
      h3w
    exact ⟨hβ1, hβ3, by simp [model11J₇_def], by simp [model11J₇_def], hp.1, by linarith [hp.1],
      st.2.2.2.2.2.2.2.2.2.2.2.1 h3w hβ3⟩
  · have st := model12_table9_stability w β μ x_c 0
    refine ⟨st.1, st.2.2.2.1, fun hβ hw ↦ ⟨?_, st.2.2.2.2.2.2.2.2.1 hβ hμ hw⟩, fun h3w hw _ ↦ ?_⟩
    · exact (model12_table9_params (w := w) (x_c := x_c) (z_c := 0) hμ).1.2.2.2.2.2.1 hβ.le
    have hβ3 : 3 < β := by linarith
    have hq12 := (model12_table9_params (w := w) (x_c := x_c) (z_c := 0)
      hμ).1.2.2.2.2.2.2.2.2 h3w
    exact ⟨hβ3, by simp [model12L₇_def], by simp [model12L₇_def], hq12.1, by linarith [hq12.1],
      st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3w hβ3⟩
  · have st := model13_table9_stability w α β γ x_c z_c
    exact ⟨st.2.1 hγ, model13Decel_model13M₁_tendsto_atBot hγ,
      fun hβ hΔ hw ↦
        ⟨(model13_table9_params (x_c := 0) (z_c := 0) hα hγ).1.2.2.2.2.1 hβ hΔ.le,
          st.2.2.2.2.1 hα hγ hβ hΔ hw⟩,
      fun hβ hΔ hx ↦ st.2.2.2.2.2.2.2.1 hα hγ hβ hΔ hx,
      fun hβ hΔ hz1 hz2 ↦ st.2.2.2.2.2.2.2.2.2.1 hα hγ hβ hΔ hz1 hz2⟩

/-- Unified registry bundling verified source discrepancies across Appendix A Models 10, 12,
and 13 (`Main_Rev.tex:1152-1153, 1184-1201`). -/
theorem summary_appendix_errata :
    ((∀ {α γ z_c : ℝ}, 0 < α → 0 < γ → 4 * α * γ < 9 →
        model10Z₄Minus α γ < z_c → z_c < model10Z₄Plus α γ →
        IsLyapunovStable (model10Reg (-1) α γ) (model10I₆ z_c)) ∧
      (∀ {α γ z_c : ℝ}, 0 < α → 0 < γ → 9 < 4 * α * γ → z_c ∈ Icc 0 1 →
        ¬ IsLyapunovStableIn (model10Reg (-1) α γ) unitSquare (model10I₆ z_c)) ∧
      (4 * (1 : ℝ) * 1 < 9 ∧ model10Z₄Minus 1 1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < model10Z₄Plus 1 1 ∧
        IsLyapunovStable (model10Reg (-1) 1 1) (model10I₆ (1 / 2)))) ∧
    (model12Z₄ 1 2 = 1 / 2 ∧
      (∀ w : ℝ, -1 < w → IsLocallyAsymptoticallyStable (model12Reg w 1 2) (model12L₄ 1 2)) ∧
      (∀ x_c : ℝ, 0 < x_c → IsLyapunovStable (model12Reg (-1) 1 2) (model12L₅ 1 2 x_c)) ∧
      (∀ {β μ z_c : ℝ}, 3 ≤ β → 0 < μ → z_c ∈ Icc 0 1 →
        ¬ IsLyapunovStableIn (model12Reg (-1) β μ) unitSquare (model12L₆ z_c))) ∧
    ((¬ IsLyapunovStableIn (model13Reg 0 1 1 1) unitSquare (model13M₄Plus 1 1 1) ∧
        ¬ IsLyapunovStableIn (model13Reg (-1) 1 1 1) unitSquare (model13M₅Plus 1 1 1 (1 / 2))) ∧
      ¬ IsLyapunovStableIn (model13Reg (-1) 1 1 2) unitSquare (model13M₆ (1 / 2)) ∧
      ¬ IsLyapunovStableIn (model13Reg (-1) 1 4 1) unitSquare (model13M₆ (1 / 2))) := by
  have e10 := model10_I6_upper_bound_erratum
  have e12a := model12_L4_L5_removable_singularity_erratum
  have e12b := model12_L6_ge_three_erratum
  have e13 := model13_degenerate_and_M6_erratum
  exact ⟨⟨e10.1, e10.2.2.1, e10.2.2.2.1⟩,
    ⟨e12a.1, e12a.2.2.1, e12a.2.2.2, e12b.1⟩,
    ⟨⟨e13.1.2.2.2.2.2.1, e13.1.2.2.2.2.2.2.2⟩, e13.2.1.2.2, e13.2.2.2.2⟩⟩

/-- Non-vacuity witness theorem for Appendix A Models 10–13 parameter regimes: distinct real
roots (`4αγ < 9`, `4αγ < (3 - β)²`), degenerate root (`4αγ = (3 - β)²`), quintessence scaling
(`β + 3w = 0, 1 < β < 3`), and removable singularity (`β + μ = 3`). -/
theorem summary_appendix_regimes_nonempty :
    (∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ 4 * α * γ < 9) ∧
    (∃ w β γ x_c : ℝ, 0 < γ ∧ β + 3 * w = 0 ∧ -1 < w ∧ w < -(1 / 3) ∧ x_c ∈ Ioo (0 : ℝ) 1) ∧
    (∃ β μ : ℝ, β < 3 ∧ 0 < μ ∧ β + μ = 3) ∧
    (∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧ β < 3 ∧ 4 * α * γ < (3 - β) ^ 2) ∧
    (∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧ β < 3 ∧ 4 * α * γ = (3 - β) ^ 2) := by
  refine ⟨⟨1, 1, by norm_num⟩, ⟨-(2 / 3), 2, 1, 1 / 2, by norm_num⟩,
    ⟨1, 2, by norm_num⟩, ⟨1, 0, 1, by norm_num⟩, ⟨1, 1, 1, by norm_num⟩⟩

end Papers.arxiv_2502_03256
