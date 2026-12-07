module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.ErrorAnalysis

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Budget-Constrained Selection of the Product-Bound Parameter `τ`

This module formalizes the optimization of the auxiliary parameter `τ` under a fixed
function-evaluation budget `M_max` (`arXiv:2501.15331v3`, Section 4): log-convexity and
monotone logarithmic derivative of `F_K(τ) = exp(K τ⁻¹) P_N(τ, d, γ)`, existence and uniqueness of
the minimizer `τ_0` (at `K = 4 e`) and `τ'_0` (at `K = 1`), comparison `1 / d < τ'_0 < τ_0`,
characterization of the feasible interval `[τ_1, τ_2]`, and optimality of `τ_* = max τ'_0 τ_1`
maximizing `N_*` over feasible parameters.

## Main declarations

- `Papers.arxiv_2501_15331.korobovExpProdObjective`,
  `Papers.arxiv_2501_15331.korobovExpProdLogDeriv`: objective `F_K(τ)` and scaled logarithmic
  derivative `τ (d/dτ) log F_K(τ)`.
- `Papers.arxiv_2501_15331.hasDerivAt_log_korobovExpProdObjective`,
  `Papers.arxiv_2501_15331.strictMonoOn_korobovExpProdLogDeriv`,
  `Papers.arxiv_2501_15331.existsUnique_korobovExpProdLogDeriv_eq_zero`: logarithmic derivative
  identity, strict monotonicity, and unique critical point `τ₀`.
- `Papers.arxiv_2501_15331.korobovExpProdMinTau`,
  `Papers.arxiv_2501_15331.korobovExpProdObjective_mono_and_min`,
  `Papers.arxiv_2501_15331.korobovExpProdMinTau_one_lt_four_exp`: global minimizer `τ₀`,
  piecewise monotonicity, and comparison `1 / d < τ'_0 < τ_0`.
- `Papers.arxiv_2501_15331.exists_korobovFeasibleInterval`,
  `Papers.arxiv_2501_15331.budget_tau_star_error_bound`: feasible interval `[τ_1, τ_2]`,
  `N_*`-maximality of `τ_* = max τ'_0 τ_1`, and budget-constrained high-probability error bound.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{rmk:choosingtau}`,
  `\label{eq:logderiative2}`.
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC

namespace Papers.arxiv_2501_15331

/-! ### 6. Budget-constrained selection of `τ` -/
/-- Exponential-product objective `F_K(τ) = exp(K τ⁻¹) * P_N(τ, d, γ)` (used in particular at
`K = 4 e` and `K = 1`). -/
@[expose] noncomputable def korobovExpProdObjective {d : ℕ} (K : ℝ) (N : ℕ) (α : ℝ)
    (γ : Fin d → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (K * τ⁻¹) * korobovProdFactor τ α γ (N : ℝ)
lemma korobovExpProdObjective_def {d : ℕ} (K : ℝ) (N : ℕ) (α : ℝ) (γ : Fin d → ℝ) (τ : ℝ) :
    korobovExpProdObjective K N α γ τ =
      Real.exp (K * τ⁻¹) * korobovProdFactor τ α γ (N : ℝ) := rfl
/-- Scaled logarithmic derivative `τ (d/dτ) log(exp(K τ⁻¹) P_N(τ, d, γ))`. -/
@[expose] noncomputable def korobovExpProdLogDeriv {d : ℕ} (K : ℝ) (N : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    (τ : ℝ) : ℝ :=
  -K / τ + ∑ j : Fin d, (2 * (γ j) ^ (1 / (2 * α)) * τ * Real.log (N : ℝ)) /
    (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)))
lemma korobovExpProdLogDeriv_def {d : ℕ} (K : ℝ) (N : ℕ) (α : ℝ) (γ : Fin d → ℝ) (τ : ℝ) :
    korobovExpProdLogDeriv K N α γ τ =
      -K / τ + ∑ j : Fin d, (2 * (γ j) ^ (1 / (2 * α)) * τ * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ))) := rfl
/-- Strict positivity of `korobovExpProdObjective K N α γ τ` for `1 ≤ N`, `0 ≤ τ`, `γ_j ≥ 0`. -/
theorem korobovExpProdObjective_pos {d N : ℕ} (K α : ℝ) {γ : Fin d → ℝ} {τ : ℝ}
    (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) :
    0 < korobovExpProdObjective K N α γ τ :=
  mul_pos (Real.exp_pos _) (korobovProdFactor_pos hτ hγ (by exact_mod_cast hN))
/-- Continuity of `korobovExpProdObjective K N α γ` on `Ioi 0`. -/
theorem continuousOn_korobovExpProdObjective {d N : ℕ} (K α : ℝ) (γ : Fin d → ℝ) :
    ContinuousOn (korobovExpProdObjective K N α γ) (Ioi 0) :=
  (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx))).mul
    (by simp_rw [korobovProdFactor_def]; exact continuousOn_finsetProd Finset.univ fun j _ ↦
      continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))))
/-- Exact logarithmic derivative identity for `korobovExpProdObjective K N α γ` when `2 ≤ N`,
`∀ j, 0 ≤ γ j`, and `0 < τ`. -/
theorem hasDerivAt_log_korobovExpProdObjective {d N : ℕ} (K α : ℝ) {γ : Fin d → ℝ}
    (hN : 2 ≤ N) (hγ : ∀ j, 0 ≤ γ j) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ Real.log (korobovExpProdObjective K N α γ t))
      (korobovExpProdLogDeriv K N α γ τ / τ) τ ∧
    τ * deriv (fun t ↦ Real.log (korobovExpProdObjective K N α γ t)) τ =
      korobovExpProdLogDeriv K N α γ τ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hfac_pos : ∀ j : Fin d, 0 < 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)) :=
    fun j ↦ by have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity
  have hd_inv : HasDerivAt (fun t : ℝ ↦ K * t⁻¹) (-K / τ ^ 2) τ :=
    ((hasDerivAt_inv hτ.ne').const_mul K).congr_deriv (by ring)
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin d,
        Real.log (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + t * Real.log (N : ℝ))))
      (∑ j : Fin d, (2 * (γ j) ^ (1 / (2 * α)) * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)))) τ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hinner : HasDerivAt
        (fun t : ℝ ↦ 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + t * Real.log (N : ℝ)))
        (2 * (γ j) ^ (1 / (2 * α)) * Real.log (N : ℝ)) τ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * Real.log (N : ℝ)) (Real.log (N : ℝ)) τ := by
        simpa using ((hasDerivAt_id' τ).mul_const (Real.log (N : ℝ))).const_add 1
      exact ((h1.const_mul (2 * (γ j) ^ (1 / (2 * α)))).const_add 1).congr_deriv (by ring)
    exact (hinner.log (hfac_pos j).ne').congr_deriv (by ring)
  have hd_aux := hd_inv.add hd_sum
  have hd_eq : (fun t : ℝ ↦ Real.log (korobovExpProdObjective K N α γ t)) =ᶠ[𝓝 τ]
      fun t : ℝ ↦ K * t⁻¹ + ∑ j : Fin d,
        Real.log (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + t * Real.log (N : ℝ))) := by
    filter_upwards [eventually_gt_nhds hτ] with t ht
    have hfac_t : ∀ j : Fin d,
        0 < 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + t * Real.log (N : ℝ)) :=
      fun j ↦ by have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity
    rw [korobovExpProdObjective_def, Real.log_mul (Real.exp_pos _).ne'
      (korobovProdFactor_pos ht.le hγ hN1).ne', Real.log_exp, korobovProdFactor_def,
      Real.log_prod fun j _ ↦ (hfac_t j).ne']
  have hd_main : HasDerivAt (fun t ↦ Real.log (korobovExpProdObjective K N α γ t))
      (korobovExpProdLogDeriv K N α γ τ / τ) τ := by
    refine (hd_aux.congr_of_eventuallyEq hd_eq).congr_deriv ?_
    rw [korobovExpProdLogDeriv_def, add_div, Finset.sum_div]
    congr 1
    · field_simp [hτ.ne']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hτ.ne', (hfac_pos j).ne']
  exact ⟨hd_main, by rw [hd_main.deriv, mul_div_cancel₀ _ hτ.ne']⟩

/-- Strict monotonicity of `τ ↦ korobovExpProdLogDeriv K N α γ τ` on `Ioi 0` when `1 ≤ d`,
`2 ≤ N`, `0 < K`, `γ_j > 0`. -/
theorem strictMonoOn_korobovExpProdLogDeriv {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {K α : ℝ} (hK : 0 < K) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    StrictMonoOn (korobovExpProdLogDeriv K N α γ) (Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hτ₁_pos : 0 < τ₁ := hτ₁
  have hτ₂_pos : 0 < τ₂ := hτ₂
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm1 : -K / τ₁ < -K / τ₂ := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hK hτ₁_pos hlt
  have hterm2 : ∀ j : Fin d,
      (2 * (γ j) ^ (1 / (2 * α)) * τ₁ * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₁ * Real.log (N : ℝ))) <
      (2 * (γ j) ^ (1 / (2 * α)) * τ₂ * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₂ * Real.log (N : ℝ))) := fun j ↦ by
    let c : ℝ := 2 * (γ j) ^ (1 / (2 * α)) * Real.log (N : ℝ)
    let a : ℝ := 1 + 2 * (γ j) ^ (1 / (2 * α))
    have hc : 0 < c := mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hγ j) _)) hlogN
    have ha : 0 < a := by have := Real.rpow_nonneg (hγ j).le (1 / (2 * α)); positivity
    have h1 : 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₁ * Real.log (N : ℝ)) = a + c * τ₁ := by
      dsimp only [a, c]; ring
    have h2 : 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₂ * Real.log (N : ℝ)) = a + c * τ₂ := by
      dsimp only [a, c]; ring
    rw [h1, h2, show 2 * (γ j) ^ (1 / (2 * α)) * τ₁ * Real.log (N : ℝ) = c * τ₁ by
        dsimp only [c]; ring,
      show 2 * (γ j) ^ (1 / (2 * α)) * τ₂ * Real.log (N : ℝ) = c * τ₂ by dsimp only [c]; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff_mul : (c * τ₂) * (a + c * τ₁) - (c * τ₁) * (a + c * τ₂) = c * a * (τ₂ - τ₁) := by
      ring
    have hpos_diff : 0 < c * a * (τ₂ - τ₁) := mul_pos (mul_pos hc ha) (sub_pos.mpr hlt)
    linarith [hdiff_mul]
  rw [korobovExpProdLogDeriv_def, korobovExpProdLogDeriv_def]
  exact add_lt_add hterm1 (Finset.sum_lt_sum (fun j _ ↦ (hterm2 j).le)
    ⟨⟨0, hd⟩, Finset.mem_univ _, hterm2 ⟨0, hd⟩⟩)

/-- Upper bound `korobovExpProdLogDeriv K N α γ τ < -K / τ + d` for `1 ≤ d`, `2 ≤ N`, `γ_j ≥ 0`,
`τ > 0`. -/
lemma korobovExpProdLogDeriv_lt_neg_div_add {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) (K α : ℝ)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) {τ : ℝ} (hτ : 0 < τ) :
    korobovExpProdLogDeriv K N α γ τ < -K / τ + (d : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hterm_lt : ∀ j : Fin d,
      (2 * (γ j) ^ (1 / (2 * α)) * τ * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ))) < 1 := fun j ↦ by
    have hb : 0 ≤ 2 * (γ j) ^ (1 / (2 * α)) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j) _)
    rw [div_lt_one (by positivity)]; nlinarith [Real.log_nonneg hN1]
  have hsum_lt : (∑ j : Fin d, (2 * (γ j) ^ (1 / (2 * α)) * τ * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)))) < (d : ℝ) :=
    (Finset.sum_lt_sum (fun j _ ↦ (hterm_lt j).le)
      ⟨⟨0, hd⟩, Finset.mem_univ _, hterm_lt ⟨0, hd⟩⟩).trans_eq (by simp)
  rw [korobovExpProdLogDeriv_def]
  exact add_lt_add_right hsum_lt (-K / τ)
/-- Continuity of `korobovExpProdLogDeriv K N α γ` on `Ioi 0`. -/
lemma continuousOn_korobovExpProdLogDeriv {d N : ℕ} (K α : ℝ) (γ : Fin d → ℝ)
    (hN : 1 ≤ N) (hγ : ∀ j, 0 ≤ γ j) :
    ContinuousOn (korobovExpProdLogDeriv K N α γ) (Ioi 0) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  unfold korobovExpProdLogDeriv
  refine (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx).add
    (continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.div
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))))
      fun t (ht : 0 < t) ↦ by
        have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity)
/-- Unique critical point `τ₀ > 0` of `korobovExpProdLogDeriv K N α γ`. -/
theorem existsUnique_korobovExpProdLogDeriv_eq_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {K α : ℝ} (hK : 0 < K) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    ∃! τ₀ : ℝ, 0 < τ₀ ∧ korobovExpProdLogDeriv K N α γ τ₀ = 0 := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmono := strictMonoOn_korobovExpProdLogDeriv hd hN hK (α := α) hγ
  have hcont := continuousOn_korobovExpProdLogDeriv (N := N) K α γ (by omega) fun j ↦ (hγ j).le
  have hneg : korobovExpProdLogDeriv K N α γ (K / (d : ℝ)) < 0 := by
    have hkd : 0 < K / (d : ℝ) := div_pos hK (by exact_mod_cast hd)
    have hlt := korobovExpProdLogDeriv_lt_neg_div_add (N := N) hd hN K α (fun j ↦ (hγ j).le) hkd
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [neg_div, div_div_eq_mul_div, mul_div_cancel_left₀ _ hK.ne'] at hlt; linarith
  let j₀ : Fin d := ⟨0, hd⟩
  let c : ℝ := 2 * (γ j₀) ^ (1 / (2 * α)) * Real.log (N : ℝ)
  let a : ℝ := 1 + 2 * (γ j₀) ^ (1 / (2 * α))
  have hc : 0 < c := mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hγ j₀) _)) hlogN
  have ha : 0 < a := by have := Real.rpow_nonneg (hγ j₀).le (1 / (2 * α)); positivity
  let τhi : ℝ := max (K / (d : ℝ) + 1) (max (a / c) (4 * K))
  have hτhi_pos : 0 < τhi := (by positivity : 0 < K / (d : ℝ) + 1).trans_le (le_max_left _ _)
  have hkd_lt_hi : K / (d : ℝ) < τhi :=
    (by linarith : K / (d : ℝ) < K / (d : ℝ) + 1).trans_le (le_max_left _ _)
  have hpos : 0 < korobovExpProdLogDeriv K N α γ τhi := by
    have hge_half : (1 / 2 : ℝ) ≤
        (2 * (γ j₀) ^ (1 / (2 * α)) * τhi * Real.log (N : ℝ)) /
          (1 + 2 * (γ j₀) ^ (1 / (2 * α)) * (1 + τhi * Real.log (N : ℝ))) := by
      have h1 : 1 + 2 * (γ j₀) ^ (1 / (2 * α)) * (1 + τhi * Real.log (N : ℝ)) =
          a + c * τhi := by dsimp only [a, c]; ring
      have h2 : 2 * (γ j₀) ^ (1 / (2 * α)) * τhi * Real.log (N : ℝ) = c * τhi := by
        dsimp only [c]; ring
      rw [h1, h2, le_div_iff₀ (by positivity)]
      have ha_le : a ≤ c * τhi := (div_le_iff₀' hc).mp
        ((le_max_left _ _).trans (le_max_right _ _))
      linarith
    have hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin d,
        (2 * (γ j) ^ (1 / (2 * α)) * τhi * Real.log (N : ℝ)) /
          (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τhi * Real.log (N : ℝ))) :=
      hge_half.trans (Finset.single_le_sum (f := fun j : Fin d ↦
        (2 * (γ j) ^ (1 / (2 * α)) * τhi * Real.log (N : ℝ)) /
          (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τhi * Real.log (N : ℝ))))
        (fun j _ ↦ by have := Real.rpow_nonneg (hγ j).le (1 / (2 * α)); positivity)
        (Finset.mem_univ j₀))
    have hK_lt : K / τhi < 1 / 2 := by
      have h4K : 4 * K ≤ τhi := (le_max_right _ _).trans (le_max_right _ _)
      rw [div_lt_iff₀ hτhi_pos]; linarith
    rw [korobovExpProdLogDeriv_def, neg_div]; linarith
  have hIcc_sub : Icc (K / (d : ℝ)) τhi ⊆ Ioi 0 := fun _ hx ↦
    (div_pos hK (by exact_mod_cast hd)).trans_le hx.1
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ :=
    intermediate_value_Icc hkd_lt_hi.le (hcont.mono hIcc_sub) ⟨hneg.le, hpos.le⟩
  refine ⟨τ₀, ⟨hIcc_sub hτ₀_mem, hτ₀_eq⟩, fun τ ⟨hτ_pos, hτ_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hmono hτ_pos (hIcc_sub hτ₀_mem) hlt]
  · linarith [hmono (hIcc_sub hτ₀_mem) hτ_pos hgt]
/-- Unique minimizer `τ₀ > 0` of `korobovExpProdObjective K N α γ` (when `1 ≤ d`, `2 ≤ N`,
`0 < K`, `γ_j > 0`, and `0` elsewhere). -/
@[expose] noncomputable def korobovExpProdMinTau {d : ℕ} (K : ℝ) (N : ℕ) (α : ℝ)
    (γ : Fin d → ℝ) : ℝ :=
  if h : 1 ≤ d ∧ 2 ≤ N ∧ 0 < K ∧ ∀ j, 0 < γ j then
    (existsUnique_korobovExpProdLogDeriv_eq_zero (α := α) h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0
lemma korobovExpProdMinTau_spec {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {K α : ℝ} (hK : 0 < K)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < korobovExpProdMinTau K N α γ ∧
      korobovExpProdLogDeriv K N α γ (korobovExpProdMinTau K N α γ) = 0 ∧
      K / (d : ℝ) < korobovExpProdMinTau K N α γ := by
  have hcond : 1 ≤ d ∧ 2 ≤ N ∧ 0 < K ∧ ∀ j, 0 < γ j := ⟨hd, hN, hK, hγ⟩
  have hdef : korobovExpProdMinTau K N α γ =
      (existsUnique_korobovExpProdLogDeriv_eq_zero (α := α) hd hN hK hγ).choose :=
    dite_eq_left hcond
  have hspec := (existsUnique_korobovExpProdLogDeriv_eq_zero (α := α) hd hN hK hγ).choose_spec.1
  rw [← hdef] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hlt := korobovExpProdLogDeriv_lt_neg_div_add (N := N) hd hN K α (fun j ↦ (hγ j).le) hspec.1
  rw [hspec.2, neg_div] at hlt
  have hlt2 : K / korobovExpProdMinTau K N α γ < (d : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hspec.1, mul_comm, ← div_lt_iff₀ hd_pos] at hlt2; exact hlt2
/-- Strict antitonicity of `korobovExpProdObjective K N α γ` on `(0, τ₀]` and strict monotonicity
on `[τ₀, ∞)`, together with global minimality at `τ₀` and `iInf` equality. -/
theorem korobovExpProdObjective_mono_and_min {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {K α : ℝ} (hK : 0 < K) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    StrictAntiOn (korobovExpProdObjective K N α γ) (Ioc 0 (korobovExpProdMinTau K N α γ)) ∧
    StrictMonoOn (korobovExpProdObjective K N α γ) (Ici (korobovExpProdMinTau K N α γ)) ∧
    (∀ τ : ℝ, 0 < τ →
      korobovExpProdObjective K N α γ (korobovExpProdMinTau K N α γ) ≤
        korobovExpProdObjective K N α γ τ) ∧
    (⨅ τ : Ioi (0 : ℝ), korobovExpProdObjective K N α γ τ.1) =
      korobovExpProdObjective K N α γ (korobovExpProdMinTau K N α γ) := by
  set τ₀ := korobovExpProdMinTau K N α γ
  obtain ⟨hτ₀_pos, hτ₀_eq, _⟩ := korobovExpProdMinTau_spec (α := α) hd hN hK hγ
  have hmono_d := strictMonoOn_korobovExpProdLogDeriv hd hN hK (α := α) hγ
  have hanti_log : StrictAntiOn (fun t ↦ Real.log (korobovExpProdObjective K N α γ t))
      (Ioc 0 τ₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 τ₀) ?_ fun t ht ↦ ?_
    · exact ((continuousOn_korobovExpProdObjective (N := N) K α γ).mono
        fun x (hx : x ∈ Ioc 0 τ₀) ↦ hx.1).log
        fun x hx ↦ (korobovExpProdObjective_pos K α (by omega) hx.1.le fun j ↦ (hγ j).le).ne'
    · rw [interior_Ioc] at ht
      have hd := (hasDerivAt_log_korobovExpProdObjective K α hN (fun j ↦ (hγ j).le) ht.1).1
      rw [hd.deriv]
      have hld := hmono_d ht.1 hτ₀_pos ht.2
      rw [hτ₀_eq] at hld; exact div_neg_of_neg_of_pos hld ht.1
  have hmono_log : StrictMonoOn (fun t ↦ Real.log (korobovExpProdObjective K N α γ t))
      (Ici τ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici τ₀) ?_ fun t ht ↦ ?_
    · exact ((continuousOn_korobovExpProdObjective (N := N) K α γ).mono
        fun x (hx : x ∈ Ici τ₀) ↦ hτ₀_pos.trans_le hx).log
        fun x hx ↦ (korobovExpProdObjective_pos K α (by omega) (hτ₀_pos.trans_le hx).le
          fun j ↦ (hγ j).le).ne'
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := hτ₀_pos.trans ht
      have hd := (hasDerivAt_log_korobovExpProdObjective K α hN (fun j ↦ (hγ j).le) ht_pos).1
      rw [hd.deriv]
      have hld := hmono_d hτ₀_pos ht_pos ht
      rw [hτ₀_eq] at hld; exact div_pos hld ht_pos
  have hanti : StrictAntiOn (korobovExpProdObjective K N α γ) (Ioc 0 τ₀) := fun a ha b hb hab ↦
    (Real.log_lt_log_iff
      (korobovExpProdObjective_pos K α (by omega) hb.1.le fun j ↦ (hγ j).le)
      (korobovExpProdObjective_pos K α (by omega) ha.1.le fun j ↦ (hγ j).le)).mp
      (hanti_log ha hb hab)
  have hmono : StrictMonoOn (korobovExpProdObjective K N α γ) (Ici τ₀) := fun a ha b hb hab ↦
    (Real.log_lt_log_iff
      (korobovExpProdObjective_pos K α (by omega) (hτ₀_pos.trans_le ha).le fun j ↦ (hγ j).le)
      (korobovExpProdObjective_pos K α (by omega) (hτ₀_pos.trans_le hb).le
        fun j ↦ (hγ j).le)).mp (hmono_log ha hb hab)
  have hmin : ∀ τ : ℝ, 0 < τ → korobovExpProdObjective K N α γ τ₀ ≤
      korobovExpProdObjective K N α γ τ := fun τ hτ ↦ by
    rcases le_or_gt τ τ₀ with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hanti ⟨hτ, hle⟩ ⟨hτ₀_pos, le_rfl⟩ hlt).le
    · exact (hmono le_rfl hgt.le hgt).le
  have hiInf : (⨅ τ : Ioi (0 : ℝ), korobovExpProdObjective K N α γ τ.1) =
      korobovExpProdObjective K N α γ τ₀ :=
    le_antisymm (ciInf_le ⟨korobovExpProdObjective K N α γ τ₀,
        fun _ ⟨(τ : Ioi (0 : ℝ)), hτ⟩ ↦ hτ ▸ hmin τ.1 τ.2⟩ ⟨τ₀, hτ₀_pos⟩)
      (le_ciInf fun τ : Ioi (0 : ℝ) ↦ hmin τ.1 τ.2)
  exact ⟨hanti, hmono, hmin, hiInf⟩
/-- Comparison between the minimizer `τ'_0` of `exp(τ⁻¹) P_N(τ, d, γ)` (`K = 1`) and `τ_0` of
`exp(4 e τ⁻¹) P_N(τ, d, γ)` (`K = 4 e`): `1 / d < τ'_0 < τ_0`. -/
theorem korobovExpProdMinTau_one_lt_four_exp {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    (1 : ℝ) / (d : ℝ) < korobovExpProdMinTau 1 N α γ ∧
      korobovExpProdMinTau 1 N α γ < korobovExpProdMinTau (4 * Real.exp 1) N α γ := by
  have h4e : 0 < 4 * Real.exp 1 := by positivity
  obtain ⟨hτ'0_pos, hτ'0_eq, hτ'0_gt⟩ := korobovExpProdMinTau_spec (α := α) hd hN zero_lt_one hγ
  obtain ⟨hτ0_pos, hτ0_eq, _⟩ := korobovExpProdMinTau_spec (α := α) hd hN h4e hγ
  refine ⟨hτ'0_gt, ?_⟩
  have hdiff : korobovExpProdLogDeriv (4 * Real.exp 1) N α γ (korobovExpProdMinTau 1 N α γ) <
      korobovExpProdLogDeriv 1 N α γ (korobovExpProdMinTau 1 N α γ) := by
    rw [korobovExpProdLogDeriv_def, korobovExpProdLogDeriv_def]
    have h1_lt_4e : (1 : ℝ) < 4 * Real.exp 1 := by
      have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one; linarith
    have hdiv_lt : -(4 * Real.exp 1) / korobovExpProdMinTau 1 N α γ <
        -1 / korobovExpProdMinTau 1 N α γ :=
      div_lt_div_of_pos_right (by linarith) hτ'0_pos
    exact add_lt_add_left hdiv_lt _
  rw [hτ'0_eq, ← hτ0_eq] at hdiff
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hdiff; exact lt_irrefl _ hdiff
  · have hmono := strictMonoOn_korobovExpProdLogDeriv hd hN h4e (α := α) hγ hτ0_pos hτ'0_pos hlt
    linarith
/-- Feasible interval `[τ_1, τ_2]` and optimal budget-constrained parameter `τ_* = max τ'_0 τ_1`:
whenever `min_{τ > 0} exp(4 e τ⁻¹) P_N(τ) ≤ exp(-4 e) (N - 1)`, there exist `0 < τ_1 ≤ τ_0 ≤ τ_2`
characterizing `korobovExpProdObjective (4 e) N α γ τ ≤ exp(-4 e) (N - 1)` on `(0, ∞)`, and
`τ_* = max τ'_0 τ_1 ∈ [τ_1, τ_2]` maximizes `korobovNStar` over `[τ_1, τ_2]` with
`1 / d < τ_* ≤ τ_0`. -/
theorem exists_korobovFeasibleInterval {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (hfeas : korobovExpProdObjective (4 * Real.exp 1) N α γ
        (korobovExpProdMinTau (4 * Real.exp 1) N α γ) ≤
      Real.exp (-4 * Real.exp 1) * ((N : ℝ) - 1)) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ ≤ korobovExpProdMinTau (4 * Real.exp 1) N α γ ∧
      korobovExpProdMinTau (4 * Real.exp 1) N α γ ≤ τ₂ ∧
      (∀ τ : ℝ, 0 < τ →
        (korobovExpProdObjective (4 * Real.exp 1) N α γ τ ≤
          Real.exp (-4 * Real.exp 1) * ((N : ℝ) - 1) ↔ τ ∈ Icc τ₁ τ₂)) ∧
      (let τstar := max (korobovExpProdMinTau 1 N α γ) τ₁
       τstar ∈ Icc τ₁ τ₂ ∧
       (1 : ℝ) / (d : ℝ) < τstar ∧
       τstar ≤ korobovExpProdMinTau (4 * Real.exp 1) N α γ ∧
       (∀ τ ∈ Icc τ₁ τ₂, korobovNStar N τ α γ ≤ korobovNStar N τstar α γ)) := by
  have h4e : 0 < 4 * Real.exp 1 := by positivity
  set τ₀ := korobovExpProdMinTau (4 * Real.exp 1) N α γ
  set τ'₀ := korobovExpProdMinTau 1 N α γ
  set B : ℝ := Real.exp (-4 * Real.exp 1) * ((N : ℝ) - 1)
  have hB_pos : 0 < B := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨hτ₀_pos, _, _⟩ := korobovExpProdMinTau_spec (α := α) hd hN h4e hγ
  obtain ⟨hτ'₀_gt, hτ'₀_lt⟩ := korobovExpProdMinTau_one_lt_four_exp (N := N) (α := α) hd hN hγ
  obtain ⟨hanti, hmono, _, _⟩ := korobovExpProdObjective_mono_and_min (α := α) hd hN h4e hγ
  have hcont := continuousOn_korobovExpProdObjective (N := N) (4 * Real.exp 1) α γ
  have hexists_lo : ∃ a : ℝ,
      0 < a ∧ a < τ₀ ∧ B < korobovExpProdObjective (4 * Real.exp 1) N α γ a := by
    have hlogB_pos : 0 < Real.log (max B 1) + 1 := by
      have : 0 ≤ Real.log (max B 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    let a' : ℝ := min (τ₀ / 2) ((4 * Real.exp 1) / (Real.log (max B 1) + 1))
    have ha'_pos : 0 < a' := lt_min (by positivity) (div_pos h4e hlogB_pos)
    have ha'_lt : a' < τ₀ := (min_le_left _ _).trans_lt (by linarith)
    have hexp_gt : B < Real.exp (4 * Real.exp 1 * a'⁻¹) := by
      have h1 : Real.log (max B 1) + 1 ≤ 4 * Real.exp 1 * a'⁻¹ := by
        have hle : a' ≤ (4 * Real.exp 1) / (Real.log (max B 1) + 1) := min_le_right _ _
        rw [le_div_iff₀ hlogB_pos] at hle
        rw [← div_eq_mul_inv, le_div_iff₀ ha'_pos]; linarith
      have hB_lt : B < Real.exp (Real.log (max B 1) + 1) := by
        refine lt_of_le_of_lt (le_max_left B 1) ?_
        rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right B 1))]
        have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        nlinarith [le_max_right B 1]
      exact hB_lt.trans_le (Real.exp_le_exp.mpr h1)
    have hP_ge1 : 1 ≤ korobovProdFactor a' α γ (N : ℝ) :=
      one_le_korobovProdFactor ha'_pos.le hγ_nn hN1
    refine ⟨a', ha'_pos, ha'_lt, ?_⟩
    rw [korobovExpProdObjective_def]; nlinarith
  obtain ⟨a, ha_pos, ha_lt, ha_gt⟩ := hexists_lo
  have hIcc_a : Icc a τ₀ ⊆ Ioi 0 := fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ :=
    intermediate_value_Icc' ha_lt.le (hcont.mono hIcc_a) ⟨hfeas, ha_gt.le⟩
  have hτ₁_pos : 0 < τ₁ := hIcc_a hτ₁_mem
  have hτ₁_le : τ₁ ≤ τ₀ := hτ₁_mem.2
  have hexists_hi : ∃ b : ℝ, τ₀ < b ∧ B < korobovExpProdObjective (4 * Real.exp 1) N α γ b := by
    let j₀ : Fin d := ⟨0, hd⟩
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hc_pos : 0 < 2 * (γ j₀) ^ (1 / (2 * α)) * Real.log (N : ℝ) :=
      mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hγ j₀) _)) hlogN
    let b : ℝ := max (τ₀ + 1) (B / (2 * (γ j₀) ^ (1 / (2 * α)) * Real.log (N : ℝ)))
    have hb_gt : τ₀ < b := (by linarith : τ₀ < τ₀ + 1).trans_le (le_max_left _ _)
    have hb_pos : 0 < b := hτ₀_pos.trans hb_gt
    have hP_gt : B < korobovProdFactor b α γ (N : ℝ) := by
      have hsum_le := one_add_sum_le_korobovProdFactor (α := α) hb_pos.le hγ_nn (L := (N : ℝ)) hN1
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin d ↦ 2 * (γ j) ^ (1 / (2 * α)) * (1 + b * Real.log (N : ℝ)))
        (fun j _ ↦ by have := Real.rpow_nonneg (hγ j).le (1 / (2 * α)); positivity)
        (Finset.mem_univ j₀)
      have hb_ge : B ≤ 2 * (γ j₀) ^ (1 / (2 * α)) * Real.log (N : ℝ) * b := by
        rw [← div_le_iff₀' hc_pos]; exact le_max_right _ _
      have hterm_ge : B ≤ 2 * (γ j₀) ^ (1 / (2 * α)) * (1 + b * Real.log (N : ℝ)) := by
        have : 0 ≤ 2 * (γ j₀) ^ (1 / (2 * α)) :=
          mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j₀).le _)
        nlinarith
      linarith
    refine ⟨b, hb_gt, ?_⟩
    rw [korobovExpProdObjective_def]
    have hexp1 : 1 ≤ Real.exp (4 * Real.exp 1 * b⁻¹) := Real.one_le_exp (by positivity)
    nlinarith
  obtain ⟨b, hb_gt, hb_gt_B⟩ := hexists_hi
  have hIcc_b : Icc τ₀ b ⊆ Ioi 0 := fun x hx ↦ hτ₀_pos.trans_le hx.1
  obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ :=
    intermediate_value_Icc hb_gt.le (hcont.mono hIcc_b) ⟨hfeas, hb_gt_B.le⟩
  have hτ₂_ge : τ₀ ≤ τ₂ := hτ₂_mem.1
  refine ⟨τ₁, τ₂, hτ₁_pos, hτ₁_le, hτ₂_ge, fun τ hτ ↦ ?_, ?_⟩
  · constructor
    · intro hle; refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have := hanti ⟨hτ, hlt.le.trans hτ₁_le⟩ ⟨hτ₁_pos, hτ₁_le⟩ hlt; linarith
      · by_contra hgt; push Not at hgt
        have := hmono hτ₂_ge (hτ₂_ge.trans hgt.le) hgt; linarith
    · rintro ⟨h1, h2⟩
      rcases le_or_gt τ τ₀ with hle₀ | hgt₀
      · rcases eq_or_lt_of_le h1 with rfl | hlt₁
        · exact hτ₁_eq.le
        · exact (hanti ⟨hτ₁_pos, hτ₁_le⟩ ⟨hτ, hle₀⟩ hlt₁).le.trans hτ₁_eq.le
      · rcases eq_or_lt_of_le h2 with rfl | hlt₂
        · exact hτ₂_eq.le
        · exact (hmono hgt₀.le hτ₂_ge hlt₂).le.trans hτ₂_eq.le
  · dsimp only
    set τstar := max τ'₀ τ₁
    have hτstar_mem : τstar ∈ Icc τ₁ τ₂ :=
      ⟨le_max_right _ _, max_le (hτ'₀_lt.le.trans hτ₂_ge) (hτ₁_le.trans hτ₂_ge)⟩
    have hτstar_gt : (1 : ℝ) / (d : ℝ) < τstar := hτ'₀_gt.trans_le (le_max_left _ _)
    have hτstar_le : τstar ≤ τ₀ := max_le hτ'₀_lt.le hτ₁_le
    refine ⟨hτstar_mem, hτstar_gt, hτstar_le, fun τ hτ_mem ↦ ?_⟩
    obtain ⟨_, hmono_1, hmin_1, _⟩ :=
      korobovExpProdObjective_mono_and_min (α := α) hd hN zero_lt_one hγ
    have hτ_pos : 0 < τ := hτ₁_pos.trans_le hτ_mem.1
    have hobj_1_le : korobovExpProdObjective 1 N α γ τstar ≤ korobovExpProdObjective 1 N α γ τ := by
      rcases le_or_gt τ'₀ τ₁ with hle | hlt
      · have hτstar_eq : τstar = τ₁ := max_eq_right hle
        rw [hτstar_eq]; exact hmono_1.monotoneOn hle (hle.trans hτ_mem.1) hτ_mem.1
      · have hτstar_eq : τstar = τ'₀ := max_eq_left hlt.le
        rw [hτstar_eq]; exact hmin_1 τ hτ_pos
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h1_pos : 0 < korobovExpProdObjective 1 N α γ τstar :=
      korobovExpProdObjective_pos 1 α (by omega) (hτ₁_pos.trans_le hτstar_mem.1).le hγ_nn
    rw [korobovNStar_def, korobovNStar_def]
    rw [show Real.exp (τ⁻¹) * korobovProdFactor τ α γ (N : ℝ) =
        korobovExpProdObjective 1 N α γ τ by simp [korobovExpProdObjective_def],
      show Real.exp (τstar⁻¹) * korobovProdFactor τstar α γ (N : ℝ) =
        korobovExpProdObjective 1 N α γ τstar by simp [korobovExpProdObjective_def]]
    exact div_le_div_of_nonneg_left hN1_pos.le h1_pos hobj_1_le

/-- Budget-constrained high-probability error bound: for prime `N` within the evaluation budget
`M_max`, odd `R` in the width-`2` logarithmic interval, and feasible `τ > 1 / d` (in particular
`τ = τ_* = max τ'_0 τ_1`) satisfying `Real.log 2 ≤ τ⁻¹ ∨ 1 / 2 ≤ ∑ j, (γ j) ^ (1 / (2 * α))`, we
have `(R * N : ℝ) ≤ M_max`, `1 ≤ korobovNStar N τ α γ`, and high-probability squared-`L_2` rate
with factor `2 d + 1 + (2 N / (N - 1)) log(N - 1)`. -/
theorem budget_tau_star_error_bound {d N R : ℕ} (hd : 1 ≤ d) (hN : Nat.Prime N) (hR : Odd R)
    {α δ M_max : ℝ} (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hδ : δ ∈ Ioo 0 1)
    (hN_budget : (N : ℝ) * (2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log (δ⁻¹) + 1) ≤ M_max)
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_feas : korobovExpProdObjective (4 * Real.exp 1) N α γ τ ≤
      Real.exp (-4 * Real.exp 1) * ((N : ℝ) - 1))
    (hτ_lower : (1 : ℝ) / (d : ℝ) < τ)
    (hhalf : Real.log 2 ≤ τ⁻¹ ∨ (1 / 2 : ℝ) ≤ ∑ j : Fin d, (γ j) ^ (1 / (2 * α))) :
    ((R * N : ℕ) : ℝ) ≤ M_max ∧
      1 ≤ korobovNStar N τ α γ ∧
      ∀ f : KorobovSpace d α γ,
        1 - δ ≤ (medianLatticeMeasure R N d).real
          {ω | ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤
            ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
              (2 * (d : ℝ) + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1))} := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) := by
    have h4e : (4 * τ⁻¹ + 4) / Real.exp (-1) = 4 * Real.exp 1 * τ⁻¹ + 4 * Real.exp 1 := by
      rw [Real.exp_neg, div_inv_eq_mul]; ring
    have h1 : Real.exp (4 * Real.exp 1 * τ⁻¹) * korobovProdFactor τ α γ (N : ℝ) ≤
        Real.exp (-4 * Real.exp 1) * ((N : ℝ) - 1) := by
      simpa [korobovExpProdObjective_def] using hτ_feas
    have h2 : korobovProdFactor τ α γ (N : ℝ) *
        Real.exp (4 * Real.exp 1 * τ⁻¹ + 4 * Real.exp 1) ≤ (N : ℝ) - 1 := by
      rw [Real.exp_add, ← mul_assoc, mul_comm (korobovProdFactor τ α γ (N : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (4 * Real.exp 1)).le
      refine hmul.trans_eq ?_
      rw [mul_right_comm, ← Real.exp_add, show -4 * Real.exp 1 + 4 * Real.exp 1 = 0 by ring,
        Real.exp_zero, one_mul]
    rw [h4e]; linarith
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ := (less_than_c_of_exp_bound hτ_pos hγ_nn hc_mem hN_cond).1
  have hR_bound := choose_R_first_of_choose_R_c hτ_pos hγ_nn hc_mem hδ.1 hR hN_cond
    (choose_R_c_of_coro_lower hR_lo)
  have hRN_le : ((R * N : ℕ) : ℝ) ≤ M_max := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hR_hi (Nat.cast_nonneg N)).trans
      (by linarith [mul_comm (N : ℝ) (2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
        2 * Real.log (δ⁻¹) + 1)])
  have hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2 :=
    korobovNStar_lt_half hN.two_le hτ_pos hγ_nn hhalf
  refine ⟨hRN_le, hNstar₁, fun f ↦ ?_⟩
  refine (medianLatticeAlg_error_sq_prob_ge hα hγ hN hR hτ_pos hNstar₁ hNstar₂ hR_bound f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hinv_lt : τ⁻¹ < (d : ℝ) := by
    rw [← one_div]; exact (one_div_lt (by positivity) hτ_pos).mp hτ_lower
  have hNs_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hNstar₁) (2 * α)
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sq_nonneg _) hNs_pos.le)

end Papers.arxiv_2501_15331
