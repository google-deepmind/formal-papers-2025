module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.ReturnMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Eventual Boundedness and Uniform Travel-Time Bounds for the Repelling Return Map

Formalizes Corollary 1 (`main.tex:929–935`) of `arXiv:2508.03942` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponential decay and Lyapunov quadratic norm**: operator exponential bounds from Hurwitz
   stability of `g_y^0`, and construction of the integral Lyapunov norm `‖v‖_B` with strict
   contraction `‖e^{t g_y^0} v‖_B ≤ e^{-γ t} ‖v‖_B` for `t ≥ 0`.
2. **Eventual boundedness (`Corollary 1, part 1`)**: existence of an invariant closed bounded
   absorbing set `ℋ_{∞,y}⁺ ⊆ ℋ_{0,y}⁺` for `R_y`, with uniform entry iterate `ℓ_min(‖y‖)`.
3. **Uniform travel-time bounds (`Corollary 1, part 2`)**: uniform bounds
   `0 < t_low ≤ t_±(y) ≤ t_up` on `ℋ_{∞,y}⁺` (and on any bounded subset of `ℋ_{0,y}⁺`).

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_exp_norm_bounds`: operator exponential
  decay and short-time Lipschitz bounds for `e^{t g_y^0}`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_returnTime_lower_bound`,
  `LinearizedSlowFast.exists_returnTime_upper_bound`: uniform positive lower and upper bounds on
  `returnTimeMinus` and `returnTimePlus` on norm balls in `ℋ_{0,y}⁺`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_absorbing_ball_returnMapY`: absorbing
  invariant closed bounded set `ℋ_{∞,y}⁺` for `R_y`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_uniform_travelTime_bounds`: uniform
  bounds `0 < t_low < t_up` for `t_±` on `ℋ_{∞,y}⁺`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 5 (`main.tex:929–935`): Corollary 1.
-/

public section

open Filter Set Topology MeasureTheory

namespace Papers.arxiv_2508_03942

namespace LinearizedSlowFast

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Exponential decay, Lipschitz, and travel-time bounds -/

private lemma continuous_exp_smul_gy₀ (L : LinearizedSlowFast E F) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • L.gy₀)) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_exp_smul_const' L.gy₀ s).continuousAt

/-- Operator norm bound `‖exp (t g_y^0)‖ ≤ K` for `t ≥ 0` from exponential decay. -/
theorem norm_exp_smul_le_of_decay (L : LinearizedSlowFast E F) {K α t : ℝ}
    (hK : 0 < K) (hα : 0 < α)
    (hdecay : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • L.gy₀)‖ ≤ K * Real.exp (-α * s))
    (ht : 0 ≤ t) : ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K :=
  (hdecay t ht).trans (by
    have : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith)

/-- Operator norm bound `‖exp (t g_y^0) - 1‖ ≤ K + 1` for `t ≥ 0` from exponential decay. -/
theorem norm_exp_smul_sub_one_le_of_decay (L : LinearizedSlowFast E F) {K α t : ℝ}
    (hK : 0 < K) (hα : 0 < α)
    (hdecay : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • L.gy₀)‖ ≤ K * Real.exp (-α * s))
    (ht : 0 ≤ t) : ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ K + 1 :=
  (norm_sub_le _ _).trans (add_le_add (L.norm_exp_smul_le_of_decay hK hα hdecay ht)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)))

/-- Uniform norm bound along affine fast flows `y_{sl} + exp (s g_y^0) (y - y_{sl})`. -/
theorem norm_flowY_le (L : LinearizedSlowFast E F) {K α r s : ℝ}
    (hK : 0 < K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K * Real.exp (-α * t))
    (hs : 0 ≤ s) {y ysl : F} (hy : ‖y‖ ≤ r) :
    ‖ysl + NormedSpace.exp (s • L.gy₀) (y - ysl)‖ ≤ ‖ysl‖ + K * (r + ‖ysl‖) := by
  have he := L.norm_exp_smul_le_of_decay hK hα hdecay hs
  have hsub : ‖y - ysl‖ ≤ r + ‖ysl‖ := (norm_sub_le _ _).trans (by linarith)
  exact (norm_add_le _ _).trans (add_le_add_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul he hsub (norm_nonneg _) (le_of_lt hK)))
    _)

private lemma abs_hy₀_exp_sub_one_le (L : LinearizedSlowFast E F) {C_exp r s : ℝ}
    (hC : 0 ≤ C_exp) (_hr : 0 ≤ r) (hs : 0 ≤ s)
    (hexp : ‖NormedSpace.exp (s • L.gy₀) - 1‖ ≤ C_exp * s)
    {v : F} (hv : ‖v‖ ≤ r) :
    |L.hy₀ ((NormedSpace.exp (s • L.gy₀) - 1) v)| ≤ ‖L.hy₀‖ * C_exp * r * s := by
  rw [← Real.norm_eq_abs]
  have h1 : ‖(NormedSpace.exp (s • L.gy₀) - 1) v‖ ≤ (C_exp * s) * r :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hexp hv (norm_nonneg _) (mul_nonneg hC hs))
  exact (ContinuousLinearMap.le_opNorm L.hy₀ _).trans
    ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring))

/-- Uniform bound on `|h_y^0 [g_y^0]^{-1} (exp (s g_y^0) - 1) v|` for `s ≥ 0`. -/
theorem abs_hy₀_gyInv_exp_sub_one_le (L : LinearizedSlowFast E F) {K r s : ℝ}
    (hK : 0 < K) (_hr : 0 ≤ r)
    (hexp : ‖NormedSpace.exp (s • L.gy₀) - 1‖ ≤ K + 1)
    {v : F} (hv : ‖v‖ ≤ r) :
    |L.hy₀ (L.gyInv ((NormedSpace.exp (s • L.gy₀) - 1) v))| ≤
      ‖L.hy₀.comp L.gyInv‖ * (K + 1) * r := by
  rw [← Real.norm_eq_abs]
  have h1 : ‖(NormedSpace.exp (s • L.gy₀) - 1) v‖ ≤ (K + 1) * r :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hexp hv (norm_nonneg _) (by linarith))
  exact (ContinuousLinearMap.le_opNorm (L.hy₀.comp L.gyInv) _).trans
    ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring))

/-- Existence of exponential decay and short-time Lipschitz constants `K, α, C_exp > 0` for
`t ↦ exp (t g_y^0)`. -/
theorem exists_exp_norm_bounds (L : LinearizedSlowFast E F) :
    ∃ K α C_exp : ℝ, 0 < K ∧ 0 < α ∧ 0 < C_exp ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • L.gy₀)‖ ≤ K * Real.exp (-α * t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖NormedSpace.exp (t • L.gy₀) - 1‖ ≤ C_exp * t) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := L.gy₀_hurwitz.exists_exp_decay
  let C_exp : ℝ := ‖L.gy₀‖ * K + 1
  refine ⟨K, α, C_exp, hK, hα, by positivity, hdecay, fun t ht ↦ ?_⟩
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hasDerivAt_exp_smul_const' L.gy₀ s).hasDerivWithinAt)
    (fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) ↦ (ContinuousLinearMap.opNorm_comp_le L.gy₀ _).trans
      (mul_le_mul_of_nonneg_left (L.norm_exp_smul_le_of_decay hK hα hdecay hs.1)
        (norm_nonneg _)))
    (left_mem_Icc.2 zero_le_one) ht
  simp only [zero_smul, NormedSpace.exp_zero, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg ht.1] at hmvt
  exact hmvt.trans (by dsimp [C_exp]; nlinarith [ht.1])

private lemma lower_bound_sInf_of_deriv_le {f f' : ℝ → ℝ} {τ m : ℝ}
    (hf0 : f 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hm : 0 < m)
    (hle : ∀ t ∈ Icc 0 τ, f' t ≤ -m) (hne : {t : ℝ | 0 < t ∧ f t = 0}.Nonempty) :
    τ ≤ sInf {t : ℝ | 0 < t ∧ f t = 0} := by
  refine le_csInf hne fun t ht ↦ ?_
  by_contra hlt; push Not at hlt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht.1
    (fun s _ ↦ (hderiv s).differentiableAt.continuousAt.continuousWithinAt)
    (fun s _ ↦ hderiv s)
  have hfc : f' c ≤ -m := hle c ⟨le_of_lt hc.1, le_of_lt (hc.2.trans hlt)⟩
  rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt ht.1)] at hslope
  exact ne_of_lt (by nlinarith [ht.1] : f t < 0) ht.2

/-- Uniform positive lower bound on excursion times `returnTimeMinus y₀` and
`returnTimePlus y₀` over norm balls `{y₀ ∈ ℋ_{0,y}⁺ : ‖y₀‖ ≤ R}`. -/
theorem exists_returnTime_lower_bound (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t_low > 0, ∀ y₀ : F, L.TPlus ≤ L.hy₀ y₀ → ‖y₀‖ ≤ R →
      t_low ≤ L.returnTimeMinus y₀ ∧ t_low ≤ L.returnTimePlus y₀ := by
  rw [L.isRepellingSlidingCase_def] at hrep
  obtain ⟨K, α, C_exp, hK, hα, hC_exp, hdecay, hexp_sub⟩ := L.exists_exp_norm_bounds
  let Δ : ℝ := L.TPlus - L.TMinus
  have hΔ : 0 < Δ := sub_pos.2 hrep.2.1
  let M₁ : ℝ := ‖L.hy₀‖ * C_exp * (R + ‖L.yslMinus‖) + 1
  let R₁ : ℝ := ‖L.yslMinus‖ + K * (R + ‖L.yslMinus‖)
  let M₂ : ℝ := ‖L.hy₀‖ * C_exp * (R₁ + ‖L.yslPlus‖) + 1
  let τ₁ : ℝ := min 1 (Δ / (2 * M₁)); let τ₂ : ℝ := min 1 (Δ / (2 * M₂))
  refine ⟨min τ₁ τ₂, lt_min (lt_min zero_lt_one (by positivity))
    (lt_min zero_lt_one (by positivity)), fun y₀ hy₀_ge hy₀_norm ↦ ?_⟩
  have hy₀_gt : L.TMinus < L.hy₀ y₀ := lt_of_lt_of_le hrep.2.1 hy₀_ge
  have ht₁_ge : τ₁ ≤ L.tMinus y₀ := by
    rw [tMinus_def]
    refine lower_bound_sInf_of_deriv_le (L.switchAlongMinus_zero y₀)
      (L.hasDerivAt_switchAlongMinus y₀) (by positivity : 0 < Δ / 2) (fun s hs ↦ ?_)
      ⟨L.tMinus y₀, L.tMinus_pos hy₀_gt, L.switchAlongMinus_tMinus hy₀_gt⟩
    have hflow :
        L.flowYMinus s y₀ = y₀ + (NormedSpace.exp (s • L.gy₀) - 1) (y₀ - L.yslMinus) := by
      rw [L.flowYMinus_eq]; simp only [sub_apply, one_apply_eq_self]; abel
    have hdiff := L.abs_hy₀_exp_sub_one_le (le_of_lt hC_exp) (by positivity) hs.1
      (hexp_sub s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      ((norm_sub_le _ _).trans (by linarith) : ‖y₀ - L.yslMinus‖ ≤ R + ‖L.yslMinus‖)
    have hM₁ : M₁ ≠ 0 := by positivity
    have hle2 : ‖L.hy₀‖ * C_exp * (R + ‖L.yslMinus‖) * s ≤ Δ / 2 :=
      (by dsimp [M₁]; nlinarith [hs.1] : _ ≤ M₁ * s).trans
        ((mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) (by positivity)).trans_eq
          (by field_simp [hM₁]))
    rw [hflow, map_add]; have habs := abs_le.1 (hdiff.trans hle2); dsimp [Δ] at habs ⊢
    linarith [habs.1]
  let y₁ := L.flowYMinus (L.tMinus y₀) y₀
  have hy₁_le : L.hy₀ y₁ ≤ L.TMinus := L.hy₀_flowYMinus_tMinus_le hy₀_gt
  have hy₁_lt : L.hy₀ y₁ < L.TPlus := lt_of_le_of_lt hy₁_le hrep.2.1
  have hy₁_norm : ‖y₁‖ ≤ R₁ := by
    dsimp only [y₁]; rw [L.flowYMinus_eq]
    exact L.norm_flowY_le hK hα hdecay (le_of_lt (L.tMinus_pos hy₀_gt)) hy₀_norm
  have ht₂_ge : τ₂ ≤ L.tPlus y₁ := by
    rw [tPlus_def]
    have hset : {t : ℝ | 0 < t ∧ L.switchAlongPlus t y₁ = 0} =
        {t : ℝ | 0 < t ∧ -L.switchAlongPlus t y₁ = 0} := by ext t; simp [neg_eq_zero]
    rw [hset]
    refine lower_bound_sInf_of_deriv_le (by simp)
      (fun s ↦ (L.hasDerivAt_switchAlongPlus y₁ s).neg) (by positivity : 0 < Δ / 2)
      (fun s hs ↦ ?_) (hset ▸ ⟨L.tPlus y₁, L.tPlus_pos hy₁_lt, L.switchAlongPlus_tPlus hy₁_lt⟩)
    have hflow :
        L.flowYPlus s y₁ = y₁ + (NormedSpace.exp (s • L.gy₀) - 1) (y₁ - L.yslPlus) := by
      rw [L.flowYPlus_eq]; simp only [sub_apply, one_apply_eq_self]; abel
    have hdiff := L.abs_hy₀_exp_sub_one_le (le_of_lt hC_exp) (by positivity) hs.1
      (hexp_sub s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      ((norm_sub_le _ _).trans (by linarith) : ‖y₁ - L.yslPlus‖ ≤ R₁ + ‖L.yslPlus‖)
    have hM₂ : M₂ ≠ 0 := by positivity
    have hle2 : ‖L.hy₀‖ * C_exp * (R₁ + ‖L.yslPlus‖) * s ≤ Δ / 2 :=
      (by dsimp [M₂]; nlinarith [hs.1] : _ ≤ M₂ * s).trans
        ((mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) (by positivity)).trans_eq
          (by field_simp [hM₂]))
    rw [hflow, map_add]; have habs := abs_le.1 (hdiff.trans hle2); dsimp [Δ] at habs ⊢
    linarith [habs.2, hy₁_le]
  simpa only [returnTimeMinus_apply, returnTimePlus_apply, y₁] using
    ⟨(min_le_left _ _).trans ht₁_ge, (min_le_right _ _).trans ht₂_ge⟩

/-- Uniform upper bound on excursion times `returnTimeMinus y₀` and `returnTimePlus y₀`
over norm balls `{y₀ ∈ ℋ_{0,y}⁺ : ‖y₀‖ ≤ R}`. -/
theorem exists_returnTime_upper_bound (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ t_up > 0, ∀ y₀ : F, L.TPlus ≤ L.hy₀ y₀ → ‖y₀‖ ≤ R →
      L.returnTimeMinus y₀ ≤ t_up ∧ L.returnTimePlus y₀ ≤ t_up := by
  rw [L.isRepellingSlidingCase_def] at hrep
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  have hc₁ : 0 < L.TMinus - L.SMinus := sub_pos.2 hrep.1
  have hc₂ : 0 < L.SPlus - L.TPlus := sub_pos.2 hrep.2.2
  let B₁ : ℝ := ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R + ‖L.yslMinus‖)
  let R₁ : ℝ := ‖L.yslMinus‖ + K * (R + ‖L.yslMinus‖)
  let B₂ : ℝ := ‖L.hy₀.comp L.gyInv‖ * (K + 1) * (R₁ + ‖L.yslPlus‖)
  let t_up : ℝ := max 1 (max (B₁ / (L.TMinus - L.SMinus)) (B₂ / (L.SPlus - L.TPlus)))
  refine ⟨t_up, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y₀ hy₀_ge hy₀_norm ↦ ?_⟩
  have hy₀_gt : L.TMinus < L.hy₀ y₀ := lt_of_lt_of_le hrep.2.1 hy₀_ge
  have ht₁_pos : 0 < L.tMinus y₀ := L.tMinus_pos hy₀_gt
  have hrem₁ := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
    (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt ht₁_pos))
    ((norm_sub_le _ _).trans (by linarith) : ‖y₀ - L.yslMinus‖ ≤ R + ‖L.yslMinus‖)
  have ht₁_le : L.tMinus y₀ ≤ t_up := by
    have h0 := L.switchAlongMinus_tMinus hy₀_gt
    rw [L.switchAlongMinus_eq, L.hrdx₀_fMinus₀_eq] at h0
    exact ((le_div_iff₀ hc₁).2 (by have := (abs_le.1 hrem₁).2; dsimp [B₁]; linarith)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  let y₁ := L.flowYMinus (L.tMinus y₀) y₀
  have hy₁_lt : L.hy₀ y₁ < L.TPlus := lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hy₀_gt) hrep.2.1
  have hy₁_norm : ‖y₁‖ ≤ R₁ := by
    dsimp only [y₁]; rw [L.flowYMinus_eq]
    exact L.norm_flowY_le hK hα hdecay (le_of_lt ht₁_pos) hy₀_norm
  have hrem₂ := L.abs_hy₀_gyInv_exp_sub_one_le hK (by positivity)
    (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay (le_of_lt (L.tPlus_pos hy₁_lt)))
    ((norm_sub_le _ _).trans (by linarith) : ‖y₁ - L.yslPlus‖ ≤ R₁ + ‖L.yslPlus‖)
  have ht₂_le : L.tPlus y₁ ≤ t_up := by
    have h0 := L.switchAlongPlus_tPlus hy₁_lt
    rw [L.switchAlongPlus_eq, L.hrdx₀_fPlus₀_eq] at h0
    exact ((le_div_iff₀ hc₂).2 (by have := (abs_le.1 hrem₂).1; dsimp [B₂]; linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  simpa only [returnTimeMinus_apply, returnTimePlus_apply, y₁] using ⟨ht₁_le, ht₂_le⟩

/-! ### Lyapunov quadratic norm and Corollary 1 -/

private noncomputable def lyapSq (L : LinearizedSlowFast E F) (v : F) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ‖NormedSpace.exp (s • L.gy₀) v‖ ^ 2

private noncomputable def lyapNorm (L : LinearizedSlowFast E F) (v : F) : ℝ :=
  Real.sqrt (lyapSq L v)

private lemma lyapSq_integrable (L : LinearizedSlowFast E F) (v : F) :
    IntegrableOn (fun s : ℝ ↦ ‖NormedSpace.exp (s • L.gy₀) v‖ ^ 2) (Ioi 0) := by
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  have hdom : IntegrableOn (fun s : ℝ ↦ (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s))) (Ioi 0) := by
    simpa [IntegrableOn, pow_zero, one_mul] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * α)).const_mul
        ((K * ‖v‖) ^ 2)
  refine hdom.mono'
    (((L.continuous_exp_smul_gy₀.clm_apply continuous_const).norm).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h1 : ‖NormedSpace.exp (s • L.gy₀) v‖ ≤ K * ‖v‖ * Real.exp (-α * s) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by have := hdecay s (le_of_lt hs); nlinarith [norm_nonneg v])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖NormedSpace.exp (s • L.gy₀) v‖ ^ 2 ≤ (K * ‖v‖ * Real.exp (-α * s)) ^ 2 := by gcongr
    _ = (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s)) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring

private lemma exists_lyapNorm_properties (L : LinearizedSlowFast E F) :
    ∃ c_lo c_hi γ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < γ ∧
      (∀ v : F, c_lo * ‖v‖ ≤ lyapNorm L v ∧ lyapNorm L v ≤ c_hi * ‖v‖) ∧
      (∀ u w : F, lyapNorm L (u + w) ≤ lyapNorm L u + lyapNorm L w) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : F,
        lyapNorm L (NormedSpace.exp (t • L.gy₀) v) ≤ Real.exp (-γ * t) * lyapNorm L v) := by
  obtain ⟨K, α, _, hK, hα, _, hdecay, _⟩ := L.exists_exp_norm_bounds
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((L.continuous_exp_smul_gy₀.comp continuous_neg).norm.continuousOn :
      ContinuousOn (fun s : ℝ ↦ ‖NormedSpace.exp ((-s) • L.gy₀)‖) (Icc 0 1))
  let M_neg : ℝ := max 1 M₀
  have hM_neg_pos : 0 < M_neg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_lo : ℝ := M_neg⁻¹; let c_hi : ℝ := max c_lo (K / Real.sqrt (2 * α))
  have hc_lo : 0 < c_lo := inv_pos.2 hM_neg_pos
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo (le_max_left _ _)
  have hlow_pt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : F, c_lo * ‖v‖ ≤ ‖NormedSpace.exp (s • L.gy₀) v‖ := by
    intro s hs v
    have hv_eq : v = NormedSpace.exp ((-s) • L.gy₀) (NormedSpace.exp (s • L.gy₀) v) := by
      rw [← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel,
        zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have hnorm_v : ‖v‖ ≤ M_neg * ‖NormedSpace.exp (s • L.gy₀) v‖ := by
      conv_lhs => rw [hv_eq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hM₀ s hs).trans (le_max_right _ _)))
          (norm_nonneg _))
    dsimp [c_lo]; rwa [inv_mul_le_iff₀ hM_neg_pos]
  have hsq_bounds : ∀ v : F, (c_lo * ‖v‖) ^ 2 ≤ lyapSq L v ∧ lyapSq L v ≤ (c_hi * ‖v‖) ^ 2 := by
    intro v; constructor
    · have hmono1 := setIntegral_mono_on (integrableOn_const (by simp) :
          IntegrableOn (fun _ : ℝ ↦ (c_lo * ‖v‖) ^ 2) (Ioo 0 1))
        ((lyapSq_integrable L v).mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
        (fun s hs ↦ by have := hlow_pt s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ v; gcongr)
      have hmono2 : (∫ s in Ioo (0 : ℝ) 1, ‖NormedSpace.exp (s • L.gy₀) v‖ ^ 2) ≤ lyapSq L v :=
        setIntegral_mono_set (lyapSq_integrable L v)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) Ioo_subset_Ioi_self.eventuallySubset
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, one_smul] at hmono1
      linarith
    · have hdom :
          IntegrableOn (fun s : ℝ ↦ (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s))) (Ioi 0) := by
        simpa [IntegrableOn, pow_zero, one_mul] using
          (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * α)).const_mul
            ((K * ‖v‖) ^ 2)
      have hmono : lyapSq L v ≤ ∫ s in Ioi (0 : ℝ), (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s)) := by
        refine setIntegral_mono_on (lyapSq_integrable L v) hdom measurableSet_Ioi fun s hs ↦ ?_
        have h1 : ‖NormedSpace.exp (s • L.gy₀) v‖ ≤ K * ‖v‖ * Real.exp (-α * s) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (by have := hdecay s (le_of_lt hs); nlinarith [norm_nonneg v])
        calc
          ‖NormedSpace.exp (s • L.gy₀) v‖ ^ 2 ≤ (K * ‖v‖ * Real.exp (-α * s)) ^ 2 := by gcongr
          _ = (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s)) := by
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have heval : (∫ s in Ioi (0 : ℝ), (K * ‖v‖) ^ 2 * Real.exp (-(2 * α * s))) =
          (K / Real.sqrt (2 * α) * ‖v‖) ^ 2 := by
        rw [integral_const_mul]
        have h0 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by positivity : 0 < 2 * α)
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
        rw [h0, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
      have hchi : (K / Real.sqrt (2 * α) * ‖v‖) ^ 2 ≤ (c_hi * ‖v‖) ^ 2 := by
        have : K / Real.sqrt (2 * α) ≤ c_hi := le_max_right _ _; gcongr
      linarith
  have hnorm_equiv : ∀ v : F, c_lo * ‖v‖ ≤ lyapNorm L v ∧ lyapNorm L v ≤ c_hi * ‖v‖ := fun v ↦
    ⟨by rw [lyapNorm, ← Real.sqrt_sq (by positivity : 0 ≤ c_lo * ‖v‖)]
        exact Real.sqrt_le_sqrt (hsq_bounds v).1,
     by rw [lyapNorm, ← Real.sqrt_sq (by positivity : 0 ≤ c_hi * ‖v‖)]
        exact Real.sqrt_le_sqrt (hsq_bounds v).2⟩
  have htri : ∀ u w : F, lyapNorm L (u + w) ≤ lyapNorm L u + lyapNorm L w := by
    intro u w; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let a₀ : ℝ := lyapNorm L u + ε / 2; let b₀ : ℝ := lyapNorm L w + ε / 2
    have ha₀ : 0 < a₀ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hb₀ : 0 < b₀ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
    have hpt : ∀ s ∈ Ioi (0 : ℝ), ‖NormedSpace.exp (s • L.gy₀) (u + w)‖ ^ 2 ≤
        (a₀ + b₀) * (‖NormedSpace.exp (s • L.gy₀) u‖ ^ 2 / a₀ +
          ‖NormedSpace.exp (s • L.gy₀) w‖ ^ 2 / b₀) := by
      intro s _
      have hab : ‖NormedSpace.exp (s • L.gy₀) (u + w)‖ ≤
          ‖NormedSpace.exp (s • L.gy₀) u‖ + ‖NormedSpace.exp (s • L.gy₀) w‖ := by
        rw [map_add]; exact norm_add_le _ _
      have hsq : ‖NormedSpace.exp (s • L.gy₀) (u + w)‖ ^ 2 ≤
          (‖NormedSpace.exp (s • L.gy₀) u‖ + ‖NormedSpace.exp (s • L.gy₀) w‖) ^ 2 := by gcongr
      have hdiff : 0 ≤ (b₀ * ‖NormedSpace.exp (s • L.gy₀) u‖ -
          a₀ * ‖NormedSpace.exp (s • L.gy₀) w‖) ^ 2 / (a₀ * b₀) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (a₀ + b₀) * (‖NormedSpace.exp (s • L.gy₀) u‖ ^ 2 / a₀ +
          ‖NormedSpace.exp (s • L.gy₀) w‖ ^ 2 / b₀) -
          (‖NormedSpace.exp (s • L.gy₀) u‖ + ‖NormedSpace.exp (s • L.gy₀) w‖) ^ 2 =
          (b₀ * ‖NormedSpace.exp (s • L.gy₀) u‖ - a₀ * ‖NormedSpace.exp (s • L.gy₀) w‖) ^ 2 /
            (a₀ * b₀) := by field_simp [ne_of_gt ha₀, ne_of_gt hb₀]; ring
      linarith
    have hint : lyapSq L (u + w) ≤ (a₀ + b₀) * (lyapSq L u / a₀ + lyapSq L w / b₀) := by
      refine (setIntegral_mono_on (lyapSq_integrable L (u + w))
        ((((lyapSq_integrable L u).div_const a₀).add
          ((lyapSq_integrable L w).div_const b₀)).const_mul _) measurableSet_Ioi hpt).trans_eq ?_
      rw [integral_const_mul]
      change (a₀ + b₀) * (∫ (x : ℝ) in Ioi 0,
        (‖NormedSpace.exp (x • L.gy₀) u‖ ^ 2 / a₀ +
          ‖NormedSpace.exp (x • L.gy₀) w‖ ^ 2 / b₀)) = _
      rw [integral_add ((lyapSq_integrable L u).div_const a₀)
        ((lyapSq_integrable L w).div_const b₀), integral_div, integral_div]; rfl
    have hu_sq : lyapSq L u ≤ a₀ ^ 2 := by
      have h0 : (lyapNorm L u) ^ 2 = lyapSq L u :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hnn : 0 ≤ lyapNorm L u := Real.sqrt_nonneg _; dsimp only [a₀]; nlinarith
    have hw_sq : lyapSq L w ≤ b₀ ^ 2 := by
      have h0 : (lyapNorm L w) ^ 2 = lyapSq L w :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have hnn : 0 ≤ lyapNorm L w := Real.sqrt_nonneg _; dsimp only [b₀]; nlinarith
    have h1 : lyapSq L u / a₀ ≤ a₀ := (div_le_iff₀ ha₀).2 (by nlinarith)
    have h2 : lyapSq L w / b₀ ≤ b₀ := (div_le_iff₀ hb₀).2 (by nlinarith)
    have hsq_uw : lyapSq L (u + w) ≤ (a₀ + b₀) ^ 2 :=
      hint.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq (by ring))
    exact (Real.sqrt_le_sqrt hsq_uw).trans_eq
      ((Real.sqrt_sq (by positivity)).trans (by dsimp only [a₀, b₀]; ring))
  let c₀ : ℝ := (c_lo / c_hi) ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hshift : ∀ t : ℝ, 0 ≤ t → ∀ v : F,
      lyapSq L (NormedSpace.exp (t • L.gy₀) v) =
        ∫ u in Ioi t, ‖NormedSpace.exp (u • L.gy₀) v‖ ^ 2 := by
    intro t _ v
    have hemp := (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) (fun u : ℝ ↦ ‖NormedSpace.exp (u • L.gy₀) v‖ ^ 2) (Ioi t)
    have hpre : (fun s : ℝ ↦ s + t) ⁻¹' Ioi t = Ioi 0 := by ext s; simp
    rw [hpre] at hemp; rw [← hemp]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [ContinuousLinearMap.exp_add_smul_apply]
  have hstep1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : F,
      lyapSq L (NormedSpace.exp (t • L.gy₀) v) ≤ Real.exp (-c₀ * t) * lyapSq L v := by
    intro t ht v
    have hsplit : lyapSq L v = (∫ u in Ioc 0 t, ‖NormedSpace.exp (u • L.gy₀) v‖ ^ 2) +
        lyapSq L (NormedSpace.exp (t • L.gy₀) v) := by
      rw [hshift t ht.1 v, lyapSq, ← Ioc_union_Ioi_eq_Ioi ht.1,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((lyapSq_integrable L v).mono_set Ioc_subset_Ioi_self)
          ((lyapSq_integrable L v).mono_set (Ioi_subset_Ioi ht.1))]
    have hIoc : c₀ * t * lyapSq L v ≤ ∫ u in Ioc 0 t, ‖NormedSpace.exp (u • L.gy₀) v‖ ^ 2 := by
      have hmono := setIntegral_mono_on (integrableOn_const (by simp) :
          IntegrableOn (fun _ : ℝ ↦ c₀ * lyapSq L v) (Ioc 0 t))
        ((lyapSq_integrable L v).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ by
          have hlow : (c_lo * ‖v‖) ^ 2 ≤ ‖NormedSpace.exp (u • L.gy₀) v‖ ^ 2 := by
            have := hlow_pt u ⟨le_of_lt hu.1, hu.2.trans ht.2⟩ v; gcongr
          have hchi : c₀ * lyapSq L v ≤ (c_lo * ‖v‖) ^ 2 :=
            (mul_le_mul_of_nonneg_left (hsq_bounds v).2 (le_of_lt hc₀_pos)).trans_eq
              (by dsimp [c₀]; field_simp [ne_of_gt hc_hi])
          exact hchi.trans hlow
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        Real.volume_real_Ioc, sub_zero, max_eq_left ht.1, smul_eq_mul] at hmono
      linarith
    have hexp_le : 1 - c₀ * t ≤ Real.exp (-c₀ * t) := by linarith [Real.add_one_le_exp (-c₀ * t)]
    have hV_nonneg : 0 ≤ lyapSq L v := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : lyapSq L (NormedSpace.exp (t • L.gy₀) v) ≤ (1 - c₀ * t) * lyapSq L v := by
      linarith
    exact hsub.trans (mul_le_mul_of_nonneg_right hexp_le hV_nonneg)
  have hsq_nat : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ (n : ℝ) → ∀ v : F,
      lyapSq L (NormedSpace.exp (t • L.gy₀) v) ≤ Real.exp (-c₀ * t) * lyapSq L v := by
    intro n; induction n with
    | zero =>
      intro t ht0 htn v
      have ht_eq : t = 0 := by simp only [Nat.cast_zero] at htn; linarith
      subst ht_eq; simp [one_apply_eq_self]
    | succ n ih =>
      intro t ht0 htn v
      by_cases hle : t ≤ (n : ℝ)
      · exact ih t ht0 hle v
      · push Not at hle; rw [Nat.cast_succ] at htn
        by_cases hle1 : t ≤ 1
        · exact hstep1 t ⟨ht0, hle1⟩ v
        · push Not at hle1
          rw [show t = (t - 1) + 1 by ring, ContinuousLinearMap.exp_add_smul_apply]
          calc
            lyapSq L (NormedSpace.exp ((t - 1) • L.gy₀) (NormedSpace.exp ((1 : ℝ) • L.gy₀) v))
                ≤ Real.exp (-c₀ * (t - 1)) * lyapSq L (NormedSpace.exp ((1 : ℝ) • L.gy₀) v) :=
                  ih (t - 1) (by linarith) (by linarith) _
            _ ≤ Real.exp (-c₀ * (t - 1)) * (Real.exp (-c₀ * 1) * lyapSq L v) := by
                  gcongr; exact hstep1 1 ⟨zero_le_one, le_rfl⟩ v
            _ = Real.exp (-c₀ * ((t - 1) + 1)) * lyapSq L v := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨c_lo, c_hi, c₀ / 2, hc_lo, le_max_left _ _, by positivity, hnorm_equiv, htri, ?_⟩
  intro t ht v; obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (Real.sqrt_le_sqrt (hsq_nat n t ht hn v)).trans_eq
    (by rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]; congr 2; ring)

private lemma exists_lyapNorm_pair_offset_bound (L : LinearizedSlowFast E F) :
    ∃ c_lo c_hi γ R₀ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < γ ∧ 0 ≤ R₀ ∧
      (∀ v : F, c_lo * ‖v‖ ≤ lyapNorm L v ∧ lyapNorm L v ≤ c_hi * ‖v‖) ∧
      (∀ u w : F, lyapNorm L (u + w) ≤ lyapNorm L u + lyapNorm L w) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : F,
        lyapNorm L (NormedSpace.exp (t • L.gy₀) v) ≤ Real.exp (-γ * t) * lyapNorm L v) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
        lyapNorm L ((NormedSpace.exp (t₂ • L.gy₀) - NormedSpace.exp ((t₁ + t₂) • L.gy₀))
            L.yslMinus +
          (1 - NormedSpace.exp (t₂ • L.gy₀)) L.yslPlus) ≤
          R₀ * (1 - Real.exp (-γ * (t₁ + t₂)))) := by
  obtain ⟨K, α, C_exp, hK, hα, hC_exp, hdecay, hexp_sub⟩ := L.exists_exp_norm_bounds
  obtain ⟨c_lo, c_hi, γ, hc_lo, hc_hi_ge, hγ, hnorm_eq, htri, hlyap_decay⟩ :=
    L.exists_lyapNorm_properties
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc_hi_ge
  let C_w : ℝ := c_hi * ((K * C_exp + 2 * K + 1) * ‖L.yslMinus‖ + (C_exp + K + 1) * ‖L.yslPlus‖)
  have hC_w : 0 ≤ C_w := by positivity
  let R₀ : ℝ := C_w * ((1 + γ) / γ)
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  refine ⟨c_lo, c_hi, γ, R₀, hc_lo, hc_hi_ge, hγ, hR₀, hnorm_eq, htri, hlyap_decay, ?_⟩
  intro t₁ t₂ ht₁ ht₂
  have h_ratio : min 1 (t₁ + t₂) ≤ ((1 + γ) / γ) * (1 - Real.exp (-γ * (t₁ + t₂))) := by
    by_cases hs1 : t₁ + t₂ ≤ 1
    · have hpos_d : 0 < 1 + γ * (t₁ + t₂) := by positivity
      have hinv : Real.exp (-γ * (t₁ + t₂)) ≤ 1 / (1 + γ * (t₁ + t₂)) := by
        rw [show -γ * (t₁ + t₂) = -(γ * (t₁ + t₂)) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hpos_d (by linarith [Real.add_one_le_exp (γ * (t₁ + t₂))])
      have hsub : γ * (t₁ + t₂) / (1 + γ * (t₁ + t₂)) ≤ 1 - Real.exp (-γ * (t₁ + t₂)) := by
        have : 1 - 1 / (1 + γ * (t₁ + t₂)) = γ * (t₁ + t₂) / (1 + γ * (t₁ + t₂)) := by
          field_simp [ne_of_gt hpos_d]; ring
        linarith
      have hsq1 : (t₁ + t₂) ^ 2 ≤ t₁ + t₂ := by nlinarith
      have hsq : γ * (t₁ + t₂) ^ 2 ≤ γ * (t₁ + t₂) := mul_le_mul_of_nonneg_left hsq1 hγ.le
      have hmul2 : γ * (t₁ + t₂) ≤ γ * (t₁ + t₂) / (1 + γ * (t₁ + t₂)) * (1 + γ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos_d]
        calc
          γ * (t₁ + t₂) * (1 + γ * (t₁ + t₂))
              = γ * (t₁ + t₂) + γ * (γ * (t₁ + t₂) ^ 2) := by ring
          _ ≤ γ * (t₁ + t₂) + γ * (γ * (t₁ + t₂)) := by gcongr
          _ = γ * (t₁ + t₂) * (1 + γ) := by ring
      have hdiv_le : t₁ + t₂ ≤ ((1 + γ) / γ) * (1 - Real.exp (-γ * (t₁ + t₂))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; nlinarith
      exact (min_le_right _ _).trans hdiv_le
    · push Not at hs1
      have hinv : Real.exp (-γ * (t₁ + t₂)) ≤ 1 / (1 + γ) := by
        have hexp_le : Real.exp (-γ * (t₁ + t₂)) ≤ Real.exp (-γ) :=
          Real.exp_le_exp.2 (by nlinarith)
        refine hexp_le.trans ?_
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp γ])
      have hmul_inv : (1 + γ) * Real.exp (-γ * (t₁ + t₂)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq
          (mul_one_div_cancel (by positivity : (1 + γ) ≠ 0))
      exact (min_le_left _ _).trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith)
  have hterm1 : ‖(NormedSpace.exp (t₂ • L.gy₀) - NormedSpace.exp ((t₁ + t₂) • L.gy₀))
      L.yslMinus‖ ≤ (K * C_exp + 2 * K + 1) * ‖L.yslMinus‖ * min 1 (t₁ + t₂) := by
    by_cases hs1 : t₁ + t₂ ≤ 1
    · have hfac : (NormedSpace.exp (t₂ • L.gy₀) - NormedSpace.exp ((t₁ + t₂) • L.gy₀))
          L.yslMinus =
          -(NormedSpace.exp (t₂ • L.gy₀) ((NormedSpace.exp (t₁ • L.gy₀) - 1) L.yslMinus)) := by
        simp only [sub_apply, one_apply_eq_self, map_sub]
        rw [add_comm t₁ t₂, ContinuousLinearMap.exp_add_smul_apply]; abel
      rw [hfac, norm_neg, min_eq_right hs1]
      have h1 : ‖(NormedSpace.exp (t₁ • L.gy₀) - 1) L.yslMinus‖ ≤
          C_exp * (t₁ + t₂) * ‖L.yslMinus‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((hexp_sub t₁ ⟨ht₁, by linarith⟩).trans (by gcongr; linarith)) (norm_nonneg _))
      have h2 : ‖NormedSpace.exp (t₂ • L.gy₀) ((NormedSpace.exp (t₁ • L.gy₀) - 1) L.yslMinus)‖ ≤
          K * (C_exp * (t₁ + t₂) * ‖L.yslMinus‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (L.norm_exp_smul_le_of_decay hK hα hdecay ht₂) h1
            (norm_nonneg _) (le_of_lt hK))
      have hcoeff : K * C_exp ≤ K * C_exp + 2 * K + 1 := by linarith [hK]
      exact h2.trans (by
        rw [show K * (C_exp * (t₁ + t₂) * ‖L.yslMinus‖) =
            (K * C_exp) * ‖L.yslMinus‖ * (t₁ + t₂) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) (by linarith))
    · push Not at hs1; rw [min_eq_left (le_of_lt hs1), mul_one]
      have hexp2 := L.norm_exp_smul_le_of_decay hK hα hdecay ht₂
      have hexp12 := L.norm_exp_smul_le_of_decay hK hα hdecay (by linarith : 0 ≤ t₁ + t₂)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by nlinarith)) (norm_nonneg _))
  have hterm2 : ‖(1 - NormedSpace.exp (t₂ • L.gy₀)) L.yslPlus‖ ≤
      (C_exp + K + 1) * ‖L.yslPlus‖ * min 1 (t₁ + t₂) := by
    by_cases hs1 : t₁ + t₂ ≤ 1
    · have hneg_eq : (1 - NormedSpace.exp (t₂ • L.gy₀)) L.yslPlus =
          -((NormedSpace.exp (t₂ • L.gy₀) - 1) L.yslPlus) := by
        simp only [sub_apply, one_apply_eq_self]; abel
      rw [min_eq_right hs1, hneg_eq, norm_neg]
      have h1 : ‖(NormedSpace.exp (t₂ • L.gy₀) - 1) L.yslPlus‖ ≤
          C_exp * (t₁ + t₂) * ‖L.yslPlus‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((hexp_sub t₂ ⟨ht₂, by linarith⟩).trans (by gcongr; linarith)) (norm_nonneg _))
      have hcoeff : C_exp ≤ C_exp + K + 1 := by linarith
      exact h1.trans (by
        rw [show C_exp * (t₁ + t₂) * ‖L.yslPlus‖ = C_exp * ‖L.yslPlus‖ * (t₁ + t₂) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) (by linarith))
    · push Not at hs1; rw [min_eq_left (le_of_lt hs1), mul_one]
      have h2 : ‖(1 : F →L[ℝ] F) - NormedSpace.exp (t₂ • L.gy₀)‖ ≤ C_exp + K + 1 := by
        simpa [norm_sub_rev] using
          (L.norm_exp_smul_sub_one_le_of_decay hK hα hdecay ht₂).trans (by linarith)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  calc
    lyapNorm L _ ≤ c_hi * ‖_‖ := (hnorm_eq _).2
    _ ≤ c_hi * (((K * C_exp + 2 * K + 1) * ‖L.yslMinus‖ +
          (C_exp + K + 1) * ‖L.yslPlus‖) * min 1 (t₁ + t₂)) := by
          gcongr; exact (norm_add_le _ _).trans (by linarith [hterm1, hterm2])
    _ = C_w * min 1 (t₁ + t₂) := by dsimp [C_w]; ring
    _ ≤ R₀ * (1 - Real.exp (-γ * (t₁ + t₂))) := by dsimp [R₀]; nlinarith

/-- Uniform Lyapunov norm bound across arbitrary non-negative `(F_-, F_+)` excursion pairs:
`V (flowYPlus t₂ (flowYMinus t₁ y)) ≤ max (V y) R₀` for all `t₁, t₂ ≥ 0`. -/
theorem exists_flowY_pair_lyap_bound (L : LinearizedSlowFast E F) :
    ∃ c_lo c_hi R₀ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 ≤ R₀ ∧
      ∃ V : F → ℝ,
        (∀ v : F, c_lo * ‖v‖ ≤ V v ∧ V v ≤ c_hi * ‖v‖) ∧
        (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ y : F,
          V (L.flowYPlus t₂ (L.flowYMinus t₁ y)) ≤ max (V y) R₀) := by
  obtain ⟨c_lo, c_hi, γ, R₀, hc_lo, hc_hi_ge, hγ, hR₀, hnorm_eq, htri, hlyap_decay, hw_bound⟩ :=
    L.exists_lyapNorm_pair_offset_bound
  refine ⟨c_lo, c_hi, R₀, hc_lo, hc_hi_ge, hR₀, lyapNorm L, hnorm_eq, fun t₁ t₂ ht₁ ht₂ y ↦ ?_⟩
  have hform : L.flowYPlus t₂ (L.flowYMinus t₁ y) =
      NormedSpace.exp ((t₁ + t₂) • L.gy₀) y +
        ((NormedSpace.exp (t₂ • L.gy₀) - NormedSpace.exp ((t₁ + t₂) • L.gy₀)) L.yslMinus +
          (1 - NormedSpace.exp (t₂ • L.gy₀)) L.yslPlus) := by
    have hcomp (v : F) : NormedSpace.exp (t₂ • L.gy₀) (NormedSpace.exp (t₁ • L.gy₀) v) =
        NormedSpace.exp ((t₁ + t₂) • L.gy₀) v := by
      rw [add_comm t₁ t₂, ContinuousLinearMap.exp_add_smul_apply]
    rw [L.flowYPlus_eq, L.flowYMinus_eq]
    simp only [map_add, map_sub, sub_apply, one_apply_eq_self, hcomp]
    abel
  rw [hform]
  have h1 := (htri _ _).trans (add_le_add (hlyap_decay (t₁ + t₂) (by linarith) y)
    (hw_bound t₁ t₂ ht₁ ht₂))
  have hexp_nonneg : 0 ≤ Real.exp (-γ * (t₁ + t₂)) := Real.exp_nonneg _
  have hexp_le1 : Real.exp (-γ * (t₁ + t₂)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmax1 : lyapNorm L y ≤ max (lyapNorm L y) R₀ := le_max_left _ _
  have hmax2 : R₀ ≤ max (lyapNorm L y) R₀ := le_max_right _ _
  calc
    lyapNorm L (NormedSpace.exp ((t₁ + t₂) • L.gy₀) y +
        ((NormedSpace.exp (t₂ • L.gy₀) - NormedSpace.exp ((t₁ + t₂) • L.gy₀)) L.yslMinus +
          (1 - NormedSpace.exp (t₂ • L.gy₀)) L.yslPlus))
        ≤ Real.exp (-γ * (t₁ + t₂)) * lyapNorm L y +
          R₀ * (1 - Real.exp (-γ * (t₁ + t₂))) := h1
    _ ≤ Real.exp (-γ * (t₁ + t₂)) * max (lyapNorm L y) R₀ +
          max (lyapNorm L y) R₀ * (1 - Real.exp (-γ * (t₁ + t₂))) := by gcongr
    _ = max (lyapNorm L y) R₀ := by ring

/-- **Corollary 1, part 1 (`main.tex:930–931`)**: There exists a closed
bounded subset `ℋ_{∞,y}⁺ ⊆ ℋ_{0,y}⁺` invariant under `R_y`, and for every `R ≥ 0` there exists
`ℓ_min : ℕ` depending only on `R` such that `R_y^ℓ(y) ∈ ℋ_{∞,y}⁺` for all `y ∈ ℋ_{0,y}⁺`
with `‖y‖ ≤ R` and all `ℓ ≥ ℓ_min`. -/
theorem exists_absorbing_ball_returnMapY (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) :
    ∃ H_inf : Set F, IsClosed H_inf ∧ Bornology.IsBounded H_inf ∧
      H_inf ⊆ {y : F | L.TPlus ≤ L.hy₀ y} ∧ MapsTo L.returnMapY H_inf H_inf ∧
      ∀ R : ℝ, 0 ≤ R → ∃ ℓ_min : ℕ, ∀ y : F,
        L.TPlus ≤ L.hy₀ y → ‖y‖ ≤ R → ∀ ℓ ≥ ℓ_min, L.returnMapY^[ℓ] y ∈ H_inf := by
  obtain ⟨c_lo, c_hi, γ, R₀, hc_lo, hc_hi_ge, hγ, _, hnorm_eq, htri, hlyap_decay, hw_bound⟩ :=
    L.exists_lyapNorm_pair_offset_bound
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc_hi_ge
  let R_inf : ℝ := R₀ + 1
  let H_inf : Set F := {y : F | L.TPlus ≤ L.hy₀ y ∧ lyapNorm L y ≤ R_inf}
  have hlyap_step : ∀ y : F, L.TPlus ≤ L.hy₀ y →
      lyapNorm L (L.returnMapY y) ≤
        Real.exp (-γ * (L.returnTimeMinus y + L.returnTimePlus y)) * lyapNorm L y +
          R₀ * (1 - Real.exp (-γ * (L.returnTimeMinus y + L.returnTimePlus y))) := by
    intro y hy; rw [L.returnMapY_eq_formula, add_assoc]
    exact (htri _ _).trans (add_le_add
      (hlyap_decay _ (by linarith [L.returnTimeMinus_pos hrep hy, L.returnTimePlus_pos hrep hy]) y)
      (hw_bound _ _ (le_of_lt (L.returnTimeMinus_pos hrep hy))
        (le_of_lt (L.returnTimePlus_pos hrep hy))))
  have hlyap_cont : Continuous (lyapNorm L) := by
    refine continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    refine ⟨ε / c_hi, div_pos hε hc_hi, fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy; rw [Real.dist_eq, abs_lt]
    have h1 : lyapNorm L y ≤ lyapNorm L x + lyapNorm L (y - x) := by simpa using htri x (y - x)
    have h2 : lyapNorm L x ≤ lyapNorm L y + lyapNorm L (x - y) := by simpa using htri y (x - y)
    have h3 : lyapNorm L (y - x) < ε :=
      ((hnorm_eq _).2.trans_lt ((mul_lt_mul_iff_right₀ hc_hi).2 hy)).trans_eq
        (mul_div_cancel₀ _ (ne_of_gt hc_hi))
    have h4 : lyapNorm L (x - y) < ε := by
      rw [← neg_sub]
      exact ((hnorm_eq _).2.trans_lt (by
        rw [norm_neg]; exact (mul_lt_mul_iff_right₀ hc_hi).2 hy)).trans_eq
        (mul_div_cancel₀ _ (ne_of_gt hc_hi))
    exact ⟨by linarith, by linarith⟩
  refine ⟨H_inf, (isClosed_le continuous_const L.hy₀.continuous).inter
    (isClosed_le hlyap_cont continuous_const),
    isBounded_iff_forall_norm_le.2 ⟨R_inf / c_lo, fun y hy ↦ by
      rw [le_div_iff₀' hc_lo]; exact (hnorm_eq y).1.trans hy.2⟩,
    fun _ h ↦ h.1, ?_, ?_⟩
  · intro y hy; refine ⟨L.mapsTo_returnMapY hrep hy.1, ?_⟩
    have hstep := hlyap_step y hy.1
    have ht₁ := L.returnTimeMinus_pos hrep hy.1; have ht₂ := L.returnTimePlus_pos hrep hy.1
    have hexp_le : Real.exp (-γ * (L.returnTimeMinus y + L.returnTimePlus y)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hexp_nonneg := Real.exp_nonneg (-γ * (L.returnTimeMinus y + L.returnTimePlus y))
    dsimp [R_inf] at hy ⊢; nlinarith [hy.2]
  · intro R hR
    let B₀ : ℝ := max R_inf (c_hi * R)
    obtain ⟨t_low, ht_low, hlow⟩ :=
      L.exists_returnTime_lower_bound hrep (show 0 ≤ B₀ / c_lo by positivity)
    let ρ : ℝ := Real.exp (-γ * t_low)
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    obtain ⟨ℓ_min, hℓ_min⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < 1 / (max 0 (B₀ - R₀) + 1) by positivity) hρ_lt
    refine ⟨ℓ_min, fun y hy hy_norm ↦ ?_⟩
    have hy_B₀ : lyapNorm L y ≤ B₀ :=
      ((hnorm_eq y).2.trans (mul_le_mul_of_nonneg_left hy_norm (le_of_lt hc_hi))).trans
        (le_max_right _ _)
    have horbit_H : ∀ k : ℕ, L.TPlus ≤ L.hy₀ (L.returnMapY^[k] y) := fun k ↦
      (L.mapsTo_returnMapY hrep).iterate k hy
    have hiter : ∀ k : ℕ, lyapNorm L (L.returnMapY^[k] y) ≤ B₀ ∧
        max 0 (lyapNorm L (L.returnMapY^[k] y) - R₀) ≤ ρ ^ k * max 0 (B₀ - R₀) := by
      intro k; induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        exact ⟨hy_B₀, max_le_max_left 0 (sub_le_sub_right hy_B₀ R₀)⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hzk_H := horbit_H k
        have hzk_norm : ‖L.returnMapY^[k] y‖ ≤ B₀ / c_lo := by
          rw [le_div_iff₀' hc_lo]; exact (hnorm_eq _).1.trans ih.1
        have hexp_le : Real.exp (-γ * (L.returnTimeMinus (L.returnMapY^[k] y) +
            L.returnTimePlus (L.returnMapY^[k] y))) ≤ ρ :=
          Real.exp_le_exp.2 (by
            have := (hlow _ hzk_H hzk_norm).1; have := (hlow _ hzk_H hzk_norm).2; nlinarith)
        have hstep := hlyap_step _ hzk_H
        have hR₀_le_B₀ : R₀ ≤ B₀ :=
          (show R₀ ≤ R_inf by dsimp [R_inf]; linarith).trans (le_max_left _ _)
        have hexp_nonneg := Real.exp_nonneg
          (-γ * (L.returnTimeMinus (L.returnMapY^[k] y) + L.returnTimePlus (L.returnMapY^[k] y)))
        have hexp_le1 := hexp_le.trans (le_of_lt hρ_lt)
        have hnext_B₀ : lyapNorm L (L.returnMapY (L.returnMapY^[k] y)) ≤ B₀ := by nlinarith [ih.1]
        have hnext_sub : lyapNorm L (L.returnMapY (L.returnMapY^[k] y)) - R₀ ≤
            ρ * max 0 (lyapNorm L (L.returnMapY^[k] y) - R₀) :=
          (by linarith : lyapNorm L (L.returnMapY (L.returnMapY^[k] y)) - R₀ ≤
              Real.exp (-γ * (L.returnTimeMinus (L.returnMapY^[k] y) +
                L.returnTimePlus (L.returnMapY^[k] y))) *
                (lyapNorm L (L.returnMapY^[k] y) - R₀)).trans
            ((mul_le_mul_of_nonneg_left (le_max_right 0 _) hexp_nonneg).trans
              (mul_le_mul_of_nonneg_right hexp_le (le_max_left 0 _)))
        refine ⟨hnext_B₀, max_le (by positivity) (hnext_sub.trans ?_)⟩
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 (le_of_lt hρ_pos)
    intro ℓ hℓ; refine ⟨horbit_H ℓ, ?_⟩
    have hpow_le : ρ ^ ℓ ≤ ρ ^ ℓ_min :=
      pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt) hℓ
    have hbound1 : ρ ^ ℓ_min * max 0 (B₀ - R₀) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hℓ_min)
        (show 0 ≤ max 0 (B₀ - R₀) + 1 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      nlinarith [pow_nonneg (le_of_lt hρ_pos) ℓ_min]
    have hdiff_le : lyapNorm L (L.returnMapY^[ℓ] y) - R₀ ≤ 1 :=
      (le_max_right 0 _).trans ((hiter ℓ).2.trans
        ((mul_le_mul_of_nonneg_right hpow_le (le_max_left _ _)).trans hbound1))
    dsimp [R_inf]; linarith

/-- **Corollary 1, part 2 (`main.tex:932`)**: On the absorbing set
`ℋ_{∞,y}⁺`, the excursion travel times `t_-(y)` and `t_+(y)` admit uniform positive lower and
upper bounds `0 < t_low < t_up`. -/
theorem exists_uniform_travelTime_bounds (L : LinearizedSlowFast E F)
    (hrep : L.IsRepellingSlidingCase) {H_inf : Set F}
    (hbdd : Bornology.IsBounded H_inf) (hsub : H_inf ⊆ {y : F | L.TPlus ≤ L.hy₀ y}) :
    ∃ t_low t_up : ℝ, 0 < t_low ∧ t_low < t_up ∧
      ∀ y ∈ H_inf, t_low ≤ L.returnTimeMinus y ∧ L.returnTimeMinus y ≤ t_up ∧
        t_low ≤ L.returnTimePlus y ∧ L.returnTimePlus y ≤ t_up := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hbdd
  let R : ℝ := max 0 R₀
  obtain ⟨t_low, ht_low, hlow⟩ := L.exists_returnTime_lower_bound hrep (le_max_left 0 R₀)
  obtain ⟨t_up₀, _, hup⟩ := L.exists_returnTime_upper_bound hrep (le_max_left 0 R₀)
  let t_up : ℝ := max (t_low + 1) t_up₀
  refine ⟨t_low, t_up, ht_low, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ R := (hR₀ y hy).trans (le_max_right 0 R₀)
  exact ⟨(hlow y (hsub hy) hy_norm).1, (hup y (hsub hy) hy_norm).1.trans (le_max_right _ _),
    (hlow y (hsub hy) hy_norm).2, (hup y (hsub hy) hy_norm).2.trans (le_max_right _ _)⟩

end General

end LinearizedSlowFast

end Papers.arxiv_2508_03942
