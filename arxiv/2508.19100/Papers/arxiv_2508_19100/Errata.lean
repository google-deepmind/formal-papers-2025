/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19100.Defs

import Papers.arxiv_2508_19100.AFFGD

/-!
# Errata Counterexamples for Adaptive Control Mechanisms in Gradient Descent

Compiling counterexamples on $f(t) = t^2 / 2$ on $\mathbb{R}$ (`L_s = 1`, `x^\star = 0`)
witnessing four discrepancies in Andrea Iannelli, "Adaptive control mechanisms in gradient
descent algorithms" (`arXiv:2508.19100`), under standard Lean axioms:

* Theorem 1 Eq. `(8a)` (`main.tex:198`):
  `counterexample_lyapunovSmooth_sub_le_golden`, `not_lyapunovSmooth_sub_le_golden`.
* Appendix Eq. `(42)` vs. Theorem 1 Eq. `(8c)` (`main.tex:200, 581`):
  `sqrt_rate_not_implies_linear_rate`, `sqrt_rate_not_implies_linear_rate_concrete`,
  `counterexample_sqrt_rate_same_constant`.
* Appendix Eq. `(56)` (`main.tex:700`):
  `counterexample_affgd_step_ge_bound1`, `not_affgd_step_ge_bound1`.
* Theorem 2 Eq. `(16c)` (`main.tex:314`):
  `counterexample_affgd_grad_tendsto_zero_liminf`, `not_affgd_grad_tendsto_zero_of_limsup`,
  `counterexample_affgd_grad_tendsto_zero_limsup`, `not_affgd_grad_tendsto_zero_of_liminf`.
* Lemma 3 (Eqs. `(21)`–`(22)`, `main.tex:370, 374, 724`):
  `counterexample_lyapunovPerturbedUnsquared`, `not_lyapunovPerturbedUnsquared_sub_le`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section QuadraticHelpers

private lemma quadHalf_base : TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id := by
  have hf_eq : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
    ext t; simp [Real.norm_eq_abs, sq_abs]
  rw [hf_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma quadHalf_gradient (t : ℝ) : gradient (fun s : ℝ ↦ s ^ 2 / 2) t = t :=
  ((quadHalf_base.hasFDerivAt t).hasGradientAt.gradient).trans
    ((InnerProductSpace.toDual ℝ ℝ).symm_apply_apply t)

private lemma quadHalf_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) (gradient (fun t : ℝ ↦ t ^ 2 / 2)) := by
  refine ⟨quadHalf_base.nonneg, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
  · rw [quadHalf_gradient t]; exact quadHalf_base.hasFDerivAt t
  · rw [quadHalf_gradient t₁, quadHalf_gradient t₂]; exact quadHalf_base.lipschitz t₁ t₂

private lemma quadHalf_convexOn : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma quadHalf_zero_mem_minimizerSet :
    (0 : ℝ) ∈ minimizerSet (fun t : ℝ ↦ t ^ 2 / 2) := by
  rw [mem_minimizerSet_iff]; intro y _; norm_num; positivity

private lemma quadHalf_isStandingAssumption : IsStandingAssumption (fun t : ℝ ↦ t ^ 2 / 2) :=
  ⟨isLocallySmooth_of_hasLipschitzGrad one_pos quadHalf_hasLipschitzGrad,
    quadHalf_convexOn, ⟨0, quadHalf_zero_mem_minimizerSet⟩⟩

private lemma quadHalf_optGap (x : ℕ → ℝ) (k : ℕ) :
    optGap (fun t : ℝ ↦ t ^ 2 / 2) x k = (x k) ^ 2 / 2 := by
  rw [optGap_eq_sub_of_mem_minimizerSet quadHalf_zero_mem_minimizerSet]; ring

private lemma quadHalf_seqLocalSmoothness {x : ℕ → ℝ} {k : ℕ} (hne : x (k + 1) ≠ x k) :
    seqLocalSmoothness (fun t : ℝ ↦ t ^ 2 / 2) x k = 1 := by
  rw [seqLocalSmoothness_apply, localSmoothnessEst_apply, quadHalf_gradient, quadHalf_gradient]
  exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

private lemma quadHalf_isGDSeq {α x : ℕ → ℝ} (h : ∀ k : ℕ, x (k + 1) = (1 - α k) * x k) :
    IsGDSeq (fun t : ℝ ↦ t ^ 2 / 2) α x := by
  rw [isGDSeq_iff]; intro k; rw [quadHalf_gradient, smul_eq_mul]; linarith [h k]

private lemma pow_half_add_three_le (k : ℕ) : (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 8 := by
  rw [show k + 3 = 3 + k by omega, pow_add]
  have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

end QuadraticHelpers

section Discrepancy1

/-- **Counterexample to the unguarded golden-ratio Lyapunov bound** (Theorem 1 Eq. `(8a)`,
`main.tex:198`): on $f(t) = t^2 / 2$ over $\mathbb{R}$ with $L_{\mathrm{s}} = 1$,
$\alpha_k \equiv 7/4$, $x_k = (-3/4)^k$, and $x^\star = 0$, all standing and stepsize hypotheses
hold (including $\limsup L_{\mathrm{s}} \alpha_k \ne 2$ and $\liminf \alpha_k \ne 0$), while at
$k = 0$, $V^{\mathrm{s}}_1 - V^{\mathrm{s}}_0 = -7/16 > -693/1024$. -/
theorem counterexample_lyapunovSmooth_sub_le_golden :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let L_s : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 7 / 4
    let x : ℕ → ℝ := fun k ↦ (-3 / 4 : ℝ) ^ k
    let xstar : ℝ := 0
    0 < L_s ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_s f (gradient f) ∧
      IsStandingAssumption f ∧ xstar ∈ minimizerSet f ∧ IsGDSeq f α x ∧
      (∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2) ∧
      Filter.limsup (fun k : ℕ ↦ L_s * α k) atTop ≠ 2 ∧ Filter.liminf α atTop ≠ 0 ∧
      -(α 0 / L_s) * (2 - α 0 * L_s) * (1 + α 0 * L_s) * ‖gradient f (x 1)‖ ^ 2 <
        lyapunovSmooth x xstar 1 - lyapunovSmooth x xstar 0 := by
  refine ⟨one_pos, quadHalf_convexOn, quadHalf_hasLipschitzGrad,
    quadHalf_isStandingAssumption, quadHalf_zero_mem_minimizerSet, ?_, ?_, ?_, ?_, ?_⟩
  · refine quadHalf_isGDSeq fun k ↦ ?_; simp only [pow_succ]; ring
  · intro _; constructor <;> norm_num
  · simp [Filter.limsup_const]; norm_num
  · simp [Filter.liminf_const]
  · rw [lyapunovSmooth_apply, lyapunovSmooth_apply, quadHalf_gradient]
    simp only [pow_zero, pow_one, sub_zero, Real.norm_eq_abs, sq_abs]; norm_num

/-- **Universal refutation on $\mathbb{R}$ of the unguarded golden-ratio Lyapunov inequality**
(Theorem 1 Eq. `(8a)`, `main.tex:198`). -/
theorem not_lyapunovSmooth_sub_le_golden :
    ¬ (∀ (f : ℝ → ℝ) (L_s : ℝ) (α : ℕ → ℝ) (x : ℕ → ℝ) (xstar : ℝ),
      0 < L_s → ConvexOn ℝ univ f → TauCeti.HasLipschitzGrad L_s f (gradient f) →
      IsStandingAssumption f → xstar ∈ minimizerSet f → IsGDSeq f α x →
      (∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2) →
      Filter.limsup (fun k : ℕ ↦ L_s * α k) atTop ≠ 2 → Filter.liminf α atTop ≠ 0 →
      ∀ k : ℕ, lyapunovSmooth x xstar (k + 1) - lyapunovSmooth x xstar k ≤
        -(α k / L_s) * (2 - α k * L_s) * (1 + α k * L_s) * ‖gradient f (x (k + 1))‖ ^ 2) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := counterexample_lyapunovSmooth_sub_le_golden
  linarith [h _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 0]

end Discrepancy1

section Discrepancy2

/-- **Strict separation between $\mathcal{O}(1/k)$ and $\mathcal{O}(1/\sqrt{k})$ bounds with the
same constant** (`main.tex:581`): for any $L_{\mathrm{s}}, c_2, d > 0$ and $k \ge 2$, the
$\mathcal{O}(1/k)$ rate bound is strictly smaller than the $\mathcal{O}(1/\sqrt{k})$ bound with
the same constant $c_2$. -/
theorem sqrt_rate_not_implies_linear_rate {L_s c₂ d : ℝ} (hLs : 0 < L_s) (hc₂ : 0 < c₂)
    (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k) :
    (L_s / c₂) * (d / (k : ℝ)) < (L_s / c₂) * (d / Real.sqrt (k : ℝ)) := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_lt : Real.sqrt (k : ℝ) < (k : ℝ) := by
    by_contra! hle
    have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ))
    nlinarith
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hd hsq_pos hsq_lt) (div_pos hLs hc₂)

/-- Concrete instance of `sqrt_rate_not_implies_linear_rate` at $L_{\mathrm{s}} = 1$, $c_2 = 1$,
$d = 1$, and $k = 4$ ($1/4 < 1/2$). -/
theorem sqrt_rate_not_implies_linear_rate_concrete :
    (1 / 1 : ℝ) * (1 / ((4 : ℕ) : ℝ)) < (1 / 1 : ℝ) * (1 / Real.sqrt ((4 : ℕ) : ℝ)) :=
  sqrt_rate_not_implies_linear_rate one_pos one_pos one_pos (by norm_num)

/-- Explicit gradient-descent witness on $f(t) = t^2 / 2$ ($L_{\mathrm{s}} = 1$,
$\alpha_k \equiv 1/100$, $x_k = (99/100)^k$, $x^\star = 0$) showing that
$c_2 = \sqrt{20099 / 10^6}$ satisfies the $\mathcal{O}(1/\sqrt{k})$ bound (`main.tex:581`)
for all $k \ge 1$ yet violates the $\mathcal{O}(1/k)$ bound (Theorem 1 Eq. `(8c)`,
`main.tex:200`) at $k = 100$ with the same constant $c_2$. -/
theorem counterexample_sqrt_rate_same_constant :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let L_s : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1 / 100
    let x : ℕ → ℝ := fun k ↦ (99 / 100 : ℝ) ^ k
    let xstar : ℝ := 0
    let c₂ : ℝ := Real.sqrt (20099 / 1000000)
    0 < L_s ∧ 0 < c₂ ∧ IsStandingAssumption f ∧ xstar ∈ minimizerSet f ∧
      IsGDSeq f α x ∧ (∀ k : ℕ, L_s * α k ∈ Ioo (0 : ℝ) 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖gradient f (x k)‖ ≤ (L_s / c₂) * (‖x 0 - xstar‖ / Real.sqrt (k : ℝ))) ∧
      (L_s / c₂) * (‖x 0 - xstar‖ / ((100 : ℕ) : ℝ)) < ‖gradient f (x 100)‖ := by
  have hc₂_pos : 0 < Real.sqrt (20099 / 1000000) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨one_pos, hc₂_pos, quadHalf_isStandingAssumption,
    quadHalf_zero_mem_minimizerSet, ?_, ?_, ?_, ?_⟩
  · refine quadHalf_isGDSeq fun k ↦ ?_; simp only [pow_succ]; ring
  · intro _; constructor <;> norm_num
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_rel : ((99 / 100 : ℝ) ^ 2) ^ k =
        (99 / 100 : ℝ) ^ 2 * ((99 / 100 : ℝ) ^ 2) ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ, mul_comm]
    have hsum_ge : (k : ℝ) * ((99 / 100 : ℝ) ^ 2) ^ (k - 1) ≤
        ∑ j ∈ Finset.range k, ((99 / 100 : ℝ) ^ 2) ^ j :=
      calc (k : ℝ) * ((99 / 100 : ℝ) ^ 2) ^ (k - 1)
          = ∑ _j ∈ Finset.range k, ((99 / 100 : ℝ) ^ 2) ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range k, ((99 / 100 : ℝ) ^ 2) ^ j :=
            Finset.sum_le_sum fun j hj ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by have := Finset.mem_range.mp hj; omega)
    have hgeom : (1 - (99 / 100 : ℝ) ^ 2) * ∑ j ∈ Finset.range k, ((99 / 100 : ℝ) ^ 2) ^ j =
        1 - ((99 / 100 : ℝ) ^ 2) ^ k := by
      have hg := geom_sum_mul ((99 / 100 : ℝ) ^ 2) k; linarith
    have h1 : (k : ℝ) * (20099 / 1000000 : ℝ) * ((99 / 100 : ℝ) ^ k) ^ 2 ≤ 1 := by
      calc (k : ℝ) * (20099 / 1000000 : ℝ) * ((99 / 100 : ℝ) ^ k) ^ 2
          = (k : ℝ) * ((20099 / 1000000 : ℝ) * (99 / 100 : ℝ) ^ 2) *
              ((99 / 100 : ℝ) ^ 2) ^ (k - 1) := by
            rw [← pow_mul, mul_comm k 2, pow_mul, hpow_rel]; ring
        _ ≤ (k : ℝ) * (1 - (99 / 100 : ℝ) ^ 2) * ((99 / 100 : ℝ) ^ 2) ^ (k - 1) := by
            have h99 : (20099 / 1000000 : ℝ) * (99 / 100 : ℝ) ^ 2 ≤
                1 - (99 / 100 : ℝ) ^ 2 := by norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h99 hk_pos.le) (by positivity)
        _ ≤ (1 - (99 / 100 : ℝ) ^ 2) * ∑ j ∈ Finset.range k, ((99 / 100 : ℝ) ^ 2) ^ j := by
            rw [mul_comm (k : ℝ) _, mul_assoc]
            exact mul_le_mul_of_nonneg_left hsum_ge (by norm_num)
        _ ≤ 1 := by rw [hgeom]; linarith [show (0 : ℝ) ≤ ((99 / 100 : ℝ) ^ 2) ^ k by positivity]
    have hden_pos : 0 < (k : ℝ) * (20099 / 1000000 : ℝ) := by positivity
    have hsq_le : ((99 / 100 : ℝ) ^ k) ^ 2 ≤
        ((1 / Real.sqrt (20099 / 1000000)) * (1 / Real.sqrt (k : ℝ))) ^ 2 := by
      refine ((le_div_iff₀' hden_pos).mpr h1).trans_eq ?_
      rw [mul_pow, one_div_pow, one_div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hk_pos.le]
      field_simp [hk_pos.ne']
    rw [quadHalf_gradient]; simp only [pow_zero, sub_zero]
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hrhs_nn : 0 ≤ (1 / Real.sqrt (20099 / 1000000)) * (1 / Real.sqrt (k : ℝ)) := by
      positivity
    nlinarith [show (0 : ℝ) ≤ (99 / 100 : ℝ) ^ k by positivity]
  · have h50 : (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ 50 := by norm_num
    have h100 : (1 / 4 : ℝ) ≤ (99 / 100 : ℝ) ^ 100 := by
      rw [show (99 / 100 : ℝ) ^ 100 = ((99 / 100 : ℝ) ^ 50) ^ 2 by ring]; nlinarith
    have hlt_sq : ((1 / Real.sqrt (20099 / 1000000)) * (1 / ((100 : ℕ) : ℝ))) ^ 2 <
        (1 / 4 : ℝ) ^ 2 := by rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : (1 / Real.sqrt (20099 / 1000000)) * (1 / ((100 : ℕ) : ℝ)) < 1 / 4 := by
      nlinarith [show 0 ≤ (1 / Real.sqrt (20099 / 1000000)) * (1 / ((100 : ℕ) : ℝ)) by positivity]
    rw [quadHalf_gradient]; simp only [pow_zero, sub_zero]
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith

end Discrepancy2

section Discrepancy3

/-- **Counterexample to `main.tex:700`**: on $f(t) = t^2 / 2$ with
$\alpha_{\mathrm{init}} = 1/16$, $\gamma_{\mathrm{init}} = 1/2$, $\gamma_k \equiv 1/2$,
$\alpha_0 = 1/4$, $\alpha_k = 1/2$ ($k \ge 1$), and $x_0 = 1$, $x_k = \frac{3}{4} 2^{-(k-1)}$
($k \ge 1$), every standing and AFFGD hypothesis holds while $\alpha_0 = 1/4 < 1/2 =
\gamma_0 / L_0$. -/
theorem counterexample_affgd_step_ge_bound1 :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let α_init : ℝ := 1 / 16
    let γ_init : ℝ := 1 / 2
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let α : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else 1 / 2
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)
    IsStandingAssumption f ∧ IsGDSeq f α x ∧ IsAFFGDStepSeq f x α_init γ_init α γ ∧
      α 0 < γ 0 / seqLocalSmoothness f x 0 := by
  dsimp only
  have hx_pos : ∀ k : ℕ, 0 < if k = 0 then (1 : ℝ) else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) :=
    fun k ↦ by cases k <;> positivity
  have hrec : ∀ k : ℕ,
      (if k + 1 = 0 then (1 : ℝ) else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1 - 1)) =
        (1 - if k = 0 then (1 / 4 : ℝ) else 1 / 2) *
          (if k = 0 then 1 else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := fun k ↦ by
    cases k with | zero => simp; norm_num | succ m => simp [pow_succ]; ring
  have hL : ∀ k : ℕ, seqLocalSmoothness (fun t : ℝ ↦ t ^ 2 / 2)
      (fun k ↦ if k = 0 then 1 else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) k = 1 := fun k ↦ by
    refine quadHalf_seqLocalSmoothness ?_; rw [hrec k]
    have hα_pos : 0 < if k = 0 then (1 / 4 : ℝ) else 1 / 2 := by cases k <;> norm_num
    nlinarith [hx_pos k]
  refine ⟨quadHalf_isStandingAssumption, quadHalf_isGDSeq hrec, ?_, ?_⟩
  · rw [isAFFGDStepSeq_iff]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun k ↦ ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
    conv_rhs =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hL k]; exact one_ne_zero)]
    rw [affgdBound1_apply, affgdBound2_apply, hL k]
    rcases k with _ | _ | m
    · simp [prevAlpha_zero, prevGamma_zero]; norm_num
    · simp [prevAlpha_succ, prevGamma_succ]; norm_num
    · simp [prevAlpha_succ, prevGamma_succ]; norm_num
  · rw [hL 0]; norm_num

/-- Universal refutation of `main.tex:700` ($\alpha_k \ge \gamma_k / L_k$). -/
theorem not_affgd_step_ge_bound1 :
    ¬ (∀ (f : ℝ → ℝ) (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (x : ℕ → ℝ),
      IsStandingAssumption f → IsGDSeq f α x → IsAFFGDStepSeq f x α_init γ_init α γ →
      ∀ k : ℕ, γ k / seqLocalSmoothness f x k ≤ α k) := by
  intro h
  obtain ⟨hsa, hgd, hstep, hlt⟩ := counterexample_affgd_step_ge_bound1
  have hle := h _ _ _ _ _ _ hsa hgd hstep 0; linarith

private lemma affgd_liminf_counterexample_lb :
    ∀ k : ℕ, 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) ≤
      Nat.rec (1 : ℝ) (fun m xm ↦ (1 - (1 / 2 : ℝ) ^ (m + 2)) * xm) k
  | 0 => by norm_num
  | k + 1 => by
    have ih := affgd_liminf_counterexample_lb k
    set p : ℝ := (1 / 2 : ℝ) ^ (k + 3)
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 / 8 := pow_half_add_three_le k
    have h2p : (1 / 2 : ℝ) ^ (k + 2) = 2 * p := by
      dsimp only [p]; rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
    have h4p : (1 / 2 : ℝ) ^ (k + 1) = 4 * p := by
      dsimp only [p]; rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
    change 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) ≤ (1 - (1 / 2 : ℝ) ^ (k + 2)) *
      Nat.rec (1 : ℝ) (fun m xm ↦ (1 - (1 / 2 : ℝ) ^ (m + 2)) * xm) k
    rw [h2p]; rw [h4p] at ih
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - 2 * p)
    nlinarith [show 8 * p ^ 2 ≤ p by nlinarith]

/-- **Counterexample to unguarded AFFGD gradient-norm convergence when $\liminf \gamma_k = 0$**
(Theorem 2 Eq. `(16c)`, `main.tex:314`): on $f(t) = t^2 / 2$ over $\mathbb{R}$ with
$\alpha_{\mathrm{init}} = 1/2$, $\gamma_{\mathrm{init}} = 1/2$, and
$\gamma_k = \alpha_k = 2^{-(k+2)}$, all standing and AFFGD hypotheses hold (and
$\limsup \gamma_k = 0 \ne 1$), yet $x_k \ge 1/2 + 2^{-(k+1)} > 1/2$, so
$\|\nabla f(x_k)\| \ge 1/2 \not\to 0$. -/
theorem counterexample_affgd_grad_tendsto_zero_liminf :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let α_init : ℝ := 1 / 2
    let γ_init : ℝ := 1 / 2
    let γ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
    let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
    let x : ℕ → ℝ := Nat.rec 1 (fun k xk ↦ (1 - (1 / 2 : ℝ) ^ (k + 2)) * xk)
    IsStandingAssumption f ∧ (0 : ℝ) ∈ minimizerSet f ∧ IsGDSeq f α x ∧
      IsAFFGDStepSeq f x α_init γ_init α γ ∧
      Filter.limsup γ atTop ≠ 1 ∧ Filter.liminf γ atTop = 0 ∧
      (∀ k : ℕ, 1 / 2 ≤ ‖gradient f (x k)‖) ∧
      ¬ Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  dsimp only
  let x : ℕ → ℝ := Nat.rec 1 (fun k xk ↦ (1 - (1 / 2 : ℝ) ^ (k + 2)) * xk)
  have hx_pos : ∀ k : ℕ, 1 / 2 < x k := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [affgd_liminf_counterexample_lb k]
  have hrec : ∀ k : ℕ, x (k + 1) = (1 - (1 / 2 : ℝ) ^ (k + 2)) * x k := fun _ ↦ rfl
  have hL : ∀ k : ℕ, seqLocalSmoothness (fun t : ℝ ↦ t ^ 2 / 2) x k = 1 := fun k ↦ by
    refine quadHalf_seqLocalSmoothness ?_; rw [hrec k]
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) by positivity, hx_pos k]
  have hγ_mem : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 2) ∈ Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have hγ_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ((1 / 2 : ℝ) ^ 2)
    rw [zero_mul] at hpow
    exact hpow.congr fun k ↦ (pow_add (1 / 2 : ℝ) k 2).symm
  have hgrad_lb : ∀ k : ℕ, 1 / 2 ≤ ‖gradient (fun t : ℝ ↦ t ^ 2 / 2) (x k)‖ := fun k ↦ by
    rw [quadHalf_gradient, Real.norm_eq_abs, abs_of_pos (by linarith [hx_pos k])]
    exact (hx_pos k).le
  refine ⟨quadHalf_isStandingAssumption, quadHalf_zero_mem_minimizerSet,
    quadHalf_isGDSeq hrec, ?_, ?_, hγ_tend.liminf_eq, hgrad_lb, ?_⟩
  · rw [isAFFGDStepSeq_iff]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun k ↦ ⟨hγ_mem k, ?_⟩⟩
    conv_rhs =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hL k]; exact one_ne_zero)]
    rw [affgdBound1_apply, affgdBound2_apply, hL k, div_one]; refine (min_eq_left ?_).symm
    cases k with
    | zero => rw [prevAlpha_zero, prevGamma_zero]; norm_num
    | succ m =>
      rw [prevAlpha_succ, prevGamma_succ]
      set u : ℝ := (1 / 2 : ℝ) ^ (m + 3)
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / 8 := pow_half_add_three_le m
      have hm2 : (1 / 2 : ℝ) ^ (m + 2) = 2 * u := by
        dsimp only [u]; rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
      have hden_tot : 0 < u ^ 2 * (1 - (2 * u) ^ 2) :=
        mul_pos (sq_pos_of_pos hu_pos) (by nlinarith)
      rw [hm2, div_mul_div_comm, le_div_iff₀ hden_tot]
      nlinarith [show u ^ 2 ≤ 1 / 64 by nlinarith]
  · rw [hγ_tend.limsup_eq]; norm_num
  · intro ht; linarith [ge_of_tendsto ht (Eventually.of_forall hgrad_lb)]

/-- **Universal refutation on $\mathbb{R}$ of AFFGD gradient-norm convergence without
$\liminf \gamma_k \ne 0$** (Theorem 2 Eq. `(16c)`, `main.tex:314`), even when
$\limsup \gamma_k \ne 1$. -/
theorem not_affgd_grad_tendsto_zero_of_limsup :
    ¬ (∀ (f : ℝ → ℝ) (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (x : ℕ → ℝ),
      IsStandingAssumption f → IsGDSeq f α x → IsAFFGDStepSeq f x α_init γ_init α γ →
      Filter.limsup γ atTop ≠ 1 → Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0)) := by
  intro h
  obtain ⟨hsa, _, hgd, hstep, hlim, _, _, hntend⟩ := counterexample_affgd_grad_tendsto_zero_liminf
  exact hntend (h _ _ _ _ _ _ hsa hgd hstep hlim)

private lemma affgd_limsup_counterexample_alpha_bounds {α γ : ℕ → ℝ}
    (hγ : ∀ k : ℕ, γ k = 1 - (1 / 2 : ℝ) ^ (k + 3))
    (hα0 : α 0 = ((1 / 4 : ℝ) / (γ 0) ^ 2) * ((1 - (γ 0) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2)))
    (hαs : ∀ k : ℕ, α (k + 1) = (α k / (γ (k + 1)) ^ 2) *
      ((1 - (γ (k + 1)) ^ 2) / (1 - (γ k) ^ 2))) :
    ∀ k : ℕ, 0 < α k ∧ α k ≤ (5 / 49 : ℝ) * (2 / 3 : ℝ) ^ k
  | 0 => by have h0 : γ 0 = 7 / 8 := by rw [hγ 0]; norm_num
            rw [hα0, h0]; norm_num
  | k + 1 => by
    obtain ⟨hk_pos, hk_le⟩ := affgd_limsup_counterexample_alpha_bounds hγ hα0 hαs k
    set ε : ℝ := (1 / 2 : ℝ) ^ (k + 3)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 8 := pow_half_add_three_le k
    have hγk : γ k = 1 - ε := hγ k
    have hγk1 : γ (k + 1) = 1 - ε / 2 := by
      rw [hγ (k + 1)]; dsimp only [ε]; rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
    have h1_γk : 0 < 1 - (γ k) ^ 2 := by rw [hγk]; nlinarith
    have h1_γk1 : 0 < 1 - (γ (k + 1)) ^ 2 := by rw [hγk1]; nlinarith
    have hγk1_pos : 0 < γ (k + 1) := by linarith
    have hratio_le : 3 * (1 - (γ (k + 1)) ^ 2) ≤ 2 * (γ (k + 1)) ^ 2 * (1 - (γ k) ^ 2) := by
      rw [hγk, hγk1]
      have hsq : (15 / 16 : ℝ) ^ 2 ≤ (1 - ε / 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left
        (by nlinarith : 3 * (1 - ε / 4) ≤ 2 * (1 - ε / 2) ^ 2 * (2 - ε)) hε_pos.le]
    have hstep_le : α (k + 1) ≤ (2 / 3) * α k := by
      rw [hαs k, div_mul_div_comm, div_le_iff₀ (mul_pos (sq_pos_of_pos hγk1_pos) h1_γk)]
      nlinarith [mul_le_mul_of_nonneg_left hratio_le hk_pos.le]
    refine ⟨by rw [hαs k]; positivity, hstep_le.trans ?_⟩
    calc (2 / 3 : ℝ) * α k ≤ (2 / 3 : ℝ) * ((5 / 49 : ℝ) * (2 / 3 : ℝ) ^ k) := by gcongr
      _ = (5 / 49 : ℝ) * (2 / 3 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma affgd_limsup_counterexample_x_bounds {α x : ℕ → ℝ}
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_le : ∀ k : ℕ, α k ≤ (5 / 49 : ℝ) * (2 / 3 : ℝ) ^ k)
    (hx0 : x 0 = 1) (hxs : ∀ k : ℕ, x (k + 1) = (1 - α k) * x k) :
    ∀ k : ℕ, 34 / 49 + (15 / 49 : ℝ) * (2 / 3 : ℝ) ^ k ≤ x k ∧ x k ≤ 1
  | 0 => by rw [hx0]; norm_num
  | k + 1 => by
    obtain ⟨hk_lb, hk_ub⟩ := affgd_limsup_counterexample_x_bounds hα_pos hα_le hx0 hxs k
    have hα_lt1 : α k < 1 := by
      linarith [hα_le k,
        pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1) (n := k)]
    have hx_nn : 0 ≤ x k := by
      linarith [hk_lb, show (0 : ℝ) ≤ (15 / 49 : ℝ) * (2 / 3 : ℝ) ^ k by positivity]
    rw [hxs k]
    refine ⟨?_, by nlinarith [hα_pos k]⟩
    have hprod : α k * x k ≤ (5 / 49 : ℝ) * (2 / 3 : ℝ) ^ k :=
      (mul_le_of_le_one_right (hα_pos k).le hk_ub).trans (hα_le k)
    rw [pow_succ]; linarith

/-- **Counterexample to unguarded AFFGD gradient-norm convergence when $\limsup \gamma_k = 1$**
(Theorem 2 Eq. `(16c)`, `main.tex:314`, even with $\liminf \gamma_k \ne 0$): on
$f(t) = t^2 / 2$ over $\mathbb{R}$ with $\alpha_{\mathrm{init}} = 1/4$,
$\gamma_{\mathrm{init}} = 1/2$, $\gamma_k = 1 - 2^{-(k+3)}$, and $\alpha_k = \alpha_k^{(2)}$, all
standing and AFFGD hypotheses hold (and $\liminf \gamma_k = 1 \ne 0$), while
$x_k \ge 34/49 > 1/2$, so $\|\nabla f(x_k)\| \ge 1/2 \not\to 0$. -/
theorem counterexample_affgd_grad_tendsto_zero_limsup :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let α_init : ℝ := 1 / 4
    let γ_init : ℝ := 1 / 2
    let γ : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 3)
    let α : ℕ → ℝ := Nat.rec
      ((α_init / (γ 0) ^ 2) * ((1 - (γ 0) ^ 2) / (1 - γ_init ^ 2)))
      (fun k ak ↦ (ak / (γ (k + 1)) ^ 2) * ((1 - (γ (k + 1)) ^ 2) / (1 - (γ k) ^ 2)))
    let x : ℕ → ℝ := Nat.rec 1 (fun k xk ↦ (1 - α k) * xk)
    IsStandingAssumption f ∧ (0 : ℝ) ∈ minimizerSet f ∧ IsGDSeq f α x ∧
      IsAFFGDStepSeq f x α_init γ_init α γ ∧
      Filter.liminf γ atTop ≠ 0 ∧ Filter.limsup γ atTop = 1 ∧
      (∀ k : ℕ, 1 / 2 ≤ ‖gradient f (x k)‖) ∧
      ¬ Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  dsimp only
  let γ : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 3)
  let α : ℕ → ℝ := Nat.rec
    (((1 / 4 : ℝ) / (γ 0) ^ 2) * ((1 - (γ 0) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2)))
    (fun k ak ↦ (ak / (γ (k + 1)) ^ 2) * ((1 - (γ (k + 1)) ^ 2) / (1 - (γ k) ^ 2)))
  let x : ℕ → ℝ := Nat.rec 1 (fun k xk ↦ (1 - α k) * xk)
  have hα_b := affgd_limsup_counterexample_alpha_bounds (α := α) (γ := γ)
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl)
  have hx_b := affgd_limsup_counterexample_x_bounds (α := α) (x := x)
    (fun k ↦ (hα_b k).1) (fun k ↦ (hα_b k).2) rfl (fun _ ↦ rfl)
  have hx_pos : ∀ k : ℕ, 1 / 2 < x k := fun k ↦ by
    linarith [(hx_b k).1, show (0 : ℝ) ≤ (15 / 49 : ℝ) * (2 / 3 : ℝ) ^ k by positivity]
  have hrec : ∀ k : ℕ, x (k + 1) = (1 - α k) * x k := fun _ ↦ rfl
  have hL : ∀ k : ℕ, seqLocalSmoothness (fun t : ℝ ↦ t ^ 2 / 2) x k = 1 := fun k ↦ by
    refine quadHalf_seqLocalSmoothness ?_; rw [hrec k]; nlinarith [(hα_b k).1, hx_pos k]
  have hγ_ge : ∀ k : ℕ, 7 / 8 ≤ γ k := fun k ↦ by
    dsimp only [γ]; linarith [pow_half_add_three_le k]
  have hγ_mem : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by linarith [hγ_ge k],
      by dsimp only [γ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) by positivity]⟩
  have hγ_tend : Tendsto γ atTop (𝓝 1) := by
    have hsub := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ((1 / 2 : ℝ) ^ 3)
    rw [zero_mul] at hsub
    simpa [γ] using tendsto_const_nhds.sub (hsub.congr fun k ↦ (pow_add (1 / 2 : ℝ) k 3).symm)
  have hgrad_lb : ∀ k : ℕ, 1 / 2 ≤ ‖gradient (fun t : ℝ ↦ t ^ 2 / 2) (x k)‖ := fun k ↦ by
    rw [quadHalf_gradient, Real.norm_eq_abs, abs_of_pos (by linarith [hx_pos k])]
    exact (hx_pos k).le
  refine ⟨quadHalf_isStandingAssumption, quadHalf_zero_mem_minimizerSet,
    quadHalf_isGDSeq hrec, ?_, ?_, hγ_tend.limsup_eq, hgrad_lb, ?_⟩
  · rw [isAFFGDStepSeq_iff]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun k ↦ ⟨hγ_mem k, ?_⟩⟩
    conv_rhs =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hL k]; exact one_ne_zero)]
    rw [affgdBound1_apply, affgdBound2_apply, hL k, div_one]
    have hb2_eq : α k = (prevAlpha (1 / 4) α k / (γ k) ^ 2) *
        ((1 - (γ k) ^ 2) / (1 - (prevGamma (1 / 2) γ k) ^ 2)) := by
      cases k with | zero => simp [prevAlpha_zero, prevGamma_zero, α] | succ m => rfl
    have hα_lt_γ : α k ≤ γ k := by
      have hp1 : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [(hα_b k).2, hγ_ge k]
    rw [← hb2_eq, min_eq_right hα_lt_γ]
  · rw [hγ_tend.liminf_eq]; norm_num
  · intro ht; linarith [ge_of_tendsto ht (Eventually.of_forall hgrad_lb)]

/-- **Universal refutation on $\mathbb{R}$ of AFFGD gradient-norm convergence without
$\limsup \gamma_k \ne 1$** (Theorem 2 Eq. `(16c)`, `main.tex:314`), even when
$\liminf \gamma_k \ne 0$. -/
theorem not_affgd_grad_tendsto_zero_of_liminf :
    ¬ (∀ (f : ℝ → ℝ) (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (x : ℕ → ℝ),
      IsStandingAssumption f → IsGDSeq f α x → IsAFFGDStepSeq f x α_init γ_init α γ →
      Filter.liminf γ atTop ≠ 0 → Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0)) := by
  intro h
  obtain ⟨hsa, _, hgd, hstep, hlim, _, _, hntend⟩ := counterexample_affgd_grad_tendsto_zero_limsup
  exact hntend (h _ _ _ _ _ _ hsa hgd hstep hlim)

end Discrepancy3

section Discrepancy4

/-- **Counterexample to the un-squared perturbation Lyapunov inequality**
(Lemma 3 Eqs. `(21)`–`(22)`, `main.tex:370, 374`): for `lyapunovPerturbedUnsquared` on
$f(t) = t^2 / 2$ over $\mathbb{R}$,
$x^\star = 0$, $\alpha_{\mathrm{init}} = 6$, $\gamma_k \equiv 1/2$, $a_0 = 1/4$,
$a_k = 1/3$ ($k \ge 1$), $\alpha_0 = 2$, $\alpha_k = 3/2$ ($k \ge 1$), $x_0 = 1$,
$x_k = -(-1/2)^{k-1}$ ($k \ge 1$), all standing and perturbation hypotheses hold while
`-22 < -9` at $k = 0$. -/
theorem counterexample_lyapunovPerturbedUnsquared :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let xstar : ℝ := 0
    let α_init : ℝ := 6
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else 1 / 3
    let α : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 3 / 2
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)
    IsStandingAssumption f ∧ xstar ∈ minimizerSet f ∧ IsGDSeq f α x ∧
      (∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k : ℕ, a k ∈ Ioc (0 : ℝ) (γ k)) ∧
      (∀ k : ℕ, 0 < seqLocalSmoothness f x k) ∧
      (∀ k : ℕ, α k = γ k / (a k * seqLocalSmoothness f x k)) ∧
      -((prevAlpha α_init α 0) ^ 2 / (α 0) ^ 2 - (γ 0) ^ 2 / (a 0) ^ 2) *
          ‖x 1 - x 0‖ ^ 2 - 2 * α 0 * optGap f x 1 <
        lyapunovPerturbedUnsquared x α_init α xstar 1 -
          lyapunovPerturbedUnsquared x α_init α xstar 0 := by
  dsimp only
  have hx_ne : ∀ k : ℕ,
      (if k = 0 then (1 : ℝ) else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)) ≠ 0 := fun k ↦ by
    cases k with
    | zero => norm_num
    | succ m => exact mul_ne_zero (by norm_num) (pow_ne_zero m (by norm_num))
  have hrec : ∀ k : ℕ,
      (if k + 1 = 0 then (1 : ℝ) else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k + 1 - 1)) =
        (1 - if k = 0 then (2 : ℝ) else 3 / 2) *
          (if k = 0 then 1 else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)) := fun k ↦ by
    cases k with | zero => simp; norm_num | succ m => simp [pow_succ]; ring
  have hL : ∀ k : ℕ, seqLocalSmoothness (fun t : ℝ ↦ t ^ 2 / 2)
      (fun k ↦ if k = 0 then 1 else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)) k = 1 := fun k ↦ by
    refine quadHalf_seqLocalSmoothness ?_; rw [hrec k]
    have hα_ne : (if k = 0 then (2 : ℝ) else 3 / 2) ≠ 0 := by cases k <;> norm_num
    intro heq
    rcases mul_eq_zero.mp (by linarith : (if k = 0 then (2 : ℝ) else 3 / 2) *
        (if k = 0 then (1 : ℝ) else (-1 : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)) = 0) with h0 | h0
    exacts [hα_ne h0, hx_ne k h0]
  refine ⟨quadHalf_isStandingAssumption, quadHalf_zero_mem_minimizerSet,
    quadHalf_isGDSeq hrec, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro k; cases k <;> constructor <;> norm_num
  · intro k; rw [hL k]; exact one_pos
  · intro k; rw [hL k]; cases k <;> norm_num
  · rw [lyapunovPerturbedUnsquared_apply, lyapunovPerturbedUnsquared_apply,
      quadHalf_optGap, prevAlpha_zero, prevAlpha_succ]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, tsub_self, pow_zero,
      mul_one, Nat.add_one_sub_one, pow_one, sub_zero, Real.norm_eq_abs, sq_abs]
    norm_num

/-- **Universal refutation on $\mathbb{R}$ of the un-squared perturbation Lyapunov inequality**
(Lemma 3 Eqs. `(21)`–`(22)`, `main.tex:370, 374`). -/
theorem not_lyapunovPerturbedUnsquared_sub_le :
    ¬ (∀ (f : ℝ → ℝ) (α_init : ℝ) (α γ a : ℕ → ℝ) (x : ℕ → ℝ) (xstar : ℝ),
      IsStandingAssumption f → xstar ∈ minimizerSet f → IsGDSeq f α x →
      (∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) → (∀ k : ℕ, a k ∈ Ioc (0 : ℝ) (γ k)) →
      (∀ k : ℕ, 0 < seqLocalSmoothness f x k) →
      (∀ k : ℕ, α k = γ k / (a k * seqLocalSmoothness f x k)) →
      ∀ k : ℕ, lyapunovPerturbedUnsquared x α_init α xstar (k + 1) -
          lyapunovPerturbedUnsquared x α_init α xstar k ≤
        -((prevAlpha α_init α k) ^ 2 / (α k) ^ 2 - (γ k) ^ 2 / (a k) ^ 2) *
            ‖x (k + 1) - x k‖ ^ 2 - 2 * α k * optGap f x (k + 1)) := by
  intro h
  obtain ⟨hsa, hmin, hgd, hγ, ha, hL, hlaw, _⟩ := counterexample_lyapunovPerturbedUnsquared
  linarith [h _ (6 : ℝ) _ _ _ _ _ hsa hmin hgd hγ ha hL hlaw 0]

end Discrepancy4

end Papers.arxiv_2508_19100
