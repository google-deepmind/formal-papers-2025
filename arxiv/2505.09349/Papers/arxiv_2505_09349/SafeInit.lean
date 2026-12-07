/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.SafetySet

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Safe Dual Initialization and Perturbed Minibatch Gradient Descent

Safety and convergence analysis for the initialization stage of the Safe Convex-Constraint
Stochastic Algorithm (SCSA), establishing feasibility preservation of Lagrangian descent methods,
perturbed gradient descent contraction under relative gradient error, coordinatewise-to-Euclidean
minibatch sub-Gaussian concentration, and high-probability safe convergence of stopping-aware
minibatch stochastic gradient descent.

## Main declarations

* `Papers.arxiv_2505_09349.mem_feasibleSet_of_lagrangian_le_init`,
  `Papers.arxiv_2505_09349.g_lt_zero_of_lagrangian_le_of_lt`,
  `Papers.arxiv_2505_09349.g_lt_zero_of_lagrangian_lt_init`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_lagrangian_le_div_alpha`,
  `Papers.arxiv_2505_09349.forall_mem_feasibleSet_of_descent`,
  `Papers.arxiv_2505_09349.forall_le_mem_feasibleSet_of_descent`: safe dual initialization and
  feasibility preservation along Lagrangian descent trajectories.
* `Papers.arxiv_2505_09349.lagrangian_step_sub_le_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_sub_le_half_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_le_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_descent_half_inv`,
  `Papers.arxiv_2505_09349.norm_exact_le_three_halves_norm_tilde`,
  `Papers.arxiv_2505_09349.norm_err_le_half_norm_tilde_of_le_third`,
  `Papers.arxiv_2505_09349.two_mul_strongConvex_sub_le_norm_grad_sq`,
  `Papers.arxiv_2505_09349.lagrangian_step_contract_of_disturb`: quantitative descent,
  Polyak–Łojasiewicz inequality, and geometric contraction for perturbed gradient steps.
* `Papers.arxiv_2505_09349.gradMinibatch`,
  `Papers.arxiv_2505_09349.measureReal_norm_gradMinibatch_sub_ge_le`,
  `Papers.arxiv_2505_09349.init_gd_safe_and_linear_conv`,
  `Papers.arxiv_2505_09349.init_sgd_high_prob_safe_and_conv`,
  `Papers.arxiv_2505_09349.exists_init_sgd_params`: minibatch gradient estimator, Euclidean
  sub-Gaussian concentration, deterministic stopping-aware linear convergence, high-probability
  minibatch SGD safety/convergence, and explicit total sample-complexity parameters.
* `Papers.arxiv_2505_09349.safe_init_planar_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Lemma 9 (`main.tex:976-980`, Appendix proof `main.tex:1893`):
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_lagrangian_le_init`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_lagrangian_le_div_alpha`,
  `Papers.arxiv_2505_09349.forall_mem_feasibleSet_of_descent`.
* Lemma 29 (`main.tex:2498-2516`):
  `Papers.arxiv_2505_09349.lagrangian_step_sub_le_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_sub_le_half_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_le_of_disturb`,
  `Papers.arxiv_2505_09349.lagrangian_step_contract_of_disturb`.
* Lemma 10 (`main.tex:984-990`, Appendix proof `main.tex:2494`):
  `Papers.arxiv_2505_09349.gradMinibatch`,
  `Papers.arxiv_2505_09349.measureReal_norm_gradMinibatch_sub_ge_le`,
  `Papers.arxiv_2505_09349.init_gd_safe_and_linear_conv`,
  `Papers.arxiv_2505_09349.init_sgd_high_prob_safe_and_conv`,
  `Papers.arxiv_2505_09349.exists_init_sgd_params`.

## Formalization Notes

None in this module; the minibatch SGD analysis yields the sharpened `O(1 / (μ_f * η))` dependence
in `exists_init_sgd_params` via strong convexity and the Polyak–Łojasiewicz inequality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Safe dual initialization -/

section SafeDualInit

variable {E : Type*}

/-- **Safe dual initialization**: if `0 < lam`, `g x₀ < 0`, `fMin ≤ f x`,
`(f x₀ - fMin) / (-g x₀) ≤ lam`, and `lagrangian f g x lam ≤ lagrangian f g x₀ lam`, then `x` is
feasible (`x ∈ feasibleSet g`). -/
theorem mem_feasibleSet_of_lagrangian_le_init {f g : E → ℝ} {x₀ x : E} {lam fMin : ℝ}
    (hlam : 0 < lam) (hx₀ : g x₀ < 0) (hfMin : fMin ≤ f x)
    (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hdesc : lagrangian f g x lam ≤ lagrangian f g x₀ lam) :
    x ∈ feasibleSet g := by
  have hneg_pos : 0 < -g x₀ := neg_pos.2 hx₀
  have hmul : f x₀ - fMin ≤ lam * (-g x₀) := (div_le_iff₀ hneg_pos).1 hlam_ge
  simp only [lagrangian_apply] at hdesc
  have hlam_gx : lam * g x ≤ 0 := by linarith
  exact mem_feasibleSet_iff.2 (nonpos_of_mul_nonpos_right hlam_gx hlam)

/-- Strict feasibility under safe dual initialization when the dual multiplier strictly exceeds
the threshold `(f x₀ - fMin) / (-g x₀)`. -/
theorem g_lt_zero_of_lagrangian_le_of_lt {f g : E → ℝ} {x₀ x : E} {lam fMin : ℝ}
    (hlam : 0 < lam) (hx₀ : g x₀ < 0) (hfMin : fMin ≤ f x)
    (hlam_gt : (f x₀ - fMin) / (-g x₀) < lam)
    (hdesc : lagrangian f g x lam ≤ lagrangian f g x₀ lam) :
    g x < 0 := by
  have hneg_pos : 0 < -g x₀ := neg_pos.2 hx₀
  have hmul : f x₀ - fMin < lam * (-g x₀) := (div_lt_iff₀ hneg_pos).1 hlam_gt
  simp only [lagrangian_apply] at hdesc
  have hlam_gx : lam * g x < 0 := by linarith
  exact neg_of_mul_neg_right hlam_gx hlam.le

/-- Strict feasibility under safe dual initialization when the Lagrangian strictly decreases from
`x₀` to `x`. -/
theorem g_lt_zero_of_lagrangian_lt_init {f g : E → ℝ} {x₀ x : E} {lam fMin : ℝ}
    (hlam : 0 < lam) (hx₀ : g x₀ < 0) (hfMin : fMin ≤ f x)
    (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hdesc : lagrangian f g x lam < lagrangian f g x₀ lam) :
    g x < 0 := by
  have hneg_pos : 0 < -g x₀ := neg_pos.2 hx₀
  have hmul : f x₀ - fMin ≤ lam * (-g x₀) := (div_le_iff₀ hneg_pos).1 hlam_ge
  simp only [lagrangian_apply] at hdesc
  have hlam_gx : lam * g x < 0 := by linarith
  exact neg_of_mul_neg_right hlam_gx hlam.le

/-- **Safe dual initialization (Slater-margin form)**: given a Slater point `HasSlaterPoint g x₀ α`
with `0 ≤ f x₀ - fMin ≤ Δ_f`, `fMin ≤ f x`, `0 < lam`, and `Δ_f / α ≤ lam`, any point `x` with
`lagrangian f g x lam ≤ lagrangian f g x₀ lam` lies in `feasibleSet g`. -/
theorem mem_feasibleSet_of_lagrangian_le_div_alpha {f g : E → ℝ} {x₀ x : E} {lam fMin α Δ_f : ℝ}
    (hlam : 0 < lam) (hsl : HasSlaterPoint g x₀ α) (hfMin : fMin ≤ f x)
    (hΔ_nn : 0 ≤ f x₀ - fMin) (hΔ : f x₀ - fMin ≤ Δ_f) (hlam_ge : Δ_f / α ≤ lam)
    (hdesc : lagrangian f g x lam ≤ lagrangian f g x₀ lam) :
    x ∈ feasibleSet g := by
  have hx₀ : g x₀ < 0 := by linarith [hsl.1, hsl.2]
  have h1 : (f x₀ - fMin) / (-g x₀) ≤ (f x₀ - fMin) / α :=
    div_le_div_of_nonneg_left hΔ_nn hsl.1 (by linarith [hsl.2])
  have h2 : (f x₀ - fMin) / α ≤ Δ_f / α := div_le_div_of_nonneg_right hΔ hsl.1.le
  exact mem_feasibleSet_of_lagrangian_le_init hlam hx₀ hfMin (h1.trans (h2.trans hlam_ge)) hdesc

/-- Any finite-horizon descent trajectory `xSeq` starting at `x₀` for `lagrangian f g · lam`
preserves feasibility `xSeq τ ∈ feasibleSet g` at every iterate `τ ≤ T`. -/
theorem forall_le_mem_feasibleSet_of_descent {f g : E → ℝ} {x₀ : E} {xSeq : ℕ → E}
    {lam fMin : ℝ} {T : ℕ} (hlam : 0 < lam) (hx₀ : g x₀ < 0) (hinit : xSeq 0 = x₀)
    (hfMin : ∀ τ ≤ T, fMin ≤ f (xSeq τ)) (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hstep : ∀ τ < T, lagrangian f g (xSeq (τ + 1)) lam ≤ lagrangian f g (xSeq τ) lam) :
    ∀ τ ≤ T, xSeq τ ∈ feasibleSet g := by
  have hle : ∀ τ ≤ T, lagrangian f g (xSeq τ) lam ≤ lagrangian f g x₀ lam := by
    intro τ hτ
    induction τ with
    | zero => rw [hinit]
    | succ k ih =>
      exact (hstep k (Nat.lt_of_succ_le hτ)).trans (ih (Nat.le_of_succ_le hτ))
  exact fun τ hτ ↦ mem_feasibleSet_of_lagrangian_le_init hlam hx₀ (hfMin τ hτ) hlam_ge (hle τ hτ)

/-- Any infinite-horizon descent trajectory `xSeq` starting at `x₀` for `lagrangian f g · lam`
preserves feasibility `xSeq τ ∈ feasibleSet g` at every iterate `τ : ℕ`. -/
theorem forall_mem_feasibleSet_of_descent {f g : E → ℝ} {x₀ : E} {xSeq : ℕ → E} {lam fMin : ℝ}
    (hlam : 0 < lam) (hx₀ : g x₀ < 0) (hinit : xSeq 0 = x₀) (hfMin : ∀ τ, fMin ≤ f (xSeq τ))
    (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hstep : ∀ τ, lagrangian f g (xSeq (τ + 1)) lam ≤ lagrangian f g (xSeq τ) lam) :
    ∀ τ, xSeq τ ∈ feasibleSet g := fun τ ↦
  forall_le_mem_feasibleSet_of_descent hlam hx₀ hinit (fun k _ ↦ hfMin k) hlam_ge
    (fun k _ ↦ hstep k) τ le_rfl

end SafeDualInit

/-! ### Perturbed gradient descent and Polyak–Łojasiewicz contraction -/

section NormBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Under `gTilde = gExact + xi` and `‖xi‖ ≤ ‖gTilde‖ / 2`, the exact gradient norm is bounded by
`(3 / 2) * ‖gTilde‖` (equivalently `(4 / 9) * ‖gExact‖ ^ 2 ≤ ‖gTilde‖ ^ 2`). -/
theorem norm_exact_le_three_halves_norm_tilde {gExact gTilde xi : E}
    (hgTilde : gTilde = gExact + xi) (hxi : ‖xi‖ ≤ ‖gTilde‖ / 2) :
    ‖gExact‖ ≤ (3 / 2) * ‖gTilde‖ ∧ (4 / 9) * ‖gExact‖ ^ 2 ≤ ‖gTilde‖ ^ 2 := by
  have hge : gExact = gTilde - xi := by
    rw [hgTilde]
    abel
  have hle : ‖gExact‖ ≤ (3 / 2) * ‖gTilde‖ := by
    rw [hge]
    linarith [norm_sub_le gTilde xi]
  refine ⟨hle, ?_⟩
  have hsq : ‖gExact‖ ^ 2 ≤ ((3 / 2) * ‖gTilde‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith [show ((3 / 2 : ℝ) * ‖gTilde‖) ^ 2 = (9 / 4) * ‖gTilde‖ ^ 2 by ring]

/-- **Bridge from absolute to relative noise bound**: if `‖xi‖ ≤ ‖gExact‖ / 3`, then
`‖xi‖ ≤ ‖gExact + xi‖ / 2`. -/
theorem norm_err_le_half_norm_tilde_of_le_third {gExact xi : E} (hxi : ‖xi‖ ≤ ‖gExact‖ / 3) :
    ‖xi‖ ≤ ‖gExact + xi‖ / 2 := by
  have htri : ‖gExact‖ ≤ ‖gExact + xi‖ + ‖xi‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (gExact + xi) xi
  linarith

end NormBounds

section PerturbedGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quantitative perturbed gradient step inequality**: for `0 ≤ lam`, smooth `f` and `g`,
step size `0 ≤ γ`, and perturbed gradient `gTilde = (gf x + lam • gg x) + xi`, the Lagrangian
change obeys `L(x - γ • gTilde, lam) - L(x, lam) ≤ -γ * (1 - M_L * γ / 2) * ‖gTilde‖^2 +
γ * ‖gTilde‖ * ‖xi‖` with `M_L = M_f + lam * M_g`. -/
theorem lagrangian_step_sub_le_of_disturb {M_f M_g lam γ : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x gTilde xi : E} (hlam : 0 ≤ lam) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hγ : 0 ≤ γ)
    (hgTilde : gTilde = (gf x + lam • gg x) + xi) :
    lagrangian f g (x - γ • gTilde) lam - lagrangian f g x lam ≤
      -γ * (1 - (M_f + lam * M_g) * γ / 2) * ‖gTilde‖ ^ 2 + γ * ‖gTilde‖ * ‖xi‖ := by
  have hL_sm := hasLipschitzGrad_lagrangian hlam hf_sm hg_sm
  have hub := hL_sm.apply_le_add_inner_add_div_norm_sq x (x - γ • gTilde)
  have hdiff : x - γ • gTilde - x = -(γ • gTilde) := by abel
  rw [hdiff] at hub
  have hnorm_sq : ‖-(γ • gTilde)‖ ^ 2 = γ ^ 2 * ‖gTilde‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ, mul_pow]
  have hgrad_eq : gf x + lam • gg x = gTilde - xi := by
    rw [hgTilde]
    abel
  have hinner : ⟪gf x + lam • gg x, -(γ • gTilde)⟫ =
      -γ * ‖gTilde‖ ^ 2 + γ * ⟪xi, gTilde⟫ := by
    rw [hgrad_eq, inner_neg_right, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq]
    ring
  have hcs_mul : γ * ⟪xi, gTilde⟫ ≤ γ * (‖xi‖ * ‖gTilde‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm xi gTilde) hγ
  rw [hnorm_sq, hinner] at hub
  linarith

/-- **Perturbed gradient step bound for `γ ≤ 1 / (M_f + lam * M_g)`**:
`L(x - γ • gTilde, lam) - L(x, lam) ≤ -γ * (‖gTilde‖^2 / 2 - ‖gTilde‖ * ‖xi‖)`. -/
theorem lagrangian_step_sub_le_half_of_disturb {M_f M_g lam γ : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x gTilde xi : E} (hlam : 0 ≤ lam) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (M_f + lam * M_g))
    (hgTilde : gTilde = (gf x + lam • gg x) + xi) :
    lagrangian f g (x - γ • gTilde) lam - lagrangian f g x lam ≤
      -γ * (‖gTilde‖ ^ 2 / 2 - ‖gTilde‖ * ‖xi‖) := by
  have hstep := lagrangian_step_sub_le_of_disturb hlam hf_sm hg_sm hγ0 hgTilde
  have hMLγ : (M_f + lam * M_g) * γ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hγ hML.le
    rwa [mul_one_div_cancel hML.ne'] at h1
  have hcoef : (1 : ℝ) / 2 ≤ 1 - (M_f + lam * M_g) * γ / 2 := by linarith
  have hsq : 0 ≤ γ * ‖gTilde‖ ^ 2 := by positivity
  have hmul : γ * (1 / 2) * ‖gTilde‖ ^ 2 ≤ γ * (1 - (M_f + lam * M_g) * γ / 2) * ‖gTilde‖ ^ 2 := by
    nlinarith
  linarith

/-- **Perturbed gradient descent guarantee**: if `0 ≤ lam`, `f` and `g` have Lipschitz gradients,
`0 < M_f + lam * M_g`, `0 ≤ γ ≤ 1 / (M_f + lam * M_g)`, and the gradient disturbance
`gTilde = (gf x + lam • gg x) + xi` satisfies `‖xi‖ ≤ ‖gTilde‖ / 2`, then
`lagrangian f g (x - γ • gTilde) lam ≤ lagrangian f g x lam`. -/
theorem lagrangian_step_le_of_disturb {M_f M_g lam γ : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x gTilde xi : E} (hlam : 0 ≤ lam) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (M_f + lam * M_g))
    (hgTilde : gTilde = (gf x + lam • gg x) + xi) (hxi : ‖xi‖ ≤ ‖gTilde‖ / 2) :
    lagrangian f g (x - γ • gTilde) lam ≤ lagrangian f g x lam := by
  have hhalf := lagrangian_step_sub_le_half_of_disturb hlam hf_sm hg_sm hML hγ0 hγ hgTilde
  have hinner : 0 ≤ ‖gTilde‖ ^ 2 / 2 - ‖gTilde‖ * ‖xi‖ := by
    nlinarith [norm_nonneg gTilde]
  have hprod : 0 ≤ γ * (‖gTilde‖ ^ 2 / 2 - ‖gTilde‖ * ‖xi‖) := mul_nonneg hγ0 hinner
  linarith

/-- Quantitative descent at the half-inverse step size `γ = 1 / (2 * (M_f + lam * M_g))`:
when `‖xi‖ ≤ ‖gTilde‖ / 2`, the Lagrangian drops by at least
`(1 / (8 * (M_f + lam * M_g))) * ‖gTilde‖ ^ 2`. -/
theorem lagrangian_step_descent_half_inv {M_f M_g lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x gTilde xi : E} (hlam : 0 ≤ lam) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hgTilde : gTilde = (gf x + lam • gg x) + xi) (hxi : ‖xi‖ ≤ ‖gTilde‖ / 2) :
    lagrangian f g (x - (1 / (2 * (M_f + lam * M_g))) • gTilde) lam ≤
      lagrangian f g x lam - (1 / (8 * (M_f + lam * M_g))) * ‖gTilde‖ ^ 2 := by
  set M_L : ℝ := M_f + lam * M_g
  have hγ0 : 0 ≤ 1 / (2 * M_L) := by positivity
  have hstep := lagrangian_step_sub_le_of_disturb hlam hf_sm hg_sm hγ0 hgTilde
  have hMLγ : M_L * (1 / (2 * M_L)) = 1 / 2 := by field_simp [hML.ne']
  have hmul_xi : (1 / (2 * M_L)) * ‖gTilde‖ * ‖xi‖ ≤
      (1 / (2 * M_L)) * ‖gTilde‖ * (‖gTilde‖ / 2) :=
    mul_le_mul_of_nonneg_left hxi (mul_nonneg hγ0 (norm_nonneg gTilde))
  have halg : -(1 / (2 * M_L)) * (1 - (1 / 2) / 2) * ‖gTilde‖ ^ 2 +
      (1 / (2 * M_L)) * ‖gTilde‖ * (‖gTilde‖ / 2) = -(1 / (8 * M_L)) * ‖gTilde‖ ^ 2 := by
    field_simp [hML.ne']
    ring
  rw [show M_f + lam * M_g = M_L from rfl, hMLγ] at hstep
  linarith

/-- **Polyak–Łojasiewicz (PL) inequality** for differentiable `μ`-strongly convex functions:
for any `0 < μ`, `StrongConvexOn univ μ φ`, and `HasFDerivAt φ (innerSL ℝ v) x`, every
point `y` satisfies `2 * μ * (φ x - φ y) ≤ ‖v‖ ^ 2`. -/
theorem two_mul_strongConvex_sub_le_norm_grad_sq {μ : ℝ} {φ : E → ℝ} {v x y : E}
    (hμ : 0 < μ) (hφ : StrongConvexOn univ μ φ) (hd : HasFDerivAt φ (innerSL ℝ v) x) :
    2 * μ * (φ x - φ y) ≤ ‖v‖ ^ 2 := by
  have htan := hφ.add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ v) hd y
  have hdiff : y - x = -(x - y) := by abel
  rw [hdiff, inner_neg_right, norm_neg] at htan
  have hsub : φ x - φ y ≤ ⟪v, x - y⟫ - μ / 2 * ‖x - y‖ ^ 2 := by linarith
  have hmul : 2 * μ * (φ x - φ y) ≤ 2 * μ * ⟪v, x - y⟫ - μ ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * μ)
    linarith [show 2 * μ * (⟪v, x - y⟫ - μ / 2 * ‖x - y‖ ^ 2) =
      2 * μ * ⟪v, x - y⟫ - μ ^ 2 * ‖x - y‖ ^ 2 by ring]
  have hsq : 0 ≤ ‖v - μ • (x - y)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at hsq
  linarith

/-- **One-step geometric contraction of perturbed gradient descent**: under `μ_f`-strong
convexity of `f`, convexity of `g`, smoothness `M_f, M_g`, `0 ≤ lam`, `0 < M_f + lam * M_g`,
step size `1 / (2 * (M_f + lam * M_g))`, and relative noise bound `‖xi‖ ≤ ‖gTilde‖ / 2`, the
Lagrangian suboptimality contracts by at least `1 - μ_f / (9 * (M_f + lam * M_g))`. -/
theorem lagrangian_step_contract_of_disturb {M_f M_g μ_f lam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x gTilde xi : E}
    (hμ : 0 < μ_f) (hlam : 0 ≤ lam) (hf_sc : StrongConvexOn univ μ_f f)
    (hg_conv : ConvexOn ℝ univ g) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hgTilde : gTilde = (gf x + lam • gg x) + xi) (hxi : ‖xi‖ ≤ ‖gTilde‖ / 2) :
    lagrangian f g (x - (1 / (2 * (M_f + lam * M_g))) • gTilde) lam -
        lagrangian f g (primalOpt f g lam) lam ≤
      (1 - μ_f / (9 * (M_f + lam * M_g))) *
        (lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam) := by
  set M_L : ℝ := M_f + lam * M_g
  have hdesc := lagrangian_step_descent_half_inv hlam hf_sm hg_sm hML hgTilde hxi
  have hnorm_sq := (norm_exact_le_three_halves_norm_tilde hgTilde hxi).2
  have hL_sc : StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
    simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam hf_sc
      (strongConvexOn_zero.2 hg_conv)
  have hL_fd : HasFDerivAt (fun z ↦ lagrangian f g z lam) (innerSL ℝ (gf x + lam • gg x)) x :=
    hasFDerivAt_lagrangian (hf_sm.hasFDerivAt x) (hg_sm.hasFDerivAt x)
  have hpl := two_mul_strongConvex_sub_le_norm_grad_sq (y := primalOpt f g lam) hμ hL_sc hL_fd
  have hstep1 : (1 / (8 * M_L)) * ((4 / 9) * ‖gf x + lam • gg x‖ ^ 2) ≤
      (1 / (8 * M_L)) * ‖gTilde‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
  have hstep2 : (1 / (18 * M_L)) * (2 * μ_f *
      (lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam)) ≤
      (1 / (18 * M_L)) * ‖gf x + lam • gg x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpl (by positivity)
  have hid1 : (1 / (8 * M_L)) * ((4 / 9) * ‖gf x + lam • gg x‖ ^ 2) =
      (1 / (18 * M_L)) * ‖gf x + lam • gg x‖ ^ 2 := by
    field_simp [hML.ne']
    ring
  have hid2 : (1 / (18 * M_L)) * (2 * μ_f *
      (lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam)) =
      (μ_f / (9 * M_L)) * (lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam) := by
    field_simp [hML.ne']
    ring
  linarith

end PerturbedGD

/-! ### Minibatch gradient estimator, Euclidean concentration, and safe minibatch SGD -/

section MinibatchSGD

/-- Empirical average `((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, G i ω` of `n` stochastic gradient
samples. -/
@[expose]
def gradMinibatch {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, G i ω

/-- Definitional formula for `Papers.arxiv_2505_09349.gradMinibatch`. -/
theorem gradMinibatch_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    gradMinibatch G n ω = ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, G i ω := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.gradMinibatch`. -/
@[simp, grind =]
theorem gradMinibatch_apply {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    gradMinibatch G n ω = ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, G i ω := rfl

private lemma gradMinibatch_coord {Ω : Type*} {d : ℕ}
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) (j : Fin d) :
    gradMinibatch G n ω j = ucbMean (fun i ω' ↦ G i ω' j) n ω := by
  rw [gradMinibatch_apply, ucbMean_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih]

private lemma gradMinibatch_sub_fun {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℕ → Ω → E) (y : Ω → E) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    gradMinibatch (fun i ω' ↦ G i ω' - y ω') n ω = gradMinibatch G n ω - y ω := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [gradMinibatch_apply, gradMinibatch_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (y ω), smul_smul,
    inv_mul_cancel₀ hn_ne, one_smul]

/-- **Coordinatewise-to-Euclidean sub-Gaussian concentration for minibatch gradients**:
if each coordinate `j : Fin d` has independent `σCoord j`-sub-Gaussian sample errors with
`∑ j, σCoord j ^ 2 ≤ σTot ^ 2`, then
`μ.real {ω | t ≤ ‖gradMinibatch G n ω - gMean‖} ≤ 2 * d * exp (-n * t^2 / (2 * σTot^2))`. -/
theorem measureReal_norm_gradMinibatch_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {gMean : EuclideanSpace ℝ (Fin d)} {σCoord : Fin d → ℝ} {σTot t : ℝ}
    (hσCoord : ∀ j : Fin d, 0 < σCoord j) (hσTot : 0 < σTot)
    (hσSum : ∑ j : Fin d, σCoord j ^ 2 ≤ σTot ^ 2) (ht : 0 ≤ t)
    (h_indep : ∀ j : Fin d, iIndepFun (fun i : Fin n ↦ fun ω ↦ G i.1 ω j - gMean j) μ)
    (h_sub : ∀ (j : Fin d) (i : Fin n),
      HasSubgaussianMGF (fun ω ↦ G i.1 ω j - gMean j) ⟨σCoord j ^ 2, sq_nonneg (σCoord j)⟩ μ) :
    μ.real {ω | t ≤ ‖gradMinibatch G n ω - gMean‖} ≤
      2 * (d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) := by
  have : IsProbabilityMeasure μ := (h_indep ⟨0, hd⟩).isProbabilityMeasure
  let B : Fin d → Set Ω := fun j ↦
    {ω | t * (σCoord j / σTot) ≤ |ucbMean (fun i ω' ↦ G i ω' j) n ω - gMean j|}
  have hsub_union : {ω | t ≤ ‖gradMinibatch G n ω - gMean‖} ⊆ ⋃ j : Fin d, B j := by
    intro ω hω
    rcases ht.eq_or_lt with rfl | ht_pos
    · refine mem_iUnion.2 ⟨⟨0, hd⟩, ?_⟩
      simp [B]
    · by_contra hnot
      rw [mem_iUnion] at hnot
      push Not at hnot
      have hsq_lt : ∀ j : Fin d,
          ‖(gradMinibatch G n ω - gMean) j‖ ^ 2 < (t ^ 2 / σTot ^ 2) * σCoord j ^ 2 := fun j ↦ by
        have hj : |(gradMinibatch G n ω - gMean) j| < t * (σCoord j / σTot) := by
          have hj0 : ¬ (t * (σCoord j / σTot) ≤
              |ucbMean (fun i ω' ↦ G i ω' j) n ω - gMean j|) := hnot j
          rw [PiLp.sub_apply, gradMinibatch_coord]
          exact not_le.1 hj0
        have hsq : |(gradMinibatch G n ω - gMean) j| ^ 2 < (t * (σCoord j / σTot)) ^ 2 :=
          pow_lt_pow_left₀ hj (abs_nonneg _) (by norm_num)
        have hnorm_eq : ‖(gradMinibatch G n ω - gMean) j‖ ^ 2 =
            |(gradMinibatch G n ω - gMean) j| ^ 2 := by
          rw [Real.norm_eq_abs]
        have hrhs : (t * (σCoord j / σTot)) ^ 2 = (t ^ 2 / σTot ^ 2) * σCoord j ^ 2 := by
          field_simp [hσTot.ne']
        linarith
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      have hsum_lt : ∑ j : Fin d, ‖(gradMinibatch G n ω - gMean) j‖ ^ 2 <
          ∑ j : Fin d, (t ^ 2 / σTot ^ 2) * σCoord j ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hsq_lt j
      have hsum_le : ∑ j : Fin d, (t ^ 2 / σTot ^ 2) * σCoord j ^ 2 ≤ t ^ 2 := by
        rw [← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left hσSum (by positivity : 0 ≤ t ^ 2 / σTot ^ 2)
        have hcancel : (t ^ 2 / σTot ^ 2) * σTot ^ 2 = t ^ 2 := by field_simp [hσTot.ne']
        linarith
      have hnorm_ge : t ^ 2 ≤ ‖gradMinibatch G n ω - gMean‖ ^ 2 :=
        pow_le_pow_left₀ ht_pos.le hω 2
      rw [EuclideanSpace.norm_sq_eq] at hnorm_ge
      linarith
  have hunion := measureReal_iUnion_fintype_le (μ := μ) B
  have hterm : ∀ j : Fin d,
      μ.real (B j) ≤ 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) := fun j ↦ by
    have htj : 0 ≤ t * (σCoord j / σTot) := mul_nonneg ht (div_nonneg (hσCoord j).le hσTot.le)
    have hconc := measureReal_abs_ucbMean_sub_ge_le (G := fun i ω' ↦ G i ω' j) (mean := gMean j)
      hn (hσCoord j) htj (h_indep j) (h_sub j)
    have hexp : -((n : ℝ) * (t * (σCoord j / σTot)) ^ 2 / (2 * σCoord j ^ 2)) =
        -((n : ℝ) * t ^ 2 / (2 * σTot ^ 2)) := by
      have h1 : σCoord j ≠ 0 := (hσCoord j).ne'
      have h2 : σTot ≠ 0 := hσTot.ne'
      field_simp [h1, h2]
    rw [hexp] at hconc
    exact hconc
  have hsum : ∑ j : Fin d, μ.real (B j) ≤
      ∑ _j : Fin d, 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hsum_eq : ∑ _j : Fin d, 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) =
      2 * (d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact (measureReal_mono hsub_union).trans (hunion.trans (hsum.trans_eq hsum_eq))

private lemma measureReal_norm_gradMinibatch_sub_rand_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {gMean : Ω → EuclideanSpace ℝ (Fin d)}
    {σCoord : Fin d → ℝ} {σTot t : ℝ}
    (hσCoord : ∀ j : Fin d, 0 < σCoord j) (hσTot : 0 < σTot)
    (hσSum : ∑ j : Fin d, σCoord j ^ 2 ≤ σTot ^ 2) (ht : 0 ≤ t)
    (h_indep : ∀ j : Fin d, iIndepFun (fun i : Fin n ↦ fun ω ↦ G i.1 ω j - gMean ω j) μ)
    (h_sub : ∀ (j : Fin d) (i : Fin n),
      HasSubgaussianMGF (fun ω ↦ G i.1 ω j - gMean ω j) ⟨σCoord j ^ 2, sq_nonneg (σCoord j)⟩ μ) :
    μ.real {ω | t ≤ ‖gradMinibatch G n ω - gMean ω‖} ≤
      2 * (d : ℝ) * Real.exp (-((n : ℝ) * t ^ 2 / (2 * σTot ^ 2))) := by
  let G0 : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ G i ω - gMean ω
  have h_indep0 : ∀ j : Fin d,
      iIndepFun (fun i : Fin n ↦ fun ω ↦ G0 i.1 ω j - (0 : EuclideanSpace ℝ (Fin d)) j) μ :=
    fun j ↦ by simpa [G0] using h_indep j
  have h_sub0 : ∀ (j : Fin d) (i : Fin n),
      HasSubgaussianMGF (fun ω ↦ G0 i.1 ω j - (0 : EuclideanSpace ℝ (Fin d)) j)
        ⟨σCoord j ^ 2, sq_nonneg (σCoord j)⟩ μ :=
    fun j i ↦ by simpa [G0] using h_sub j i
  have hconc := measureReal_norm_gradMinibatch_sub_ge_le (gMean := (0 : EuclideanSpace ℝ (Fin d)))
    hd hn hσCoord hσTot hσSum ht h_indep0 h_sub0
  have hset : {ω | t ≤ ‖gradMinibatch G n ω - gMean ω‖} =
      {ω | t ≤ ‖gradMinibatch G0 n ω - (0 : EuclideanSpace ℝ (Fin d))‖} := by
    ext ω
    simp only [mem_ofPred_eq, sub_zero, G0, gradMinibatch_sub_fun G gMean hn ω]
  rwa [hset]

private lemma lagrangian_le_of_descent_step {E : Type*} {f g : E → ℝ} {xSeq : ℕ → E} {lam : ℝ}
    {T : ℕ} (hstep : ∀ τ < T, lagrangian f g (xSeq (τ + 1)) lam ≤ lagrangian f g (xSeq τ) lam)
    {k m : ℕ} (hkm : k ≤ m) (hmT : m ≤ T) :
    lagrangian f g (xSeq m) lam ≤ lagrangian f g (xSeq k) lam := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    rw [hk0]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · exact (hstep m (Nat.lt_of_succ_le hmT)).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hmT))

/-- **Deterministic safe descent and linear convergence of stopping-aware perturbed gradient
descent**: if the gradient error satisfies `‖gTilde τ - (gf (xSeq τ) + lam • gg (xSeq τ))‖ ≤
√(2 * μ_f * checkEta) / 3` at every step `τ < T` and the iterate halts whenever
`‖gTilde τ‖ ≤ (2 / 3) * √(2 * μ_f * checkEta)` (otherwise taking step size
`1 / (2 * (M_f + lam * M_g))`), then every step descends, every iterate `τ ≤ T` is feasible, and
the final iterate achieves `lagrangian f g (xSeq T) lam - lagrangian f g (primalOpt f g lam) lam ≤
checkEta` whenever `T ≥ (9 * (M_f + lam * M_g) / μ_f) * Real.log (Δ₀ / checkEta)`. -/
theorem init_gd_safe_and_linear_conv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M_f M_g μ_f lam fMin checkEta Δ₀ : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {x₀ : E} {xSeq gTilde : ℕ → E} {T : ℕ}
    (hμ : 0 < μ_f) (hlam : 0 < lam) (hf_sc : StrongConvexOn univ μ_f f)
    (hg_conv : ConvexOn ℝ univ g) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hx₀ : g x₀ < 0) (hfMin : ∀ x : E, fMin ≤ f x)
    (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hη : 0 < checkEta) (hΔ₀_pos : 0 < Δ₀)
    (hΔ₀ : lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam ≤ Δ₀)
    (hT_large : (9 * (M_f + lam * M_g) / μ_f) * Real.log (Δ₀ / checkEta) ≤ (T : ℝ))
    (hinit : xSeq 0 = x₀)
    (hrec : ∀ τ < T, xSeq (τ + 1) =
      if ‖gTilde τ‖ ≤ (2 / 3) * Real.sqrt (2 * μ_f * checkEta) then xSeq τ
      else xSeq τ - (1 / (2 * (M_f + lam * M_g))) • gTilde τ)
    (hnoise : ∀ τ < T, ‖gTilde τ - (gf (xSeq τ) + lam • gg (xSeq τ))‖ ≤
      Real.sqrt (2 * μ_f * checkEta) / 3) :
    (∀ τ < T, lagrangian f g (xSeq (τ + 1)) lam ≤ lagrangian f g (xSeq τ) lam) ∧
      (∀ τ ≤ T, xSeq τ ∈ feasibleSet g) ∧
      lagrangian f g (xSeq T) lam - lagrangian f g (primalOpt f g lam) lam ≤ checkEta := by
  set M_L : ℝ := M_f + lam * M_g
  set s : ℝ := Real.sqrt (2 * μ_f * checkEta)
  have hdesc : ∀ τ < T, lagrangian f g (xSeq (τ + 1)) lam ≤ lagrangian f g (xSeq τ) lam := by
    intro τ hτ
    rw [hrec τ hτ]
    split_ifs with hstop
    · exact le_rfl
    · push Not at hstop
      have hxi : ‖gTilde τ - (gf (xSeq τ) + lam • gg (xSeq τ))‖ ≤ ‖gTilde τ‖ / 2 := by
        linarith [hnoise τ hτ]
      have hγ0 : 0 ≤ 1 / (2 * M_L) := by positivity
      have hγ : 1 / (2 * M_L) ≤ 1 / M_L := by
        have hle : M_L ≤ 2 * M_L := by linarith
        exact one_div_le_one_div_of_le hML hle
      exact lagrangian_step_le_of_disturb hlam.le hf_sm hg_sm hML hγ0 hγ
        (by abel : gTilde τ = (gf (xSeq τ) + lam • gg (xSeq τ)) +
          (gTilde τ - (gf (xSeq τ) + lam • gg (xSeq τ)))) hxi
  have hfeas : ∀ τ ≤ T, xSeq τ ∈ feasibleSet g :=
    forall_le_mem_feasibleSet_of_descent hlam hx₀ hinit (fun k _ ↦ hfMin (xSeq k)) hlam_ge hdesc
  refine ⟨hdesc, hfeas, ?_⟩
  by_cases hstop_ex : ∃ τ < T, ‖gTilde τ‖ ≤ (2 / 3) * s
  · rcases hstop_ex with ⟨τ, hτ, hstop⟩
    set gExact : E := gf (xSeq τ) + lam • gg (xSeq τ)
    set xi : E := gTilde τ - gExact
    have hgExact_eq : gExact = gTilde τ - xi := by
      dsimp only [xi]
      abel
    have hnorm_exact : ‖gExact‖ ≤ s := by
      rw [hgExact_eq]
      have htri := norm_sub_le (gTilde τ) xi
      have hno := hnoise τ hτ
      linarith
    have hnorm_sq : ‖gExact‖ ^ 2 ≤ 2 * μ_f * checkEta := by
      have hsq := pow_le_pow_left₀ (norm_nonneg gExact) hnorm_exact 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hL_sc : StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
      simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam.le hf_sc
        (strongConvexOn_zero.2 hg_conv)
    have hL_fd : HasFDerivAt (fun z ↦ lagrangian f g z lam) (innerSL ℝ gExact) (xSeq τ) :=
      hasFDerivAt_lagrangian (hf_sm.hasFDerivAt (xSeq τ)) (hg_sm.hasFDerivAt (xSeq τ))
    have hpl := two_mul_strongConvex_sub_le_norm_grad_sq (y := primalOpt f g lam) hμ hL_sc hL_fd
    have hsub_τ : lagrangian f g (xSeq τ) lam - lagrangian f g (primalOpt f g lam) lam ≤
        checkEta := by
      nlinarith
    have hmono := lagrangian_le_of_descent_step hdesc hτ.le le_rfl
    linarith
  · push Not at hstop_ex
    by_cases hnt : Nontrivial E
    · have hL_sc : StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
        simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam.le hf_sc
          (strongConvexOn_zero.2 hg_conv)
      have hL_sm := hasLipschitzGrad_lagrangian hlam.le hf_sm hg_sm
      have hμ_le_ML : μ_f ≤ M_L := hL_sc.le_of_hasLipschitzGrad hL_sm
      set q : ℝ := μ_f / (9 * M_L)
      have hq_pos : 0 < q := by positivity
      have hq_le : q ≤ 1 := by
        rw [show q = μ_f / (9 * M_L) from rfl, div_le_one (by positivity)]
        linarith
      have h1q_nn : 0 ≤ 1 - q := sub_nonneg.2 hq_le
      have hcontract : ∀ k ≤ T,
          lagrangian f g (xSeq k) lam - lagrangian f g (primalOpt f g lam) lam ≤
            (1 - q) ^ k * (lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam) := by
        intro k hk
        induction k with
        | zero => simp [hinit]
        | succ m ih =>
          have hm : m < T := Nat.lt_of_succ_le hk
          have hgt : (2 / 3) * s < ‖gTilde m‖ := hstop_ex m hm
          have hstep_eq : xSeq (m + 1) = xSeq m - (1 / (2 * M_L)) • gTilde m := by
            rw [hrec m hm, ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 hgt))]
          have hxi : ‖gTilde m - (gf (xSeq m) + lam • gg (xSeq m))‖ ≤ ‖gTilde m‖ / 2 := by
            linarith [hnoise m hm]
          have hc := lagrangian_step_contract_of_disturb hμ hlam.le hf_sc hg_conv hf_sm hg_sm hML
            (by abel : gTilde m = (gf (xSeq m) + lam • gg (xSeq m)) +
              (gTilde m - (gf (xSeq m) + lam • gg (xSeq m)))) hxi
          rw [← hstep_eq] at hc
          have hih := ih (Nat.le_of_succ_le hk)
          calc lagrangian f g (xSeq (m + 1)) lam - lagrangian f g (primalOpt f g lam) lam
              ≤ (1 - q) * (lagrangian f g (xSeq m) lam - lagrangian f g (primalOpt f g lam) lam) :=
                hc
            _ ≤ (1 - q) * ((1 - q) ^ m *
                  (lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam)) :=
                mul_le_mul_of_nonneg_left hih h1q_nn
            _ = (1 - q) ^ (m + 1) *
                  (lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam) := by ring
      have hT_bd := hcontract T le_rfl
      have hpow_le : (1 - q) ^ T ≤ Real.exp (-((T : ℝ) * q)) := by
        have h1 : 1 - q ≤ Real.exp (-q) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q)
        calc (1 - q) ^ T ≤ (Real.exp (-q)) ^ T := pow_le_pow_left₀ h1q_nn h1 T
          _ = Real.exp ((T : ℝ) * (-q)) := (Real.exp_nat_mul (-q) T).symm
          _ = Real.exp (-((T : ℝ) * q)) := by ring_nf
      have hTq_ge : Real.log (Δ₀ / checkEta) ≤ (T : ℝ) * q := by
        have h1 := mul_le_mul_of_nonneg_right hT_large hq_pos.le
        have hcancel : (9 * M_L / μ_f) * Real.log (Δ₀ / checkEta) * q =
            Real.log (Δ₀ / checkEta) := by
          dsimp only [q]
          field_simp [hμ.ne', hML.ne']
        linarith
      have hexp_le : Real.exp (-((T : ℝ) * q)) ≤ checkEta / Δ₀ := by
        calc Real.exp (-((T : ℝ) * q))
            ≤ Real.exp (-Real.log (Δ₀ / checkEta)) := Real.exp_le_exp.2 (neg_le_neg hTq_ge)
          _ = (Real.exp (Real.log (Δ₀ / checkEta)))⁻¹ := Real.exp_neg _
          _ = (Δ₀ / checkEta)⁻¹ := by rw [Real.exp_log (div_pos hΔ₀_pos hη)]
          _ = checkEta / Δ₀ := inv_div Δ₀ checkEta
      calc lagrangian f g (xSeq T) lam - lagrangian f g (primalOpt f g lam) lam
          ≤ (1 - q) ^ T * (lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam) := hT_bd
        _ ≤ (1 - q) ^ T * Δ₀ := mul_le_mul_of_nonneg_left hΔ₀ (pow_nonneg h1q_nn T)
        _ ≤ Real.exp (-((T : ℝ) * q)) * Δ₀ := mul_le_mul_of_nonneg_right hpow_le hΔ₀_pos.le
        _ ≤ (checkEta / Δ₀) * Δ₀ := mul_le_mul_of_nonneg_right hexp_le hΔ₀_pos.le
        _ = checkEta := div_mul_cancel₀ checkEta hΔ₀_pos.ne'
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have heq : xSeq T = primalOpt f g lam := Subsingleton.elim _ _
      rw [heq, sub_self]
      exact hη.le

/-- **High-probability safety and convergence of minibatch SGD initialization**:
on `EuclideanSpace ℝ (Fin d)` (`0 < d`), with horizon `T ≥ (9 * M_L / μ_f) * log (Δ₀ / checkEta)`
and minibatch size `n₀ ≥ (9 * σTot^2 / (μ_f * checkEta)) * log (2 * d * T / δ)`, the observable
stopping-aware minibatch SGD trajectory descends at every step `τ < T`, remains feasible at every
iterate `τ ≤ T`, and reaches `checkEta`-suboptimality at step `T`, all with failure probability
at most `δ`. -/
theorem init_sgd_high_prob_safe_and_conv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d T n₀ : ℕ} (hd : 0 < d) (hT : 0 < T) (hn₀ : 0 < n₀)
    {M_f M_g μ_f lam fMin checkEta Δ₀ σTot δ : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gf gg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {G : Fin T → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {xSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {σCoord : Fin d → ℝ}
    (hμ : 0 < μ_f) (hlam : 0 < lam) (hf_sc : StrongConvexOn univ μ_f f)
    (hg_conv : ConvexOn ℝ univ g) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) (hML : 0 < M_f + lam * M_g)
    (hx₀ : g x₀ < 0) (hfMin : ∀ x : EuclideanSpace ℝ (Fin d), fMin ≤ f x)
    (hlam_ge : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hη : 0 < checkEta) (hΔ₀_pos : 0 < Δ₀)
    (hΔ₀ : lagrangian f g x₀ lam - lagrangian f g (primalOpt f g lam) lam ≤ Δ₀)
    (hT_large : (9 * (M_f + lam * M_g) / μ_f) * Real.log (Δ₀ / checkEta) ≤ (T : ℝ))
    (hσCoord : ∀ j : Fin d, 0 < σCoord j) (hσTot : 0 < σTot)
    (hσSum : ∑ j : Fin d, σCoord j ^ 2 ≤ σTot ^ 2) (hδ : 0 < δ)
    (hn₀_large : 9 * σTot ^ 2 / (μ_f * checkEta) *
      Real.log (2 * (d : ℝ) * (T : ℝ) / δ) ≤ (n₀ : ℝ))
    (hinit : ∀ ω : Ω, xSeq 0 ω = x₀)
    (hrec : ∀ (τ : Fin T) (ω : Ω), xSeq (τ.1 + 1) ω =
      if ‖gradMinibatch (G τ) n₀ ω‖ ≤ (2 / 3) * Real.sqrt (2 * μ_f * checkEta)
      then xSeq τ.1 ω
      else xSeq τ.1 ω - (1 / (2 * (M_f + lam * M_g))) • gradMinibatch (G τ) n₀ ω)
    (h_indep : ∀ (τ : Fin T) (j : Fin d),
      iIndepFun (fun i : Fin n₀ ↦ fun ω ↦
        G τ i.1 ω j - (gf (xSeq τ.1 ω) + lam • gg (xSeq τ.1 ω)) j) μ)
    (h_sub : ∀ (τ : Fin T) (j : Fin d) (i : Fin n₀),
      HasSubgaussianMGF (fun ω ↦ G τ i.1 ω j - (gf (xSeq τ.1 ω) + lam • gg (xSeq τ.1 ω)) j)
        ⟨σCoord j ^ 2, sq_nonneg (σCoord j)⟩ μ) :
    μ.real {ω | ¬ ((∀ τ < T, lagrangian f g (xSeq (τ + 1) ω) lam ≤ lagrangian f g (xSeq τ ω) lam) ∧
      (∀ τ ≤ T, xSeq τ ω ∈ feasibleSet g) ∧
      lagrangian f g (xSeq T ω) lam - lagrangian f g (primalOpt f g lam) lam ≤ checkEta)} ≤
      δ := by
  have : IsProbabilityMeasure μ := (h_indep ⟨0, hT⟩ ⟨0, hd⟩).isProbabilityMeasure
  set t : ℝ := Real.sqrt (2 * μ_f * checkEta) / 3
  have ht_nn : 0 ≤ t := by positivity
  let Bad : Fin T → Set Ω := fun τ ↦
    {ω | t ≤ ‖gradMinibatch (G τ) n₀ ω - (gf (xSeq τ.1 ω) + lam • gg (xSeq τ.1 ω))‖}
  have hsub_union :
      {ω | ¬ ((∀ τ < T, lagrangian f g (xSeq (τ + 1) ω) lam ≤ lagrangian f g (xSeq τ ω) lam) ∧
        (∀ τ ≤ T, xSeq τ ω ∈ feasibleSet g) ∧
        lagrangian f g (xSeq T ω) lam - lagrangian f g (primalOpt f g lam) lam ≤ checkEta)} ⊆
      ⋃ τ : Fin T, Bad τ := by
    intro ω hω
    by_contra hnot
    rw [mem_iUnion] at hnot
    push Not at hnot
    let gTilde : ℕ → EuclideanSpace ℝ (Fin d) := fun τ ↦
      if h : τ < T then gradMinibatch (G ⟨τ, h⟩) n₀ ω else 0
    have hgTilde_eq : ∀ τ (hτ : τ < T), gTilde τ = gradMinibatch (G ⟨τ, hτ⟩) n₀ ω :=
      fun τ hτ ↦ by
        dsimp only [gTilde]
        split_ifs
        rfl
    have hrec_ω : ∀ τ < T, xSeq (τ + 1) ω =
        if ‖gTilde τ‖ ≤ (2 / 3) * Real.sqrt (2 * μ_f * checkEta) then xSeq τ ω
        else xSeq τ ω - (1 / (2 * (M_f + lam * M_g))) • gTilde τ := fun τ hτ ↦ by
      rw [hgTilde_eq τ hτ]
      exact hrec ⟨τ, hτ⟩ ω
    have hnoise_ω : ∀ τ < T, ‖gTilde τ - (gf (xSeq τ ω) + lam • gg (xSeq τ ω))‖ ≤ t :=
      fun τ hτ ↦ by
        rw [hgTilde_eq τ hτ]
        have hlt := hnot ⟨τ, hτ⟩
        rw [mem_ofPred_eq, not_le] at hlt
        exact hlt.le
    exact hω (init_gd_safe_and_linear_conv hμ hlam hf_sc hg_conv hf_sm hg_sm hML hx₀ hfMin
      hlam_ge hη hΔ₀_pos hΔ₀ hT_large (hinit ω) hrec_ω hnoise_ω)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hterm : ∀ τ : Fin T, μ.real (Bad τ) ≤ δ / (T : ℝ) := fun τ ↦ by
    have hconc := measureReal_norm_gradMinibatch_sub_rand_ge_le hd hn₀ hσCoord hσTot hσSum ht_nn
      (h_indep τ) (h_sub τ)
    have ht_sq : t ^ 2 = 2 * μ_f * checkEta / 9 := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hexp_le : Real.log (2 * (d : ℝ) * (T : ℝ) / δ) ≤ (n₀ : ℝ) * t ^ 2 / (2 * σTot ^ 2) := by
      rw [ht_sq]
      have hmul := mul_le_mul_of_nonneg_left hn₀_large
        (by positivity : 0 ≤ μ_f * checkEta / (9 * σTot ^ 2))
      have hid1 : μ_f * checkEta / (9 * σTot ^ 2) *
          (9 * σTot ^ 2 / (μ_f * checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)) =
          Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
        field_simp [hμ.ne', hη.ne', hσTot.ne']
      have hid2 : μ_f * checkEta / (9 * σTot ^ 2) * (n₀ : ℝ) =
          (n₀ : ℝ) * (2 * μ_f * checkEta / 9) / (2 * σTot ^ 2) := by
        field_simp [hσTot.ne']
      linarith
    have hratio_pos : 0 < 2 * (d : ℝ) * (T : ℝ) / δ := by positivity
    have hbound : 2 * (d : ℝ) * Real.exp (-((n₀ : ℝ) * t ^ 2 / (2 * σTot ^ 2))) ≤ δ / (T : ℝ) := by
      have hexp : Real.exp (-((n₀ : ℝ) * t ^ 2 / (2 * σTot ^ 2))) ≤
          (2 * (d : ℝ) * (T : ℝ) / δ)⁻¹ := by
        calc Real.exp (-((n₀ : ℝ) * t ^ 2 / (2 * σTot ^ 2)))
            ≤ Real.exp (-Real.log (2 * (d : ℝ) * (T : ℝ) / δ)) :=
              Real.exp_le_exp.2 (neg_le_neg hexp_le)
          _ = (Real.exp (Real.log (2 * (d : ℝ) * (T : ℝ) / δ)))⁻¹ := Real.exp_neg _
          _ = (2 * (d : ℝ) * (T : ℝ) / δ)⁻¹ := by rw [Real.exp_log hratio_pos]
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      have hcancel : 2 * (d : ℝ) * (2 * (d : ℝ) * (T : ℝ) / δ)⁻¹ = δ / (T : ℝ) := by
        field_simp [hd_pos.ne', hT_pos.ne', hδ.ne']
      linarith
    exact hconc.trans hbound
  have hunion := measureReal_iUnion_fintype_le (μ := μ) Bad
  have hsum : ∑ τ : Fin T, μ.real (Bad τ) ≤ ∑ _τ : Fin T, δ / (T : ℝ) :=
    Finset.sum_le_sum fun τ _ ↦ hterm τ
  have hsum_eq : ∑ _τ : Fin T, δ / (T : ℝ) = δ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hT_pos.ne']
  exact (measureReal_mono hsub_union).trans (hunion.trans (hsum.trans_eq hsum_eq))

/-- **Explicit horizon, minibatch size, and total sample complexity** for safe minibatch SGD
initialization: yields positive natural parameters `T` and `n₀` satisfying both the iteration
and minibatch lower bounds together with the explicit multiplicative bound on total stochastic
gradient evaluations `N₀ = T * n₀`. -/
theorem exists_init_sgd_params (d : ℕ) (M_L μ_f checkEta Δ₀ σTot δ : ℝ) :
    ∃ (T n₀ : ℕ), 0 < T ∧ 0 < n₀ ∧
      (9 * M_L / μ_f) * Real.log (Δ₀ / checkEta) ≤ (T : ℝ) ∧
      9 * σTot ^ 2 / (μ_f * checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) ≤ (n₀ : ℝ) ∧
      ((T * n₀ : ℕ) : ℝ) ≤
        max 1 ((9 * M_L / μ_f) * Real.log (Δ₀ / checkEta) + 1) *
          max 1 (9 * σTot ^ 2 / (μ_f * checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) + 1) ∧
      (1 ≤ (9 * M_L / μ_f) * Real.log (Δ₀ / checkEta) →
        1 ≤ 9 * σTot ^ 2 / (μ_f * checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) →
        ((T * n₀ : ℕ) : ℝ) ≤
          (324 * (M_L / μ_f) * (σTot ^ 2 / (μ_f * checkEta))) *
            Real.log (Δ₀ / checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)) := by
  let A : ℝ := (9 * M_L / μ_f) * Real.log (Δ₀ / checkEta)
  let T : ℕ := max 1 (Nat.ceil A)
  let B : ℝ := 9 * σTot ^ 2 / (μ_f * checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)
  let n₀ : ℕ := max 1 (Nat.ceil B)
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hT_ge : A ≤ (T : ℝ) := by
    have h1 : (Nat.ceil A : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil A)
    exact (Nat.le_ceil A).trans h1
  have hn₀_ge : B ≤ (n₀ : ℝ) := by
    have h1 : (Nat.ceil B : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil B)
    exact (Nat.le_ceil B).trans h1
  have hceil_le : ∀ r : ℝ, ((max 1 (Nat.ceil r) : ℕ) : ℝ) ≤ max 1 (r + 1) := fun r ↦ by
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (le_max_left _ _) ?_
    by_cases hr : 0 ≤ r
    · exact (Nat.ceil_lt_add_one hr).le.trans (le_max_right _ _)
    · push Not at hr
      rw [Nat.ceil_eq_zero.2 hr.le, Nat.cast_zero]
      exact zero_le_one.trans (le_max_left _ _)
  have hT_le : (T : ℝ) ≤ max 1 (A + 1) := hceil_le A
  have hn₀_le : (n₀ : ℝ) ≤ max 1 (B + 1) := hceil_le B
  have hprod_le : ((T * n₀ : ℕ) : ℝ) ≤ max 1 (A + 1) * max 1 (B + 1) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hT_le hn₀_le (Nat.cast_nonneg n₀) (zero_le_one.trans (le_max_left _ _))
  refine ⟨T, n₀, hT_pos, hn₀_pos, hT_ge, hn₀_ge, hprod_le, fun hA hB ↦ ?_⟩
  have hA2 : max 1 (A + 1) ≤ 2 * A := max_le (by linarith) (by linarith)
  have hB2 : max 1 (B + 1) ≤ 2 * B := max_le (by linarith) (by linarith)
  have hprod2 : ((T * n₀ : ℕ) : ℝ) ≤ (2 * A) * (2 * B) :=
    hprod_le.trans (mul_le_mul hA2 hB2 (zero_le_one.trans (le_max_left _ _)) (by linarith))
  have hid : (2 * A) * (2 * B) =
      (324 * (M_L / μ_f) * (σTot ^ 2 / (μ_f * checkEta))) *
        Real.log (Δ₀ / checkEta) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ) := by
    dsimp only [A, B]
    ring
  linarith

end MinibatchSGD

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `f(x) = ‖x - (0, 5)‖^2`,
`g(x) = x₀^2 + (2 * x₁ - 1)^2 - 4`, initial point `x₀ = (0, 1/2)`, safe multiplier `lam = 6`,
and nonzero gradient perturbation `xi = (1, 0)`: verifies safe dual initialization, descent,
feasibility of the perturbed gradient step, and strict geometric contraction. -/
theorem safe_init_planar_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 5]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - c‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • (x - c)
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 4 * (2 * x 1 - 1)]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let gTilde : EuclideanSpace ℝ (Fin 2) := (gf x₀ + (6 : ℝ) • gg x₀) + xi
    let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ - (1 / (2 * (2 + 6 * 8 : ℝ))) • gTilde
    TauCeti.HasLipschitzGrad 2 f gf ∧ TauCeti.HasLipschitzGrad 8 g gg ∧
      StrongConvexOn univ 2 f ∧ ConvexOn ℝ univ g ∧
      lagrangian f g x₁ 6 ≤ lagrangian f g x₀ 6 ∧
      x₁ ∈ feasibleSet g ∧
      lagrangian f g x₁ 6 - lagrangian f g (primalOpt f g 6) 6 ≤
        (1 - 2 / (9 * (2 + 6 * 8 : ℝ))) *
          (lagrangian f g x₀ 6 - lagrangian f g (primalOpt f g 6) 6) := by
  intro c f g gf gg x₀ xi gTilde x₁
  have hf_fd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (gf x)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hrem : f y - f x - innerSL ℝ (gf x) (y - x) = ‖y - x‖ ^ 2 := by
      have hsplit : y - c = (x - c) + (y - x) := by abel
      simp only [f, gf, innerSL_apply_apply, real_inner_smul_left]
      rw [hsplit, norm_add_sq_real]
      ring
    rw [hrem, Real.norm_of_nonneg (sq_nonneg _), sq]
    have hdist : ‖y - x‖ < ε := by simpa [dist_eq_norm] using hy
    exact mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
  have hf_sm : TauCeti.HasLipschitzGrad 2 f gf := by
    refine ⟨by norm_num, hf_fd, fun x y ↦ ?_⟩
    have hsub : gf x - gf y = (2 : ℝ) • (x - y) := by
      dsimp only [gf]
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hg_fd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt g (innerSL ℝ (gg x)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by norm_num : (0 : ℝ) < 4))] with y hy
    have hinner : innerSL ℝ (gg x) (y - x) =
        2 * x 0 * (y 0 - x 0) + 4 * (2 * x 1 - 1) * (y 1 - x 1) := by
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, gg, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hrem : g y - g x - innerSL ℝ (gg x) (y - x) =
        (y 0 - x 0) ^ 2 + 4 * (y 1 - x 1) ^ 2 := by
      rw [hinner]
      dsimp only [g]
      ring
    have hnorm_sq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hrem_nn : 0 ≤ g y - g x - innerSL ℝ (gg x) (y - x) := by
      rw [hrem]
      positivity
    have hrem_le : g y - g x - innerSL ℝ (gg x) (y - x) ≤ 4 * ‖y - x‖ ^ 2 := by
      rw [hrem, hnorm_sq]
      nlinarith [sq_nonneg (y 0 - x 0)]
    rw [Real.norm_of_nonneg hrem_nn]
    have hdist : ‖y - x‖ < ε / 4 := by simpa [dist_eq_norm] using hy
    have h4 : 4 * ‖y - x‖ ≤ ε := by linarith
    calc g y - g x - innerSL ℝ (gg x) (y - x) ≤ 4 * ‖y - x‖ ^ 2 := hrem_le
      _ = (4 * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have hg_sm : TauCeti.HasLipschitzGrad 8 g gg := by
    refine ⟨by norm_num, hg_fd, fun x y ↦ ?_⟩
    have hsq : ‖gg x - gg y‖ ^ 2 ≤ (8 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gg, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hf_sc : StrongConvexOn univ 2 f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    have hdiff : (x - c) - (y - c) = x - y := by abel
    have hid : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - ‖a • (x - c) + b • (y - c)‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 := by
      have h1 : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
          a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫ + b ^ 2 * ‖y - c‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow]
        ring
      have h2 : ‖x - y‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫ + ‖y - c‖ ^ 2 := by
        rw [← hdiff, norm_sub_sq_real]
      rw [h1, h2]
      have ha' : a - a ^ 2 = a * b := by nlinarith
      have hb' : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    simp only [f, smul_eq_mul]
    rw [hcomb]
    linarith
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
    have h1 : (2 * (a * x 1 + b * y 1) - 1) ^ 2 ≤
        a * (2 * x 1 - 1) ^ 2 + b * (2 * y 1 - 1) ^ 2 := by
      have hlin : 2 * (a * x 1 + b * y 1) - 1 = a * (2 * x 1 - 1) + b * (2 * y 1 - 1) := by
        nlinarith
      rw [hlin]
      nlinarith [sq_nonneg ((2 * x 1 - 1) - (2 * y 1 - 1)), mul_nonneg ha hb]
    linarith
  have hgx₀ : g x₀ = -4 := by
    simp only [g, x₀]
    norm_num
  have hfx₀ : f x₀ = 81 / 4 := by
    simp only [f]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x₀, c]
    norm_num
  have hxi_norm : ‖xi‖ = 1 := by
    have hsq : ‖xi‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [xi]
    exact (sq_eq_sq₀ (norm_nonneg xi) zero_le_one).1 hsq
  have hgt_sq : ‖gTilde‖ ^ 2 = 82 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [gTilde, gf, gg, x₀, c, xi, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  have hxi_le : ‖xi‖ ≤ ‖gTilde‖ / 2 := by
    have hsq : (2 * ‖xi‖) ^ 2 ≤ ‖gTilde‖ ^ 2 := by
      rw [hxi_norm, hgt_sq]
      norm_num
    have h2 : 2 * ‖xi‖ ≤ ‖gTilde‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq
    linarith
  have hML : (0 : ℝ) < 2 + 6 * 8 := by norm_num
  have hdesc : lagrangian f g x₁ 6 ≤ lagrangian f g x₀ 6 :=
    lagrangian_step_le_of_disturb (by norm_num) hf_sm hg_sm hML (by positivity)
      (by norm_num) rfl hxi_le
  have hfeas : x₁ ∈ feasibleSet g :=
    mem_feasibleSet_of_lagrangian_le_init (fMin := 0) (by norm_num) (by linarith [hgx₀])
      (sq_nonneg _) (by rw [hfx₀, hgx₀]; norm_num) hdesc
  have hcontract := lagrangian_step_contract_of_disturb (by norm_num) (by norm_num) hf_sc hg_conv
    hf_sm hg_sm hML rfl hxi_le
  exact ⟨hf_sm, hg_sm, hf_sc, hg_conv, hdesc, hfeas, hcontract⟩

end Witness

end Papers.arxiv_2505_09349

end
