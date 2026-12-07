module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGSimpleRates
public import Papers.arxiv_2505_11670.AdaNAGLocalRates
public import Papers.arxiv_2505_11670.AdaGD
public import Papers.arxiv_2505_11670.AdaNAGGParams
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# AdaNAG-G, Simple AdaNAG Counterexamples & Joint Non-Vacuity Witnesses

Formalizes on genuine convex smooth real inner product spaces (`ℝ` and
`EuclideanSpace ℝ (Fin 2)`):

1. **AdaNAG-G (`thm:adanag_g`, `cor:adanag_half`, `lemma:asymptotic_lower_bound_step_size`)**:
   replacing `τ₀^2, τ₀` by `θ₀^2, θ₂` from AdaNAG in `R` breaks `cor:adanag_half` at `k = 1` on
   `EuclideanSpace ℝ (Fin 2)` (`adaNAGG_erratum_counterexample`), and on `f ≡ 0` over `ℝ` the
   step sizes diverge `s_k → +∞` so Mathlib's `ℝ`-valued `liminf` totals to `0 < 1/3` without
   `IsCoboundedUnder (· ≥ ·)` (`adaNAGG_real_liminf_constant_fun_counterexample`).
2. **Simple AdaNAG (`alg:AdaNAG-S`, `thm:main_simple`)**: disproves literal line 41 (`60 / 127`
   in `z₁` on `1`-smooth convex Huber over `ℝ`), literal line 55 (`k ↦ k - 2` rational step
   sizes under both `24` and `57 / 2` on `ceFun (1 / 500)`), and the unconditional `24` constant
   (`adaNAGSimple_erratum_counterexample`) at `k = 150`.
3. **Joint non-vacuity witness (`joint_intended_domain_nonvacuity`)**: simultaneous satisfiability
   on `EuclideanSpace ℝ (Fin 2)` with `L = 1`, `L₀ = 1/2 < L`, `g x₀ ≠ 0`, and `x₀ ≠ xStar` for
   `AdaNAG`, `AdaNAGSimple`, `AdaNAGRelaxed`, `AdaGD` (`corAdagd`), and `AdaNAG-G` (`p = 12` and
   square-root).

See `CounterexamplesAdaNAGGD.lean` for the literal-bound AdaNAG and AdaGD counterexamples.
All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section E2QuadHelpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e2QuadFun (c₁ c₂ : ℝ) (u : E2) : ℝ :=
  (1 / 2) * c₁ * u 0 ^ 2 + (1 / 2) * c₂ * u 1 ^ 2

private def e2QuadGrad (c₁ c₂ : ℝ) (u : E2) : E2 :=
  !₂[c₁ * u 0, c₂ * u 1]

private theorem e2Quad_props {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁L : c₁ ≤ 1)
    (hc₂ : 0 ≤ c₂) (hc₂L : c₂ ≤ 1) :
    ConvexOn ℝ univ (e2QuadFun c₁ c₂) ∧
      TauCeti.HasLipschitzGrad 1 (e2QuadFun c₁ c₂) (e2QuadGrad c₁ c₂) ∧
      IsMinOn (e2QuadFun c₁ c₂) univ (0 : E2) := by
  have hnorm_eq : ∀ v : E2, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hinner_eq : ∀ v w : E2, ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [mul_comm]
  have hsand : ∀ u v : E2,
      0 ≤ e2QuadFun c₁ c₂ v - e2QuadFun c₁ c₂ u - ⟪e2QuadGrad c₁ c₂ u, v - u⟫_ℝ ∧
        e2QuadFun c₁ c₂ v - e2QuadFun c₁ c₂ u - ⟪e2QuadGrad c₁ c₂ u, v - u⟫_ℝ ≤
          (1 / 2) * ‖v - u‖ ^ 2 := fun u v ↦ by
    have hi : ⟪e2QuadGrad c₁ c₂ u, v - u⟫_ℝ =
        c₁ * u 0 * (v 0 - u 0) + c₂ * u 1 * (v 1 - u 1) := by
      rw [hinner_eq]; simp [e2QuadGrad]
    have hn : ‖v - u‖ ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
      rw [hnorm_eq]; simp
    have hid : e2QuadFun c₁ c₂ v - e2QuadFun c₁ c₂ u - ⟪e2QuadGrad c₁ c₂ u, v - u⟫_ℝ =
        (1 / 2) * c₁ * (v 0 - u 0) ^ 2 + (1 / 2) * c₂ * (v 1 - u 1) ^ 2 := by
      rw [hi]; simp only [e2QuadFun]; ring
    rw [hid, hn]; constructor <;> nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have hconv : ConvexOn ℝ univ (e2QuadFun c₁ c₂) :=
    TauCeti.convexOn_univ_of_forall_add_inner_le (g := e2QuadGrad c₁ c₂) fun u v ↦ by
      linarith [(hsand u v).1]
  have hderiv : ∀ u : E2, HasFDerivAt (e2QuadFun c₁ c₂) (innerSL ℝ (e2QuadGrad c₁ c₂ u)) u :=
    fun u ↦ by
      rw [hasFDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.ball_mem_nhds u hε] with v hv
      have hlo := (hsand u v).1; have hhi := (hsand u v).2
      have hdist : ‖v - u‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlo]
      have : (1 / 2 : ℝ) * ‖v - u‖ ^ 2 ≤ ε * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
      linarith
  have hlip : ∀ u v : E2, ‖e2QuadGrad c₁ c₂ u - e2QuadGrad c₁ c₂ v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_eq, hnorm_eq]
    simp only [PiLp.sub_apply, e2QuadGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hc1_sq : c₁ ^ 2 ≤ 1 := by nlinarith
    have hc2_sq : c₂ ^ 2 ≤ 1 := by nlinarith
    have h1 : (c₁ * u 0 - c₁ * v 0) ^ 2 ≤ (u 0 - v 0) ^ 2 := by
      rw [show c₁ * u 0 - c₁ * v 0 = c₁ * (u 0 - v 0) by ring, mul_pow]
      nlinarith [sq_nonneg (u 0 - v 0), hc1_sq]
    have h2 : (c₂ * u 1 - c₂ * v 1) ^ 2 ≤ (u 1 - v 1) ^ 2 := by
      rw [show c₂ * u 1 - c₂ * v 1 = c₂ * (u 1 - v 1) by ring, mul_pow]
      nlinarith [sq_nonneg (u 1 - v 1), hc2_sq]
    linarith
  have hmin : IsMinOn (e2QuadFun c₁ c₂) univ (0 : E2) := fun u _ ↦ by
    have hz : e2QuadFun c₁ c₂ 0 = 0 := by simp [e2QuadFun]
    have hnn : 0 ≤ e2QuadFun c₁ c₂ u := by dsimp [e2QuadFun]; positivity
    simpa [hz] using hnn
  exact ⟨hconv, TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, hderiv, hlip⟩, hmin⟩

end E2QuadHelpers

section Erratum3AdaNAGG

/-- **Counterexample to the literal `θ₀² / θ₂` constants in `thm:adanag_g` (`cor:adanag_half`)**:
on `EuclideanSpace ℝ (Fin 2)` with `f(u) = (1/400) u₀² + (1/2) u₁²`, `x₀ = !₂[0, 1]`, and
`x₀Tilde = !₂[1, 1]` (`L₀ = 1 / 200`), replacing `τ₀², τ₀` by AdaNAG's `θ₀², θ₂` in `R` breaks
the `k = 1` bound of `cor:adanag_half`. -/
theorem adaNAGG_erratum_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ x₀Tilde xStar : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        let τ := adaNAGGSqrtTau; let α := adaNAGGSqrtAlpha; let B₀ := adaNAGGSqrtB0
        let L₀ := initialGuessL0 g x₀ x₀Tilde
        let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * ((1 / 10) / α 1) / L₀
        let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
        let R_lit := ‖x₀ - xStar‖ ^ 2 +
          (s₀ ^ 2 * (B₀ + α 0 ^ 2 * thetaSeq 0 ^ 2) - s₀ * α 0 * thetaSeq 2 / (2 * 1)) *
            ‖g x₀‖ ^ 2
        0 < L₀ ∧
          (1 / s 2) * (1 / (4 * (((1 : ℕ) : ℝ) + 4 - Real.sqrt (((1 : ℕ) : ℝ) + 4) / 2))) *
              R_lit <
            f (x 1) - f xStar := by
  let f := e2QuadFun (1 / 200) 1
  let g := e2QuadGrad (1 / 200) 1
  let x₀ : E2 := !₂[0, 1]; let x₀Tilde : E2 := !₂[1, 1]
  obtain ⟨hconv, hsmooth, hmin⟩ :=
    e2Quad_props (by norm_num : (0 : ℝ) ≤ 1 / 200) (by norm_num : (1 / 200 : ℝ) ≤ 1)
      zero_le_one le_rfl
  refine ⟨f, g, x₀, x₀Tilde, 0, hconv, hsmooth, hmin, ?_⟩
  intro τ α B₀ L₀ s₀ x s R_lit
  have hnorm_eq : ∀ v : E2, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hg0 : g x₀ = !₂[0, 1] := by
    ext i; fin_cases i <;> simp [g, e2QuadGrad, x₀]
  have hg0T : g x₀Tilde = !₂[1 / 200, 1] := by
    ext i; fin_cases i <;> simp [g, e2QuadGrad, x₀Tilde]
  have hL₀ : L₀ = 1 / 200 := by
    dsimp [L₀]; rw [initialGuessL0_def, hg0, hg0T]
    have hn1 : ‖!₂[(0 : ℝ), 1] - !₂[(1 / 200 : ℝ), 1]‖ = 1 / 200 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_eq]; norm_num
    have hn2 : ‖!₂[(0 : ℝ), 1] - !₂[(1 : ℝ), 1]‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_eq]; norm_num
    rw [hn1, hn2, div_one]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.73 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3_hi : Real.sqrt 3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2.24 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have htau0 : τ 0 = 2 * Real.sqrt 3 := by dsimp [τ]; rw [adaNAGGSqrtTau_def]; norm_num
  have htau1 : τ 1 = 4 := by
    dsimp [τ]; rw [adaNAGGSqrtTau_def]
    rw [show ((1 : ℕ) : ℝ) + 3 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hA0 : adaNAGGA τ α 0 = 6 := by
    rw [adaNAGGA_def, htau1]; dsimp [α]; rw [adaNAGGSqrtAlpha_def]; norm_num
  have hs0_val : s₀ = 80 * Real.sqrt 3 := by
    dsimp only [s₀]; rw [hL₀, hA0, htau0]; dsimp only [α]; simp only [adaNAGGSqrtAlpha_def]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; nlinarith [hs3_sq]
  have hx1_1 : x 1 1 = -59 - 60 * Real.sqrt 3 := by
    dsimp only [x]; rw [adaNAGGX_succ, adaNAGGY_def, adaNAGGZ_succ, adaNAGGX_zero, adaNAGGZ_zero,
      adaNAGGS_zero, hg0, htau0, htau1]
    dsimp only [α]; simp only [adaNAGGSqrtAlpha_def]
    simp only [x₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hs0_val]
    nlinarith [hs3_sq]
  have hf1_lb : (13251 : ℝ) < f (x 1) - f 0 := by
    have hx1_0 : x 1 0 = 0 := by
      dsimp only [x]; rw [adaNAGGX_succ, adaNAGGY_def, adaNAGGZ_succ, adaNAGGX_zero, adaNAGGZ_zero,
        adaNAGGS_zero, hg0]
      simp [x₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    have hf0 : f 0 = 0 := by simp [f, e2QuadFun]
    have hf1 : f (x 1) = (1 / 2) * (x 1 1) ^ 2 := by dsimp [f, e2QuadFun]; rw [hx1_0]; ring
    rw [hf0, sub_zero, hf1, hx1_1]; nlinarith [hs3_lo]
  have hR_ub : R_lit < 34678 := by
    dsimp only [R_lit, B₀, α]; rw [adaNAGGSqrtB0_def, adaNAGGSqrtAlpha_def,
      thetaSeq_zero, hnorm_eq, hnorm_eq, hg0, hs0_val]
    simp only [x₀, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have ht2 := thetaSeq_two_bounds.1
    have hs0_sq : (80 * Real.sqrt 3) ^ 2 = 19200 := by nlinarith [hs3_sq]
    rw [hs0_sq]
    nlinarith [hs3_lo, hs3_hi, ht2]
  have hs2_ge : (1 / 5 : ℝ) ≤ s 2 := by
    have hL₀_pos : 0 < initialGuessL0 g x₀ x₀Tilde := by
      change 0 < L₀; rw [hL₀]; norm_num
    have h := (adaNAGG_sqrt_convergence zero_lt_one hconv hsmooth hmin hL₀_pos).2.2.2.1 2
    rw [mul_one] at h; exact h
  have hden_gt : 3.09 < s 2 * (4 * (((1 : ℕ) : ℝ) + 4 - Real.sqrt (((1 : ℕ) : ℝ) + 4) / 2)) := by
    have h4 : 15.52 < 4 * (((1 : ℕ) : ℝ) + 4 - Real.sqrt (((1 : ℕ) : ℝ) + 4) / 2) := by
      norm_num; linarith
    nlinarith [hs2_ge]
  have hrhs_ub : (1 / s 2) * (1 / (4 * (((1 : ℕ) : ℝ) + 4 - Real.sqrt (((1 : ℕ) : ℝ) + 4) / 2))) *
      R_lit < 11223 := by
    have hs2_pos : 0 < s 2 := by linarith
    have hR_nn : 0 ≤ R_lit := by
      dsimp only [R_lit, B₀, α]; rw [adaNAGGSqrtB0_def, adaNAGGSqrtAlpha_def,
        thetaSeq_zero, hnorm_eq, hnorm_eq, hg0, hs0_val]
      simp only [x₀, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have ht2 := thetaSeq_two_bounds.2; have hs0_sq : (80 * Real.sqrt 3) ^ 2 = 19200 := by
        nlinarith [hs3_sq]
      rw [hs0_sq]; nlinarith [hs3_lo, hs3_hi, ht2]
    have hinv : (1 / s 2) * (1 / (4 * (((1 : ℕ) : ℝ) + 4 - Real.sqrt (((1 : ℕ) : ℝ) + 4) / 2))) <
        1 / 3.09 := by
      rw [one_div_mul_one_div, one_div_lt_one_div (by positivity) (by norm_num)]
      exact hden_gt
    nlinarith
  exact ⟨by rw [hL₀]; norm_num, hrhs_ub.trans (by norm_num : (11223 : ℝ) < 13251) |>.trans hf1_lb⟩

/-- **Necessity of `IsCoboundedUnder (· ≥ ·)` for the `ℝ`-valued `liminf` in `AdaNAG-G`**:
on the constant convex `1`-smooth objective `f ≡ 0` (`g ≡ 0`) over `ℝ` with `p = 12` (`L₀ = L = 1`),
`L_{k+1} = 0` for all `k` and the step sizes diverge (`s_k → +∞`). Consequently the `EReal` lower
bound `((1 / 3 : ℝ) : EReal) ≤ liminf s_k` holds unconditionally, whereas
`¬ IsCoboundedUnder (· ≥ ·) atTop s` and Mathlib's totalized `ℝ`-valued `Filter.liminf`
evaluates `sSup Set.univ = 0 < 1 / 3`. -/
theorem adaNAGG_real_liminf_constant_fun_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 0
    let τ := adaNAGGPolyTau 12
    let α := adaNAGGPolyAlpha 12
    let B₀ := adaNAGGPolyB0 12
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (adaNAGGPolyR 12 / α 1) / 1
    let s := adaNAGGS f g τ α s₀ B₀ (0 : ℝ)
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ (0 : ℝ) ∧
      Filter.Tendsto s Filter.atTop Filter.atTop ∧
      ((1 / (3 * 1) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) Filter.atTop ∧
      ¬ Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop s ∧
      Filter.liminf s Filter.atTop = 0 ∧
      Filter.liminf s Filter.atTop < 1 / (3 * 1) := by
  intro f g τ α B₀ s₀ s
  have hconv : ConvexOn ℝ univ f := convexOn_const 0 convex_univ
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun _ _ ↦ by simp [g]⟩
    have h0 : innerSL ℝ (g x) = 0 := by simp [g]
    rw [h0]
    exact hasFDerivAt_const (0 : ℝ) x
  have hmin : IsMinOn f univ (0 : ℝ) := fun _ _ ↦ le_rfl
  have hp : (2 : ℝ) < 12 := by norm_num
  have hadm := adaNAGGPolyAdmissible hp
  have hs₀ : 0 < s₀ := hadm.s0_pos zero_lt_one
  obtain ⟨_, _, _, _, helim, hrlim⟩ :=
    adaNAGG_poly_convergence_of_le hp zero_lt_one zero_lt_one le_rfl hconv hsmooth (0 : ℝ) hmin
  have hL_zero : ∀ k : ℕ, adaNAGGL f g τ α s₀ B₀ (0 : ℝ) k = 0 := fun k ↦ by
    rw [adaNAGGL_def]; exact stepLipEst_of_grad_eq rfl
  have hs_step : ∀ k : ℕ, s (k + 1) = adaNAGGRs τ α k * s k := fun k ↦ by
    change adaNAGGS f g τ α s₀ B₀ (0 : ℝ) (k + 1) = _
    rw [adaNAGGS_succ, hL_zero k, adaMinInv_zero]
  have hs_prod : ∀ d : ℕ,
      s (d + 1) = (∏ m ∈ Finset.Ico 1 (d + 1), adaNAGGRs τ α m) * s 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show d + 1 + 1 = (d + 1) + 1 by omega, hs_step (d + 1), ih,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1)]
      ring
  let gτ : ℕ → ℝ := fun k ↦ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))
  have hgτ_pos : ∀ k, 0 < gτ k := fun k ↦ div_pos (sq_pos_of_pos (hadm.tau_pos k))
    (mul_pos (hadm.tau_pos (k + 1)) (sub_pos.mpr (hadm.one_lt_tau (k + 1))))
  have htele : ∀ d : ℕ, ∏ m ∈ Finset.Ico 1 (d + 1), (α m / α (m + 1)) = α 1 / α (d + 1) :=
    fun d ↦ by
      induction d with
      | zero =>
        rw [zero_add, Finset.Ico_self, Finset.prod_empty, div_self (hadm.alpha_pos 1).ne']
      | succ d ih =>
        rw [show d + 1 + 1 = (d + 1) + 1 by omega,
          Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1), ih,
          div_mul_div_cancel₀ (hadm.alpha_pos (d + 1)).ne']
  have hs1_pos : 0 < s 1 :=
    adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau hadm.B_pos 0 1
  have hs_lb : ∀ d : ℕ, (α 1 * s 1) * ∏ k ∈ Finset.Ico 1 (d + 1), gτ k ≤ s (d + 1) := by
    intro d; rw [hs_prod d]
    have hfac : ∏ m ∈ Finset.Ico 1 (d + 1), adaNAGGRs τ α m =
        (∏ m ∈ Finset.Ico 1 (d + 1), (α m / α (m + 1))) *
          ∏ m ∈ Finset.Ico 1 (d + 1), gτ m := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m hm ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
      exact adaNAGGRs_succ_eq τ α j
    rw [hfac, htele d]
    have ha_le : α 1 ≤ α 1 / α (d + 1) :=
      le_div_self (hadm.alpha_pos 1).le (hadm.alpha_pos (d + 1)) (hadm.alpha_le_one (d + 1))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha_le (Finset.prod_nonneg fun k _ ↦ (hgτ_pos k).le))
      hs1_pos.le).trans_eq' (by ring)
  have hτ_eq : ∀ k : ℕ, τ k = TauCeti.chambolleDossalWeight 12 (k + 2) := fun k ↦ by
    dsimp [τ]; rw [adaNAGGPolyTau_def, TauCeti.chambolleDossalWeight_def]; push_cast; ring
  have hgτ_eq : ∀ k : ℕ, gτ k = TauCeti.chambolleDossalWeight 12 (k + 2) ^ 2 /
      (TauCeti.chambolleDossalWeight 12 (k + 2 + 1) *
        (TauCeti.chambolleDossalWeight 12 (k + 2 + 1) - 1)) := fun k ↦ by
    simp only [gτ, hτ_eq, add_assoc]
  have hprod : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Ico 1 N, gτ k)
      Filter.atTop Filter.atTop := by
    simpa only [hgτ_eq] using chambolleDossalWeight_prod_tendsto_atTop hp 2
  have hs_top_shift : Filter.Tendsto (fun d : ℕ ↦ s (d + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hs_lb ((hprod.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop
      (mul_pos (hadm.alpha_pos 1) hs1_pos))
  have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hs_top_shift
  have hlim_zero : Filter.liminf s Filter.atTop = 0 := by
    have huniv : {a : ℝ | ∀ᶠ n in Filter.atTop, a ≤ s n} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun a ↦ hs_top.eventually_ge_atTop a
    rw [Filter.liminf_eq, huniv, Real.sSup_univ]
  have hnot_cob : ¬ Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop s := fun hcob ↦ by
    have hge := hrlim hcob
    linarith [hlim_zero]
  exact ⟨hconv, hsmooth, hmin, hs_top, helim, hnot_cob, hlim_zero, by linarith⟩

end Erratum3AdaNAGG

section SimpleAdaNAGCounterexample

/-- Re-export of `adaNAGSimple_main_simple_counterexample_subopt`: the unrelaxed constant `24` in
`thm:main_simple` fails on `ℝ` at `k = 150`. -/
theorem adaNAGSimple_erratum_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        24 * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) *
          adaNAGSimpleR g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar <
        f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde) 150) -
          f xStar :=
  adaNAGSimple_main_simple_counterexample_subopt

/-- Re-export of `adaNAGSimple_lit41_counterexample`: literal line 41 (`60 / 127` in `z₁`) of
`alg:AdaNAG-S` causes `V₀ > V_{-1}` on `1`-smooth convex Huber over `ℝ`. -/
theorem adaNAGSimple_lit41_erratum_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 2 / 101 ∧
        let s₀ := adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde
        adaNAGSimpleVM1 g x₀ s₀ xStar < adaNAGSimpleLitV0 (60 / 127) f g x₀ s₀ xStar ∧
        adaNAGSimpleVM1 g x₀ s₀ xStar -
            (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * 1)) * ‖g x₀‖ ^ 2 <
          adaNAGSimpleLitV0 (60 / 127) f g x₀ s₀ xStar :=
  adaNAGSimple_lit41_counterexample

/-- Re-export of `adaNAGSimple_lit55_counterexample`: literal line 55 (`k ↦ k - 2` rational step
sizes) of `alg:AdaNAG-S` violates `thm:main_simple` at `k = 150` under both `24` and `57 / 2`. -/
theorem adaNAGSimple_lit55_erratum_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        let s₀ := adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde
        let x150 := adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 150
        let R := adaNAGSimpleR g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar
        24 * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) * R < f x150 - f xStar ∧
        (57 / 2 : ℝ) * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) * R <
          f x150 - f xStar :=
  adaNAGSimple_lit55_counterexample

end SimpleAdaNAGCounterexample

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `L = 1`,
`L₀ = 1/2 < L`, `g x₀ ≠ 0`, and `x₀ ≠ xStar`, simultaneously satisfying the main convergence
theorems for AdaNAG, Simple AdaNAG, Relaxed AdaNAG, AdaGD (`corAdagd`), and AdaNAG-G (`p = 12`
and square-root). -/
theorem joint_intended_domain_nonvacuity :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ x₀Tilde xStar : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsLocallySmooth f g ∧
        IsMinOn f univ xStar ∧ initialGuessL0 g x₀ x₀Tilde = 1 / 2 ∧
        (0 : ℝ) < initialGuessL0 g x₀ x₀Tilde ∧ initialGuessL0 g x₀ x₀Tilde < 1 ∧
        g x₀ ≠ 0 ∧ x₀ ≠ xStar ∧
        (∀ k : ℕ, f (adaNAGX f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k) - f xStar ≤
          (25.5 * 1 / ((k : ℝ) + 4) ^ 2) *
            adaNAGRRep g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar) ∧
        (∀ k : ℕ, f (adaNAGSimpleX f g x₀
            (adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde) k) - f xStar ≤
          (28.5 * 1 / (((k : ℝ) + 3) * ((k : ℝ) + 5))) *
            adaNAGSimpleR g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar) ∧
        (∃ Rbar Lloc : ℝ, 0 < Rbar ∧ 0 < Lloc ∧
          AdaNAGRates f g (adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀
            (0.4255 / initialGuessL0 g x₀ x₀Tilde)) xStar Lloc
            (adaNAGRRep g x₀ (initialGuessL0 g x₀ x₀Tilde) Lloc xStar)) ∧
        (∀ k : ℕ, f (adaGDX f g (corAdagdA 1) (corAdagdB 1)
            (corAdagdR 1 * corAdagdA 1 0 / initialGuessL0 g x₀ x₀Tilde) x₀ k) - f xStar ≤
          1 / (2 * corAdagdR 1) * (1 / (1 * ((k : ℝ) + 1) + 2)) *
            adaGDConst (corAdagdB 1) g
              (corAdagdR 1 * corAdagdA 1 0 / initialGuessL0 g x₀ x₀Tilde) 1 x₀ xStar) ∧
        (∀ k : ℕ, 1 / (250 * (1 : ℝ)) ≤
          adaNAGGS f g (adaNAGGPolyTau 12) (adaNAGGPolyAlpha 12)
            ((adaNAGGA (adaNAGGPolyTau 12) (adaNAGGPolyAlpha 12) 0 /
                (adaNAGGPolyAlpha 12 0 * adaNAGGPolyTau 12 0)) *
              (adaNAGGPolyR 12 / adaNAGGPolyAlpha 12 1) / initialGuessL0 g x₀ x₀Tilde)
            (adaNAGGPolyB0 12) x₀ k) ∧
        (∀ k : ℕ, 1 / (5 * (1 : ℝ)) ≤
          adaNAGGS f g adaNAGGSqrtTau adaNAGGSqrtAlpha
            ((adaNAGGA adaNAGGSqrtTau adaNAGGSqrtAlpha 0 /
                (adaNAGGSqrtAlpha 0 * adaNAGGSqrtTau 0)) *
              ((1 / 10) / adaNAGGSqrtAlpha 1) / initialGuessL0 g x₀ x₀Tilde)
            adaNAGGSqrtB0 x₀ k) := by
  let f := e2QuadFun (1 / 2) 1; let g := e2QuadGrad (1 / 2) 1
  let x₀ : E2 := !₂[0, 1]; let x₀Tilde : E2 := !₂[1, 1]; let xStar : E2 := 0
  obtain ⟨hconv, hsmooth, hmin⟩ :=
    e2Quad_props (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      zero_le_one le_rfl
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hnorm_eq : ∀ v : E2, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hg0 : g x₀ = !₂[0, 1] := by ext i; fin_cases i <;> simp [g, e2QuadGrad, x₀]
  have hg0T : g x₀Tilde = !₂[1 / 2, 1] := by ext i; fin_cases i <;> simp [g, e2QuadGrad, x₀Tilde]
  have hL₀_eq : initialGuessL0 g x₀ x₀Tilde = 1 / 2 := by
    rw [initialGuessL0_def, hg0, hg0T]
    have hn1 : ‖!₂[(0 : ℝ), 1] - !₂[(1 / 2 : ℝ), 1]‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_eq]; norm_num
    have hn2 : ‖!₂[(0 : ℝ), 1] - !₂[(1 : ℝ), 1]‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_eq]; norm_num
    rw [hn1, hn2, div_one]
  have hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde := by rw [hL₀_eq]; norm_num
  have hg0_ne : g x₀ ≠ 0 := by
    intro h; have := congrArg (fun v : E2 ↦ v 1) h; rw [hg0] at this; norm_num at this
  have hx0_ne : x₀ ≠ xStar := by
    intro h; have := congrArg (fun v : E2 ↦ v 1) h; simp [x₀, xStar] at this
  refine ⟨f, g, x₀, x₀Tilde, xStar, hconv, hsmooth, hf, hmin, hL₀_eq, hL₀,
    by rw [hL₀_eq]; norm_num, hg0_ne, hx0_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk := (adaNAG_main_tight_rounded hconv hsmooth zero_lt_one hmin hL₀).1 k
    exact hk.1.trans hk.2
  · intro k
    simpa only [show (28.5 : ℝ) = 57 / 2 by norm_num] using
      adaNAGSimple_subopt_bound hconv hsmooth zero_lt_one hmin hL₀ k
  · obtain ⟨Rbar, Lloc, hR, hL, _, _, hr⟩ :=
      adaNAG_thm_local_smooth_rounded_proper hconv hf hmin hL₀
    exact ⟨Rbar, Lloc, hR, hL, hr⟩
  · exact (corAdagd_rates hconv hf hmin zero_lt_one le_rfl x₀ x₀Tilde hL₀ zero_lt_one
      fun u _ v _ ↦ hsmooth.lipschitz u v).1
  · exact (adaNAGG_12_convergence zero_lt_one hconv hsmooth hmin hL₀).2.2.2.1
  · exact (adaNAGG_sqrt_convergence zero_lt_one hconv hsmooth hmin hL₀).2.2.2.1

end NonVacuityWitnesses

end Papers.arxiv_2505_11670
