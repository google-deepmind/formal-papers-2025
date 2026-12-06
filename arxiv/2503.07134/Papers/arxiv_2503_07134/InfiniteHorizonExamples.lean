module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.InfiniteHorizon

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import Papers.arxiv_2503_07134.InfiniteHorizonArrow
import Papers.arxiv_2503_07134.InfiniteHorizonPMP

/-!
# Infinite-Horizon Examples: Fishery Differential Game and LQ Regulators

This module formalizes all examples in Chapter 3 of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms:

* Section 3.3 (`BeispielDockner`, `3-3-Fischerei.tex:1-80`): the two-player fishery differential
  game in log-transformed and original state variables, Pontryagin verification with `pᵢ ≡ 0`,
  global Nash equilibrium, monotonicity/positivity/asymptotic limit `z_∞`, and the erratum in
  `3-3-Fischerei.tex:77` (dropped `/ r` factor in the asymptotic formula).
* Section 3.4 (`BeispielRegler1` and `BeispielRegler2`, `3-4-Arrow.tex:47-124`): linear-quadratic
  regulators violating `IsLimRegular`, satisfying `IsLipRegularWith` for every `γ > 0`, global and
  strong local optimality via Arrow sufficiency (`infinite_horizon_arrow_sufficient`), clarification
  of the `"konvex"`/`"konkav"` sign terminology in `3-4-Arrow.tex:59,66`, and non-convergence at `∞`
  in `BeispielRegler2`.

## Main declarations

* `fisheryLogPlayerProblem`, `fisheryOptCtrl₁`, `fisheryOptCtrl₂`, `fisheryOptState`,
  `fisheryLimitState`, `fisheryDockner_pmp_and_nash`, `fisheryDockner_limit_erratum_3_3_77`.
* `regulator1Problem`, `regulator2Problem`, `regLam1`, `reg1State`, `reg1Ctrl`, `reg1Adjoint`,
  `reg2State`, `reg2Ctrl`, `reg2Adjoint`, `regulator1_optimal`, `regulator2_optimal`,
  `regulator2_diverges_atTop`.

## Source correspondence

* `3-3-Fischerei.tex` (`BeispielDockner`, lines 1–80).
* `3-4-Arrow.tex` (`BeispielRegler1`, lines 47–85; `BeispielRegler2`, lines 87–124).

## Formalization notes

* `3-3-Fischerei.tex:77`: the right-hand equality omits `/ r` on `(α - 1 / (c₁ + c₂))`, which
  fails whenever `r ≠ 1` (`fisheryDockner_limit_erratum_3_3_77`).
* `3-4-Arrow.tex:59,66`: the text refers to `H^𝒰` and `ℋ^𝒰` as `"konvex"` rather than concave
  under the monograph's maximization sign convention (`regulator_hamiltonian_concaveOn`).
-/

public section

namespace Papers.arxiv_2503_07134

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

section CommonHelpers

private lemma deriv_eq_gradient_ih {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    gradient f x = f' := by
  have hg : HasGradientAt f f' x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf.hasFDerivAt using 1
    ext; simp [RCLike.inner_apply, mul_comm]
  exact hg.gradient

private lemma isPiecewiseC1HalfLine_of_C1_bdd {f f' : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hc' : Continuous f')
    (hbdd : ∃ C : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ C) : IsPiecewiseC1HalfLine f := by
  refine ⟨hbdd, fun T hT ↦ ?_⟩
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => f | 1 => f' | _ => fun _ ↦ 0
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
  rw [uIcc_of_le hT]
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _) ?_ ?_
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hcont.continuousOn
    · exact hc'.continuousOn
  · intro j hj t _
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    exact hd t

private lemma hasDerivWithinAt_Ici_of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    derivWithin f (Ici t) t = f' :=
  hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

private lemma real_not_integrableOn_const_one :
    ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (0 : ℝ)) := by
  rw [integrableOn_const_iff, Real.volume_Ici]
  simp

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop (𝓝 0) := by
  have hpos : 0 < -c := neg_pos.mpr hc
  have hbot : Tendsto (fun t : ℝ ↦ -((-c) * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
  have heq : (fun t : ℝ ↦ Real.exp (c * t)) = fun t : ℝ ↦ Real.exp (-((-c) * t)) := by
    ext t; ring_nf
  rw [heq]
  exact Real.tendsto_exp_atBot.comp hbot

end CommonHelpers

/-! ### Section 3.3: Fishery Differential Game (`BeispielDockner`, `3-3-Fischerei.tex:1-80`) -/

section FisheryGame

/-- Log-transformed single-player infinite-horizon optimal control problem (`z = ln x`) against a
fixed opponent strategy `uOpp` (`3-3-Fischerei.tex:27-32,47-50`), negated in `f` so that
minimizing `P.objective` corresponds to maximizing `J_i`. -/
noncomputable def fisheryLogPlayerProblem (α r ϱ δ z₀ cᵢ uOpp : ℝ) :
    InfiniteHorizonControlProblem ℝ ℝ where
  x₀ := z₀
  U := Ioi 0
  ϱ := ϱ
  f _ _ u := -((1 / (u + uOpp) - cᵢ) * u)
  φ t z u := Real.exp (-δ * t) * (-r * z + α - u - uOpp)

/-- Nash equilibrium harvest rate `u₁* = c₂ / (c₁ + c₂)²` (`3-3-Fischerei.tex:72`). -/
noncomputable def fisheryOptCtrl₁ (c₁ c₂ : ℝ) : ℝ := c₂ / (c₁ + c₂) ^ 2

/-- Nash equilibrium harvest rate `u₂* = c₁ / (c₁ + c₂)²` (`3-3-Fischerei.tex:72`). -/
noncomputable def fisheryOptCtrl₂ (c₁ c₂ : ℝ) : ℝ := c₁ / (c₁ + c₂) ^ 2

/-- Equilibrium log-stock trajectory `z_*(t)` (`3-3-Fischerei.tex:74`). -/
noncomputable def fisheryOptState (α r δ z₀ c₁ c₂ t : ℝ) : ℝ :=
  (z₀ - (α - 1 / (c₁ + c₂)) / r) * Real.exp (r / δ * (Real.exp (-δ * t) - 1)) +
    (α - 1 / (c₁ + c₂)) / r

/-- True asymptotic limit `z_∞ = (z₀ - c₀ / r) e^{-r/δ} + c₀ / r` (`3-3-Fischerei.tex:76`). -/
noncomputable def fisheryLimitState (α r δ z₀ c₁ c₂ : ℝ) : ℝ :=
  (z₀ - (α - 1 / (c₁ + c₂)) / r) * Real.exp (-r / δ) + (α - 1 / (c₁ + c₂)) / r

/-- Erroneous right-hand expression printed in `3-3-Fischerei.tex:77`, omitting `/ r` on
`α - 1 / (c₁ + c₂)`. -/
noncomputable def fisheryPrintedWrongLimit (α r δ z₀ c₁ c₂ : ℝ) : ℝ :=
  z₀ * Real.exp (-r / δ) + (α - 1 / (c₁ + c₂)) * (1 - Real.exp (-r / δ))

lemma fisheryOptCtrl_pos_sum {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < fisheryOptCtrl₁ c₁ c₂ ∧ 0 < fisheryOptCtrl₂ c₁ c₂ ∧
    fisheryOptCtrl₁ c₁ c₂ + fisheryOptCtrl₂ c₁ c₂ = 1 / (c₁ + c₂) := by
  have hsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  refine ⟨div_pos hc₂ (sq_pos_of_pos hsum), div_pos hc₁ (sq_pos_of_pos hsum), ?_⟩
  dsimp [fisheryOptCtrl₁, fisheryOptCtrl₂]
  field_simp [hsum.ne']
  ring

lemma fishery_payoff_gap₁ {c₁ c₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 0 < u) :
    (1 / (fisheryOptCtrl₁ c₁ c₂ + fisheryOptCtrl₂ c₁ c₂) - c₁) * fisheryOptCtrl₁ c₁ c₂ -
      (1 / (u + fisheryOptCtrl₂ c₁ c₂) - c₁) * u =
    c₁ * (u - fisheryOptCtrl₁ c₁ c₂) ^ 2 / (u + fisheryOptCtrl₂ c₁ c₂) := by
  have hsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  have hu₂ : 0 < fisheryOptCtrl₂ c₁ c₂ := (fisheryOptCtrl_pos_sum hc₁ hc₂).2.1
  have hden : u + fisheryOptCtrl₂ c₁ c₂ ≠ 0 := (add_pos hu hu₂).ne'
  dsimp [fisheryOptCtrl₁, fisheryOptCtrl₂] at hden ⊢
  field_simp [hsum.ne', hden]
  ring

lemma fishery_payoff_gap₂ {c₁ c₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 0 < u) :
    (1 / (fisheryOptCtrl₁ c₁ c₂ + fisheryOptCtrl₂ c₁ c₂) - c₂) * fisheryOptCtrl₂ c₁ c₂ -
      (1 / (fisheryOptCtrl₁ c₁ c₂ + u) - c₂) * u =
    c₂ * (u - fisheryOptCtrl₂ c₁ c₂) ^ 2 / (fisheryOptCtrl₁ c₁ c₂ + u) := by
  have hsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  have hu₁ : 0 < fisheryOptCtrl₁ c₁ c₂ := (fisheryOptCtrl_pos_sum hc₁ hc₂).1
  have hden : fisheryOptCtrl₁ c₁ c₂ + u ≠ 0 := (add_pos hu₁ hu).ne'
  dsimp [fisheryOptCtrl₁, fisheryOptCtrl₂] at hden ⊢
  field_simp [hsum.ne', hden]
  ring

lemma fisheryOptState_hasDerivAt {α r δ z₀ c₁ c₂ : ℝ} (hr : r ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (fisheryOptState α r δ z₀ c₁ c₂)
      (Real.exp (-δ * t) * (-r * fisheryOptState α r δ z₀ c₁ c₂ t + α -
        fisheryOptCtrl₁ c₁ c₂ - fisheryOptCtrl₂ c₁ c₂)) t := by
  have hd_inner : HasDerivAt (fun s : ℝ ↦ r / δ * (Real.exp (-δ * s) - 1))
      (-r * Real.exp (-δ * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -δ * s) (-δ) t := by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s) - 1) (-δ * Real.exp (-δ * t)) t :=
      (((Real.hasDerivAt_exp _).comp t h1).sub_const 1).congr_deriv (by ring)
    exact (h2.const_mul (r / δ)).congr_deriv (by field_simp [hδ])
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (r / δ * (Real.exp (-δ * s) - 1)))
      (Real.exp (r / δ * (Real.exp (-δ * t) - 1)) * (-r * Real.exp (-δ * t))) t :=
    (Real.hasDerivAt_exp _).comp t hd_inner
  have hd := (hd_exp.const_mul (z₀ - (α - 1 / (c₁ + c₂)) / r)).add_const
    ((α - 1 / (c₁ + c₂)) / r)
  refine hd.congr_deriv ?_
  rcases eq_or_ne (c₁ + c₂) 0 with h0 | h0
  · dsimp [fisheryOptState, fisheryOptCtrl₁, fisheryOptCtrl₂]
    rw [h0]
    field_simp [hr]
    ring
  · dsimp [fisheryOptState, fisheryOptCtrl₁, fisheryOptCtrl₂]
    field_simp [h0, hr]
    ring

lemma fisheryOptState_bounds {α r δ z₀ c₁ c₂ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    let c₀r := (α - 1 / (c₁ + c₂)) / r
    min z₀ c₀r ≤ fisheryOptState α r δ z₀ c₁ c₂ t ∧
    fisheryOptState α r δ z₀ c₁ c₂ t ≤ max z₀ c₀r := by
  intro c₀r
  have hθ_pos : 0 < Real.exp (r / δ * (Real.exp (-δ * t) - 1)) := Real.exp_pos _
  have hθ_le : Real.exp (r / δ * (Real.exp (-δ * t) - 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine mul_nonpos_of_nonneg_of_nonpos (div_pos hr hδ).le ?_
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -δ * t ≤ 0)]
  set θ := Real.exp (r / δ * (Real.exp (-δ * t) - 1))
  have hconv : fisheryOptState α r δ z₀ c₁ c₂ t = θ * z₀ + (1 - θ) * c₀r := by
    dsimp [fisheryOptState, c₀r]; ring
  rw [hconv]
  refine ⟨?_, ?_⟩
  · nlinarith [min_le_left z₀ c₀r, min_le_right z₀ c₀r]
  · nlinarith [le_max_left z₀ c₀r, le_max_right z₀ c₀r]

lemma fisheryOptState_tendsto {α r δ z₀ c₁ c₂ : ℝ} (hδ : 0 < δ) :
    Tendsto (fisheryOptState α r δ z₀ c₁ c₂) atTop (𝓝 (fisheryLimitState α r δ z₀ c₁ c₂)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop (neg_neg_of_pos hδ)
  have harg : Tendsto (fun t : ℝ ↦ r / δ * (Real.exp (-δ * t) - 1)) atTop (𝓝 (-r / δ)) := by
    have h0 := (hexp0.sub_const 1).const_mul (r / δ)
    convert h0 using 2
    ring
  have hlim := (((Real.continuous_exp.tendsto _).comp harg).const_mul
    (z₀ - (α - 1 / (c₁ + c₂)) / r)).add_const ((α - 1 / (c₁ + c₂)) / r)
  exact hlim

lemma fisheryLimitState_pos {α r δ z₀ c₁ c₂ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hz₀ : 0 < z₀)
    (hα : 1 / (c₁ + c₂) < α) :
    0 < fisheryLimitState α r δ z₀ c₁ c₂ ∧
    fisheryLimitState α r δ z₀ c₁ c₂ =
      z₀ * Real.exp (-r / δ) + ((α - 1 / (c₁ + c₂)) / r) * (1 - Real.exp (-r / δ)) := by
  have hrew : fisheryLimitState α r δ z₀ c₁ c₂ =
      z₀ * Real.exp (-r / δ) + ((α - 1 / (c₁ + c₂)) / r) * (1 - Real.exp (-r / δ)) := by
    dsimp [fisheryLimitState]; ring
  have he_pos : 0 < Real.exp (-r / δ) := Real.exp_pos _
  have he_lt : Real.exp (-r / δ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hr) hδ)
  have hc₀r : 0 < (α - 1 / (c₁ + c₂)) / r := div_pos (sub_pos.mpr hα) hr
  exact ⟨by rw [hrew]; positivity, hrew⟩

lemma fisheryOptState_monotone_and_original {α r δ x₀ c₁ c₂ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hx₀ : 0 < x₀) :
    let z₀ := Real.log x₀
    let c₀r := (α - 1 / (c₁ + c₂)) / r
    let zStar := fisheryOptState α r δ z₀ c₁ c₂
    let xStar := fun t ↦ Real.exp (zStar t)
    (z₀ < c₀r → StrictMonoOn zStar (Ici 0)) ∧
    (z₀ = c₀r → ∀ t, zStar t = z₀) ∧
    (c₀r < z₀ → StrictAntiOn zStar (Ici 0)) ∧
    xStar 0 = x₀ ∧
    (∀ t ≥ 0, Real.exp (min z₀ c₀r) ≤ xStar t) ∧
    (∀ t : ℝ, HasDerivAt xStar
      (Real.exp (-δ * t) * (xStar t * (α - r * Real.log (xStar t)) -
        fisheryOptCtrl₁ c₁ c₂ * xStar t - fisheryOptCtrl₂ c₁ c₂ * xStar t)) t) := by
  intro z₀ c₀r zStar xStar
  have hθ_anti : StrictAnti (fun t : ℝ ↦ Real.exp (r / δ * (Real.exp (-δ * t) - 1))) := by
    intro a b hab
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (by nlinarith)) 1) (div_pos hr hδ)
  refine ⟨fun hlt a _ b _ hab ↦ ?_, fun heq t ↦ ?_, fun hgt a _ b _ hab ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [zStar, fisheryOptState]
    have hneg : z₀ - c₀r < 0 := sub_neg.mpr hlt
    linarith [mul_lt_mul_of_neg_left (hθ_anti hab) hneg]
  · dsimp only [zStar, fisheryOptState]
    rw [show z₀ - c₀r = 0 from sub_eq_zero.mpr heq, zero_mul, zero_add, heq]
  · dsimp only [zStar, fisheryOptState]
    have hpos : 0 < z₀ - c₀r := sub_pos.mpr hgt
    linarith [mul_lt_mul_of_pos_left (hθ_anti hab) hpos]
  · simp [xStar, zStar, fisheryOptState, z₀, Real.exp_log hx₀]
  · intro t ht
    rw [Real.exp_le_exp]
    exact (fisheryOptState_bounds hr hδ ht).1
  · intro t
    have hdz :=
      fisheryOptState_hasDerivAt (α := α) (z₀ := z₀) (c₁ := c₁) (c₂ := c₂) hr.ne' hδ.ne' t
    exact ((Real.hasDerivAt_exp (zStar t)).comp t hdz).congr_deriv (by
      rw [Real.log_exp]; ring)

/-- **Pontryagin verification and global Nash equilibrium for `BeispielDockner`**
(`3-3-Fischerei.tex:34-75`): `(z_*, u₁*, u₂*)` satisfies initial log-stock identity
`exp (z_*(0)) = x₀`, admissibility, Pontryagin's conditions with adjoint `p₁ = p₂ ≡ 0`, objective
convergence, and global Nash optimality over `PC([0, ∞), Ioi 0)`. -/
theorem fisheryDockner_pmp_and_nash {α r ϱ δ x₀ c₁ c₂ : ℝ} (hr : 0 < r) (hϱ : 0 < ϱ) (hδ : 0 < δ)
    (hx₀ : 0 < x₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let u₁Star := fisheryOptCtrl₁ c₁ c₂
    let u₂Star := fisheryOptCtrl₂ c₁ c₂
    let zStar := fisheryOptState α r δ (Real.log x₀) c₁ c₂
    let P₁ := fisheryLogPlayerProblem α r ϱ δ (Real.log x₀) c₁ u₂Star
    let P₂ := fisheryLogPlayerProblem α r ϱ δ (Real.log x₀) c₂ u₁Star
    Real.exp (zStar 0) = x₀ ∧
    P₁.IsAdmissible zStar (fun _ ↦ u₁Star) ∧
    P₂.IsAdmissible zStar (fun _ ↦ u₂Star) ∧
    (∀ t ≥ 0, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici t) t =
      -gradient (fun y ↦ infiniteHorizonPontryagin P₁ t y u₁Star 0) (zStar t)) ∧
    (∀ t ≥ 0, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici t) t =
      -gradient (fun y ↦ infiniteHorizonPontryagin P₂ t y u₂Star 0) (zStar t)) ∧
    (∀ t ≥ 0, ∀ v ∈ P₁.U,
      infiniteHorizonPontryagin P₁ t (zStar t) v 0 ≤
        infiniteHorizonPontryagin P₁ t (zStar t) u₁Star 0) ∧
    (∀ t ≥ 0, ∀ v ∈ P₂.U,
      infiniteHorizonPontryagin P₂ t (zStar t) v 0 ≤
        infiniteHorizonPontryagin P₂ t (zStar t) u₂Star 0) ∧
    (∀ z u₁, P₁.IsAdmissible z u₁ →
      ∃ v₁ : ℝ, P₁.HasObjective z u₁ v₁ ∧ P₁.objective zStar (fun _ ↦ u₁Star) ≤ v₁) ∧
    (∀ z u₂, P₂.IsAdmissible z u₂ →
      ∃ v₂ : ℝ, P₂.HasObjective z u₂ v₂ ∧ P₂.objective zStar (fun _ ↦ u₂Star) ≤ v₂) := by
  intro u₁Star u₂Star zStar P₁ P₂
  have hpos := fisheryOptCtrl_pos_sum hc₁ hc₂
  have hu₁_pos : 0 < u₁Star := hpos.1
  have hu₂_pos : 0 < u₂Star := hpos.2.1
  have hz_pc1 : IsPiecewiseC1HalfLine zStar := by
    refine isPiecewiseC1HalfLine_of_C1_bdd
      (fun t ↦ fisheryOptState_hasDerivAt hr.ne' hδ.ne' t) ?_ ?_
    · have hz_cont : Continuous zStar :=
        continuous_iff_continuousAt.mpr fun t ↦
          (fisheryOptState_hasDerivAt (α := α) (z₀ := Real.log x₀) (c₁ := c₁) (c₂ := c₂)
            hr.ne' hδ.ne' t).continuousAt
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((((continuous_const.mul hz_cont).add continuous_const).sub continuous_const).sub
          continuous_const)
    · refine ⟨max |Real.log x₀| |(α - 1 / (c₁ + c₂)) / r|, fun t ht ↦ ?_⟩
      obtain ⟨h1, h2⟩ := fisheryOptState_bounds (α := α) (z₀ := Real.log x₀) (c₁ := c₁)
        (c₂ := c₂) hr hδ ht
      rw [Real.norm_eq_abs, abs_le]
      set c₀r := (α - 1 / (c₁ + c₂)) / r
      exact ⟨le_trans (le_min
          (le_trans (neg_le_neg (le_max_left |Real.log x₀| |c₀r|)) (neg_abs_le _))
          (le_trans (neg_le_neg (le_max_right |Real.log x₀| |c₀r|)) (neg_abs_le _))) h1,
        le_trans h2 (max_le
          (le_trans (le_abs_self _) (le_max_left _ _))
          (le_trans (le_abs_self _) (le_max_right _ _)))⟩
  have hu_pc₁ : IsPiecewiseContinuousHalfLine (fun _ : ℝ ↦ u₁Star) :=
    isPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const ⟨|u₁Star|, fun _ _ ↦ by simp⟩
  have hu_pc₂ : IsPiecewiseContinuousHalfLine (fun _ : ℝ ↦ u₂Star) :=
    isPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const ⟨|u₂Star|, fun _ _ ↦ by simp⟩
  have hz₀ : zStar 0 = Real.log x₀ := by simp [zStar, fisheryOptState]
  have hadm₁ : P₁.IsAdmissible zStar (fun _ ↦ u₁Star) :=
    (P₁.isAdmissible_iff _ _).mpr ⟨hz_pc1, hu_pc₁, fun _ _ ↦ hu₁_pos, hz₀, fun T _ ↦
      ⟨∅, by simp, fun t _ ↦ fisheryOptState_hasDerivAt hr.ne' hδ.ne' t⟩⟩
  have hadm₂ : P₂.IsAdmissible zStar (fun _ ↦ u₂Star) :=
    (P₂.isAdmissible_iff _ _).mpr ⟨hz_pc1, hu_pc₂, fun _ _ ↦ hu₂_pos, hz₀, fun T _ ↦
      ⟨∅, by simp, fun t _ ↦ by
        convert fisheryOptState_hasDerivAt (α := α) (z₀ := Real.log x₀) (c₁ := c₁)
          (c₂ := c₂) hr.ne' hδ.ne' t using 2
        dsimp [P₂, fisheryLogPlayerProblem]; ring⟩⟩
  have hobj_conv₁ : ∀ z u, P₁.IsAdmissible z u →
      IntegrableOn (fun t ↦ Real.exp (-ϱ * t) * P₁.f t (z t) (u t)) (Ici 0) := by
    intro z u hadm
    obtain ⟨_, hu_pc, hu_mem, _, _⟩ := (P₁.isAdmissible_iff _ _).mp hadm
    obtain ⟨Cu, hCu⟩ := hu_pc.1
    have hcont_f : ContinuousOn (fun w : ℝ ↦ -((1 / (w + u₂Star) - c₁) * w)) (Ici 0) :=
      (((continuousOn_const.div (continuousOn_id.add continuousOn_const)
        fun w hw ↦ (add_pos_of_nonneg_of_pos hw hu₂_pos).ne').sub continuousOn_const).mul
        continuousOn_id).neg
    have hloc_f : IsLocallyPiecewiseContinuousHalfLine (fun t ↦ P₁.f t (z t) (u t)) := by
      refine isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ ?_
      obtain ⟨T, hT, hu_T⟩ := hu_pc.exists_isPiecewiseContinuousOn_gt hT₀
      refine ⟨T, hT, ?_⟩
      obtain ⟨S, hS, hc, hj⟩ := hu_T
      refine ⟨S, hS, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · exact (hcont_f _ (hu_mem ht.1.1).le).comp (hc t ht) fun r hr_mem ↦ (hu_mem hr_mem.1).le
      · obtain ⟨hcR, l, hl⟩ := hj s hs
        have hl_mem : 0 ≤ l :=
          isClosed_Ici.mem_of_tendsto hl <| by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hS hs).1), self_mem_nhdsWithin]
              with r hr1 _
            exact (hu_mem (mem_Ioi.mp hr1).le).le
        exact ⟨(hcont_f _ (hu_mem (hS hs).1.le).le).comp hcR
            fun r hr_mem ↦ (hu_mem ((hS hs).1.le.trans (mem_Ici.mp hr_mem))).le,
          -((1 / (l + u₂Star) - c₁) * l), (hcont_f _ hl_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl <| by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hS hs).1), self_mem_nhdsWithin]
                with r hr1 _
              exact (hu_mem (mem_Ioi.mp hr1).le).le)⟩
    refine integrableOn_exp_mul_of_bdd ((1 / u₂Star + c₁) * max Cu 0) hϱ ?_ fun t ht ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        |>.aestronglyMeasurable measurableSet_Ici).mul
          (aestronglyMeasurable_Ici_of_halfLine hloc_f)
    · have hu_pos_t : 0 < u t := hu_mem ht
      have hu_le : |u t| ≤ max Cu 0 := (hCu t ht).trans (le_max_left _ _)
      have h1 : |1 / (u t + u₂Star) - c₁| ≤ 1 / u₂Star + c₁ := by
        have hpos1 : 0 ≤ 1 / (u t + u₂Star) :=
          div_nonneg zero_le_one (add_pos hu_pos_t hu₂_pos).le
        have hle1 : 1 / (u t + u₂Star) ≤ 1 / u₂Star :=
          one_div_le_one_div_of_le hu₂_pos (le_add_of_nonneg_left hu_pos_t.le)
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      calc |P₁.f t (z t) (u t)| = |1 / (u t + u₂Star) - c₁| * |u t| := by
            simp [P₁, fisheryLogPlayerProblem, abs_mul]
        _ ≤ (1 / u₂Star + c₁) * max Cu 0 := mul_le_mul h1 hu_le (abs_nonneg _) (by positivity)
  have hobj_conv₂ : ∀ z u, P₂.IsAdmissible z u →
      IntegrableOn (fun t ↦ Real.exp (-ϱ * t) * P₂.f t (z t) (u t)) (Ici 0) := by
    intro z u hadm
    obtain ⟨_, hu_pc, hu_mem, _, _⟩ := (P₂.isAdmissible_iff _ _).mp hadm
    obtain ⟨Cu, hCu⟩ := hu_pc.1
    have hcont_f : ContinuousOn (fun w : ℝ ↦ -((1 / (w + u₁Star) - c₂) * w)) (Ici 0) :=
      (((continuousOn_const.div (continuousOn_id.add continuousOn_const)
        fun w hw ↦ (add_pos_of_nonneg_of_pos hw hu₁_pos).ne').sub continuousOn_const).mul
        continuousOn_id).neg
    have hloc_f : IsLocallyPiecewiseContinuousHalfLine (fun t ↦ P₂.f t (z t) (u t)) := by
      refine isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ ?_
      obtain ⟨T, hT, hu_T⟩ := hu_pc.exists_isPiecewiseContinuousOn_gt hT₀
      refine ⟨T, hT, ?_⟩
      obtain ⟨S, hS, hc, hj⟩ := hu_T
      refine ⟨S, hS, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · exact (hcont_f _ (hu_mem ht.1.1).le).comp (hc t ht) fun r hr_mem ↦ (hu_mem hr_mem.1).le
      · obtain ⟨hcR, l, hl⟩ := hj s hs
        have hl_mem : 0 ≤ l :=
          isClosed_Ici.mem_of_tendsto hl <| by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hS hs).1), self_mem_nhdsWithin]
              with r hr1 _
            exact (hu_mem (mem_Ioi.mp hr1).le).le
        exact ⟨(hcont_f _ (hu_mem (hS hs).1.le).le).comp hcR
            fun r hr_mem ↦ (hu_mem ((hS hs).1.le.trans (mem_Ici.mp hr_mem))).le,
          -((1 / (l + u₁Star) - c₂) * l), (hcont_f _ hl_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hl <| by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hS hs).1), self_mem_nhdsWithin]
                with r hr1 _
              exact (hu_mem (mem_Ioi.mp hr1).le).le)⟩
    refine integrableOn_exp_mul_of_bdd ((1 / u₁Star + c₂) * max Cu 0) hϱ ?_ fun t ht ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        |>.aestronglyMeasurable measurableSet_Ici).mul
          (aestronglyMeasurable_Ici_of_halfLine hloc_f)
    · have hu_pos_t : 0 < u t := hu_mem ht
      have hu_le : |u t| ≤ max Cu 0 := (hCu t ht).trans (le_max_left _ _)
      have h1 : |1 / (u t + u₁Star) - c₂| ≤ 1 / u₁Star + c₂ := by
        have hpos1 : 0 ≤ 1 / (u t + u₁Star) :=
          div_nonneg zero_le_one (add_pos hu_pos_t hu₁_pos).le
        have hle1 : 1 / (u t + u₁Star) ≤ 1 / u₁Star :=
          one_div_le_one_div_of_le hu₁_pos (le_add_of_nonneg_left hu_pos_t.le)
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      calc |P₂.f t (z t) (u t)| = |1 / (u t + u₁Star) - c₂| * |u t| := by
            simp [P₂, fisheryLogPlayerProblem, abs_mul]
        _ ≤ (1 / u₁Star + c₂) * max Cu 0 := mul_le_mul h1 hu_le (abs_nonneg _) (by positivity)
  refine ⟨by rw [hz₀, Real.exp_log hx₀], hadm₁, hadm₂, fun t _ ↦ ?_, fun t _ ↦ ?_,
    fun t _ v hv ↦ ?_, fun t _ v hv ↦ ?_, fun z u₁ hadm_z ↦ ?_, fun z u₂ hadm_z ↦ ?_⟩
  · have hconst : (fun y : ℝ ↦ infiniteHorizonPontryagin P₁ t y u₁Star 0) =
        fun _ ↦ Real.exp (-ϱ * t) * ((1 / (u₁Star + u₂Star) - c₁) * u₁Star) := by
      ext y; simp [infiniteHorizonPontryagin_apply, P₁, fisheryLogPlayerProblem]
    rw [hconst, hasDerivWithinAt_Ici_of_hasDerivAt (hasDerivAt_const _ _),
      deriv_eq_gradient_ih (hasDerivAt_const _ _), neg_zero]
  · have hconst : (fun y : ℝ ↦ infiniteHorizonPontryagin P₂ t y u₂Star 0) =
        fun _ ↦ Real.exp (-ϱ * t) * ((1 / (u₂Star + u₁Star) - c₂) * u₂Star) := by
      ext y; simp [infiniteHorizonPontryagin_apply, P₂, fisheryLogPlayerProblem]
    rw [hconst, hasDerivWithinAt_Ici_of_hasDerivAt (hasDerivAt_const _ _),
      deriv_eq_gradient_ih (hasDerivAt_const _ _), neg_zero]
  · simp only [infiniteHorizonPontryagin_apply, P₁, fisheryLogPlayerProblem,
      RCLike.inner_apply, conj_trivial, mul_zero, zero_sub, mul_neg, neg_neg]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hgap := fishery_payoff_gap₁ hc₁ hc₂ hv
    have hnn : 0 ≤ c₁ * (v - u₁Star) ^ 2 / (v + u₂Star) :=
      div_nonneg (mul_nonneg hc₁.le (sq_nonneg _)) (add_pos hv hu₂_pos).le
    linarith
  · simp only [infiniteHorizonPontryagin_apply, P₂, fisheryLogPlayerProblem,
      RCLike.inner_apply, conj_trivial, mul_zero, zero_sub, mul_neg, neg_neg]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hgap := fishery_payoff_gap₂ hc₁ hc₂ hv
    have hnn : 0 ≤ c₂ * (v - u₂Star) ^ 2 / (u₁Star + v) :=
      div_nonneg (mul_nonneg hc₂.le (sq_nonneg _)) (add_pos hu₁_pos hv).le
    rw [add_comm v u₁Star, add_comm u₂Star u₁Star]
    linarith
  · have h_star := P₁.hasObjective_of_integrableOn (hobj_conv₁ zStar (fun _ ↦ u₁Star) hadm₁)
    have h_cmp := P₁.hasObjective_of_integrableOn (hobj_conv₁ z u₁ hadm_z)
    refine ⟨_, h_cmp, ?_⟩
    rw [h_star.objective_eq]
    refine setIntegral_mono_on
      ((hobj_conv₁ zStar (fun _ ↦ u₁Star) hadm₁).mono_set Ioi_subset_Ici_self)
      ((hobj_conv₁ z u₁ hadm_z).mono_set Ioi_subset_Ici_self) measurableSet_Ioi fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    obtain ⟨_, _, hu_mem, _, _⟩ := (P₁.isAdmissible_iff _ _).mp hadm_z
    have hgap := fishery_payoff_gap₁ hc₁ hc₂ (hu_mem ht.le)
    have hnn : 0 ≤ c₁ * (u₁ t - u₁Star) ^ 2 / (u₁ t + u₂Star) :=
      div_nonneg (mul_nonneg hc₁.le (sq_nonneg _)) (add_pos (hu_mem ht.le) hu₂_pos).le
    dsimp [P₁, fisheryLogPlayerProblem]
    linarith
  · have h_star := P₂.hasObjective_of_integrableOn (hobj_conv₂ zStar (fun _ ↦ u₂Star) hadm₂)
    have h_cmp := P₂.hasObjective_of_integrableOn (hobj_conv₂ z u₂ hadm_z)
    refine ⟨_, h_cmp, ?_⟩
    rw [h_star.objective_eq]
    refine setIntegral_mono_on
      ((hobj_conv₂ zStar (fun _ ↦ u₂Star) hadm₂).mono_set Ioi_subset_Ici_self)
      ((hobj_conv₂ z u₂ hadm_z).mono_set Ioi_subset_Ici_self) measurableSet_Ioi fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    obtain ⟨_, _, hu_mem, _, _⟩ := (P₂.isAdmissible_iff _ _).mp hadm_z
    have hgap := fishery_payoff_gap₂ hc₁ hc₂ (hu_mem ht.le)
    have hnn : 0 ≤ c₂ * (u₂ t - u₂Star) ^ 2 / (u₁Star + u₂ t) :=
      div_nonneg (mul_nonneg hc₂.le (sq_nonneg _)) (add_pos hu₁_pos (hu_mem ht.le)).le
    dsimp [P₂, fisheryLogPlayerProblem]
    rw [add_comm (u₂ t) u₁Star, add_comm u₂Star u₁Star]
    linarith

/-- **Erratum in `3-3-Fischerei.tex:77`**: the printed asymptotic formula omits `/ r` on the
`α - 1 / (c₁ + c₂)` coefficient, so it differs from the true limit `fisheryLimitState` whenever
`r ≠ 1` (with `α > 1 / (c₁ + c₂)`, `r > 0`, `δ > 0`). -/
theorem fisheryDockner_limit_erratum_3_3_77 {α r δ z₀ c₁ c₂ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hα : 1 / (c₁ + c₂) < α) (hr1 : r ≠ 1) :
    fisheryLimitState α r δ z₀ c₁ c₂ - fisheryPrintedWrongLimit α r δ z₀ c₁ c₂ =
      (α - 1 / (c₁ + c₂)) * (1 / r - 1) * (1 - Real.exp (-r / δ)) ∧
    fisheryLimitState α r δ z₀ c₁ c₂ ≠ fisheryPrintedWrongLimit α r δ z₀ c₁ c₂ := by
  have heq : fisheryLimitState α r δ z₀ c₁ c₂ - fisheryPrintedWrongLimit α r δ z₀ c₁ c₂ =
      (α - 1 / (c₁ + c₂)) * (1 / r - 1) * (1 - Real.exp (-r / δ)) := by
    dsimp [fisheryLimitState, fisheryPrintedWrongLimit]
    field_simp [hr.ne']
    ring
  refine ⟨heq, fun h0 ↦ ?_⟩
  rw [sub_eq_zero.mpr h0] at heq
  have h1 : α - 1 / (c₁ + c₂) ≠ 0 := (sub_pos.mpr hα).ne'
  have h2 : 1 / r - 1 ≠ 0 := fun h ↦
    hr1 ((div_eq_one_iff_eq hr.ne').mp (sub_eq_zero.mp h)).symm
  have h3 : 1 - Real.exp (-r / δ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hr) hδ))).ne'
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 heq.symm

end FisheryGame

/-! ### Section 3.4: Linear-Quadratic Regulators (`BeispielRegler1` & `BeispielRegler2`) -/

section Regulators

/-- Tracking linear-quadratic regulator problem with reference signal `g : ℝ → ℝ`:
`J(x, u) = (1/2) ∫_0^∞ e^{-t} ((x(t) - g(t))² + u(t)²) dt`, `x' = x + u`, `x(0) = 0`. -/
noncomputable def regulatorProblem (g : ℝ → ℝ) : InfiniteHorizonControlProblem ℝ ℝ where
  x₀ := 0
  U := Set.univ
  ϱ := 1
  f t x u := ((x - g t) ^ 2 + u ^ 2) / 2
  φ _ x u := x + u

/-- Constant-reference LQ regulator (`BeispielRegler1`, `3-4-Arrow.tex:49-53`). -/
noncomputable def regulator1Problem : InfiniteHorizonControlProblem ℝ ℝ :=
  regulatorProblem (fun _ ↦ 1)

/-- Cosine-tracking LQ regulator (`BeispielRegler2`, `3-4-Arrow.tex:89-93`). -/
noncomputable def regulator2Problem : InfiniteHorizonControlProblem ℝ ℝ :=
  regulatorProblem Real.cos

/-- Stable characteristic root `λ₁ = (1 - √5) / 2` (`3-4-Arrow.tex:73,105`). -/
noncomputable def regLam1 : ℝ := (1 - Real.sqrt 5) / 2

lemma regLam1_props :
    regLam1 < 0 ∧ regLam1 - 1 < 0 ∧
    regLam1 ^ 2 = regLam1 + 1 ∧ (1 - regLam1) * (regLam1 - 1) = regLam1 - 2 := by
  have hsqrt5_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlam1_neg : regLam1 < 0 := by dsimp [regLam1]; linarith
  have hlam1_sq : regLam1 ^ 2 = regLam1 + 1 := by
    dsimp [regLam1]; linarith [sq (1 - Real.sqrt 5)]
  have hprod : (1 - regLam1) * (regLam1 - 1) = regLam1 - 2 := by linarith [hlam1_sq]
  exact ⟨hlam1_neg, by linarith, hlam1_sq, hprod⟩

private lemma regulator_pontryagin_identity (g t x u p : ℝ) :
    p * (x + u) - Real.exp (-t) * (((x - g) ^ 2 + u ^ 2) / 2) =
      (p * x - Real.exp (-t) / 2 * (x - g) ^ 2 + Real.exp t / 2 * p ^ 2) -
        Real.exp (-t) / 2 * (u - p * Real.exp t) ^ 2 := by
  have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : Real.exp (-t) * (p * Real.exp t) = p := by
    calc Real.exp (-t) * (p * Real.exp t)
        = p * (Real.exp (-t) * Real.exp t) := by ring
      _ = p := by rw [hexp_mul, mul_one]
  have hsq : Real.exp (-t) * (p * Real.exp t) ^ 2 = Real.exp t * p ^ 2 := by
    calc Real.exp (-t) * (p * Real.exp t) ^ 2
        = (Real.exp (-t) * Real.exp t) * Real.exp t * p ^ 2 := by ring
      _ = Real.exp t * p ^ 2 := by rw [hexp_mul, one_mul]
  calc p * (x + u) - Real.exp (-t) * (((x - g) ^ 2 + u ^ 2) / 2)
      = p * x - Real.exp (-t) / 2 * (x - g) ^ 2 + Real.exp (-t) * (p * Real.exp t) ^ 2 / 2 -
          Real.exp (-t) / 2 * (u - p * Real.exp t) ^ 2 +
          p * u - u * (Real.exp (-t) * (p * Real.exp t)) := by ring
    _ = (p * x - Real.exp (-t) / 2 * (x - g) ^ 2 + Real.exp t / 2 * p ^ 2) -
          Real.exp (-t) / 2 * (u - p * Real.exp t) ^ 2 := by rw [h1, hsq]; ring

private lemma regulator_hamiltonian_eq (g : ℝ → ℝ) (t x p : ℝ) :
    let P := regulatorProblem g
    BddAbove ((fun u ↦ infiniteHorizonPontryagin P t x u p) '' P.U) ∧
    (∀ u : ℝ, infiniteHorizonPontryagin P t x u p ≤
      infiniteHorizonPontryagin P t x (p * Real.exp t) p) ∧
    infiniteHorizonHamiltonian P t x p =
      p * x - Real.exp (-t) / 2 * (x - g t) ^ 2 + Real.exp t / 2 * p ^ 2 := by
  intro P
  have hle : ∀ u : ℝ, infiniteHorizonPontryagin P t x u p ≤
      p * x - Real.exp (-t) / 2 * (x - g t) ^ 2 + Real.exp t / 2 * p ^ 2 := fun u ↦ by
    simp only [infiniteHorizonPontryagin_apply, P, regulatorProblem, neg_one_mul,
      RCLike.inner_apply, conj_trivial, mul_comm _ p]
    rw [regulator_pontryagin_identity]
    linarith [mul_nonneg (div_nonneg (Real.exp_pos (-t)).le zero_le_two)
      (sq_nonneg (u - p * Real.exp t))]
  have hmax_val : infiniteHorizonPontryagin P t x (p * Real.exp t) p =
      p * x - Real.exp (-t) / 2 * (x - g t) ^ 2 + Real.exp t / 2 * p ^ 2 := by
    simp only [infiniteHorizonPontryagin_apply, P, regulatorProblem, neg_one_mul,
      RCLike.inner_apply, conj_trivial, mul_comm _ p]
    rw [regulator_pontryagin_identity, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
  refine ⟨⟨_, by rintro _ ⟨u, _, rfl⟩; exact hle u⟩, fun u ↦ hmax_val ▸ hle u, ?_⟩
  rw [infiniteHorizonHamiltonian_apply]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, mem_image_of_mem _ (mem_univ (p * Real.exp t))⟩
    (by rintro _ ⟨u, _, rfl⟩; exact hle u) fun w hw ↦
      ⟨_, mem_image_of_mem _ (mem_univ (p * Real.exp t)), hmax_val ▸ hw⟩

/-- Concavity of the LQ Pontryagin function and Hamiltonian (`3-4-Arrow.tex:59,62,66,99` use
`"konvex"` under the maximization sign convention, whereas in the standard concavity convention both
`u ↦ H^𝒰(t, x, u, p)` and `x ↦ ℋ^𝒰(t, x, p)` are strictly concave). -/
theorem regulator_hamiltonian_concaveOn (g : ℝ → ℝ) (t p : ℝ) :
    ConcaveOn ℝ Set.univ (fun x ↦ infiniteHorizonHamiltonian (regulatorProblem g) t x p) ∧
    (∀ x : ℝ, ¬ ConvexOn ℝ Set.univ
      (fun u ↦ infiniteHorizonPontryagin (regulatorProblem g) t x u p)) ∧
    ¬ ConvexOn ℝ Set.univ (fun x ↦ infiniteHorizonHamiltonian (regulatorProblem g) t x p) := by
  have heq : (fun x ↦ infiniteHorizonHamiltonian (regulatorProblem g) t x p) =
      fun x ↦ p * x - Real.exp (-t) / 2 * (x - g t) ^ 2 + Real.exp t / 2 * p ^ 2 :=
    funext fun x ↦ (regulator_hamiltonian_eq g t x p).2.2
  have hconc : ConcaveOn ℝ Set.univ
      (fun x ↦ infiniteHorizonHamiltonian (regulatorProblem g) t x p) := by
    rw [heq]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : a * x + b * y - g t = a * (x - g t) + b * (y - g t) := by
      calc a * x + b * y - g t = a * x + b * y - (a + b) * g t := by rw [hab, one_mul]
        _ = a * (x - g t) + b * (y - g t) := by ring
    have hq : (a * (x - g t) + b * (y - g t)) ^ 2 -
        (a * (x - g t) ^ 2 + b * (y - g t) ^ 2) = -a * b * (x - y) ^ 2 := by
      calc (a * (x - g t) + b * (y - g t)) ^ 2 - (a * (x - g t) ^ 2 + b * (y - g t) ^ 2)
          = a * (a - 1) * (x - g t) ^ 2 + 2 * a * b * (x - g t) * (y - g t) +
              b * (b - 1) * (y - g t) ^ 2 := by ring
        _ = a * (-b) * (x - g t) ^ 2 + 2 * a * b * (x - g t) * (y - g t) +
              b * (-a) * (y - g t) ^ 2 := by
            rw [show a - 1 = -b by linarith, show b - 1 = -a by linarith]
        _ = -a * b * (x - y) ^ 2 := by ring
    have hfull : (p * (a * x + b * y) - Real.exp (-t) / 2 * (a * x + b * y - g t) ^ 2 +
          Real.exp t / 2 * p ^ 2) -
        (a * (p * x - Real.exp (-t) / 2 * (x - g t) ^ 2 + Real.exp t / 2 * p ^ 2) +
          b * (p * y - Real.exp (-t) / 2 * (y - g t) ^ 2 + Real.exp t / 2 * p ^ 2)) =
        Real.exp (-t) / 2 * (a * b * (x - y) ^ 2) := by
      calc _ = (1 - (a + b)) * (Real.exp t / 2 * p ^ 2) -
            Real.exp (-t) / 2 * ((a * x + b * y - g t) ^ 2 -
              (a * (x - g t) ^ 2 + b * (y - g t) ^ 2)) := by ring
        _ = Real.exp (-t) / 2 * (a * b * (x - y) ^ 2) := by rw [hab, hcomb, hq]; ring
    have hc : 0 ≤ Real.exp (-t) / 2 * (a * b * (x - y) ^ 2) := by positivity
    linarith [hfull, hc]
  refine ⟨hconc, fun x hconv ↦ ?_, fun hconv ↦ ?_⟩
  · have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, infiniteHorizonPontryagin_apply, regulatorProblem, neg_one_mul,
      RCLike.inner_apply, conj_trivial] at hineq
    linarith [Real.exp_pos (-t)]
  · have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [heq] at hineq
    simp only [smul_eq_mul] at hineq
    linarith [Real.exp_pos (-t)]

private lemma regulator_not_isLimRegular {g : ℝ → ℝ} (x u : ℝ → ℝ) :
    ¬ (regulatorProblem g).IsLimRegular x u := by
  rw [InfiniteHorizonControlProblem.isLimRegular_iff]
  have heq : (fun t : ℝ ↦ ‖fderiv ℝ (fun y : ℝ ↦ (regulatorProblem g).φ t y (u t)) (x t)‖) =
      fun _ : ℝ ↦ (1 : ℝ) := by
    ext t
    have hfd : fderiv ℝ (fun y : ℝ ↦ y + u t) (x t) = ContinuousLinearMap.id ℝ ℝ := by
      have hd : HasDerivAt (fun y : ℝ ↦ y + u t) 1 (x t) := by
        simpa using (hasDerivAt_id (x t)).add_const (u t)
      rw [hd.hasFDerivAt.fderiv]
      ext; simp
    rw [show (fun y : ℝ ↦ (regulatorProblem g).φ t y (u t)) = fun y ↦ y + u t from rfl,
      hfd, ContinuousLinearMap.norm_id]
  rw [heq]
  exact real_not_integrableOn_const_one

private lemma regulator_isLipRegularWith_of_bdd {g xStar : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ t : ℝ, |g t| ≤ 1) (hx_bdd : ∃ Cx : ℝ, ∀ t ≥ 0, |xStar t| ≤ Cx)
    {γ : ℝ} (hγ : 0 < γ) :
    (regulatorProblem g).IsLipRegularWith xStar γ := by
  obtain ⟨Cx, hCx⟩ := hx_bdd
  rw [InfiniteHorizonControlProblem.isLipRegularWith_iff]
  refine ⟨hγ, fun U₁ hU₁ ↦ ?_⟩
  obtain ⟨Cu, hCu⟩ := hU₁.isBounded.exists_norm_le
  let Bx : ℝ := γ + max Cx 0 + 1
  let Bu : ℝ := max Cu 0
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁}
  have hqx : ∀ q ∈ S, |q.2.1| ≤ Bx := fun q hq ↦ by
    have h1 : |q.2.1 - xStar q.1| < γ := by simpa [Real.norm_eq_abs] using hq.2.1
    have h2 : |xStar q.1| ≤ max Cx 0 := (hCx q.1 hq.1).trans (le_max_left _ _)
    have h3 : |q.2.1| ≤ |q.2.1 - xStar q.1| + |xStar q.1| := by
      simpa using abs_add_le (q.2.1 - xStar q.1) (xStar q.1)
    dsimp [Bx]; linarith
  have hqu : ∀ q ∈ S, |q.2.2| ≤ Bu := fun q hq ↦ by
    have := hCu q.2.2 hq.2.2
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hcont_q1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hcont_q2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) S :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hcont_g : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.1) S :=
    (hg_cont.comp continuous_fst).continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((hcont_q1.sub hcont_g).pow 2).add (hcont_q2.pow 2)).div_const 2
  · exact hcont_q1.add hcont_q2
  · refine ⟨((Bx + 1) ^ 2 + Bu ^ 2) / 2 + (Bx + Bu), fun q hq ↦ ⟨?_, ?_⟩⟩
    · have h1 : |q.2.1 - g q.1| ≤ Bx + 1 :=
        (abs_sub _ _).trans (add_le_add (hqx q hq) (hg_bdd q.1))
      have h2 : (q.2.1 - g q.1) ^ 2 ≤ (Bx + 1) ^ 2 := by
        rw [← sq_abs (q.2.1 - g q.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : q.2.2 ^ 2 ≤ Bu ^ 2 := by
        rw [← sq_abs q.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) (hqu q hq) 2
      dsimp only [regulatorProblem]
      rw [abs_of_nonneg (by positivity)]
      have hx0 : 0 ≤ Bx := by dsimp [Bx]; linarith [le_max_right Cx 0]
      have hu0 : 0 ≤ Bu := le_max_right Cu 0
      linarith
    · rw [Real.norm_eq_abs]
      calc |q.2.1 + q.2.2| ≤ |q.2.1| + |q.2.2| := abs_add_le _ _
        _ ≤ Bx + Bu := add_le_add (hqx q hq) (hqu q hq)
        _ ≤ ((Bx + 1) ^ 2 + Bu ^ 2) / 2 + (Bx + Bu) := by
            nlinarith [sq_nonneg (Bx + 1), sq_nonneg Bu]
  · intro t _ x' _ u _
    refine ⟨?_, ?_⟩
    · have hd1 : HasDerivAt (fun y : ℝ ↦ ((y - g t) ^ 2 + u ^ 2) / 2) (x' - g t) x' :=
        (((((hasDerivAt_id x').sub_const (g t)).pow 2).add_const (u ^ 2)).div_const 2).congr_deriv
          (by simp)
      exact hd1.differentiableAt
    · exact ((hasDerivAt_id x').add_const u).differentiableAt
  · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun y ↦ (regulatorProblem g).f q.1 y q.2.2) q.2.1)
        (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 - g q.1) • ContinuousLinearMap.id ℝ ℝ) S := fun q _ ↦ by
      dsimp only [regulatorProblem]
      have hd1 : HasDerivAt (fun y : ℝ ↦ ((y - g q.1) ^ 2 + q.2.2 ^ 2) / 2)
          (q.2.1 - g q.1) q.2.1 :=
        (((((hasDerivAt_id q.2.1).sub_const (g q.1)).pow 2).add_const
          (q.2.2 ^ 2)).div_const 2).congr_deriv (by simp)
      rw [hd1.hasFDerivAt.fderiv]; ext; simp
    exact ((hcont_q1.sub hcont_g).smul continuousOn_const).congr heq
  · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun y ↦ (regulatorProblem g).φ q.1 y q.2.2) q.2.1)
        (fun _ : ℝ × ℝ × ℝ ↦ ContinuousLinearMap.id ℝ ℝ) S := fun q _ ↦ by
      dsimp only [regulatorProblem]
      have hd2 : HasDerivAt (fun y : ℝ ↦ y + q.2.2) 1 q.2.1 := by
        simpa using (hasDerivAt_id q.2.1).add_const q.2.2
      rw [hd2.hasFDerivAt.fderiv]; ext; simp
    exact continuousOn_const.congr heq
  · refine ⟨Bx + 2, fun q hq ↦ ⟨?_, ?_⟩⟩
    · dsimp only [regulatorProblem]
      have hd1 : HasDerivAt (fun y : ℝ ↦ ((y - g q.1) ^ 2 + q.2.2 ^ 2) / 2)
          (q.2.1 - g q.1) q.2.1 :=
        (((((hasDerivAt_id q.2.1).sub_const (g q.1)).pow 2).add_const
          (q.2.2 ^ 2)).div_const 2).congr_deriv (by simp)
      have heq_f : fderiv ℝ (fun y ↦ ((y - g q.1) ^ 2 + q.2.2 ^ 2) / 2) q.2.1 =
          (q.2.1 - g q.1) • ContinuousLinearMap.id ℝ ℝ := by
        rw [hd1.hasFDerivAt.fderiv]; ext; simp
      rw [heq_f, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
      have h1 : |q.2.1 - g q.1| ≤ Bx + 1 :=
        (abs_sub _ _).trans (add_le_add (hqx q hq) (hg_bdd q.1))
      linarith
    · dsimp only [regulatorProblem]
      have hd2 : HasDerivAt (fun y : ℝ ↦ y + q.2.2) 1 q.2.1 := by
        simpa using (hasDerivAt_id q.2.1).add_const q.2.2
      have heq_φ : fderiv ℝ (fun y ↦ y + q.2.2) q.2.1 = ContinuousLinearMap.id ℝ ℝ := by
        rw [hd2.hasFDerivAt.fderiv]; ext; simp
      rw [heq_φ, ContinuousLinearMap.norm_id]
      have hx0 : 0 ≤ Bx := by dsimp [Bx]; linarith [le_max_right Cx 0]
      linarith

/-- Optimal trajectory `x_*(t) = 1 - e^{λ₁ t}` for `BeispielRegler1` (`3-4-Arrow.tex:80`). -/
noncomputable def reg1State (t : ℝ) : ℝ := 1 - Real.exp (regLam1 * t)

/-- Optimal control `u_*(t) = (1 - λ₁) e^{λ₁ t} - 1` for `BeispielRegler1` (`3-4-Arrow.tex:80`). -/
noncomputable def reg1Ctrl (t : ℝ) : ℝ := (1 - regLam1) * Real.exp (regLam1 * t) - 1

/-- Adjoint `p(t) = (1 - λ₁) e^{(λ₁ - 1) t} - e^{-t}` for `BeispielRegler1` (`3-4-Arrow.tex:80`). -/
noncomputable def reg1Adjoint (t : ℝ) : ℝ :=
  (1 - regLam1) * Real.exp ((regLam1 - 1) * t) - Real.exp (-t)

/-- **Optimality in `BeispielRegler1`** (`3-4-Arrow.tex:47-85`): `(reg1State, reg1Ctrl)` violates
`IsLimRegular`, satisfies `IsLipRegularWith` for every `γ > 0`, satisfies the adjoint ODE,
transversality, and Pontryagin maximization with `reg1Adjoint`, and is both a strong local minimum
and globally optimal over all admissible processes. -/
theorem regulator1_optimal :
    ¬ regulator1Problem.IsLimRegular reg1State reg1Ctrl ∧
    (∀ γ > 0, regulator1Problem.IsLipRegularWith reg1State γ) ∧
    (∀ x u, regulator1Problem.IsAdmissible x u →
      ∃ v : ℝ, regulator1Problem.HasObjective x u v ∧
        regulator1Problem.objective reg1State reg1Ctrl ≤ v) ∧
    regulator1Problem.IsStrongLocalMin reg1State reg1Ctrl := by
  have hp := regLam1_props
  have hx_bdd_pt : ∀ t ≥ 0, |reg1State t| ≤ 2 := fun t ht ↦ by
    have hexp_le : Real.exp (regLam1 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.1.le ht)
    rw [abs_le]; dsimp [reg1State]; constructor <;> linarith [Real.exp_pos (regLam1 * t)]
  have hx_bdd : ∃ Cx : ℝ, ∀ t ≥ 0, |reg1State t| ≤ Cx := ⟨2, hx_bdd_pt⟩
  have hx_hd : ∀ t : ℝ, HasDerivAt reg1State (reg1State t + reg1Ctrl t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ regLam1 * s) regLam1 t := by
      simpa using (hasDerivAt_id t).const_mul regLam1
    exact (((Real.hasDerivAt_exp _).comp t h1).const_sub 1).congr_deriv (by
      dsimp [reg1State, reg1Ctrl]; ring)
  have hu_pc : IsPiecewiseContinuousHalfLine reg1Ctrl := by
    refine isPiecewiseContinuousHalfLine_of_continuousOn
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub continuous_const).continuousOn)
      ⟨|1 - regLam1| + 1, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (regLam1 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.1.le ht)
    rw [Real.norm_eq_abs]
    calc |(1 - regLam1) * Real.exp (regLam1 * t) - 1|
        ≤ |(1 - regLam1) * Real.exp (regLam1 * t)| + |1| := abs_sub _ _
      _ = |1 - regLam1| * Real.exp (regLam1 * t) + 1 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_one]
      _ ≤ |1 - regLam1| * 1 + 1 := by gcongr
      _ = |1 - regLam1| + 1 := by ring
  have hadm : regulator1Problem.IsAdmissible reg1State reg1Ctrl := by
    refine (regulator1Problem.isAdmissible_iff _ _).mpr ⟨?_, hu_pc, fun _ _ ↦ mem_univ _, ?_, ?_⟩
    · refine isPiecewiseC1HalfLine_of_C1_bdd hx_hd ?_
        ⟨2, fun t ht ↦ by simpa [Real.norm_eq_abs] using hx_bdd_pt t ht⟩
      refine (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).add ?_
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub continuous_const
    · simp [reg1State, regulator1Problem, regulatorProblem]
    · exact fun T _ ↦ ⟨∅, by simp, fun t _ ↦ hx_hd t⟩
  have hreg : ∀ γ > 0, regulator1Problem.IsLipRegularWith reg1State γ := fun γ hγ ↦
    regulator_isLipRegularWith_of_bdd continuous_const (fun _ ↦ by norm_num) hx_bdd hγ
  have hp_hd : ∀ t : ℝ, HasDerivAt reg1Adjoint
      (-gradient (fun y ↦ infiniteHorizonPontryagin regulator1Problem t y (reg1Ctrl t)
        (reg1Adjoint t)) (reg1State t)) t := fun t ↦ by
    have hgrad : gradient (fun y ↦ infiniteHorizonPontryagin regulator1Problem t y (reg1Ctrl t)
        (reg1Adjoint t)) (reg1State t) =
        reg1Adjoint t - Real.exp (-t) * (reg1State t - 1) := by
      refine deriv_eq_gradient_ih ?_
      have h1 : HasDerivAt (fun y : ℝ ↦ reg1Adjoint t * (y + reg1Ctrl t)) (reg1Adjoint t)
          (reg1State t) := by
        simpa using ((hasDerivAt_id (reg1State t)).add_const (reg1Ctrl t)).const_mul (reg1Adjoint t)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-1 * t) * (((y - 1) ^ 2 + reg1Ctrl t ^ 2) / 2))
          (Real.exp (-t) * (reg1State t - 1)) (reg1State t) := by
        have hsq := ((((hasDerivAt_id (reg1State t)).sub_const 1).pow 2).add_const
          (reg1Ctrl t ^ 2)).div_const 2
        exact (hsq.const_mul (Real.exp (-1 * t))).congr_deriv (by simp)
      convert h1.sub h2 using 1
      ext y; simp [infiniteHorizonPontryagin_apply, regulator1Problem, regulatorProblem,
        RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hgrad]
    have h1 : HasDerivAt (fun s : ℝ ↦ (regLam1 - 1) * s) (regLam1 - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (regLam1 - 1)
    have hdp := (((Real.hasDerivAt_exp _).comp t h1).const_mul (1 - regLam1)).sub
      ((Real.hasDerivAt_exp _).comp t (hasDerivAt_neg t))
    refine hdp.congr_deriv (Eq.symm ?_)
    dsimp [reg1Adjoint, reg1State]
    have hneg_exp : Real.exp ((regLam1 - 1) * t) = Real.exp (-t) * Real.exp (regLam1 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc -(reg1Adjoint t - Real.exp (-t) * (1 - Real.exp (regLam1 * t) - 1))
        = -(1 - regLam1) * Real.exp ((regLam1 - 1) * t) + Real.exp (-t) -
            Real.exp (-t) * Real.exp (regLam1 * t) := by
          dsimp [reg1Adjoint]; ring
      _ = (-(1 - regLam1) - 1) * Real.exp ((regLam1 - 1) * t) + Real.exp (-t) := by
          rw [← hneg_exp]; ring
      _ = (regLam1 - 2) * Real.exp ((regLam1 - 1) * t) + Real.exp (-t) := by ring
      _ = (1 - regLam1) * (Real.exp ((regLam1 - 1) * t) * (regLam1 - 1)) -
            Real.exp (-t) * -1 := by
          rw [← hp.2.2.2]; ring
  have hp_bdd : ∃ Cp : ℝ, ∀ t ≥ 0, ‖reg1Adjoint t‖ ≤ Cp := by
    refine ⟨|1 - regLam1| + 1, fun t ht ↦ ?_⟩
    have h1 : Real.exp ((regLam1 - 1) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.2.1.le ht)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs]
    calc |(1 - regLam1) * Real.exp ((regLam1 - 1) * t) - Real.exp (-t)|
        ≤ |(1 - regLam1) * Real.exp ((regLam1 - 1) * t)| + |Real.exp (-t)| := abs_sub _ _
      _ = |1 - regLam1| * Real.exp ((regLam1 - 1) * t) + Real.exp (-t) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ |1 - regLam1| * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
      _ = |1 - regLam1| + 1 := by ring
  have hp_deriv1 : ∀ t : ℝ, HasDerivAt reg1Adjoint
      ((1 - regLam1) * (regLam1 - 1) * Real.exp ((regLam1 - 1) * t) + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (regLam1 - 1) * s) (regLam1 - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (regLam1 - 1)
    refine ((((Real.hasDerivAt_exp _).comp t h1).const_mul (1 - regLam1)).sub
      ((Real.hasDerivAt_exp _).comp t (hasDerivAt_neg t))).congr_deriv ?_
    ring
  have hp_pc1 : IsPiecewiseC1HalfLine reg1Adjoint := by
    refine isPiecewiseC1HalfLine_of_C1_bdd hp_deriv1 ?_ hp_bdd
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add (Real.continuous_exp.comp continuous_neg)
  have hp_lim : Tendsto reg1Adjoint atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp ((regLam1 - 1) * t)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop hp.2.1
    have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hz : ((1 - regLam1) * 0 - 0 : ℝ) = 0 := by ring
    change Tendsto
      (fun t : ℝ ↦ (1 - regLam1) * Real.exp ((regLam1 - 1) * t) - Real.exp (-t)) atTop (𝓝 0)
    rw [← hz]
    exact (ht1.const_mul (1 - regLam1)).sub ht2
  have hmax : ∀ t : ℝ, ∀ v : ℝ,
      infiniteHorizonPontryagin regulator1Problem t (reg1State t) v (reg1Adjoint t) ≤
        infiniteHorizonPontryagin regulator1Problem t (reg1State t)
          (reg1Ctrl t) (reg1Adjoint t) := by
    intro t v
    have hpe : reg1Adjoint t * Real.exp t = reg1Ctrl t := by
      have h1 : Real.exp ((regLam1 - 1) * t) * Real.exp t = Real.exp (regLam1 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp [reg1Adjoint, reg1Ctrl]
      calc ((1 - regLam1) * Real.exp ((regLam1 - 1) * t) - Real.exp (-t)) * Real.exp t
          = (1 - regLam1) * (Real.exp ((regLam1 - 1) * t) * Real.exp t) -
              Real.exp (-t) * Real.exp t := by ring
        _ = (1 - regLam1) * Real.exp (regLam1 * t) - 1 := by rw [h1, h2]
    rw [← hpe]
    exact (regulator_hamiltonian_eq (fun _ ↦ 1) t (reg1State t) (reg1Adjoint t)).2.1 v
  have hϱ1 : (0 : ℝ) < regulator1Problem.ϱ := by simp [regulator1Problem, regulatorProblem]
  refine ⟨regulator_not_isLimRegular _ _, hreg, fun x u hadm_x ↦ ?_, ?_⟩
  · obtain ⟨hx_pc1, _, _, _, _⟩ := (regulator1Problem.isAdmissible_iff _ _).mp hadm_x
    obtain ⟨Cx, hCx⟩ := hx_pc1.1
    let R : ℝ := max Cx 0 + 3
    have hR : 0 < R := by positivity
    have htube : ∀ t ≥ 0, ‖x t - reg1State t‖ < R := fun t ht ↦ by
      have h1 : ‖x t‖ ≤ max Cx 0 := (hCx t ht).trans (le_max_left _ _)
      have h2 : |reg1State t| ≤ 2 := hx_bdd_pt t ht
      calc ‖x t - reg1State t‖ ≤ ‖x t‖ + ‖reg1State t‖ := norm_sub_le _ _
        _ ≤ max Cx 0 + 2 := add_le_add h1 (by simpa [Real.norm_eq_abs] using h2)
        _ < R := by dsimp [R]; linarith
    exact (infinite_horizon_arrow_sufficient hϱ1 hadm (hreg R hR) hp_pc1 hp_lim
      (fun t _ z _ ↦ (regulator_hamiltonian_eq (fun _ ↦ 1) t z (reg1Adjoint t)).1)
      (ae_of_all _ fun t ↦ hasDerivWithinAt_Ici_of_hasDerivAt (hp_hd t))
      (ae_of_all _ fun t v _ ↦ hmax t v)
      (fun t _ ↦ (regulator_hamiltonian_concaveOn (fun _ ↦ 1) t (reg1Adjoint t)).1.subset
        (subset_univ _) (convex_ball _ _))).1 x u hadm_x htube
  · exact (infinite_horizon_arrow_sufficient hϱ1 hadm (hreg 1 zero_lt_one) hp_pc1 hp_lim
      (fun t _ z _ ↦ (regulator_hamiltonian_eq (fun _ ↦ 1) t z (reg1Adjoint t)).1)
      (ae_of_all _ fun t ↦ hasDerivWithinAt_Ici_of_hasDerivAt (hp_hd t))
      (ae_of_all _ fun t v _ ↦ hmax t v)
      (fun t _ ↦ (regulator_hamiltonian_concaveOn (fun _ ↦ 1) t (reg1Adjoint t)).1.subset
        (subset_univ _) (convex_ball _ _))).2

/-- Optimal trajectory `x_*(t)` for `BeispielRegler2` (`3-4-Arrow.tex:114`). -/
noncomputable def reg2State (t : ℝ) : ℝ :=
  -(2 / 5 : ℝ) * Real.exp (regLam1 * t) + 1 / 5 * Real.sin t + 2 / 5 * Real.cos t

/-- Optimal control `u_*(t)` for `BeispielRegler2` (`3-4-Arrow.tex:115`). -/
noncomputable def reg2Ctrl (t : ℝ) : ℝ :=
  2 / 5 * (1 - regLam1) * Real.exp (regLam1 * t) - 3 / 5 * Real.sin t - 1 / 5 * Real.cos t

/-- Adjoint `p(t)` for `BeispielRegler2` (`3-4-Arrow.tex:117`). -/
noncomputable def reg2Adjoint (t : ℝ) : ℝ :=
  2 / 5 * (1 - regLam1) * Real.exp ((regLam1 - 1) * t) -
    (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t)

/-- **Optimality in `BeispielRegler2`** (`3-4-Arrow.tex:87-124`): `(reg2State, reg2Ctrl)` violates
`IsLimRegular`, satisfies `IsLipRegularWith` for every `γ > 0`, satisfies the Pontryagin and
transversality conditions with `reg2Adjoint`, and is globally and locally optimal. -/
theorem regulator2_optimal :
    ¬ regulator2Problem.IsLimRegular reg2State reg2Ctrl ∧
    (∀ γ > 0, regulator2Problem.IsLipRegularWith reg2State γ) ∧
    (∀ x u, regulator2Problem.IsAdmissible x u →
      ∃ v : ℝ, regulator2Problem.HasObjective x u v ∧
        regulator2Problem.objective reg2State reg2Ctrl ≤ v) ∧
    regulator2Problem.IsStrongLocalMin reg2State reg2Ctrl := by
  have hp := regLam1_props
  have hx_bdd_pt : ∀ t ≥ 0, |reg2State t| ≤ 1 := fun t ht ↦ by
    have hexp_le : Real.exp (regLam1 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.1.le ht)
    dsimp [reg2State]
    have h1 : |-(2 / 5 : ℝ) * Real.exp (regLam1 * t) + 1 / 5 * Real.sin t + 2 / 5 * Real.cos t| ≤
        (2 / 5 : ℝ) * Real.exp (regLam1 * t) + 1 / 5 * |Real.sin t| + 2 / 5 * |Real.cos t| := by
      have ha1 := abs_add_le (-(2 / 5 : ℝ) * Real.exp (regLam1 * t) + 1 / 5 * Real.sin t)
        (2 / 5 * Real.cos t)
      have ha2 := abs_add_le (-(2 / 5 : ℝ) * Real.exp (regLam1 * t)) (1 / 5 * Real.sin t)
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_pos (Real.exp_pos _)] at ha1 ha2
      linarith
    linarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t]
  have hx_bdd : ∃ Cx : ℝ, ∀ t ≥ 0, |reg2State t| ≤ Cx := ⟨1, hx_bdd_pt⟩
  have hx_hd : ∀ t : ℝ, HasDerivAt reg2State (reg2State t + reg2Ctrl t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ regLam1 * s) regLam1 t := by
      simpa using (hasDerivAt_id t).const_mul regLam1
    have h2 := ((((Real.hasDerivAt_exp _).comp t h1).const_mul (-(2 / 5 : ℝ))).add
      ((Real.hasDerivAt_sin t).const_mul (1 / 5 : ℝ))).add
      ((Real.hasDerivAt_cos t).const_mul (2 / 5 : ℝ))
    exact h2.congr_deriv (by dsimp [reg2State, reg2Ctrl]; ring)
  have hu_pc : IsPiecewiseContinuousHalfLine reg2Ctrl := by
    refine isPiecewiseContinuousHalfLine_of_continuousOn
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub
        (continuous_const.mul Real.continuous_sin)).sub
        (continuous_const.mul Real.continuous_cos)).continuousOn)
      ⟨2 / 5 * |1 - regLam1| + 4 / 5, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (regLam1 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.1.le ht)
    rw [Real.norm_eq_abs]
    dsimp [reg2Ctrl]
    have ha1 := abs_sub (2 / 5 * (1 - regLam1) * Real.exp (regLam1 * t) - 3 / 5 * Real.sin t)
      (1 / 5 * Real.cos t)
    have ha2 := abs_sub (2 / 5 * (1 - regLam1) * Real.exp (regLam1 * t)) (3 / 5 * Real.sin t)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_pos (Real.exp_pos _)] at ha1 ha2
    have hm : (2 / 5 : ℝ) * |1 - regLam1| * Real.exp (regLam1 * t) ≤ 2 / 5 * |1 - regLam1| := by
      nlinarith [abs_nonneg (1 - regLam1)]
    linarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t]
  have hadm : regulator2Problem.IsAdmissible reg2State reg2Ctrl := by
    refine (regulator2Problem.isAdmissible_iff _ _).mpr ⟨?_, hu_pc, fun _ _ ↦ mem_univ _, ?_, ?_⟩
    · refine isPiecewiseC1HalfLine_of_C1_bdd hx_hd ?_
        ⟨1, fun t ht ↦ by simpa [Real.norm_eq_abs] using hx_bdd_pt t ht⟩
      refine ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).add
          (continuous_const.mul Real.continuous_sin)).add
            (continuous_const.mul Real.continuous_cos)).add ?_)
      exact (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).sub
          (continuous_const.mul Real.continuous_sin)).sub
            (continuous_const.mul Real.continuous_cos))
    · simp [reg2State, regulator2Problem, regulatorProblem]
    · exact fun T _ ↦ ⟨∅, by simp, fun t _ ↦ hx_hd t⟩
  have hreg : ∀ γ > 0, regulator2Problem.IsLipRegularWith reg2State γ := fun γ hγ ↦
    regulator_isLipRegularWith_of_bdd Real.continuous_cos Real.abs_cos_le_one hx_bdd hγ
  have hp_hd : ∀ t : ℝ, HasDerivAt reg2Adjoint
      (-gradient (fun y ↦ infiniteHorizonPontryagin regulator2Problem t y (reg2Ctrl t)
        (reg2Adjoint t)) (reg2State t)) t := fun t ↦ by
    have hgrad : gradient (fun y ↦ infiniteHorizonPontryagin regulator2Problem t y (reg2Ctrl t)
        (reg2Adjoint t)) (reg2State t) =
        reg2Adjoint t - Real.exp (-t) * (reg2State t - Real.cos t) := by
      refine deriv_eq_gradient_ih ?_
      have h1 : HasDerivAt (fun y : ℝ ↦ reg2Adjoint t * (y + reg2Ctrl t)) (reg2Adjoint t)
          (reg2State t) := by
        simpa using ((hasDerivAt_id (reg2State t)).add_const (reg2Ctrl t)).const_mul (reg2Adjoint t)
      have h2 : HasDerivAt
          (fun y : ℝ ↦ Real.exp (-1 * t) * (((y - Real.cos t) ^ 2 + reg2Ctrl t ^ 2) / 2))
          (Real.exp (-t) * (reg2State t - Real.cos t)) (reg2State t) := by
        have hsq := ((((hasDerivAt_id (reg2State t)).sub_const (Real.cos t)).pow 2).add_const
          (reg2Ctrl t ^ 2)).div_const 2
        exact (hsq.const_mul (Real.exp (-1 * t))).congr_deriv (by simp)
      convert h1.sub h2 using 1
      ext y; simp [infiniteHorizonPontryagin_apply, regulator2Problem, regulatorProblem,
        RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hgrad]
    have h1 : HasDerivAt (fun s : ℝ ↦ (regLam1 - 1) * s) (regLam1 - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (regLam1 - 1)
    have htrig : HasDerivAt (fun s : ℝ ↦ (3 / 5 * Real.sin s + 1 / 5 * Real.cos s) * Real.exp (-s))
        ((3 / 5 * Real.cos t - 1 / 5 * Real.sin t) * Real.exp (-t) -
          (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t)) t := by
      have hdt := ((Real.hasDerivAt_sin t).const_mul (3 / 5 : ℝ)).add
        ((Real.hasDerivAt_cos t).const_mul (1 / 5 : ℝ))
      refine (hdt.mul ((Real.hasDerivAt_exp _).comp t (hasDerivAt_neg t))).congr_deriv ?_
      simp only [Pi.add_apply, Function.comp_apply]
      ring
    have hdp := (((Real.hasDerivAt_exp _).comp t h1).const_mul (2 / 5 * (1 - regLam1))).sub htrig
    refine hdp.congr_deriv (Eq.symm ?_)
    dsimp [reg2Adjoint, reg2State]
    have hneg_exp : Real.exp ((regLam1 - 1) * t) = Real.exp (-t) * Real.exp (regLam1 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc -(reg2Adjoint t - Real.exp (-t) *
            (-(2 / 5 : ℝ) * Real.exp (regLam1 * t) + 1 / 5 * Real.sin t + 2 / 5 * Real.cos t -
              Real.cos t))
        = -(2 / 5 * (1 - regLam1)) * Real.exp ((regLam1 - 1) * t) -
            (2 / 5 : ℝ) * (Real.exp (-t) * Real.exp (regLam1 * t)) +
            (4 / 5 * Real.sin t - 2 / 5 * Real.cos t) * Real.exp (-t) := by
          dsimp [reg2Adjoint]; ring
      _ = (2 / 5 * (regLam1 - 2)) * Real.exp ((regLam1 - 1) * t) +
            (4 / 5 * Real.sin t - 2 / 5 * Real.cos t) * Real.exp (-t) := by
          rw [← hneg_exp]; ring
      _ = 2 / 5 * (1 - regLam1) * (Real.exp ((regLam1 - 1) * t) * (regLam1 - 1)) -
            ((3 / 5 * Real.cos t - 1 / 5 * Real.sin t) * Real.exp (-t) -
              (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t)) := by
          rw [← hp.2.2.2]; ring
  have hp_bdd : ∃ Cp : ℝ, ∀ t ≥ 0, ‖reg2Adjoint t‖ ≤ Cp := by
    refine ⟨2 / 5 * |1 - regLam1| + 4 / 5, fun t ht ↦ ?_⟩
    have h1 : Real.exp ((regLam1 - 1) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp.2.1.le ht)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs]
    dsimp [reg2Adjoint]
    have ha := abs_sub (2 / 5 * (1 - regLam1) * Real.exp ((regLam1 - 1) * t))
      ((3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t))
    have hb := abs_add_le (3 / 5 * Real.sin t) (1 / 5 * Real.cos t)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_pos (Real.exp_pos _)] at ha hb
    have hm1 :
        (2 / 5 : ℝ) * |1 - regLam1| * Real.exp ((regLam1 - 1) * t) ≤ 2 / 5 * |1 - regLam1| := by
      nlinarith [abs_nonneg (1 - regLam1)]
    have hm2 : (3 / 5 * |Real.sin t| + 1 / 5 * |Real.cos t|) * Real.exp (-t) ≤ 4 / 5 := by
      nlinarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t, Real.exp_pos (-t)]
    have hm3 : |3 / 5 * Real.sin t + 1 / 5 * Real.cos t| * Real.exp (-t) ≤
        (3 / 5 * |Real.sin t| + 1 / 5 * |Real.cos t|) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    linarith
  have hp_deriv2 : ∀ t : ℝ, HasDerivAt reg2Adjoint
      (2 / 5 * (1 - regLam1) * (regLam1 - 1) * Real.exp ((regLam1 - 1) * t) -
        ((3 / 5 * Real.cos t - 1 / 5 * Real.sin t) * Real.exp (-t) -
          (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (regLam1 - 1) * s) (regLam1 - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (regLam1 - 1)
    have hdt := ((Real.hasDerivAt_sin t).const_mul (3 / 5 : ℝ)).add
      ((Real.hasDerivAt_cos t).const_mul (1 / 5 : ℝ))
    refine ((((Real.hasDerivAt_exp _).comp t h1).const_mul (2 / 5 * (1 - regLam1))).sub
      (hdt.mul ((Real.hasDerivAt_exp _).comp t (hasDerivAt_neg t)))).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  have hp_pc1 : IsPiecewiseC1HalfLine reg2Adjoint := by
    refine isPiecewiseC1HalfLine_of_C1_bdd hp_deriv2 ?_ hp_bdd
    refine (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).sub ?_
    exact (((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin)).mul
        (Real.continuous_exp.comp continuous_neg)).sub
      (((continuous_const.mul Real.continuous_sin).add
        (continuous_const.mul Real.continuous_cos)).mul
          (Real.continuous_exp.comp continuous_neg))
  have hp_lim : Tendsto reg2Adjoint atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp ((regLam1 - 1) * t)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop hp.2.1
    have ht2 : Tendsto (fun t : ℝ ↦ (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun t ↦ ?_)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (4 / 5)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      have hbd := abs_add_le (3 / 5 * Real.sin t) (1 / 5 * Real.cos t)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at hbd
      nlinarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t, Real.exp_pos (-t)]
    have hz : (2 / 5 * (1 - regLam1) * 0 - 0 : ℝ) = 0 := by ring
    change Tendsto
      (fun t : ℝ ↦ 2 / 5 * (1 - regLam1) * Real.exp ((regLam1 - 1) * t) -
        (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t))
      atTop (𝓝 0)
    rw [← hz]
    exact (ht1.const_mul (2 / 5 * (1 - regLam1))).sub ht2
  have hmax : ∀ t : ℝ, ∀ v : ℝ,
      infiniteHorizonPontryagin regulator2Problem t (reg2State t) v (reg2Adjoint t) ≤
        infiniteHorizonPontryagin regulator2Problem t (reg2State t)
          (reg2Ctrl t) (reg2Adjoint t) := by
    intro t v
    have hpe : reg2Adjoint t * Real.exp t = reg2Ctrl t := by
      have h1 : Real.exp ((regLam1 - 1) * t) * Real.exp t = Real.exp (regLam1 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp [reg2Adjoint, reg2Ctrl]
      calc (2 / 5 * (1 - regLam1) * Real.exp ((regLam1 - 1) * t) -
            (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * Real.exp (-t)) * Real.exp t
          = 2 / 5 * (1 - regLam1) * (Real.exp ((regLam1 - 1) * t) * Real.exp t) -
              (3 / 5 * Real.sin t + 1 / 5 * Real.cos t) * (Real.exp (-t) * Real.exp t) := by ring
        _ = 2 / 5 * (1 - regLam1) * Real.exp (regLam1 * t) -
              3 / 5 * Real.sin t - 1 / 5 * Real.cos t := by rw [h1, h2]; ring
    rw [← hpe]
    exact (regulator_hamiltonian_eq Real.cos t (reg2State t) (reg2Adjoint t)).2.1 v
  have hϱ2 : (0 : ℝ) < regulator2Problem.ϱ := by simp [regulator2Problem, regulatorProblem]
  refine ⟨regulator_not_isLimRegular _ _, hreg, fun x u hadm_x ↦ ?_, ?_⟩
  · obtain ⟨hx_pc1, _, _, _, _⟩ := (regulator2Problem.isAdmissible_iff _ _).mp hadm_x
    obtain ⟨Cx, hCx⟩ := hx_pc1.1
    let R : ℝ := max Cx 0 + 2
    have hR : 0 < R := by positivity
    have htube : ∀ t ≥ 0, ‖x t - reg2State t‖ < R := fun t ht ↦ by
      have h1 : ‖x t‖ ≤ max Cx 0 := (hCx t ht).trans (le_max_left _ _)
      have h2 : |reg2State t| ≤ 1 := hx_bdd_pt t ht
      calc ‖x t - reg2State t‖ ≤ ‖x t‖ + ‖reg2State t‖ := norm_sub_le _ _
        _ ≤ max Cx 0 + 1 := add_le_add h1 (by simpa [Real.norm_eq_abs] using h2)
        _ < R := by dsimp [R]; linarith
    exact (infinite_horizon_arrow_sufficient hϱ2 hadm (hreg R hR) hp_pc1 hp_lim
      (fun t _ z _ ↦ (regulator_hamiltonian_eq Real.cos t z (reg2Adjoint t)).1)
      (ae_of_all _ fun t ↦ hasDerivWithinAt_Ici_of_hasDerivAt (hp_hd t))
      (ae_of_all _ fun t v _ ↦ hmax t v)
      (fun t _ ↦ (regulator_hamiltonian_concaveOn Real.cos t (reg2Adjoint t)).1.subset
        (subset_univ _) (convex_ball _ _))).1 x u hadm_x htube
  · exact (infinite_horizon_arrow_sufficient hϱ2 hadm (hreg 1 zero_lt_one) hp_pc1 hp_lim
      (fun t _ z _ ↦ (regulator_hamiltonian_eq Real.cos t z (reg2Adjoint t)).1)
      (ae_of_all _ fun t ↦ hasDerivWithinAt_Ici_of_hasDerivAt (hp_hd t))
      (ae_of_all _ fun t v _ ↦ hmax t v)
      (fun t _ ↦ (regulator_hamiltonian_concaveOn Real.cos t (reg2Adjoint t)).1.subset
        (subset_univ _) (convex_ball _ _))).2

/-- Non-convergence of `x_*(t)` and `u_*(t)` as `t → ∞` in `BeispielRegler2`
(`3-4-Arrow.tex:120`). -/
theorem regulator2_diverges_atTop :
    (¬ ∃ L : ℝ, Tendsto reg2State atTop (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto reg2Ctrl atTop (𝓝 L)) := by
  have hp := regLam1_props
  let a : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) * Real.pi
  let b : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi
  have ha_top : Tendsto a atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const Real.pi_pos
  have hb_top : Tendsto b atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (regLam1 * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hp.1
  have hsin_a : ∀ k : ℕ, Real.sin (a k) = 0 := fun k ↦ by
    dsimp [a]
    rw [mul_assoc, Real.sin_two_mul, Real.sin_nat_mul_pi, mul_zero, zero_mul]
  have hcos_a : ∀ k : ℕ, Real.cos (a k) = 1 := fun k ↦ by
    dsimp [a]
    rw [mul_assoc, Real.cos_two_mul]
    have hsq := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi)
    rw [Real.sin_nat_mul_pi, zero_pow two_ne_zero, zero_add] at hsq
    linarith
  have hsin_b : ∀ k : ℕ, Real.sin (b k) = 0 := fun k ↦ by
    have hba : b k = a k + Real.pi := by dsimp [a, b]; ring
    rw [hba, Real.sin_add_pi, hsin_a k, neg_zero]
  have hcos_b : ∀ k : ℕ, Real.cos (b k) = -1 := fun k ↦ by
    have hba : b k = a k + Real.pi := by dsimp [a, b]; ring
    rw [hba, Real.cos_add_pi, hcos_a k]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL⟩
    have ha : Tendsto (fun k : ℕ ↦ reg2State (a k)) atTop (𝓝 (2 / 5)) := by
      have heq : (fun k : ℕ ↦ reg2State (a k)) =
          fun k ↦ -(2 / 5 : ℝ) * Real.exp (regLam1 * a k) + 2 / 5 := by
        ext k; simp [reg2State, hsin_a k, hcos_a k]
      rw [heq]
      simpa using ((hexp0.comp ha_top).const_mul (-(2 / 5 : ℝ))).add_const (2 / 5 : ℝ)
    have hb : Tendsto (fun k : ℕ ↦ reg2State (b k)) atTop (𝓝 (-(2 / 5))) := by
      have heq : (fun k : ℕ ↦ reg2State (b k)) =
          fun k ↦ -(2 / 5 : ℝ) * Real.exp (regLam1 * b k) - 2 / 5 := by
        ext k; simp [reg2State, hsin_b k, hcos_b k]; ring
      rw [heq]
      simpa [sub_eq_add_neg] using
        ((hexp0.comp hb_top).const_mul (-(2 / 5 : ℝ))).sub_const (2 / 5 : ℝ)
    have h1 := tendsto_nhds_unique (hL.comp ha_top) ha
    have h2 := tendsto_nhds_unique (hL.comp hb_top) hb
    linarith
  · rintro ⟨L, hL⟩
    have ha : Tendsto (fun k : ℕ ↦ reg2Ctrl (a k)) atTop (𝓝 (-(1 / 5))) := by
      have heq : (fun k : ℕ ↦ reg2Ctrl (a k)) =
          fun k ↦ 2 / 5 * (1 - regLam1) * Real.exp (regLam1 * a k) - 1 / 5 := by
        ext k; simp [reg2Ctrl, hsin_a k, hcos_a k]
      rw [heq]
      simpa [sub_eq_add_neg] using
        ((hexp0.comp ha_top).const_mul (2 / 5 * (1 - regLam1))).sub_const (1 / 5 : ℝ)
    have hb : Tendsto (fun k : ℕ ↦ reg2Ctrl (b k)) atTop (𝓝 (1 / 5)) := by
      have heq : (fun k : ℕ ↦ reg2Ctrl (b k)) =
          fun k ↦ 2 / 5 * (1 - regLam1) * Real.exp (regLam1 * b k) + 1 / 5 := by
        ext k; simp [reg2Ctrl, hsin_b k, hcos_b k]
      rw [heq]
      simpa using ((hexp0.comp hb_top).const_mul (2 / 5 * (1 - regLam1))).add_const (1 / 5 : ℝ)
    have h1 := tendsto_nhds_unique (hL.comp ha_top) ha
    have h2 := tendsto_nhds_unique (hL.comp hb_top) hb
    linarith

end Regulators

section InfiniteHorizonPMPValidation

/-- Unconditional non-degenerate joint-hypothesis witness for `infinite_horizon_pmp_uniform_L1`
(and hence `infinite_horizon_pmp_of_needle` and `IsLimRegular`) on `x₀ = 1`, `U = [0, 1]`, `ϱ = 1`,
`f(t, x, u) = (x - 1)² + u`, `φ(t, x, u) = e^{-t}(x - 1 + u)`, `(x_*, u_*) = (1, 0)`,
`L_tube(t) = e^{-t}`. -/
theorem infiniteHorizonPMP_nonvacuity :
    let P : InfiniteHorizonControlProblem ℝ ℝ :=
      ⟨1, Icc 0 1, 1, (fun _ x u ↦ (x - 1) ^ 2 + u),
        (fun t x u ↦ Real.exp (-t) * (x - 1 + u))⟩
    let xStar : ℝ → ℝ := fun _ ↦ 1
    let uStar : ℝ → ℝ := fun _ ↦ 0
    let L_tube : ℝ → ℝ := fun t ↦ Real.exp (-t)
    0 < P.ϱ ∧
    P.IsStrongLocalMin xStar uStar ∧
    P.IsLipRegularWith xStar 1 ∧
    P.IsLimRegular xStar uStar ∧
    IntegrableOn L_tube (Ici 0) ∧
    (∀ t ≥ 0, ∀ x' : ℝ, ‖x' - xStar t‖ < 1 →
      ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) x'‖ ≤ L_tube t) ∧
    ∃ p : ℝ → ℝ,
      IsPiecewiseC1HalfLine p ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ t ≥ 0, derivWithin p (Ici t) t =
        -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) ∧
      (∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧ ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
        HasDerivAt p
          (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)),
        (∀ v ∈ P.U, infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
          infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t)) ∧
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t) =
          infiniteHorizonHamiltonian P t (xStar t) (p t)) := by
  let P : InfiniteHorizonControlProblem ℝ ℝ :=
    ⟨1, Icc 0 1, 1, (fun _ x u ↦ (x - 1) ^ 2 + u),
      (fun t x u ↦ Real.exp (-t) * (x - 1 + u))⟩
  let xStar : ℝ → ℝ := fun _ ↦ 1
  let uStar : ℝ → ℝ := fun _ ↦ 0
  let L_tube : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hϱ : 0 < P.ϱ := zero_lt_one
  have hadm : P.IsAdmissible xStar uStar := (P.isAdmissible_iff _ _).mpr
    ⟨⟨⟨1, fun _ _ ↦ by simp [xStar]⟩,
      fun _ _ ↦ TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const⟩,
     ⟨⟨0, fun _ _ ↦ by simp [uStar]⟩,
      isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const⟩,
     fun _ _ ↦ left_mem_Icc.mpr zero_le_one, rfl, fun _ _ ↦ ⟨∅, by simp, fun t _ ↦ by
       simpa [P, xStar, uStar] using hasDerivAt_const t (1 : ℝ)⟩⟩
  have hobj_star : P.HasObjective xStar uStar 0 := by
    rw [P.hasObjective_iff]
    simp [P, xStar, uStar]
  have hmin : P.IsStrongLocalMin xStar uStar := by
    refine (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, ⟨0, hobj_star⟩, 1, zero_lt_one, ?_⟩
    intro x u hadm_xu hx_bd
    obtain ⟨hx_pc1, hu_pc, hu_mem, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm_xu
    let g : ℝ → ℝ := fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)
    have hg_loc : IsLocallyPiecewiseContinuousHalfLine g := by
      have hf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
          Real.exp (-P.ϱ * q.1) * P.f q.1 q.2.1 q.2.2) := by
        dsimp [P]; fun_prop
      exact isLocallyPiecewiseContinuousHalfLine_comp_tube
        (G := fun q : ℝ × ℝ × ℝ ↦ Real.exp (-P.ϱ * q.1) * P.f q.1 q.2.1 q.2.2)
        (x := x) (xStar := xStar) (u := u) (U₁ := Icc 0 1) (γ := 1)
        isClosed_Icc hf_cont.continuousOn hx_pc1.continuousOn
        (fun t ht ↦ by simpa using hx_bd t ht) hu_pc.locally hu_mem
    have hg_int : IntegrableOn g (Ici 0) := by
      refine integrableOn_exp_mul_of_bdd (2 : ℝ) hϱ (aestronglyMeasurable_Ici_of_halfLine hg_loc) ?_
      intro t ht
      have hxt : |x t - 1| < 1 := by simpa [xStar, Real.norm_eq_abs] using hx_bd t ht
      have hut : u t ∈ Icc 0 1 := hu_mem ht
      have hfn : 0 ≤ P.f t (x t) (u t) ∧ P.f t (x t) (u t) ≤ 2 := by
        dsimp [P]
        have hxsq : (x t - 1) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hxt]
        exact ⟨by positivity [hut.1], by linarith [hut.2]⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hfn.1)]
      calc Real.exp (-P.ϱ * t) * P.f t (x t) (u t)
        _ ≤ Real.exp (-P.ϱ * t) * 2 := mul_le_mul_of_nonneg_left hfn.2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-P.ϱ * t) := by ring
    refine ⟨∫ t in Ioi (0 : ℝ), g t, P.hasObjective_of_integrableOn hg_int, ?_⟩
    rw [hobj_star.objective_eq]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have hut : u t ∈ Icc 0 1 := hu_mem ht.le
    dsimp [g, P]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) hut.1)
  have hdf_eq (t x u : ℝ) : HasDerivAt (fun y : ℝ ↦ P.f t y u) (2 * (x - 1)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    exact (((h1.mul h1).add_const u).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [P]; ring)).congr_deriv (by ring)
  have hdφ_eq (t x u : ℝ) : HasDerivAt (fun y : ℝ ↦ P.φ t y u) (Real.exp (-t)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1 + u) 1 x :=
      ((hasDerivAt_id x).sub_const 1).add_const u
    simpa [P] using h1.const_mul (Real.exp (-t))
  have hspan (d : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ d = d • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
  have hreg : P.IsLipRegularWith xStar 1 := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨zero_lt_one, fun U₁ hU₁ ↦ ?_⟩
    obtain ⟨Ru, hRu⟩ := hU₁.isBounded.exists_norm_le
    let C : ℝ := max Ru 0 + 2
    have hf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ P.f q.1 q.2.1 q.2.2) := by
      dsimp [P]; fun_prop
    have hφ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ P.φ q.1 q.2.1 q.2.2) := by
      dsimp [P]; fun_prop
    have hfx_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) := by
      simp_rw [fun q : ℝ × ℝ × ℝ ↦ (hdf_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, hspan]
      exact (continuous_const.mul (continuous_snd.fst.sub continuous_const)).smul continuous_const
    have hφx_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1) := by
      simp_rw [fun q : ℝ × ℝ × ℝ ↦ (hdφ_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, hspan]
      exact (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).smul continuous_const
    refine ⟨hf_cont.continuousOn, hφ_cont.continuousOn, ⟨C, fun q hq ↦ ?_⟩,
      fun t _ x' _ u _ ↦ ⟨(hdf_eq t x' u).differentiableAt, (hdφ_eq t x' u).differentiableAt⟩,
      hfx_cont.continuousOn, hφx_cont.continuousOn, ⟨2, fun q hq ↦ ?_⟩⟩
    · have ht0 : 0 ≤ q.1 := hq.1
      have hx1 : |q.2.1 - 1| < 1 := by simpa [xStar, Real.norm_eq_abs] using hq.2.1
      have hu1 : |q.2.2| ≤ Ru := by simpa [Real.norm_eq_abs] using hRu q.2.2 hq.2.2
      have hexp : Real.exp (-q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hf_le : |P.f q.1 q.2.1 q.2.2| ≤ C := by
        dsimp [P]
        have hsq : (q.2.1 - 1) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx1]
        calc |(q.2.1 - 1) ^ 2 + q.2.2|
          _ ≤ |(q.2.1 - 1) ^ 2| + |q.2.2| := abs_add_le _ _
          _ = (q.2.1 - 1) ^ 2 + |q.2.2| := by rw [abs_of_nonneg (sq_nonneg _)]
          _ ≤ C := by linarith [le_max_left Ru 0, le_max_right Ru 0]
      have hφ_le : ‖P.φ q.1 q.2.1 q.2.2‖ ≤ C := by
        change |Real.exp (-q.1) * (q.2.1 - 1 + q.2.2)| ≤ C
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-q.1) * |q.2.1 - 1 + q.2.2|
          _ ≤ 1 * (|q.2.1 - 1| + |q.2.2|) :=
            mul_le_mul hexp (abs_add_le _ _) (abs_nonneg _) zero_le_one
          _ ≤ C := by linarith [le_max_left Ru 0, le_max_right Ru 0]
      exact ⟨hf_le, hφ_le⟩
    · have ht0 : 0 ≤ q.1 := hq.1
      have hx1 : |q.2.1 - 1| < 1 := by simpa [xStar, Real.norm_eq_abs] using hq.2.1
      have hfx_norm : ‖fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1‖ ≤ 2 := by
        rw [(hdf_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, hspan, norm_smul,
          ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hφx_norm : ‖fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1‖ ≤ 2 := by
        rw [(hdφ_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, hspan, norm_smul,
          ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
      exact ⟨hfx_norm, hφx_norm⟩
  have hL_int : IntegrableOn L_tube (Ici 0) := by
    have h_meas : AEStronglyMeasurable L_tube (volume.restrict (Ici (0 : ℝ))) :=
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.restrict
    refine integrableOn_exp_mul_of_bdd (1 : ℝ) zero_lt_one h_meas fun t _ ↦ ?_
    change |Real.exp (-t)| ≤ 1 * Real.exp (-1 * t)
    rw [abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
  have hL_bd : ∀ t ≥ 0, ∀ x' : ℝ, ‖x' - xStar t‖ < 1 →
      ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) x'‖ ≤ L_tube t := fun t _ x' _ ↦ by
    rw [(hdφ_eq t x' (uStar t)).hasFDerivAt.fderiv, hspan, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hlim : P.IsLimRegular xStar uStar := by
    rw [InfiniteHorizonControlProblem.isLimRegular_iff]
    have h_eq : (fun t ↦ ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) (xStar t)‖) = L_tube := by
      ext t
      rw [(hdφ_eq t (xStar t) (uStar t)).hasFDerivAt.fderiv, hspan, norm_smul,
        ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rwa [h_eq]
  obtain ⟨p, hp_pc1, hp_lim, hp_pw, hp_ae_d, hp_max, _⟩ :=
    infinite_horizon_pmp_uniform_L1 hϱ hmin hreg hL_int hL_bd
  exact ⟨hϱ, hmin, hreg, hlim, hL_int, hL_bd, p, hp_pc1, hp_lim, hp_pw, hp_ae_d, hp_max⟩

end InfiniteHorizonPMPValidation

end Papers.arxiv_2503_07134
