module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.TimeChanged

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2510_12531.CaputoRegularity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# General-Killing (`a ≥ 0`) and Locally-AC Subordination Calculus

Extends `Papers.arxiv_2510_12531.TimeChanged` and `Papers.arxiv_2510_12531.CaputoRegularity` in
two directions matching Section 4 of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`, Eqs. `(4.1)`–`(4.10)`):
- **General killing rate $a \ge 0$**: killed (`a > 0`) and unified (`a ≥ 0`) inverse Bernstein
  subordinator eigenfunction equations `(4.4)` and general point-process Theorem 4.1
  (`(4.8)`–`(4.10)`), accompanied by killed $\frac{1}{2}$-stable Volterra and killed unit-drift
  Caputo–Bernstein witnesses;
- **Locally-AC Caputo–Bernstein regularity (`*_of_ac`)**: removes the Laplace-uniqueness exponential
  integrability hypothesis `hu'_int` on $(0, \infty)$, the positive Laplace rate parameter `hs₀`,
  and the separate continuity hypothesis `hD_cont`, deriving pointwise Caputo–Bernstein equations on
  $(0, \infty)$ directly from `bernsteinCaputoDeriv_eq_of_volterra_of_ac`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. General Killing Rate (`a > 0` and `a ≥ 0`) Eigenfunction `(4.4)` -/

section GeneralEigenfunction

private lemma expNegMul_calculus {y : ℝ} (hy : 0 ≤ y) :
    let g : ℝ → ℝ := fun x ↦ Real.exp (-y * x)
    ContinuousOn g (Ici 0) ∧
      (∀ x > 0, DifferentiableAt ℝ g x) ∧
      (∀ x, deriv g x = -y * Real.exp (-y * x)) ∧
      ContinuousOn (deriv g) (Ici 0) ∧
      (∀ x ≥ 0, |g x| ≤ max 1 y) ∧
      (∀ x ≥ 0, |deriv g x| ≤ max 1 y) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-y * x)
  have hderiv : ∀ x, deriv g x = -y * Real.exp (-y * x) := fun x ↦
    (((hasDerivAt_id' x).const_mul (-y)).exp.congr_deriv (by ring)).deriv
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun x _ ↦ ((hasDerivAt_id' x).const_mul (-y)).exp.differentiableAt, hderiv, ?_, ?_, ?_⟩
  · rw [show deriv g = fun x ↦ -y * Real.exp (-y * x) from funext hderiv]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro x hx
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left 1 y)
  · intro x hx
    rw [hderiv, abs_mul, abs_neg, abs_of_nonneg hy, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right hy (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (le_max_right 1 y)

/-- Laplace transform $\tilde{l}(t, y) = \mathbb{E}[e^{-y L_H^\zeta(t)}]$ of the killed inverse
subordinator `killedInverseSubordinator H ζ t` under `Q`. -/
@[expose]
def killedInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω'] (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) : ℝ :=
  ∫ ω', Real.exp (-y * killedInverseSubordinator H ζ t ω') ∂Q

/-- Definitional unfolding of `killedInverseSubordinatorLaplace`. -/
lemma killedInverseSubordinatorLaplace_def {Ω' : Type*} [MeasurableSpace Ω'] (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) :
    killedInverseSubordinatorLaplace H ζ Q t y =
      ∫ ω', Real.exp (-y * killedInverseSubordinator H ζ t ω') ∂Q := rfl

/-- Initial value $\tilde{l}(0, y) = 1$ for `killedInverseSubordinatorLaplace`. -/
theorem killedInverseSubordinatorLaplace_zero {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {H : ℝ → Ω' → ℝ} (h0 : ∀ ω', H 0 ω' = 0) {a : ℝ} {ζ : Ω' → ℝ}
    (hζ : HasLaw ζ (expMeasure a) Q) (y : ℝ) :
    killedInverseSubordinatorLaplace H ζ Q 0 y = 1 := by
  rw [killedInverseSubordinatorLaplace_def]
  have hae : (fun ω' ↦ Real.exp (-y * killedInverseSubordinator H ζ 0 ω')) =ᵐ[Q]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    rw [killedInverseSubordinator_zero (h0 ω') hω'.le, mul_zero, Real.exp_zero]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Unified Laplace transform $\tilde{l}(t, y) = \mathbb{E}[e^{-y L_f(t)}]$ of the inverse
Bernstein subordinator `bernsteinInverseSubordinator a H ζ` for general killing rate $a \ge 0$. -/
@[expose]
def bernsteinInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω'] (a : ℝ)
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) : ℝ :=
  ∫ ω', Real.exp (-y * bernsteinInverseSubordinator a H ζ t ω') ∂Q

/-- Definitional unfolding of `bernsteinInverseSubordinatorLaplace`. -/
lemma bernsteinInverseSubordinatorLaplace_def {Ω' : Type*} [MeasurableSpace Ω'] (a : ℝ)
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) :
    bernsteinInverseSubordinatorLaplace a H ζ Q t y =
      ∫ ω', Real.exp (-y * bernsteinInverseSubordinator a H ζ t ω') ∂Q := rfl

@[simp]
lemma bernsteinInverseSubordinatorLaplace_zero_rate {Ω' : Type*} [MeasurableSpace Ω']
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) :
    bernsteinInverseSubordinatorLaplace 0 H ζ Q t y = inverseSubordinatorLaplace H Q t y := by
  simp [bernsteinInverseSubordinatorLaplace_def, inverseSubordinatorLaplace_def]

lemma bernsteinInverseSubordinatorLaplace_of_pos {Ω' : Type*} [MeasurableSpace Ω'] {a : ℝ}
    (ha : 0 < a) (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (Q : Measure Ω') (t y : ℝ) :
    bernsteinInverseSubordinatorLaplace a H ζ Q t y =
      killedInverseSubordinatorLaplace H ζ Q t y := by
  simp [bernsteinInverseSubordinatorLaplace_def, killedInverseSubordinatorLaplace_def,
    bernsteinInverseSubordinator_of_pos ha]

/-- Continuity of $t \mapsto \tilde{l}(t, y)$ on $[0, \infty)$ for killed inverse subordinators. -/
theorem continuousOn_killedInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousOn (fun t ↦ killedInverseSubordinatorLaplace H ζ Q t y) (Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-y * max 0 x)
  have hg_cont : Continuous g := Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.max continuous_id))
  have hc := hH.continuousOn_integral_comp_killedInverseSubordinator (E := ℝ) ha hne hζ
    hg_cont.stronglyMeasurable hg_cont.continuousOn (C := 1) fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [max_eq_right hx]
  refine hc.congr fun t _ ↦ integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
  have hnn : 0 ≤ killedInverseSubordinator H ζ t ω' :=
    le_min (inverseSubordinator_nonneg H t ω') hω'.le
  dsimp only [g]; rw [max_eq_right hnn]

/-- Continuity of $t \mapsto \tilde{l}(t, y)$ on $[0, \infty)$ for any $a \ge 0$. -/
theorem continuousOn_bernsteinInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousOn (fun t ↦ bernsteinInverseSubordinatorLaplace a H ζ Q t y) (Ici 0) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinInverseSubordinatorLaplace_zero_rate]
    exact continuousOn_inverseSubordinatorLaplace hH hne hy
  · rcases hζ with h0 | hζ_law
    · exact absurd h0 ha_pos.ne'
    · simp_rw [bernsteinInverseSubordinatorLaplace_of_pos ha_pos]
      exact continuousOn_killedInverseSubordinatorLaplace ha_pos hH hne hζ_law hy

/-- **Killed Volterra eigenfunction identity `(4.4)`** ($a > 0$):
$b(\tilde{l}(t, y) - 1) + \int_{(0, t]} (\tilde{l}(t - s, y) - 1)\,(a + \bar{\nu}_f(s, \infty))\,ds
= -y \int_{(0, t]} \tilde{l}(s, y)\,ds$. -/
theorem volterra_killedInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    b * (killedInverseSubordinatorLaplace H ζ Q t y - 1) +
        ∫ s in Ioc 0 t,
          (killedInverseSubordinatorLaplace H ζ Q (t - s) y - 1) * bernsteinTail a ν s =
      -y * ∫ s in Ioc 0 t, killedInverseSubordinatorLaplace H ζ Q s y := by
  obtain ⟨hg_cont, hg_diff, hderiv, hg'_cont, hg_bdd, hg'_bdd⟩ := expNegMul_calculus hy
  have hvolt := hH.integral_bernsteinTail_expectation_killed_eq ha hne hζ hind
    hg_cont hg_diff hg'_cont hg_bdd hg'_bdd ht
  rw [show Real.exp (-y * 0) = 1 by simp] at hvolt
  refine hvolt.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [hderiv, killedInverseSubordinatorLaplace_def]
  rw [← integral_const_mul]

/-- **Killed pointwise Caputo–Bernstein eigenfunction equation `(4.4)`** ($a > 0$,
Laplace-uniqueness regularity). -/
theorem bernsteinCaputoDeriv_killedInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q) {y : ℝ} (hy : 0 ≤ y)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y) r) (Ioi 0))
    (hD_cont : ContinuousOn
      (bernsteinCaputoDeriv a b ν (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y) t =
      -y * killedInverseSubordinatorLaplace H ζ Q t y := by
  obtain ⟨hg_cont, hg_diff, hderiv, hg'_cont, hg_bdd, hg'_bdd⟩ := expNegMul_calculus hy
  have hcap := hH.bernsteinCaputoDeriv_expectation_killed_eq ha hne hs₀ hζ hind
    hg_cont hg_diff hg'_cont hg_bdd hg'_bdd hu_diff hu'_int hD_cont ht
  refine hcap.trans ?_
  simp only [hderiv, killedInverseSubordinatorLaplace_def]
  rw [← integral_const_mul]

/-- **Killed pointwise Caputo–Bernstein eigenfunction equation `(4.4)` under local AC** ($a > 0$):
requires only local absolute continuity of $t \mapsto \tilde{l}(t, y)$ with continuous derivative
on $(0, \infty)$. -/
theorem bernsteinCaputoDeriv_killedInverseSubordinatorLaplace_of_ac {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {y : ℝ} (hy : 0 ≤ y) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun τ ↦ killedInverseSubordinatorLaplace H ζ Q τ y) t =
      -y * killedInverseSubordinatorLaplace H ζ Q t y := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hu_cont := continuousOn_killedInverseSubordinatorLaplace ha hH hne hζ hy
  have hu0 := killedInverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply hζ y
  exact bernsteinCaputoDeriv_eq_of_volterra_of_ac a b hH.2.2.1
    (hu_cont.continuousWithinAt le_rfl) hu_deriv hu'_cont hu'_int
    ((continuousOn_const.mul hu_cont).congr fun _ _ ↦ rfl :
      ContinuousOn (fun τ ↦ -y * killedInverseSubordinatorLaplace H ζ Q τ y) (Ici 0))
    (fun T hT ↦ by
      rw [hu0, integral_const_mul]
      exact volterra_killedInverseSubordinatorLaplace ha hH hne hζ hind hy hT)
    ht

/-- **General Volterra eigenfunction identity `(4.4)`** ($a \ge 0$). -/
theorem volterra_bernsteinInverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    b * (bernsteinInverseSubordinatorLaplace a H ζ Q t y - 1) +
        ∫ s in Ioc 0 t,
          (bernsteinInverseSubordinatorLaplace a H ζ Q (t - s) y - 1) * bernsteinTail a ν s =
      -y * ∫ s in Ioc 0 t, bernsteinInverseSubordinatorLaplace a H ζ Q s y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinInverseSubordinatorLaplace_zero_rate]
    exact volterra_inverseSubordinatorLaplace hH hne hy ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinInverseSubordinatorLaplace_of_pos ha_pos]
    exact volterra_killedInverseSubordinatorLaplace ha_pos hH hne hζ_law hind' hy ht

/-- **General pointwise Caputo–Bernstein eigenfunction equation `(4.4)`** ($a \ge 0$,
Laplace-uniqueness regularity). -/
theorem bernsteinCaputoDeriv_bernsteinInverseSubordinatorLaplace {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hs₀ : 0 < s₀) {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q) {y : ℝ} (hy : 0 ≤ y)
    (hu_diff : ∀ r > 0,
      DifferentiableAt ℝ (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y) t =
      -y * bernsteinInverseSubordinatorLaplace a H ζ Q t y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinInverseSubordinatorLaplace_zero_rate] at hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_inverseSubordinatorLaplace hH hne hs₀ hy hu_diff hu'_int hD_cont ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinInverseSubordinatorLaplace_of_pos ha_pos] at hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_killedInverseSubordinatorLaplace ha_pos hH hne hs₀ hζ_law hind' hy
      hu_diff hu'_int hD_cont ht

/-- **General pointwise Caputo–Bernstein eigenfunction equation `(4.4)` under local AC**
($a \ge 0$). -/
theorem bernsteinCaputoDeriv_bernsteinInverseSubordinatorLaplace_of_ac {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {y : ℝ} (hy : 0 ≤ y) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0,
      HasDerivAt (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ y) t =
      -y * bernsteinInverseSubordinatorLaplace a H ζ Q t y := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hu_cont := continuousOn_bernsteinInverseSubordinatorLaplace ha hH hne hζ hy
  have hu0 : bernsteinInverseSubordinatorLaplace a H ζ Q 0 y = 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [inverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply]
    · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
      simp [bernsteinInverseSubordinatorLaplace_of_pos ha_pos,
        killedInverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply hζ_law]
  exact bernsteinCaputoDeriv_eq_of_volterra_of_ac a b hH.2.2.1
    (hu_cont.continuousWithinAt le_rfl) hu_deriv hu'_cont hu'_int
    ((continuousOn_const.mul hu_cont).congr fun _ _ ↦ rfl :
      ContinuousOn (fun τ ↦ -y * bernsteinInverseSubordinatorLaplace a H ζ Q τ y) (Ici 0))
    (fun T hT ↦ by
      rw [hu0, integral_const_mul]
      exact volterra_bernsteinInverseSubordinatorLaplace ha hH hne hζ hind hy hT)
    ht

/-- **Unkilled locally-AC eigenfunction equation `(4.4)`**: removes `hs₀`, `hu'_int` on `(0, ∞)`,
and `hD_cont` for `inverseSubordinatorLaplace`. -/
theorem bernsteinCaputoDeriv_inverseSubordinatorLaplace_of_ac {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {y : ℝ} (hy : 0 ≤ y) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ inverseSubordinatorLaplace H Q τ y) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv 0 b ν (fun τ ↦ inverseSubordinatorLaplace H Q τ y) t =
      -y * inverseSubordinatorLaplace H Q t y := by
  have hu_deriv' : ∀ r > 0,
      HasDerivAt (fun τ ↦ bernsteinInverseSubordinatorLaplace 0 H (fun _ ↦ 0) Q τ y)
        (u' r) r := fun r hr ↦ by
    simpa only [bernsteinInverseSubordinatorLaplace_zero_rate] using hu_deriv r hr
  simpa using bernsteinCaputoDeriv_bernsteinInverseSubordinatorLaplace_of_ac le_rfl hH hne
    (ζ := fun _ ↦ 0) (Or.inl rfl) (Or.inl rfl) hy hu_deriv' hu'_cont hu'_int ht

/-- Pulling back a `HasBernsteinSubordinatorLaw` process along `Prod.fst` preserves its law on
`Q.prod R` for any probability measure `R`. -/
theorem hasBernsteinSubordinatorLaw_prod_fst {Ω' Ω'' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {Q : Measure Ω'} {R : Measure Ω''} [IsProbabilityMeasure R]
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) :
    HasBernsteinSubordinatorLaw (Q.prod R) (fun r z ↦ H r z.1) b ν := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let H' : ℝ → Ω' × Ω'' → ℝ := fun r z ↦ H r z.1
  have hm_fst : MeasurePreserving (Prod.fst : Ω' × Ω'' → Ω') (Q.prod R) Q := measurePreserving_fst
  have hLevy : IsLevyProcess (Q.prod R) H' := by
    refine ⟨⟨inferInstance, fun t ht ↦ (hH.1.isLevyProcess.measurable_eval ht).comp measurable_fst,
      ae_of_all _ fun z ↦ hH.1.isLevyProcess.zero_apply z.1, ?_, ?_, ?_⟩,
      fun z ↦ hH.1.isLevyProcess.isCadlag z.1, fun z ↦ hH.1.isLevyProcess.zero_apply z.1⟩
    · intro n c hc
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let g : Fin n → Ω' → ℝ := fun i ω' ↦ H (c i.succ) ω' - H (c i.castSucc) ω'
      have hm_g : ∀ i, Measurable (g i) := fun i ↦
        (hH.1.isLevyProcess.measurable_eval (c i.succ).2).sub
          (hH.1.isLevyProcess.measurable_eval (c i.castSucc).2)
      have hindQ := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (hH.1.isLevyProcess.hasIndepIncrements n c hc)) S hsets
      have hpre_all :
          (⋂ i ∈ S, (fun z : Ω' × Ω'' ↦ H' (c i.succ) z - H' (c i.castSucc) z) ⁻¹' sets i) =
            Prod.fst ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by
        ext z; simp [g, H']
      have hmeas_inter : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
        MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hm_g i)
      rw [hpre_all, hm_fst.measure_preimage hmeas_inter.nullMeasurableSet, hindQ]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpre_i : ((fun z : Ω' × Ω'' ↦ H' (c i.succ) z - H' (c i.castSucc) z) ⁻¹' sets i) =
          Prod.fst ⁻¹' (g i ⁻¹' sets i) := rfl
      rw [hpre_i, hm_fst.measure_preimage ((hsets i hi).preimage (hm_g i)).nullMeasurableSet]
    · intro s t hs hst
      have hm_sub : Measurable (fun ω' ↦ H t ω' - H s ω') :=
        (hH.1.isLevyProcess.measurable_eval (hs.trans hst)).sub
          (hH.1.isLevyProcess.measurable_eval hs)
      have heqL : Measure.map (fun z : Ω' × Ω'' ↦ H' t z - H' s z) (Q.prod R) =
          Measure.map (fun ω' ↦ H t ω' - H s ω') Q := by
        rw [show (fun z : Ω' × Ω'' ↦ H' t z - H' s z) = (fun ω' ↦ H t ω' - H s ω') ∘ Prod.fst
          from rfl, ← Measure.map_map hm_sub measurable_fst, hm_fst.map_eq]
      have heqR : Measure.map (H' (t - s)) (Q.prod R) = Measure.map (H (t - s)) Q := by
        have hm_ts := hH.1.isLevyProcess.measurable_eval (sub_nonneg.mpr hst)
        rw [show H' (t - s) = H (t - s) ∘ Prod.fst from rfl,
          ← Measure.map_map hm_ts measurable_fst, hm_fst.map_eq]
      rw [heqL, heqR]
      exact hH.1.isLevyProcess.1.2.2.2.2.1 hs hst
    · intro t ht ε hε
      refine (hH.1.isLevyProcess.1.2.2.2.2.2 ht hε).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      have hm_set : MeasurableSet {ω' : Ω' | ε < ‖H s ω' - H t ω'‖} :=
        measurableSet_lt measurable_const (((hH.1.isLevyProcess.measurable_eval hs).sub
          (hH.1.isLevyProcess.measurable_eval ht)).norm)
      exact (hm_fst.measure_preimage hm_set.nullMeasurableSet).symm
  refine ⟨⟨hLevy, fun z a ha b' hb hab ↦ hH.1.monotoneOn z.1 ha hb hab⟩, hH.2.1, hH.2.2.1,
    fun t ht lam hlam ↦ ?_⟩
  have hm_exp : Measurable (fun ω' ↦ Real.exp (-lam * H t ω')) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (hH.1.isLevyProcess.measurable_eval ht))
  rw [show (∫ z : Ω' × Ω'', Real.exp (-lam * H' t z) ∂(Q.prod R)) =
      ∫ ω' : Ω', Real.exp (-lam * H t ω') ∂Q by
    change ∫ z : Ω' × Ω'', Real.exp (-lam * H t z.1) ∂(Q.prod R) = _
    rw [← hm_fst.map_eq, integral_map measurable_fst.aemeasurable hm_exp.aestronglyMeasurable,
      hm_fst.map_eq]]
  exact hH.2.2.2 ht hlam

/-- **Concrete killed $\frac{1}{2}$-stable Volterra eigenfunction witness** ($a > 0$, $b = 0$,
$\nu = \mathrm{alphaStableBernsteinMeasure}(1/2)$). -/
theorem killedHalfStable_inverseSubordinatorLaplace_volterra {a y t : ℝ} (ha : 0 < a)
    (hy : 0 ≤ y) (ht : 0 ≤ t) :
    let ν := alphaStableBernsteinMeasure (1 / 2)
    let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
    let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
      (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
    let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
    let Q := P₀.prod (expMeasure a)
    let H : ℝ → Measure (ℝ × ℝ) × ℝ → ℝ := fun r z ↦ prmSubordinator Q₀ r z.1 + 0 * r
    HasBernsteinSubordinatorLaw Q H 0 ν ∧
      HasLaw (Prod.snd : Measure (ℝ × ℝ) × ℝ → ℝ) (expMeasure a) Q ∧
      ∫ s in Ioc 0 t,
          (killedInverseSubordinatorLaplace H Prod.snd Q (t - s) y - 1) *
            (a + s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
        -y * ∫ s in Ioc 0 t, killedInverseSubordinatorLaplace H Prod.snd Q s y := by
  dsimp only
  have : SigmaFinite ((alphaStableBernsteinMeasure (1 / 2)).map ((↑) : ℝ≥0 → ℝ)) :=
    sigmaFinite_map_coe_of_isBernsteinLevyMeasure
      (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
  obtain ⟨hH₀, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
  have := hH₀.1.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure ha
  have hH := hasBernsteinSubordinatorLaw_prod_fst (R := expMeasure a) hH₀
  have hζ := hasLaw_prod_expMeasure_snd (P := ((volume.restrict (Ioi (0 : ℝ))).prod
    ((alphaStableBernsteinMeasure (1 / 2)).map ((↑) : ℝ≥0 → ℝ))).poissonLaw) ha
  have hind : ∀ r ≥ 0, IndepFun (inverseSubordinator (fun s z ↦ prmSubordinator _ s z.1 + 0 * s) r)
      Prod.snd (((volume.restrict (Ioi (0 : ℝ))).prod
        ((alphaStableBernsteinMeasure (1 / 2)).map ((↑) : ℝ≥0 → ℝ))).poissonLaw.prod
        (expMeasure a)) := fun r _ ↦ by
    refine (hH₀.1.indepFun_inverseSubordinator_prod_snd (Q := expMeasure a) r).congr
      (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
    dsimp only [inverseSubordinator_apply]
  have hvolt := volterra_killedInverseSubordinatorLaplace ha hH (Or.inr htop) hζ hind hy ht
  rw [zero_mul, zero_add] at hvolt
  refine ⟨hH, hζ, (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans hvolt⟩
  rw [bernsteinTail_def a,
    ← zero_add ((alphaStableBernsteinMeasure (1 / 2) (Ioi s.toNNReal)).toReal),
    ← bernsteinTail_def 0,
    bernsteinTail_alphaStableBernsteinMeasure (by norm_num) (by norm_num) hs.1]

/-- **Concrete killed unit-drift Caputo–Bernstein eigenfunction witness** ($a > 0$, $b = 1$,
$\nu = 0$): for every $a > 0, y \ge 0, t > 0$, evaluates $\tilde{l}(t, y)$ explicitly to
$(a + y e^{-(a+y)t}) / (a + y)$ and verifies `(4.4)` via `bernsteinCaputoDeriv_*_of_ac`. -/
theorem killedDriftOne_inverseSubordinatorLaplace_caputo {a y t : ℝ} (ha : 0 < a)
    (hy : 0 ≤ y) (ht : 0 < t) :
    let Q : Measure ℝ := expMeasure a
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    HasBernsteinSubordinatorLaw Q H 1 0 ∧
      HasLaw (id : ℝ → ℝ) (expMeasure a) Q ∧
      killedInverseSubordinatorLaplace H id Q t y =
        (a + y * Real.exp (-(a + y) * t)) / (a + y) ∧
      bernsteinCaputoDeriv a 1 0 (fun τ ↦ killedInverseSubordinatorLaplace H id Q τ y) t =
        -y * killedInverseSubordinatorLaplace H id Q t y := by
  let Q : Measure ℝ := expMeasure a
  let H : ℝ → ℝ → ℝ := fun s _ ↦ s
  have := isProbabilityMeasure_expMeasure ha
  have hν0 : TauCeti.IsBernsteinLevyMeasure (0 : Measure ℝ≥0) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]; exact ⟨by simp, integrable_zero_measure⟩
  have hH : HasBernsteinSubordinatorLaw Q H 1 0 := by
    refine ⟨⟨by simpa [H, smul_eq_mul] using isLevyProcess_mul_const (P := Q) (1 : ℝ),
      fun _ _ _ _ _ hst ↦ hst⟩, zero_le_one, hν0, fun r _ lam _ ↦ ?_⟩
    simp [H, TauCeti.bernsteinLevyKhintchineExponent_apply,
      TauCeti.bernsteinLevyJumpExponent_apply, mul_comm lam r]
  have hζ : HasLaw (id : ℝ → ℝ) (expMeasure a) Q := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hind : ∀ r ≥ 0, IndepFun (inverseSubordinator H r) (id : ℝ → ℝ) Q := fun r hr ↦ by
    have hconst : inverseSubordinator H r = fun _ ↦ r := funext fun z ↦ inverseSubordinator_id hr z
    rw [hconst]; exact indepFun_const_left r id
  have hval : ∀ r ≥ 0, killedInverseSubordinatorLaplace H id Q r y =
      (a + y * Real.exp (-(a + y) * r)) / (a + y) := by
    intro r hr
    rw [killedInverseSubordinatorLaplace_def,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi ha]
    have hcongr : ∫ z in Ioi 0, (a * Real.exp (-(a * z))) •
          Real.exp (-y * killedInverseSubordinator H id r z) =
        ∫ z in Ioi 0, if z ≤ r then a * Real.exp (-(a + y) * z)
          else a * Real.exp (-(a * z)) * Real.exp (-y * r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [killedInverseSubordinator_apply, id_eq,
        show inverseSubordinator H r z = r from inverseSubordinator_id hr z, smul_eq_mul]
      split_ifs with hzr
      · rw [min_eq_right hzr, mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [min_eq_left (not_le.mp hzr).le, mul_assoc]
    rw [hcongr]
    have hay : 0 < a + y := by linarith
    have hint_tail : IntegrableOn (fun z : ℝ ↦ a * Real.exp (-(a * z)) * Real.exp (-y * r))
        (Ioi r) :=
      (Integrable.congr ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) r).const_mul a)
        (Eventually.of_forall fun z ↦ by dsimp only; simp [neg_mul])).mul_const _
    have hint_full : IntegrableOn (fun z : ℝ ↦
        if z ≤ r then a * Real.exp (-(a + y) * z)
        else a * Real.exp (-(a * z)) * Real.exp (-y * r)) (Ioi 0) := by
      have hint1 : IntegrableOn (fun z : ℝ ↦ a * Real.exp (-(a + y) * z)) (Ioc 0 r) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).const_mul a).continuousOn.integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      rw [← Ioc_union_Ioi_eq_Ioi hr]
      exact IntegrableOn.union
        (Integrable.congr hint1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ by simp [hz.2]))
        (Integrable.congr hint_tail
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ by
            simp [not_le.mpr (mem_Ioi.mp hz)]))
    rw [← Ioc_union_Ioi_eq_Ioi hr,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc 0 r) (hy' : _ ∈ Ioi r) ↦
          not_lt.mpr hx.2 hy') measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hr))]
    have h1 : ∫ z in Ioc 0 r, (if z ≤ r then a * Real.exp (-(a + y) * z)
          else a * Real.exp (-(a * z)) * Real.exp (-y * r)) =
        (a / (a + y)) * (1 - Real.exp (-(a + y) * r)) := by
      have hderiv_1 : ∀ z ∈ uIcc 0 r,
          HasDerivAt (fun x ↦ a * Real.exp (-(a + y) * x) / (-(a + y)))
            (a * Real.exp (-(a + y) * z)) z := fun z _ ↦
        (((((hasDerivAt_id' z).const_mul (-(a + y))).exp.const_mul a).div_const
          (-(a + y))).congr_deriv (by field_simp [hay.ne']))
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun z ↦ a * Real.exp (-(a + y) * z))
          (fun z hz ↦ by simp [hz.2]), ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_1
          (Continuous.intervalIntegrable (by fun_prop) 0 r)]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hay.ne']; ring
    have h2 : ∫ z in Ioi r, (if z ≤ r then a * Real.exp (-(a + y) * z)
          else a * Real.exp (-(a * z)) * Real.exp (-y * r)) =
        Real.exp (-(a + y) * r) := by
      rw [setIntegral_congr_fun measurableSet_Ioi
          (g := fun z ↦ a * Real.exp (-(a * z)) * Real.exp (-y * r))
          (fun z hz ↦ by simp [not_le.mpr (mem_Ioi.mp hz)]),
        integral_mul_const, integral_const_mul]
      have hI := integral_exp_mul_Ioi (a := -a) (by linarith) r
      simp only [neg_mul] at hI
      rw [hI, show a * (-(Real.exp (-(a * r))) / -a) * Real.exp (-y * r) =
          Real.exp (-(a * r)) * Real.exp (-y * r) by field_simp [ha.ne'],
        ← Real.exp_add]
      congr 1; ring
    rw [h1, h2]
    field_simp [hay.ne']; ring
  let φ : ℝ → ℝ := fun r ↦ (a + y * Real.exp (-(a + y) * r)) / (a + y)
  let φ' : ℝ → ℝ := fun r ↦ -y * Real.exp (-(a + y) * r)
  have hφ_deriv : ∀ r, HasDerivAt φ (φ' r) r := fun r ↦ by
    have hay : 0 < a + y := by linarith
    have hd := (((((hasDerivAt_id' r).const_mul (-(a + y))).exp.const_mul y).const_add
      a).div_const (a + y))
    refine hd.congr_deriv ?_
    dsimp only [φ']; field_simp [hay.ne']
  have hu_eq : Set.EqOn (fun τ ↦ killedInverseSubordinatorLaplace H id Q τ y) φ (Ioi 0) :=
    fun r (hr : 0 < r) ↦ hval r hr.le
  have hu_deriv : ∀ r > 0,
      HasDerivAt (fun τ ↦ killedInverseSubordinatorLaplace H id Q τ y) (φ' r) r := fun r hr ↦
    (hφ_deriv r).congr_of_eventuallyEq (hu_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr))
  have hu'_cont : ContinuousOn φ' (Ioi 0) := by fun_prop
  have hu'_int : ∀ T > 0, IntegrableOn φ' (Ioc 0 T) := fun T _ ↦
    ((Continuous.continuousOn (by fun_prop) : ContinuousOn φ' (Icc 0 T)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  exact ⟨hH, hζ, hval t ht.le,
    bernsteinCaputoDeriv_killedInverseSubordinatorLaplace_of_ac ha hH (Or.inl one_pos) hζ hind hy
      hu_deriv hu'_cont hu'_int ht⟩

end GeneralEigenfunction

/-! ### 3. General Killing Rate (`a ≥ 0`) and Locally-AC Theorem 4.1 -/

section GeneralTheorem41

private lemma hasDerivAt_zero_piecewise_extension_aux {f : ℝ → ℝ} {d₀ : ℝ}
    (hd : HasDerivWithinAt f d₀ (Ici 0) 0) :
    HasDerivAt (fun x ↦ if 0 ≤ x then f x else f 0 + x * d₀) d₀ 0 := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * d₀
  have hR : HasDerivWithinAt g d₀ (Ici 0) 0 :=
    hd.congr_of_eventuallyEq_of_mem
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x); simp [g, hx])
      self_mem_Ici
  have hL : HasDerivWithinAt g d₀ (Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun x ↦ f 0 + x * d₀) d₀ (Iic 0) 0 :=
      (((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).mul_const d₀).const_add (f 0)).congr_deriv
        (by simp)
    refine hlin.congr (fun x (hx : x ≤ 0) ↦ ?_) (by simp [g])
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [g]
    · simp [g, not_le.mpr hlt]
  have hu : (Iic (0 : ℝ)) ∪ Ici 0 = univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total x 0
  rw [← hasDerivWithinAt_univ, ← hu]
  exact hL.union hR

private lemma piecewiseLinearIci_props_aux {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C) :
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
    ContinuousOn g (Ici 0) ∧ (∀ x > 0, DifferentiableAt ℝ g x) ∧
      (∀ x ≥ 0, deriv g x = f' x) ∧ ContinuousOn (deriv g) (Ici 0) ∧
      (∀ x ≥ 0, |g x| ≤ C) ∧ (∀ x ≥ 0, |deriv g x| ≤ C) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  have hg_diff_all : ∀ x ≥ 0, HasDerivAt g (f' x) x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact hasDerivAt_zero_piecewise_extension_aux hf_deriv0
    · refine (hf_deriv x hpos).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with y (hy : 0 < y); simp [g, hy.le]
  have hg'_eq : ∀ x ≥ 0, deriv g x = f' x := fun x hx ↦ (hg_diff_all x hx).deriv
  refine ⟨hf_cont.congr fun x (hx : 0 ≤ x) ↦ by simp [hx],
    fun x hx ↦ (hg_diff_all x hx.le).differentiableAt, hg'_eq,
    hf'_cont.congr fun x hx ↦ hg'_eq x hx,
    fun x hx ↦ by simpa [g, hx] using hf_bdd x hx,
    fun x hx ↦ by rw [hg'_eq x hx]; exact hf'_bdd x hx⟩

private lemma integral_comp_killedInverseSubordinator_zero_aux {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {H : ℝ → Ω' → ℝ} (h0 : ∀ ω', H 0 ω' = 0)
    {a : ℝ} {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q) (f : ℝ → ℝ) :
    ∫ ω', f (killedInverseSubordinator H ζ 0 ω') ∂Q = f 0 := by
  have hae : (fun ω' ↦ f (killedInverseSubordinator H ζ 0 ω')) =ᵐ[Q] fun _ ↦ f 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    rw [killedInverseSubordinator_zero (h0 ω') hω'.le]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_bernsteinTail_expectation_killed_eq_of_Ici {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    b * ((∫ ω', f (killedInverseSubordinator H ζ t ω') ∂Q) - f 0) +
        ∫ s in Ioc 0 t,
          ((∫ ω', f (killedInverseSubordinator H ζ (t - s) ω') ∂Q) - f 0) *
            bernsteinTail a ν s =
      ∫ s in Ioc 0 t, ∫ ω', f' (killedInverseSubordinator H ζ s ω') ∂Q := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  obtain ⟨hg_cont, hg_diff, hg'_eq, hg'_cont, hg_bdd, hg'_bdd⟩ :=
    piecewiseLinearIci_props_aux hf_cont hf_deriv0 hf_deriv hf'_cont hf_bdd hf'_bdd
  have hvolt := hH.integral_bernsteinTail_expectation_killed_eq ha hne hζ hind hg_cont hg_diff
    hg'_cont hg_bdd hg'_bdd ht
  have heq_f : ∀ r, ∫ ω', g (killedInverseSubordinator H ζ r ω') ∂Q =
      ∫ ω', f (killedInverseSubordinator H ζ r ω') ∂Q := fun r ↦ integral_congr_ae (by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    simp [g, le_min (inverseSubordinator_nonneg H r ω') hω'.le])
  have heq_f' : ∀ r, ∫ ω', deriv g (killedInverseSubordinator H ζ r ω') ∂Q =
      ∫ ω', f' (killedInverseSubordinator H ζ r ω') ∂Q := fun r ↦ integral_congr_ae (by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    exact hg'_eq _ (le_min (inverseSubordinator_nonneg H r ω') hω'.le))
  dsimp only [g] at heq_f heq_f'
  have hg0 : (if (0 : ℝ) ≤ 0 then f 0 else f 0 + 0 * f' 0) = f 0 := by simp
  simp_rw [heq_f, heq_f', hg0] at hvolt
  exact hvolt

private lemma bernsteinCaputoDeriv_expectation_killed_eq_of_Ici {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 < a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hs₀ : 0 < s₀) {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C)
    (hu_diff : ∀ r > 0,
      DifferentiableAt ℝ (fun τ ↦ ∫ ω', f (killedInverseSubordinator H ζ τ ω') ∂Q) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ ∫ ω', f (killedInverseSubordinator H ζ τ ω') ∂Q) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ ∫ ω', f (killedInverseSubordinator H ζ τ ω') ∂Q)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun τ ↦ ∫ ω', f (killedInverseSubordinator H ζ τ ω') ∂Q) t =
      ∫ ω', f' (killedInverseSubordinator H ζ t ω') ∂Q := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  obtain ⟨hg_cont, hg_diff, hg'_eq, hg'_cont, hg_bdd, hg'_bdd⟩ :=
    piecewiseLinearIci_props_aux hf_cont hf_deriv0 hf_deriv hf'_cont hf_bdd hf'_bdd
  have heq_fn : (fun τ ↦ ∫ ω', g (killedInverseSubordinator H ζ τ ω') ∂Q) =
      fun τ ↦ ∫ ω', f (killedInverseSubordinator H ζ τ ω') ∂Q :=
    funext fun τ ↦ integral_congr_ae (by
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
      simp [g, le_min (inverseSubordinator_nonneg H τ ω') hω'.le])
  have hcap := hH.bernsteinCaputoDeriv_expectation_killed_eq ha hne hs₀ hζ hind hg_cont hg_diff
    hg'_cont hg_bdd hg'_bdd (heq_fn ▸ hu_diff) (heq_fn ▸ hu'_int) (heq_fn ▸ hD_cont) ht
  rw [heq_fn] at hcap
  refine hcap.trans (integral_congr_ae ?_)
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
  exact hg'_eq _ (le_min (inverseSubordinator_nonneg H t ω') hω'.le)

/-- **Killed Theorem 4.1 (unconditional Volterra form, $a > 0$)**. -/
theorem volterra_killedTimeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (killedInverseSubordinator H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (killedInverseSubordinator H ζ τ ω') n ∂Q)
    {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') m ∂Q
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t, op pf s n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  have hpf0 : (∫ ω', p (killedInverseSubordinator H ζ 0 ω') n ∂Q) = q n := by
    rw [integral_comp_killedInverseSubordinator_zero_aux hH.1.isLevyProcess.zero_apply hζ
      (fun x ↦ p x n), hp0]
  refine ⟨hpf0, ?_⟩
  have hvolt := integral_bernsteinTail_expectation_killed_eq_of_Ici ha hH hne hζ hind
    hp_cont hp_deriv0 hp_deriv hop_cont hp_bdd hop_bdd ht
  rw [hp0] at hvolt
  refine hvolt.trans ?_
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hop_comm s hs.1.le).symm

/-- **Killed Theorem 4.1 (pointwise Caputo–Bernstein form `(4.10)`, $a > 0$)**. -/
theorem bernsteinCaputoDeriv_killedTimeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (killedInverseSubordinator H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (killedInverseSubordinator H ζ τ ω') n ∂Q)
    (hu_diff : ∀ r > 0,
      DifferentiableAt ℝ (fun τ ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') n ∂Q) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') n ∂Q) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') n ∂Q)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = op pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  have hpf0 : (∫ ω', p (killedInverseSubordinator H ζ 0 ω') n ∂Q) = q n := by
    rw [integral_comp_killedInverseSubordinator_zero_aux hH.1.isLevyProcess.zero_apply hζ
      (fun x ↦ p x n), hp0]
  refine ⟨hpf0, ?_⟩
  exact (bernsteinCaputoDeriv_expectation_killed_eq_of_Ici ha hH hne hs₀ hζ hind
    hp_cont hp_deriv0 hp_deriv hop_cont hp_bdd hop_bdd hu_diff hu'_int hD_cont ht).trans
    (hop_comm t ht.le).symm

/-- **Killed Theorem 4.1 (pointwise Caputo–Bernstein form under local AC, $a > 0$)**. -/
theorem bernsteinCaputoDeriv_killedTimeChanged_of_op_of_ac {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (killedInverseSubordinator H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (killedInverseSubordinator H ζ τ ω') n ∂Q)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0,
      HasDerivAt (fun τ ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') n ∂Q) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = op pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (killedInverseSubordinator H ζ τ ω') m ∂Q
  have hpf0 : pf 0 n = q n := by
    dsimp only [pf]
    rw [integral_comp_killedInverseSubordinator_zero_aux hH.1.isLevyProcess.zero_apply hζ
      (fun x ↦ p x n), hp0]
  have hpf_cont : ContinuousOn (fun τ ↦ pf τ n) (Ici 0) := by
    let gext : ℝ → ℝ := fun x ↦ p (max 0 x) n
    have hg_cont : Continuous gext :=
      hp_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hc := hH.continuousOn_integral_comp_killedInverseSubordinator (E := ℝ) ha hne hζ
      hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hp_bdd _ (le_max_left _ _)
    refine hc.congr fun τ _ ↦ integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    have hnn : 0 ≤ killedInverseSubordinator H ζ τ ω' :=
      le_min (inverseSubordinator_nonneg H τ ω') hω'.le
    dsimp only [pf, gext]; rw [max_eq_right hnn]
  have hv_cont : ContinuousOn (fun τ ↦ op pf τ n) (Ici 0) := by
    let gext : ℝ → ℝ := fun x ↦ op p (max 0 x) n
    have hg_cont : Continuous gext :=
      hop_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hc := hH.continuousOn_integral_comp_killedInverseSubordinator (E := ℝ) ha hne hζ
      hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hop_bdd _ (le_max_left _ _)
    refine hc.congr fun τ hτ ↦ ?_
    rw [hop_comm τ hτ]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    have hnn : 0 ≤ killedInverseSubordinator H ζ τ ω' :=
      le_min (inverseSubordinator_nonneg H τ ω') hω'.le
    dsimp only [gext]; rw [max_eq_right hnn]
  refine ⟨hpf0, bernsteinCaputoDeriv_eq_of_volterra_of_ac a b hH.2.2.1
    (hpf_cont.continuousWithinAt le_rfl) hu_deriv hu'_cont hu'_int hv_cont (fun T hT ↦ ?_) ht⟩
  rw [hpf0]
  exact (volterra_killedTimeChanged_of_op ha hH hne hζ hind op q n hp0 hp_cont hp_deriv0
    hp_deriv hop_cont hp_bdd hop_bdd hop_comm hT).2

/-- **General Theorem 4.1 (unconditional Volterra form, $a \ge 0$)**. -/
theorem volterra_bernsteinTimeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q)
    {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') m ∂Q
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t, op pf s n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinInverseSubordinator_zero_rate] at hop_comm ⊢
    exact volterra_timeChanged_of_op hH hne op q n hp0 hp_cont hp_deriv0 hp_deriv hop_cont
      hp_bdd hop_bdd hop_comm ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinInverseSubordinator_of_pos ha_pos] at hop_comm ⊢
    exact volterra_killedTimeChanged_of_op ha_pos hH hne hζ_law hind' op q n hp0 hp_cont
      hp_deriv0 hp_deriv hop_cont hp_bdd hop_bdd hop_comm ht

/-- **General Theorem 4.1 (pointwise Caputo–Bernstein form `(4.10)`, $a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q)
    (hu_diff : ∀ r > 0,
      DifferentiableAt ℝ (fun τ ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = op pf t n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinInverseSubordinator_zero_rate] at hop_comm hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_timeChanged_of_op hH hne hs₀ op q n hp0 hp_cont hp_deriv0
      hp_deriv hop_cont hp_bdd hop_bdd hop_comm hu_diff hu'_int hD_cont ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinInverseSubordinator_of_pos ha_pos] at hop_comm hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_killedTimeChanged_of_op ha_pos hH hne hs₀ hζ_law hind' op q n
      hp0 hp_cont hp_deriv0 hp_deriv hop_cont hp_bdd hop_bdd hop_comm hu_diff hu'_int hD_cont ht

/-- **General Theorem 4.1 (pointwise Caputo–Bernstein form under local AC, $a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_of_op_of_ac {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ r ω') m ∂Q) τ n =
        ∫ ω', op p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0,
      HasDerivAt (fun τ ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') n ∂Q) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = op pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (bernsteinInverseSubordinator a H ζ τ ω') m ∂Q
  have hpf0 : pf 0 n = q n := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [pf, bernsteinInverseSubordinator_zero_rate]
      rw [integral_comp_inverseSubordinator_zero (fun x ↦ p x n) hH.1.isLevyProcess.zero_apply, hp0]
    · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
      simp only [pf, bernsteinInverseSubordinator_of_pos ha_pos]
      rw [integral_comp_killedInverseSubordinator_zero_aux hH.1.isLevyProcess.zero_apply hζ_law
        (fun x ↦ p x n), hp0]
  have hpf_cont : ContinuousOn (fun τ ↦ pf τ n) (Ici 0) := by
    let gext : ℝ → ℝ := fun x ↦ p (max 0 x) n
    have hg_cont : Continuous gext :=
      hp_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hc := hH.continuousOn_integral_comp_inverseSubordinator (E := ℝ) hne
        hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact hp_bdd _ (le_max_left _ _)
      refine hc.congr fun τ _ ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      dsimp only [pf, gext]
      rw [bernsteinInverseSubordinator_zero_rate, max_eq_right (inverseSubordinator_nonneg H τ ω')]
    · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
      have hc := hH.continuousOn_integral_comp_killedInverseSubordinator (E := ℝ) ha_pos hne hζ_law
        hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact hp_bdd _ (le_max_left _ _)
      refine hc.congr fun τ _ ↦ integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ_law] with ω' hω'
      have hnn : 0 ≤ killedInverseSubordinator H ζ τ ω' :=
        le_min (inverseSubordinator_nonneg H τ ω') hω'.le
      dsimp only [pf, gext]
      rw [bernsteinInverseSubordinator_of_pos ha_pos, max_eq_right hnn]
  have hv_cont : ContinuousOn (fun τ ↦ op pf τ n) (Ici 0) := by
    let gext : ℝ → ℝ := fun x ↦ op p (max 0 x) n
    have hg_cont : Continuous gext :=
      hop_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hc := hH.continuousOn_integral_comp_inverseSubordinator (E := ℝ) hne
        hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact hop_bdd _ (le_max_left _ _)
      refine hc.congr fun τ hτ ↦ ?_
      rw [hop_comm τ hτ]
      refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      dsimp only [gext]
      rw [bernsteinInverseSubordinator_zero_rate, max_eq_right (inverseSubordinator_nonneg H τ ω')]
    · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
      have hc := hH.continuousOn_integral_comp_killedInverseSubordinator (E := ℝ) ha_pos hne hζ_law
        hg_cont.stronglyMeasurable hg_cont.continuousOn (C := C) fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact hop_bdd _ (le_max_left _ _)
      refine hc.congr fun τ hτ ↦ ?_
      rw [hop_comm τ hτ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ_law] with ω' hω'
      have hnn : 0 ≤ killedInverseSubordinator H ζ τ ω' :=
        le_min (inverseSubordinator_nonneg H τ ω') hω'.le
      dsimp only [gext]
      rw [bernsteinInverseSubordinator_of_pos ha_pos, max_eq_right hnn]
  refine ⟨hpf0, bernsteinCaputoDeriv_eq_of_volterra_of_ac a b hH.2.2.1
    (hpf_cont.continuousWithinAt le_rfl) hu_deriv hu'_cont hu'_int hv_cont (fun T hT ↦ ?_) ht⟩
  rw [hpf0]
  exact (volterra_bernsteinTimeChanged_of_op ha hH hne hζ hind op q n hp0 hp_cont hp_deriv0
    hp_deriv hop_cont hp_bdd hop_bdd hop_comm hT).2

/-- **Unkilled Theorem 4.1 (pointwise Caputo–Bernstein form under local AC, $a = 0$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_of_op_of_ac {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (inverseSubordinator H r ω') m ∂Q) τ n =
        ∫ ω', op p (inverseSubordinator H τ ω') n ∂Q)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0,
      HasDerivAt (fun τ ↦ ∫ ω', p (inverseSubordinator H τ ω') n ∂Q) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ n) t = op pf t n := by
  have hop_comm' : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (bernsteinInverseSubordinator 0 H (fun _ ↦ 0) r ω') m ∂Q) τ n =
        ∫ ω', op p (bernsteinInverseSubordinator 0 H (fun _ ↦ 0) τ ω') n ∂Q := by
    intro τ hτ
    simpa only [bernsteinInverseSubordinator_zero_rate] using hop_comm τ hτ
  have hu_deriv' : ∀ r > 0,
      HasDerivAt (fun τ ↦ ∫ ω', p (bernsteinInverseSubordinator 0 H (fun _ ↦ 0) τ ω') n ∂Q)
        (u' r) r := fun r hr ↦ by
    simpa only [bernsteinInverseSubordinator_zero_rate] using hu_deriv r hr
  simpa using bernsteinCaputoDeriv_bernsteinTimeChanged_of_op_of_ac le_rfl hH hne
    (ζ := fun _ ↦ 0) (Or.inl rfl) (Or.inl rfl) op q n hp0 hp_cont hp_deriv0 hp_deriv hop_cont
    hp_bdd hop_bdd hop_comm' hu_deriv' hu'_cont hu'_int ht

/-- Automatic `(4.9)` commutation for `finiteStencilOp` with any `AEMeasurable` a.e. nonnegative
random time `L`. -/
theorem finiteStencilOp_expectation_eq_of_aemeasurable {Ω' ι α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {L : ℝ → Ω' → ℝ}
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) {u : ℝ → α → ℝ} {n : α}
    (hu_cont : ∀ j ∈ S, ContinuousOn (fun x ↦ u x (shift j n)) (Ici 0))
    {C : ℝ} (hu_bdd : ∀ j ∈ S, ∀ x ≥ 0, |u x (shift j n)| ≤ C)
    {τ : ℝ} (hmL : AEMeasurable (L τ) Q) (hL_nn : ∀ᵐ ω' ∂Q, 0 ≤ L τ ω') :
    finiteStencilOp S c shift (fun r m ↦ ∫ ω', u (L r ω') m ∂Q) τ n =
      ∫ ω', finiteStencilOp S c shift u (L τ ω') n ∂Q := by
  have hint : ∀ j ∈ S, Integrable (fun ω' ↦ c j n * u (L τ ω') (shift j n)) Q := by
    intro j hj
    let gext : ℝ → ℝ := fun x ↦ u (max 0 x) (shift j n)
    have hg_cont : Continuous gext :=
      (hu_cont j hj).comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hm : AEStronglyMeasurable (fun ω' ↦ u (L τ ω') (shift j n)) Q := by
      refine ((hg_cont.measurable.comp hmL.measurable_mk).aestronglyMeasurable).congr ?_
      filter_upwards [hmL.ae_eq_mk, hL_nn] with ω' hmk hnn
      simp [gext, ← hmk, max_eq_right hnn]
    refine (Integrable.of_bound hm C ?_).const_mul _
    filter_upwards [hL_nn] with ω' hnn
    rw [Real.norm_eq_abs]; exact hu_bdd j hj _ hnn
  simp only [finiteStencilOp_def]
  rw [integral_finsetSum S hint]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

private lemma killedStencil_setup {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0)) (n : α) :
    let pf' : ℝ → α → ℝ := fun τ m ↦
      ∫ ω', P.real {ω | N (killedInverseSubordinator H ζ τ ω') ω = m} ∂Q
    (∀ τ m, (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = m} = pf' τ m) ∧
    ContinuousOn (fun x ↦ finiteStencilOp S c shift (fun y m ↦ P.real {ω | N y ω = m}) x n)
      (Ici 0) ∧
    (∀ x ≥ 0, |P.real {ω | N x ω = n}| ≤ max 1 (∑ j ∈ S, |c j n|)) ∧
    (∀ x ≥ 0, |finiteStencilOp S c shift (fun y m ↦ P.real {ω | N y ω = m}) x n| ≤
      max 1 (∑ j ∈ S, |c j n|)) ∧
    (∀ τ ≥ 0, finiteStencilOp S c shift pf' τ n =
      ∫ ω', finiteStencilOp S c shift (fun y m ↦ P.real {ω | N y ω = m})
        (killedInverseSubordinator H ζ τ ω') n ∂Q) := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let p : ℝ → α → ℝ := fun x m ↦ P.real {ω | N x ω = m}
  have hp_bdd : ∀ m, ∀ x ≥ 0, |p x m| ≤ (1 : ℝ) := fun m x _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  refine ⟨fun τ m ↦ killedTimeChanged_pmf_eq_expectation ha hH hζ hmN τ m,
    continuousOn_finiteStencilOp S c shift n fun j _ ↦ hp_cont (shift j n),
    fun x hx ↦ (hp_bdd n x hx).trans (le_max_left 1 (∑ j ∈ S, |c j n|)),
    fun x hx ↦ (abs_finiteStencilOp_le S c shift hp_bdd n hx).trans
      (by rw [mul_one]; exact le_max_right 1 _),
    fun τ _ ↦ finiteStencilOp_expectation_eq_of_aemeasurable S c shift
      (fun j _ ↦ hp_cont (shift j n)) (fun j _ x hx ↦ hp_bdd (shift j n) x hx)
      ((hH.1.measurable_inverseSubordinator τ).aemeasurable.min hζ.aemeasurable) ?_⟩
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
  exact le_min (inverseSubordinator_nonneg H τ ω') hω'.le

/-- **Killed finite-stencil point-process Theorem 4.1 (Volterra form, $a > 0$)**. -/
theorem volterra_killedTimeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = m}
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t, finiteStencilOp S c shift pf s n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let pf' := fun τ m ↦ ∫ ω', P.real {ω | N (killedInverseSubordinator H ζ τ ω') ω = m} ∂Q
  obtain ⟨heq, hcont, hb1, hb2, hexp⟩ := killedStencil_setup ha hH hζ hmN S c shift hp_cont n
  have hmain := volterra_killedTimeChanged_of_op ha hH hne hζ hind (finiteStencilOp S c shift) q n
    (hp0 n) (hp_cont n) (hn_deriv0 n) (hn_deriv n) hcont hb1 hb2 hexp ht
  refine ⟨(heq 0 n).trans hmain.1, ?_⟩
  have hL : ∫ s in Ioc 0 t,
      ((P.prod Q).real {z | killedTimeChangedProcess N H ζ (t - s) z = n} - q n) *
        bernsteinTail a ν s =
      ∫ s in Ioc 0 t, (pf' (t - s) n - q n) * bernsteinTail a ν s := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [heq (t - s) n]
  have hR : ∫ s in Ioc 0 t, finiteStencilOp S c shift
      (fun τ m ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = m}) s n =
      ∫ s in Ioc 0 t, finiteStencilOp S c shift pf' s n := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp only [finiteStencilOp_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heq s (shift j n)]
  dsimp only; rw [heq t n, hL, hR]; exact hmain.2

/-- **Killed finite-stencil point-process Theorem 4.1 (Caputo–Bernstein form `(4.10)`,
$a > 0$)**. -/
theorem bernsteinCaputoDeriv_killedTimeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ
      (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let pf' := fun τ m ↦ ∫ ω', P.real {ω | N (killedInverseSubordinator H ζ τ ω') ω = m} ∂Q
  obtain ⟨heq, hcont, hb1, hb2, hexp⟩ := killedStencil_setup ha hH hζ hmN S c shift hp_cont n
  have hEq : (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n}) =
      fun τ ↦ pf' τ n := funext fun τ ↦ heq τ n
  have hmain := bernsteinCaputoDeriv_killedTimeChanged_of_op ha hH hne hs₀ hζ hind
    (finiteStencilOp S c shift) q n (hp0 n) (hp_cont n) (hn_deriv0 n) (hn_deriv n)
    hcont hb1 hb2 hexp (hEq ▸ hu_diff) (hEq ▸ hu'_int) (hEq ▸ hD_cont) ht
  refine ⟨(heq 0 n).trans hmain.1, ?_⟩
  dsimp only; rw [hEq, hmain.2]; simp only [finiteStencilOp_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heq t (shift j n)]

/-- **Killed finite-stencil point-process Theorem 4.1 (pointwise Caputo–Bernstein form under
local AC, $a > 0$)**. -/
theorem bernsteinCaputoDeriv_killedTimeChanged_pointProcess_of_finiteStencil_of_ac
    {Ω Ω' ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : HasLaw ζ (expMeasure a) Q)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt
      (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let pf' := fun τ m ↦ ∫ ω', P.real {ω | N (killedInverseSubordinator H ζ τ ω') ω = m} ∂Q
  obtain ⟨heq, hcont, hb1, hb2, hexp⟩ := killedStencil_setup ha hH hζ hmN S c shift hp_cont n
  have hEq : (fun τ ↦ (P.prod Q).real {z | killedTimeChangedProcess N H ζ τ z = n}) =
      fun τ ↦ pf' τ n := funext fun τ ↦ heq τ n
  have hmain := bernsteinCaputoDeriv_killedTimeChanged_of_op_of_ac ha hH hne hζ hind
    (finiteStencilOp S c shift) q n (hp0 n) (hp_cont n) (hn_deriv0 n) (hn_deriv n)
    hcont hb1 hb2 hexp (hEq ▸ hu_deriv) hu'_cont hu'_int ht
  refine ⟨(heq 0 n).trans hmain.1, ?_⟩
  dsimp only; rw [hEq, hmain.2]; simp only [finiteStencilOp_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heq t (shift j n)]

/-- **General finite-stencil point-process Theorem 4.1 (Volterra form, $a \ge 0$)**. -/
theorem volterra_bernsteinTimeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = m}
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t, finiteStencilOp S c shift pf s n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinTimeChangedProcess_zero_rate]
    exact volterra_timeChanged_pointProcess_of_finiteStencil hH hne hmN S c shift q
      hp0 hp_cont hn_deriv0 hn_deriv n ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinTimeChangedProcess_of_pos ha_pos]
    exact volterra_killedTimeChanged_pointProcess_of_finiteStencil ha_pos hH hne hζ_law hind'
      hmN S c shift q hp0 hp_cont hn_deriv0 hn_deriv n ht

/-- **General finite-stencil point-process Theorem 4.1 (Caputo–Bernstein form `(4.10)`,
$a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ
      (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = n}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv
      (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = n}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν
      (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = n})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinTimeChangedProcess_zero_rate] at hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil hH hne hs₀ hmN
      S c shift q hp0 hp_cont hn_deriv0 hn_deriv n hu_diff hu'_int hD_cont ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinTimeChangedProcess_of_pos ha_pos] at hu_diff hu'_int hD_cont ⊢
    exact bernsteinCaputoDeriv_killedTimeChanged_pointProcess_of_finiteStencil ha_pos hH hne hs₀
      hζ_law hind' hmN S c shift q hp0 hp_cont hn_deriv0 hn_deriv n hu_diff hu'_int hD_cont ht

/-- **General finite-stencil point-process Theorem 4.1 (Caputo–Bernstein form under local AC,
$a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_pointProcess_of_finiteStencil_of_ac
    {Ω Ω' ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt
      (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = n}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinTimeChangedProcess_zero_rate] at hu_deriv ⊢
    have := hH.1.isLevyProcess.isProbabilityMeasure
    let p : ℝ → α → ℝ := fun x m ↦ P.real {ω | N x ω = m}
    let pf' : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
    have heq : ∀ τ ≥ 0, ∀ m, (P.prod Q).real {z | timeChangedProcess N H τ z = m} = pf' τ m :=
      fun τ hτ m ↦ timeChanged_pmf_eq_expectation hmN
        (fun r _ ↦ hH.1.measurable_inverseSubordinator r) hτ m
    have hp_bdd : ∀ m, ∀ x ≥ 0, |p x m| ≤ (1 : ℝ) := fun m x _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hEq : Set.EqOn (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n})
        (fun τ ↦ pf' τ n) (Ici 0) := fun τ hτ ↦ heq τ hτ n
    have hderiv' : ∀ r > 0, HasDerivAt (fun τ ↦ pf' τ n) (u' r) r := fun r hr ↦
      (hu_deriv r hr).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)).symm
    have hmain := bernsteinCaputoDeriv_timeChanged_of_op_of_ac hH hne (finiteStencilOp S c shift)
      q n (hp0 n) (hp_cont n) (hn_deriv0 n) (hn_deriv n)
      (continuousOn_finiteStencilOp S c shift n fun j _ ↦ hp_cont (shift j n))
      (fun x hx ↦ (hp_bdd n x hx).trans (le_max_left 1 (∑ j ∈ S, |c j n|)))
      (fun x hx ↦ (abs_finiteStencilOp_le S c shift hp_bdd n hx).trans (by
        rw [mul_one]; exact le_max_right 1 _))
      (fun τ _ ↦ finiteStencilOp_expectation_eq hH.1 S c shift (fun j _ ↦ hp_cont (shift j n))
        (fun j _ x hx ↦ hp_bdd (shift j n) x hx) τ)
      hderiv' hu'_cont hu'_int ht
    refine ⟨(heq 0 le_rfl n).trans hmain.1, ?_⟩
    have hD_eq : bernsteinCaputoDeriv 0 b ν
        (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n}) t =
        bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf' τ n) t := by
      rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def,
        (hEq.eventuallyEq_of_mem (Ici_mem_nhds ht)).deriv_eq,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [(hEq.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]
    rw [hD_eq, hmain.2]
    simp only [finiteStencilOp_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [heq t ht.le (shift j n)]
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    rcases hind with h0 | hind'; · exact absurd h0 ha_pos.ne'
    simp_rw [bernsteinTimeChangedProcess_of_pos ha_pos] at hu_deriv ⊢
    exact bernsteinCaputoDeriv_killedTimeChanged_pointProcess_of_finiteStencil_of_ac
      ha_pos hH hne hζ_law hind' hmN S c shift q hp0 hp_cont hn_deriv0 hn_deriv n
      hu_deriv hu'_cont hu'_int ht

/-- **Unkilled finite-stencil point-process Theorem 4.1 (Caputo–Bernstein form under local AC,
$a = 0$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil_of_ac
    {Ω Ω' ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt
      (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  have hu_deriv' : ∀ r > 0, HasDerivAt
      (fun τ ↦ (P.prod Q).real {z | bernsteinTimeChangedProcess 0 N H (fun _ ↦ 0) τ z = n})
      (u' r) r := fun r hr ↦ by
    simp only [bernsteinTimeChangedProcess_zero_rate]; exact hu_deriv r hr
  simpa using bernsteinCaputoDeriv_bernsteinTimeChanged_pointProcess_of_finiteStencil_of_ac
    le_rfl hH hne (ζ := fun _ ↦ 0) (Or.inl rfl) (Or.inl rfl) hmN S c shift q hp0 hp_cont
    hn_deriv0 hn_deriv n hu_deriv' hu'_cont hu'_int ht

end GeneralTheorem41

end Papers.arxiv_2510_12531
