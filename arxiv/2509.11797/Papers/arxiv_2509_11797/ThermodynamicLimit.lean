module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_11797.AppendixCDeriv

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.NhdsWithin

/-!
# Infinite-Lattice Thermodynamic Limit and Physical Characteristics

This module formalizes Section 2.3.2 (`The infinite lattice`) of Cornillault–Belliard in Lean
under standard Lean axioms:

1. Exact continuum Liouville / Toda ODE solutions (`f'' = exp(2 f)`) across hyperbolic,
   trigonometric, and degenerate rational regimes (`liouvilleSinh`, `liouvilleSin`,
   `liouvilleZero`), and their connection with `phiBetaReal`.
2. Smooth removable-singularity factors `sincSinh` and `sincSin`, boundary parameter `tildeBeta`,
   scaled bulk free energy `tildeFreeEnergy`, and `bulkFreeEnergy`.
3. Exact Taylor expansion of `tildeFreeEnergy` and `bulkFreeEnergy` at `x = 0` (`F(0) = 0`,
   `F'(0) / (k_B T) = -1 / c`, `F''(0) / (k_B T) = (tildeBeta / 3 + 1) / c^2`), and exact
   agreement with the `n, m → ∞` normalized Appendix C.2 cumulants from `AppendixCDeriv`.
4. Positivity domain for `tildeBeta < 0` and `x → +∞` asymptotics across all three sign regimes
   (`tildeBeta > 0`, `tildeBeta = 0`, `tildeBeta < 0`).
5. Temperature derivatives of `F(T) = k_B * T * G (x_tilde T)` for Boltzmann weights, canonical
   average energy, repaired energy fluctuation, canonical entropy, explicit `tildeBeta = 0` closed
   forms, and counterexamples documenting the Section 2.3.2 source discrepancies.

## Source correspondence

- Section 2.3.2 (`arXiv:2509.11797v3`, lines 648–898):
  - Equations `(671)`–`(675)`: `liouvilleSinh`, `liouvilleSin`, `liouvilleZero` and
    `f'' = exp(2 f)`.
  - Equations `(680)`–`(738)`: `tildeBeta`, `tildeFreeEnergy`, `bulkFreeEnergy`, Taylor expansion
    at `x = 0`, and agreement with Appendix C.2 cumulants.
  - Lines `747`–`749`: `tildeBeta > 0` asymptotic slope `√tildeBeta`, `tildeBeta ≤ 0` divergence to
    `-∞`, and `tildeBeta < 0` positivity intervals.
  - Equations `(753)`–`(812)`: temperature derivatives and canonical observables (with repaired
    second derivative and energy fluctuation formulas).

## Formalization Notes

- Section 2.3.2, line 746 (`arXiv:2509.11797v3`): states `\tilde F(0) = -1`, whereas
  `tildeFreeEnergy tBeta 0 = 0` (`tildeFreeEnergy_zero_ne_neg_one`), matching lines 687 and 694.
- Section 2.3.2, line 747 (`arXiv:2509.11797v3`): claims a parabolic branch
  `y = \tilde\beta \tilde x` for `\tilde\beta > 0`, whereas
  `tildeFreeEnergy tBeta x / x → Real.sqrt tBeta`
  (`tildeFreeEnergy_parabolic_slope_counterexample` at `tBeta = 4`: `2 ≠ 4`).
- Section 2.3.2, lines 758, 760, 767, 809, 814, and 817 (`arXiv:2509.11797v3`): differentiating
  `-k_B \tilde x \ln \tilde x` yields `-k_B (\ln \tilde x + 1)`, not `-k_B (\ln \tilde x - 1)`;
  the resulting `2` offset propagates into lines 760, 767, and 809, turning `(Δ E^c_∞)^2`
  negative for `\tilde x > 1` when `\tilde\beta = 0`
  (`thermoEnergyFluct_tildeBeta_zero_counterexample` at `k_B = 1`, `T = 1`, `x̃ = 2`).
-/

public section

open scoped Asymptotics ContDiff Filter Topology

namespace Papers.arxiv_2509_11797

/-! ### 1. Continuum Liouville / Toda ODE (`f'' = exp(2 f)`) -/

/-- Hyperbolic Liouville solution `f(x) = ln(α / sinh(α (x - x₀)))`. -/
noncomputable def liouvilleSinh (α x₀ x : ℝ) : ℝ :=
  Real.log (α / Real.sinh (α * (x - x₀)))

/-- Unapplied unfolding identity for `liouvilleSinh`. -/
theorem liouvilleSinh_def (α x₀ : ℝ) :
    liouvilleSinh α x₀ = fun x ↦ Real.log (α / Real.sinh (α * (x - x₀))) := by rfl

/-- Pointwise evaluation of `liouvilleSinh`. -/
@[simp, grind =]
theorem liouvilleSinh_apply (α x₀ x : ℝ) :
    liouvilleSinh α x₀ x = Real.log (α / Real.sinh (α * (x - x₀))) := by rfl

/-- Trigonometric Liouville solution `f(x) = ln(γ / sin(γ (x - x₀)))`. -/
noncomputable def liouvilleSin (γ x₀ x : ℝ) : ℝ :=
  Real.log (γ / Real.sin (γ * (x - x₀)))

/-- Unapplied unfolding identity for `liouvilleSin`. -/
theorem liouvilleSin_def (γ x₀ : ℝ) :
    liouvilleSin γ x₀ = fun x ↦ Real.log (γ / Real.sin (γ * (x - x₀))) := by rfl

/-- Pointwise evaluation of `liouvilleSin`. -/
@[simp, grind =]
theorem liouvilleSin_apply (γ x₀ x : ℝ) :
    liouvilleSin γ x₀ x = Real.log (γ / Real.sin (γ * (x - x₀))) := by rfl

/-- Degenerate rational Liouville solution `f(x) = ln(1 / (x - x₀))`. -/
noncomputable def liouvilleZero (x₀ x : ℝ) : ℝ :=
  Real.log (1 / (x - x₀))

/-- Unapplied unfolding identity for `liouvilleZero`. -/
theorem liouvilleZero_def (x₀ : ℝ) :
    liouvilleZero x₀ = fun x ↦ Real.log (1 / (x - x₀)) := by rfl

/-- Pointwise evaluation of `liouvilleZero`. -/
@[simp, grind =]
theorem liouvilleZero_apply (x₀ x : ℝ) :
    liouvilleZero x₀ x = Real.log (1 / (x - x₀)) := by rfl

/-- Exponential evaluation of `liouvilleSinh` for `α > 0` and `x > x₀`. -/
theorem exp_liouvilleSinh {α x₀ x : ℝ} (hα : 0 < α) (hx : x₀ < x) :
    Real.exp (liouvilleSinh α x₀ x) = α / Real.sinh (α * (x - x₀)) :=
  Real.exp_log (div_pos hα (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hx))))

/-- Exponential evaluation of `liouvilleSin` for `γ > 0` and `0 < sin(γ (x - x₀))`. -/
theorem exp_liouvilleSin {γ x₀ x : ℝ} (hγ : 0 < γ) (hsin : 0 < Real.sin (γ * (x - x₀))) :
    Real.exp (liouvilleSin γ x₀ x) = γ / Real.sin (γ * (x - x₀)) :=
  Real.exp_log (div_pos hγ hsin)

/-- Exponential evaluation of `liouvilleZero` for `x > x₀`. -/
theorem exp_liouvilleZero {x₀ x : ℝ} (hx : x₀ < x) :
    Real.exp (liouvilleZero x₀ x) = 1 / (x - x₀) :=
  Real.exp_log (one_div_pos.mpr (sub_pos.mpr hx))

/-- First derivative of `liouvilleSinh α x₀` for `α > 0` and `x > x₀`. -/
theorem hasDerivAt_liouvilleSinh {α x₀ x : ℝ} (hα : 0 < α) (hx : x₀ < x) :
    HasDerivAt (liouvilleSinh α x₀)
      (-α * Real.cosh (α * (x - x₀)) / Real.sinh (α * (x - x₀))) x := by
  have hsinh : Real.sinh (α * (x - x₀)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hx))).ne'
  have harg : HasDerivAt (fun y ↦ α * (y - x₀)) α x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul α
  have hnum := (hasDerivAt_const x α).fun_div harg.sinh hsinh
  have hlog := hnum.log (div_ne_zero hα.ne' hsinh)
  rw [liouvilleSinh_def]
  convert hlog using 1
  field_simp [hα.ne', hsinh]; ring

/-- Second-order Liouville / Toda ODE `f'' = exp(2 f)` for `liouvilleSinh`. -/
theorem hasDerivAt_deriv_liouvilleSinh {α x₀ x : ℝ} (hα : 0 < α) (hx : x₀ < x) :
    HasDerivAt (deriv (liouvilleSinh α x₀)) (Real.exp (2 * liouvilleSinh α x₀ x)) x := by
  have hev : deriv (liouvilleSinh α x₀) =ᶠ[𝓝 x]
      fun y ↦ -α * Real.cosh (α * (y - x₀)) / Real.sinh (α * (y - x₀)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_liouvilleSinh hα hy).deriv
  rw [hev.hasDerivAt_iff]
  have hsinh : Real.sinh (α * (x - x₀)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hα (sub_pos.mpr hx))).ne'
  have harg : HasDerivAt (fun y ↦ α * (y - x₀)) α x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul α
  have hquot := (harg.cosh.const_mul (-α)).fun_div harg.sinh hsinh
  convert hquot using 1
  rw [show 2 * liouvilleSinh α x₀ x = liouvilleSinh α x₀ x + liouvilleSinh α x₀ x by ring,
    Real.exp_add, exp_liouvilleSinh hα hx]
  have hsq : Real.cosh (α * (x - x₀)) ^ 2 = Real.sinh (α * (x - x₀)) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (α * (x - x₀))]
  field_simp [hsinh]
  rw [hsq]
  ring

/-- First derivative of `liouvilleSin γ x₀` for `γ > 0` and `0 < sin(γ (x - x₀))`. -/
theorem hasDerivAt_liouvilleSin {γ x₀ x : ℝ} (hγ : 0 < γ)
    (hsin : 0 < Real.sin (γ * (x - x₀))) :
    HasDerivAt (liouvilleSin γ x₀)
      (-γ * Real.cos (γ * (x - x₀)) / Real.sin (γ * (x - x₀))) x := by
  have harg : HasDerivAt (fun y ↦ γ * (y - x₀)) γ x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul γ
  have hlog := ((hasDerivAt_const x γ).fun_div harg.sin hsin.ne').log
    (div_ne_zero hγ.ne' hsin.ne')
  rw [liouvilleSin_def]
  convert hlog using 1
  field_simp [hγ.ne', hsin.ne']; ring

/-- Second-order Liouville / Toda ODE `f'' = exp(2 f)` for `liouvilleSin`. -/
theorem hasDerivAt_deriv_liouvilleSin {γ x₀ x : ℝ} (hγ : 0 < γ)
    (hsin : 0 < Real.sin (γ * (x - x₀))) :
    HasDerivAt (deriv (liouvilleSin γ x₀)) (Real.exp (2 * liouvilleSin γ x₀ x)) x := by
  have hcont : Continuous fun y ↦ Real.sin (γ * (y - x₀)) := by fun_prop
  have hev : deriv (liouvilleSin γ x₀) =ᶠ[𝓝 x]
      fun y ↦ -γ * Real.cos (γ * (y - x₀)) / Real.sin (γ * (y - x₀)) := by
    filter_upwards [hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hsin)] with y hy
    exact (hasDerivAt_liouvilleSin hγ hy).deriv
  rw [hev.hasDerivAt_iff]
  have harg : HasDerivAt (fun y ↦ γ * (y - x₀)) γ x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul γ
  have hquot := (harg.cos.const_mul (-γ)).fun_div harg.sin hsin.ne'
  convert hquot using 1
  rw [show 2 * liouvilleSin γ x₀ x = liouvilleSin γ x₀ x + liouvilleSin γ x₀ x by ring,
    Real.exp_add, exp_liouvilleSin hγ hsin]
  have hsq : Real.cos (γ * (x - x₀)) ^ 2 = 1 - Real.sin (γ * (x - x₀)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (γ * (x - x₀))]
  field_simp [hsin.ne']
  rw [hsq]
  ring

/-- First derivative of `liouvilleZero x₀` for `x > x₀`. -/
theorem hasDerivAt_liouvilleZero {x₀ x : ℝ} (hx : x₀ < x) :
    HasDerivAt (liouvilleZero x₀) (-(1 / (x - x₀))) x := by
  have hsub : x - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
  have hnum := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).sub_const x₀) hsub
  have hlog := hnum.log (one_div_ne_zero hsub)
  rw [liouvilleZero_def]
  convert hlog using 1
  field_simp [hsub]; ring

/-- Second-order Liouville / Toda ODE `f'' = exp(2 f)` for `liouvilleZero`. -/
theorem hasDerivAt_deriv_liouvilleZero {x₀ x : ℝ} (hx : x₀ < x) :
    HasDerivAt (deriv (liouvilleZero x₀)) (Real.exp (2 * liouvilleZero x₀ x)) x := by
  have hev : deriv (liouvilleZero x₀) =ᶠ[𝓝 x] fun y ↦ -(1 / (y - x₀)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_liouvilleZero hy).deriv
  rw [hev.hasDerivAt_iff]
  have hsub : x - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
  have hinv := ((hasDerivAt_const x (-1 : ℝ)).fun_div ((hasDerivAt_id' x).sub_const x₀) hsub)
  convert hinv using 1
  · ext y; ring
  · rw [show 2 * liouvilleZero x₀ x = liouvilleZero x₀ x + liouvilleZero x₀ x by ring,
      Real.exp_add, exp_liouvilleZero hx]
    field_simp [hsub]; ring

/-- Algebraic simplification `c / φ₁(x) = x (x + c) / c` (`arXiv:2509.11797v3`, line 680). -/
theorem div_phiBetaReal_one {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (hxc : x + c ≠ 0) :
    c / phiBetaReal c 1 x = x * (x + c) / c := by
  rw [phiBetaReal_apply, one_mul]; field_simp [hc, hx, hxc]; ring

/-- Limit `(α / sinh(α x)) * (x (x + c) / c) → 1` as `x → 0` (`arXiv:2509.11797v3`, line 685). -/
theorem tendsto_sinh_factor_mul_div_zero {c α : ℝ} (hc : c ≠ 0) (hα : α ≠ 0) :
    Filter.Tendsto (fun x : ℝ ↦ (α / Real.sinh (α * x)) * (x * (x + c) / c))
      (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.sinh (α * x)) α 0 := by
    simpa only [mul_zero, Real.cosh_zero, one_mul, mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).const_mul α).sinh
  have hsl : Filter.Tendsto (fun x : ℝ ↦ Real.sinh (α * x) / x) (𝓝[≠] 0) (𝓝 α) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field]
  have hinv : Filter.Tendsto (fun x : ℝ ↦ α * x / Real.sinh (α * x)) (𝓝[≠] 0) (𝓝 1) := by
    have hq := (tendsto_const_nhds (x := α)).div hsl hα
    rw [div_self hα] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (_ : x ≠ 0)
    simp [div_div_eq_mul_div, mul_comm α x]
  have hlin : Filter.Tendsto (fun x : ℝ ↦ (x + c) / c) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x + c) / c) 0 := by fun_prop
    simpa [hc] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hmul : Filter.Tendsto (fun x : ℝ ↦ (α * x / Real.sinh (α * x)) * ((x + c) / c))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using hinv.mul hlin
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (_ : x ≠ 0)
  ring

/-! ### 2. Removable-singularity factors, `tildeBeta`, and bulk free energy -/

private lemma sinc_hasDerivAt_zero {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 1)
    (hfg : ∀ y, HasDerivAt f (g y) y) (hg_zero : HasDerivAt g 0 0) :
    HasDerivAt (fun y : ℝ ↦ if y = 0 then 1 else f y / y) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_l : ∀ᶠ y in 𝓝[≠] (0 : ℝ), HasDerivAt (fun z ↦ f z - z) (g y - 1) y :=
    Filter.Eventually.of_forall fun y ↦ (hfg y).fun_sub (hasDerivAt_id' y)
  have hg_l : ∀ᶠ y in 𝓝[≠] (0 : ℝ), HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y :=
    Filter.Eventually.of_forall fun y ↦ by simpa using hasDerivAt_pow 2 y
  have hg' : ∀ᶠ y in 𝓝[≠] (0 : ℝ), (2 * y : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    exact mul_ne_zero two_ne_zero hy
  have hf_t : Filter.Tendsto (fun z : ℝ ↦ f z - z) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ f z - z) 0 :=
      (hfg 0).continuousAt.sub continuousAt_id
    simpa [hf0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hg_t : Filter.Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hdiv : Filter.Tendsto (fun y : ℝ ↦ (g y - 1) / (2 * y)) (𝓝[≠] 0) (𝓝 0) := by
    have hsl : Filter.Tendsto (fun y : ℝ ↦ (g y - 1) / y) (𝓝[≠] 0) (𝓝 0) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hg_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [slope_def_field, hg0]
    simpa [div_div, mul_comm] using hsl.div_const 2
  refine (HasDerivAt.lhopital_zero_nhdsNE hf_l hg_l hg' hf_t hg_t hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
  simp only [slope_def_field, hy, ↓reduceIte, sub_zero]
  field_simp [hy]

private lemma sinc_hasDerivAt_deriv_zero {f g : ℝ → ℝ} {s : ℝ} (hf0 : f 0 = 0)
    (hg0 : g 0 = 1) (hfg : ∀ y, HasDerivAt f (g y) y) (hgf : ∀ y, HasDerivAt g (s * f y) y)
    (hg_zero : HasDerivAt g 0 0) :
    HasDerivAt (deriv fun y : ℝ ↦ if y = 0 then 1 else f y / y) (s / 3) 0 := by
  let h : ℝ → ℝ := fun y ↦ if y = 0 then 1 else f y / y
  have hd0 : deriv h 0 = 0 := (sinc_hasDerivAt_zero hf0 hg0 hfg hg_zero).deriv
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_l : ∀ᶠ y in 𝓝[≠] (0 : ℝ), HasDerivAt (fun z ↦ z * g z - f z) (s * (y * f y)) y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have h1 := ((hasDerivAt_id' y).fun_mul (hgf y)).fun_sub (hfg y)
    convert h1 using 1
    ring
  have hg_l : ∀ᶠ y in 𝓝[≠] (0 : ℝ), HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * y ^ 2) y :=
    Filter.Eventually.of_forall fun y ↦ by simpa using hasDerivAt_pow 3 y
  have hg' : ∀ᶠ y in 𝓝[≠] (0 : ℝ), (3 * y ^ 2 : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  have hf_t : Filter.Tendsto (fun z : ℝ ↦ z * g z - f z) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z * g z - f z) 0 :=
      (continuousAt_id.mul (hgf 0).continuousAt).sub (hfg 0).continuousAt
    simpa [hf0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hg_t : Filter.Tendsto (fun z : ℝ ↦ z ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ 3) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hdiv : Filter.Tendsto (fun y : ℝ ↦ (s * (y * f y)) / (3 * y ^ 2))
      (𝓝[≠] 0) (𝓝 (s / 3)) := by
    have hsl : Filter.Tendsto (fun y : ℝ ↦ f y / y) (𝓝[≠] 0) (𝓝 1) := by
      have h0 : Filter.Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 1) := by
        simpa only [hg0] using hasDerivAt_iff_tendsto_slope.mp (hfg 0)
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [slope_def_field, hf0]
    have hmul : Filter.Tendsto (fun y : ℝ ↦ s * (f y / y) / 3) (𝓝[≠] 0) (𝓝 (s / 3)) := by
      simpa only [mul_one] using (hsl.const_mul s).div_const 3
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    field_simp [hy]
  refine (HasDerivAt.lhopital_zero_nhdsNE hf_l hg_l hg' hf_t hg_t hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
  have hev : h =ᶠ[𝓝 y] fun z ↦ f z / z := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    simp [h, hz]
  have hdy : deriv h y = (y * g y - f y) / y ^ 2 := by
    rw [hev.deriv_eq, ((hfg y).fun_div (hasDerivAt_id' y) hy).deriv]
    ring
  rw [slope_def_field, hdy, hd0, sub_zero, sub_zero]
  field_simp [hy]

/-- Removable-singularity hyperbolic factor `sinh(y) / y` extended by `1` at `y = 0`. -/
noncomputable def sincSinh (y : ℝ) : ℝ :=
  if y = 0 then 1 else Real.sinh y / y

/-- Unapplied unfolding identity for `sincSinh`. -/
theorem sincSinh_def :
    sincSinh = fun y ↦ if y = 0 then 1 else Real.sinh y / y := by rfl

/-- Pointwise evaluation of `sincSinh`. -/
@[simp, grind =]
theorem sincSinh_apply (y : ℝ) :
    sincSinh y = if y = 0 then 1 else Real.sinh y / y := by rfl

/-- Value of `sincSinh` at `0`. -/
theorem sincSinh_zero : sincSinh 0 = 1 := by simp

/-- Value of `sincSinh` away from `0`. -/
theorem sincSinh_of_ne_zero {y : ℝ} (hy : y ≠ 0) : sincSinh y = Real.sinh y / y := by simp [hy]

/-- `sincSinh` is an even function. -/
theorem sincSinh_neg (y : ℝ) : sincSinh (-y) = sincSinh y := by
  by_cases hy : y = 0
  · simp [hy]
  · simp [sincSinh_apply, hy, Real.sinh_neg, div_neg, neg_div]

/-- `sincSinh` is strictly positive everywhere on `ℝ`. -/
theorem sincSinh_pos (y : ℝ) : 0 < sincSinh y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [sincSinh_of_ne_zero hy.ne]
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hy) hy
  · simp [sincSinh_apply]
  · rw [sincSinh_of_ne_zero hy.ne']
    exact div_pos (Real.sinh_pos_iff.mpr hy) hy

/-- First derivative of `sincSinh` at `0` vanishes. -/
theorem hasDerivAt_sincSinh_zero : HasDerivAt sincSinh 0 0 := by
  simpa [sincSinh_def] using sinc_hasDerivAt_zero Real.sinh_zero Real.cosh_zero
    Real.hasDerivAt_sinh (by simpa using Real.hasDerivAt_cosh 0)

/-- `sincSinh` is differentiable everywhere on `ℝ`. -/
theorem differentiable_sincSinh : Differentiable ℝ sincSinh := fun y ↦ by
  by_cases hy : y = 0
  · subst hy; exact hasDerivAt_sincSinh_zero.differentiableAt
  · have hev : sincSinh =ᶠ[𝓝 y] fun z ↦ Real.sinh z / z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact sincSinh_of_ne_zero hz
    exact ((Real.hasDerivAt_sinh y).fun_div (hasDerivAt_id' y) hy).differentiableAt
      |>.congr_of_eventuallyEq hev

/-- `sincSinh` is continuous on `ℝ`. -/
theorem continuous_sincSinh : Continuous sincSinh :=
  differentiable_sincSinh.continuous

/-- Second derivative of `sincSinh` at `0` equals `1 / 3`. -/
theorem hasDerivAt_deriv_sincSinh_zero : HasDerivAt (deriv sincSinh) (1 / 3) 0 := by
  simpa [sincSinh_def] using sinc_hasDerivAt_deriv_zero (s := (1 : ℝ)) Real.sinh_zero
    Real.cosh_zero Real.hasDerivAt_sinh (fun y ↦ by simpa using Real.hasDerivAt_cosh y)
    (by simpa using Real.hasDerivAt_cosh 0)

/-- Removable-singularity trigonometric factor `sin(y) / y` extended by `1` at `y = 0`. -/
noncomputable def sincSin (y : ℝ) : ℝ :=
  if y = 0 then 1 else Real.sin y / y

/-- Unapplied unfolding identity for `sincSin`. -/
theorem sincSin_def :
    sincSin = fun y ↦ if y = 0 then 1 else Real.sin y / y := by rfl

/-- Pointwise evaluation of `sincSin`. -/
@[simp, grind =]
theorem sincSin_apply (y : ℝ) :
    sincSin y = if y = 0 then 1 else Real.sin y / y := by rfl

/-- Identification of `sincSin` with Mathlib's `Real.sinc`. -/
theorem sincSin_eq_real_sinc : sincSin = Real.sinc := by
  ext y
  rw [sincSin_apply, Real.sinc_apply]

/-- Value of `sincSin` at `0`. -/
theorem sincSin_zero : sincSin 0 = 1 := by simp

/-- Value of `sincSin` away from `0`. -/
theorem sincSin_of_ne_zero {y : ℝ} (hy : y ≠ 0) : sincSin y = Real.sin y / y := by simp [hy]

/-- `sincSin` is an even function. -/
theorem sincSin_neg (y : ℝ) : sincSin (-y) = sincSin y := by
  rw [sincSin_eq_real_sinc, Real.sinc_neg]

/-- `sincSin` is continuous on `ℝ`. -/
theorem continuous_sincSin : Continuous sincSin := by
  rw [sincSin_eq_real_sinc]
  exact Real.continuous_sinc

/-- First derivative of `sincSin` at `0` vanishes. -/
theorem hasDerivAt_sincSin_zero : HasDerivAt sincSin 0 0 := by
  simpa [sincSin_def] using sinc_hasDerivAt_zero Real.sin_zero Real.cos_zero
    Real.hasDerivAt_sin (by simpa using Real.hasDerivAt_cos 0)

/-- `sincSin` is differentiable everywhere on `ℝ`. -/
theorem differentiable_sincSin : Differentiable ℝ sincSin := fun y ↦ by
  by_cases hy : y = 0
  · subst hy; exact hasDerivAt_sincSin_zero.differentiableAt
  · have hev : sincSin =ᶠ[𝓝 y] fun z ↦ Real.sin z / z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact sincSin_of_ne_zero hz
    exact ((Real.hasDerivAt_sin y).fun_div (hasDerivAt_id y) hy).differentiableAt
      |>.congr_of_eventuallyEq hev

/-- Second derivative of `sincSin` at `0` equals `-1 / 3`. -/
theorem hasDerivAt_deriv_sincSin_zero : HasDerivAt (deriv sincSin) (-1 / 3) 0 := by
  simpa [sincSin_def] using sinc_hasDerivAt_deriv_zero Real.sin_zero Real.cos_zero
    Real.hasDerivAt_sin (fun y ↦ by simpa using Real.hasDerivAt_cos y)
    (by simpa using Real.hasDerivAt_cos 0)

/-- Aspect-dependent effective parameter `\tilde\beta` (`arXiv:2509.11797v3`, line 722). -/
def tildeBeta (d : ℕ) (β : ℝ) : ℝ :=
  if 1 < d then 0 else if d = 1 then 3 * β else 3 * β * (β - 2)

/-- Unapplied unfolding identity for `tildeBeta`. -/
theorem tildeBeta_def (d : ℕ) :
    tildeBeta d = fun β ↦ if 1 < d then 0 else if d = 1 then 3 * β else 3 * β * (β - 2) := by rfl

/-- Pointwise evaluation of `tildeBeta`. -/
@[simp, grind =]
theorem tildeBeta_apply (d : ℕ) (β : ℝ) :
    tildeBeta d β = if 1 < d then 0 else if d = 1 then 3 * β else 3 * β * (β - 2) := by rfl

/-- `tildeBeta` vanishes whenever `1 < d`. -/
theorem tildeBeta_of_one_lt {d : ℕ} (hd : 1 < d) (β : ℝ) : tildeBeta d β = 0 := by simp [hd]

/-- `tildeBeta 1 β = 3 * β`. -/
theorem tildeBeta_one (β : ℝ) : tildeBeta 1 β = 3 * β := by simp

/-- `tildeBeta 0 β = 3 * β * (β - 2)`. -/
theorem tildeBeta_zero (β : ℝ) : tildeBeta 0 β = 3 * β * (β - 2) := by simp

/-- Scaled dimensionless bulk free energy `\tilde F(\tilde x)` (`arXiv:2509.11797v3`, line 732). -/
noncomputable def tildeFreeEnergy (tBeta x : ℝ) : ℝ :=
  Real.log
    ((if 0 < tBeta then sincSinh (Real.sqrt tBeta * x)
      else if tBeta = 0 then 1
      else sincSin (Real.sqrt (-tBeta) * x)) / (1 + x))

/-- Unapplied unfolding identity for `tildeFreeEnergy`. -/
theorem tildeFreeEnergy_def (tBeta : ℝ) :
    tildeFreeEnergy tBeta = fun x ↦
      Real.log
        ((if 0 < tBeta then sincSinh (Real.sqrt tBeta * x)
          else if tBeta = 0 then 1
          else sincSin (Real.sqrt (-tBeta) * x)) / (1 + x)) := by rfl

/-- Pointwise evaluation of `tildeFreeEnergy`. -/
@[simp, grind =]
theorem tildeFreeEnergy_apply (tBeta x : ℝ) :
    tildeFreeEnergy tBeta x =
      Real.log
        ((if 0 < tBeta then sincSinh (Real.sqrt tBeta * x)
          else if tBeta = 0 then 1
          else sincSin (Real.sqrt (-tBeta) * x)) / (1 + x)) := by rfl

/-- Branch formula for `tildeFreeEnergy` when `0 < tBeta`. -/
theorem tildeFreeEnergy_of_pos {tBeta : ℝ} (ht : 0 < tBeta) (x : ℝ) :
    tildeFreeEnergy tBeta x = Real.log (sincSinh (Real.sqrt tBeta * x) / (1 + x)) := by simp [ht]

/-- Branch formula for `tildeFreeEnergy` when `tBeta = 0`. -/
theorem tildeFreeEnergy_zero_param (x : ℝ) :
    tildeFreeEnergy 0 x = Real.log (1 / (1 + x)) := by simp

/-- Branch formula for `tildeFreeEnergy` when `tBeta < 0`. -/
theorem tildeFreeEnergy_of_neg {tBeta : ℝ} (ht : tBeta < 0) (x : ℝ) :
    tildeFreeEnergy tBeta x = Real.log (sincSin (Real.sqrt (-tBeta) * x) / (1 + x)) := by
  simp [not_lt.mpr ht.le, ht.ne]

/-- Exact evaluation `tildeFreeEnergy tBeta 0 = 0` for every `tBeta : ℝ`. -/
theorem tildeFreeEnergy_at_zero (tBeta : ℝ) : tildeFreeEnergy tBeta 0 = 0 := by
  rw [tildeFreeEnergy_apply]
  split_ifs <;> simp

/-- Infinite-lattice bulk free energy `F(x) = k_B * T * tildeFreeEnergy tBeta (x / c)`. -/
noncomputable def bulkFreeEnergy (kB T c tBeta x : ℝ) : ℝ :=
  kB * T * tildeFreeEnergy tBeta (x / c)

/-- Unapplied unfolding identity for `bulkFreeEnergy`. -/
theorem bulkFreeEnergy_def (kB T c tBeta : ℝ) :
    bulkFreeEnergy kB T c tBeta = fun x ↦ kB * T * tildeFreeEnergy tBeta (x / c) := by rfl

/-- Pointwise evaluation of `bulkFreeEnergy`. -/
@[simp, grind =]
theorem bulkFreeEnergy_apply (kB T c tBeta x : ℝ) :
    bulkFreeEnergy kB T c tBeta x = kB * T * tildeFreeEnergy tBeta (x / c) := by rfl

/-- Bulk free energy vanishes at `x = 0` (`arXiv:2509.11797v3`, lines 687 and 694). -/
theorem bulkFreeEnergy_at_zero (kB T c tBeta : ℝ) :
    bulkFreeEnergy kB T c tBeta 0 = 0 := by
  rw [bulkFreeEnergy_apply, zero_div, tildeFreeEnergy_at_zero, mul_zero]

/-- For `1 < d`, `bulkFreeEnergy kB T c (tildeBeta d β) x = kB * T * ln(c / (x + c))`
(`arXiv:2509.11797v3`, line 712). -/
theorem bulkFreeEnergy_eq_of_one_lt_dist {d : ℕ} (hd : 1 < d) {kB T c β x : ℝ} (hc : c ≠ 0) :
    bulkFreeEnergy kB T c (tildeBeta d β) x = kB * T * Real.log (c / (x + c)) := by
  rw [bulkFreeEnergy_apply, tildeBeta_of_one_lt hd, tildeFreeEnergy_zero_param]
  congr 2; field_simp [hc]; ring

/-- For `tBeta > 0`, `bulkFreeEnergy` splits into boundary `sincSinh` and bulk `c / (x + c)`
logarithms (`arXiv:2509.11797v3`, line 716). -/
theorem bulkFreeEnergy_eq_of_pos {kB T c tBeta x : ℝ} (hc : 0 < c) (ht : 0 < tBeta)
    (hx : 0 ≤ x) :
    bulkFreeEnergy kB T c tBeta x =
      kB * T * (Real.log (sincSinh (Real.sqrt tBeta / c * x)) + Real.log (c / (x + c))) := by
  rw [bulkFreeEnergy_apply, tildeFreeEnergy_of_pos ht]
  have hxc : 0 < x + c := add_pos_of_nonneg_of_pos hx hc
  have hdiv : sincSinh (Real.sqrt tBeta * (x / c)) / (1 + x / c) =
      sincSinh (Real.sqrt tBeta / c * x) * (c / (x + c)) := by
    rw [show Real.sqrt tBeta * (x / c) = Real.sqrt tBeta / c * x by ring]
    field_simp [hc.ne', hxc.ne']
    ring
  rw [hdiv, Real.log_mul (sincSinh_pos _).ne' (div_pos hc hxc).ne']

/-- Link between `bulkFreeEnergy` and `liouvilleSinh` via `phiBetaReal`
(`arXiv:2509.11797v3`, line 680). -/
theorem neg_bulkFreeEnergy_div_eq_liouvilleSinh {kB T c tBeta x : ℝ} (hkB : kB ≠ 0)
    (hT : T ≠ 0) (hc : 0 < c) (ht : 0 < tBeta) (hx : 0 < x) :
    -bulkFreeEnergy kB T c tBeta x / (kB * T) =
      Real.log (Real.exp (liouvilleSinh (Real.sqrt tBeta / c) 0 x) * (c / phiBetaReal c 1 x)) := by
  have hα : 0 < Real.sqrt tBeta / c := div_pos (Real.sqrt_pos.mpr ht) hc
  have hxc : x + c ≠ 0 := (add_pos hx hc).ne'
  rw [bulkFreeEnergy_eq_of_pos hc ht hx.le, exp_liouvilleSinh hα hx,
    div_phiBetaReal_one hc.ne' hx.ne' hxc, sincSinh_of_ne_zero (mul_ne_zero hα.ne' hx.ne')]
  have hsinh : 0 < Real.sinh (Real.sqrt tBeta / c * x) := Real.sinh_pos_iff.mpr (mul_pos hα hx)
  have h1 : 0 < Real.sinh (Real.sqrt tBeta / c * x) / (Real.sqrt tBeta / c * x) :=
    div_pos hsinh (mul_pos hα hx)
  have h2 : 0 < c / (x + c) := div_pos hc (add_pos hx hc)
  have hinv : Real.sqrt tBeta / c / Real.sinh (Real.sqrt tBeta / c * (x - 0)) *
      (x * (x + c) / c) =
      (Real.sinh (Real.sqrt tBeta / c * x) / (Real.sqrt tBeta / c * x) * (c / (x + c)))⁻¹ := by
    rw [sub_zero]; field_simp [hα.ne', hc.ne', hx.ne', hxc, hsinh.ne']
  rw [hinv, Real.log_inv, Real.log_mul h1.ne' h2.ne']
  field_simp [hkB, hT]

/-! ### 3. Taylor expansion at `x = 0` and agreement with Appendix C.2 cumulants -/

private noncomputable def tildeSincFactor (tBeta x : ℝ) : ℝ :=
  if 0 < tBeta then sincSinh (Real.sqrt tBeta * x)
  else if tBeta = 0 then 1
  else sincSin (Real.sqrt (-tBeta) * x)

private lemma tildeSincFactor_zero (tBeta : ℝ) : tildeSincFactor tBeta 0 = 1 := by
  simp only [tildeSincFactor]
  split_ifs <;> simp

private lemma tildeSincFactor_pos_nhds (tBeta : ℝ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 < tildeSincFactor tBeta x := by
  by_cases hpos : 0 < tBeta
  · exact Filter.Eventually.of_forall fun x ↦ by
      simp only [tildeSincFactor, hpos, ↓reduceIte, sincSinh_pos]
  · by_cases hz : tBeta = 0
    · exact Filter.Eventually.of_forall fun x ↦ by simp [tildeSincFactor, hz]
    · have hcont : Continuous fun x : ℝ ↦ Real.sqrt (-tBeta) * x := by fun_prop
      have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |Real.sqrt (-tBeta) * x| < Real.pi :=
        hcont.continuousAt.eventually
          ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using Real.pi_pos))
      filter_upwards [hev] with x hx
      simp only [tildeSincFactor, hpos, ↓reduceIte, hz, sincSin_eq_real_sinc]
      exact Real.sinc_pos hx

private lemma hasDerivAt_scale_zero {f : ℝ → ℝ} (hf0 : HasDerivAt f 0 0) (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ f (a * x)) 0 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hf_at : HasDerivAt f 0 (a * 0) := by simpa only [mul_zero] using hf0
  simpa [Function.comp_def] using hf_at.comp 0 hlin

private lemma hasDerivAt_deriv_scale_zero {f : ℝ → ℝ} {c₂ : ℝ} (hdiff : Differentiable ℝ f)
    (hf2 : HasDerivAt (deriv f) c₂ 0) (a : ℝ) :
    HasDerivAt (deriv fun x : ℝ ↦ f (a * x)) (a ^ 2 * c₂) 0 := by
  have hderiv : (deriv fun x : ℝ ↦ f (a * x)) = fun x ↦ a * deriv f (a * x) := by
    ext x
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
    have hcomp : HasDerivAt (fun y ↦ f (a * y)) (deriv f (a * x) * a) x :=
      (hdiff (a * x)).hasDerivAt.comp x hlin
    rw [hcomp.deriv, mul_comm]
  rw [hderiv]
  have hlin0 : HasDerivAt (fun x : ℝ ↦ a * x) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hf2_at : HasDerivAt (deriv f) c₂ (a * 0) := by simpa only [mul_zero] using hf2
  have hcomp : HasDerivAt (fun x : ℝ ↦ a * deriv f (a * x)) (a * (c₂ * a)) 0 :=
    (hf2_at.comp 0 hlin0).const_mul a
  convert hcomp using 1
  ring

private lemma hasDerivAt_tildeSincFactor_zero (tBeta : ℝ) :
    HasDerivAt (tildeSincFactor tBeta) 0 0 := by
  by_cases hpos : 0 < tBeta
  · rw [show tildeSincFactor tBeta = fun x ↦ sincSinh (Real.sqrt tBeta * x) from
      funext fun x ↦ by simp [tildeSincFactor, hpos]]
    exact hasDerivAt_scale_zero hasDerivAt_sincSinh_zero _
  · by_cases hz : tBeta = 0
    · rw [show tildeSincFactor tBeta = fun _ ↦ 1 from
        funext fun x ↦ by simp [tildeSincFactor, hz]]
      exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · rw [show tildeSincFactor tBeta = fun x ↦ sincSin (Real.sqrt (-tBeta) * x) from
        funext fun x ↦ by simp [tildeSincFactor, hpos, hz]]
      exact hasDerivAt_scale_zero hasDerivAt_sincSin_zero _

private lemma differentiable_tildeSincFactor (tBeta : ℝ) :
    Differentiable ℝ (tildeSincFactor tBeta) := by
  by_cases hpos : 0 < tBeta
  · rw [show tildeSincFactor tBeta = fun x ↦ sincSinh (Real.sqrt tBeta * x) from
      funext fun x ↦ by simp [tildeSincFactor, hpos]]
    exact differentiable_sincSinh.comp (differentiable_id.const_mul _)
  · by_cases hz : tBeta = 0
    · rw [show tildeSincFactor tBeta = fun _ ↦ 1 from
        funext fun x ↦ by simp [tildeSincFactor, hz]]
      exact differentiable_const 1
    · rw [show tildeSincFactor tBeta = fun x ↦ sincSin (Real.sqrt (-tBeta) * x) from
        funext fun x ↦ by simp [tildeSincFactor, hpos, hz]]
      exact differentiable_sincSin.comp (differentiable_id.const_mul _)

private lemma hasDerivAt_deriv_tildeSincFactor_zero (tBeta : ℝ) :
    HasDerivAt (deriv (tildeSincFactor tBeta)) (tBeta / 3) 0 := by
  by_cases hpos : 0 < tBeta
  · rw [show tildeSincFactor tBeta = fun x ↦ sincSinh (Real.sqrt tBeta * x) from
      funext fun x ↦ by simp [tildeSincFactor, hpos]]
    convert hasDerivAt_deriv_scale_zero differentiable_sincSinh hasDerivAt_deriv_sincSinh_zero
      (Real.sqrt tBeta) using 1
    rw [Real.sq_sqrt hpos.le]; ring
  · by_cases hz : tBeta = 0
    · subst hz
      rw [show tildeSincFactor 0 = fun _ ↦ 1 from funext fun x ↦ by simp [tildeSincFactor],
        deriv_const', zero_div]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hneg : tBeta < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
      rw [show tildeSincFactor tBeta = fun x ↦ sincSin (Real.sqrt (-tBeta) * x) from
        funext fun x ↦ by simp [tildeSincFactor, hpos, hz]]
      convert hasDerivAt_deriv_scale_zero differentiable_sincSin hasDerivAt_deriv_sincSin_zero
        (Real.sqrt (-tBeta)) using 1
      rw [Real.sq_sqrt (neg_pos.mpr hneg).le]; ring

private lemma tildeFreeEnergy_eventuallyEq_sub_log (tBeta : ℝ) :
    tildeFreeEnergy tBeta =ᶠ[𝓝 0]
      fun x ↦ Real.log (tildeSincFactor tBeta x) - Real.log (1 + x) := by
  have h1x : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + x :=
    (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  filter_upwards [tildeSincFactor_pos_nhds tBeta, h1x] with x hx1 hx2
  rw [tildeFreeEnergy_apply]
  exact Real.log_div hx1.ne' hx2.ne'

/-- Continuity of `tildeFreeEnergy tBeta` at `x = 0` for every `tBeta : ℝ`. -/
theorem continuousAt_tildeFreeEnergy_zero (tBeta : ℝ) :
    ContinuousAt (tildeFreeEnergy tBeta) 0 := by
  rw [continuousAt_congr (tildeFreeEnergy_eventuallyEq_sub_log tBeta)]
  have hc1 : ContinuousAt (fun x ↦ Real.log (tildeSincFactor tBeta x)) 0 :=
    (differentiable_tildeSincFactor tBeta 0).continuousAt.log (by simp [tildeSincFactor_zero])
  have hc2 : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 0 :=
    (continuous_const.add continuous_id).continuousAt.log (by norm_num)
  exact hc1.sub hc2

/-- Limit `tildeFreeEnergy tBeta x → 0` as `x → 0`, `x ≠ 0`. -/
theorem tendsto_tildeFreeEnergy_zero (tBeta : ℝ) :
    Filter.Tendsto (tildeFreeEnergy tBeta) (𝓝[≠] 0) (𝓝 0) := by
  simpa [tildeFreeEnergy_at_zero] using
    (continuousAt_tildeFreeEnergy_zero tBeta).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

/-- First derivative of `tildeFreeEnergy tBeta` at `x = 0` equals `-1` for every `tBeta : ℝ`. -/
theorem hasDerivAt_tildeFreeEnergy_zero (tBeta : ℝ) :
    HasDerivAt (tildeFreeEnergy tBeta) (-1) 0 := by
  rw [(tildeFreeEnergy_eventuallyEq_sub_log tBeta).hasDerivAt_iff]
  have hd1 := (hasDerivAt_tildeSincFactor_zero tBeta).log (by simp [tildeSincFactor_zero])
  have hd2 := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
  simpa [tildeSincFactor_zero] using hd1.fun_sub hd2

/-- `deriv (tildeFreeEnergy tBeta) 0 = -1` for every `tBeta : ℝ`. -/
theorem deriv_tildeFreeEnergy_zero (tBeta : ℝ) :
    deriv (tildeFreeEnergy tBeta) 0 = -1 :=
  (hasDerivAt_tildeFreeEnergy_zero tBeta).deriv

/-- Second derivative of `tildeFreeEnergy tBeta` at `x = 0` equals `1 + tBeta / 3` for every
`tBeta : ℝ` (`arXiv:2509.11797v3`, line 694). -/
theorem hasDerivAt_deriv_tildeFreeEnergy_zero (tBeta : ℝ) :
    HasDerivAt (deriv (tildeFreeEnergy tBeta)) (1 + tBeta / 3) 0 := by
  have h1x : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + x :=
    (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hev : deriv (tildeFreeEnergy tBeta) =ᶠ[𝓝 0]
      fun x ↦ deriv (tildeSincFactor tBeta) x / tildeSincFactor tBeta x - 1 / (1 + x) := by
    filter_upwards [(tildeFreeEnergy_eventuallyEq_sub_log tBeta).deriv,
      tildeSincFactor_pos_nhds tBeta, h1x] with x hdx hpos h1pos
    have hd1 := (differentiable_tildeSincFactor tBeta x).hasDerivAt.log hpos.ne'
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log h1pos.ne'
    rw [hdx, (hd1.fun_sub hd2).deriv]
  rw [hev.hasDerivAt_iff]
  have hq1 := (hasDerivAt_deriv_tildeSincFactor_zero tBeta).fun_div
    (hasDerivAt_tildeSincFactor_zero tBeta) (by simp [tildeSincFactor_zero])
  have hq2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div ((hasDerivAt_id' (0 : ℝ)).const_add 1)
    (by norm_num)
  convert hq1.fun_sub hq2 using 1
  rw [tildeSincFactor_zero]
  norm_num; ring

/-- `deriv (deriv (tildeFreeEnergy tBeta)) 0 = 1 + tBeta / 3` for every `tBeta : ℝ`. -/
theorem deriv_deriv_tildeFreeEnergy_zero (tBeta : ℝ) :
    deriv (deriv (tildeFreeEnergy tBeta)) 0 = 1 + tBeta / 3 :=
  (hasDerivAt_deriv_tildeFreeEnergy_zero tBeta).deriv

/-- Second-order Taylor expansion of `tildeFreeEnergy tBeta` at `x = 0`
(`arXiv:2509.11797v3`, line 690). -/
theorem tildeFreeEnergy_taylor_isLittleO_zero (tBeta : ℝ) :
    (fun x : ℝ ↦ tildeFreeEnergy tBeta x - (-x + (1 + tBeta / 3) / 2 * x ^ 2))
      =o[𝓝 0] fun x : ℝ ↦ x ^ 2 := by
  let r : ℝ → ℝ := fun x ↦ tildeFreeEnergy tBeta x - (-x + (1 + tBeta / 3) / 2 * x ^ 2)
  change r =o[𝓝 0] fun x : ℝ ↦ x ^ 2
  have h1x : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + x :=
    (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hdiff_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ (tildeFreeEnergy tBeta) x := by
    filter_upwards [(tildeFreeEnergy_eventuallyEq_sub_log tBeta).eventuallyEq_nhds,
      tildeSincFactor_pos_nhds tBeta, h1x] with x hfx hx1 hx2
    have hd1 := ((differentiable_tildeSincFactor tBeta x).log hx1.ne')
    have hd2 := ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log hx2.ne'
    exact (hd1.fun_sub hd2).congr_of_eventuallyEq hfx
  have hr_deriv : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt r (deriv (tildeFreeEnergy tBeta) x - (-1 + (1 + tBeta / 3) * x)) x := by
    filter_upwards [hdiff_ev.filter_mono nhdsWithin_le_nhds] with x hdx
    have hp : HasDerivAt (fun y : ℝ ↦ -y + (1 + tBeta / 3) / 2 * y ^ 2)
        (-1 + (1 + tBeta / 3) * x) x := by
      convert (hasDerivAt_id' x).neg.fun_add
        ((hasDerivAt_pow 2 x).const_mul ((1 + tBeta / 3) / 2)) using 1
      ring
    exact hdx.hasDerivAt.fun_sub hp
  have hg : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    Filter.Eventually.of_forall fun x ↦ by simpa using hasDerivAt_pow 2 x
  have hg' : ∀ᶠ x in 𝓝[≠] (0 : ℝ), (2 * x : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    exact mul_ne_zero two_ne_zero hx
  have hr0 : Filter.Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ -x + (1 + tBeta / 3) / 2 * x ^ 2) 0 := by fun_prop
    simpa [r] using (tendsto_tildeFreeEnergy_zero tBeta).sub
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hg0 : Filter.Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ y ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hdiv : Filter.Tendsto
      (fun x : ℝ ↦ (deriv (tildeFreeEnergy tBeta) x - (-1 + (1 + tBeta / 3) * x)) / (2 * x))
      (𝓝[≠] 0) (𝓝 0) := by
    have hsl : Filter.Tendsto (fun x : ℝ ↦ (deriv (tildeFreeEnergy tBeta) x + 1) / x)
        (𝓝[≠] 0) (𝓝 (1 + tBeta / 3)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp
        (hasDerivAt_deriv_tildeFreeEnergy_zero tBeta)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, deriv_tildeFreeEnergy_zero, sub_neg_eq_add]
    have hzero : Filter.Tendsto
        (fun x : ℝ ↦ ((deriv (tildeFreeEnergy tBeta) x + 1) / x - (1 + tBeta / 3)) / 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hsl.sub_const (1 + tBeta / 3)).div_const 2
    refine hzero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    field_simp [hx]; ring
  have hlim := HasDerivAt.lhopital_zero_nhdsNE hr_deriv hg hg' hr0 hg0 hdiv
  have hr_tend : Filter.Tendsto (fun x : ℝ ↦ r x / x ^ 2) (𝓝[≠] 0 ⊔ pure 0) (𝓝 0) := by
    refine Filter.tendsto_sup.mpr ⟨hlim, ?_⟩
    rw [Filter.tendsto_pure_left]
    intro s hs
    simpa [r, tildeFreeEnergy_at_zero] using mem_of_mem_nhds hs
  rw [nhdsNE_sup_pure] at hr_tend
  exact Asymptotics.isLittleO_of_tendsto
    (fun x hx ↦ by rw [sq_eq_zero_iff.mp hx]; simp [r]) hr_tend

/-- First derivative of `bulkFreeEnergy kB T c tBeta` at `x = 0` (`arXiv:2509.11797v3`, line 694).
-/
theorem hasDerivAt_bulkFreeEnergy_zero (kB T c tBeta : ℝ) :
    HasDerivAt (bulkFreeEnergy kB T c tBeta) (-(kB * T) / c) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).div_const c
  have houter : HasDerivAt (tildeFreeEnergy tBeta) (-1) ((0 : ℝ) / c) := by
    simpa [zero_div] using hasDerivAt_tildeFreeEnergy_zero tBeta
  have hcomp : HasDerivAt (fun x : ℝ ↦ kB * T * tildeFreeEnergy tBeta (x / c))
      (kB * T * (-1 * (1 / c))) 0 :=
    (houter.comp 0 hlin).const_mul (kB * T)
  rw [bulkFreeEnergy_def]
  convert hcomp using 1
  ring

/-- `deriv (bulkFreeEnergy kB T c tBeta) 0 / (kB * T) = -1 / c` (`arXiv:2509.11797v3`,
line 694). -/
theorem deriv_bulkFreeEnergy_div_zero {kB T c : ℝ} (tBeta : ℝ) (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hc : c ≠ 0) :
    deriv (bulkFreeEnergy kB T c tBeta) 0 / (kB * T) = -1 / c := by
  rw [(hasDerivAt_bulkFreeEnergy_zero kB T c tBeta).deriv]
  field_simp [hkB, hT, hc]

/-- Second derivative of `bulkFreeEnergy kB T c tBeta` at `x = 0` (`arXiv:2509.11797v3`,
line 694). -/
theorem hasDerivAt_deriv_bulkFreeEnergy_zero (kB T : ℝ) {c : ℝ} (tBeta : ℝ) (hc : c ≠ 0) :
    HasDerivAt (deriv (bulkFreeEnergy kB T c tBeta))
      ((kB * T) * (tBeta / 3 + 1) / c ^ 2) 0 := by
  have hderiv : deriv (bulkFreeEnergy kB T c tBeta) =
      fun x ↦ (kB * T / c) * deriv (tildeFreeEnergy tBeta) (x / c) := by
    ext x
    by_cases hdx : DifferentiableAt ℝ (tildeFreeEnergy tBeta) (x / c)
    · have hlin : HasDerivAt (fun y : ℝ ↦ y / c) (1 / c) x := by
        simpa using (hasDerivAt_id' x).div_const c
      have hcomp := (hdx.hasDerivAt.comp x hlin).const_mul (kB * T)
      change deriv (fun y ↦ kB * T * tildeFreeEnergy tBeta (y / c)) x = _
      rw [show (fun y ↦ kB * T * tildeFreeEnergy tBeta (y / c)) =
          fun y ↦ kB * T * (tildeFreeEnergy tBeta ∘ fun z ↦ z / c) y from rfl, hcomp.deriv]
      ring
    · by_cases hkt : kB * T = 0
      · simp [bulkFreeEnergy_def, hkt]
      · have hnd : ¬ DifferentiableAt ℝ (bulkFreeEnergy kB T c tBeta) x := fun hd ↦ by
          have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c (x / c) := by
            simpa only [mul_one] using (hasDerivAt_id' (x / c)).const_mul c
          have houter : HasDerivAt (bulkFreeEnergy kB T c tBeta)
              (deriv (bulkFreeEnergy kB T c tBeta) x) (c * (x / c)) := by
            simpa [mul_div_cancel₀ x hc] using hd.hasDerivAt
          have hcomp := (houter.comp (x / c) hlin).const_mul (kB * T)⁻¹
          have heq : (fun y : ℝ ↦ (kB * T)⁻¹ * (bulkFreeEnergy kB T c tBeta ∘ HMul.hMul c) y) =
              tildeFreeEnergy tBeta := by
            ext y
            simp only [Function.comp_apply, bulkFreeEnergy_apply, mul_div_cancel_left₀ y hc]
            rw [← mul_assoc, inv_mul_cancel₀ hkt, one_mul]
          rw [heq] at hcomp
          exact hdx hcomp.differentiableAt
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdx,
          mul_zero]
  rw [hderiv]
  have hlin0 : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).div_const c
  have houter0 : HasDerivAt (deriv (tildeFreeEnergy tBeta)) (1 + tBeta / 3) ((0 : ℝ) / c) := by
    simpa [zero_div] using hasDerivAt_deriv_tildeFreeEnergy_zero tBeta
  have hcomp : HasDerivAt (fun x : ℝ ↦ (kB * T / c) * deriv (tildeFreeEnergy tBeta) (x / c))
      (kB * T / c * ((1 + tBeta / 3) * (1 / c))) 0 :=
    (houter0.comp 0 hlin0).const_mul (kB * T / c)
  convert hcomp using 1
  ring

/-- `deriv (deriv (bulkFreeEnergy kB T c tBeta)) 0 / (kB * T) = (tBeta / 3 + 1) / c^2`
(`arXiv:2509.11797v3`, line 694). -/
theorem deriv_deriv_bulkFreeEnergy_div_zero {kB T c : ℝ} (tBeta : ℝ) (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hc : c ≠ 0) :
    deriv (deriv (bulkFreeEnergy kB T c tBeta)) 0 / (kB * T) = (tBeta / 3 + 1) / c ^ 2 := by
  rw [(hasDerivAt_deriv_bulkFreeEnergy_zero kB T tBeta hc).deriv]
  field_simp [hkB, hT, hc]

/-- Case evaluation of `(1 + tildeBeta d β / 3) / c ^ 2` across all three aspect regimes
(`d > 1`, `d = 1`, `d = 0`). -/
theorem one_add_tildeBeta_div_three_div_sq (d : ℕ) (c β : ℝ) :
    (1 + tildeBeta d β / 3) / c ^ 2 =
      if 1 < d then 1 / c ^ 2
      else if d = 1 then (1 + β) / c ^ 2
      else (1 - β) ^ 2 / c ^ 2 := by
  by_cases hd : 1 < d
  · simp [hd]
  · by_cases hd1 : d = 1
    · subst hd1; simp
    · have hd0 : d = 0 := by omega
      subst hd0; simp; ring

/-- Exact finite-size agreement between the normalized Appendix C.2 second cumulant of
`homogNormZ` and the bulk free energy second derivative `deriv (deriv (bulkFreeEnergy ...)) 0`
for all `n ≥ 1`, `m ≥ 1`. -/
theorem cumulant_homogNormZ_div_eq_bulkFreeEnergy_second_deriv {kB T c : ℝ} (β : ℝ)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hkB : kB ≠ 0) (hT : T ≠ 0) (hc : c ≠ 0) :
    (deriv (deriv (homogNormZ ℝ c β n m)) 0 - (deriv (homogNormZ ℝ c β n m) 0) ^ 2) /
        -((n * m : ℕ) : ℝ) =
      deriv (deriv (bulkFreeEnergy kB T c (tildeBeta (Nat.dist n m) β))) 0 / (kB * T) := by
  rw [deriv_deriv_bulkFreeEnergy_div_zero (tildeBeta (Nat.dist n m) β) hkB hT hc,
    show (tildeBeta (Nat.dist n m) β / 3 + 1) / c ^ 2 =
      (1 + tildeBeta (Nat.dist n m) β / 3) / c ^ 2 by ring,
    one_add_tildeBeta_div_three_div_sq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hd : 1 < Nat.dist n m
  · rw [cumulant_homogNormZ_of_one_lt_dist β hc hd, ite_eq_left_iff.mpr (fun h ↦ absurd hd h),
      Nat.cast_mul]
    field_simp [hn0, hm0, hc]
  · by_cases hd1 : Nat.dist n m = 1
    · rw [cumulant_homogNormZ_of_dist_eq_one β hc hd1, ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
        ite_eq_left_iff.mpr (fun h ↦ absurd hd1 h), Nat.cast_mul]
      field_simp [hn0, hm0, hc]
    · have hd0 : Nat.dist n m = 0 := by omega
      have hnm : n = m := by rw [Nat.dist] at hd0; omega
      subst hnm
      rw [cumulant_homogNormZ_diag β n hc, ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), Nat.cast_mul]
      field_simp [hn0, hc]; ring

/-- Thermodynamic `k → ∞` limit of the normalized Appendix C.2 second cumulant at fixed aspect
offset `d = |n - m|` equals the bulk free energy second derivative
(`arXiv:2509.11797v3`, lines 701–709). -/
theorem tendsto_cumulant_homogNormZ_eq_bulkFreeEnergy_second_deriv (d : ℕ) {kB T c : ℝ} (β : ℝ)
    (hkB : kB ≠ 0) (hT : T ≠ 0) (hc : c ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (deriv (deriv (homogNormZ ℝ c β k (k + d))) 0 -
            (deriv (homogNormZ ℝ c β k (k + d)) 0) ^ 2) /
          -((k * (k + d) : ℕ) : ℝ))
      Filter.atTop
      (𝓝 (deriv (deriv (bulkFreeEnergy kB T c (tildeBeta d β))) 0 / (kB * T))) := by
  have hev :
      (fun k : ℕ ↦
        (deriv (deriv (homogNormZ ℝ c β k (k + d))) 0 -
            (deriv (homogNormZ ℝ c β k (k + d)) 0) ^ 2) /
          -((k * (k + d) : ℕ) : ℝ)) =ᶠ[Filter.atTop]
      fun _ ↦ deriv (deriv (bulkFreeEnergy kB T c (tildeBeta d β))) 0 / (kB * T) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hdist : Nat.dist k (k + d) = d := by
      rw [Nat.dist_eq_sub_of_le (Nat.le_add_right k d), Nat.add_sub_cancel_left]
    simpa [hdist] using
      cumulant_homogNormZ_div_eq_bulkFreeEnergy_second_deriv (n := k) (m := k + d)
        β hk (by omega) hkB hT hc
  exact tendsto_const_nhds.congr' hev.symm

/-- Thermodynamic `k → ∞` limit of the normalized first derivative at fixed aspect offset `d`
equals `deriv (bulkFreeEnergy kB T c (tildeBeta d β)) 0 / (kB * T) = -1 / c`
(`arXiv:2509.11797v3`, lines 694 and 698). -/
theorem tendsto_neg_deriv_homogNormZ_div_eq_bulkFreeEnergy_deriv (d : ℕ) {kB T c : ℝ} (β : ℝ)
    (hkB : kB ≠ 0) (hT : T ≠ 0) (hc : c ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ deriv (homogNormZ ℝ c β k (k + d)) 0 / -((k * (k + d) : ℕ) : ℝ))
      Filter.atTop
      (𝓝 (deriv (bulkFreeEnergy kB T c (tildeBeta d β)) 0 / (kB * T))) := by
  rw [deriv_bulkFreeEnergy_div_zero (tildeBeta d β) hkB hT hc]
  by_cases hd0 : d = 0
  · subst hd0
    simpa [sq] using tendsto_neg_deriv_homogNormZ_diag_div β hc
  · have hev : (fun k : ℕ ↦ deriv (homogNormZ ℝ c β k (k + d)) 0 / -((k * (k + d) : ℕ) : ℝ))
        =ᶠ[Filter.atTop] fun _ ↦ -1 / c := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hdist : Nat.dist k (k + d) = d := by
        rw [Nat.dist_eq_sub_of_le (Nat.le_add_right k d), Nat.add_sub_cancel_left]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkd0 : ((k + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hd1 : d = 1
      · rw [deriv_homogNormZ_of_dist_eq_one β hc (by omega), Nat.cast_mul]
        field_simp [hk0, hkd0, hc]
      · rw [deriv_homogNormZ_of_one_lt_dist β hc (by omega), Nat.cast_mul]
        field_simp [hk0, hkd0, hc]
    exact tendsto_const_nhds.congr' hev.symm

/-! ### 4. Positivity domain and `x → +∞` asymptotics -/

/-- For `tBeta < 0` and `x > 0`, the argument of `Real.log` in `tildeFreeEnergy` is positive iff
`x` lies in `(2 k π / √(-tBeta), (2 k + 1) π / √(-tBeta))` for some `k : ℕ`
(`arXiv:2509.11797v3`, line 749). -/
theorem sincSin_div_one_add_pos_iff {tBeta x : ℝ} (ht : tBeta < 0) (hx : 0 < x) :
    0 < sincSin (Real.sqrt (-tBeta) * x) / (1 + x) ↔
      ∃ k : ℕ, 2 * (k : ℝ) * Real.pi / Real.sqrt (-tBeta) < x ∧
        x < (2 * (k : ℝ) + 1) * Real.pi / Real.sqrt (-tBeta) := by
  set γ : ℝ := Real.sqrt (-tBeta)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hγx : 0 < γ * x := mul_pos hγ hx
  have h1x : 0 < 1 + x := by linarith
  rw [div_pos_iff_of_pos_right h1x, sincSin_of_ne_zero hγx.ne', div_pos_iff_of_pos_right hγx]
  constructor
  · intro hsin
    set k : ℕ := Nat.floor (γ * x / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hlo : 2 * (k : ℝ) * Real.pi ≤ γ * x := by
      have h := (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg hγx.le h2pi.le))
      linarith
    have hhi : γ * x < 2 * ((k : ℝ) + 1) * Real.pi := by
      have h := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (γ * x / (2 * Real.pi)))
      linarith
    set θ : ℝ := γ * x - 2 * (k : ℝ) * Real.pi
    have hθ_sin : Real.sin θ = Real.sin (γ * x) := by
      have hper := Real.sin_add_nat_mul_two_pi θ k
      rw [show θ + (k : ℝ) * (2 * Real.pi) = γ * x by dsimp [θ]; ring] at hper
      exact hper.symm
    have hθ_pos : 0 < Real.sin θ := hθ_sin.symm ▸ hsin
    have hθ_gt : 0 < θ := lt_of_le_of_ne (sub_nonneg.mpr hlo) fun h0 ↦ by
      rw [← h0, Real.sin_zero] at hθ_pos; exact lt_irrefl 0 hθ_pos
    have hθ_lt_pi : θ < Real.pi := by
      by_contra hge
      have hsin_shift : Real.sin θ = -Real.sin (θ - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      have hsin_neg : Real.sin θ ≤ 0 := by
        rw [hsin_shift]
        exact neg_nonpos.mpr
          (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (not_lt.mp hge))
            (by dsimp [θ]; linarith))
      linarith
    refine ⟨k, (div_lt_iff₀ hγ).mpr (by dsimp [θ] at hθ_gt; linarith),
      (lt_div_iff₀ hγ).mpr (by dsimp [θ] at hθ_lt_pi; linarith)⟩
  · rintro ⟨k, hlo, hhi⟩
    have hlo' : 2 * (k : ℝ) * Real.pi < γ * x := by
      have h := (div_lt_iff₀ hγ).mp hlo; linarith
    have hhi' : γ * x < (2 * (k : ℝ) + 1) * Real.pi := by
      have h := (lt_div_iff₀ hγ).mp hhi; linarith
    set θ : ℝ := γ * x - 2 * (k : ℝ) * Real.pi
    have hper := Real.sin_add_nat_mul_two_pi θ k
    rw [show θ + (k : ℝ) * (2 * Real.pi) = γ * x by dsimp [θ]; ring] at hper
    rw [hper]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlo') (by dsimp [θ]; linarith)

/-- For `tBeta > 0`, the ratio `tildeFreeEnergy tBeta x / x` converges to `√tBeta` as `x → +∞`
(correcting the `y = \tilde\beta \tilde x` slope claim on line 747 of `arXiv:2509.11797v3`). -/
theorem tendsto_tildeFreeEnergy_div_atTop_of_pos {tBeta : ℝ} (ht : 0 < tBeta) :
    Filter.Tendsto (fun x : ℝ ↦ tildeFreeEnergy tBeta x / x)
      Filter.atTop (𝓝 (Real.sqrt tBeta)) := by
  set α : ℝ := Real.sqrt tBeta
  have hα : 0 < α := Real.sqrt_pos.mpr ht
  have hev : (fun x : ℝ ↦ tildeFreeEnergy tBeta x / x) =ᶠ[Filter.atTop]
      fun x : ℝ ↦ α + Real.log (1 - Real.exp (-2 * α * x)) / x -
        (Real.log (2 * α) + Real.log x + Real.log (1 + x)) / x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have h1x : 0 < 1 + x := by linarith
    have h1exp : 0 < 1 - Real.exp (-2 * α * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hα hx]))
    have hexp_mul : Real.exp (-(α * x)) = Real.exp (α * x) * Real.exp (-2 * α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsinh : Real.sinh (α * x) = Real.exp (α * x) * (1 - Real.exp (-2 * α * x)) / 2 := by
      rw [Real.sinh_eq, hexp_mul]; ring
    have harg : sincSinh (α * x) / (1 + x) =
        Real.exp (α * x) * ((1 - Real.exp (-2 * α * x)) / (2 * α * x * (1 + x))) := by
      rw [sincSinh_of_ne_zero (mul_pos hα hx).ne', hsinh]
      field_simp [hα.ne', hx.ne', h1x.ne']
    rw [tildeFreeEnergy_of_pos ht, harg,
      Real.log_mul (Real.exp_ne_zero _) (div_pos h1exp (by positivity)).ne', Real.log_exp,
      Real.log_div h1exp.ne' (by positivity),
      Real.log_mul (by positivity) h1x.ne', Real.log_mul (by positivity) hx.ne']
    field_simp [hx.ne']; ring
  have ht1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - Real.exp (-2 * α * x)) / x)
      Filter.atTop (𝓝 0) := by
    have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-2 * α * x)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_neg (by linarith)).mpr Filter.tendsto_id)
    have hlog1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - Real.exp (-2 * α * x)))
        Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_log (by norm_num : (1 - 0 : ℝ) ≠ 0)).tendsto.comp
          (tendsto_const_nhds.sub hexp)
    simpa using hlog1.div_atTop Filter.tendsto_id
  have ht_logx : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
  have ht_log1x : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) Filter.atTop (𝓝 0) := by
    have h1x_top : Filter.Tendsto (fun x : ℝ ↦ 1 + x) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun x hx ↦ by linarith⟩
    have hratio : Filter.Tendsto (fun x : ℝ ↦ 1 / x + 1) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop Filter.tendsto_id).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hmul : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x) / (1 + x) * (1 / x + 1))
        Filter.atTop (𝓝 0) := by
      simpa using (ht_logx.comp h1x_top).mul hratio
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp [hx.ne', h1x]
  have ht2 : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log (2 * α) + Real.log x + Real.log (1 + x)) / x)
      Filter.atTop (𝓝 0) := by
    have hsum := ((tendsto_const_nhds (x := Real.log (2 * α))).div_atTop Filter.tendsto_id
      |>.add ht_logx).add ht_log1x
    simpa [add_div] using hsum
  have hfinal : Filter.Tendsto
      (fun x : ℝ ↦ α + Real.log (1 - Real.exp (-2 * α * x)) / x -
        (Real.log (2 * α) + Real.log x + Real.log (1 + x)) / x)
      Filter.atTop (𝓝 α) := by
    simpa using ((tendsto_const_nhds (x := α)).add ht1).sub ht2
  exact hfinal.congr' hev.symm

/-- Asymptotic equivalence `tildeFreeEnergy tBeta x ~ √tBeta * x` as `x → +∞` when `tBeta > 0`. -/
theorem tildeFreeEnergy_isEquivalent_atTop_of_pos {tBeta : ℝ} (ht : 0 < tBeta) :
    tildeFreeEnergy tBeta ~[Filter.atTop] fun x : ℝ ↦ Real.sqrt tBeta * x := by
  have hα : 0 < Real.sqrt tBeta := Real.sqrt_pos.mpr ht
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := (tendsto_tildeFreeEnergy_div_atTop_of_pos ht).div_const (Real.sqrt tBeta)
    rw [div_self hα.ne'] at h
    exact h.congr fun x ↦ by rw [Pi.div_apply, div_div, mul_comm (Real.sqrt tBeta) x]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero hα.ne' hx.ne'

/-- For `tBeta > 0`, `tildeFreeEnergy tBeta x → +∞` as `x → +∞`
(`arXiv:2509.11797v3`, line 747). -/
theorem tendsto_tildeFreeEnergy_atTop_of_pos {tBeta : ℝ} (ht : 0 < tBeta) :
    Filter.Tendsto (tildeFreeEnergy tBeta) Filter.atTop Filter.atTop := by
  have hmul := (tendsto_tildeFreeEnergy_div_atTop_of_pos ht).pos_mul_atTop (Real.sqrt_pos.mpr ht)
    Filter.tendsto_id
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ hx.ne'

/-- For `tBeta = 0`, `tildeFreeEnergy 0 x → -∞` as `x → +∞` (`arXiv:2509.11797v3`, line 748). -/
theorem tendsto_tildeFreeEnergy_zero_atBot :
    Filter.Tendsto (tildeFreeEnergy 0) Filter.atTop Filter.atBot := by
  have h1x_top : Filter.Tendsto (fun x : ℝ ↦ 1 + x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun x hx ↦ by linarith⟩
  have hlog : Filter.Tendsto (fun x : ℝ ↦ -Real.log (1 + x)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp h1x_top)
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
  rw [tildeFreeEnergy_zero_param, one_div, Real.log_inv]

/-- Non-triviality of the positivity-domain filter at `+∞` for `tBeta < 0`. -/
theorem neBot_atTop_inf_sin_pos {tBeta : ℝ} (ht : tBeta < 0) :
    (Filter.atTop ⊓ Filter.principal {x : ℝ | 0 < Real.sin (Real.sqrt (-tBeta) * x)}).NeBot := by
  set γ : ℝ := Real.sqrt (-tBeta)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0 * γ / (2 * Real.pi))
  set x : ℝ := (2 * (k : ℝ) + 1 / 2) * Real.pi / γ
  have hk_mul : max M 0 * γ < 2 * (k : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hk; linarith
  have hx_ge : M ≤ x :=
    (le_max_left M 0).trans ((lt_div_iff₀ hγ).mpr (by linarith [Real.pi_pos])).le
  refine ⟨x, hM x hx_ge, ?_⟩
  have harg : γ * x = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
    dsimp [x]; field_simp [hγ.ne']; ring
  rw [Set.mem_ofPred_eq, harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  norm_num

/-- For `tBeta < 0`, `tildeFreeEnergy tBeta x → -∞` along `x → +∞` restricted to its positivity
domain `{x | 0 < sin(√(-tBeta) * x)}` (`arXiv:2509.11797v3`, line 748). -/
theorem tendsto_tildeFreeEnergy_neg_atBot {tBeta : ℝ} (ht : tBeta < 0) :
    Filter.Tendsto (tildeFreeEnergy tBeta)
      (Filter.atTop ⊓ Filter.principal {x : ℝ | 0 < Real.sin (Real.sqrt (-tBeta) * x)})
      Filter.atBot := by
  set γ : ℝ := Real.sqrt (-tBeta)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have h1x_top : Filter.Tendsto (fun x : ℝ ↦ 1 + x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun x hx ↦ by linarith⟩
  have hprod : Filter.Tendsto (fun x : ℝ ↦ γ * x * (1 + x)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hγ Filter.tendsto_id).atTop_mul_atTop₀ h1x_top
  have hbound : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 / (γ * x * (1 + x))))
      (Filter.atTop ⊓ Filter.principal {x : ℝ | 0 < Real.sin (γ * x)}) Filter.atBot := by
    have hneg := Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp hprod)
    exact (hneg.congr fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, one_div, Real.log_inv]).mono_left inf_le_left
  refine Filter.tendsto_atBot_mono' _ ?_ hbound
  filter_upwards [Filter.inter_mem (Filter.mem_inf_of_left (Filter.eventually_gt_atTop (0 : ℝ)))
    (Filter.mem_inf_of_right (Filter.mem_principal_self _))] with x ⟨hx, hsin⟩
  rw [Set.mem_ofPred_eq] at hx hsin
  have hγx : 0 < γ * x := mul_pos hγ hx
  have h1x : 0 < 1 + x := by linarith
  rw [tildeFreeEnergy_of_neg ht, sincSin_of_ne_zero hγx.ne']
  refine Real.log_le_log (div_pos (div_pos hsin hγx) h1x) ?_
  rw [div_div, div_le_div_iff_of_pos_right (mul_pos hγx h1x)]
  exact Real.sin_le_one _

/-! ### 5. Temperature derivatives and canonical physical characteristics -/

/-- Boltzmann weight `exp(-ε / (k_B * T))` (`arXiv:2509.11797v3`, line 576). -/
noncomputable def boltzmannWeight (ε kB T : ℝ) : ℝ :=
  Real.exp (-ε / (kB * T))

/-- Unapplied unfolding identity for `boltzmannWeight`. -/
theorem boltzmannWeight_def (ε kB : ℝ) :
    boltzmannWeight ε kB = fun T ↦ Real.exp (-ε / (kB * T)) := by
  rfl

/-- Pointwise evaluation of `boltzmannWeight`. -/
@[simp, grind =]
theorem boltzmannWeight_apply (ε kB T : ℝ) :
    boltzmannWeight ε kB T = Real.exp (-ε / (kB * T)) := by
  rfl

/-- Positivity of `boltzmannWeight`. -/
theorem boltzmannWeight_pos (ε kB T : ℝ) : 0 < boltzmannWeight ε kB T :=
  Real.exp_pos _

/-- Temperature derivative of `boltzmannWeight ε kB`:
`dx̃/dT = -x̃ * ln(x̃) / T` (`arXiv:2509.11797v3`, line 754). -/
theorem hasDerivAt_boltzmannWeight {ε kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (boltzmannWeight ε kB)
      (-boltzmannWeight ε kB T * Real.log (boltzmannWeight ε kB T) / T) T := by
  have hexp : HasDerivAt (fun t ↦ -ε / (kB * t)) (ε / (kB * T ^ 2)) T := by
    have hmul : HasDerivAt (fun t ↦ kB * t) kB T := by
      simpa using (hasDerivAt_id' T).const_mul kB
    convert (hasDerivAt_const T (-ε)).fun_div hmul (mul_ne_zero hkB hT) using 1
    field_simp [hkB, hT]; ring
  rw [boltzmannWeight_def]
  convert hexp.exp using 1
  rw [Real.log_exp]
  field_simp [hkB, hT]

/-- Local neighborhood version of `hasDerivAt_boltzmannWeight`. -/
theorem eventually_hasDerivAt_boltzmannWeight {ε kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    ∀ᶠ t in 𝓝 T, HasDerivAt (boltzmannWeight ε kB)
      (-boltzmannWeight ε kB t * Real.log (boltzmannWeight ε kB t) / t) t := by
  filter_upwards [isOpen_ne.mem_nhds hT] with t ht
  exact hasDerivAt_boltzmannWeight hkB ht

/-- Temperature-dependent bulk free energy `F(T) = k_B * T * G(x_tilde T)`. -/
noncomputable def thermoFreeEnergy (kB : ℝ) (G x_tilde : ℝ → ℝ) (T : ℝ) : ℝ :=
  kB * T * G (x_tilde T)

/-- Unapplied unfolding identity for `thermoFreeEnergy`. -/
theorem thermoFreeEnergy_def (kB : ℝ) (G x_tilde : ℝ → ℝ) :
    thermoFreeEnergy kB G x_tilde = fun T ↦ kB * T * G (x_tilde T) := by
  rfl

/-- Pointwise evaluation of `thermoFreeEnergy`. -/
@[simp, grind =]
theorem thermoFreeEnergy_apply (kB : ℝ) (G x_tilde : ℝ → ℝ) (T : ℝ) :
    thermoFreeEnergy kB G x_tilde T = kB * T * G (x_tilde T) := by
  rfl

/-- First temperature derivative of `F(T) = k_B * T * G(x_tilde T)`
(`arXiv:2509.11797v3`, line 754). -/
theorem hasDerivAt_thermoFreeEnergy {x_tilde G : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_deriv : HasDerivAt x_tilde (-x_tilde T * Real.log (x_tilde T) / T) T)
    (hG : ContDiffAt ℝ 2 G (x_tilde T)) :
    HasDerivAt (thermoFreeEnergy kB G x_tilde)
      (kB * G (x_tilde T) - kB * x_tilde T * Real.log (x_tilde T) * deriv G (x_tilde T)) T := by
  have hcomp : HasDerivAt (fun t ↦ G (x_tilde t))
      (deriv G (x_tilde T) * (-x_tilde T * Real.log (x_tilde T) / T)) T :=
    ((hG.differentiableAt (by norm_num)).hasDerivAt).comp T hx_deriv
  have hlin : HasDerivAt (fun t ↦ kB * t) kB T := by simpa using (hasDerivAt_id' T).const_mul kB
  change HasDerivAt (fun t ↦ kB * t * G (x_tilde t)) _ T
  convert hlin.fun_mul hcomp using 1
  field_simp [hT]; ring

/-- Repaired second temperature derivative of `F(T) = k_B * T * G(x_tilde T)`
(correcting the `-k_B (\ln x̃ - 1)` sign error on line 758 of `arXiv:2509.11797v3` to
`-k_B (\ln x̃ + 1)`, canceling the linear derivative term in line 760). -/
theorem hasDerivAt_deriv_thermoFreeEnergy {x_tilde G : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_pos : 0 < x_tilde T)
    (hx_deriv : ∀ᶠ t in 𝓝 T, HasDerivAt x_tilde (-x_tilde t * Real.log (x_tilde t) / t) t)
    (hG : ContDiffAt ℝ 2 G (x_tilde T)) :
    HasDerivAt (deriv (thermoFreeEnergy kB G x_tilde))
      ((kB / T) * x_tilde T * (Real.log (x_tilde T)) ^ 2 *
        (deriv G (x_tilde T) + x_tilde T * deriv (deriv G) (x_tilde T))) T := by
  have hx_at := hx_deriv.self_of_nhds
  have hev_dF : deriv (thermoFreeEnergy kB G x_tilde) =ᶠ[𝓝 T]
      fun t ↦ kB * G (x_tilde t) -
        kB * x_tilde t * Real.log (x_tilde t) * deriv G (x_tilde t) := by
    filter_upwards [isOpen_ne.mem_nhds hT, hx_deriv,
      hx_at.continuousAt.eventually (hG.eventually (by norm_num))] with t ht0 hxt hGt
    exact (hasDerivAt_thermoFreeEnergy ht0 hxt hGt).deriv
  rw [hev_dF.hasDerivAt_iff]
  have hdG_comp : HasDerivAt (fun t ↦ G (x_tilde t))
      (deriv G (x_tilde T) * (-x_tilde T * Real.log (x_tilde T) / T)) T :=
    ((hG.differentiableAt (by norm_num)).hasDerivAt).comp T hx_at
  have hd_xlog : HasDerivAt (fun t ↦ x_tilde t * Real.log (x_tilde t))
      ((-x_tilde T * Real.log (x_tilde T) / T) * (Real.log (x_tilde T) + 1)) T := by
    convert hx_at.fun_mul (hx_at.log hx_pos.ne') using 1
    field_simp [hx_pos.ne']; ring
  have hdG2_comp : HasDerivAt (fun t ↦ deriv G (x_tilde t))
      (deriv (deriv G) (x_tilde T) * (-x_tilde T * Real.log (x_tilde T) / T)) T :=
    (((hG.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).comp T hx_at
  have hsub := (hdG_comp.const_mul kB).fun_sub ((hd_xlog.const_mul kB).fun_mul hdG2_comp)
  have hfun_eq : (fun t ↦ kB * G (x_tilde t) -
        kB * (x_tilde t * Real.log (x_tilde t)) * deriv G (x_tilde t)) =
      fun t ↦ kB * G (x_tilde t) -
        kB * x_tilde t * Real.log (x_tilde t) * deriv G (x_tilde t) := by
    ext t; ring
  rw [hfun_eq] at hsub
  convert hsub using 1
  field_simp [hT]; ring

/-- Canonical average energy `\bar E^c_∞ = F - T ∂F/∂T` (`arXiv:2509.11797v3`, line 764). -/
theorem thermoAvgEnergy_eq {x_tilde G : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_deriv : HasDerivAt x_tilde (-x_tilde T * Real.log (x_tilde T) / T) T)
    (hG : ContDiffAt ℝ 2 G (x_tilde T)) :
    thermoFreeEnergy kB G x_tilde T - T * deriv (thermoFreeEnergy kB G x_tilde) T =
      kB * T * x_tilde T * Real.log (x_tilde T) * deriv G (x_tilde T) := by
  rw [(hasDerivAt_thermoFreeEnergy hT hx_deriv hG).deriv, thermoFreeEnergy_apply]; ring

/-- Repaired canonical energy fluctuation `(Δ E^c_∞)^2 = -k_B T^3 ∂^2 F / ∂T^2`
(correcting line 767 of `arXiv:2509.11797v3`). -/
theorem thermoEnergyFluct_eq {x_tilde G : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0) (hx_pos : 0 < x_tilde T)
    (hx_deriv : ∀ᶠ t in 𝓝 T, HasDerivAt x_tilde (-x_tilde t * Real.log (x_tilde t) / t) t)
    (hG : ContDiffAt ℝ 2 G (x_tilde T)) :
    -kB * T ^ 3 * deriv (deriv (thermoFreeEnergy kB G x_tilde)) T =
      -(kB * T) ^ 2 * x_tilde T * (Real.log (x_tilde T)) ^ 2 *
        (deriv G (x_tilde T) + x_tilde T * deriv (deriv G) (x_tilde T)) := by
  rw [(hasDerivAt_deriv_thermoFreeEnergy hT hx_pos hx_deriv hG).deriv]
  field_simp [hT]

/-- Canonical entropy `S^c_∞ = -∂F/∂T` (`arXiv:2509.11797v3`, line 773). -/
theorem thermoEntropy_eq {x_tilde G : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_deriv : HasDerivAt x_tilde (-x_tilde T * Real.log (x_tilde T) / T) T)
    (hG : ContDiffAt ℝ 2 G (x_tilde T)) :
    -deriv (thermoFreeEnergy kB G x_tilde) T =
      -kB * G (x_tilde T) + kB * x_tilde T * Real.log (x_tilde T) * deriv G (x_tilde T) := by
  rw [(hasDerivAt_thermoFreeEnergy hT hx_deriv hG).deriv]; ring

private lemma tildeFreeEnergy_zero_eventuallyEq_neg_log {x : ℝ} (hx : 0 < x) :
    tildeFreeEnergy 0 =ᶠ[𝓝 x] fun y ↦ -Real.log (1 + y) := by
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y _
  rw [tildeFreeEnergy_zero_param, one_div, Real.log_inv]

/-- `tildeFreeEnergy 0` is smooth at every `x > 0`. -/
theorem contDiffAt_tildeFreeEnergy_zero_of_pos {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (tildeFreeEnergy 0) x := by
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  exact (((contDiffAt_const.add contDiffAt_id).log h1x).neg).congr_of_eventuallyEq
    (tildeFreeEnergy_zero_eventuallyEq_neg_log hx)

/-- First derivative of `tildeFreeEnergy 0` at `x > 0` equals `-1 / (1 + x)`. -/
theorem hasDerivAt_tildeFreeEnergy_zero_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tildeFreeEnergy 0) (-1 / (1 + x)) x := by
  rw [(tildeFreeEnergy_zero_eventuallyEq_neg_log hx).hasDerivAt_iff]
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa only [zero_add] using (hasDerivAt_id' x).const_add (1 : ℝ)
  convert (hlin.log (by linarith)).neg using 1
  ring

/-- Second derivative of `tildeFreeEnergy 0` at `x > 0` equals `1 / (1 + x) ^ 2`. -/
theorem hasDerivAt_deriv_tildeFreeEnergy_zero_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (tildeFreeEnergy 0)) (1 / (1 + x) ^ 2) x := by
  have hev : deriv (tildeFreeEnergy 0) =ᶠ[𝓝 x] fun y ↦ -1 / (1 + y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_tildeFreeEnergy_zero_of_pos hy).deriv
  rw [hev.hasDerivAt_iff]
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa only [zero_add] using (hasDerivAt_id' x).const_add (1 : ℝ)
  convert (hasDerivAt_const x (-1 : ℝ)).fun_div hlin (by linarith) using 1
  ring

/-- Closed form of the canonical average energy for `tildeBeta = 0`
(`arXiv:2509.11797v3`, line 806). -/
theorem tildeBeta_zero_thermoAvgEnergy {x_tilde : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_pos : 0 < x_tilde T)
    (hx_deriv : HasDerivAt x_tilde (-x_tilde T * Real.log (x_tilde T) / T) T) :
    thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde T -
        T * deriv (thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde) T =
      -kB * T * (x_tilde T * Real.log (x_tilde T) / (1 + x_tilde T)) := by
  rw [thermoAvgEnergy_eq hT hx_deriv (contDiffAt_tildeFreeEnergy_zero_of_pos hx_pos),
    (hasDerivAt_tildeFreeEnergy_zero_of_pos hx_pos).deriv]; ring

/-- Repaired closed form of the canonical energy fluctuation for `tildeBeta = 0`
(correcting line 809 of `arXiv:2509.11797v3`). -/
theorem tildeBeta_zero_thermoEnergyFluct {x_tilde : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_pos : 0 < x_tilde T)
    (hx_deriv : ∀ᶠ t in 𝓝 T, HasDerivAt x_tilde (-x_tilde t * Real.log (x_tilde t) / t) t) :
    -kB * T ^ 3 * deriv (deriv (thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde)) T =
      (kB * T) ^ 2 * (x_tilde T * (Real.log (x_tilde T)) ^ 2 / (1 + x_tilde T) ^ 2) := by
  rw [thermoEnergyFluct_eq hT hx_pos hx_deriv (contDiffAt_tildeFreeEnergy_zero_of_pos hx_pos),
    (hasDerivAt_tildeFreeEnergy_zero_of_pos hx_pos).deriv,
    (hasDerivAt_deriv_tildeFreeEnergy_zero_of_pos hx_pos).deriv]
  have h1x : (1 + x_tilde T : ℝ) ≠ 0 := by linarith
  field_simp [h1x]; ring

/-- Nonnegativity of the repaired canonical energy fluctuation for `tildeBeta = 0`. -/
theorem tildeBeta_zero_thermoEnergyFluct_nonneg {x_tilde : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_pos : 0 < x_tilde T)
    (hx_deriv : ∀ᶠ t in 𝓝 T, HasDerivAt x_tilde (-x_tilde t * Real.log (x_tilde t) / t) t) :
    0 ≤ -kB * T ^ 3 * deriv (deriv (thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde)) T := by
  rw [tildeBeta_zero_thermoEnergyFluct hT hx_pos hx_deriv]; positivity

/-- Strict positivity of the repaired canonical energy fluctuation for `tildeBeta = 0` whenever
`x_tilde T ≠ 1` and `kB * T ≠ 0`. -/
theorem tildeBeta_zero_thermoEnergyFluct_pos {x_tilde : ℝ → ℝ} {kB T : ℝ} (hkB : kB ≠ 0)
    (hT : T ≠ 0) (hx_pos : 0 < x_tilde T) (hx_ne_one : x_tilde T ≠ 1)
    (hx_deriv : ∀ᶠ t in 𝓝 T, HasDerivAt x_tilde (-x_tilde t * Real.log (x_tilde t) / t) t) :
    0 < -kB * T ^ 3 * deriv (deriv (thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde)) T := by
  rw [tildeBeta_zero_thermoEnergyFluct hT hx_pos hx_deriv]
  have hlog : Real.log (x_tilde T) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx_pos hx_ne_one
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hkB hT))
    (div_pos (mul_pos hx_pos (sq_pos_of_ne_zero hlog)) (sq_pos_of_ne_zero (by linarith)))

/-- Closed form of the canonical entropy for `tildeBeta = 0` (`arXiv:2509.11797v3`, line 812). -/
theorem tildeBeta_zero_thermoEntropy {x_tilde : ℝ → ℝ} {kB T : ℝ} (hT : T ≠ 0)
    (hx_pos : 0 < x_tilde T)
    (hx_deriv : HasDerivAt x_tilde (-x_tilde T * Real.log (x_tilde T) / T) T) :
    -deriv (thermoFreeEnergy kB (tildeFreeEnergy 0) x_tilde) T =
      kB * (-x_tilde T * Real.log (x_tilde T) / (1 + x_tilde T) + Real.log (1 + x_tilde T)) := by
  rw [thermoEntropy_eq hT hx_deriv (contDiffAt_tildeFreeEnergy_zero_of_pos hx_pos),
    tildeFreeEnergy_zero_param, one_div, Real.log_inv,
    (hasDerivAt_tildeFreeEnergy_zero_of_pos hx_pos).deriv]; ring

/-! ### 6. Section 2.3.2 source discrepancy counterexamples -/

/-- Counterexample refuting `\tilde F(0) = -1` on line 746 of `arXiv:2509.11797v3`. -/
theorem tildeFreeEnergy_zero_ne_neg_one (tBeta : ℝ) :
    tildeFreeEnergy tBeta 0 = 0 ∧ tildeFreeEnergy tBeta 0 ≠ -1 := by
  rw [tildeFreeEnergy_at_zero]; exact ⟨rfl, by norm_num⟩

/-- Counterexample at `tBeta = 4` refuting the parabolic branch `y = \tilde\beta \tilde x`
claimed on line 747 of `arXiv:2509.11797v3`: the true asymptotic slope is `√4 = 2 ≠ 4`. -/
theorem tildeFreeEnergy_parabolic_slope_counterexample :
    Filter.Tendsto (fun x : ℝ ↦ tildeFreeEnergy 4 x / x) Filter.atTop (𝓝 2) ∧
      (2 : ℝ) ≠ 4 ∧
      ¬ Filter.Tendsto (fun x : ℝ ↦ tildeFreeEnergy 4 x / x) Filter.atTop (𝓝 4) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlim : Filter.Tendsto (fun x : ℝ ↦ tildeFreeEnergy 4 x / x) Filter.atTop (𝓝 2) := by
    simpa [hsqrt4] using tendsto_tildeFreeEnergy_div_atTop_of_pos (tBeta := 4) (by norm_num)
  have hne : (2 : ℝ) ≠ 4 := by norm_num
  exact ⟨hlim, hne, fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

/-- Counterexample at `k_B = 1`, `T = 1`, `ε = -ln 2` (`x̃(1) = 2`, `tBeta = 0`) refuting the
second derivative and energy fluctuation formulas on lines 758, 760, 767, and 809 of
`arXiv:2509.11797v3`: the true variance `(Δ E^c_∞)^2 = 2 (ln 2)^2 / 9 > 0` while line 809 yields
`-2 ln 2 (6 - ln 2) / 9 < 0`. -/
theorem thermoEnergyFluct_tildeBeta_zero_counterexample :
    let F : ℝ → ℝ := thermoFreeEnergy 1 (tildeFreeEnergy 0) (boltzmannWeight (-Real.log 2) 1)
    boltzmannWeight (-Real.log 2) 1 1 = 2 ∧
      deriv (deriv F) 1 = -2 * (Real.log 2) ^ 2 / 9 ∧
      deriv (deriv F) 1 ≠ 2 * Real.log 2 * (6 - Real.log 2) / 9 ∧
      -(1 : ℝ) * 1 ^ 3 * deriv (deriv F) 1 = 2 * (Real.log 2) ^ 2 / 9 ∧
      0 < 2 * (Real.log 2) ^ 2 / 9 ∧
      -2 * Real.log 2 * (6 - Real.log 2) / 9 < 0 ∧
      -(1 : ℝ) * 1 ^ 3 * deriv (deriv F) 1 ≠ -2 * Real.log 2 * (6 - Real.log 2) / 9 := by
  intro F
  have hx1 : boltzmannWeight (-Real.log 2) 1 1 = 2 := by
    simp [boltzmannWeight_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hev := eventually_hasDerivAt_boltzmannWeight (ε := -Real.log 2) (kB := 1) (T := 1)
    one_ne_zero one_ne_zero
  have hG := contDiffAt_tildeFreeEnergy_zero_of_pos (x := boltzmannWeight (-Real.log 2) 1 1)
    (by rw [hx1]; norm_num)
  have hd2F : deriv (deriv F) 1 = -2 * (Real.log 2) ^ 2 / 9 := by
    rw [(hasDerivAt_deriv_thermoFreeEnergy one_ne_zero (by rw [hx1]; norm_num) hev hG).deriv, hx1,
      (hasDerivAt_tildeFreeEnergy_zero_of_pos (x := 2) (by norm_num)).deriv,
      (hasDerivAt_deriv_tildeFreeEnergy_zero_of_pos (x := 2) (by norm_num)).deriv]
    ring
  have hfluct : -(1 : ℝ) * 1 ^ 3 * deriv (deriv F) 1 = 2 * (Real.log 2) ^ 2 / 9 := by
    rw [hd2F]; ring
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 1 := Real.log_lt_iff_lt_exp (by norm_num) |>.mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h6 : 0 < 6 - Real.log 2 := by linarith
  exact ⟨hx1, hd2F, by rw [hd2F]; nlinarith, hfluct, by positivity, by nlinarith,
    by rw [hfluct]; nlinarith⟩

end Papers.arxiv_2509_11797
