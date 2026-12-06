module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_14605.Defs
public import Papers.arxiv_2504_14605.EntropyModulated
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniform(0, 1) Differential Equations and Initial Conditions for Type-I and Type-II

This file formalizes Theorems 2 and 4 (including the integrating-factor reductions to
$v'' + \pi^2 v = 0$, the nonlinear second-order ODEs, the `HasLaw X (uniformMeasure 0 1) P`
bridges, and the initial conditions at $F(x) = 0$) from Sections 2.2 and 3.3 of Masoud Ataei and
Xiaogang Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow*
(`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608), under standard Lean axioms.

## Main declarations

- **Integrating-factor ODE reductions**:
  `Papers.«arxiv-2504.14605».integratingFactorTypeI_ode_reduction`,
  `Papers.«arxiv-2504.14605».integratingFactorTypeI_general_solution_ode`,
  `Papers.«arxiv-2504.14605».integratingFactorTypeII_ode_reduction`,
  `Papers.«arxiv-2504.14605».integratingFactorTypeII_general_solution_ode`: transforming
  $u = \mu_i v$ reduces each nonlinear second-order ODE on $(0, 1)$ to
  $v'' + \pi^2 v = 0$, solved by $v(z) = C_1 \sin(\pi z) + C_2 \cos(\pi z)$.
- **Theorem 2** (`Papers.«arxiv-2504.14605».typeIDerangetropy_uniformPDFReal_ode`,
  `Papers.«arxiv-2504.14605».typeIDerangetropy_uniformMeasure_ode`,
  `Papers.«arxiv-2504.14605».typeIDerangetropy_uniformPDFReal_initial_values`): Type-I ODE and
  initial values $\rho_f(0) = 0$, $\rho_f'(0^+) = 24/e$ for $X \sim \mathrm{Uniform}(0, 1)$.
- **Theorem 4** (`Papers.«arxiv-2504.14605».typeIIDerangetropy_uniformPDFReal_ode`,
  `Papers.«arxiv-2504.14605».typeIIDerangetropy_uniformMeasure_ode`,
  `Papers.«arxiv-2504.14605».typeIIDerangetropy_uniformPDFReal_initial_values`): Type-II ODE and
  initial values $\tau_f(0) = 0$, $\tau_f'(0^+) = e$ for $X \sim \mathrm{Uniform}(0, 1)$.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 2.2, Theorem 2 (lines 232–262): `integratingFactorTypeI_ode_reduction`,
    `typeIDerangetropy_uniformPDFReal_ode`, `typeIDerangetropy_uniformPDFReal_initial_values`.
  - Section 3.3, Theorem 4 (lines 383–414): `integratingFactorTypeII_ode_reduction`,
    `typeIIDerangetropy_uniformPDFReal_ode`, `typeIIDerangetropy_uniformPDFReal_initial_values`.

## Formalization notes

- In Theorem 4 (`main.tex`, line 388), the initial conditions print $\rho_f(x)$ in place of
  $\tau_f(x)$; for $X \sim \mathrm{Uniform}(0, 1)$, $(d\rho_f/dF)(0^+) = 24/e \ne e$, whereas
  $(d\tau_f/dF)(0^+) = e$ (`typeIIDerangetropy_uniformPDFReal_initial_values`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped Real ContDiff

namespace Papers.arxiv_2504_14605

/-! ### Integrating-Factor Reductions to `v'' + π^2 v = 0` -/

private lemma hasDerivAt_harmonic_combo (C₁ C₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ C₁ * Real.sin (Real.pi * s) + C₂ * Real.cos (Real.pi * s))
      (C₁ * Real.pi * Real.cos (Real.pi * t) - C₂ * Real.pi * Real.sin (Real.pi * t)) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.cos (Real.pi * t) * (Real.pi * 1))
      t := ((hasDerivAt_id' t).const_mul Real.pi).sin
  have hc : HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.sin (Real.pi * t) * (Real.pi * 1))
      t := ((hasDerivAt_id' t).const_mul Real.pi).cos
  convert (hs.const_mul C₁).fun_add (hc.const_mul C₂) using 1
  ring

private lemma hasDerivAt_harmonic_combo_deriv (C₁ C₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        C₁ * Real.pi * Real.cos (Real.pi * s) - C₂ * Real.pi * Real.sin (Real.pi * s))
      (-Real.pi ^ 2 * (C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t))) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.sin (Real.pi * t) * (Real.pi * 1))
      t := ((hasDerivAt_id' t).const_mul Real.pi).cos
  have hs : HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.cos (Real.pi * t) * (Real.pi * 1))
      t := ((hasDerivAt_id' t).const_mul Real.pi).sin
  convert (hc.const_mul (C₁ * Real.pi)).fun_sub (hs.const_mul (C₂ * Real.pi)) using 1
  ring

/-- General harmonic family $v(z) = C_1 \sin(\pi z) + C_2 \cos(\pi z)$ solves
$v''(z) + \pi^2 v(z) = 0$ on `ℝ`. -/
theorem harmonic_pi_ode (C₁ C₂ z : ℝ) :
    let v := fun t : ℝ ↦ C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t)
    deriv (deriv v) z + Real.pi ^ 2 * v z = 0 := by
  let v : ℝ → ℝ := fun t ↦ C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t)
  let v' : ℝ → ℝ := fun t ↦ C₁ * Real.pi * Real.cos (Real.pi * t) -
      C₂ * Real.pi * Real.sin (Real.pi * t)
  have hev : deriv v = v' := funext fun t ↦ (hasDerivAt_harmonic_combo C₁ C₂ t).deriv
  dsimp only [v] at hev ⊢
  rw [hev, (hasDerivAt_harmonic_combo_deriv C₁ C₂ z).deriv]
  ring

/-- Substituting $u(z) = \mu_1(z) v(z)$ on $(0, 1)$ reduces the second-order nonlinear Type-I
differential operator to $\mu_1(z) (v''(z) + \pi^2 v(z))$. -/
theorem integratingFactorTypeI_ode_reduction {v v' : ℝ → ℝ} {x v'' : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hv : ∀ᶠ t in 𝓝 x, HasDerivAt v (v' t) t) (hv' : HasDerivAt v' v'' x) :
    let u := fun t : ℝ ↦ integratingFactorTypeI t * v t
    deriv (deriv u) x + 2 * Real.log ((1 - x) / x) * deriv u x +
      (Real.pi ^ 2 - (x * (1 - x))⁻¹ + Real.log ((1 - x) / x) ^ 2) * u x =
      integratingFactorTypeI x * (v'' + Real.pi ^ 2 * v x) := by
  let L : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / t)
  let u : ℝ → ℝ := fun t ↦ integratingFactorTypeI t * v t
  let u' : ℝ → ℝ := fun t ↦ -L t * u t + integratingFactorTypeI t * v' t
  have hev_u' : deriv u =ᶠ[𝓝 x] u' := by
    filter_upwards [hv, Ioo_mem_nhds hx0 hx1] with t hvt ht
    have hu_t : HasDerivAt u (u' t) t := by
      convert (hasDerivAt_integratingFactorTypeI ht.1 ht.2).fun_mul hvt using 1
      simp only [u', u, L]
      ring
    exact hu_t.deriv
  have hu_x : HasDerivAt u (u' x) x := by
    convert (hasDerivAt_integratingFactorTypeI hx0 hx1).fun_mul hv.self_of_nhds using 1
    simp only [u', u, L]
    ring
  have hL_der : HasDerivAt L (-(x * (1 - x))⁻¹) x := hasDerivAt_log_one_sub_div hx0 hx1
  have hu'_der : HasDerivAt u'
      (((x * (1 - x))⁻¹ * u x - L x * u' x) +
        ((-L x * integratingFactorTypeI x) * v' x +
          integratingFactorTypeI x * v'')) x := by
    have hA : HasDerivAt (fun t ↦ -L t * u t) ((x * (1 - x))⁻¹ * u x - L x * u' x) x := by
      have hnegL : HasDerivAt (fun t ↦ -L t) ((x * (1 - x))⁻¹) x := by
        simpa using hL_der.fun_neg
      convert hnegL.fun_mul hu_x using 1
      ring
    have hB : HasDerivAt (fun t ↦ integratingFactorTypeI t * v' t)
        ((-L x * integratingFactorTypeI x) * v' x + integratingFactorTypeI x * v'') x :=
      (hasDerivAt_integratingFactorTypeI hx0 hx1).fun_mul hv'
    exact hA.fun_add hB
  dsimp only [u] at hev_u' hu'_der ⊢
  rw [hev_u'.deriv_eq, hu'_der.deriv, hev_u'.self_of_nhds]
  have hid : integratingFactorTypeI x * v' x = u' x + L x * u x := by
    simp only [u', u]
    ring
  change (((x * (1 - x))⁻¹ * u x - L x * u' x) +
      ((-L x * integratingFactorTypeI x) * v' x + integratingFactorTypeI x * v'')) +
      2 * L x * u' x + (Real.pi ^ 2 - (x * (1 - x))⁻¹ + L x ^ 2) * u x =
      integratingFactorTypeI x * (v'' + Real.pi ^ 2 * v x)
  rw [mul_assoc (-L x), hid]
  simp only [u]
  ring

/-- Every function $u(z) = \mu_1(z) (C_1 \sin(\pi z) + C_2 \cos(\pi z))$ solves the Type-I
second-order nonlinear ODE on $(0, 1)$. -/
theorem integratingFactorTypeI_general_solution_ode (C₁ C₂ : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    let u := fun t : ℝ ↦
      integratingFactorTypeI t * (C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t))
    deriv (deriv u) x + 2 * Real.log ((1 - x) / x) * deriv u x +
      (Real.pi ^ 2 - (x * (1 - x))⁻¹ + Real.log ((1 - x) / x) ^ 2) * u x = 0 := by
  let v : ℝ → ℝ := fun t ↦ C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t)
  let v' : ℝ → ℝ := fun t ↦ C₁ * Real.pi * Real.cos (Real.pi * t) -
      C₂ * Real.pi * Real.sin (Real.pi * t)
  have hv : ∀ᶠ t in 𝓝 x, HasDerivAt v (v' t) t :=
    Eventually.of_forall fun t ↦ hasDerivAt_harmonic_combo C₁ C₂ t
  have hv' : HasDerivAt v' (-Real.pi ^ 2 * v x) x :=
    hasDerivAt_harmonic_combo_deriv C₁ C₂ x
  have hred := integratingFactorTypeI_ode_reduction hx0 hx1 hv hv'
  dsimp only [v] at hred
  simpa using hred

/-- Substituting $u(z) = \mu_2(z) v(z)$ on $(0, 1)$ reduces the second-order nonlinear Type-II
differential operator to $\mu_2(z) (v''(z) + \pi^2 v(z))$. -/
theorem integratingFactorTypeII_ode_reduction {v v' : ℝ → ℝ} {x v'' : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hv : ∀ᶠ t in 𝓝 x, HasDerivAt v (v' t) t) (hv' : HasDerivAt v' v'' x) :
    let u := fun t : ℝ ↦ integratingFactorTypeII t * v t
    deriv (deriv u) x - 2 * Real.log ((1 - x) / x) * deriv u x +
      (Real.pi ^ 2 + (x * (1 - x))⁻¹ + Real.log ((1 - x) / x) ^ 2) * u x =
      integratingFactorTypeII x * (v'' + Real.pi ^ 2 * v x) := by
  let L : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / t)
  let u : ℝ → ℝ := fun t ↦ integratingFactorTypeII t * v t
  let u' : ℝ → ℝ := fun t ↦ L t * u t + integratingFactorTypeII t * v' t
  have hev_u' : deriv u =ᶠ[𝓝 x] u' := by
    filter_upwards [hv, Ioo_mem_nhds hx0 hx1] with t hvt ht
    have hu_t : HasDerivAt u (u' t) t := by
      convert (hasDerivAt_integratingFactorTypeII ht.1 ht.2).fun_mul hvt using 1
      simp only [u', u, L]
      ring
    exact hu_t.deriv
  have hu_x : HasDerivAt u (u' x) x := by
    convert (hasDerivAt_integratingFactorTypeII hx0 hx1).fun_mul hv.self_of_nhds using 1
    simp only [u', u, L]
    ring
  have hL_der : HasDerivAt L (-(x * (1 - x))⁻¹) x := hasDerivAt_log_one_sub_div hx0 hx1
  have hu'_der : HasDerivAt u'
      ((-(x * (1 - x))⁻¹ * u x + L x * u' x) +
        ((L x * integratingFactorTypeII x) * v' x +
          integratingFactorTypeII x * v'')) x := by
    have hA : HasDerivAt (fun t ↦ L t * u t) (-(x * (1 - x))⁻¹ * u x + L x * u' x) x :=
      hL_der.fun_mul hu_x
    have hB : HasDerivAt (fun t ↦ integratingFactorTypeII t * v' t)
        ((L x * integratingFactorTypeII x) * v' x + integratingFactorTypeII x * v'') x :=
      (hasDerivAt_integratingFactorTypeII hx0 hx1).fun_mul hv'
    exact hA.fun_add hB
  dsimp only [u] at hev_u' hu'_der ⊢
  rw [hev_u'.deriv_eq, hu'_der.deriv, hev_u'.self_of_nhds]
  have hid : integratingFactorTypeII x * v' x = u' x - L x * u x := by
    simp only [u', u]
    ring
  change ((-(x * (1 - x))⁻¹ * u x + L x * u' x) +
      ((L x * integratingFactorTypeII x) * v' x + integratingFactorTypeII x * v'')) -
      2 * L x * u' x + (Real.pi ^ 2 + (x * (1 - x))⁻¹ + L x ^ 2) * u x =
      integratingFactorTypeII x * (v'' + Real.pi ^ 2 * v x)
  rw [mul_assoc (L x), hid]
  simp only [u]
  ring

/-- Every function $u(z) = \mu_2(z) (C_1 \sin(\pi z) + C_2 \cos(\pi z))$ solves the Type-II
second-order nonlinear ODE on $(0, 1)$. -/
theorem integratingFactorTypeII_general_solution_ode (C₁ C₂ : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    let u := fun t : ℝ ↦
      integratingFactorTypeII t * (C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t))
    deriv (deriv u) x - 2 * Real.log ((1 - x) / x) * deriv u x +
      (Real.pi ^ 2 + (x * (1 - x))⁻¹ + Real.log ((1 - x) / x) ^ 2) * u x = 0 := by
  let v : ℝ → ℝ := fun t ↦ C₁ * Real.sin (Real.pi * t) + C₂ * Real.cos (Real.pi * t)
  let v' : ℝ → ℝ := fun t ↦ C₁ * Real.pi * Real.cos (Real.pi * t) -
      C₂ * Real.pi * Real.sin (Real.pi * t)
  have hv : ∀ᶠ t in 𝓝 x, HasDerivAt v (v' t) t :=
    Eventually.of_forall fun t ↦ hasDerivAt_harmonic_combo C₁ C₂ t
  have hv' : HasDerivAt v' (-Real.pi ^ 2 * v x) x :=
    hasDerivAt_harmonic_combo_deriv C₁ C₂ x
  have hred := integratingFactorTypeII_ode_reduction hx0 hx1 hv hv'
  dsimp only [v] at hred
  simpa using hred

/-! ### Uniform(0, 1) ODEs and Initial Conditions (Theorems 2 & 4) -/

private lemma typeIDerangetropy_uniformPDFReal_eqOn_Ioo :
    Set.EqOn (typeIDerangetropy (uniformPDFReal 0 1))
      (fun x : ℝ ↦ integratingFactorTypeI x *
        ((24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * x) + 0 * Real.cos (Real.pi * x)))
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  dsimp only
  rw [typeIDerangetropy_def, integratingFactorTypeI_def,
    realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le, uniformPDFReal_zero_one_of_mem_Ioo hx]
  ring

private lemma typeIIDerangetropy_uniformPDFReal_eqOn_Ioo :
    Set.EqOn (typeIIDerangetropy (uniformPDFReal 0 1))
      (fun x : ℝ ↦ integratingFactorTypeII x *
        ((Real.exp 1 / Real.pi) * Real.sin (Real.pi * x) + 0 * Real.cos (Real.pi * x)))
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  dsimp only
  rw [typeIIDerangetropy_def, integratingFactorTypeII_def,
    realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le, uniformPDFReal_zero_one_of_mem_Ioo hx,
    div_eq_mul_inv]
  ring

/-- For $X \sim \mathrm{Uniform}(0, 1)$, $\rho_f$ is $C^\infty$ on $(0, 1)$. -/
theorem contDiffOn_typeIDerangetropy_uniformPDFReal :
    ContDiffOn ℝ ∞ (typeIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
  refine ContDiffOn.congr ?_ typeIDerangetropy_uniformPDFReal_eqOn_Ioo
  have hv : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * x) +
        0 * Real.cos (Real.pi * x)) (Set.Ioo (0 : ℝ) 1) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).contDiffOn
  exact contDiffOn_integratingFactorTypeI.mul hv

/-- For $X \sim \mathrm{Uniform}(0, 1)$, $\tau_f$ is $C^\infty$ on $(0, 1)$. -/
theorem contDiffOn_typeIIDerangetropy_uniformPDFReal :
    ContDiffOn ℝ ∞ (typeIIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
  refine ContDiffOn.congr ?_ typeIIDerangetropy_uniformPDFReal_eqOn_Ioo
  have hv : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ (Real.exp 1 / Real.pi) * Real.sin (Real.pi * x) +
        0 * Real.cos (Real.pi * x)) (Set.Ioo (0 : ℝ) 1) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).contDiffOn
  exact contDiffOn_integratingFactorTypeII.mul hv

/-- Second-order nonlinear ODE for Type-I derangetropy of $\mathrm{Uniform}(0, 1)$:
with PDF `f = uniformPDFReal 0 1` and CDF `F = realCdf (uniformPDFReal 0 1)` (so $F(x) = x$ on
$(0, 1)$), for every $x \in (0, 1)$,
$$\frac{d^2 \rho_f(x)}{d F(x)^2} + 2 \log\left(\frac{1 - F(x)}{F(x)}\right)
\frac{d \rho_f(x)}{d F(x)} + \left[\pi^2 - \frac{1}{F(x)(1 - F(x))} +
\log^2\left(\frac{1 - F(x)}{F(x)}\right)\right] \rho_f(x) = 0.$$ -/
theorem typeIDerangetropy_uniformPDFReal_ode {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (deriv (typeIDerangetropy (uniformPDFReal 0 1))) x +
      2 * Real.log ((1 - realCdf (uniformPDFReal 0 1) x) / realCdf (uniformPDFReal 0 1) x) *
        deriv (typeIDerangetropy (uniformPDFReal 0 1)) x +
      (Real.pi ^ 2 -
        (realCdf (uniformPDFReal 0 1) x * (1 - realCdf (uniformPDFReal 0 1) x))⁻¹ +
        Real.log ((1 - realCdf (uniformPDFReal 0 1) x) /
          realCdf (uniformPDFReal 0 1) x) ^ 2) *
        typeIDerangetropy (uniformPDFReal 0 1) x = 0 := by
  let u : ℝ → ℝ := fun t ↦ integratingFactorTypeI t *
    ((24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * t) + 0 * Real.cos (Real.pi * t))
  have hev : typeIDerangetropy (uniformPDFReal 0 1) =ᶠ[𝓝 x] u := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact typeIDerangetropy_uniformPDFReal_eqOn_Ioo ht
  have hev_d : deriv (typeIDerangetropy (uniformPDFReal 0 1)) =ᶠ[𝓝 x] deriv u := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    have hloc : typeIDerangetropy (uniformPDFReal 0 1) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact typeIDerangetropy_uniformPDFReal_eqOn_Ioo hs
    exact hloc.deriv_eq
  rw [hev_d.deriv_eq, hev_d.self_of_nhds, hev.self_of_nhds,
    realCdf_uniformPDFReal_of_mem_Icc hx0.le hx1.le]
  exact integratingFactorTypeI_general_solution_ode (24 / (Real.pi * Real.exp 1)) 0 hx0 hx1

/-- Random-variable formulation of the Type-I uniform ODE for any `X : Ω → ℝ` with
`HasLaw X (uniformMeasure 0 1) P`: the law-induced Type-I functional
$t \mapsto \frac{24}{\pi e} \sin(\pi F_X(t)) F_X(t)^{F_X(t)} (1 - F_X(t))^{1 - F_X(t)} F_X'(t)$
agrees with `typeIDerangetropy (uniformPDFReal 0 1)` on $(0, 1)$ and satisfies the second-order
nonlinear differential equation. -/
theorem typeIDerangetropy_uniformMeasure_ode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let F := cdf (Measure.map X P)
    let ρX := fun t : ℝ ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * F t) *
      (F t) ^ (F t) * (1 - F t) ^ (1 - F t) * deriv F t
    ρX x = typeIDerangetropy (uniformPDFReal 0 1) x ∧
      deriv (deriv ρX) x +
        2 * Real.log ((1 - F x) / F x) * deriv ρX x +
        (Real.pi ^ 2 - (F x * (1 - F x))⁻¹ + Real.log ((1 - F x) / F x) ^ 2) * ρX x = 0 := by
  let F : ℝ → ℝ := cdf (Measure.map X P)
  let ρX : ℝ → ℝ := fun t ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * F t) *
    (F t) ^ (F t) * (1 - F t) ^ (1 - F t) * deriv F t
  have hF_eq : F = realCdf (uniformPDFReal 0 1) :=
    funext (cdf_hasLaw_uniformMeasure_eq_realCdf hX)
  have hρ_eqOn : Set.EqOn ρX (typeIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have hF_id : Set.EqOn F id (Set.Ioo (0 : ℝ) 1) := fun s hs ↦ by
      rw [hF_eq, realCdf_uniformPDFReal_of_mem_Icc hs.1.le hs.2.le]
      rfl
    have hdF : deriv F t = 1 := by
      rw [hF_id.deriv isOpen_Ioo ht, deriv_id]
    dsimp only [ρX]
    rw [hdF, hF_eq, typeIDerangetropy_def, uniformPDFReal_zero_one_of_mem_Ioo ht]
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hρx : ρX x = typeIDerangetropy (uniformPDFReal 0 1) x := hρ_eqOn hx
  have hd1 := hρ_eqOn.deriv isOpen_Ioo
  have hd2 := hd1.deriv isOpen_Ioo
  dsimp only [F, ρX] at hρx hd1 hd2 ⊢
  refine ⟨hρx, ?_⟩
  rw [hd2 hx, hd1 hx, hρx]
  simp_rw [cdf_hasLaw_uniformMeasure_eq_realCdf hX]
  exact typeIDerangetropy_uniformPDFReal_ode hx0 hx1

private lemma Ioo_zero_one_mem_nhdsWithin_Ioi :
    Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with x hx0 hx1
  exact ⟨hx0, hx1⟩

private lemma tendsto_sin_pi_mul_div_self :
    Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x) / x) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x)) Real.pi 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul Real.pi).sin
    simpa using h
  have hsl : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x) - Real.sin (Real.pi * 0)) / (x - 0))
      (𝓝[≠] 0) (𝓝 Real.pi) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ slope_def_field _ _ _
  simp only [mul_zero, Real.sin_zero, sub_zero] at hsl
  exact hsl.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')

private lemma tendsto_self_rpow_self_nhdsWithin_Ioi :
    Tendsto (fun x : ℝ ↦ x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have hnegMul : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ -(Real.negMulLog x)) 0 :=
      Real.continuous_negMulLog.neg.continuousAt
    have h0 : (fun x : ℝ ↦ x * Real.log x) = fun x : ℝ ↦ -(Real.negMulLog x) := by
      ext x
      rw [Real.negMulLog]
      ring
    rw [h0]
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (x * Real.log x)) (𝓝[>] 0) (𝓝 1) := by
    have hcomp := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hnegMul
    simpa [Function.comp_def] using hcomp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.rpow_def_of_pos hx, mul_comm]

private lemma tendsto_one_sub_rpow_one_sub :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ (1 - x)) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-Real.negMulLog (1 - x))) :=
    Real.continuous_exp.comp
      (Real.continuous_negMulLog.neg.comp (continuous_const.sub continuous_id))
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-Real.negMulLog (1 - x))) (𝓝 0) (𝓝 1) := by
    simpa [Real.negMulLog] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  refine hlim.congr' ?_
  filter_upwards [Iic_mem_nhds zero_lt_one] with x (hx : x ≤ 1)
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx
  rcases eq_or_lt_of_le hx1 with h0 | hpos
  · rw [← h0]
    simp [Real.negMulLog]
  · rw [Real.rpow_def_of_pos hpos, Real.negMulLog]
    ring_nf

/-- Initial conditions at `F(x) = 0` for Type-I derangetropy of $\mathrm{Uniform}(0, 1)$:
$\rho_f(0) = 0$, $\lim_{x \to 0^+} \rho_f(x) = 0$, and both the right-hand derivative at `0` and
$\lim_{x \to 0^+} \rho_f'(x)$ equal $\frac{24}{e}$. -/
theorem typeIDerangetropy_uniformPDFReal_initial_values :
    typeIDerangetropy (uniformPDFReal 0 1) 0 = 0 ∧
      Tendsto (typeIDerangetropy (uniformPDFReal 0 1)) (𝓝[>] 0) (𝓝 0) ∧
      HasDerivWithinAt (typeIDerangetropy (uniformPDFReal 0 1)) (24 / Real.exp 1)
        (Set.Ici 0) 0 ∧
      Tendsto (deriv (typeIDerangetropy (uniformPDFReal 0 1))) (𝓝[>] 0)
        (𝓝 (24 / Real.exp 1)) := by
  have h0 : typeIDerangetropy (uniformPDFReal 0 1) 0 = 0 := by
    rw [typeIDerangetropy_def, uniformPDFReal_zero_one_of_notMem_Ioc (by simp), mul_zero]
  have hslope : Tendsto
      (fun x : ℝ ↦ (typeIDerangetropy (uniformPDFReal 0 1) x -
        typeIDerangetropy (uniformPDFReal 0 1) 0) / (x - 0))
      (𝓝[>] 0) (𝓝 (24 / Real.exp 1)) := by
    have hprod : Tendsto (fun x : ℝ ↦
        (24 / (Real.pi * Real.exp 1)) * (Real.sin (Real.pi * x) / x) *
          (x ^ x) * ((1 - x) ^ (1 - x)))
        (𝓝[>] 0) (𝓝 ((24 / (Real.pi * Real.exp 1)) * Real.pi * 1 * 1)) :=
      (((tendsto_const_nhds.mul tendsto_sin_pi_mul_div_self).mul
        tendsto_self_rpow_self_nhdsWithin_Ioi).mul
        (tendsto_one_sub_rpow_one_sub.mono_left nhdsWithin_le_nhds))
    have hlim_eq : (24 / (Real.pi * Real.exp 1)) * Real.pi * 1 * 1 = 24 / Real.exp 1 := by
      field_simp [Real.pi_ne_zero]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_zero_one_mem_nhdsWithin_Ioi] with x hx
    rw [h0, sub_zero, sub_zero, typeIDerangetropy_def,
      realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le, uniformPDFReal_zero_one_of_mem_Ioo hx]
    ring
  have hderiv_within :
      HasDerivWithinAt (typeIDerangetropy (uniformPDFReal 0 1)) (24 / Real.exp 1)
        (Set.Ici 0) 0 := by
    have hdiff_s : (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩
    have hIoo : HasDerivWithinAt (typeIDerangetropy (uniformPDFReal 0 1)) (24 / Real.exp 1)
        (Set.Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_s]
      exact hslope.congr fun x ↦ (slope_def_field _ _ _).symm
    exact hIoo.Ici_of_Ioi
  have hval_lim : Tendsto (typeIDerangetropy (uniformPDFReal 0 1)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦
        ((typeIDerangetropy (uniformPDFReal 0 1) x -
          typeIDerangetropy (uniformPDFReal 0 1) 0) / (x - 0)) * x)
        (𝓝[>] 0) (𝓝 ((24 / Real.exp 1) * 0)) :=
      hslope.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [h0, sub_zero, sub_zero, div_mul_cancel₀ _ hx.ne']
  have hderiv_lim : Tendsto (deriv (typeIDerangetropy (uniformPDFReal 0 1))) (𝓝[>] 0)
      (𝓝 (24 / Real.exp 1)) := by
    have hsin_log : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have hnegMul : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ -(Real.negMulLog x)) 0 :=
          Real.continuous_negMulLog.neg.continuousAt
        have h0' : (fun x : ℝ ↦ x * Real.log x) = fun x : ℝ ↦ -(Real.negMulLog x) := by
          ext x
          rw [Real.negMulLog]
          ring
        rw [h0']
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hm := tendsto_sin_pi_mul_div_self.mul hnegMul
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      field_simp [hx.ne']
    have hsin_log1 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log (1 - x))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log (1 - x)) 0 := by
        refine (by fun_prop : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x))).continuousAt.mul ?_
        exact (Real.continuousAt_log (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Tendsto (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have hc : Continuous (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htot : Tendsto (fun x : ℝ ↦
        (24 / (Real.pi * Real.exp 1)) * (x ^ x * (1 - x) ^ (1 - x)) *
          (Real.pi * Real.cos (Real.pi * x) + Real.sin (Real.pi * x) * Real.log x -
            Real.sin (Real.pi * x) * Real.log (1 - x)))
        (𝓝[>] 0) (𝓝 ((24 / (Real.pi * Real.exp 1)) * (1 * 1) * (Real.pi + 0 - 0))) :=
      ((tendsto_const_nhds.mul (tendsto_self_rpow_self_nhdsWithin_Ioi.mul
        (tendsto_one_sub_rpow_one_sub.mono_left nhdsWithin_le_nhds))).mul
        ((hcos.add hsin_log).sub hsin_log1))
    have hlim_eq : (24 / (Real.pi * Real.exp 1)) * (1 * 1) * (Real.pi + 0 - 0) =
        24 / Real.exp 1 := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_zero_one_mem_nhdsWithin_Ioi] with x hx
    have hF_der : HasDerivAt (realCdf (uniformPDFReal 0 1)) (uniformPDFReal 0 1 x) x := by
      have hev : realCdf (uniformPDFReal 0 1) =ᶠ[𝓝 x] id := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact realCdf_uniformPDFReal_of_mem_Icc ht.1.le ht.2.le
      rw [uniformPDFReal_zero_one_of_mem_Ioo hx]
      exact (hasDerivAt_id x).congr_of_eventuallyEq hev
    have hf_der : HasDerivAt (uniformPDFReal 0 1) 0 x := by
      have hev : uniformPDFReal 0 1 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact uniformPDFReal_zero_one_of_mem_Ioo ht
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
    have hF0 : 0 < realCdf (uniformPDFReal 0 1) x := by
      rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le]
      exact hx.1
    have hF1 : realCdf (uniformPDFReal 0 1) x < 1 := by
      rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le]
      exact hx.2
    have hd := hasDerivAt_typeIDerangetropy hF_der hf_der hF0 hF1
      (by rw [uniformPDFReal_zero_one_of_mem_Ioo hx]; exact one_ne_zero)
    rw [hd.deriv, typeIDerangetropy_def, realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le,
      uniformPDFReal_zero_one_of_mem_Ioo hx]
    have hsin_ne : Real.sin (Real.pi * x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2)).ne'
    rw [Real.cot_eq_cos_div_sin, Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']
    field_simp [hsin_ne]
    ring
  exact ⟨h0, hval_lim, hderiv_within, hderiv_lim⟩

/-- Second-order nonlinear ODE for Type-II derangetropy of $\mathrm{Uniform}(0, 1)$:
with PDF `f = uniformPDFReal 0 1` and CDF `F = realCdf (uniformPDFReal 0 1)` (so $F(x) = x$ on
$(0, 1)$), for every $x \in (0, 1)$,
$$\frac{d^2 \tau_f(x)}{d F(x)^2} - 2 \log\left(\frac{1 - F(x)}{F(x)}\right)
\frac{d \tau_f(x)}{d F(x)} + \left[\pi^2 + \frac{1}{F(x)(1 - F(x))} +
\log^2\left(\frac{1 - F(x)}{F(x)}\right)\right] \tau_f(x) = 0.$$ -/
theorem typeIIDerangetropy_uniformPDFReal_ode {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (deriv (typeIIDerangetropy (uniformPDFReal 0 1))) x -
      2 * Real.log ((1 - realCdf (uniformPDFReal 0 1) x) / realCdf (uniformPDFReal 0 1) x) *
        deriv (typeIIDerangetropy (uniformPDFReal 0 1)) x +
      (Real.pi ^ 2 +
        (realCdf (uniformPDFReal 0 1) x * (1 - realCdf (uniformPDFReal 0 1) x))⁻¹ +
        Real.log ((1 - realCdf (uniformPDFReal 0 1) x) /
          realCdf (uniformPDFReal 0 1) x) ^ 2) *
        typeIIDerangetropy (uniformPDFReal 0 1) x = 0 := by
  let u : ℝ → ℝ := fun t ↦ integratingFactorTypeII t *
    ((Real.exp 1 / Real.pi) * Real.sin (Real.pi * t) + 0 * Real.cos (Real.pi * t))
  have hev : typeIIDerangetropy (uniformPDFReal 0 1) =ᶠ[𝓝 x] u := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact typeIIDerangetropy_uniformPDFReal_eqOn_Ioo ht
  have hev_d : deriv (typeIIDerangetropy (uniformPDFReal 0 1)) =ᶠ[𝓝 x] deriv u := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    have hloc : typeIIDerangetropy (uniformPDFReal 0 1) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact typeIIDerangetropy_uniformPDFReal_eqOn_Ioo hs
    exact hloc.deriv_eq
  rw [hev_d.deriv_eq, hev_d.self_of_nhds, hev.self_of_nhds,
    realCdf_uniformPDFReal_of_mem_Icc hx0.le hx1.le]
  exact integratingFactorTypeII_general_solution_ode (Real.exp 1 / Real.pi) 0 hx0 hx1

/-- Random-variable formulation of the Type-II uniform ODE for any `X : Ω → ℝ` with
`HasLaw X (uniformMeasure 0 1) P`: the law-induced Type-II functional
$t \mapsto \frac{e}{\pi} \frac{\sin(\pi F_X(t))}{F_X(t)^{F_X(t)} (1 - F_X(t))^{1 - F_X(t)}} F_X'(t)$
agrees with `typeIIDerangetropy (uniformPDFReal 0 1)` on $(0, 1)$ and satisfies the second-order
nonlinear differential equation. -/
theorem typeIIDerangetropy_uniformMeasure_ode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let F := cdf (Measure.map X P)
    let τX := fun t : ℝ ↦ (Real.exp 1 / Real.pi) *
      (Real.sin (Real.pi * F t) / ((F t) ^ (F t) * (1 - F t) ^ (1 - F t))) * deriv F t
    τX x = typeIIDerangetropy (uniformPDFReal 0 1) x ∧
      deriv (deriv τX) x -
        2 * Real.log ((1 - F x) / F x) * deriv τX x +
        (Real.pi ^ 2 + (F x * (1 - F x))⁻¹ + Real.log ((1 - F x) / F x) ^ 2) * τX x = 0 := by
  let F : ℝ → ℝ := cdf (Measure.map X P)
  let τX : ℝ → ℝ := fun t ↦ (Real.exp 1 / Real.pi) *
    (Real.sin (Real.pi * F t) / ((F t) ^ (F t) * (1 - F t) ^ (1 - F t))) * deriv F t
  have hF_eq : F = realCdf (uniformPDFReal 0 1) :=
    funext (cdf_hasLaw_uniformMeasure_eq_realCdf hX)
  have hτ_eqOn : Set.EqOn τX (typeIIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have hF_id : Set.EqOn F id (Set.Ioo (0 : ℝ) 1) := fun s hs ↦ by
      rw [hF_eq, realCdf_uniformPDFReal_of_mem_Icc hs.1.le hs.2.le]
      rfl
    have hdF : deriv F t = 1 := by
      rw [hF_id.deriv isOpen_Ioo ht, deriv_id]
    dsimp only [τX]
    rw [hdF, hF_eq, typeIIDerangetropy_def, uniformPDFReal_zero_one_of_mem_Ioo ht]
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hτx : τX x = typeIIDerangetropy (uniformPDFReal 0 1) x := hτ_eqOn hx
  have hd1 := hτ_eqOn.deriv isOpen_Ioo
  have hd2 := hd1.deriv isOpen_Ioo
  dsimp only [F, τX] at hτx hd1 hd2 ⊢
  refine ⟨hτx, ?_⟩
  rw [hd2 hx, hd1 hx, hτx]
  simp_rw [cdf_hasLaw_uniformMeasure_eq_realCdf hX]
  exact typeIIDerangetropy_uniformPDFReal_ode hx0 hx1

/-- Initial conditions at `F(x) = 0` for Type-II derangetropy of $\mathrm{Uniform}(0, 1)$:
$\tau_f(0) = 0$, $\lim_{x \to 0^+} \tau_f(x) = 0$, and both the right-hand derivative at `0` and
$\lim_{x \to 0^+} \tau_f'(x)$ equal $e$. -/
theorem typeIIDerangetropy_uniformPDFReal_initial_values :
    typeIIDerangetropy (uniformPDFReal 0 1) 0 = 0 ∧
      Tendsto (typeIIDerangetropy (uniformPDFReal 0 1)) (𝓝[>] 0) (𝓝 0) ∧
      HasDerivWithinAt (typeIIDerangetropy (uniformPDFReal 0 1)) (Real.exp 1) (Set.Ici 0) 0 ∧
      Tendsto (deriv (typeIIDerangetropy (uniformPDFReal 0 1))) (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  have h0 : typeIIDerangetropy (uniformPDFReal 0 1) 0 = 0 := by
    rw [typeIIDerangetropy_def, uniformPDFReal_zero_one_of_notMem_Ioc (by simp), mul_zero]
  have hden_lim : Tendsto (fun x : ℝ ↦ (x ^ x * (1 - x) ^ (1 - x))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hprod := tendsto_self_rpow_self_nhdsWithin_Ioi.mul
      (tendsto_one_sub_rpow_one_sub.mono_left nhdsWithin_le_nhds)
    simpa using hprod.inv₀ (by norm_num)
  have hslope : Tendsto
      (fun x : ℝ ↦ (typeIIDerangetropy (uniformPDFReal 0 1) x -
        typeIIDerangetropy (uniformPDFReal 0 1) 0) / (x - 0))
      (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
    have hprod : Tendsto (fun x : ℝ ↦
        (Real.exp 1 / Real.pi) * (Real.sin (Real.pi * x) / x) *
          (x ^ x * (1 - x) ^ (1 - x))⁻¹)
        (𝓝[>] 0) (𝓝 ((Real.exp 1 / Real.pi) * Real.pi * 1)) :=
      ((tendsto_const_nhds.mul tendsto_sin_pi_mul_div_self).mul hden_lim)
    have hlim_eq : (Real.exp 1 / Real.pi) * Real.pi * 1 = Real.exp 1 := by
      field_simp [Real.pi_ne_zero]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_zero_one_mem_nhdsWithin_Ioi] with x hx
    rw [h0, sub_zero, sub_zero, typeIIDerangetropy_def,
      realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le, uniformPDFReal_zero_one_of_mem_Ioo hx]
    ring
  have hderiv_within :
      HasDerivWithinAt (typeIIDerangetropy (uniformPDFReal 0 1)) (Real.exp 1) (Set.Ici 0) 0 := by
    have hdiff_s : (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩
    have hIoo : HasDerivWithinAt (typeIIDerangetropy (uniformPDFReal 0 1)) (Real.exp 1)
        (Set.Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_s]
      exact hslope.congr fun x ↦ (slope_def_field _ _ _).symm
    exact hIoo.Ici_of_Ioi
  have hval_lim : Tendsto (typeIIDerangetropy (uniformPDFReal 0 1)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦
        ((typeIIDerangetropy (uniformPDFReal 0 1) x -
          typeIIDerangetropy (uniformPDFReal 0 1) 0) / (x - 0)) * x)
        (𝓝[>] 0) (𝓝 (Real.exp 1 * 0)) :=
      hslope.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [h0, sub_zero, sub_zero, div_mul_cancel₀ _ hx.ne']
  have hderiv_lim : Tendsto (deriv (typeIIDerangetropy (uniformPDFReal 0 1))) (𝓝[>] 0)
      (𝓝 (Real.exp 1)) := by
    have hsin_log : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have hnegMul : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ -(Real.negMulLog x)) 0 :=
          Real.continuous_negMulLog.neg.continuousAt
        have h0' : (fun x : ℝ ↦ x * Real.log x) = fun x : ℝ ↦ -(Real.negMulLog x) := by
          ext x
          rw [Real.negMulLog]
          ring
        rw [h0']
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hm := tendsto_sin_pi_mul_div_self.mul hnegMul
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      field_simp [hx.ne']
    have hsin_log1 : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log (1 - x))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.sin (Real.pi * x) * Real.log (1 - x)) 0 := by
        refine (by fun_prop : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x))).continuousAt.mul ?_
        exact (Real.continuousAt_log (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Tendsto (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have hc : Continuous (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htot : Tendsto (fun x : ℝ ↦
        (Real.exp 1 / Real.pi) * (x ^ x * (1 - x) ^ (1 - x))⁻¹ *
          (Real.pi * Real.cos (Real.pi * x) - Real.sin (Real.pi * x) * Real.log x +
            Real.sin (Real.pi * x) * Real.log (1 - x)))
        (𝓝[>] 0) (𝓝 ((Real.exp 1 / Real.pi) * 1 * (Real.pi - 0 + 0))) :=
      ((tendsto_const_nhds.mul hden_lim).mul ((hcos.sub hsin_log).add hsin_log1))
    have hlim_eq : (Real.exp 1 / Real.pi) * 1 * (Real.pi - 0 + 0) = Real.exp 1 := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_zero_one_mem_nhdsWithin_Ioi] with x hx
    have hF_der : HasDerivAt (realCdf (uniformPDFReal 0 1)) (uniformPDFReal 0 1 x) x := by
      have hev : realCdf (uniformPDFReal 0 1) =ᶠ[𝓝 x] id := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact realCdf_uniformPDFReal_of_mem_Icc ht.1.le ht.2.le
      rw [uniformPDFReal_zero_one_of_mem_Ioo hx]
      exact (hasDerivAt_id x).congr_of_eventuallyEq hev
    have hf_der : HasDerivAt (uniformPDFReal 0 1) 0 x := by
      have hev : uniformPDFReal 0 1 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact uniformPDFReal_zero_one_of_mem_Ioo ht
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
    have hF0 : 0 < realCdf (uniformPDFReal 0 1) x := by
      rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le]
      exact hx.1
    have hF1 : realCdf (uniformPDFReal 0 1) x < 1 := by
      rw [realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le]
      exact hx.2
    have hd := hasDerivAt_typeIIDerangetropy hF_der hf_der hF0 hF1
      (by rw [uniformPDFReal_zero_one_of_mem_Ioo hx]; exact one_ne_zero)
    rw [hd.deriv, typeIIDerangetropy_def, realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le,
      uniformPDFReal_zero_one_of_mem_Ioo hx]
    have hsin_ne : Real.sin (Real.pi * x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2)).ne'
    rw [Real.cot_eq_cos_div_sin, Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']
    field_simp [hsin_ne]
    ring
  exact ⟨h0, hval_lim, hderiv_within, hderiv_lim⟩

end Papers.arxiv_2504_14605
