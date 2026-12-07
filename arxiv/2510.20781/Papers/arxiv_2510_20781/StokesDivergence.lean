module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Outer WKBJ Singularity Structure and Factorial-Over-Power Divergence

This module formalizes the outer WKBJ singularity structure and late-term factorial-over-power
divergence for the singularly perturbed amplitude hierarchy in `arXiv:2510.20781`
(`arXiv:2510.20781v1`) under standard Lean axioms.

Whenever an outer expansion term fails to be smooth at the turning/concentration point $u = u^*$,
the homogeneous outer solution $q_h(u)$ introduces an algebraic branch/pole of order
$h_0 = \mathcal{D}(u^*) k^2 / \lambda$ while any $C^2$ particular solution $q_p(u)$ vanishes
linearly at $u^*$. Under the recursive outer hierarchy, each step differentiates twice and divides
by $u - u^*$, increasing the pole order by $2$ at every order $j$ and generating unconditional
factorial-over-power divergence $|q_j(u) \varepsilon^j| \to +\infty$ for all $u \ne u^*$ and
$\varepsilon \ne 0$.

## Main declarations

* `Papers.arxiv_2510_20781.stokesDiffRatio`: rescaled diffusivity ratio
  $h(u) = \mathcal{D}(u) k^2 / \lambda$.
* `Papers.arxiv_2510_20781.stokesSingulant`: outer factorial-over-power singulant
  $v(u) = -(u - u^*)^2 / 2$, satisfying the eikonal balance $(u - u^*) v' + (v')^2 = 0$.
* `Papers.arxiv_2510_20781.stokesHomogeneousQhFrom` and
  `Papers.arxiv_2510_20781.stokesHomogeneousQh`: outer homogeneous solutions $q_h(u)$,
  satisfying $\lambda(u - u^*) q_h' + \mathcal{D}(u) k^2 q_h = 0$ and the singular power law
  $(u - u^*)^{h_0} q_h(u) \to a > 0$ as $u \to (u^*)^+$.
* `Papers.arxiv_2510_20781.stokesParticularLocal_isBigO`: local smoothness and linear slope
  $q_p(u) = \frac{C_{\mathrm{rhs}}}{\mathcal{D}(u^*) k^2 + \lambda}(u - u^*) +
  \mathcal{O}((u - u^*)^2)$ of $C^2$ particular solutions at $u^*$.
* `Papers.arxiv_2510_20781.stokesGamma` and `Papers.arxiv_2510_20781.stokesKappa`: late-term
  shift $\gamma = h_0 - 3/2$ and exponent $\kappa(u)$, solving the exact $\kappa$-ODE.
* `Papers.arxiv_2510_20781.stokesLateTerm` and `Papers.arxiv_2510_20781.stokesPoleTerm`:
  late-term factorial-over-power ansatz and exact singular recurrence poles (for general first
  singular index $j' \ge 0$), with closed-form ratio matching $\Gamma(z + 1) = z \Gamma(z)$ up to
  $\mathcal{O}(1/j)$ and unconditional divergence $|q_j(u) \varepsilon^j| \to +\infty$ for all
  $u \ne u^*$, $\varepsilon \ne 0$.

## Source correspondence

* Appendix A (lines 735–813 of `main.tex` in `arXiv:2510.20781v1`):
  Eq. (A.1),
  Eq. (A.13).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20781

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Outer diffusivity ratio, singulant, and homogeneous solution -/

/-- Rescaled outer diffusivity ratio $h(u) = \mathcal{D}(u) k^2 / \lambda$. -/
def stokesDiffRatio (D : ℝ → ℝ) (k lam u : ℝ) : ℝ :=
  D u * k ^ 2 / lam

/-- Defining formula for `stokesDiffRatio`. -/
theorem stokesDiffRatio_def (D : ℝ → ℝ) (k lam u : ℝ) :
    stokesDiffRatio D k lam u = D u * k ^ 2 / lam := by
  rfl

/-- Simp evaluation lemma for `stokesDiffRatio`. -/
@[simp, grind =]
theorem stokesDiffRatio_apply (D : ℝ → ℝ) (k lam u : ℝ) :
    stokesDiffRatio D k lam u = D u * k ^ 2 / lam := by
  rfl

/-- Strict positivity of $h(u) = \mathcal{D}(u) k^2 / \lambda$ when $\mathcal{D}(u) > 0$,
$k \ne 0$, and $\lambda > 0$. -/
theorem stokesDiffRatio_pos {D : ℝ → ℝ} {k lam u : ℝ}
    (hD : 0 < D u) (hk : k ≠ 0) (hlam : 0 < lam) :
    0 < stokesDiffRatio D k lam u := by
  rw [stokesDiffRatio_def]
  positivity

/-- Outer factorial-over-power singulant $v(u) = -(u - u^*)^2 / 2$. -/
def stokesSingulant (uStar u : ℝ) : ℝ :=
  -(u - uStar) ^ 2 / 2

/-- Defining formula for `stokesSingulant`. -/
theorem stokesSingulant_def (uStar u : ℝ) :
    stokesSingulant uStar u = -(u - uStar) ^ 2 / 2 := by
  rfl

/-- Simp evaluation lemma for `stokesSingulant`. -/
@[simp, grind =]
theorem stokesSingulant_apply (uStar u : ℝ) :
    stokesSingulant uStar u = -(u - uStar) ^ 2 / 2 := by
  rfl

/-- Exact derivative of the outer singulant: $v'(u) = -(u - u^*)$. -/
theorem hasDerivAt_stokesSingulant (uStar u : ℝ) :
    HasDerivAt (stokesSingulant uStar) (-(u - uStar)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - uStar) ^ 2) (2 * (u - uStar) ^ 1 * 1) u :=
    ((hasDerivAt_id u).sub_const uStar).fun_pow 2
  have h2 : HasDerivAt (fun x : ℝ ↦ -(x - uStar) ^ 2 / 2) (-(2 * (u - uStar) ^ 1 * 1) / 2) u :=
    h1.neg.div_const 2
  have hfn : stokesSingulant uStar = fun x : ℝ ↦ -(x - uStar) ^ 2 / 2 :=
    funext (stokesSingulant_def uStar)
  rw [hfn]
  refine h2.congr_deriv ?_
  ring

/-- Derivative formula for `stokesSingulant`. -/
@[simp]
theorem stokesSingulant_deriv (uStar u : ℝ) :
    deriv (stokesSingulant uStar) u = -(u - uStar) :=
  (hasDerivAt_stokesSingulant uStar u).deriv

/-- Absolute value of the real singulant equals $(u - u^*)^2 / 2$. -/
theorem abs_stokesSingulant (uStar u : ℝ) :
    |stokesSingulant uStar u| = (u - uStar) ^ 2 / 2 := by
  rw [stokesSingulant_def, neg_div, abs_neg, abs_of_nonneg (by positivity)]

/-- Leading-order $\mathcal{O}(j^3)$ eikonal balance $(u - u^*) v'(u) + (v'(u))^2 = 0$ for the
outer singulant $v(u) = -(u - u^*)^2 / 2$. -/
theorem stokesSingulant_eikonal (uStar u : ℝ) :
    (u - uStar) * deriv (stokesSingulant uStar) u + (deriv (stokesSingulant uStar) u) ^ 2 = 0 := by
  rw [stokesSingulant_deriv]
  ring

/-- Subleading transport factor $(u - u^*) v(u) + 2 v(u) v'(u) = (u - u^*)^3 / 2$ for the outer
singulant $v(u) = -(u - u^*)^2 / 2$. -/
theorem stokesSingulant_transport_factor (uStar u : ℝ) :
    (u - uStar) * stokesSingulant uStar u +
      2 * stokesSingulant uStar u * deriv (stokesSingulant uStar) u =
      (u - uStar) ^ 3 / 2 := by
  rw [stokesSingulant_def, stokesSingulant_deriv]
  ring

/-- General-basepoint outer homogeneous solution
$q_h(u; u_0) = \exp(-\int_{u_0}^u \frac{h(v)}{v - u^*}\,\mathrm{d}v)$. -/
def stokesHomogeneousQhFrom (D : ℝ → ℝ) (k lam uStar u₀ u : ℝ) : ℝ :=
  Real.exp (-∫ v in u₀..u, stokesDiffRatio D k lam v / (v - uStar))

/-- Defining formula for `stokesHomogeneousQhFrom`. -/
theorem stokesHomogeneousQhFrom_def (D : ℝ → ℝ) (k lam uStar u₀ u : ℝ) :
    stokesHomogeneousQhFrom D k lam uStar u₀ u =
      Real.exp (-∫ v in u₀..u, stokesDiffRatio D k lam v / (v - uStar)) := by
  rfl

/-- Simp evaluation lemma for `stokesHomogeneousQhFrom`. -/
@[simp, grind =]
theorem stokesHomogeneousQhFrom_apply (D : ℝ → ℝ) (k lam uStar u₀ u : ℝ) :
    stokesHomogeneousQhFrom D k lam uStar u₀ u =
      Real.exp (-∫ v in u₀..u, stokesDiffRatio D k lam v / (v - uStar)) := by
  rfl

/-- Canonical outer homogeneous solution normalized at $u_0 = 1$:
$q_h(u) = \exp(-\int_1^u \frac{h(v)}{v - u^*}\,\mathrm{d}v)$. -/
def stokesHomogeneousQh (D : ℝ → ℝ) (k lam uStar u : ℝ) : ℝ :=
  Real.exp (-∫ v in (1 : ℝ)..u, stokesDiffRatio D k lam v / (v - uStar))

/-- Defining formula for `stokesHomogeneousQh`. -/
theorem stokesHomogeneousQh_def (D : ℝ → ℝ) (k lam uStar u : ℝ) :
    stokesHomogeneousQh D k lam uStar u =
      Real.exp (-∫ v in (1 : ℝ)..u, stokesDiffRatio D k lam v / (v - uStar)) := by
  rfl

/-- Simp evaluation lemma for `stokesHomogeneousQh`. -/
@[simp, grind =]
theorem stokesHomogeneousQh_apply (D : ℝ → ℝ) (k lam uStar u : ℝ) :
    stokesHomogeneousQh D k lam uStar u =
      Real.exp (-∫ v in (1 : ℝ)..u, stokesDiffRatio D k lam v / (v - uStar)) := by
  rfl

/-- Relation between `stokesHomogeneousQh` and `stokesHomogeneousQhFrom` at $u_0 = 1$. -/
theorem stokesHomogeneousQh_eq_from_one (D : ℝ → ℝ) (k lam uStar u : ℝ) :
    stokesHomogeneousQh D k lam uStar u = stokesHomogeneousQhFrom D k lam uStar 1 u := by
  rfl

/-- Strict positivity of `stokesHomogeneousQhFrom` everywhere. -/
theorem stokesHomogeneousQhFrom_pos (D : ℝ → ℝ) (k lam uStar u₀ u : ℝ) :
    0 < stokesHomogeneousQhFrom D k lam uStar u₀ u := by
  rw [stokesHomogeneousQhFrom_def]
  exact Real.exp_pos _

/-- Strict positivity of `stokesHomogeneousQh` everywhere. -/
theorem stokesHomogeneousQh_pos (D : ℝ → ℝ) (k lam uStar u : ℝ) :
    0 < stokesHomogeneousQh D k lam uStar u := by
  rw [stokesHomogeneousQh_def]
  exact Real.exp_pos _

/-- Exact derivative of `stokesHomogeneousQhFrom` on any interval avoiding $u^*$. -/
theorem hasDerivAt_stokesHomogeneousQhFrom {D : ℝ → ℝ} {k lam uStar u₀ u : ℝ}
    (hD : Continuous D) (huStar : uStar ∉ uIcc u₀ u) :
    HasDerivAt (stokesHomogeneousQhFrom D k lam uStar u₀)
      (-(stokesDiffRatio D k lam u / (u - uStar)) * stokesHomogeneousQhFrom D k lam uStar u₀ u)
      u := by
  let f : ℝ → ℝ := fun v ↦ stokesDiffRatio D k lam v / (v - uStar)
  have hu_ne : u - uStar ≠ 0 := by
    intro h
    exact huStar (sub_eq_zero.mp h ▸ right_mem_uIcc)
  have hu_ne' : u ≠ uStar := sub_ne_zero.mp hu_ne
  have hf_contOn : ContinuousOn f (uIcc u₀ u) := by
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) ?_
    · exact (hD.continuousOn.mul continuousOn_const).div_const lam
    · intro v hv hsub
      exact huStar (sub_eq_zero.mp hsub ▸ hv)
  have hf_int : IntervalIntegrable f volume u₀ u := hf_contOn.intervalIntegrable
  have hf_open : ContinuousOn f {v : ℝ | v ≠ uStar} := by
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) ?_
    · exact (hD.continuousOn.mul continuousOn_const).div_const lam
    · intro v hv
      exact sub_ne_zero.mpr hv
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 u) volume :=
    ContinuousOn.stronglyMeasurableAtFilter (isOpen_ne (x := uStar)) hf_open u hu_ne'
  have hf_contAt : ContinuousAt f u :=
    hf_open.continuousAt ((isOpen_ne (x := uStar)).mem_nhds hu_ne')
  have hint_deriv : HasDerivAt (fun x ↦ ∫ v in u₀..x, f v) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right hf_int hf_meas hf_contAt
  have hexp : HasDerivAt (fun x ↦ Real.exp (-∫ v in u₀..x, f v))
      (Real.exp (-∫ v in u₀..u, f v) * -f u) u :=
    hint_deriv.fun_neg.exp
  have hfn : stokesHomogeneousQhFrom D k lam uStar u₀ =
      fun x ↦ Real.exp (-∫ v in u₀..x, f v) :=
    funext (stokesHomogeneousQhFrom_def D k lam uStar u₀)
  rw [hfn]
  refine hexp.congr_deriv ?_
  dsimp only [f]
  ring

/-- On any ray avoiding $u^*$ between $u_0$ and $u$, `stokesHomogeneousQhFrom` is differentiable
and solves the homogeneous outer ODE $\lambda(u - u^*) q_h'(u) + \mathcal{D}(u) k^2 q_h(u) = 0$. -/
theorem stokesHomogeneousQhFrom_ode {D : ℝ → ℝ} {k lam uStar u₀ u : ℝ}
    (hD : Continuous D) (hlam : lam ≠ 0) (huStar : uStar ∉ uIcc u₀ u) :
    DifferentiableAt ℝ (stokesHomogeneousQhFrom D k lam uStar u₀) u ∧
      lam * (u - uStar) * deriv (stokesHomogeneousQhFrom D k lam uStar u₀) u +
        D u * k ^ 2 * stokesHomogeneousQhFrom D k lam uStar u₀ u = 0 := by
  have hd := hasDerivAt_stokesHomogeneousQhFrom (k := k) (lam := lam) hD huStar
  refine ⟨hd.differentiableAt, ?_⟩
  have hu_ne : u - uStar ≠ 0 := by
    intro h
    exact huStar (sub_eq_zero.mp h ▸ right_mem_uIcc)
  rw [hd.deriv, stokesDiffRatio_def]
  field_simp [hlam, hu_ne]
  ring

/-- On `{u : ℝ | uStar < u}` with $u^* < 1$, `stokesHomogeneousQh` is strictly positive,
differentiable, and solves $\lambda(u - u^*) q_h'(u) + \mathcal{D}(u) k^2 q_h(u) = 0$. -/
theorem stokesHomogeneousQh_ode_of_gt {D : ℝ → ℝ} {k lam uStar u : ℝ}
    (hD : Continuous D) (hlam : lam ≠ 0) (huStar1 : uStar < 1) (hu : uStar < u) :
    0 < stokesHomogeneousQh D k lam uStar u ∧
      DifferentiableAt ℝ (stokesHomogeneousQh D k lam uStar) u ∧
      lam * (u - uStar) * deriv (stokesHomogeneousQh D k lam uStar) u +
        D u * k ^ 2 * stokesHomogeneousQh D k lam uStar u = 0 := by
  have hnotmem : uStar ∉ uIcc (1 : ℝ) u := by
    rw [mem_uIcc]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
  obtain ⟨hdiff, hode⟩ := stokesHomogeneousQhFrom_ode (k := k) hD hlam hnotmem
  have heq : stokesHomogeneousQh D k lam uStar = stokesHomogeneousQhFrom D k lam uStar 1 :=
    funext (stokesHomogeneousQh_eq_from_one D k lam uStar)
  rw [heq]
  exact ⟨stokesHomogeneousQhFrom_pos D k lam uStar 1 u, hdiff, hode⟩

/-- On `{u : ℝ | u < uStar}` with $u_0 < u^*$, `stokesHomogeneousQhFrom` is strictly positive,
differentiable, and solves $\lambda(u - u^*) q_h'(u) + \mathcal{D}(u) k^2 q_h(u) = 0$. -/
theorem stokesHomogeneousQhFrom_ode_of_lt {D : ℝ → ℝ} {k lam uStar u₀ u : ℝ}
    (hD : Continuous D) (hlam : lam ≠ 0) (hu0 : u₀ < uStar) (hu : u < uStar) :
    0 < stokesHomogeneousQhFrom D k lam uStar u₀ u ∧
      DifferentiableAt ℝ (stokesHomogeneousQhFrom D k lam uStar u₀) u ∧
      lam * (u - uStar) * deriv (stokesHomogeneousQhFrom D k lam uStar u₀) u +
        D u * k ^ 2 * stokesHomogeneousQhFrom D k lam uStar u₀ u = 0 := by
  have hnotmem : uStar ∉ uIcc u₀ u := by
    rw [mem_uIcc]
    rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith
  obtain ⟨hdiff, hode⟩ := stokesHomogeneousQhFrom_ode (k := k) hD hlam hnotmem
  exact ⟨stokesHomogeneousQhFrom_pos D k lam uStar u₀ u, hdiff, hode⟩

/-! ### 2. Local singular structure of `q_h`, smoothness of `q_p`, and `\kappa`-ODE -/

/-- Exact logarithm integral on an interval strictly to the right of $u^*$. -/
private theorem integral_inv_sub_uStar_of_gt {uStar u₀ u : ℝ}
    (hu0 : uStar < u₀) (hu : uStar < u) :
    ∫ v in u₀..u, (v - uStar)⁻¹ = Real.log (u - uStar) - Real.log (u₀ - uStar) := by
  have hderiv : ∀ v ∈ uIcc u₀ u,
      HasDerivAt (fun x ↦ Real.log (x - uStar)) ((v - uStar)⁻¹) v := by
    intro v hv
    have hv_pos : 0 < v - uStar := by
      rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h1 := ((hasDerivAt_id v).sub_const uStar).log (ne_of_gt hv_pos)
    refine h1.congr_deriv ?_
    simp [one_div]
  have hint : IntervalIntegrable (fun v ↦ (v - uStar)⁻¹) volume u₀ u := by
    refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable
    intro v hv
    have hv_pos : 0 < v - uStar := by
      rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact ne_of_gt hv_pos
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Continuity of the difference quotient extension of a $C^1$ function on `[uStar, u₀]`. -/
private theorem continuousOn_diffQuotient_Icc {h : ℝ → ℝ} {uStar u₀ : ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc uStar u₀)) (hu0 : uStar < u₀) :
    ContinuousOn
      (fun v ↦ if v = uStar then derivWithin h (Icc uStar u₀) uStar
        else (h v - h uStar) / (v - uStar))
      (Icc uStar u₀) := by
  let g : ℝ → ℝ := fun v ↦
    if v = uStar then derivWithin h (Icc uStar u₀) uStar else (h v - h uStar) / (v - uStar)
  change ContinuousOn g (Icc uStar u₀)
  intro v hv
  by_cases hv_eq : v = uStar
  · subst hv_eq
    have hdiff : DifferentiableWithinAt ℝ h (Icc v u₀) v :=
      (hh.differentiableOn one_ne_zero) v (left_mem_Icc.mpr (le_of_lt hu0))
    have hslope : Tendsto (slope h v) (𝓝[Icc v u₀ \ {v}] v)
        (𝓝 (derivWithin h (Icc v u₀) v)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
    have hg_slope : Tendsto g (𝓝[Icc v u₀ \ {v}] v) (𝓝 (g v)) := by
      have heq : g =ᶠ[𝓝[Icc v u₀ \ {v}] v] slope h v := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx_ne : x ≠ v := hx.2
        simp only [g, hx_ne, ↓reduceIte, slope_def_field]
      simpa only [g, ↓reduceIte] using hslope.congr' heq.symm
    have hins : insert v (Icc v u₀ \ {v}) = Icc v u₀ :=
      insert_sdiff_self_of_mem (left_mem_Icc.mpr (le_of_lt hu0))
    rw [ContinuousWithinAt, ← hins, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hg_slope⟩
  · have hcont_sub : ContinuousWithinAt (fun x ↦ (h x - h uStar) / (x - uStar))
        (Icc uStar u₀) v := by
      refine ContinuousWithinAt.div ?_ (continuousWithinAt_id.sub continuousWithinAt_const)
        (sub_ne_zero.mpr hv_eq)
      exact (hh.continuousOn v hv).sub continuousWithinAt_const
    have heq : g =ᶠ[𝓝[Icc uStar u₀] v] fun x ↦ (h x - h uStar) / (x - uStar) := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne (x := uStar)).mem_nhds hv_eq)] with x hx
      simp only [g, hx, ↓reduceIte]
    have hgv : g v = (h v - h uStar) / (v - uStar) := by simp only [g, hv_eq, ↓reduceIte]
    exact hcont_sub.congr_of_eventuallyEq heq hgv

/-- Local singular structure of `stokesHomogeneousQhFrom` as $u \to (u^*)^+$: when $\mathcal{D}$ is
$C^1$ on `[uStar, u₀]` with $u^* < u_0$, $(u - u^*)^{h_0} q_h(u; u_0)$ converges to a strictly
positive constant $a > 0$, where $h_0 = \mathcal{D}(u^*) k^2 / \lambda$. -/
theorem stokesHomogeneousQhFrom_singular_limit {D : ℝ → ℝ} {k lam uStar u₀ : ℝ}
    (hD : ContDiffOn ℝ 1 D (Icc uStar u₀)) (hu0 : uStar < u₀) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun u ↦ (u - uStar) ^ (stokesDiffRatio D k lam uStar) *
        stokesHomogeneousQhFrom D k lam uStar u₀ u) (𝓝[>] uStar) (𝓝 a) := by
  let h : ℝ → ℝ := stokesDiffRatio D k lam
  let h₀ : ℝ := h uStar
  have hh_cd : ContDiffOn ℝ 1 h (Icc uStar u₀) := (hD.mul contDiffOn_const).div_const lam
  let g : ℝ → ℝ := fun v ↦
    if v = uStar then derivWithin h (Icc uStar u₀) uStar else (h v - h₀) / (v - uStar)
  have hg_cont : ContinuousOn g (Icc uStar u₀) := continuousOn_diffQuotient_Icc hh_cd hu0
  have hg_int_Icc : IntegrableOn g (uIcc u₀ uStar) volume := by
    rw [uIcc_of_ge (le_of_lt hu0)]
    exact hg_cont.integrableOn_Icc
  have hprim_cont : ContinuousOn (fun u ↦ ∫ v in u₀..u, g v) (Icc uStar u₀) := by
    have hp := intervalIntegral.continuousOn_primitive_interval hg_int_Icc
    rwa [uIcc_of_ge (le_of_lt hu0)] at hp
  let a : ℝ := (u₀ - uStar) ^ h₀ * Real.exp (-∫ v in u₀..uStar, g v)
  have ha_pos : 0 < a :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu0) h₀) (Real.exp_pos _)
  refine ⟨a, ha_pos, ?_⟩
  have hprim_lim : Tendsto (fun u ↦ ∫ v in u₀..u, g v) (𝓝[Icc uStar u₀] uStar)
      (𝓝 (∫ v in u₀..uStar, g v)) :=
    hprim_cont uStar (left_mem_Icc.mpr (le_of_lt hu0))
  have hIoo_mem : Ioo uStar u₀ ∈ 𝓝[>] uStar := Ioo_mem_nhdsGT hu0
  have hnhds_sub : 𝓝[>] uStar ≤ 𝓝[Icc uStar u₀] uStar := by
    rw [nhdsWithin_le_iff]
    filter_upwards [hIoo_mem] with u hu
    exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hlim1 : Tendsto (fun u ↦ (u₀ - uStar) ^ h₀ * Real.exp (-∫ v in u₀..u, g v))
      (𝓝[>] uStar) (𝓝 a) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((hprim_lim.mono_left hnhds_sub).neg))
  refine hlim1.congr' ?_
  filter_upwards [hIoo_mem] with u hu
  have hu_gt : uStar < u := hu.1
  have hu_lt : u < u₀ := hu.2
  have hu_pos : 0 < u - uStar := sub_pos.mpr hu_gt
  have hu0_pos : 0 < u₀ - uStar := sub_pos.mpr hu0
  have hf_eq : EqOn (fun v ↦ h v / (v - uStar))
      (fun v ↦ g v + h₀ * (v - uStar)⁻¹) (uIcc u₀ u) := by
    intro v hv
    have hv_gt : uStar < v := by
      rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hv_ne : v ≠ uStar := ne_of_gt hv_gt
    have hv_sub_ne : v - uStar ≠ 0 := sub_ne_zero.mpr hv_ne
    have hgv : g v = (h v - h₀) / (v - uStar) := by simp only [g, hv_ne, ↓reduceIte]
    dsimp only
    rw [hgv]
    field_simp [hv_sub_ne]
    ring
  have hg_sub_int : IntervalIntegrable g volume u₀ u := by
    refine (hg_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_ge (le_of_lt hu_lt)]
    exact Icc_subset_Icc_left (le_of_lt hu_gt)
  have hinv_int : IntervalIntegrable (fun v ↦ h₀ * (v - uStar)⁻¹) volume u₀ u := by
    refine (ContinuousOn.const_smul (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) ?_) h₀).intervalIntegrable
    intro v hv
    have hv_gt : uStar < v := by
      rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact ne_of_gt (sub_pos.mpr hv_gt)
  have hint_split : (∫ v in u₀..u, h v / (v - uStar)) =
      (∫ v in u₀..u, g v) + h₀ * (Real.log (u - uStar) - Real.log (u₀ - uStar)) := by
    rw [intervalIntegral.integral_congr hf_eq,
      intervalIntegral.integral_add hg_sub_int hinv_int,
      intervalIntegral.integral_const_mul, integral_inv_sub_uStar_of_gt hu0 hu_gt]
  rw [stokesHomogeneousQhFrom_def]
  change (u₀ - uStar) ^ h₀ * Real.exp (-∫ v in u₀..u, g v) =
    (u - uStar) ^ h₀ * Real.exp (-∫ v in u₀..u, h v / (v - uStar))
  rw [hint_split, Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hu0_pos,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Local singular structure and divergence to $+\infty$ of `stokesHomogeneousQh` at $u^*$ when
$u^* < 1$ and $h_0 = \mathcal{D}(u^*) k^2 / \lambda > 0$. -/
theorem stokesHomogeneousQh_singular_tendsto_atTop {D : ℝ → ℝ} {k lam uStar : ℝ}
    (hD : ContDiffOn ℝ 1 D (Icc uStar 1)) (huStar1 : uStar < 1)
    (hh0 : 0 < stokesDiffRatio D k lam uStar) :
    (∃ a : ℝ, 0 < a ∧
      Tendsto (fun u ↦ (u - uStar) ^ (stokesDiffRatio D k lam uStar) *
        stokesHomogeneousQh D k lam uStar u) (𝓝[>] uStar) (𝓝 a)) ∧
    Tendsto (stokesHomogeneousQh D k lam uStar) (𝓝[>] uStar) atTop := by
  have hsing := stokesHomogeneousQhFrom_singular_limit (k := k) (lam := lam) hD huStar1
  have heq : stokesHomogeneousQh D k lam uStar = stokesHomogeneousQhFrom D k lam uStar 1 :=
    funext (stokesHomogeneousQh_eq_from_one D k lam uStar)
  rw [heq]
  refine ⟨hsing, ?_⟩
  obtain ⟨a, ha_pos, hlim⟩ := hsing
  let h₀ := stokesDiffRatio D k lam uStar
  have hsub_zero : Tendsto (fun u ↦ u - uStar) (𝓝[>] uStar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun u ↦ u - uStar) (𝓝 uStar) (𝓝 (uStar - uStar)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr hu
  have hrpow_top : Tendsto (fun u ↦ (u - uStar) ^ (-h₀)) (𝓝[>] uStar) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hh0)).comp hsub_zero
  have hprod_top : Tendsto (fun u ↦ ((u - uStar) ^ h₀ *
      stokesHomogeneousQhFrom D k lam uStar 1 u) * (u - uStar) ^ (-h₀)) (𝓝[>] uStar) atTop :=
    Filter.Tendsto.pos_mul_atTop ha_pos hlim hrpow_top
  refine hprod_top.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u - uStar := sub_pos.mpr hu
  rw [mul_comm _ (stokesHomogeneousQhFrom D k lam uStar 1 u), mul_assoc,
    ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Local smoothness and linear slope of any $C^2$ particular solution $q_p$ of the inhomogeneous
outer leading equation $\lambda(u - u^*) q_p'(u) + \mathcal{D}(u) k^2 q_p(u) = C_{\mathrm{rhs}}
(u - u^*)$ near $u^*$: $q_p(u^*) = 0$, $q_p'(u^*) = C_{\mathrm{rhs}} / (\mathcal{D}(u^*) k^2 +
\lambda)$, and $q_p(u) - \frac{C_{\mathrm{rhs}}}{\mathcal{D}(u^*) k^2 + \lambda}(u - u^*) =
\mathcal{O}((u - u^*)^2)$ as $u \to u^*$. -/
theorem stokesParticularLocal_isBigO {D qp : ℝ → ℝ} {k lam uStar Crhs : ℝ}
    (hqp_cd : ContDiffAt ℝ 2 qp uStar) (hD_diff : DifferentiableAt ℝ D uStar)
    (hode : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv qp u + D u * k ^ 2 * qp u = Crhs * (u - uStar))
    (hDk_pos : 0 < D uStar * k ^ 2) (hdenom_pos : 0 < D uStar * k ^ 2 + lam) :
    qp uStar = 0 ∧
      deriv qp uStar = Crhs / (D uStar * k ^ 2 + lam) ∧
      (fun u ↦ qp u - (Crhs / (D uStar * k ^ 2 + lam)) * (u - uStar)) =O[𝓝 uStar]
        (fun u ↦ (u - uStar) ^ 2) := by
  have hode_at : lam * (uStar - uStar) * deriv qp uStar + D uStar * k ^ 2 * qp uStar =
      Crhs * (uStar - uStar) := hode.self_of_nhds
  simp only [sub_self, mul_zero, zero_mul, zero_add] at hode_at
  have hqp0 : qp uStar = 0 := (mul_eq_zero.mp hode_at).resolve_left (ne_of_gt hDk_pos)
  have hqp_diff1 : DifferentiableAt ℝ qp uStar := hqp_cd.differentiableAt (by norm_num)
  have hderiv_cd1 : ContDiffAt ℝ 1 (deriv qp) uStar := hqp_cd.derivWithin (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv qp) uStar := hderiv_cd1.differentiableAt one_ne_zero
  have hlhs_hd : HasDerivAt (fun u ↦ lam * (u - uStar) * deriv qp u + D u * k ^ 2 * qp u)
      ((lam * 1 * deriv qp uStar + lam * (uStar - uStar) * deriv (deriv qp) uStar) +
        (deriv D uStar * k ^ 2 * qp uStar + D uStar * k ^ 2 * deriv qp uStar)) uStar := by
    have hterm1 : HasDerivAt (fun u ↦ lam * (u - uStar) * deriv qp u)
        (lam * 1 * deriv qp uStar + lam * (uStar - uStar) * deriv (deriv qp) uStar) uStar := by
      have hlin : HasDerivAt (fun u ↦ lam * (u - uStar)) (lam * 1) uStar :=
        ((hasDerivAt_id uStar).sub_const uStar).const_mul lam
      exact hlin.mul hderiv_diff.hasDerivAt
    have hterm2 : HasDerivAt (fun u ↦ D u * k ^ 2 * qp u)
        (deriv D uStar * k ^ 2 * qp uStar + D uStar * k ^ 2 * deriv qp uStar) uStar :=
      (hD_diff.hasDerivAt.mul_const (k ^ 2)).mul hqp_diff1.hasDerivAt
    exact hterm1.add hterm2
  have hrhs_hd : HasDerivAt (fun u ↦ Crhs * (u - uStar)) (Crhs * 1) uStar :=
    ((hasDerivAt_id uStar).sub_const uStar).const_mul Crhs
  have heq_deriv : deriv (fun u ↦ lam * (u - uStar) * deriv qp u + D u * k ^ 2 * qp u) uStar =
      deriv (fun u ↦ Crhs * (u - uStar)) uStar :=
    Filter.EventuallyEq.deriv_eq hode
  rw [hlhs_hd.deriv, hrhs_hd.deriv, hqp0] at heq_deriv
  have hslope_eq : (D uStar * k ^ 2 + lam) * deriv qp uStar = Crhs := by linarith
  have hqp_deriv : deriv qp uStar = Crhs / (D uStar * k ^ 2 + lam) := by
    rw [eq_div_iff (ne_of_gt hdenom_pos), mul_comm]
    exact hslope_eq
  refine ⟨hqp0, hqp_deriv, ?_⟩
  obtain ⟨U, hU_nhds, hU_cd⟩ := hqp_cd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r : ℝ := δ / 2
  have hr_def : r = δ / 2 := rfl
  have hr_pos : 0 < r := half_pos hδ_pos
  have hIcc_sub : Icc (uStar - r) (uStar + r) ⊆ U := by
    intro x hx
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, hr_def], by linarith [hx.2, hr_def]⟩
  have hcd_Icc : ContDiffOn ℝ (1 + 1 : ℕ) qp (Icc (uStar - r) (uStar + r)) :=
    hU_cd.mono hIcc_sub
  have hu_lt : uStar - r < uStar + r := by linarith
  have huniq : UniqueDiffOn ℝ (Icc (uStar - r) (uStar + r)) := uniqueDiffOn_Icc hu_lt
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 qp (Icc (uStar - r) (uStar + r)))
      (Icc (uStar - r) (uStar + r)) :=
    hcd_Icc.continuousOn_iteratedDerivWithin le_rfl huniq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont
  rw [Asymptotics.isBigO_iff]
  refine ⟨max (|M| / 2) 1, ?_⟩
  have hIoo_nhds : Ioo (uStar - r) (uStar + r) ∈ 𝓝 uStar :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hIoo_nhds] with u hu
  rcases eq_or_ne u uStar with rfl | hu_ne
  · simp [hqp0]
  · have huIcc_sub : uIcc uStar u ⊆ Icc (uStar - r) (uStar + r) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hcd_sub : ContDiffOn ℝ (1 + 1 : ℕ) qp (uIcc uStar u) := hcd_Icc.mono huIcc_sub
    obtain ⟨ξ, hξ_mem, hlag⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hu_ne.symm hcd_sub
    have hξ_Ioo : ξ ∈ Ioo (uStar - r) (uStar + r) := by
      rw [uIoo] at hξ_mem
      exact ⟨lt_of_le_of_lt (le_min (by linarith) (le_of_lt hu.1)) hξ_mem.1,
        lt_of_lt_of_le hξ_mem.2 (max_le (by linarith) (le_of_lt hu.2))⟩
    have hd2_eq : iteratedDeriv 2 qp ξ =
        iteratedDerivWithin 2 qp (Icc (uStar - r) (uStar + r)) ξ := by
      have h_cd_xi : ContDiffAt ℝ 2 qp ξ :=
        hcd_Icc.contDiffAt (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        (iteratedFDerivWithin_eq_iteratedFDeriv huniq h_cd_xi
          (Ioo_subset_Icc_self hξ_Ioo)).symm]
    have htaylor1 : taylorWithinEval qp 1 (uIcc uStar u) uStar u =
        (Crhs / (D uStar * k ^ 2 + lam)) * (u - uStar) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hqp0]
      have hd1_eq : iteratedDerivWithin 1 qp (uIcc uStar u) uStar = deriv qp uStar := by
        rw [iteratedDerivWithin_one]
        exact hqp_diff1.derivWithin (uniqueDiffOn_uIcc hu_ne.symm uStar left_mem_uIcc)
      rw [hd1_eq, hqp_deriv]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one, smul_eq_mul]
      ring
    rw [htaylor1] at hlag
    have hnorm_xi : |iteratedDeriv 2 qp ξ| ≤ |M| := by
      have hb := hM ξ (Ioo_subset_Icc_self hξ_Ioo)
      rw [hd2_eq]
      simpa only [Real.norm_eq_abs] using hb.trans (le_abs_self M)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hlag]
    have h11 : 1 + 1 = 2 := rfl
    rw [h11]
    have hfac : ((Nat.factorial 2) : ℝ) = 2 := by norm_num
    rw [hfac, abs_div, abs_mul, abs_pow, Nat.abs_ofNat]
    have hle1 : |iteratedDeriv 2 qp ξ| * |u - uStar| ^ 2 / 2 ≤
        (|M| / 2) * |u - uStar| ^ 2 := by
      nlinarith [sq_nonneg |u - uStar|]
    have hle2 : |M| / 2 ≤ max (|M| / 2) 1 := le_max_left _ _
    nlinarith [sq_nonneg |u - uStar|]

/-- Late-term factorial-over-power index shift $\gamma = h_0 - 3/2$. -/
def stokesGamma (h₀ : ℝ) : ℝ :=
  h₀ - 3 / 2

/-- Defining formula for `stokesGamma`. -/
theorem stokesGamma_def (h₀ : ℝ) :
    stokesGamma h₀ = h₀ - 3 / 2 := by
  rfl

/-- Simp evaluation lemma for `stokesGamma`. -/
@[simp, grind =]
theorem stokesGamma_apply (h₀ : ℝ) :
    stokesGamma h₀ = h₀ - 3 / 2 := by
  rfl

/-- Late-term singulant exponent $\kappa(u) = \gamma + 3/2 + (\log q_h(u) + \tilde{C}) /
\log(|v(u)|)$, evaluated using $|v(u)| = (u - u^*)^2 / 2$ along the real axis. -/
def stokesKappa (γ Ctilde : ℝ) (qh : ℝ → ℝ) (uStar u : ℝ) : ℝ :=
  γ + 3 / 2 + (Real.log (qh u) + Ctilde) / Real.log ((u - uStar) ^ 2 / 2)

/-- Defining formula for `stokesKappa`. -/
theorem stokesKappa_def (γ Ctilde : ℝ) (qh : ℝ → ℝ) (uStar u : ℝ) :
    stokesKappa γ Ctilde qh uStar u =
      γ + 3 / 2 + (Real.log (qh u) + Ctilde) / Real.log ((u - uStar) ^ 2 / 2) := by
  rfl

/-- Simp evaluation lemma for `stokesKappa`. -/
@[simp, grind =]
theorem stokesKappa_apply (γ Ctilde : ℝ) (qh : ℝ → ℝ) (uStar u : ℝ) :
    stokesKappa γ Ctilde qh uStar u =
      γ + 3 / 2 + (Real.log (qh u) + Ctilde) / Real.log ((u - uStar) ^ 2 / 2) := by
  rfl

/-- Constant-absorption identity $|v(u)|^{\tilde{C} / \log |v(u)|} = \exp(\tilde{C})$ showing why
the integration constant $\tilde{C}$ in $\kappa(u)$ can be absorbed into the Stokes multiplier
$Q$ whenever $(u - u^*)^2 / 2 \ne 1$ and $u \ne u^*$. -/
theorem stokesKappa_const_absorption {Ctilde uStar u : ℝ}
    (hu : u ≠ uStar) (hv1 : (u - uStar) ^ 2 / 2 ≠ 1) :
    ((u - uStar) ^ 2 / 2) ^ (Ctilde / Real.log ((u - uStar) ^ 2 / 2)) = Real.exp Ctilde := by
  have hsub : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hv_pos : 0 < (u - uStar) ^ 2 / 2 := by positivity
  have hlog_ne : Real.log ((u - uStar) ^ 2 / 2) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hv_pos hv1
  rw [Real.rpow_def_of_pos hv_pos]
  congr 1
  field_simp [hlog_ne]

/-- Exact satisfaction of the $\mathcal{O}(j^2)$ $\kappa$-ODE
$(u - u^*) \kappa'(u) \log |v(u)| + 2 \kappa(u) + h(u) - 2 \gamma - 3 = 0$ whenever $q_h$ is
differentiable at $u$, $q_h(u) \ne 0$, and $q_h$ solves the homogeneous outer ODE
$\lambda(u - u^*) q_h'(u) + \mathcal{D}(u) k^2 q_h(u) = 0$. -/
theorem stokesKappa_ode {D qh : ℝ → ℝ} {γ Ctilde k lam uStar u : ℝ}
    (hqh_diff : DifferentiableAt ℝ qh u) (hqh_ne : qh u ≠ 0)
    (hqh_ode : lam * (u - uStar) * deriv qh u + D u * k ^ 2 * qh u = 0)
    (hlam : lam ≠ 0) (hu : u ≠ uStar) (hv1 : (u - uStar) ^ 2 / 2 ≠ 1) :
    DifferentiableAt ℝ (stokesKappa γ Ctilde qh uStar) u ∧
      (u - uStar) * deriv (stokesKappa γ Ctilde qh uStar) u *
          Real.log |stokesSingulant uStar u| +
        2 * stokesKappa γ Ctilde qh uStar u + stokesDiffRatio D k lam u - 2 * γ - 3 = 0 := by
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hv_pos : 0 < (u - uStar) ^ 2 / 2 := by positivity
  have hv_ne : (u - uStar) ^ 2 / 2 ≠ 0 := ne_of_gt hv_pos
  have hlog_ne : Real.log ((u - uStar) ^ 2 / 2) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hv_pos hv1
  have hnum_hd : HasDerivAt (fun x ↦ Real.log (qh x) + Ctilde) (deriv qh u / qh u) u := by
    simpa [div_eq_inv_mul, mul_comm] using (hqh_diff.hasDerivAt.log hqh_ne).add_const Ctilde
  have hv_hd : HasDerivAt (fun x ↦ (x - uStar) ^ 2 / 2) (u - uStar) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - uStar) ^ 2 / 2) (2 * (u - uStar) ^ 1 * 1 / 2) u :=
      (((hasDerivAt_id u).sub_const uStar).fun_pow 2).div_const 2
    refine h1.congr_deriv ?_
    ring
  have hden_hd : HasDerivAt (fun x ↦ Real.log ((x - uStar) ^ 2 / 2))
      (2 / (u - uStar)) u := by
    have h1 := hv_hd.log hv_ne
    refine h1.congr_deriv ?_
    field_simp [hs_ne]
  have hquot_hd : HasDerivAt
      (fun x ↦ (Real.log (qh x) + Ctilde) / Real.log ((x - uStar) ^ 2 / 2))
      (((deriv qh u / qh u) * Real.log ((u - uStar) ^ 2 / 2) -
        (Real.log (qh u) + Ctilde) * (2 / (u - uStar))) /
        (Real.log ((u - uStar) ^ 2 / 2)) ^ 2) u :=
    hnum_hd.div hden_hd hlog_ne
  have hkap_hd : HasDerivAt (stokesKappa γ Ctilde qh uStar)
      (((deriv qh u / qh u) * Real.log ((u - uStar) ^ 2 / 2) -
        (Real.log (qh u) + Ctilde) * (2 / (u - uStar))) /
        (Real.log ((u - uStar) ^ 2 / 2)) ^ 2) u := by
    have hfn : stokesKappa γ Ctilde qh uStar =
        fun x ↦ (γ + 3 / 2) + (Real.log (qh x) + Ctilde) / Real.log ((x - uStar) ^ 2 / 2) :=
      funext (stokesKappa_def γ Ctilde qh uStar)
    rw [hfn]
    simpa using hquot_hd.const_add (γ + 3 / 2)
  refine ⟨hkap_hd.differentiableAt, ?_⟩
  rw [hkap_hd.deriv, abs_stokesSingulant, stokesKappa_def, stokesDiffRatio_def]
  have hqh_ratio : (u - uStar) * (deriv qh u / qh u) = -(D u * k ^ 2 / lam) := by
    have h1 : lam * (u - uStar) * deriv qh u = -(D u * k ^ 2 * qh u) := by linarith
    field_simp [hqh_ne, hlam]
    linarith
  set L := Real.log ((u - uStar) ^ 2 / 2)
  have hL_ne : L ≠ 0 := hlog_ne
  have hcalc : (u - uStar) *
      (((deriv qh u / qh u) * L - (Real.log (qh u) + Ctilde) * (2 / (u - uStar))) / L ^ 2) * L =
      (u - uStar) * (deriv qh u / qh u) - 2 * (Real.log (qh u) + Ctilde) / L := by
    field_simp [hs_ne, hL_ne]
  rw [hcalc, hqh_ratio]
  field_simp [hL_ne, hlam]
  ring

/-! ### 3. Late-term factorial-over-power divergence -/

/-- Late-term factorial-over-power outer ansatz
$q_j(u) = Q \frac{(-1)^j \Gamma(j + h_0 - 1/2)}{|u - u^*|^{2j + 2h_0} q_h(u)}
\left(\frac{2}{\lambda}\right)^j$. -/
def stokesLateTerm (Q lam h₀ uStar : ℝ) (qh : ℝ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  Q * (-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + h₀ - 1 / 2) /
    (|u - uStar| ^ (2 * (j : ℝ) + 2 * h₀) * qh u) * (2 / lam) ^ j

/-- Defining formula for `stokesLateTerm`. -/
theorem stokesLateTerm_def (Q lam h₀ uStar : ℝ) (qh : ℝ → ℝ) (j : ℕ) (u : ℝ) :
    stokesLateTerm Q lam h₀ uStar qh j u =
      Q * (-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + h₀ - 1 / 2) /
        (|u - uStar| ^ (2 * (j : ℝ) + 2 * h₀) * qh u) * (2 / lam) ^ j := by
  rfl

/-- Simp evaluation lemma for `stokesLateTerm`. -/
@[simp, grind =]
theorem stokesLateTerm_apply (Q lam h₀ uStar : ℝ) (qh : ℝ → ℝ) (j : ℕ) (u : ℝ) :
    stokesLateTerm Q lam h₀ uStar qh j u =
      Q * (-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + h₀ - 1 / 2) /
        (|u - uStar| ^ (2 * (j : ℝ) + 2 * h₀) * qh u) * (2 / lam) ^ j := by
  rfl

/-- Exact successive ratio of `stokesLateTerm` via $\Gamma(z + 1) = z \Gamma(z)$. -/
theorem stokesLateTerm_ratio {Q lam h₀ uStar : ℝ} {qh : ℝ → ℝ} {j : ℕ} {u : ℝ}
    (hQ : Q ≠ 0) (hlam : lam ≠ 0) (hqh : qh u ≠ 0) (hu : u ≠ uStar)
    (hj_pos : 0 < (j : ℝ) - 1 + h₀ - 1 / 2) (hj : 1 ≤ j) :
    stokesLateTerm Q lam h₀ uStar qh j u / stokesLateTerm Q lam h₀ uStar qh (j - 1) u =
      -(2 / lam) * (((j : ℝ) + h₀ - 3 / 2) / (u - uStar) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel]
  rw [stokesLateTerm_def, stokesLateTerm_def]
  have hs_pos : 0 < |u - uStar| := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hz_pos : 0 < (m : ℝ) + h₀ - 1 / 2 := by
    push_cast at hj_pos
    linarith
  have hg_pos : 0 < Real.Gamma ((m : ℝ) + h₀ - 1 / 2) := Real.Gamma_pos_of_pos hz_pos
  have hg_step : Real.Gamma (((m + 1 : ℕ) : ℝ) + h₀ - 1 / 2) =
      ((m : ℝ) + h₀ - 1 / 2) * Real.Gamma ((m : ℝ) + h₀ - 1 / 2) := by
    have harg : (((m + 1 : ℕ) : ℝ) + h₀ - 1 / 2) = ((m : ℝ) + h₀ - 1 / 2) + 1 := by
      push_cast
      ring
    rw [harg, Real.Gamma_add_one (ne_of_gt hz_pos)]
  have hrpow_step : |u - uStar| ^ (2 * ((m + 1 : ℕ) : ℝ) + 2 * h₀) =
      |u - uStar| ^ (2 * (m : ℝ) + 2 * h₀) * (u - uStar) ^ 2 := by
    have hexp : 2 * ((m + 1 : ℕ) : ℝ) + 2 * h₀ = (2 * (m : ℝ) + 2 * h₀) + (2 : ℕ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hs_pos, Real.rpow_natCast, sq_abs]
  have hrpow_ne : |u - uStar| ^ (2 * (m : ℝ) + 2 * h₀) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hs_pos _)
  have hneg_pow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [pow_succ]
    ring
  have hneg_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hlam_pow : lam ^ m ≠ 0 := pow_ne_zero m hlam
  have h2_pow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  rw [hg_step, hrpow_step, hneg_pow, pow_succ (2 / lam) m, div_pow]
  set G := Real.Gamma ((m : ℝ) + h₀ - 1 / 2)
  set P := |u - uStar| ^ (2 * (m : ℝ) + 2 * h₀)
  set S := (-1 : ℝ) ^ m
  have hG_ne : G ≠ 0 := ne_of_gt hg_pos
  have hP_ne : P ≠ 0 := hrpow_ne
  have hS_ne : S ≠ 0 := hneg_ne
  field_simp [hQ, hlam, hqh, hs_ne, hG_ne, hP_ne, hS_ne, hlam_pow, h2_pow]
  push_cast
  ring

/-- Exact singular pole family $q_j(u) = c_j |u - u^*|^{-(h_0 + 2(j - j'))}$ generated when the
first non-smooth outer term enters at index $j' \ge 0$. -/
def stokesPoleTerm (c : ℕ → ℝ) (h₀ uStar : ℝ) (j' j : ℕ) (u : ℝ) : ℝ :=
  c j * |u - uStar| ^ (-(h₀ + 2 * ((j - j' : ℕ) : ℝ)))

/-- Defining formula for `stokesPoleTerm`. -/
theorem stokesPoleTerm_def (c : ℕ → ℝ) (h₀ uStar : ℝ) (j' j : ℕ) (u : ℝ) :
    stokesPoleTerm c h₀ uStar j' j u =
      c j * |u - uStar| ^ (-(h₀ + 2 * ((j - j' : ℕ) : ℝ))) := by
  rfl

/-- Simp evaluation lemma for `stokesPoleTerm`. -/
@[simp, grind =]
theorem stokesPoleTerm_apply (c : ℕ → ℝ) (h₀ uStar : ℝ) (j' j : ℕ) (u : ℝ) :
    stokesPoleTerm c h₀ uStar j' j u =
      c j * |u - uStar| ^ (-(h₀ + 2 * ((j - j' : ℕ) : ℝ))) := by
  rfl

/-- First and second derivatives of $x \mapsto |x - u^*|^p$ away from $u^*$. -/
private theorem deriv_and_iteratedDeriv2_abs_rpow {uStar p u : ℝ} (hu : u ≠ uStar) :
    HasDerivAt (fun x ↦ |x - uStar| ^ p) (p * |u - uStar| ^ p / (u - uStar)) u ∧
      iteratedDeriv 2 (fun x ↦ |x - uStar| ^ p) u =
        p * (p - 1) * |u - uStar| ^ p / (u - uStar) ^ 2 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hmem : Iio uStar ∈ 𝓝 u := isOpen_Iio.mem_nhds hlt
    have hs_pos : 0 < uStar - u := sub_pos.mpr hlt
    have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
    have heq : (fun x ↦ |x - uStar| ^ p) =ᶠ[𝓝 u] (fun x ↦ (uStar - x) ^ p) := by
      filter_upwards [hmem] with x hx
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
    have hd1_At : ∀ x ∈ Iio uStar,
        HasDerivAt (fun y ↦ (uStar - y) ^ p) (-p * (uStar - x) ^ (p - 1)) x := by
      intro x hx
      have hx_pos : 0 < uStar - x := sub_pos.mpr hx
      have hsub : HasDerivAt (fun y ↦ uStar - y) (-1) x :=
        (hasDerivAt_id x).const_sub uStar
      have hrp := hsub.rpow_const (p := p) (Or.inl (ne_of_gt hx_pos))
      refine hrp.congr_deriv ?_
      ring
    have hd1 : HasDerivAt (fun x ↦ |x - uStar| ^ p) (p * |u - uStar| ^ p / (u - uStar)) u := by
      have h0 := (hd1_At u hlt).congr_of_eventuallyEq heq
      refine h0.congr_deriv ?_
      have habs : |u - uStar| = uStar - u := by rw [abs_sub_comm, abs_of_pos hs_pos]
      rw [habs]
      have hrp_split : (uStar - u) ^ p = (uStar - u) ^ (p - 1) * (uStar - u) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hs_pos, Real.rpow_one]
      rw [hrp_split]
      field_simp [hs_ne, ne_of_gt hs_pos]
      ring
    refine ⟨hd1, ?_⟩
    have hd_eq : deriv (fun x ↦ |x - uStar| ^ p) =ᶠ[𝓝 u]
        fun x ↦ -p * (uStar - x) ^ (p - 1) := by
      filter_upwards [hmem] with x hx
      have hmem_x : Iio uStar ∈ 𝓝 x := isOpen_Iio.mem_nhds hx
      have heq_x : (fun y ↦ |y - uStar| ^ p) =ᶠ[𝓝 x] (fun y ↦ (uStar - y) ^ p) := by
        filter_upwards [hmem_x] with y hy
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)]
      exact ((hd1_At x hx).congr_of_eventuallyEq heq_x).deriv
    have hd2_rhs : HasDerivAt (fun x ↦ -p * (uStar - x) ^ (p - 1))
        (p * (p - 1) * (uStar - u) ^ (p - 2)) u := by
      have hsub : HasDerivAt (fun y ↦ uStar - y) (-1) u :=
        (hasDerivAt_id u).const_sub uStar
      have hrp := (hsub.rpow_const (p := p - 1) (Or.inl (ne_of_gt hs_pos))).const_mul (-p)
      refine hrp.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hd2_rhs.congr_of_eventuallyEq hd_eq).deriv]
    have habs : |u - uStar| = uStar - u := by rw [abs_sub_comm, abs_of_pos hs_pos]
    rw [habs]
    have hrp_split : (uStar - u) ^ p = (uStar - u) ^ (p - 2) * (uStar - u) ^ 2 := by
      conv_lhs => rw [show p = (p - 2) + (2 : ℕ) by push_cast; ring]
      rw [Real.rpow_add hs_pos, Real.rpow_natCast]
    rw [hrp_split]
    field_simp [hs_ne, ne_of_gt hs_pos]
    ring
  · have hmem : Ioi uStar ∈ 𝓝 u := isOpen_Ioi.mem_nhds hgt
    have hs_pos : 0 < u - uStar := sub_pos.mpr hgt
    have hs_ne : u - uStar ≠ 0 := ne_of_gt hs_pos
    have heq : (fun x ↦ |x - uStar| ^ p) =ᶠ[𝓝 u] (fun x ↦ (x - uStar) ^ p) := by
      filter_upwards [hmem] with x hx
      rw [abs_of_pos (sub_pos.mpr hx)]
    have hd1_At : ∀ x ∈ Ioi uStar,
        HasDerivAt (fun y ↦ (y - uStar) ^ p) (p * (x - uStar) ^ (p - 1)) x := by
      intro x hx
      have hx_pos : 0 < x - uStar := sub_pos.mpr hx
      have hsub : HasDerivAt (fun y ↦ y - uStar) 1 x := (hasDerivAt_id x).sub_const uStar
      have hrp := hsub.rpow_const (p := p) (Or.inl (ne_of_gt hx_pos))
      refine hrp.congr_deriv ?_
      ring
    have hd1 : HasDerivAt (fun x ↦ |x - uStar| ^ p) (p * |u - uStar| ^ p / (u - uStar)) u := by
      have h0 := (hd1_At u hgt).congr_of_eventuallyEq heq
      refine h0.congr_deriv ?_
      rw [abs_of_pos hs_pos]
      have hrp_split : (u - uStar) ^ p = (u - uStar) ^ (p - 1) * (u - uStar) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hs_pos, Real.rpow_one]
      rw [hrp_split]
      field_simp [hs_ne]
    refine ⟨hd1, ?_⟩
    have hd_eq : deriv (fun x ↦ |x - uStar| ^ p) =ᶠ[𝓝 u]
        fun x ↦ p * (x - uStar) ^ (p - 1) := by
      filter_upwards [hmem] with x hx
      have hmem_x : Ioi uStar ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
      have heq_x : (fun y ↦ |y - uStar| ^ p) =ᶠ[𝓝 x] (fun y ↦ (y - uStar) ^ p) := by
        filter_upwards [hmem_x] with y hy
        rw [abs_of_pos (sub_pos.mpr hy)]
      exact ((hd1_At x hx).congr_of_eventuallyEq heq_x).deriv
    have hd2_rhs : HasDerivAt (fun x ↦ p * (x - uStar) ^ (p - 1))
        (p * (p - 1) * (u - uStar) ^ (p - 2)) u := by
      have hsub : HasDerivAt (fun y ↦ y - uStar) 1 u := (hasDerivAt_id u).sub_const uStar
      have hrp := (hsub.rpow_const (p := p - 1) (Or.inl hs_ne)).const_mul p
      refine hrp.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hd2_rhs.congr_of_eventuallyEq hd_eq).deriv, abs_of_pos hs_pos]
    have hrp_split : (u - uStar) ^ p = (u - uStar) ^ (p - 2) * (u - uStar) ^ 2 := by
      conv_lhs => rw [show p = (p - 2) + (2 : ℕ) by push_cast; ring]
      rw [Real.rpow_add hs_pos, Real.rpow_natCast]
    rw [hrp_split]
    field_simp [hs_ne]

private theorem stokes_pole_coeff_consequences {c : ℕ → ℝ} {lam h₀ uStar : ℝ} {j' : ℕ}
    (hc_init : c j' ≠ 0) (hh0 : 0 < h₀) (hlam : 0 < lam)
    (hstep : ∀ m : ℕ,
      c (j' + m + 1) = (-(2 / lam) *
        ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((m + 1 : ℕ) : ℝ))) * c (j' + m)) :
    (∀ j > j', c (j - 1) ≠ 0 ∧ c j ≠ 0 ∧
      c j / c (j - 1) = -(2 / lam) *
        ((2 * ((j - j' : ℕ) : ℝ) + h₀ - 2) * (2 * ((j - j' : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((j - j' : ℕ) : ℝ))) ∧
    ((fun j : ℕ ↦ c j / c (j - 1) - (-(2 / lam) * (((j - j' : ℕ) : ℝ) + h₀ - 3 / 2)))
      =O[atTop] (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))) ∧
    (∀ u ≠ uStar, ∀ ε ≠ 0,
      Tendsto (fun j : ℕ ↦ |stokesPoleTerm c h₀ uStar j' j u * ε ^ j|) atTop atTop) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hc_ne : ∀ m : ℕ, c (j' + m) ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hc_init
    | succ m ih =>
      rw [show j' + (m + 1) = j' + m + 1 by omega, hstep m]
      refine mul_ne_zero ?_ ih
      have hm1 : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
      have hf1 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2 := by push_cast; linarith
      have hf2 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1 := by push_cast; linarith
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero hlam_ne))
        (mul_ne_zero (ne_of_gt hf1) (ne_of_gt hf2))) (ne_of_gt hm1)
  have hpart1 : ∀ j > j', c (j - 1) ≠ 0 ∧ c j ≠ 0 ∧
      c j / c (j - 1) = -(2 / lam) *
        ((2 * ((j - j' : ℕ) : ℝ) + h₀ - 2) * (2 * ((j - j' : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((j - j' : ℕ) : ℝ)) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = j' + m + 1 := ⟨j - j' - 1, by omega⟩
    have hsub1 : j' + m + 1 - 1 = j' + m := by omega
    have hsub2 : j' + m + 1 - j' = m + 1 := by omega
    rw [hsub1, hsub2]
    exact ⟨hc_ne m, by simpa [Nat.add_assoc] using hc_ne (m + 1),
      by rw [hstep m, mul_div_cancel_right₀ _ (hc_ne m)]⟩
  refine ⟨hpart1, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    let K : ℝ := (1 / lam) * |(h₀ - 2) * (h₀ - 1)| * ((j' : ℝ) + 1) + 1
    refine ⟨K, ?_⟩
    filter_upwards [eventually_gt_atTop (j' + 1)] with j hj
    have hj_gt : j > j' := by omega
    obtain ⟨_, _, hrat⟩ := hpart1 j hj_gt
    rw [hrat]
    have hm_pos : (0 : ℝ) < (j - j' : ℕ) := by exact_mod_cast (show 0 < j - j' by omega)
    have hm_ne : ((j - j' : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hdiff_eq : -(2 / lam) *
        ((2 * ((j - j' : ℕ) : ℝ) + h₀ - 2) * (2 * ((j - j' : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((j - j' : ℕ) : ℝ)) - (-(2 / lam) * (((j - j' : ℕ) : ℝ) + h₀ - 3 / 2)) =
        -(1 / (2 * lam)) * ((h₀ - 2) * (h₀ - 1)) / ((j - j' : ℕ) : ℝ) := by
      field_simp [hlam_ne, hm_ne]; ring
    rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    have hj_pos_real : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hscale : (j : ℝ) ≤ ((j' : ℝ) + 1) * ((j - j' : ℕ) : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ ((j - j' : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - j' by omega)
      have hj_cast : (j : ℝ) = (j' : ℝ) + ((j - j' : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (le_of_lt hj_gt)).symm
      rw [hj_cast]
      nlinarith [(Nat.cast_nonneg j' : (0 : ℝ) ≤ (j' : ℝ))]
    have h2lam_pos : 0 < 2 * lam := by positivity
    have habs_lhs : |-(1 / (2 * lam)) * ((h₀ - 2) * (h₀ - 1)) / ((j - j' : ℕ) : ℝ)| =
        ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)|) / ((j - j' : ℕ) : ℝ) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr h2lam_pos), abs_of_pos hm_pos]
    have habs_rhs : |(1 : ℝ) / (j : ℝ)| = 1 / (j : ℝ) :=
      abs_of_pos (one_div_pos.mpr hj_pos_real)
    rw [habs_lhs, habs_rhs]
    have h1 : (1 / ((j - j' : ℕ) : ℝ)) ≤ (((j' : ℝ) + 1) / (j : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos hj_pos_real]; linarith
    have hnonneg : 0 ≤ (1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)| := by positivity
    have h2 : ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)|) / ((j - j' : ℕ) : ℝ) ≤
        ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)| * ((j' : ℝ) + 1)) * (1 / (j : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hnonneg
      calc
        ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)|) / ((j - j' : ℕ) : ℝ) =
            ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)|) * (1 / ((j - j' : ℕ) : ℝ)) := by ring
        _ ≤ ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)|) * (((j' : ℝ) + 1) / (j : ℝ)) := hmul
        _ = ((1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)| * ((j' : ℝ) + 1)) * (1 / (j : ℝ)) := by ring
    have hK_ge : (1 / (2 * lam)) * |(h₀ - 2) * (h₀ - 1)| * ((j' : ℝ) + 1) ≤ K := by
      dsimp only [K]
      have h21 : 1 / (2 * lam) ≤ 1 / lam := by rw [div_le_div_iff₀ h2lam_pos hlam]; linarith
      have hp : 0 ≤ |(h₀ - 2) * (h₀ - 1)| * ((j' : ℝ) + 1) := by positivity
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right hK_ge (le_of_lt (one_div_pos.mpr hj_pos_real)))
  · intro u hu ε hε
    have hs_pos : 0 < |u - uStar| := abs_pos.mpr (sub_ne_zero.mpr hu)
    have hε_pos : 0 < |ε| := abs_pos.mpr hε
    let aTerm : ℕ → ℝ := fun n ↦ |stokesPoleTerm c h₀ uStar j' n u * ε ^ n|
    have ha_pos : ∀ m : ℕ, 0 < aTerm (j' + m) := by
      intro m; dsimp only [aTerm]
      rw [stokesPoleTerm_def, abs_mul, abs_mul, abs_pow]
      exact mul_pos (mul_pos (abs_pos.mpr (hc_ne m))
        (abs_pos.mpr (ne_of_gt (Real.rpow_pos_of_pos hs_pos _)))) (pow_pos hε_pos _)
    have ha_ratio : ∀ m : ℕ,
        aTerm (j' + m + 1) ≥ ((|ε| / (lam * (u - uStar) ^ 2)) * (m : ℝ)) *
          aTerm (j' + m) := by
      intro m
      have hsub1 : j' + m + 1 - j' = m + 1 := by omega
      have hsub0 : j' + m - j' = m := by omega
      dsimp only [aTerm]
      rw [stokesPoleTerm_def, stokesPoleTerm_def, hsub1, hsub0, hstep m]
      have hrp_step : |u - uStar| ^ (-(h₀ + 2 * ((m + 1 : ℕ) : ℝ))) =
          |u - uStar| ^ (-(h₀ + 2 * (m : ℝ))) / (u - uStar) ^ 2 := by
        have hexp : -(h₀ + 2 * ((m + 1 : ℕ) : ℝ)) = -(h₀ + 2 * (m : ℝ)) - (2 : ℕ) := by
          push_cast; ring
        rw [hexp, Real.rpow_sub hs_pos, Real.rpow_natCast, sq_abs]
      rw [hrp_step, pow_succ ε (j' + m)]
      have hf1_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2 := by push_cast; linarith
      have hf2_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1 := by push_cast; linarith
      have hden_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq_pos : 0 < (u - uStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu)
      have hfactor_eq : |-(2 / lam) *
          ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
          (4 * ((m + 1 : ℕ) : ℝ)) * c (j' + m) *
          (|u - uStar| ^ (-(h₀ + 2 * (m : ℝ))) / (u - uStar) ^ 2) * (ε ^ (j' + m) * ε)| =
          ((2 * |ε|) / (lam * (u - uStar) ^ 2) *
            (((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
              (4 * ((m + 1 : ℕ) : ℝ)))) *
          |c (j' + m) * |u - uStar| ^ (-(h₀ + 2 * (m : ℝ))) * ε ^ (j' + m)| := by
        have hlam_ne' : lam ≠ 0 := hlam_ne
        have hsq_ne : (u - uStar) ^ 2 ≠ 0 := ne_of_gt hsq_pos
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_mul, abs_neg,
          abs_div, abs_of_pos two_pos, abs_of_pos hlam, abs_of_pos hf1_pos, abs_of_pos hf2_pos,
          abs_of_pos hden_pos, abs_of_pos hsq_pos, abs_mul, abs_mul]
        field_simp [hlam_ne', hsq_ne, ne_of_gt hden_pos]
      rw [hfactor_eq]
      have hfrac_ge : (m : ℝ) / 2 ≤
          ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
          (4 * ((m + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ hden_pos]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith [sq_nonneg (m : ℝ), sq_nonneg h₀, mul_nonneg hm_nn (le_of_lt hh0)]
      have hpref_pos : 0 ≤ (2 * |ε|) / (lam * (u - uStar) ^ 2) := by positivity
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge hpref_pos) (abs_nonneg _))
    let α : ℝ := |ε| / (lam * (u - uStar) ^ 2)
    have hα_pos : 0 < α := by
      dsimp only [α]
      have hsq : 0 < (u - uStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu)
      positivity
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / α + 1)
    have hdouble : ∀ k : ℕ, aTerm (j' + m₀ + k) ≥ (2 : ℝ) ^ k * aTerm (j' + m₀) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hrat := ha_ratio (m₀ + k)
        have hstep_idx : j' + (m₀ + k) + 1 = j' + m₀ + (k + 1) := by omega
        have hbase_idx : j' + (m₀ + k) = j' + m₀ + k := by omega
        rw [hstep_idx, hbase_idx] at hrat
        have hα_ge2 : 2 ≤ α * ((m₀ + k : ℕ) : ℝ) := by
          have hm_ge : (m₀ : ℝ) ≤ ((m₀ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m₀ k
          have h2 : 2 / α < ((m₀ + k : ℕ) : ℝ) :=
            lt_of_lt_of_le (by linarith : 2 / α < (m₀ : ℝ)) hm_ge
          have h2' := (div_lt_iff₀ hα_pos).mp h2
          linarith
        calc
          aTerm (j' + m₀ + (k + 1)) ≥ (α * ((m₀ + k : ℕ) : ℝ)) * aTerm (j' + m₀ + k) := hrat
          _ ≥ 2 * ((2 : ℝ) ^ k * aTerm (j' + m₀)) := by
            have ha_nn : 0 ≤ aTerm (j' + m₀ + k) :=
              le_of_lt (by simpa [hbase_idx] using ha_pos (m₀ + k))
            calc
              (α * ((m₀ + k : ℕ) : ℝ)) * aTerm (j' + m₀ + k) ≥ 2 * aTerm (j' + m₀ + k) :=
                mul_le_mul_of_nonneg_right hα_ge2 ha_nn
              _ ≥ 2 * ((2 : ℝ) ^ k * aTerm (j' + m₀)) := mul_le_mul_of_nonneg_left ih zero_le_two
          _ = (2 : ℝ) ^ (k + 1) * aTerm (j' + m₀) := by rw [pow_succ']; ring
    rw [tendsto_atTop_atTop]
    intro B
    have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * aTerm (j' + m₀)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (ha_pos m₀)
    obtain ⟨K₀, hK₀⟩ := (tendsto_atTop_atTop.mp hpow_top) B
    refine ⟨j' + m₀ + K₀, fun j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = j' + m₀ + k := ⟨j - (j' + m₀), by omega⟩
    exact (hK₀ k (by omega)).trans (hdouble k)

/-- Exact singular pole recurrence theorem (for general first non-smooth index $j' \ge 0$):
if $q_j(u) = c_j |u - u^*|^{-(h_0 + 2(j - j'))}$ solves the constant-diffusivity outer recurrence
$\lambda(u - u^*) q_j'(u) + \lambda h_0 q_j(u) = q_{j-1}''(u)$ for all $j > j'$ at some
$u_1 \ne u^*$ with $c_{j'} \ne 0$, $h_0 > 0$, and $\lambda > 0$, then:
1. $c_j \ne 0$ for all $j \ge j'$, with exact closed-form ratio
   $c_j / c_{j-1} =
   -\frac{2}{\lambda} \frac{(2(j - j') + h_0 - 2)(2(j - j') + h_0 - 1)}{4(j - j')}$,
2. the difference between $c_j / c_{j-1}$ and the leading Gamma ratio
   $-(2 / \lambda)((j - j') + h_0 - 3/2)$ is $\mathcal{O}(1 / j)$ as $j \to \infty$, and
3. for **every** $u \ne u^*$ and **every** $\varepsilon \ne 0$,
   $|q_j(u) \varepsilon^j| \to +\infty$ as $j \to \infty$ (unconditional factorial-over-power
   divergence). -/
theorem stokesPoleTerm_recurrence_and_divergence {c : ℕ → ℝ} {lam h₀ uStar u₁ : ℝ} {j' : ℕ}
    (hc_init : c j' ≠ 0) (hh0 : 0 < h₀) (hlam : 0 < lam) (hu₁ : u₁ ≠ uStar)
    (hrec : ∀ j > j',
      lam * (u₁ - uStar) * deriv (stokesPoleTerm c h₀ uStar j' j) u₁ +
        lam * h₀ * stokesPoleTerm c h₀ uStar j' j u₁ =
        iteratedDeriv 2 (stokesPoleTerm c h₀ uStar j' (j - 1)) u₁) :
    (∀ j > j', c (j - 1) ≠ 0 ∧ c j ≠ 0 ∧
      c j / c (j - 1) = -(2 / lam) *
        ((2 * ((j - j' : ℕ) : ℝ) + h₀ - 2) * (2 * ((j - j' : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((j - j' : ℕ) : ℝ))) ∧
    ((fun j : ℕ ↦ c j / c (j - 1) - (-(2 / lam) * (((j - j' : ℕ) : ℝ) + h₀ - 3 / 2)))
      =O[atTop] (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))) ∧
    (∀ u ≠ uStar, ∀ ε ≠ 0,
      Tendsto (fun j : ℕ ↦ |stokesPoleTerm c h₀ uStar j' j u * ε ^ j|) atTop atTop) := by
  have hs1_pos : 0 < |u₁ - uStar| := abs_pos.mpr (sub_ne_zero.mpr hu₁)
  have hs1_ne : u₁ - uStar ≠ 0 := sub_ne_zero.mpr hu₁
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hstep : ∀ m : ℕ,
      c (j' + m + 1) = (-(2 / lam) *
        ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((m + 1 : ℕ) : ℝ))) * c (j' + m) := by
    intro m
    have hj_gt : j' + m + 1 > j' := by omega
    have hode := hrec (j' + m + 1) hj_gt
    have hsub1 : j' + m + 1 - j' = m + 1 := by omega
    have hsub2 : j' + m + 1 - 1 = j' + m := by omega
    have hsub3 : j' + m - j' = m := by omega
    let p₁ : ℝ := -(h₀ + 2 * ((m + 1 : ℕ) : ℝ))
    let p₀ : ℝ := -(h₀ + 2 * (m : ℝ))
    have hfn1 : stokesPoleTerm c h₀ uStar j' (j' + m + 1) =
        fun x ↦ c (j' + m + 1) * |x - uStar| ^ p₁ := by
      ext x; simp only [stokesPoleTerm_def, hsub1, p₁]
    have hfn0 : stokesPoleTerm c h₀ uStar j' (j' + m) =
        fun x ↦ c (j' + m) * |x - uStar| ^ p₀ := by
      ext x; simp only [stokesPoleTerm_def, hsub3, p₀]
    obtain ⟨hd1, _⟩ := deriv_and_iteratedDeriv2_abs_rpow (p := p₁) hu₁
    obtain ⟨_, hd2⟩ := deriv_and_iteratedDeriv2_abs_rpow (p := p₀) hu₁
    rw [hsub2, hfn1, hfn0] at hode
    have hderiv_mul : deriv (fun x ↦ c (j' + m + 1) * |x - uStar| ^ p₁) u₁ =
        c (j' + m + 1) * (p₁ * |u₁ - uStar| ^ p₁ / (u₁ - uStar)) :=
      (hd1.const_mul (c (j' + m + 1))).deriv
    have hit2_mul : iteratedDeriv 2 (fun x ↦ c (j' + m) * |x - uStar| ^ p₀) u₁ =
        c (j' + m) * (p₀ * (p₀ - 1) * |u₁ - uStar| ^ p₀ / (u₁ - uStar) ^ 2) := by
      rw [iteratedDeriv_const_mul_field, hd2]
    rw [hderiv_mul, hit2_mul] at hode
    have hrpow_rel : |u₁ - uStar| ^ p₀ / (u₁ - uStar) ^ 2 = |u₁ - uStar| ^ p₁ := by
      have hp_eq : p₀ = p₁ + (2 : ℕ) := by dsimp only [p₀, p₁]; push_cast; ring
      rw [hp_eq, Real.rpow_add hs1_pos, Real.rpow_natCast, sq_abs]
      field_simp [hs1_ne]
    have hlhs_simp : lam * (u₁ - uStar) *
        (c (j' + m + 1) * (p₁ * |u₁ - uStar| ^ p₁ / (u₁ - uStar))) +
        lam * h₀ * (c (j' + m + 1) * |u₁ - uStar| ^ p₁) =
        (-lam * (2 * ((m + 1 : ℕ) : ℝ))) * c (j' + m + 1) * |u₁ - uStar| ^ p₁ := by
      dsimp only [p₁]
      field_simp [hs1_ne]
      ring
    have hrhs_simp : c (j' + m) * (p₀ * (p₀ - 1) * |u₁ - uStar| ^ p₀ / (u₁ - uStar) ^ 2) =
        c (j' + m) * (p₀ * (p₀ - 1)) * (|u₁ - uStar| ^ p₀ / (u₁ - uStar) ^ 2) := by ring
    rw [hlhs_simp, hrhs_simp, hrpow_rel] at hode
    have hrp1_pos : 0 < |u₁ - uStar| ^ p₁ := Real.rpow_pos_of_pos hs1_pos p₁
    have hcancel : (-lam * (2 * ((m + 1 : ℕ) : ℝ))) * c (j' + m + 1) =
        c (j' + m) * (p₀ * (p₀ - 1)) := mul_right_cancel₀ (ne_of_gt hrp1_pos) hode
    have hm1_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    have hp0_prod : p₀ * (p₀ - 1) =
        (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1) := by
      dsimp only [p₀]; push_cast; ring
    rw [hp0_prod] at hcancel
    have hden_ne : -lam * (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hlam_ne) (ne_of_gt hm1_pos)
    calc
      c (j' + m + 1) = (c (j' + m) *
          ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1))) /
          (-lam * (2 * ((m + 1 : ℕ) : ℝ))) := eq_div_of_mul_eq hden_ne (by linarith)
      _ = (-(2 / lam) *
          ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
          (4 * ((m + 1 : ℕ) : ℝ))) * c (j' + m) := by
        field_simp [hlam_ne, ne_of_gt hm1_pos]; ring
  exact stokes_pole_coeff_consequences hc_init hh0 hlam hstep

/-! ### 4. Non-constant diffusivity late-term ODE consistency and divergence -/

/-- Unconditional factorial-over-power divergence of the general late-term ansatz
`stokesLateTerm` (Eq. A.13 of `main.tex`, including the non-constant homogeneous factor $q_h(u)$):
for every $Q \ne 0$, $\lambda > 0$, $u \ne u^*$ with $q_h(u) \ne 0$, and $\varepsilon \ne 0$,
$|q_j(u) \varepsilon^j| \to +\infty$ as $j \to \infty$. -/
theorem stokesLateTerm_divergence {Q lam h₀ uStar : ℝ} {qh : ℝ → ℝ} {u ε : ℝ}
    (hQ : Q ≠ 0) (hlam : 0 < lam) (hqh : qh u ≠ 0) (hu : u ≠ uStar) (hε : ε ≠ 0) :
    Tendsto (fun j : ℕ ↦ |stokesLateTerm Q lam h₀ uStar qh j u * ε ^ j|) atTop atTop := by
  let aTerm : ℕ → ℝ := fun j ↦ |stokesLateTerm Q lam h₀ uStar qh j u * ε ^ j|
  let α : ℝ := 2 * |ε| / (lam * (u - uStar) ^ 2)
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hα_pos : 0 < α := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (max (2 - h₀) (2 / α - h₀ + 3 / 2)) + 1)
  have hN0_ge2 : (2 : ℝ) < N₀ :=
    lt_of_le_of_lt (le_max_left _ _) (by linarith [hN₀])
  have ha_pos : ∀ k : ℕ, 0 < aTerm (N₀ + k) := by
    intro k
    have hz : 0 < ((N₀ + k : ℕ) : ℝ) + h₀ - 1 / 2 := by
      have h1 : 2 - h₀ ≤ max (2 - h₀) (2 / α - h₀ + 3 / 2) := le_max_left _ _
      have h2 : max (2 - h₀) (2 / α - h₀ + 3 / 2) ≤ max 2 _ := le_max_right _ _
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsp : 0 < |u - uStar| := abs_pos.mpr hs_ne
    have hL_ne : stokesLateTerm Q lam h₀ uStar qh (N₀ + k) u ≠ 0 := by
      rw [stokesLateTerm_def]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hQ (pow_ne_zero _ (by norm_num)))
          (Real.Gamma_pos_of_pos hz).ne') (mul_ne_zero (Real.rpow_pos_of_pos hsp _).ne' hqh))
        (pow_ne_zero _ (div_ne_zero two_ne_zero hlam.ne'))
    exact abs_pos.mpr (mul_ne_zero hL_ne (pow_ne_zero _ hε))
  have hdouble : ∀ k : ℕ, (2 : ℝ) ^ k * aTerm N₀ ≤ aTerm (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hj1 : 1 ≤ N₀ + k + 1 := by omega
      have hzp : 0 < ((N₀ + k + 1 : ℕ) : ℝ) - 1 + h₀ - 1 / 2 := by
        have h1 : 2 - h₀ ≤ max (2 - h₀) (2 / α - h₀ + 3 / 2) := le_max_left _ _
        have h2 : max (2 - h₀) (2 / α - h₀ + 3 / 2) ≤ max 2 _ := le_max_right _ _
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrat := stokesLateTerm_ratio (qh := qh) hQ hlam.ne' hqh hu hzp hj1
      have hprev_ne : stokesLateTerm Q lam h₀ uStar qh (N₀ + k) u ≠ 0 := by
        intro hz0; have := ha_pos k; simp only [aTerm, hz0, zero_mul, abs_zero] at this
        exact lt_irrefl 0 this
      have hsub : N₀ + k + 1 - 1 = N₀ + k := by omega
      rw [hsub] at hrat
      have hL_eq : stokesLateTerm Q lam h₀ uStar qh (N₀ + k + 1) u =
          (-(2 / lam) * ((((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2) / (u - uStar) ^ 2)) *
            stokesLateTerm Q lam h₀ uStar qh (N₀ + k) u := (div_eq_iff hprev_ne).mp hrat
      have hc_pos : 0 < ((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2 := by linarith
      have hsq : 0 < (u - uStar) ^ 2 := sq_pos_of_ne_zero hs_ne
      have hterm_eq : aTerm (N₀ + (k + 1)) =
          (α * (((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2)) * aTerm (N₀ + k) := by
        dsimp only [aTerm, α]
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, hL_eq, pow_succ ε (N₀ + k),
          show (-(2 / lam) * ((((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2) / (u - uStar) ^ 2)) *
              stokesLateTerm Q lam h₀ uStar qh (N₀ + k) u * (ε ^ (N₀ + k) * ε) =
              (-(2 / lam) * ((((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2) / (u - uStar) ^ 2) * ε) *
                (stokesLateTerm Q lam h₀ uStar qh (N₀ + k) u * ε ^ (N₀ + k)) by ring,
          abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos two_pos,
          abs_of_pos hlam, abs_of_pos hc_pos, abs_of_pos hsq]
        field_simp [hlam.ne', hsq.ne']
      have hge2 : 2 ≤ α * (((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2) := by
        have h1 : 2 / α - h₀ + 3 / 2 ≤ max (2 - h₀) (2 / α - h₀ + 3 / 2) := le_max_right _ _
        have h2 : max (2 - h₀) (2 / α - h₀ + 3 / 2) ≤ max 2 _ := le_max_right _ _
        have h3 : 2 / α < ((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        exact (div_le_iff₀' hα_pos).mp h3.le
      rw [hterm_eq, pow_succ', mul_assoc]
      calc
        2 * ((2 : ℝ) ^ k * aTerm N₀) ≤ 2 * aTerm (N₀ + k) :=
          mul_le_mul_of_nonneg_left ih zero_le_two
        _ ≤ (α * (((N₀ + k + 1 : ℕ) : ℝ) + h₀ - 3 / 2)) * aTerm (N₀ + k) :=
          mul_le_mul_of_nonneg_right hge2 (ha_pos k).le
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨K₀, hK₀⟩ := (tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (ha_pos 0))) B
  refine ⟨N₀ + K₀, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = N₀ + k := ⟨j - N₀, by omega⟩
  exact (hK₀ k (by omega)).trans (hdouble k)

private lemma deriv_and_iteratedDeriv2_abs_rpow_div_qh {D qh : ℝ → ℝ} {lam k uStar u p : ℝ}
    (hlam : lam ≠ 0) (hu : u ≠ uStar) (hD_diff : DifferentiableAt ℝ D u)
    (hqh_cd : ContDiffAt ℝ 2 qh u) (hqh_ne : qh u ≠ 0)
    (hqh_ode : ∀ᶠ x in 𝓝 u, lam * (x - uStar) * deriv qh x + D x * k ^ 2 * qh x = 0) :
    let F : ℝ → ℝ := fun x ↦ |x - uStar| ^ p * (qh x)⁻¹
    HasDerivAt F (((p + stokesDiffRatio D k lam u) / (u - uStar)) * F u) u ∧
      iteratedDeriv 2 F u =
        (((p + stokesDiffRatio D k lam u) * (p + stokesDiffRatio D k lam u - 1) +
            (u - uStar) * deriv (stokesDiffRatio D k lam) u) / (u - uStar) ^ 2) * F u := by
  intro F
  have hhd_ev : ∀ᶠ x in 𝓝 u,
      HasDerivAt F (((p + stokesDiffRatio D k lam x) / (x - uStar)) * F x) x := by
    filter_upwards [eventually_ne_nhds hu, hqh_cd.continuousAt.eventually_ne hqh_ne,
      hqh_cd.eventually (by norm_num), hqh_ode] with x hx_ne hqh_x hqh_c2x hode_x
    have hF_x := (deriv_and_iteratedDeriv2_abs_rpow (p := p) hx_ne).1.mul
      ((hqh_c2x.differentiableAt (by norm_num)).hasDerivAt.inv hqh_x)
    refine hF_x.congr_deriv ?_
    have hder_q : deriv qh x = -(D x * k ^ 2 * qh x) / (lam * (x - uStar)) :=
      eq_div_of_mul_eq (mul_ne_zero hlam (sub_ne_zero.mpr hx_ne)) (by linear_combination hode_x)
    dsimp only [F]; simp only [Pi.inv_apply]
    rw [hder_q, stokesDiffRatio_def]; field_simp [hlam, sub_ne_zero.mpr hx_ne, hqh_x]
  have hd_u := hhd_ev.self_of_nhds
  refine ⟨hd_u, ?_⟩
  have hder_ev : deriv F =ᶠ[𝓝 u] fun x ↦ ((p + stokesDiffRatio D k lam x) / (x - uStar)) * F x :=
    hhd_ev.mono fun x hx ↦ hx.deriv
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hh_diff : DifferentiableAt ℝ (stokesDiffRatio D k lam) u := by
    unfold stokesDiffRatio; exact (hD_diff.mul_const _).div_const _
  have hcoeff_hd := (hh_diff.hasDerivAt.const_add p).div ((hasDerivAt_id u).sub_const uStar) hs_ne
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [((hcoeff_hd.mul hd_u).congr_of_eventuallyEq hder_ev).deriv]
  simp only [Pi.div_apply, id_eq]; field_simp [hs_ne]; ring

/-- Non-constant diffusivity late-term ODE consistency (Appendix A, Eqs. A.1–A.13): for **any**
differentiable diffusivity $D$ and any $C^2$ homogeneous solution $q_h$ of
$\lambda(x - u^*) q_h'(x) + D(x) k^2 q_h(x) = 0$ near $u \ne u^*$ with $q_h(u) \ne 0$, the
late-term ansatz $L_j = \mathrm{stokesLateTerm}\,Q\,\lambda\,h_0\,u^*\,q_h\,j$ matches **both** the
$\mathcal{O}(j)$ and $\mathcal{O}(1)$ parts (including the non-constant $D(u) k^2$ term) of the
recursive outer ODE $\lambda(u - u^*) L_j'(u) + D(u) k^2 L_j(u) = L_{j-1}''(u)$, leaving an
$\mathcal{O}(1/j)$ discrepancy relative to $L_j(u)$. -/
theorem stokesLateTerm_nonconst_ode_isBigO {D qh : ℝ → ℝ} {Q lam k h₀ uStar u : ℝ}
    (hQ : Q ≠ 0) (hlam : 0 < lam) (hu : u ≠ uStar) (hD_diff : DifferentiableAt ℝ D u)
    (hqh_cd : ContDiffAt ℝ 2 qh u) (hqh_ne : qh u ≠ 0)
    (hqh_ode : ∀ᶠ x in 𝓝 u, lam * (x - uStar) * deriv qh x + D x * k ^ 2 * qh x = 0) :
    let L := stokesLateTerm Q lam h₀ uStar qh
    (fun j : ℕ ↦ (lam * (u - uStar) * deriv (L j) u + D u * k ^ 2 * L j u -
        iteratedDeriv 2 (L (j - 1)) u) / L j u) =O[atTop] (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) := by
  intro L
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  let hU := stokesDiffRatio D k lam u
  let hpU := deriv (stokesDiffRatio D k lam) u
  let A_rem : ℝ := lam * ((1 - hU) * (2 - hU) + (u - uStar) * hpU) / 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (max (2 - h₀) (|h₀ - 3 / 2| * 2)) + 2)
  have hN0_gt2 : (2 : ℝ) < N₀ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_two)) hN₀
  have h1N : 1 ≤ N₀ := Nat.le_of_lt (by exact_mod_cast (by linarith : (1 : ℝ) < N₀))
  have hexact : ∀ j ≥ N₀,
      (lam * (u - uStar) * deriv (L j) u + D u * k ^ 2 * L j u -
          iteratedDeriv 2 (L (j - 1)) u) / L j u =
        A_rem / ((j : ℝ) + h₀ - 3 / 2) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans h1N hj
    have hzp : 0 < (j : ℝ) - 1 + h₀ - 1 / 2 := by
      have h1 : 2 - h₀ ≤ max (2 - h₀) (|h₀ - 3 / 2| * 2) := le_max_left _ _
      have h2 : max (2 - h₀) (|h₀ - 3 / 2| * 2) ≤ max 2 _ := le_max_right _ _
      linarith [show (N₀ : ℝ) ≤ j from Nat.cast_le.mpr hj]
    have hL_ne : L j u ≠ 0 := by
      dsimp only [L, stokesLateTerm]
      have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < (j : ℝ) + h₀ - 1 / 2)).ne'
      have hp := (Real.rpow_pos_of_pos (abs_pos.mpr hs_ne) (2 * (j : ℝ) + 2 * h₀)).ne'
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hQ (pow_ne_zero j (by norm_num))) hg)
        (mul_ne_zero hp hqh_ne)) (pow_ne_zero j (div_ne_zero two_ne_zero hlam.ne'))
    have hrat := stokesLateTerm_ratio (qh := qh) hQ hlam.ne' hqh_ne hu hzp hj1
    have hne0 : (j : ℝ) + h₀ - 3 / 2 ≠ 0 := by linarith
    have hLprev_eq : L (j - 1) u / L j u =
        -(lam / 2) * ((u - uStar) ^ 2 / ((j : ℝ) + h₀ - 3 / 2)) := by
      rw [show L (j - 1) u / L j u = (L j u / L (j - 1) u)⁻¹ from (inv_div _ _).symm, hrat]
      field_simp [hlam.ne', hs_ne, hne0]
    let pj : ℝ := -(2 * (j : ℝ) + 2 * h₀)
    let pm : ℝ := -(2 * ((j - 1 : ℕ) : ℝ) + 2 * h₀)
    have hpm_eq : pm = pj + 2 := by dsimp only [pj, pm]; rw [Nat.cast_sub hj1]; push_cast; ring
    let cj := Q * (-1 : ℝ) ^ j * Real.Gamma ((j : ℝ) + h₀ - 1 / 2) * (2 / lam) ^ j
    let cm := Q * (-1 : ℝ) ^ (j - 1) * Real.Gamma (((j - 1 : ℕ) : ℝ) + h₀ - 1 / 2) *
      (2 / lam) ^ (j - 1)
    have hLj_fn : L j = fun x ↦ cj * (|x - uStar| ^ pj * (qh x)⁻¹) := by
      ext x; dsimp only [L, stokesLateTerm, cj, pj]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg _)]; ring
    have hLm_fn : L (j - 1) = fun x ↦ cm * (|x - uStar| ^ pm * (qh x)⁻¹) := by
      ext x; dsimp only [L, stokesLateTerm, cm, pm]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg _)]; ring
    obtain ⟨hd1, _⟩ := deriv_and_iteratedDeriv2_abs_rpow_div_qh hlam.ne' hu hD_diff hqh_cd hqh_ne
      hqh_ode (p := pj)
    obtain ⟨_, hd2⟩ := deriv_and_iteratedDeriv2_abs_rpow_div_qh hlam.ne' hu hD_diff hqh_cd hqh_ne
      hqh_ode (p := pm)
    have hder_Lj : deriv (L j) u = ((pj + hU) / (u - uStar)) * L j u := by
      rw [hLj_fn, (hd1.const_mul cj).deriv]; dsimp only [hU]; ring
    have hder2_Lm : iteratedDeriv 2 (L (j - 1)) u =
        (((pm + hU) * (pm + hU - 1) + (u - uStar) * hpU) / (u - uStar) ^ 2) *
          L (j - 1) u := by
      rw [hLm_fn, iteratedDeriv_const_mul_field, hd2]; dsimp only [hU, hpU]; ring
    rw [hder_Lj, hder2_Lm]
    have hD_eq : D u * k ^ 2 = lam * hU := by
      dsimp only [hU, stokesDiffRatio]; field_simp [hlam.ne']
    have hsplit : (lam * (u - uStar) * (((pj + hU) / (u - uStar)) * L j u) +
          D u * k ^ 2 * L j u -
          (((pm + hU) * (pm + hU - 1) + (u - uStar) * hpU) / (u - uStar) ^ 2) * L (j - 1) u) /
          L j u =
        lam * (pj + 2 * hU) -
          (((pm + hU) * (pm + hU - 1) + (u - uStar) * hpU) / (u - uStar) ^ 2) *
            (L (j - 1) u / L j u) := by
      rw [hD_eq]; field_simp [hL_ne, hs_ne]; ring
    rw [hsplit, hLprev_eq, hpm_eq]
    dsimp only [pj, A_rem]
    set X : ℝ := (j : ℝ) + h₀ - 3 / 2
    have hX : X ≠ 0 := hne0
    have hpj_eq : -(2 * (j : ℝ) + 2 * h₀) = -2 * X - 3 := by dsimp only [X]; ring
    rw [hpj_eq]
    have hdiv_simp : ((-2 * X - 3 + 2 + hU) * (-2 * X - 3 + 2 + hU - 1) + (u - uStar) * hpU) /
          (u - uStar) ^ 2 * (-(lam / 2) * ((u - uStar) ^ 2 / X)) =
        -lam * (((-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU) / (2 * X)) := by
      field_simp [hs_ne, hX]; ring
    rw [hdiv_simp]
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hX)
    have hid : ((-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU) / (2 * X) *
          (2 * X) = (-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hX)
    calc
      (lam * (-2 * X - 3 + 2 * hU) - -lam *
          (((-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU) / (2 * X))) * (2 * X) =
        lam * (-2 * X - 3 + 2 * hU) * (2 * X) +
          lam * ((((-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU) / (2 * X)) *
            (2 * X)) := by ring
      _ = lam * (-2 * X - 3 + 2 * hU) * (2 * X) +
          lam * ((-2 * X - 1 + hU) * (-2 * X - 2 + hU) + (u - uStar) * hpU) := by rw [hid]
      _ = lam * ((1 - hU) * (2 - hU) + (u - uStar) * hpU) := by ring
      _ = (lam * ((1 - hU) * (2 - hU) + (u - uStar) * hpU) / 2 / X) * (2 * X) := by
          field_simp [hX]
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * |A_rem|, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with j hj
  rw [hexact j hj]
  have hj_pos : (0 : ℝ) < j := by
    have : 2 < N₀ := by exact_mod_cast hN0_gt2
    exact_mod_cast (by omega : 0 < j)
  have hden_ge : (j : ℝ) / 2 ≤ (j : ℝ) + h₀ - 3 / 2 := by
    have h1 : |h₀ - 3 / 2| * 2 ≤ max (2 - h₀) (|h₀ - 3 / 2| * 2) := le_max_right _ _
    have h2 : max (2 - h₀) (|h₀ - 3 / 2| * 2) ≤ max 2 _ := le_max_right _ _
    linarith [neg_abs_le (h₀ - 3 / 2), show (N₀ : ℝ) ≤ j from Nat.cast_le.mpr hj]
  have hden_pos : 0 < (j : ℝ) + h₀ - 3 / 2 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
    abs_of_pos (one_div_pos.mpr hj_pos)]
  calc
    |A_rem| / ((j : ℝ) + h₀ - 3 / 2) ≤ |A_rem| / ((j : ℝ) / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
    _ = 2 * |A_rem| * (1 / (j : ℝ)) := by ring

/-- Non-constant diffusivity outer pole recurrence and factorial-over-power divergence (Appendix A,
Eqs. A.1–A.13): for **any** continuous (generally non-constant) diffusivity $D$ at $u^*$ with
$h_0 = \mathcal{D}(u^*) k^2 / \lambda > 0$ and **any** sequence $q_j$ solving the non-constant-$D$
outer ODE $\lambda(u - u^*) q_j'(u) + \mathcal{D}(u) k^2 q_j(u) = q_{j-1}''(u)$ on a deleted right
neighborhood $(u^*, u_1)$ with leading pole coefficient
$c_j = \lim_{u \to (u^*)^+} (u - u^*)^{h_0 + 2(j - j')} q_j(u)$ ($c_{j'} \ne 0$) and matching
derivative asymptotics, the exact closed-form ratio, $\mathcal{O}(1/j)$ Gamma-ratio agreement, and
unconditional factorial-over-power divergence of the singular pole term hold identically. -/
theorem stokesNonconstODE_leadingSingularity_recurrence {D : ℝ → ℝ} {q : ℕ → ℝ → ℝ}
    {c : ℕ → ℝ} {lam k uStar : ℝ} {j' : ℕ}
    (hD_cont : ContinuousAt D uStar) (hlam : 0 < lam)
    (hh0 : 0 < stokesDiffRatio D k lam uStar) (hc_init : c j' ≠ 0)
    (hode : ∀ j > j', ∀ᶠ u in 𝓝[>] uStar,
      lam * (u - uStar) * deriv (q j) u + D u * k ^ 2 * q j u = iteratedDeriv 2 (q (j - 1)) u)
    (hq_lim : ∀ j ≥ j', Tendsto
      (fun u ↦ (u - uStar) ^ (stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ)) * q j u)
      (𝓝[>] uStar) (𝓝 (c j)))
    (hq'_lim : ∀ j > j', Tendsto
      (fun u ↦ (u - uStar) ^ (stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ) + 1) *
        deriv (q j) u)
      (𝓝[>] uStar)
      (𝓝 (-(stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ)) * c j)))
    (hq''_lim : ∀ j ≥ j', Tendsto
      (fun u ↦ (u - uStar) ^ (stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ) + 2) *
        iteratedDeriv 2 (q j) u)
      (𝓝[>] uStar)
      (𝓝 ((stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ)) *
        (stokesDiffRatio D k lam uStar + 2 * ((j - j' : ℕ) : ℝ) + 1) * c j))) :
    let h₀ := stokesDiffRatio D k lam uStar
    (∀ j > j', c (j - 1) ≠ 0 ∧ c j ≠ 0 ∧
      c j / c (j - 1) = -(2 / lam) *
        ((2 * ((j - j' : ℕ) : ℝ) + h₀ - 2) * (2 * ((j - j' : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((j - j' : ℕ) : ℝ))) ∧
    ((fun j : ℕ ↦ c j / c (j - 1) - (-(2 / lam) * (((j - j' : ℕ) : ℝ) + h₀ - 3 / 2)))
      =O[atTop] (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))) ∧
    (∀ u ≠ uStar, ∀ ε ≠ 0,
      Tendsto (fun j : ℕ ↦ |stokesPoleTerm c h₀ uStar j' j u * ε ^ j|) atTop atTop) := by
  let h₀ := stokesDiffRatio D k lam uStar
  have hstep : ∀ m : ℕ,
      c (j' + m + 1) = (-(2 / lam) *
        ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
        (4 * ((m + 1 : ℕ) : ℝ))) * c (j' + m) := by
    intro m
    let j := j' + m + 1
    have hj_gt : j > j' := by omega
    have hsub1 : j - j' = m + 1 := by omega
    have hsub2 : j - 1 = j' + m := by omega
    have hsub3 : j' + m - j' = m := by omega
    let p₁ : ℝ := h₀ + 2 * ((m + 1 : ℕ) : ℝ)
    let p₀ : ℝ := h₀ + 2 * (m : ℝ)
    have hp_eq : p₁ = p₀ + 2 := by dsimp only [p₁, p₀]; push_cast; ring
    have hL1 : Tendsto (fun u ↦ (u - uStar) ^ (p₁ + 1) * deriv (q j) u) (𝓝[>] uStar)
        (𝓝 (-p₁ * c j)) := by simpa only [h₀, p₁, hsub1] using hq'_lim j hj_gt
    have hL2 : Tendsto (fun u ↦ D u * k ^ 2 * ((u - uStar) ^ p₁ * q j u)) (𝓝[>] uStar)
        (𝓝 (D uStar * k ^ 2 * c j)) :=
      ((hD_cont.tendsto.mono_left nhdsWithin_le_nhds).mul_const (k ^ 2)).mul
        (by simpa only [h₀, p₁, hsub1] using hq_lim j hj_gt.le)
    have hrew : (fun u ↦ (u - uStar) ^ p₁ *
        (lam * (u - uStar) * deriv (q j) u + D u * k ^ 2 * q j u)) =ᶠ[𝓝[>] uStar]
        (fun u ↦ lam * ((u - uStar) ^ (p₁ + 1) * deriv (q j) u) +
          D u * k ^ 2 * ((u - uStar) ^ p₁ * q j u)) := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : uStar < u)
      have hp1_eq : (u - uStar) ^ (p₁ + 1) = (u - uStar) ^ p₁ * (u - uStar) := by
        rw [Real.rpow_add (sub_pos.mpr hu), Real.rpow_one]
      rw [hp1_eq]; ring
    have hL_sum : Tendsto (fun u ↦ (u - uStar) ^ p₁ *
        (lam * (u - uStar) * deriv (q j) u + D u * k ^ 2 * q j u)) (𝓝[>] uStar)
        (𝓝 (lam * (-p₁ * c j) + (D uStar * k ^ 2) * c j)) :=
      ((hL1.const_mul lam).add hL2).congr' hrew.symm
    have hR : Tendsto (fun u ↦ (u - uStar) ^ p₁ * iteratedDeriv 2 (q (j - 1)) u) (𝓝[>] uStar)
        (𝓝 (p₀ * (p₀ + 1) * c (j' + m))) := by
      simpa only [h₀, hsub2, hsub3, p₀, ← hp_eq] using hq''_lim (j' + m) (Nat.le_add_right j' m)
    have hode_lim : Tendsto (fun u ↦ (u - uStar) ^ p₁ * iteratedDeriv 2 (q (j - 1)) u) (𝓝[>] uStar)
        (𝓝 (lam * (-p₁ * c j) + (D uStar * k ^ 2) * c j)) :=
      hL_sum.congr' (by filter_upwards [hode j hj_gt] with u hu; rw [hu])
    have heq_lim := tendsto_nhds_unique hode_lim hR
    have hD_eq : D uStar * k ^ 2 = lam * h₀ := by
      dsimp only [h₀, stokesDiffRatio]; field_simp [hlam.ne']
    have hlam_eq : (-lam * (2 * ((m + 1 : ℕ) : ℝ))) * c (j' + m + 1) =
        p₀ * (p₀ + 1) * c (j' + m) := by
      rw [hD_eq] at heq_lim; dsimp only [p₁, j] at heq_lim; linarith
    have hm1_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    have hden_ne : -lam * (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hlam.ne') hm1_pos.ne'
    have hp0_eq : p₀ * (p₀ + 1) =
        (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1) := by
      dsimp only [p₀]; push_cast; ring
    rw [hp0_eq] at hlam_eq
    calc
      c (j' + m + 1) =
          (((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) *
            c (j' + m)) / (-lam * (2 * ((m + 1 : ℕ) : ℝ))) :=
        eq_div_of_mul_eq hden_ne (by linarith)
      _ = (-(2 / lam) *
          ((2 * ((m + 1 : ℕ) : ℝ) + h₀ - 2) * (2 * ((m + 1 : ℕ) : ℝ) + h₀ - 1)) /
          (4 * ((m + 1 : ℕ) : ℝ))) * c (j' + m) := by
        field_simp [hlam.ne', hm1_pos.ne']; ring
  exact stokes_pole_coeff_consequences hc_init hh0 hlam hstep

end Papers.arxiv_2510_20781
