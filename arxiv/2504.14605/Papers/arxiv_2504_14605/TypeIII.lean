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

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_14605.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2504_14605.EntropyModulated
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Mathematical Properties and Uniform Differential Equation for Type-III Derangetropy

This file formalizes the first derivative, global $C^\infty$ regularity, probability density
preservation, closed-form cumulative distribution recursion, recursive iterate theory, and
$\mathrm{Uniform}(0, 1)$ third-order linear differential equation for the Type-III derangetropy
functional from Sections 4.1–4.2 of Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy
Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy* 27(6), 2025,
608). All proofs hold unconditionally under standard Lean axioms.

## Main declarations

- **First derivative and $C^\infty$ regularity**: `hasDerivAt_typeIIIDerangetropy_raw`,
  `hasDerivAt_typeIIIDerangetropy`, `contDiffOn_typeIIIDerangetropy`,
  `contDiff_typeIIIDerangetropy`, `contDiff_typeIIIDerangetropyIter`, and
  `isProbabilityDensity_and_contDiff_typeIIIDerangetropyIter_gaussian`.
- **PDF preservation, CDF transformation, and recursive iterates**:
  `integral_two_mul_sin_sq_pi_eq_integral_one_sub_cos`, `integral_two_mul_sin_sq_pi`,
  `isProbabilityDensity_typeIIIDerangetropy`, `realCdf_typeIIIDerangetropy`,
  `isProbabilityDensity_typeIIIDerangetropyIter`, `memLp_typeIIIDerangetropyIter`,
  `realCdf_typeIIIDerangetropyIter`, and `typeIIIDerangetropyIter_succ_apply`.
- **Third-order ODE, initial conditions, and characteristic polynomial**:
  `typeIIIDerangetropy_uniformPDFReal_ode`, `typeIIIDerangetropy_uniformMeasure_ode`,
  `typeIIIDerangetropy_uniformPDFReal_initial_values`, `typeIIICharPoly`,
  `eval_typeIIICharPoly_eq_zero_iff`, `exp_mode_typeIII_ode_iff`, and
  `real_general_solution_typeIII_ode`.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 4.2, line 453 ($C^\infty(\mathbb{R})$ claim): `contDiffOn_typeIIIDerangetropy`,
    `contDiff_typeIIIDerangetropy`, `contDiff_typeIIIDerangetropyIter`.
  - Section 4.2, equation (26) (`\label{Eq:Derivative}`, lines 454–458):
    `hasDerivAt_typeIIIDerangetropy_raw`, `hasDerivAt_typeIIIDerangetropy`.
  - Section 4.2, Theorem 5 & iterates (lines 461–483): `integral_two_mul_sin_sq_pi`,
    `isProbabilityDensity_typeIIIDerangetropy`, `realCdf_typeIIIDerangetropy`,
    `isProbabilityDensity_typeIIIDerangetropyIter`, `memLp_typeIIIDerangetropyIter`,
    `typeIIIDerangetropyIter_succ_apply`.
  - Section 4.2, Theorem 6 & characteristic equation (lines 507–540):
    `typeIIIDerangetropy_uniformPDFReal_ode`, `typeIIIDerangetropy_uniformMeasure_ode`,
    `typeIIIDerangetropy_uniformPDFReal_initial_values`, `typeIIICharPoly`,
    `eval_typeIIICharPoly_eq_zero_iff`, `exp_mode_typeIII_ode_iff`,
    `real_general_solution_typeIII_ode`.

## Formalization notes

- Line 453 claims $\nu_f \in C^\infty(\mathbb{R})$ for any absolutely continuous PDF (printing
  $\nu(x)$ for $f(x)$); global smoothness requires $f \in C^\infty$
  (`contDiff_typeIIIDerangetropy`).
- Line 474 prints $\tau_f^{(n-1)}(x)$ for $\nu_f^{(n-1)}(x)$
  (`typeIIIDerangetropyIter_succ_apply`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped Real ContDiff Polynomial

namespace Papers.arxiv_2504_14605

/-! ### First Derivative and Smoothness of Type-III Derangetropy -/

/-- Unconditional product-rule first derivative of the Type-III derangetropy functional: whenever
`realCdf f` has derivative `f x` at `x` and `f` has derivative `f'` at `x`,
$$\frac{d}{dx}\nu_f(x) = 2\pi \sin(2\pi F(x)) f(x)^2 + 2 \sin^2(\pi F(x)) f'(x).$$ -/
theorem hasDerivAt_typeIIIDerangetropy_raw {f : ℝ → ℝ} {x f' : ℝ}
    (hF : HasDerivAt (realCdf f) (f x) x) (hf : HasDerivAt f f' x) :
    HasDerivAt (typeIIIDerangetropy f)
      (2 * Real.pi * Real.sin (2 * Real.pi * realCdf f x) * f x ^ 2 +
        2 * Real.sin (Real.pi * realCdf f x) ^ 2 * f') x := by
  have hcongr : typeIIIDerangetropy f = fun t ↦
      (2 * Real.sin (Real.pi * realCdf f t) ^ 2) * f t := by
    ext t
    rw [typeIIIDerangetropy_def]
  rw [hcongr]
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.pi * realCdf f t))
      (Real.cos (Real.pi * realCdf f x) * (Real.pi * f x)) x :=
    (hF.const_mul Real.pi).sin
  have hsq : HasDerivAt (fun t ↦ 2 * Real.sin (Real.pi * realCdf f t) ^ 2)
      (2 * Real.pi * Real.sin (2 * Real.pi * realCdf f x) * f x) x := by
    convert (hsin.pow 2).const_mul 2 using 1
    have h2 : 2 * Real.pi * realCdf f x = 2 * (Real.pi * realCdf f x) := by ring
    rw [h2, Real.sin_two_mul]
    ring
  convert hsq.fun_mul hf using 1
  ring

/-- Factored cotangent first-derivative identity for Type-III derangetropy on the open locus
$0 < F(x) < 1$, $f(x) \ne 0$:
$$\frac{d}{dx}\nu_f(x) =
  \nu_f(x) \left[ 2\pi \cot(\pi F(x)) f(x) + \frac{f'(x)}{f(x)} \right].$$ -/
theorem hasDerivAt_typeIIIDerangetropy {f : ℝ → ℝ} {x f' : ℝ}
    (hF : HasDerivAt (realCdf f) (f x) x) (hf : HasDerivAt f f' x)
    (hF0 : 0 < realCdf f x) (hF1 : realCdf f x < 1) (hfx : f x ≠ 0) :
    HasDerivAt (typeIIIDerangetropy f)
      (typeIIIDerangetropy f x *
        (2 * Real.pi * Real.cot (Real.pi * realCdf f x) * f x + f' / f x)) x := by
  convert hasDerivAt_typeIIIDerangetropy_raw hF hf using 1
  rw [typeIIIDerangetropy_def, Real.cot_eq_cos_div_sin]
  have hsin_ne : Real.sin (Real.pi * realCdf f x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hF0)
      (mul_lt_of_lt_one_right Real.pi_pos hF1)).ne'
  have h2 : 2 * Real.pi * realCdf f x = 2 * (Real.pi * realCdf f x) := by ring
  rw [h2, Real.sin_two_mul]
  field_simp [hsin_ne, hfx]

/-- Local $C^\infty$ smoothness of Type-III derangetropy: if `f` is Lebesgue integrable on `ℝ` and
$C^\infty$ on an open set `s`, then `typeIIIDerangetropy f` is $C^\infty$ on `s` (requiring no
bounds on `realCdf f` since $z \mapsto 2\sin^2(\pi z)$ is globally smooth). -/
theorem contDiffOn_typeIIIDerangetropy {f : ℝ → ℝ} (hf_int : Integrable f volume) {s : Set ℝ}
    (hs : IsOpen s) (hf_cd : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (typeIIIDerangetropy f) s := by
  have hcongr : Set.EqOn (typeIIIDerangetropy f)
      (fun x ↦ (2 * Real.sin (Real.pi * realCdf f x) ^ 2) * f x) s := fun x _ ↦ by
    dsimp only
    rw [typeIIIDerangetropy_def]
  refine ContDiffOn.congr ?_ hcongr
  have hF_cd : ContDiffOn ℝ ∞ (realCdf f) s := contDiffOn_realCdf hf_int hs hf_cd
  have hsin_sq : ContDiffOn ℝ ∞ (fun x ↦ 2 * Real.sin (Real.pi * realCdf f x) ^ 2) s :=
    contDiffOn_const.mul (((contDiffOn_const.mul hF_cd).sin).pow 2)
  exact hsin_sq.mul hf_cd

/-- Global $C^\infty(\mathbb{R})$ smoothness of Type-III derangetropy: if `f` is Lebesgue
integrable on `ℝ` and globally $C^\infty(\mathbb{R})$, then `typeIIIDerangetropy f` belongs to
$C^\infty(\mathbb{R})$. -/
theorem contDiff_typeIIIDerangetropy {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_cd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (typeIIIDerangetropy f) := by
  rw [← contDiffOn_univ] at hf_cd ⊢
  exact contDiffOn_typeIIIDerangetropy hf_int isOpen_univ hf_cd

/-! ### PDF Preservation, Closed-Form CDF Transformation, and Recursive Iterates -/

private lemma two_mul_sin_sq_pi_eq_one_sub_cos (z : ℝ) :
    2 * Real.sin (Real.pi * z) ^ 2 = 1 - Real.cos (2 * Real.pi * z) := by
  have h2 : 2 * Real.pi * z = 2 * (Real.pi * z) := by ring
  rw [h2, Real.cos_two_mul', Real.sin_sq]
  ring

private lemma hasDerivAt_sub_sin_two_pi_div (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))
      (1 - Real.cos (2 * Real.pi * z)) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) z := by
    simpa using (hasDerivAt_id' z).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * z)) z := by
    convert harg.sin.div_const (2 * Real.pi) using 1
    field_simp [Real.pi_ne_zero]
  exact (hasDerivAt_id' z).fun_sub hsin

/-- Interval integral of the Type-III kernel on $[0, p]$:
$$\int_0^p 2 \sin^2(\pi z)\,dz = p - \frac{\sin(2\pi p)}{2\pi}.$$ -/
theorem intervalIntegral_two_mul_sin_sq_pi (p : ℝ) :
    ∫ z in (0 : ℝ)..p, 2 * Real.sin (Real.pi * z) ^ 2 =
      p - Real.sin (2 * Real.pi * p) / (2 * Real.pi) := by
  have hcongr : (fun z : ℝ ↦ 2 * Real.sin (Real.pi * z) ^ 2) =
      fun z : ℝ ↦ 1 - Real.cos (2 * Real.pi * z) :=
    funext two_mul_sin_sq_pi_eq_one_sub_cos
  rw [hcongr]
  have hcont : Continuous (fun z : ℝ ↦ 1 - Real.cos (2 * Real.pi * z)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))
    (f' := fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t))
    (fun z _ ↦ hasDerivAt_sub_sin_two_pi_div z) (hcont.intervalIntegrable 0 p)
  simpa using hftc

/-- Reduction of the normalization integral $\int_0^1 2 \sin^2(\pi z)\,dz$ to
$\int_0^1 (1 - \cos(2\pi z))\,dz$. -/
theorem integral_two_mul_sin_sq_pi_eq_integral_one_sub_cos :
    (∫ z in (0 : ℝ)..1, 2 * Real.sin (Real.pi * z) ^ 2) =
      ∫ z in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * z)) := by
  congr 1
  ext z
  exact two_mul_sin_sq_pi_eq_one_sub_cos z

/-- Normalization identity $\int_0^1 2 \sin^2(\pi z)\,dz = 1$ for the Type-III modulation
kernel. -/
theorem integral_two_mul_sin_sq_pi :
    ∫ z in (0 : ℝ)..1, 2 * Real.sin (Real.pi * z) ^ 2 = 1 := by
  rw [integral_two_mul_sin_sq_pi_eq_integral_one_sub_cos]
  have hcont : Continuous (fun z : ℝ ↦ 1 - Real.cos (2 * Real.pi * z)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))
    (f' := fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t))
    (fun z _ ↦ hasDerivAt_sub_sin_two_pi_div z) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  simp [Real.sin_two_pi]

/-- For any valid probability density function `f`, the Type-III derangetropy functional
`typeIIIDerangetropy f` is a valid probability density function. -/
theorem isProbabilityDensity_typeIIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    IsProbabilityDensity (typeIIIDerangetropy f) := by
  refine isProbabilityDensity_iff.mpr
    ⟨typeIIIDerangetropy_nonneg hf.nonneg, integrable_typeIIIDerangetropy hf.integrable, ?_⟩
  let g : ℝ → ℝ := fun z ↦ 2 * Real.sin (Real.pi * z) ^ 2
  have hcongr : typeIIIDerangetropy f = fun x ↦ g (realCdf f x) * f x := by
    ext x
    rw [typeIIIDerangetropy_def]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous g).aestronglyMeasurable
  rw [hcongr, integral_comp_realCdf_mul_eq hf hg_meas]
  exact integral_two_mul_sin_sq_pi

/-- Closed-form cumulative distribution transformation under Type-III derangetropy: for any valid
PDF `f` and any `x : ℝ`,
$$F_{\nu_f}(x) = F(x) - \frac{\sin(2\pi F(x))}{2\pi}.$$ -/
theorem realCdf_typeIIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    realCdf (typeIIIDerangetropy f) x =
      realCdf f x - Real.sin (2 * Real.pi * realCdf f x) / (2 * Real.pi) := by
  rw [realCdf_def]
  let g : ℝ → ℝ := fun z ↦ 2 * Real.sin (Real.pi * z) ^ 2
  have hcongr : typeIIIDerangetropy f = fun t ↦ g (realCdf f t) * f t := by
    ext t
    rw [typeIIIDerangetropy_def]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous g).aestronglyMeasurable
  rw [hcongr, integral_Iic_comp_realCdf_mul_eq hf x hg_meas]
  exact intervalIntegral_two_mul_sin_sq_pi (realCdf f x)

/-- Every recursive Type-III derangetropy iterate $\nu_f^{(n)}$ of a valid PDF `f` is a valid
probability density function. -/
theorem isProbabilityDensity_typeIIIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (n : ℕ) : IsProbabilityDensity (typeIIIDerangetropyIter f n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa using isProbabilityDensity_typeIIIDerangetropy ih

/-- Recursive Type-III iterates preserve Lebesgue integrability on `ℝ`. -/
theorem integrable_typeIIIDerangetropyIter {f : ℝ → ℝ} (hf : Integrable f volume) (n : ℕ) :
    Integrable (typeIIIDerangetropyIter f n) volume := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [typeIIIDerangetropyIter_succ]
    exact integrable_typeIIIDerangetropy ih

/-- Recursive Type-III iterates preserve $L^2(\mathbb{R})$ membership for any square-integrable
function `f`. -/
theorem memLp_typeIIIDerangetropyIter {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) (n : ℕ) :
    MemLp (typeIIIDerangetropyIter f n) 2 volume := by
  induction n with
  | zero => simpa using hf2
  | succ n ih =>
    rw [typeIIIDerangetropyIter_succ]
    exact memLp_typeIIIDerangetropy ih

/-- Pointwise self-referential recursion $\nu_f^{(n+1)}(x) = 2\sin^2(\pi \mathcal{G}_f^{(n)}(x))
\nu_f^{(n)}(x)$ for the Type-III derangetropy iterates. -/
theorem typeIIIDerangetropyIter_succ_apply (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    typeIIIDerangetropyIter f (n + 1) x =
      2 * Real.sin (Real.pi * realCdf (typeIIIDerangetropyIter f n) x) ^ 2 *
        typeIIIDerangetropyIter f n x := by
  rw [typeIIIDerangetropyIter_succ, typeIIIDerangetropy_def]

/-- Exact $n$-step cumulative distribution formula for Type-III iterates via the iterated circle
map $z \mapsto z - \frac{\sin(2\pi z)}{2\pi}$. -/
theorem realCdf_typeIIIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (n : ℕ) (x : ℝ) :
    realCdf (typeIIIDerangetropyIter f n) x =
      (fun z : ℝ ↦ z - Real.sin (2 * Real.pi * z) / (2 * Real.pi))^[n] (realCdf f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [typeIIIDerangetropyIter_succ,
      realCdf_typeIIIDerangetropy (isProbabilityDensity_typeIIIDerangetropyIter hf n), ih,
      Function.iterate_succ_apply']

/-- Every recursive Type-III derangetropy iterate $\nu_f^{(n)}$ of a smooth probability density
$f \in C^\infty(\mathbb{R})$ belongs globally to $C^\infty(\mathbb{R})$. -/
theorem contDiff_typeIIIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf_cd : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (typeIIIDerangetropyIter f n) := by
  induction n with
  | zero => simpa using hf_cd
  | succ n ih =>
    rw [typeIIIDerangetropyIter_succ]
    exact contDiff_typeIIIDerangetropy
      (isProbabilityDensity_typeIIIDerangetropyIter hf n).integrable ih

/-- Concrete non-vacuity witness: the standard Gaussian density `gaussianPDFReal 0 1` is a smooth
real PDF whose recursive Type-III iterates are all globally $C^\infty(\mathbb{R})$ real PDFs. -/
theorem isProbabilityDensity_and_contDiff_typeIIIDerangetropyIter_gaussian (n : ℕ) :
    IsProbabilityDensity (typeIIIDerangetropyIter (gaussianPDFReal 0 1) n) ∧
      ContDiff ℝ ∞ (typeIIIDerangetropyIter (gaussianPDFReal 0 1) n) := by
  have hg_pdf : IsProbabilityDensity (gaussianPDFReal 0 1) :=
    isProbabilityDensity_iff.mpr ⟨gaussianPDFReal_nonneg 0 1, integrable_gaussianPDFReal 0 1,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
  have hg_cd : ContDiff ℝ ∞ (gaussianPDFReal 0 1) :=
    TauCeti.Probability.contDiff_gaussianPDFReal 0 1
  exact ⟨isProbabilityDensity_typeIIIDerangetropyIter hg_pdf n,
    contDiff_typeIIIDerangetropyIter hg_pdf hg_cd n⟩

/-! ### Uniform(0, 1) Third-Order Linear ODE, Initial Conditions, and Characteristic Polynomial -/

/-- Closed-form expression $\nu_f(x) = 2 \sin^2(\pi x)$ on $(0, 1)$ for
$f = \mathrm{Uniform}(0, 1)$. -/
theorem typeIIIDerangetropy_uniformPDFReal_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    typeIIIDerangetropy (uniformPDFReal 0 1) x = 2 * Real.sin (Real.pi * x) ^ 2 := by
  rw [typeIIIDerangetropy_def, realCdf_uniformPDFReal_of_mem_Icc hx.1.le hx.2.le,
    uniformPDFReal_zero_one_of_mem_Ioo hx, mul_one]

/-- Cosine-harmonic form $\nu_f(x) = 1 - \cos(2\pi x)$ on $(0, 1)$ for
$f = \mathrm{Uniform}(0, 1)$. -/
theorem typeIIIDerangetropy_uniformPDFReal_eq_one_sub_cos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    typeIIIDerangetropy (uniformPDFReal 0 1) x = 1 - Real.cos (2 * Real.pi * x) := by
  rw [typeIIIDerangetropy_uniformPDFReal_of_mem_Ioo hx, two_mul_sin_sq_pi_eq_one_sub_cos]

/-- For $x \le 0$, the Type-III derangetropy of $\mathrm{Uniform}(0, 1)$ vanishes identically. -/
theorem typeIIIDerangetropy_uniformPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    typeIIIDerangetropy (uniformPDFReal 0 1) x = 0 := by
  have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx h.1
  rw [typeIIIDerangetropy_def, uniformPDFReal_zero_one_of_notMem_Ioc hnot, mul_zero]

/-- On $(0, 1)$, `typeIIIDerangetropy (uniformPDFReal 0 1)` is $C^\infty$. -/
theorem contDiffOn_typeIIIDerangetropy_uniformPDFReal :
    ContDiffOn ℝ ∞ (typeIIIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
  have heq : Set.EqOn (typeIIIDerangetropy (uniformPDFReal 0 1))
      (fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x)) (Set.Ioo (0 : ℝ) 1) :=
    fun _ hx ↦ typeIIIDerangetropy_uniformPDFReal_eq_one_sub_cos hx
  refine ContDiffOn.congr ?_ heq
  exact (contDiff_const.sub
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn

private lemma hasDerivAt_one_sub_cos_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s))
      (2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos
  convert (hasDerivAt_const t (1 : ℝ)).fun_sub hc using 1
  ring

private lemma hasDerivAt_two_pi_sin_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s))
      (4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t)) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin
  convert hs.const_mul (2 * Real.pi) using 1
  ring

private lemma hasDerivAt_four_pi_sq_cos_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s))
      (-8 * Real.pi ^ 3 * Real.sin (2 * Real.pi * t)) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi * 1)) t :=
    ((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos
  convert hc.const_mul (4 * Real.pi ^ 2) using 1
  ring

/-- First derivative $\nu_f'(x) = 2\pi \sin(2\pi x)$ on $(0, 1)$ for
$f = \mathrm{Uniform}(0, 1)$. -/
theorem deriv_typeIIIDerangetropy_uniformPDFReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (typeIIIDerangetropy (uniformPDFReal 0 1)) x =
      2 * Real.pi * Real.sin (2 * Real.pi * x) := by
  have hev : typeIIIDerangetropy (uniformPDFReal 0 1) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact typeIIIDerangetropy_uniformPDFReal_eq_one_sub_cos hs
  rw [hev.deriv_eq, (hasDerivAt_one_sub_cos_two_pi x).deriv]

/-- Second derivative $\nu_f''(x) = 4\pi^2 \cos(2\pi x)$ on $(0, 1)$ for
$f = \mathrm{Uniform}(0, 1)$. -/
theorem deriv_deriv_typeIIIDerangetropy_uniformPDFReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) x =
      4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) := by
  have hev : deriv (typeIIIDerangetropy (uniformPDFReal 0 1)) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact deriv_typeIIIDerangetropy_uniformPDFReal hs
  rw [hev.deriv_eq, (hasDerivAt_two_pi_sin_two_pi x).deriv]

/-- Third derivative $\nu_f'''(x) = -8\pi^3 \sin(2\pi x)$ on $(0, 1)$ for
$f = \mathrm{Uniform}(0, 1)$. -/
theorem deriv_deriv_deriv_typeIIIDerangetropy_uniformPDFReal {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (deriv (typeIIIDerangetropy (uniformPDFReal 0 1)))) x =
      -8 * Real.pi ^ 3 * Real.sin (2 * Real.pi * x) := by
  have hev : deriv (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) =ᶠ[𝓝 x]
      fun s : ℝ ↦ 4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact deriv_deriv_typeIIIDerangetropy_uniformPDFReal hs
  rw [hev.deriv_eq, (hasDerivAt_four_pi_sq_cos_two_pi x).deriv]

/-- Third-order linear ordinary differential equation for Type-III derangetropy of
$\mathrm{Uniform}(0, 1)$: for every $x \in (0, 1)$ (where $F(x) = x$),
$$\frac{d^3 \nu_f(x)}{dx^3} + 4\pi^2 \frac{d \nu_f(x)}{dx} = 0.$$ -/
theorem typeIIIDerangetropy_uniformPDFReal_ode {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (deriv (deriv (typeIIIDerangetropy (uniformPDFReal 0 1)))) x +
      4 * Real.pi ^ 2 * deriv (typeIIIDerangetropy (uniformPDFReal 0 1)) x = 0 := by
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  rw [deriv_deriv_deriv_typeIIIDerangetropy_uniformPDFReal hx,
    deriv_typeIIIDerangetropy_uniformPDFReal hx]
  ring

/-- Random-variable formulation of the Type-III uniform differential equation for any
`X : Ω → ℝ` satisfying `HasLaw X (uniformMeasure 0 1) P`: the law-induced Type-III functional
$t \mapsto 2 \sin^2(\pi F_X(t)) F_X'(t)$ agrees with `typeIIIDerangetropy (uniformPDFReal 0 1)`
on $(0, 1)$ and satisfies $w'''(x) + 4\pi^2 w'(x) = 0$. -/
theorem typeIIIDerangetropy_uniformMeasure_ode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let F := cdf (Measure.map X P)
    let νX := fun t : ℝ ↦ 2 * Real.sin (Real.pi * F t) ^ 2 * deriv F t
    νX x = typeIIIDerangetropy (uniformPDFReal 0 1) x ∧
      deriv (deriv (deriv νX)) x + 4 * Real.pi ^ 2 * deriv νX x = 0 := by
  let F : ℝ → ℝ := cdf (Measure.map X P)
  let νX : ℝ → ℝ := fun t ↦ 2 * Real.sin (Real.pi * F t) ^ 2 * deriv F t
  have hF_eq : F = realCdf (uniformPDFReal 0 1) :=
    funext (cdf_hasLaw_uniformMeasure_eq_realCdf hX)
  have hν_eqOn : Set.EqOn νX (typeIIIDerangetropy (uniformPDFReal 0 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have hF_id : Set.EqOn F id (Set.Ioo (0 : ℝ) 1) := fun s hs ↦ by
      rw [hF_eq, realCdf_uniformPDFReal_of_mem_Icc hs.1.le hs.2.le]
      rfl
    have hdF : deriv F t = 1 := by
      rw [hF_id.deriv isOpen_Ioo ht, deriv_id]
    dsimp only [νX]
    rw [hdF, mul_one, hF_eq, realCdf_uniformPDFReal_of_mem_Icc ht.1.le ht.2.le,
      typeIIIDerangetropy_uniformPDFReal_of_mem_Ioo ht]
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hd1 := hν_eqOn.deriv isOpen_Ioo
  have hd3 := (hd1.deriv isOpen_Ioo).deriv isOpen_Ioo
  dsimp only [F, νX] at hν_eqOn hd1 hd3 ⊢
  refine ⟨hν_eqOn hx, ?_⟩
  rw [hd3 hx, hd1 hx]
  exact typeIIIDerangetropy_uniformPDFReal_ode hx0 hx1

/-- Initial conditions at $x = 0$ ($F(0) = 0$) for Type-III derangetropy of
$\mathrm{Uniform}(0, 1)$: $\nu_f(0) = 0$, $\lim_{x \to 0^+} \nu_f(x) = 0$, the two-sided first
derivative at $0$ satisfies $\nu_f'(0) = 0$ with $\lim_{x \to 0^+} \nu_f'(x) = 0$, and the
right-hand second derivative at $0$ (as well as $\lim_{x \to 0^+} \nu_f''(x)$) equals $4\pi^2$. -/
theorem typeIIIDerangetropy_uniformPDFReal_initial_values :
    typeIIIDerangetropy (uniformPDFReal 0 1) 0 = 0 ∧
      Tendsto (typeIIIDerangetropy (uniformPDFReal 0 1)) (𝓝[>] 0) (𝓝 0) ∧
      HasDerivAt (typeIIIDerangetropy (uniformPDFReal 0 1)) 0 0 ∧
      Tendsto (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) (𝓝[>] 0) (𝓝 0) ∧
      HasDerivWithinAt (deriv (typeIIIDerangetropy (uniformPDFReal 0 1))) (4 * Real.pi ^ 2)
        (Set.Ici 0) 0 ∧
      Tendsto (deriv (deriv (typeIIIDerangetropy (uniformPDFReal 0 1)))) (𝓝[>] 0)
        (𝓝 (4 * Real.pi ^ 2)) := by
  let ν := typeIIIDerangetropy (uniformPDFReal 0 1)
  have hIoo_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with x hx0 hx1
    exact ⟨hx0, hx1⟩
  have h0 : ν 0 = 0 := typeIIIDerangetropy_uniformPDFReal_of_nonpos le_rfl
  have hleft : HasDerivWithinAt ν 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ ?_) h0
    exact typeIIIDerangetropy_uniformPDFReal_of_nonpos hx
  have hright : HasDerivWithinAt ν 0 (Set.Ici 0) 0 := by
    have hg0 : HasDerivWithinAt (fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s)) 0 (Set.Ioi 0) 0 := by
      have hd := hasDerivAt_one_sub_cos_two_pi 0
      simp only [mul_zero, Real.sin_zero] at hd
      exact hd.hasDerivWithinAt
    have hev : ν =ᶠ[𝓝[>] 0] fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s) := by
      filter_upwards [hIoo_nhds] with s hs
      exact typeIIIDerangetropy_uniformPDFReal_eq_one_sub_cos hs
    exact (hg0.congr_of_eventuallyEq hev (by simp [h0])).Ici_of_Ioi
  have hderiv0 : HasDerivAt ν 0 0 := by
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  have hlim0 : Tendsto ν (𝓝[>] 0) (𝓝 0) := by
    simpa [h0] using hderiv0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (deriv ν) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s)) := by fun_prop
    have ht : Tendsto (fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [hIoo_nhds] with s hs
    exact (deriv_typeIIIDerangetropy_uniformPDFReal hs).symm
  have hd2_within : HasDerivWithinAt (deriv ν) (4 * Real.pi ^ 2) (Set.Ici 0) 0 := by
    have hg1 : HasDerivWithinAt (fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s))
        (4 * Real.pi ^ 2) (Set.Ioi 0) 0 := by
      have hd := hasDerivAt_two_pi_sin_two_pi 0
      simp only [mul_zero, Real.cos_zero, mul_one] at hd
      exact hd.hasDerivWithinAt
    have hev1 : deriv ν =ᶠ[𝓝[>] 0] fun s : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s) := by
      filter_upwards [hIoo_nhds] with s hs
      exact deriv_typeIIIDerangetropy_uniformPDFReal hs
    have hval1 : deriv ν 0 = 2 * Real.pi * Real.sin (2 * Real.pi * 0) := by
      simp [hderiv0.deriv]
    exact (hg1.congr_of_eventuallyEq hev1 hval1).Ici_of_Ioi
  have hlim2 : Tendsto (deriv (deriv ν)) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2)) := by
    have hc : Continuous (fun s : ℝ ↦ 4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s)) := by fun_prop
    have ht : Tendsto (fun s : ℝ ↦ 4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s)) (𝓝[>] 0)
        (𝓝 (4 * Real.pi ^ 2)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [hIoo_nhds] with s hs
    exact (deriv_deriv_typeIIIDerangetropy_uniformPDFReal hs).symm
  exact ⟨h0, hlim0, hderiv0, hlim1, hd2_within, hlim2⟩

/-- Characteristic polynomial $P(r) = r^3 + 4\pi^2 r \in \mathbb{C}[X]$ of the third-order
Type-III linear differential equation $w''' + 4\pi^2 w' = 0$. -/
def typeIIICharPoly : ℂ[X] :=
  Polynomial.X ^ 3 + Polynomial.C ((4 * Real.pi ^ 2 : ℝ) : ℂ) * Polynomial.X

/-- Unfolding equation for `typeIIICharPoly`. -/
theorem typeIIICharPoly_def :
    typeIIICharPoly =
      Polynomial.X ^ 3 + Polynomial.C ((4 * Real.pi ^ 2 : ℝ) : ℂ) * Polynomial.X := by
  rfl

/-- Evaluation of `typeIIICharPoly` at `r : ℂ`. -/
@[simp]
theorem eval_typeIIICharPoly (r : ℂ) :
    typeIIICharPoly.eval r = r ^ 3 + (4 * (Real.pi : ℂ) ^ 2) * r := by
  rw [typeIIICharPoly_def]
  simp

/-- The complex roots of `typeIIICharPoly` ($r^3 + 4\pi^2 r = 0$) are precisely $r = 0$,
$r = 2\pi i$, and $r = -2\pi i$. -/
theorem eval_typeIIICharPoly_eq_zero_iff (r : ℂ) :
    typeIIICharPoly.eval r = 0 ↔
      r = 0 ∨ r = 2 * Real.pi * Complex.I ∨ r = -(2 * Real.pi * Complex.I) := by
  rw [eval_typeIIICharPoly]
  have hfac : r ^ 3 + (4 * (Real.pi : ℂ) ^ 2) * r =
      r * (r - 2 * Real.pi * Complex.I) * (r + 2 * Real.pi * Complex.I) := by
    calc
      r ^ 3 + (4 * (Real.pi : ℂ) ^ 2) * r
          = r * (r ^ 2 - (4 * (Real.pi : ℂ) ^ 2) * Complex.I ^ 2) := by
            rw [Complex.I_sq]
            ring
      _ = r * (r - 2 * Real.pi * Complex.I) * (r + 2 * Real.pi * Complex.I) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

private lemma deriv_const_mul_cexp (c r : ℂ) :
    deriv (fun w : ℂ ↦ c * Complex.exp (r * w)) = fun w ↦ (c * r) * Complex.exp (r * w) := by
  ext z
  have hd : HasDerivAt (fun w : ℂ ↦ c * Complex.exp (r * w))
      ((c * r) * Complex.exp (r * z)) z := by
    convert (((hasDerivAt_id' z).const_mul r).cexp).const_mul c using 1
    ring
  exact hd.deriv

/-- An exponential mode $z \mapsto e^{r z}$ ($r \in \mathbb{C}$) solves the third-order linear
differential equation $w'''(z) + 4\pi^2 w'(z) = 0$ for all $z \in \mathbb{C}$ if and only if
$r$ is a root of `typeIIICharPoly`. -/
theorem exp_mode_typeIII_ode_iff (r : ℂ) :
    (∀ z : ℂ,
      deriv (deriv (deriv (fun w : ℂ ↦ Complex.exp (r * w)))) z +
        (4 * (Real.pi : ℂ) ^ 2) * deriv (fun w : ℂ ↦ Complex.exp (r * w)) z = 0) ↔
      typeIIICharPoly.eval r = 0 := by
  have heq : (fun w : ℂ ↦ Complex.exp (r * w)) = fun w ↦ 1 * Complex.exp (r * w) := by simp
  rw [heq, deriv_const_mul_cexp, deriv_const_mul_cexp, deriv_const_mul_cexp, eval_typeIIICharPoly]
  constructor
  · intro hall
    have h0 := hall 0
    have hfac : (r ^ 3 + (4 * (Real.pi : ℂ) ^ 2) * r) * Complex.exp (r * 0) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_right (Complex.exp_ne_zero _)
  · intro hr z
    calc
      1 * r * r * r * Complex.exp (r * z) +
          (4 * (Real.pi : ℂ) ^ 2) * (1 * r * Complex.exp (r * z))
          = (r ^ 3 + (4 * (Real.pi : ℂ) ^ 2) * r) * Complex.exp (r * z) := by ring
      _ = 0 := by rw [hr, zero_mul]

private lemma hasDerivAt_trig_two_pi (A B t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * Real.cos (2 * Real.pi * s) + B * Real.sin (2 * Real.pi * s))
      ((2 * Real.pi * B) * Real.cos (2 * Real.pi * t) +
        (-2 * Real.pi * A) * Real.sin (2 * Real.pi * t)) t := by
  have hc := (((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos).const_mul A
  have hs := (((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul B
  convert hc.fun_add hs using 1
  ring

/-- Every real linear combination $w(t) = C_0 + C_1 \cos(2\pi t) + C_2 \sin(2\pi t)$ of the
stationary and oscillatory modes solves $w'''(x) + 4\pi^2 w'(x) = 0$ on $\mathbb{R}$. -/
theorem real_general_solution_typeIII_ode (C₀ C₁ C₂ x : ℝ) :
    let w := fun t : ℝ ↦ C₀ + C₁ * Real.cos (2 * Real.pi * t) + C₂ * Real.sin (2 * Real.pi * t)
    deriv (deriv (deriv w)) x + 4 * Real.pi ^ 2 * deriv w x = 0 := by
  let h : ℝ → ℝ → ℝ → ℝ := fun A B t ↦
    A * Real.cos (2 * Real.pi * t) + B * Real.sin (2 * Real.pi * t)
  have hd_h : ∀ A B : ℝ, deriv (h A B) = h (2 * Real.pi * B) (-2 * Real.pi * A) :=
    fun A B ↦ funext fun t ↦ (hasDerivAt_trig_two_pi A B t).deriv
  have hd_w : deriv (fun t : ℝ ↦
      C₀ + C₁ * Real.cos (2 * Real.pi * t) + C₂ * Real.sin (2 * Real.pi * t)) =
      h (2 * Real.pi * C₂) (-2 * Real.pi * C₁) := by
    ext t
    have hw : HasDerivAt
        (fun s : ℝ ↦ C₀ + C₁ * Real.cos (2 * Real.pi * s) + C₂ * Real.sin (2 * Real.pi * s))
        (h (2 * Real.pi * C₂) (-2 * Real.pi * C₁) t) t := by
      convert (hasDerivAt_trig_two_pi C₁ C₂ t).const_add C₀ using 1
      ext s
      ring
    exact hw.deriv
  dsimp only
  rw [hd_w, hd_h, hd_h]
  simp only [h]
  ring

end Papers.arxiv_2504_14605
