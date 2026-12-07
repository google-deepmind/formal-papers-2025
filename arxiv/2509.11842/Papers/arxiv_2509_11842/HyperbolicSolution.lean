module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Catak, Mustafa Mullahasanoglu, "More
   solutions to the decoration transformation", arXiv:2509.11842 (v1),
   https://arxiv.org/abs/2509.11842v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticGamma.HyperbolicBetaIntegral
public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_11842.DecorationDefs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Hyperbolic Solution to the Decoration Transformation

Formalizes Section 2.1 (*Hyperbolic solution*) of *More solutions to the decoration
transformation* (`arXiv:2509.11842v1`, `main.tex`).
The hyperbolic lattice model has continuous spin variables $x_i$ (taking real values in the
lattice model and complex values analytically) with no discrete spin variable, Boltzmann weight
$$W_\alpha(x_1, x_2) = \gamma^{(2)}(-\alpha \pm x_1 \pm x_2; \omega_1, \omega_2),$$
self-interaction $S(x_0) = \gamma^{(2)}(\pm 2 x_0; \omega_1, \omega_2)^{-1}$, spin-independent
factor $\mathcal{R}(\alpha, \beta) = \gamma^{(2)}(-2\alpha; \omega_1, \omega_2)
\gamma^{(2)}(-2\beta; \omega_1, \omega_2) / \gamma^{(2)}(-2(\alpha + \beta); \omega_1,
\omega_2)$, and imaginary-axis contour integral
$\int_{-i\infty}^{i\infty} \frac{dz}{2 i \sqrt{\omega_1 \omega_2}}\,f(z)$ parameterized along
$z = i t$ ($t \in \mathbb{R}$).

Using the change of variables $a_0 = x_1 - \alpha$, $a_1 = -x_1 - \alpha$, $a_2 = x_2 - \beta$,
$a_3 = -x_2 - \beta$, the normalized integrand and closed-form right-hand side identify directly
with `EllipticGamma.hyperbolicAskeyWilsonIntegrand` and `EllipticGamma.hyperbolicAskeyWilsonRHS`,
yielding `IsContinuousDecorationSolution` via `EllipticGamma.hyperbolicAskeyWilson_integral`.
All defining formulas, symmetries, integrand/RHS reductions, `hyperbolic_reflection`, and the
concrete non-vacuity witness `hyperbolic_decorationSolution_witness` are proved strictly under
standard Lean axioms; `hyperbolic_decorationSolution`, `hyperbolic_decorationSolution_real`,
and `hyperbolic_decorationSolution_witness_solution` additionally depend on
`EllipticGamma.hyperbolicAskeyWilson_integral`.

## Main declarations

* `Papers.arxiv_2509_11842.hyperbolicBoltzmann`: hyperbolic Boltzmann weight.
* `Papers.arxiv_2509_11842.hyperbolicParams`: four-parameter substitution.
* `Papers.arxiv_2509_11842.hyperbolicSelfInteraction`: self-interaction term.
* `Papers.arxiv_2509_11842.hyperbolicFactor`: spin-independent normalization factor.
* `Papers.arxiv_2509_11842.hyperbolicContour`: imaginary-axis contour functional.
* `Papers.arxiv_2509_11842.hyperbolic_reflection`: reflection law.
* `Papers.arxiv_2509_11842.hyperbolic_integrand_eq`,
  `Papers.arxiv_2509_11842.hyperbolic_rhs_eq`: reductions to the hyperbolic beta integral.
* `Papers.arxiv_2509_11842.hyperbolic_decorationSolution`,
  `Papers.arxiv_2509_11842.hyperbolic_decorationSolution_real`: main decoration solution.
* `Papers.arxiv_2509_11842.hyperbolic_decorationSolution_witness`,
  `Papers.arxiv_2509_11842.hyperbolic_decorationSolution_witness_solution`: concrete joint
  satisfiability and nonvanishing witnesses.

## Source correspondence

* `main.tex` (`arXiv:2509.11842v1`), Section 2.1:
  - Eq. (2.2) (hyperbolic gamma function): `PaperLib.EllipticGamma.bernoulliTwoTwo`,
    `PaperLib.EllipticGamma.hyperbolicGamma`.
  - Eq. (2.3) (reflection property): `hyperbolic_reflection`.
  - Eqs. (2.4)--(2.5) (hyperbolic beta integral and $\gamma^{(2)}(\pm z)$):
    `EllipticGamma.hyperbolicAskeyWilson_integral`, `PaperLib.EllipticGamma.hyperbolicGammaPM`.
  - Eq. (2.6) (Boltzmann weight): `hyperbolicBoltzmann`.
  - Eq. (2.7) (change of variables): `hyperbolicParams`.
  - Eq. (2.8) (self-interaction): `hyperbolicSelfInteraction`.
  - Eq. (2.9) (spin-independent factor and decoration identity): `hyperbolicFactor`,
    `hyperbolicContour`, `hyperbolic_integrand_eq`, `hyperbolic_rhs_eq`,
    `hyperbolic_decorationSolution`, `hyperbolic_decorationSolution_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_11842

open MeasureTheory

/-! ### Hyperbolic Boltzmann weight, substitution, self-interaction, and contour -/

section HyperbolicDefinitions

/-- Boltzmann weight for the hyperbolic model:
$W_\alpha(x_1, x_2) = \gamma^{(2)}(-\alpha \pm x_1 \pm x_2; \omega_1, \omega_2)$. -/
noncomputable def hyperbolicBoltzmann (ω₁ ω₂ α x₁ x₂ : ℂ) : ℂ :=
  PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ + x₂) ω₁ ω₂ *
    PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ - x₂) ω₁ ω₂ *
    PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ + x₂) ω₁ ω₂ *
    PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ - x₂) ω₁ ω₂

/-- Unapplied defining formula for `hyperbolicBoltzmann`. -/
theorem hyperbolicBoltzmann_def (ω₁ ω₂ : ℂ) :
    hyperbolicBoltzmann ω₁ ω₂ = fun α x₁ x₂ : ℂ ↦
      PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ + x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ - x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ + x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ - x₂) ω₁ ω₂ := by
  rfl

/-- Pointwise evaluation formula for `hyperbolicBoltzmann`. -/
@[simp, grind =]
theorem hyperbolicBoltzmann_apply (ω₁ ω₂ α x₁ x₂ : ℂ) :
    hyperbolicBoltzmann ω₁ ω₂ α x₁ x₂ =
      PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ + x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α + x₁ - x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ + x₂) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-α - x₁ - x₂) ω₁ ω₂ := by
  rfl

/-- Spin-exchange symmetry $W_\alpha(x_1, x_2) = W_\alpha(x_2, x_1)$ of `hyperbolicBoltzmann`. -/
theorem hyperbolicBoltzmann_symm (ω₁ ω₂ α x₁ x₂ : ℂ) :
    hyperbolicBoltzmann ω₁ ω₂ α x₁ x₂ = hyperbolicBoltzmann ω₁ ω₂ α x₂ x₁ := by
  simp only [hyperbolicBoltzmann_apply]
  rw [show -α + x₁ + x₂ = -α + x₂ + x₁ by ring,
    show -α + x₁ - x₂ = -α - x₂ + x₁ by ring,
    show -α - x₁ + x₂ = -α + x₂ - x₁ by ring,
    show -α - x₁ - x₂ = -α - x₂ - x₁ by ring]
  ring

/-- Left spin-reflection invariance $W_\alpha(-x_1, x_2) = W_\alpha(x_1, x_2)$. -/
theorem hyperbolicBoltzmann_neg_left (ω₁ ω₂ α x₁ x₂ : ℂ) :
    hyperbolicBoltzmann ω₁ ω₂ α (-x₁) x₂ = hyperbolicBoltzmann ω₁ ω₂ α x₁ x₂ := by
  simp only [hyperbolicBoltzmann_apply]
  rw [show -α + -x₁ + x₂ = -α - x₁ + x₂ by ring,
    show -α + -x₁ - x₂ = -α - x₁ - x₂ by ring,
    show -α - -x₁ + x₂ = -α + x₁ + x₂ by ring,
    show -α - -x₁ - x₂ = -α + x₁ - x₂ by ring]
  ring

/-- Right spin-reflection invariance $W_\alpha(x_1, -x_2) = W_\alpha(x_1, x_2)$. -/
theorem hyperbolicBoltzmann_neg_right (ω₁ ω₂ α x₁ x₂ : ℂ) :
    hyperbolicBoltzmann ω₁ ω₂ α x₁ (-x₂) = hyperbolicBoltzmann ω₁ ω₂ α x₁ x₂ := by
  simp only [hyperbolicBoltzmann_apply]
  rw [show -α + x₁ + -x₂ = -α + x₁ - x₂ by ring,
    show -α + x₁ - -x₂ = -α + x₁ + x₂ by ring,
    show -α - x₁ + -x₂ = -α - x₁ - x₂ by ring,
    show -α - x₁ - -x₂ = -α - x₁ + x₂ by ring]
  ring

/-- Change of variables mapping spectral parameters $\alpha, \beta$ and
outer spins $x_1, x_2$ to the four beta-integral parameters
$a_0 = x_1 - \alpha$, $a_1 = -x_1 - \alpha$, $a_2 = x_2 - \beta$, $a_3 = -x_2 - \beta$. -/
def hyperbolicParams (α β x₁ x₂ : ℂ) : Fin 4 → ℂ := fun j ↦
  match j with
  | 0 => x₁ - α
  | 1 => -x₁ - α
  | 2 => x₂ - β
  | 3 => -x₂ - β

/-- Unapplied defining formula for `hyperbolicParams`. -/
theorem hyperbolicParams_def (α β x₁ x₂ : ℂ) :
    hyperbolicParams α β x₁ x₂ = fun j ↦
      match j with
      | 0 => x₁ - α
      | 1 => -x₁ - α
      | 2 => x₂ - β
      | 3 => -x₂ - β := by
  rfl

/-- Evaluation of `hyperbolicParams` at index `0`. -/
@[simp]
theorem hyperbolicParams_zero (α β x₁ x₂ : ℂ) :
    hyperbolicParams α β x₁ x₂ 0 = x₁ - α := by
  rfl

/-- Evaluation of `hyperbolicParams` at index `1`. -/
@[simp]
theorem hyperbolicParams_one (α β x₁ x₂ : ℂ) :
    hyperbolicParams α β x₁ x₂ 1 = -x₁ - α := by
  rfl

/-- Evaluation of `hyperbolicParams` at index `2`. -/
@[simp]
theorem hyperbolicParams_two (α β x₁ x₂ : ℂ) :
    hyperbolicParams α β x₁ x₂ 2 = x₂ - β := by
  rfl

/-- Evaluation of `hyperbolicParams` at index `3`. -/
@[simp]
theorem hyperbolicParams_three (α β x₁ x₂ : ℂ) :
    hyperbolicParams α β x₁ x₂ 3 = -x₂ - β := by
  rfl

/-- Balancing sum $\sum_{j=0}^3 a_j = -2(\alpha + \beta)$ for `hyperbolicParams`. -/
theorem hyperbolicParams_sum (α β x₁ x₂ : ℂ) :
    (∑ j : Fin 4, hyperbolicParams α β x₁ x₂ j) = -2 * (α + β) := by
  rw [Fin.sum_univ_four]
  simp only [hyperbolicParams_zero, hyperbolicParams_one, hyperbolicParams_two,
    hyperbolicParams_three]
  ring

/-- Self-interaction term for the central continuous spin:
$S(x_0) = \gamma^{(2)}(\pm 2 x_0; \omega_1, \omega_2)^{-1}$. -/
noncomputable def hyperbolicSelfInteraction (ω₁ ω₂ x₀ : ℂ) : ℂ :=
  (PaperLib.EllipticGamma.hyperbolicGammaPM (2 * x₀) ω₁ ω₂)⁻¹

/-- Unapplied defining formula for `hyperbolicSelfInteraction`. -/
theorem hyperbolicSelfInteraction_def (ω₁ ω₂ : ℂ) :
    hyperbolicSelfInteraction ω₁ ω₂ = fun x₀ : ℂ ↦
      (PaperLib.EllipticGamma.hyperbolicGammaPM (2 * x₀) ω₁ ω₂)⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `hyperbolicSelfInteraction`. -/
@[simp, grind =]
theorem hyperbolicSelfInteraction_apply (ω₁ ω₂ x₀ : ℂ) :
    hyperbolicSelfInteraction ω₁ ω₂ x₀ =
      (PaperLib.EllipticGamma.hyperbolicGammaPM (2 * x₀) ω₁ ω₂)⁻¹ := by
  rfl

/-- Evenness $S(-x_0) = S(x_0)$ of `hyperbolicSelfInteraction`. -/
theorem hyperbolicSelfInteraction_neg (ω₁ ω₂ x₀ : ℂ) :
    hyperbolicSelfInteraction ω₁ ω₂ (-x₀) = hyperbolicSelfInteraction ω₁ ω₂ x₀ := by
  simp only [hyperbolicSelfInteraction_apply, mul_neg, PaperLib.EllipticGamma.hyperbolicGammaPM_neg]

/-- Spin-independent normalization factor $\mathcal{R}(\alpha, \beta) =
\frac{\gamma^{(2)}(-2\alpha; \omega_1, \omega_2)\gamma^{(2)}(-2\beta; \omega_1, \omega_2)}
{\gamma^{(2)}(-2(\alpha + \beta); \omega_1, \omega_2)}$. -/
noncomputable def hyperbolicFactor (ω₁ ω₂ α β : ℂ) : ℂ :=
  PaperLib.EllipticGamma.hyperbolicGamma (-2 * α) ω₁ ω₂ *
    PaperLib.EllipticGamma.hyperbolicGamma (-2 * β) ω₁ ω₂ /
    PaperLib.EllipticGamma.hyperbolicGamma (-2 * (α + β)) ω₁ ω₂

/-- Defining formula for `hyperbolicFactor`. -/
theorem hyperbolicFactor_def (ω₁ ω₂ α β : ℂ) :
    hyperbolicFactor ω₁ ω₂ α β =
      PaperLib.EllipticGamma.hyperbolicGamma (-2 * α) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-2 * β) ω₁ ω₂ /
        PaperLib.EllipticGamma.hyperbolicGamma (-2 * (α + β)) ω₁ ω₂ := by
  rfl

/-- Symmetry $\mathcal{R}(\alpha, \beta) = \mathcal{R}(\beta, \alpha)$ of `hyperbolicFactor`. -/
theorem hyperbolicFactor_comm (ω₁ ω₂ α β : ℂ) :
    hyperbolicFactor ω₁ ω₂ α β = hyperbolicFactor ω₁ ω₂ β α := by
  rw [hyperbolicFactor_def, hyperbolicFactor_def,
    mul_comm (PaperLib.EllipticGamma.hyperbolicGamma (-2 * α) ω₁ ω₂), add_comm α β]

/-- Imaginary-axis contour functional $\int_{-i\infty}^{i\infty} \frac{dz}{2i\sqrt{\omega_1
\omega_2}}\,f(z)$, parameterized along $z = i t$ ($t \in \mathbb{R}$) as
$(2 (\omega_1 \omega_2)^{1/2})^{-1} \int_{\mathbb{R}} f(i t)\,dt$. -/
noncomputable def hyperbolicContour (ω₁ ω₂ : ℂ) (f : ℂ → ℂ) : ℂ :=
  (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))⁻¹ * ∫ t : ℝ, f (Complex.I * (t : ℂ))

/-- Defining formula for `hyperbolicContour`. -/
theorem hyperbolicContour_def (ω₁ ω₂ : ℂ) (f : ℂ → ℂ) :
    hyperbolicContour ω₁ ω₂ f =
      (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))⁻¹ * ∫ t : ℝ, f (Complex.I * (t : ℂ)) := by
  rfl

end HyperbolicDefinitions

/-! ### Reflection law and reduction to the hyperbolic beta integral -/

section HyperbolicDecoration

/-- Reflection property of the hyperbolic gamma function:
$\gamma^{(2)}(\omega_1 + \omega_2 - z; \omega_1, \omega_2) \gamma^{(2)}(z; \omega_1, \omega_2)
= 1$ for $\mathrm{Im}(\omega_1 / \omega_2) > 0$ away from denominator `qPochhammerInf` zeros. -/
theorem hyperbolic_reflection {z ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hden₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * z / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (ω₁ + ω₂ - z) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) :
    PaperLib.EllipticGamma.hyperbolicGamma (ω₁ + ω₂ - z) ω₁ ω₂ *
      PaperLib.EllipticGamma.hyperbolicGamma z ω₁ ω₂ = 1 :=
  PaperLib.EllipticGamma.hyperbolicGamma_reflection hω hden₁ hden₂

/-- Pointwise identification along $x_0 = i t$ ($t \in \mathbb{R}$) between the normalized
hyperbolic decoration integrand and `EllipticGamma.hyperbolicAskeyWilsonIntegrand` under the
parameter substitution `hyperbolicParams`. -/
theorem hyperbolic_integrand_eq (ω₁ ω₂ α β x₁ x₂ : ℂ) (t : ℝ) :
    (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))⁻¹ *
        (hyperbolicSelfInteraction ω₁ ω₂ (Complex.I * (t : ℂ)) *
          hyperbolicBoltzmann ω₁ ω₂ α x₁ (Complex.I * (t : ℂ)) *
          hyperbolicBoltzmann ω₁ ω₂ β x₂ (Complex.I * (t : ℂ))) =
      EllipticGamma.hyperbolicAskeyWilsonIntegrand ω₁ ω₂
        (hyperbolicParams α β x₁ x₂) t := by
  rw [EllipticGamma.hyperbolicAskeyWilsonIntegrand_apply, Fin.prod_univ_four]
  simp only [hyperbolicParams_zero, hyperbolicParams_one, hyperbolicParams_two,
    hyperbolicParams_three, hyperbolicSelfInteraction_apply, hyperbolicBoltzmann_apply]
  rw [show x₁ - α + Complex.I * (t : ℂ) = -α + x₁ + Complex.I * (t : ℂ) by ring,
    show x₁ - α - Complex.I * (t : ℂ) = -α + x₁ - Complex.I * (t : ℂ) by ring,
    show -x₁ - α + Complex.I * (t : ℂ) = -α - x₁ + Complex.I * (t : ℂ) by ring,
    show -x₁ - α - Complex.I * (t : ℂ) = -α - x₁ - Complex.I * (t : ℂ) by ring,
    show x₂ - β + Complex.I * (t : ℂ) = -β + x₂ + Complex.I * (t : ℂ) by ring,
    show x₂ - β - Complex.I * (t : ℂ) = -β + x₂ - Complex.I * (t : ℂ) by ring,
    show -x₂ - β + Complex.I * (t : ℂ) = -β - x₂ + Complex.I * (t : ℂ) by ring,
    show -x₂ - β - Complex.I * (t : ℂ) = -β - x₂ - Complex.I * (t : ℂ) by ring,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Identification of `EllipticGamma.hyperbolicAskeyWilsonRHS` under `hyperbolicParams` with the
product $\mathcal{R}(\alpha, \beta) W_{\alpha + \beta}(x_1, x_2)$. -/
theorem hyperbolic_rhs_eq (ω₁ ω₂ α β x₁ x₂ : ℂ) :
    EllipticGamma.hyperbolicAskeyWilsonRHS ω₁ ω₂ (hyperbolicParams α β x₁ x₂) =
      hyperbolicFactor ω₁ ω₂ α β * hyperbolicBoltzmann ω₁ ω₂ (α + β) x₁ x₂ := by
  rw [EllipticGamma.hyperbolicAskeyWilsonRHS_def, hyperbolicParams_sum, hyperbolicFactor_def,
    hyperbolicBoltzmann_apply]
  have hprod : (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j,
      PaperLib.EllipticGamma.hyperbolicGamma
        (hyperbolicParams α β x₁ x₂ j + hyperbolicParams α β x₁ x₂ k) ω₁ ω₂) =
      PaperLib.EllipticGamma.hyperbolicGamma (-2 * α) ω₁ ω₂ *
        PaperLib.EllipticGamma.hyperbolicGamma (-2 * β) ω₁ ω₂ *
        (PaperLib.EllipticGamma.hyperbolicGamma (-(α + β) + x₁ + x₂) ω₁ ω₂ *
          PaperLib.EllipticGamma.hyperbolicGamma (-(α + β) + x₁ - x₂) ω₁ ω₂ *
          PaperLib.EllipticGamma.hyperbolicGamma (-(α + β) - x₁ + x₂) ω₁ ω₂ *
          PaperLib.EllipticGamma.hyperbolicGamma (-(α + β) - x₁ - x₂) ω₁ ω₂) := by
    rw [Fin.prod_univ_four]
    have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
    have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
    have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
    have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
    rw [h0, h1, h2, h3]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.prod_singleton, Finset.prod_empty, mul_one,
      hyperbolicParams_zero, hyperbolicParams_one, hyperbolicParams_two, hyperbolicParams_three]
    rw [show x₁ - α + (-x₁ - α) = -2 * α by ring,
      show x₁ - α + (x₂ - β) = -(α + β) + x₁ + x₂ by ring,
      show x₁ - α + (-x₂ - β) = -(α + β) + x₁ - x₂ by ring,
      show -x₁ - α + (x₂ - β) = -(α + β) - x₁ + x₂ by ring,
      show -x₁ - α + (-x₂ - β) = -(α + β) - x₁ - x₂ by ring,
      show x₂ - β + (-x₂ - β) = -2 * β by ring]
    ring
  rw [hprod, mul_div_right_comm]

private lemma forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j : Fin 4, P j := by
  rintro ⟨j, hj⟩
  rcases j with _ | _ | _ | _ | j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- **Hyperbolic solution to the decoration transformation** (Eq. (2.4) under the substitution
of Eq. (2.7)): for $\mathrm{Im}(\omega_1 / \omega_2) > 0$, $\mathrm{Re}(\omega_1) > 0$,
$\mathrm{Re}(\omega_2) > 0$, $|x_{1,\mathrm{re}}| < -\alpha_{\mathrm{re}}$,
$|x_{2,\mathrm{re}}| < -\beta_{\mathrm{re}}$, balancing condition
$\mathrm{Re}((-2(\alpha + \beta) - (\omega_1 + \omega_2)) / (\omega_1 \omega_2)) < 0$, and
nonvanishing of the right-hand side denominator `qPochhammerInf` factors, the hyperbolic weights
satisfy `IsContinuousDecorationSolution` with additive spectral composition. -/
theorem hyperbolic_decorationSolution {ω₁ ω₂ α β x₁ x₂ : ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hx₁ : |x₁.re| < -α.re) (hx₂ : |x₂.re| < -β.re)
    (hbal : ((-2 * (α + β) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I *
          (hyperbolicParams α β x₁ x₂ j + hyperbolicParams α β x₁ x₂ k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0) :
    IsContinuousDecorationSolution (hyperbolicContour ω₁ ω₂) (· + ·)
      (hyperbolicBoltzmann ω₁ ω₂) (hyperbolicSelfInteraction ω₁ ω₂)
      (hyperbolicFactor ω₁ ω₂) α β x₁ x₂ := by
  have hx₁' := abs_lt.mp hx₁
  have hx₂' := abs_lt.mp hx₂
  have ha : ∀ j : Fin 4, 0 < (hyperbolicParams α β x₁ x₂ j).re := by
    refine forall_fin_four ?_ ?_ ?_ ?_
    · rw [hyperbolicParams_zero, Complex.sub_re]
      linarith [hx₁'.1]
    · rw [hyperbolicParams_one, Complex.sub_re, Complex.neg_re]
      linarith [hx₁'.2]
    · rw [hyperbolicParams_two, Complex.sub_re]
      linarith [hx₂'.1]
    · rw [hyperbolicParams_three, Complex.sub_re, Complex.neg_re]
      linarith [hx₂'.2]
  have hbal' : ((∑ j : Fin 4, hyperbolicParams α β x₁ x₂ j - (ω₁ + ω₂)) /
      (ω₁ * ω₂)).re < 0 := by
    simpa [hyperbolicParams_sum] using hbal
  have hsum₁' : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I *
        (∑ j : Fin 4, hyperbolicParams α β x₁ x₂ j) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    simpa [hyperbolicParams_sum] using hden_sum₁
  have hsum₂' : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I *
        (∑ j : Fin 4, hyperbolicParams α β x₁ x₂ j) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 := by
    simpa [hyperbolicParams_sum] using hden_sum₂
  rw [isContinuousDecorationSolution_def, hyperbolicContour_def,
    ← MeasureTheory.integral_const_mul]
  simp_rw [hyperbolic_integrand_eq]
  rw [EllipticGamma.hyperbolicAskeyWilson_integral hω_im hω₁_re hω₂_re ha hbal'
    hden_pair hsum₁' hsum₂', hyperbolic_rhs_eq]

/-- Specialization of `hyperbolic_decorationSolution` to real continuous spins
$x_1, x_2 \in \mathbb{R}$, matching the lattice spin domain $x_i \in \mathbb{R}$. -/
theorem hyperbolic_decorationSolution_real {ω₁ ω₂ α β : ℂ} {x₁ x₂ : ℝ}
    (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hx₁ : |x₁| < -α.re) (hx₂ : |x₂| < -β.re)
    (hbal : ((-2 * (α + β) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I *
          (hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) j +
            hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0) :
    IsContinuousDecorationSolution (hyperbolicContour ω₁ ω₂) (· + ·)
      (hyperbolicBoltzmann ω₁ ω₂) (hyperbolicSelfInteraction ω₁ ω₂)
      (hyperbolicFactor ω₁ ω₂) α β (x₁ : ℂ) (x₂ : ℂ) :=
  hyperbolic_decorationSolution hω_im hω₁_re hω₂_re (by simpa using hx₁)
    (by simpa using hx₂) hbal hden_pair hden_sum₁ hden_sum₂

end HyperbolicDecoration

/-! ### Concrete joint satisfiability and nonvanishing witness -/

section HyperbolicWitness

private lemma one_add_I_div_one_sub_I : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
  rw [div_eq_iff (by norm_num [Complex.ext_iff]), mul_sub, mul_one, Complex.I_mul_I]
  ring

private lemma norm_exp_q_witness :
    ‖Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I))‖ < 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 + Complex.I) / (1 - Complex.I) =
      -((2 * Real.pi : ℝ) : ℂ) by
    rw [mul_div_assoc, one_add_I_div_one_sub_I]
    push_cast
    ring_nf
    simp [Complex.I_sq],
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma norm_exp_qt_witness :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I) / (1 + Complex.I))‖ < 1 := by
  have hdiv : (1 - Complex.I) / (1 + Complex.I) = -Complex.I := by
    rw [div_eq_iff (by norm_num [Complex.ext_iff]), mul_add, mul_one, neg_mul, Complex.I_mul_I]
    ring
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 - Complex.I) / (1 + Complex.I) =
      -((2 * Real.pi : ℝ) : ℂ) by
    rw [mul_div_assoc, hdiv]
    push_cast
    ring_nf
    simp [Complex.I_sq],
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma neg_two_pi_I_div_one_add_I_re (z : ℂ) :
    (-2 * (Real.pi : ℂ) * Complex.I * z / (1 + Complex.I)).re = Real.pi * (z.im - z.re) := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * z / (1 + Complex.I) = -((Real.pi : ℂ) * z *
    (1 + Complex.I)) by rw [div_eq_iff (by norm_num [Complex.ext_iff])]; ring_nf; simp]
  simp [Complex.mul_re]
  ring

private lemma neg_two_pi_I_div_one_sub_I_add_q_re (z : ℂ) :
    (-2 * (Real.pi : ℂ) * Complex.I * z / (1 - Complex.I) +
        2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I)).re =
      Real.pi * (z.re + z.im - 2) := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * z / (1 - Complex.I) = (Real.pi : ℂ) * z *
      (1 - Complex.I) by rw [div_eq_iff (by norm_num [Complex.ext_iff])]; ring_nf; simp,
    show 2 * (Real.pi : ℂ) * Complex.I * (1 + Complex.I) / (1 - Complex.I) = -((2 * Real.pi : ℝ) :
      ℂ) by rw [mul_div_assoc, one_add_I_div_one_sub_I]; push_cast; ring_nf; simp [Complex.I_sq]]
  simp [Complex.add_re, Complex.mul_re]
  ring

private lemma qPoch_qt_ne_zero_of_im_lt_re {z : ℂ} (hz : z.im < z.re) :
    TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * z / (1 + Complex.I)))
      (Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I) / (1 + Complex.I))) ≠ 0 := by
  apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one norm_exp_qt_witness
  rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_two_pi_I_div_one_add_I_re]
  nlinarith [Real.pi_pos]

private lemma qPoch_q_ne_zero_of_re_add_im_lt_two {z : ℂ} (hz : z.re + z.im < 2) :
    TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * z / (1 - Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I)))
      (Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I))) ≠ 0 := by
  apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one norm_exp_q_witness
  rw [← Complex.exp_add, Complex.norm_exp, Real.exp_lt_one_iff,
    neg_two_pi_I_div_one_sub_I_add_q_re]
  nlinarith [Real.pi_pos]

private lemma hyperbolicGamma_witness_ne_zero {z : ℂ} (h1 : z.im < z.re)
    (h2 : z.re + z.im < 2) :
    PaperLib.EllipticGamma.hyperbolicGamma z (1 + Complex.I) (1 - Complex.I) ≠ 0 :=
  PaperLib.EllipticGamma.hyperbolicGamma_ne_zero
    (qPoch_q_ne_zero_of_re_add_im_lt_two h2)
    (qPoch_qt_ne_zero_of_im_lt_re h1)

/-- Joint intended-domain witness for `hyperbolic_decorationSolution_real` at
$\omega_1 = 1 + i$, $\omega_2 = 1 - i$, $\alpha = -1/4$, $\beta = -1/4$, $x_1 = 1/8$,
$x_2 = -1/16$, verifying every hypothesis jointly together with nonvanishing of
`hyperbolicFactor` and `hyperbolicBoltzmann` (at both $\alpha$ and $\alpha + \beta$), proved
strictly under standard Lean axioms. -/
theorem hyperbolic_decorationSolution_witness :
    let ω₁ : ℂ := 1 + Complex.I
    let ω₂ : ℂ := 1 - Complex.I
    let α : ℂ := -1 / 4
    let β : ℂ := -1 / 4
    let x₁ : ℝ := 1 / 8
    let x₂ : ℝ := -1 / 16
    0 < (ω₁ / ω₂).im ∧
      0 < ω₁.re ∧
      0 < ω₂.re ∧
      |x₁| < -α.re ∧
      |x₂| < -β.re ∧
      ((-2 * (α + β) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I *
            (hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) j +
              hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) k) / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 ∧
      hyperbolicFactor ω₁ ω₂ α β ≠ 0 ∧
      hyperbolicBoltzmann ω₁ ω₂ α (x₁ : ℂ) (x₂ : ℂ) ≠ 0 ∧
      hyperbolicBoltzmann ω₁ ω₂ (α + β) (x₁ : ℂ) (x₂ : ℂ) ≠ 0 := by
  intro ω₁ ω₂ α β x₁ x₂
  have hω_im : 0 < (ω₁ / ω₂).im := by
    dsimp only [ω₁, ω₂]
    rw [one_add_I_div_one_sub_I, Complex.I_im]
    exact zero_lt_one
  have hω₁_re : 0 < ω₁.re := by dsimp only [ω₁]; norm_num
  have hω₂_re : 0 < ω₂.re := by dsimp only [ω₂]; norm_num
  have hx₁ : |x₁| < -α.re := by dsimp only [x₁, α]; norm_num
  have hx₂ : |x₂| < -β.re := by dsimp only [x₂, β]; norm_num
  have hbal : ((-2 * (α + β) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 := by
    have hprod : (1 + Complex.I) * (1 - Complex.I) = 2 := by
      ring_nf
      norm_num [Complex.I_sq]
    dsimp only [ω₁, ω₂, α, β]
    rw [show -2 * ((-1 / 4 : ℂ) + -1 / 4) - (1 + Complex.I + (1 - Complex.I)) = -1 by ring,
      hprod]
    norm_num
  have hpair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I *
          (hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) j +
            hyperbolicParams α β (x₁ : ℂ) (x₂ : ℂ) k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_ <;> intro hjk
    all_goals
      try exact absurd hjk (by decide)
    all_goals
      dsimp only [ω₁, ω₂, α, β, x₁, x₂]
      refine qPoch_qt_ne_zero_of_im_lt_re ?_
      try rw [hyperbolicParams_zero]
      try rw [hyperbolicParams_one]
      try rw [hyperbolicParams_two]
      try rw [hyperbolicParams_three]
      norm_num
  have hsum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := by
    dsimp only [ω₁, ω₂, α, β]
    exact qPoch_qt_ne_zero_of_im_lt_re (by norm_num)
  have hsum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (-2 * (α + β)) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 := by
    dsimp only [ω₁, ω₂, α, β]
    exact qPoch_q_ne_zero_of_re_add_im_lt_two (by norm_num)
  have hfac : hyperbolicFactor ω₁ ω₂ α β ≠ 0 := by
    dsimp only [ω₁, ω₂, α, β]
    rw [hyperbolicFactor_def]
    refine div_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      exact hyperbolicGamma_witness_ne_zero (by norm_num) (by norm_num)
  have hBα : hyperbolicBoltzmann ω₁ ω₂ α (x₁ : ℂ) (x₂ : ℂ) ≠ 0 := by
    dsimp only [ω₁, ω₂, α, x₁, x₂]
    rw [hyperbolicBoltzmann_apply]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact hyperbolicGamma_witness_ne_zero (by norm_num) (by norm_num)
  have hBαβ : hyperbolicBoltzmann ω₁ ω₂ (α + β) (x₁ : ℂ) (x₂ : ℂ) ≠ 0 := by
    dsimp only [ω₁, ω₂, α, β, x₁, x₂]
    rw [hyperbolicBoltzmann_apply]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact hyperbolicGamma_witness_ne_zero (by norm_num) (by norm_num)
  exact ⟨hω_im, hω₁_re, hω₂_re, hx₁, hx₂, hbal, hpair, hsum₁, hsum₂, hfac, hBα, hBαβ⟩

/-- Concrete solution witness verifying `IsContinuousDecorationSolution` together with
right-hand side nonvanishing at the intended-domain parameters of
`hyperbolic_decorationSolution_witness`. -/
theorem hyperbolic_decorationSolution_witness_solution :
    let ω₁ : ℂ := 1 + Complex.I
    let ω₂ : ℂ := 1 - Complex.I
    let α : ℂ := -1 / 4
    let β : ℂ := -1 / 4
    let x₁ : ℝ := 1 / 8
    let x₂ : ℝ := -1 / 16
    IsContinuousDecorationSolution (hyperbolicContour ω₁ ω₂) (· + ·)
      (hyperbolicBoltzmann ω₁ ω₂) (hyperbolicSelfInteraction ω₁ ω₂)
      (hyperbolicFactor ω₁ ω₂) α β (x₁ : ℂ) (x₂ : ℂ) ∧
      hyperbolicFactor ω₁ ω₂ α β *
        hyperbolicBoltzmann ω₁ ω₂ (α + β) (x₁ : ℂ) (x₂ : ℂ) ≠ 0 := by
  obtain ⟨hω_im, hω₁_re, hω₂_re, hx₁, hx₂, hbal, hpair, hsum₁, hsum₂, hfac, _, hBαβ⟩ :=
    hyperbolic_decorationSolution_witness
  exact ⟨hyperbolic_decorationSolution_real hω_im hω₁_re hω₂_re hx₁ hx₂ hbal hpair hsum₁ hsum₂,
    mul_ne_zero hfac hBαβ⟩

end HyperbolicWitness

end Papers.arxiv_2509_11842
