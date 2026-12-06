module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "A novel construction
   of Jacobi's elliptic functions from deformed Lie algebra", arXiv:2502.02604 (v1),
   https://arxiv.org/abs/2502.02604v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_02604.DeformedSo21
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic

/-!
# Differential Realization of Deformed $\mathfrak{so}(2, 1)$ and Jacobi Elliptic Functions

Formalization of Section 1 (vector field Lie brackets, Jacobi identity, and algebraic elliptic
integral inverses), Section 3 (coupled nonlinear ODEs, Jacobi elliptic coefficient functions,
sign-restricted Eq. (8), differential Casimir operator, and $\kappa = 0$ trigonometric reduction),
and Remark 1 of `arXiv:2502.02604v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2502_02604.vectorFieldOp`: first-order differential operator
  $(V_f g)(u) = f(u) g'(u)$ on $\mathbb{R}$.
- `Papers.arxiv_2502_02604.vectorFieldOp_commutator_apply` and
  `Papers.arxiv_2502_02604.vectorFieldOp_jacobi`: Lie bracket formula
  $[V_{f_1}, V_{f_2}] = V_{f_1 f_2' - f_2 f_1'}$ and Jacobi identity.
- `Papers.arxiv_2502_02604.jacobiFieldCoeff`: coefficient triplet
  $f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$, $f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$,
  $f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$.
- `Papers.arxiv_2502_02604.jacobiFieldCoeff_ode_system`: coupled nonlinear ODE system Eq. (7).
- `Papers.arxiv_2502_02604.jacobiFieldCoeff_reduced_ode` and
  `Papers.arxiv_2502_02604.jacobiFieldCoeff_reduced_ode_sqrt`: global squared form and
  sign-restricted square-root form of Eq. (8).
- `Papers.arxiv_2502_02604.jacobiFieldCoeff_sn_integral_eq`,
  `Papers.arxiv_2502_02604.jacobiCn_integral_eq`, and
  `Papers.arxiv_2502_02604.jacobiDn_integral_eq`: algebraic elliptic integral inversions for
  $\mathrm{sn}$, $\mathrm{cn}$, and $\mathrm{dn}$ (`main.tex` lines 106–110, 196–197).
- `Papers.arxiv_2502_02604.jacobiVectorField_lieBracket` and
  `Papers.arxiv_2502_02604.jacobiVectorField_rescaled_lieBracket`: commutation relations of the
  Jacobi vector fields and the rescaled realization matching Eq. (6).
- `Papers.arxiv_2502_02604.jacobiCasimirOp_apply`: evaluation of the differential Casimir
  $\mathcal{C}_T = V_1^2 - V_2^2 - (1 - \kappa^2) V_3^2$ on $C^2$ functions.

## Source correspondence

- `main.tex` lines 95–100: `vectorFieldOp`,
  `vectorFieldOp_commutator_apply`, `vectorFieldOp_commutator_antisymm`, `vectorFieldOp_jacobi`.
- `main.tex` lines 106–110, 196–197: `legendreF_jacobiAm_eq`,
  `jacobiFieldCoeff_sn_integral_eq`, `jacobiFieldCoeff_sn_of_integral`,
  `jacobiCn_integral_eq`, `jacobiFieldCoeff_cn_of_integral`,
  `jacobiDn_integral_eq`, `jacobiFieldCoeff_dn_of_integral`, `not_dn_inv_source_integrand`.
- `main.tex` lines 183–198: `jacobiFieldCoeff`,
  `jacobiFieldCoeff_ode_system`, `jacobiFieldCoeff_quadratics`, `jacobiFieldCoeff_reduced_ode`,
  `jacobiFieldCoeff_reduced_ode_sqrt`, `not_jacobiFieldCoeff_reduced_ode_sqrt_global`,
  `jacobiVectorField_lieBracket`, `jacobiCasimirOp_apply`, `jacobiFieldCoeff_zero_modulus`.
- `main.tex` lines 200–202 (Remark 1): `remark1_parameter_bounds`,
  `remark1_deformedLieSubalgebra_isSemisimple_iff`.

## Formalization Notes

- In `main.tex` line 191 (Eq. (8)), the square-root ODE
  $\frac{df_2}{du} = \sqrt{1 - \kappa^2 f_2^2}\sqrt{1 - f_2^2}$ holds when $\mathrm{cn}(u; \kappa)
  \ge 0$ (e.g. $|u| \le K(\kappa)$), proved in `jacobiFieldCoeff_reduced_ode_sqrt`; outside that
  region it fails in sign (`not_jacobiFieldCoeff_reduced_ode_sqrt_global`), while the squared ODE
  (`jacobiFieldCoeff_reduced_ode`) holds globally.
- In `main.tex` line 108, $\mathrm{cn}^{-1}(u, \kappa) = \int_x^1 \dots dx$ misprints the lower
  limit $u$ as $x$; `jacobiCn_integral_eq` and `jacobiFieldCoeff_cn_of_integral` formalize the
  exact integral with lower limit $u$.
- In `main.tex` line 109, $\mathrm{dn}^{-1}(u, \kappa)$ is printed with integrand
  $[(1 - x^2)(1 + \kappa^2 x^2)]^{-1/2}$ instead of $[(1 - x^2)(x^2 - (1 - \kappa^2))]^{-1/2}$;
  `not_dn_inv_source_integrand` witnesses failure of the literal integrand, while
  `jacobiDn_integral_eq` and `jacobiFieldCoeff_dn_of_integral` prove the sharp inversion.
- In `main.tex` lines 176 and 183–198, the unrescaled vector fields
  $V_m = f_m(u; \kappa)\frac{d}{du}$ satisfy $[V_1, V_2] = V_3$ and
  $[V_3, V_1] = (1 - \kappa^2) V_2$, whereas Eq. (6) places the $(1 - \gamma^2)$ factor on
  $T^{(\gamma)}_3$ rather than $T^{(\gamma)}_2$; `not_unrescaled_jacobiVectorField_eq4` exhibits
  the discrepancy at $\kappa = 1/2, u = 0$, and `jacobiVectorField_rescaled_lieBracket` proves that
  $\tilde{V}_1 = V_1$, $\tilde{V}_2 = \sqrt{1 - \kappa^2}\,V_2$,
  $\tilde{V}_3 = (\sqrt{1 - \kappa^2})^{-1}\,V_3$ satisfies Eq. (6) identically for all
  $\kappa^2 < 1$.
- In `main.tex` line 197, $f_2(u; 0) = -\cos u$ is a misprint for
  $f_3(u; 0) = -\cos u$; `jacobiFieldCoeff_zero_modulus` records the exact $\kappa = 0$ values
  $(-1, \sin u, -\cos u)$.
-/

namespace Papers.arxiv_2502_02604

public section

open TauCeti.Real

/-- First-order differential operator $(V_f g)(u) = f(u) g'(u)$ acting on functions
$g : \mathbb{R} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vectorFieldOp (f : ℝ → ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u * deriv g u

/-- Additivity of the vector field operator $V_f$ on differentiable functions. -/
theorem vectorFieldOp_add (f : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ} {u : ℝ}
    (h₁ : DifferentiableAt ℝ g₁ u) (h₂ : DifferentiableAt ℝ g₂ u) :
    vectorFieldOp f (g₁ + g₂) u = vectorFieldOp f g₁ u + vectorFieldOp f g₂ u := by
  simp only [vectorFieldOp]
  rw [deriv_add h₁ h₂]
  ring

/-- Homogeneity of the vector field operator $V_f$ on differentiable functions. -/
theorem vectorFieldOp_smul (f : ℝ → ℝ) (c : ℝ) {g : ℝ → ℝ} {u : ℝ}
    (hg : DifferentiableAt ℝ g u) :
    vectorFieldOp f (c • g) u = c * vectorFieldOp f g u := by
  simp only [vectorFieldOp]
  rw [deriv_const_smul c hg]
  ring

/-- Second-order evaluation $(V_{f_1}(V_{f_2} g))(u) = f_1(u) f_2'(u) g'(u) + f_1(u) f_2(u) g''(u)$
for differentiable $f_2$ and $C^2$ test function $g$. -/
theorem vectorFieldOp_comp_apply {f₁ f₂ g : ℝ → ℝ} {u : ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ u) (hg : ContDiff ℝ 2 g) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u =
      f₁ u * deriv f₂ u * deriv g u + f₁ u * f₂ u * deriv (deriv g) u := by
  have hg' : DifferentiableAt ℝ (deriv g) u := hg.differentiable_deriv_two u
  have hfun : vectorFieldOp f₂ g = fun v ↦ f₂ v * deriv g v := rfl
  simp only [vectorFieldOp]
  rw [hfun, deriv_fun_mul hf₂ hg']
  ring

/-- Commutator $[V_{f_1}, V_{f_2}] = V_{f_1} V_{f_2} - V_{f_2} V_{f_1}$ of two vector fields on
$C^2$ functions: $[V_{f_1}, V_{f_2}] g = V_{f_1 f_2' - f_2 f_1'} g$. -/
theorem vectorFieldOp_commutator_apply {f₁ f₂ g : ℝ → ℝ} {u : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ u) (hf₂ : DifferentiableAt ℝ f₂ u) (hg : ContDiff ℝ 2 g) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u - vectorFieldOp f₂ (vectorFieldOp f₁ g) u =
      vectorFieldOp (fun v ↦ f₁ v * deriv f₂ v - f₂ v * deriv f₁ v) g u := by
  rw [vectorFieldOp_comp_apply (f₁ := f₁) hf₂ hg, vectorFieldOp_comp_apply (f₁ := f₂) hf₁ hg]
  simp only [vectorFieldOp]
  ring

/-- Antisymmetry $[V_{f_1}, V_{f_2}] = -[V_{f_2}, V_{f_1}]$ (`main.tex` line 97). -/
theorem vectorFieldOp_commutator_antisymm (f₁ f₂ g : ℝ → ℝ) (u : ℝ) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u - vectorFieldOp f₂ (vectorFieldOp f₁ g) u =
      -(vectorFieldOp f₂ (vectorFieldOp f₁ g) u - vectorFieldOp f₁ (vectorFieldOp f₂ g) u) := by
  ring

private lemma contDiff_two_vectorFieldOp {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 3 g) : ContDiff ℝ 2 (vectorFieldOp f g) := by
  have hderiv : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  exact hf.mul hderiv

private lemma contDiff_one_bracket_coeff {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 1 (fun w ↦ a w * deriv b w - b w * deriv a w) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hda : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2.2
  have hdb : ContDiff ℝ 1 (deriv b) := (contDiff_succ_iff_deriv.mp hb).2.2
  exact (ha1.mul hdb).sub (hb1.mul hda)

private lemma deriv_bracket_coeff {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (u : ℝ) :
    deriv (fun w ↦ a w * deriv b w - b w * deriv a w) u =
      a u * deriv (deriv b) u - b u * deriv (deriv a) u := by
  have ha_d : DifferentiableAt ℝ a u := (ha.differentiable (by norm_num)) u
  have hb_d : DifferentiableAt ℝ b u := (hb.differentiable (by norm_num)) u
  have hda_d : DifferentiableAt ℝ (deriv a) u := ha.differentiable_deriv_two u
  have hdb_d : DifferentiableAt ℝ (deriv b) u := hb.differentiable_deriv_two u
  have h1 : DifferentiableAt ℝ (fun w ↦ a w * deriv b w) u := ha_d.mul hdb_d
  have h2 : DifferentiableAt ℝ (fun w ↦ b w * deriv a w) u := hb_d.mul hda_d
  rw [deriv_fun_sub h1 h2, deriv_fun_mul ha_d hdb_d, deriv_fun_mul hb_d hda_d]
  ring

/-- Jacobi identity $[V_{f_1}, [V_{f_2}, V_{f_3}]] + [V_{f_2}, [V_{f_3}, V_{f_1}]] +
[V_{f_3}, [V_{f_1}, V_{f_2}]] = 0$ on $C^3$ test functions (`main.tex` line 98). -/
theorem vectorFieldOp_jacobi {f₁ f₂ f₃ g : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hf₃ : ContDiff ℝ 2 f₃)
    (hg : ContDiff ℝ 3 g) (u : ℝ) :
    let B (A C : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ → ℝ) (v : ℝ) : ℝ := A (C h) v - C (A h) v
    B (vectorFieldOp f₁) (B (vectorFieldOp f₂) (vectorFieldOp f₃)) g u +
      B (vectorFieldOp f₂) (B (vectorFieldOp f₃) (vectorFieldOp f₁)) g u +
      B (vectorFieldOp f₃) (B (vectorFieldOp f₁) (vectorFieldOp f₂)) g u = 0 := by
  intro B
  have step : ∀ {a b c : ℝ → ℝ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ContDiff ℝ 2 c →
      B (vectorFieldOp a) (B (vectorFieldOp b) (vectorFieldOp c)) g u =
        (a u * (b u * deriv (deriv c) u - c u * deriv (deriv b) u) -
          (b u * deriv c u - c u * deriv b u) * deriv a u) * deriv g u := by
    intro a b c ha hb hc
    have hbc_fun : B (vectorFieldOp b) (vectorFieldOp c) g =
        vectorFieldOp (fun w ↦ b w * deriv c w - c w * deriv b w) g := by
      ext v
      exact vectorFieldOp_commutator_apply
        ((hb.differentiable (by norm_num)) v) ((hc.differentiable (by norm_num)) v)
        (hg.of_le (by norm_num))
    have hB : B (vectorFieldOp a) (B (vectorFieldOp b) (vectorFieldOp c)) g u =
        vectorFieldOp a (vectorFieldOp (fun w ↦ b w * deriv c w - c w * deriv b w) g) u -
          vectorFieldOp (fun w ↦ b w * deriv c w - c w * deriv b w) (vectorFieldOp a g) u := by
      change vectorFieldOp a (B (vectorFieldOp b) (vectorFieldOp c) g) u -
          B (vectorFieldOp b) (vectorFieldOp c) (vectorFieldOp a g) u = _
      rw [hbc_fun]
      congr 1
      exact vectorFieldOp_commutator_apply
        ((hb.differentiable (by norm_num)) u) ((hc.differentiable (by norm_num)) u)
        (contDiff_two_vectorFieldOp ha hg)
    rw [hB, vectorFieldOp_commutator_apply ((ha.differentiable (by norm_num)) u)
      (((contDiff_one_bracket_coeff hb hc).differentiable (by norm_num)) u)
      (hg.of_le (by norm_num))]
    simp only [vectorFieldOp, deriv_bracket_coeff hb hc u]
  rw [step hf₁ hf₂ hf₃, step hf₂ hf₃ hf₁, step hf₃ hf₁ hf₂]
  ring

/-- The three Jacobi elliptic coefficient functions of modulus $\kappa$:
$f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$,
$f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$,
$f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jacobiFieldCoeff (κ : ℝ) (m : Fin 3) (u : ℝ) : ℝ :=
  match m with
  | 0 => -jacobiDn κ u
  | 1 => jacobiSn κ u
  | 2 => -jacobiCn κ u

/-- Derivatives of the Jacobi elliptic coefficient functions for $\kappa^2 < 1$. -/
theorem hasDerivAt_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    HasDerivAt (jacobiFieldCoeff κ m)
      (match m with
        | 0 => κ ^ 2 * jacobiSn κ u * jacobiCn κ u
        | 1 => jacobiCn κ u * jacobiDn κ u
        | 2 => jacobiSn κ u * jacobiDn κ u) u :=
  match m with
  | 0 => by
      have h0 : jacobiFieldCoeff κ 0 = fun x ↦ -jacobiDn κ x := rfl
      rw [h0]
      convert (hasDerivAt_jacobiDn hk u).neg using 1
      ring
  | 1 => hasDerivAt_jacobiSn hk u
  | 2 => by
      have h2 : jacobiFieldCoeff κ 2 = fun x ↦ -jacobiCn κ x := rfl
      rw [h2]
      convert (hasDerivAt_jacobiCn hk u).neg using 1
      ring

/-- Pointwise `deriv` values of `jacobiFieldCoeff κ m` for $\kappa^2 < 1$. -/
theorem deriv_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    deriv (jacobiFieldCoeff κ m) u =
      match m with
      | 0 => κ ^ 2 * jacobiSn κ u * jacobiCn κ u
      | 1 => jacobiCn κ u * jacobiDn κ u
      | 2 => jacobiSn κ u * jacobiDn κ u :=
  (hasDerivAt_jacobiFieldCoeff hk m u).deriv

/-- Differentiability of `jacobiFieldCoeff κ m` for $\kappa^2 < 1$. -/
theorem differentiableAt_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    DifferentiableAt ℝ (jacobiFieldCoeff κ m) u :=
  (hasDerivAt_jacobiFieldCoeff hk m u).differentiableAt

/-- Initial values at $u = 0$: $f_1(0; \kappa) = -1$, $f_2(0; \kappa) = 0$,
$f_3(0; \kappa) = -1$. -/
theorem jacobiFieldCoeff_zero (κ : ℝ) :
    jacobiFieldCoeff κ 0 0 = -1 ∧
    jacobiFieldCoeff κ 1 0 = 0 ∧
    jacobiFieldCoeff κ 2 0 = -1 := by
  simp [jacobiFieldCoeff, jacobiDn_zero, jacobiSn_zero, jacobiCn_zero]

/-- Coupled nonlinear ordinary differential equation system Eq. (7) (`main.tex` line 185) with
$K_1^2 = \kappa^2$, $K_2^2 = -1$, $K_3^2 = 1$:
- $f_1'(u) + \kappa^2 f_2(u) f_3(u) = 0$,
- $-f_2'(u) + f_3(u) f_1(u) = 0$,
- $f_3'(u) + f_1(u) f_2(u) = 0$. -/
theorem jacobiFieldCoeff_ode_system {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    deriv (jacobiFieldCoeff κ 0) u +
        κ ^ 2 * (jacobiFieldCoeff κ 1 u * jacobiFieldCoeff κ 2 u) = 0 ∧
    -deriv (jacobiFieldCoeff κ 1) u +
        jacobiFieldCoeff κ 2 u * jacobiFieldCoeff κ 0 u = 0 ∧
    deriv (jacobiFieldCoeff κ 2) u +
        jacobiFieldCoeff κ 0 u * jacobiFieldCoeff κ 1 u = 0 := by
  rw [deriv_jacobiFieldCoeff hk 0 u, deriv_jacobiFieldCoeff hk 1 u, deriv_jacobiFieldCoeff hk 2 u]
  simp only [jacobiFieldCoeff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Quadratic conservation laws (`main.tex` lines 187–189):
$f_2(u)^2 + f_3(u)^2 = 1$, $f_1(u)^2 + \kappa^2 f_2(u)^2 = 1$, and
$f_1(u)^2 - \kappa^2 f_3(u)^2 = 1 - \kappa^2$. -/
theorem jacobiFieldCoeff_quadratics {κ : ℝ} (hk : κ ^ 2 ≤ 1) (u : ℝ) :
    jacobiFieldCoeff κ 1 u ^ 2 + jacobiFieldCoeff κ 2 u ^ 2 = 1 ∧
    jacobiFieldCoeff κ 0 u ^ 2 + κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2 = 1 ∧
    jacobiFieldCoeff κ 0 u ^ 2 - κ ^ 2 * jacobiFieldCoeff κ 2 u ^ 2 = 1 - κ ^ 2 := by
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk u
  simp only [jacobiFieldCoeff, neg_sq]
  refine ⟨hsc, hds, ?_⟩
  linear_combination hds - κ ^ 2 * hsc

/-- Reduced first-order differential equation Eq. (8) (`main.tex` line 191):
$(f_2'(u))^2 = (1 - \kappa^2 f_2(u)^2)(1 - f_2(u)^2)$. -/
theorem jacobiFieldCoeff_reduced_ode {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    deriv (jacobiFieldCoeff κ 1) u ^ 2 =
      (1 - κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2) * (1 - jacobiFieldCoeff κ 1 u ^ 2) := by
  have h := deriv_jacobiSn_sq hk u
  have h1 : jacobiFieldCoeff κ 1 = jacobiSn κ := rfl
  rw [h1, h]
  ring

/-- Sign-restricted square-root form of Eq. (8) (`main.tex` line 191):
$\frac{df_2}{du}(u) = \sqrt{1 - \kappa^2 f_2(u)^2}\sqrt{1 - f_2(u)^2}$ whenever $\kappa^2 < 1$
and $\mathrm{cn}(u; \kappa) \ge 0$. -/
theorem jacobiFieldCoeff_reduced_ode_sqrt {κ : ℝ} (hk : κ ^ 2 < 1) {u : ℝ}
    (hcn : 0 ≤ jacobiCn κ u) :
    deriv (jacobiFieldCoeff κ 1) u =
      Real.sqrt (1 - κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2) *
        Real.sqrt (1 - jacobiFieldCoeff κ 1 u ^ 2) := by
  rw [deriv_jacobiFieldCoeff hk 1 u]
  simp only [jacobiFieldCoeff]
  have hdn : Real.sqrt (1 - κ ^ 2 * jacobiSn κ u ^ 2) = jacobiDn κ u :=
    (jacobiDn_def κ u).symm
  have hcn_eq : Real.sqrt (1 - jacobiSn κ u ^ 2) = jacobiCn κ u := by
    have h1 : 1 - jacobiSn κ u ^ 2 = jacobiCn κ u ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq κ u]
    rw [h1, Real.sqrt_sq hcn]
  rw [hdn, hcn_eq, mul_comm]

/-- Sign-restricted square-root form of Eq. (8) (`main.tex` line 191) on the principal interval
$|u| \le K(\kappa)$. -/
theorem jacobiFieldCoeff_reduced_ode_sqrt_of_abs_le {κ : ℝ} (hk : κ ^ 2 < 1) {u : ℝ}
    (hu : |u| ≤ legendreK κ) :
    deriv (jacobiFieldCoeff κ 1) u =
      Real.sqrt (1 - κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2) *
        Real.sqrt (1 - jacobiFieldCoeff κ 1 u ^ 2) := by
  have ham : |jacobiAm κ u| ≤ Real.pi / 2 := by
    rw [abs_le]
    have hK := jacobiAm_legendreK hk
    have hnegK : jacobiAm κ (-legendreK κ) = -(Real.pi / 2) := by
      rw [jacobiAm_neg, hK]
    rw [abs_le] at hu
    exact ⟨hnegK ▸ (strictMono_jacobiAm κ).monotone hu.1,
      hK ▸ (strictMono_jacobiAm κ).monotone hu.2⟩
  have hcn : 0 ≤ jacobiCn κ u := by
    rw [jacobiCn_def]
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp ham)
  exact jacobiFieldCoeff_reduced_ode_sqrt hk hcn

/-- Counterexample showing that the square-root form of Eq. (8) (`main.tex` line 191) fails
outside the region $\mathrm{cn}(u; \kappa) \ge 0$: at $u = 2 K(\kappa)$,
$f_2'(2K(\kappa)) = -1 \neq 1$. -/
theorem not_jacobiFieldCoeff_reduced_ode_sqrt_global {κ : ℝ} (hk : κ ^ 2 < 1) :
    deriv (jacobiFieldCoeff κ 1) (2 * legendreK κ) ≠
      Real.sqrt (1 - κ ^ 2 * jacobiFieldCoeff κ 1 (2 * legendreK κ) ^ 2) *
        Real.sqrt (1 - jacobiFieldCoeff κ 1 (2 * legendreK κ) ^ 2) := by
  have hcn : jacobiCn κ (2 * legendreK κ) = -1 := by
    have h := (jacobiCn_antiperiodic hk) 0
    simpa [jacobiCn_zero] using h
  have hsn : jacobiSn κ (2 * legendreK κ) = 0 := by
    have h := (jacobiSn_antiperiodic hk) 0
    simpa [jacobiSn_zero] using h
  have hdn : jacobiDn κ (2 * legendreK κ) = 1 := by
    have h := (jacobiDn_periodic hk) 0
    simpa [jacobiDn_zero] using h
  rw [deriv_jacobiFieldCoeff hk 1 (2 * legendreK κ)]
  simp only [jacobiFieldCoeff, hsn, hcn, hdn]
  norm_num

/-- Elliptic integral inversion (`main.tex` lines 106–110, 196–197): for $\kappa^2 < 1$,
$F(\mathrm{am}(u; \kappa), \kappa) = u$ and
$\mathrm{sn}(u; \kappa) = \sin(\mathrm{am}(u; \kappa))$. -/
theorem legendreF_jacobiAm_eq {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    legendreF (jacobiAm κ u) κ = u ∧
    jacobiFieldCoeff κ 1 u = Real.sin (jacobiAm κ u) :=
  ⟨legendreF_jacobiAm hk u, jacobiSn_def κ u⟩

/-- Algebraic elliptic integral inversion for $f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$
(`main.tex` lines 107, 196–197): for $\kappa^2 < 1$ and $|u| \le K(\kappa)$,
$\int_0^{f_2(u; \kappa)} ((1 - x^2)(1 - \kappa^2 x^2))^{-1/2}\,dx = u$. -/
theorem jacobiFieldCoeff_sn_integral_eq {κ : ℝ} (hk : κ ^ 2 < 1) {u : ℝ}
    (hu : |u| ≤ legendreK κ) :
    ∫ x in (0 : ℝ)..jacobiFieldCoeff κ 1 u,
      ((1 - x ^ 2) * (1 - κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) = u := by
  have ham : |jacobiAm κ u| ≤ Real.pi / 2 := by
    rw [abs_le]
    have hK := jacobiAm_legendreK hk
    have hnegK : jacobiAm κ (-legendreK κ) = -(Real.pi / 2) := by
      rw [jacobiAm_neg, hK]
    rw [abs_le] at hu
    exact ⟨hnegK ▸ (strictMono_jacobiAm κ).monotone hu.1,
      hK ▸ (strictMono_jacobiAm κ).monotone hu.2⟩
  change ∫ x in (0 : ℝ)..jacobiSn κ u,
      ((1 - x ^ 2) * (1 - κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) = u
  rw [jacobiSn_def, ← legendreF_eq_integral_algebraic κ ham, legendreF_jacobiAm hk u]

/-- Inverse relation for $\mathrm{sn}^{-1}$ (`main.tex` lines 107, 196–197): for $\kappa^2 < 1$
and $y \in [-1, 1]$, setting $u = \int_0^y ((1 - x^2)(1 - \kappa^2 x^2))^{-1/2}\,dx$
recovers $f_2(u; \kappa) = \mathrm{sn}(u; \kappa) = y$. -/
theorem jacobiFieldCoeff_sn_of_integral {κ : ℝ} (hk : κ ^ 2 < 1) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    jacobiFieldCoeff κ 1
      (∫ x in (0 : ℝ)..y, ((1 - x ^ 2) * (1 - κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ)) = y := by
  have harc : |Real.arcsin y| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩
  have hsin : Real.sin (Real.arcsin y) = y := Real.sin_arcsin hy.1 hy.2
  have hint :
      ∫ x in (0 : ℝ)..y, ((1 - x ^ 2) * (1 - κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) =
        legendreF (Real.arcsin y) κ := by
    conv_lhs => rw [← hsin]
    exact (legendreF_eq_integral_algebraic κ harc).symm
  change jacobiSn κ _ = y
  rw [hint, jacobiSn_def, jacobiAm_legendreF hk, hsin]

private lemma legendreF_eq_integral_algebraic_cos {κ : ℝ} (hk : κ ^ 2 < 1) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) :
    ∫ x in Real.cos φ..1,
      ((1 - x ^ 2) * (1 - κ ^ 2 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) = legendreF φ κ := by
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · simp [legendreF_zero]
  rw [intervalIntegral.integral_of_le (Real.cos_le_one φ),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : Real.cos '' Set.Ioo 0 φ = Set.Ioo (Real.cos φ) 1 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact ⟨Real.strictAntiOn_cos ⟨h0.le, h1.le.trans hφpi⟩ ⟨hφ0, hφpi⟩ h1,
        Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨h0.le, h1.le.trans hφpi⟩ h0⟩
    · intro ⟨hx1, hx2⟩
      obtain ⟨θ, hθmem, rfl⟩ := intermediate_value_Ioo' hφ0 Real.continuous_cos.continuousOn
        ⟨hx1, Real.cos_zero ▸ hx2⟩
      exact ⟨θ, hθmem, rfl⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hφpi)))]
  rw [legendreF_def, intervalIntegral.integral_of_le hφ0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le hφpi)
  have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h2 : 1 - κ ^ 2 + κ ^ 2 * Real.cos θ ^ 2 = 1 - κ ^ 2 * Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linear_combination κ ^ 2 * this
  have h3 : 0 < 1 - κ ^ 2 * Real.sin θ ^ 2 := by
    nlinarith [sq_nonneg κ, Real.sin_sq_le_one θ]
  rw [smul_eq_mul, abs_neg, abs_of_pos hsin_pos, h1, h2,
    Real.mul_rpow (sq_nonneg _) h3.le]
  have hpow : (Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) = (Real.sin θ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsin_pos.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hpow]
  field_simp [hsin_pos.ne']

/-- Algebraic elliptic integral identity for $\mathrm{cn}$ (`main.tex` line 108, with the
misprinted lower limit $x$ corrected to $u$): for $\kappa^2 < 1$ and $u \in [0, 2K(\kappa)]$,
$\int_{\mathrm{cn}(u; \kappa)}^1 ((1 - x^2)(1 - \kappa^2 + \kappa^2 x^2))^{-1/2}\,dx = u$. -/
theorem jacobiCn_integral_eq {κ : ℝ} (hk : κ ^ 2 < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * legendreK κ) :
    ∫ x in jacobiCn κ u..1,
      ((1 - x ^ 2) * (1 - κ ^ 2 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) = u := by
  have ham0 : 0 ≤ jacobiAm κ u :=
    jacobiAm_zero κ ▸ (strictMono_jacobiAm κ).monotone hu0
  have hampi : jacobiAm κ u ≤ Real.pi := by
    have h2K : jacobiAm κ (2 * legendreK κ) = Real.pi := by
      have h := jacobiAm_add_two_mul_legendreK hk 0
      simpa [jacobiAm_zero] using h
    exact h2K ▸ (strictMono_jacobiAm κ).monotone hu2
  rw [jacobiCn_def, legendreF_eq_integral_algebraic_cos hk ham0 hampi, legendreF_jacobiAm hk u]

/-- Inverse relation for $\mathrm{cn}^{-1}$ (`main.tex` line 108): for $\kappa^2 < 1$ and
$y \in [-1, 1]$, setting $u = \int_y^1 ((1 - x^2)(1 - \kappa^2 + \kappa^2 x^2))^{-1/2}\,dx$
recovers $f_3(u; \kappa) = -\mathrm{cn}(u; \kappa) = -y$. -/
theorem jacobiFieldCoeff_cn_of_integral {κ : ℝ} (hk : κ ^ 2 < 1) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    jacobiFieldCoeff κ 2
      (∫ x in y..1, ((1 - x ^ 2) * (1 - κ ^ 2 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ)) = -y := by
  have harc0 : 0 ≤ Real.arccos y := Real.arccos_nonneg y
  have harcpi : Real.arccos y ≤ Real.pi := Real.arccos_le_pi y
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy.1 hy.2
  have hint :
      ∫ x in y..1, ((1 - x ^ 2) * (1 - κ ^ 2 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) =
        legendreF (Real.arccos y) κ := by
    conv_lhs => rw [← hcos]
    exact legendreF_eq_integral_algebraic_cos hk harc0 harcpi
  change -jacobiCn κ _ = -y
  rw [hint, jacobiCn_def, jacobiAm_legendreF hk, hcos]

private lemma legendreF_eq_integral_algebraic_dn {κ : ℝ} (hk0 : 0 < κ ^ 2) (hk1 : κ ^ 2 < 1)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi / 2) :
    ∫ x in Real.sqrt (1 - κ ^ 2 * Real.sin φ ^ 2)..1,
      ((1 - x ^ 2) * (x ^ 2 - (1 - κ ^ 2))) ^ (-1 / 2 : ℝ) = legendreF φ κ := by
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · simp [legendreF_zero]
  let ψ : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2)
  have hψ_pos : ∀ θ, 0 < 1 - κ ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    nlinarith [sq_nonneg κ, Real.sin_sq_le_one θ]
  have hψ_deriv : ∀ θ, HasDerivAt ψ
      (-κ ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2)) θ := by
    intro θ
    have hinner : HasDerivAt (fun t ↦ 1 - κ ^ 2 * Real.sin t ^ 2)
        (-2 * κ ^ 2 * Real.sin θ * Real.cos θ) θ := by
      have hs := (Real.hasDerivAt_sin θ).pow 2
      convert (hasDerivAt_const θ 1).sub (hs.const_mul (κ ^ 2)) using 1
      ring
    convert hinner.sqrt (hψ_pos θ).ne' using 1
    ring
  have hψ_anti : StrictAntiOn ψ (Set.Icc 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    dsimp [ψ]
    rw [Real.sqrt_lt_sqrt_iff (hψ_pos b).le]
    have hsin_lt : Real.sin a < Real.sin b :=
      Real.strictMonoOn_sin
        ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ha.1, ha.2⟩
        ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hb.1, hb.2⟩ hab
    have hsin_nn : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans (by linarith [Real.pi_pos]))
    have hsq_lt : Real.sin a ^ 2 < Real.sin b ^ 2 := by nlinarith
    nlinarith
  have hψ_le_one : ψ φ ≤ 1 := by
    dsimp [ψ]
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg κ, sq_nonneg (Real.sin φ)]
  rw [intervalIntegral.integral_of_le hψ_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : ψ '' Set.Ioo 0 φ = Set.Ioo (ψ φ) 1 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hsub1 : θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨h0.le, h1.le.trans hφpi⟩
      have hsub2 : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hφ0, hφpi⟩
      have h0mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, Real.pi_div_two_pos.le⟩
      have hψ0 : ψ 0 = 1 := by simp [ψ]
      exact ⟨hψ_anti hsub1 hsub2 h1, hψ0 ▸ hψ_anti h0mem hsub1 h0⟩
    · intro ⟨hx1, hx2⟩
      have hcont : ContinuousOn ψ (Set.Icc 0 φ) := Continuous.continuousOn (by fun_prop)
      have hψ0 : ψ 0 = 1 := by simp [ψ]
      obtain ⟨θ, hθmem, rfl⟩ := intermediate_value_Ioo' hφ0 hcont ⟨hx1, hψ0 ▸ hx2⟩
      exact ⟨θ, hθmem, rfl⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (hψ_deriv θ).hasDerivWithinAt)
    (hψ_anti.injOn.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hφpi)))]
  rw [legendreF_def, intervalIntegral.integral_of_le hφ0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hθpi : θ < Real.pi / 2 := hθ.2.trans_le hφpi
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθpi⟩
  have hsqrt_pos : 0 < Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2) :=
    Real.sqrt_pos.mpr (hψ_pos θ)
  have h1 : 1 - ψ θ ^ 2 = κ ^ 2 * Real.sin θ ^ 2 := by
    dsimp [ψ]
    rw [Real.sq_sqrt (hψ_pos θ).le]
    ring
  have h2 : ψ θ ^ 2 - (1 - κ ^ 2) = κ ^ 2 * Real.cos θ ^ 2 := by
    dsimp [ψ]
    rw [Real.sq_sqrt (hψ_pos θ).le]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination -κ ^ 2 * this
  have hderiv_abs :
      |-κ ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2)| =
        κ ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2) := by
    rw [abs_div, abs_of_pos hsqrt_pos, abs_mul, abs_mul, abs_neg, abs_of_pos hk0,
      abs_of_pos hsin_pos, abs_of_pos hcos_pos]
  rw [smul_eq_mul, hderiv_abs, h1, h2]
  have hsq_eq : (κ ^ 2 * Real.sin θ ^ 2) * (κ ^ 2 * Real.cos θ ^ 2) =
      (κ ^ 2 * Real.sin θ * Real.cos θ) ^ 2 := by ring
  have hden_pos : 0 < κ ^ 2 * Real.sin θ * Real.cos θ := by positivity
  have hpow : ((κ ^ 2 * Real.sin θ * Real.cos θ) ^ 2) ^ (-1 / 2 : ℝ) =
      (κ ^ 2 * Real.sin θ * Real.cos θ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le,
      show (↑(2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hsqrt_inv : (1 - κ ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (1 - κ ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (hψ_pos θ).le,
      show (1 / 2 : ℝ) * (-1 : ℝ) = -1 / 2 by norm_num]
  rw [hsq_eq, hpow, hsqrt_inv]
  have hk_ne : κ ≠ 0 := by rintro rfl; norm_num at hk0
  field_simp [hden_pos.ne', hsqrt_pos.ne', hk_ne, hsin_pos.ne', hcos_pos.ne']

/-- Algebraic elliptic integral identity for $\mathrm{dn}$ (`main.tex` line 109, with the
misprinted integrand factor $(1 + \kappa^2 x^2)$ corrected to $(x^2 - (1 - \kappa^2))$):
for $0 < \kappa^2 < 1$ and $u \in [0, K(\kappa)]$,
$\int_{\mathrm{dn}(u; \kappa)}^1 ((1 - x^2)(x^2 - (1 - \kappa^2)))^{-1/2}\,dx = u$. -/
theorem jacobiDn_integral_eq {κ : ℝ} (hk0 : 0 < κ ^ 2) (hk1 : κ ^ 2 < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (huK : u ≤ legendreK κ) :
    ∫ x in jacobiDn κ u..1,
      ((1 - x ^ 2) * (x ^ 2 - (1 - κ ^ 2))) ^ (-1 / 2 : ℝ) = u := by
  have ham0 : 0 ≤ jacobiAm κ u :=
    jacobiAm_zero κ ▸ (strictMono_jacobiAm κ).monotone hu0
  have hampi : jacobiAm κ u ≤ Real.pi / 2 :=
    jacobiAm_legendreK hk1 ▸ (strictMono_jacobiAm κ).monotone huK
  rw [jacobiDn_def, jacobiSn_def, legendreF_eq_integral_algebraic_dn hk0 hk1 ham0 hampi,
    legendreF_jacobiAm hk1 u]

/-- Inverse relation for $\mathrm{dn}^{-1}$ (`main.tex` line 109, corrected integrand): for
$0 < \kappa^2 < 1$ and $y \in [\sqrt{1 - \kappa^2}, 1]$, setting
$u = \int_y^1 ((1 - x^2)(x^2 - (1 - \kappa^2)))^{-1/2}\,dx$ recovers
$f_1(u; \kappa) = -\mathrm{dn}(u; \kappa) = -y$. -/
theorem jacobiFieldCoeff_dn_of_integral {κ : ℝ} (hk0 : 0 < κ ^ 2) (hk1 : κ ^ 2 < 1) {y : ℝ}
    (hy : y ∈ Set.Icc (Real.sqrt (1 - κ ^ 2)) 1) :
    jacobiFieldCoeff κ 0
      (∫ x in y..1, ((1 - x ^ 2) * (x ^ 2 - (1 - κ ^ 2))) ^ (-1 / 2 : ℝ)) = -y := by
  have harg_nn : 0 ≤ (1 - y ^ 2) / κ ^ 2 := by
    apply div_nonneg _ hk0.le
    have hy_nn : 0 ≤ y := (Real.sqrt_nonneg (1 - κ ^ 2)).trans hy.1
    nlinarith [hy.2]
  have harg_le : (1 - y ^ 2) / κ ^ 2 ≤ 1 := by
    rw [div_le_one hk0]
    have hnn_sqrt : 0 ≤ Real.sqrt (1 - κ ^ 2) := Real.sqrt_nonneg _
    have hsq : 1 - κ ^ 2 ≤ y ^ 2 := by
      have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - κ ^ 2)
      nlinarith [hy.1, hnn_sqrt]
    linarith
  let s : ℝ := Real.sqrt ((1 - y ^ 2) / κ ^ 2)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr harg_le⟩
  let φ : ℝ := Real.arcsin s
  have hφ0 : 0 ≤ φ := Real.arcsin_nonneg.mpr hs_mem.1
  have hφpi : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
  have hsin : Real.sin φ = s := Real.sin_arcsin (by linarith [hs_mem.1]) hs_mem.2
  have hsqrt_eq : Real.sqrt (1 - κ ^ 2 * Real.sin φ ^ 2) = y := by
    rw [hsin]
    have hssq : s ^ 2 = (1 - y ^ 2) / κ ^ 2 := Real.sq_sqrt harg_nn
    have hy_nn : 0 ≤ y := (Real.sqrt_nonneg (1 - κ ^ 2)).trans hy.1
    rw [hssq, mul_div_cancel₀ _ hk0.ne']
    have hsub : 1 - (1 - y ^ 2) = y ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hy_nn]
  have hint :
      ∫ x in y..1, ((1 - x ^ 2) * (x ^ 2 - (1 - κ ^ 2))) ^ (-1 / 2 : ℝ) =
        legendreF φ κ := by
    conv_lhs => rw [← hsqrt_eq]
    exact legendreF_eq_integral_algebraic_dn hk0 hk1 hφ0 hφpi
  change -jacobiDn κ _ = -y
  rw [hint, jacobiDn_def, jacobiSn_def, jacobiAm_legendreF hk1, hsqrt_eq]

/-- Counterexample showing that the literal integrand
$((1 - x^2)(1 + \kappa^2 x^2))^{-1/2}$ in `main.tex` line 109 does not invert
$\mathrm{dn}(u; \kappa)$: for $\kappa = 1/2$ and $u = K(1/2)$, the integral is strictly
less than $u$. -/
theorem not_dn_inv_source_integrand :
    let κ : ℝ := 1 / 2
    let u : ℝ := legendreK κ
    ∫ x in jacobiDn κ u..1, ((1 - x ^ 2) * (1 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) ≠ u := by
  intro κ u heq
  have hk : κ ^ 2 < 1 := by norm_num [κ]
  have hdn : jacobiDn κ u = Real.sqrt 3 / 2 := by
    rw [jacobiDn_legendreK hk]
    have h1 : (1 - κ ^ 2 : ℝ) = 3 / 4 := by norm_num [κ]
    rw [h1, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdn_le : jacobiDn κ u ≤ 1 := by
    rw [hdn]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hcos : Real.cos (Real.pi / 6) = jacobiDn κ u := by
    rw [Real.cos_pi_div_six, hdn]
  have hdom_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (1 - x ^ 2) ^ (-1 / 2 : ℝ)) (Set.Ioo (jacobiDn κ u) 1) := by
    have h0 := integrableOn_legendreF_algebraic_integrand (k := 0) (by norm_num)
    have hsub : Set.Ioo (jacobiDn κ u) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro x hx
      refine ⟨?_, hx.2.le⟩
      have hnn : 0 ≤ jacobiDn κ u := jacobiDn_nonneg κ u
      linarith [hx.1]
    simpa using h0.mono_set hsub
  have hg_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ((1 - x ^ 2) * (1 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ))
      (Set.Ioo (jacobiDn κ u) 1) := by
    refine hdom_int.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable (by fun_prop)
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < 1 - x ^ 2 := by
        have hnn : 0 ≤ jacobiDn κ u := jacobiDn_nonneg κ u
        nlinarith [hx.1, hx.2]
      have hfac_ge : 1 ≤ 1 + κ ^ 2 * x ^ 2 := le_add_of_nonneg_right (by positivity)
      have hg_nn : 0 ≤ ((1 - x ^ 2) * (1 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) := by positivity
      rw [Real.norm_of_nonneg hg_nn]
      exact Real.rpow_le_rpow_of_nonpos hx_pos (le_mul_of_one_le_right hx_pos.le hfac_ge)
        (by norm_num)
  have hmono :
      ∫ x in jacobiDn κ u..1, ((1 - x ^ 2) * (1 + κ ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) ≤
        ∫ x in jacobiDn κ u..1, (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le hdn_le, intervalIntegral.integral_of_le hdn_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on hg_int hdom_int measurableSet_Ioo fun x hx ↦ ?_
    have hx_pos : 0 < 1 - x ^ 2 := by
      have hnn : 0 ≤ jacobiDn κ u := jacobiDn_nonneg κ u
      nlinarith [hx.1, hx.2]
    have hfac_ge : 1 ≤ 1 + κ ^ 2 * x ^ 2 := le_add_of_nonneg_right (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hx_pos (le_mul_of_one_le_right hx_pos.le hfac_ge)
      (by norm_num)
  have hbound : ∫ x in jacobiDn κ u..1, (1 - x ^ 2) ^ (-1 / 2 : ℝ) = Real.pi / 6 := by
    have hcn0 := legendreF_eq_integral_algebraic_cos (κ := 0) (by norm_num)
      (by positivity : 0 ≤ Real.pi / 6) (by linarith [Real.pi_pos])
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      add_zero, mul_one, legendreF_zero_modulus] at hcn0
    rw [← hcos]
    exact hcn0
  have hu_ge : Real.pi / 2 ≤ u := by
    dsimp [u]
    rw [legendreK_def]
    exact self_le_legendreF hk Real.pi_div_two_pos.le
  linarith [Real.pi_pos]

/-- The vector fields $V_m = f_m(u; \kappa) \frac{d}{du}$ ($m = 1, 2, 3$) satisfy the commutation
relations $[V_1, V_2] = V_3$, $[V_2, V_3] = -V_1$, and $[V_3, V_1] = (1 - \kappa^2) V_2$ on any
$C^2$ function $g : \mathbb{R} \to \mathbb{R}$. -/
theorem jacobiVectorField_lieBracket {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : ℝ) :
    let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
    V 0 (V 1 g) u - V 1 (V 0 g) u = V 2 g u ∧
    V 1 (V 2 g) u - V 2 (V 1 g) u = -V 0 g u ∧
    V 2 (V 0 g) u - V 0 (V 2 g) u = (1 - κ ^ 2) * V 1 g u := by
  intro V
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hf0 : DifferentiableAt ℝ (jacobiFieldCoeff κ 0) u :=
    differentiableAt_jacobiFieldCoeff hk 0 u
  have hf1 : DifferentiableAt ℝ (jacobiFieldCoeff κ 1) u :=
    differentiableAt_jacobiFieldCoeff hk 1 u
  have hf2 : DifferentiableAt ℝ (jacobiFieldCoeff κ 2) u :=
    differentiableAt_jacobiFieldCoeff hk 2 u
  refine ⟨?_, ?_, ?_⟩
  · rw [vectorFieldOp_commutator_apply hf0 hf1 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (-jacobiDn κ u * (jacobiCn κ u * jacobiDn κ u) -
          jacobiSn κ u * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u)) * deriv g u
        = -jacobiCn κ u * (jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2) * deriv g u := by ring
      _ = -jacobiCn κ u * deriv g u := by rw [hds]; ring
  · rw [vectorFieldOp_commutator_apply hf1 hf2 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (jacobiSn κ u * (jacobiSn κ u * jacobiDn κ u) -
          -jacobiCn κ u * (jacobiCn κ u * jacobiDn κ u)) * deriv g u
        = jacobiDn κ u * (jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2) * deriv g u := by ring
      _ = -(-jacobiDn κ u * deriv g u) := by rw [hsc]; ring
  · rw [vectorFieldOp_commutator_apply hf2 hf0 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (-jacobiCn κ u * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
          -jacobiDn κ u * (jacobiSn κ u * jacobiDn κ u)) * deriv g u
        = jacobiSn κ u * ((jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2) -
            κ ^ 2 * (jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2)) * deriv g u := by ring
      _ = (1 - κ ^ 2) * (jacobiSn κ u * deriv g u) := by rw [hds, hsc]; ring

/-- Counterexample showing that the unrescaled vector fields $V_1, V_2, V_3$ do not satisfy
$[V_1, V_2] = (1 - \kappa^2) V_3$ when $\kappa = 1/2$: at $u = 0$ and $g = \mathrm{id}$,
$[V_1, V_2]\mathrm{id}(0) = -1$ whereas $(1 - \kappa^2) V_3\mathrm{id}(0) = -3/4$. -/
theorem not_unrescaled_jacobiVectorField_eq4 :
    let κ : ℝ := 1 / 2
    let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
    V 0 (V 1 id) 0 - V 1 (V 0 id) 0 ≠ (1 - κ ^ 2) * V 2 id 0 := by
  intro κ V
  have hk : κ ^ 2 < 1 := by norm_num [κ]
  obtain ⟨h01, _, _⟩ := jacobiVectorField_lieBracket hk contDiff_id 0
  rw [h01]
  simp only [V, vectorFieldOp, jacobiFieldCoeff, jacobiCn_zero, κ]
  norm_num

/-- Sharp rescaled differential realization of Eq. (6) (`main.tex` line 176): for $\kappa^2 < 1$,
setting $\tilde{V}_1 = V_1$, $\tilde{V}_2 = \sqrt{1 - \kappa^2}\,V_2$, and
$\tilde{V}_3 = (\sqrt{1 - \kappa^2})^{-1}\,V_3$ yields
$[\tilde{V}_1, \tilde{V}_2] = (1 - \kappa^2)\tilde{V}_3$,
$[\tilde{V}_2, \tilde{V}_3] = -\tilde{V}_1$, and
$[\tilde{V}_3, \tilde{V}_1] = \tilde{V}_2$. -/
theorem jacobiVectorField_rescaled_lieBracket {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (u : ℝ) :
    let V : Fin 3 → (ℝ → ℝ) → (ℝ → ℝ) := fun m ↦
      match m with
      | 0 => vectorFieldOp (jacobiFieldCoeff κ 0)
      | 1 => fun h ↦ Real.sqrt (1 - κ ^ 2) • vectorFieldOp (jacobiFieldCoeff κ 1) h
      | 2 => fun h ↦ (Real.sqrt (1 - κ ^ 2))⁻¹ • vectorFieldOp (jacobiFieldCoeff κ 2) h
    V 0 (V 1 g) u - V 1 (V 0 g) u = (1 - κ ^ 2) * V 2 g u ∧
    V 1 (V 2 g) u - V 2 (V 1 g) u = -V 0 g u ∧
    V 2 (V 0 g) u - V 0 (V 2 g) u = V 1 g u := by
  intro V
  have hpos : 0 < 1 - κ ^ 2 := by linarith
  have hne : Real.sqrt (1 - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2) = 1 - κ ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hcancel : (Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2) = Real.sqrt (1 - κ ^ 2) := by
    calc
      (Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2)
        = (Real.sqrt (1 - κ ^ 2))⁻¹ * (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) := by
            rw [hsq]
      _ = Real.sqrt (1 - κ ^ 2) := inv_mul_cancel_left₀ hne _
  obtain ⟨h01, h12, h20⟩ := jacobiVectorField_lieBracket hk hg u
  have hd0 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 0) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 0 u).mul (hg.differentiable_deriv_two u))
  have hd1 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 1) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 1 u).mul (hg.differentiable_deriv_two u))
  have hd2 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 2) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 2 u).mul (hg.differentiable_deriv_two u))
  refine ⟨?_, ?_, ?_⟩
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd1]
    calc
      Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u -
        Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u
        = Real.sqrt (1 - κ ^ 2) *
            (vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u) := by
          ring
      _ = Real.sqrt (1 - κ ^ 2) * vectorFieldOp (jacobiFieldCoeff κ 2) g u := by rw [h01]
      _ = (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) *
            ((Real.sqrt (1 - κ ^ 2))⁻¹ * vectorFieldOp (jacobiFieldCoeff κ 2) g u) := by
          rw [mul_assoc, mul_inv_cancel_left₀ hne]
      _ = (1 - κ ^ 2) *
            ((Real.sqrt (1 - κ ^ 2))⁻¹ * vectorFieldOp (jacobiFieldCoeff κ 2) g u) := by
          rw [hsq]
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd2, vectorFieldOp_smul _ _ hd1]
    calc
      Real.sqrt (1 - κ ^ 2) * ((Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u) -
        (Real.sqrt (1 - κ ^ 2))⁻¹ * (Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u)
        = (Real.sqrt (1 - κ ^ 2) * (Real.sqrt (1 - κ ^ 2))⁻¹) *
            (vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u) := by
          ring
      _ = -vectorFieldOp (jacobiFieldCoeff κ 0) g u := by
          rw [mul_inv_cancel₀ hne, one_mul, h12]
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd2]
    calc
      (Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u -
        (Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u
        = (Real.sqrt (1 - κ ^ 2))⁻¹ *
            (vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u) := by
          ring
      _ = ((Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2)) *
            vectorFieldOp (jacobiFieldCoeff κ 1) g u := by rw [h20]; ring
      _ = Real.sqrt (1 - κ ^ 2) * vectorFieldOp (jacobiFieldCoeff κ 1) g u := by
          rw [hcancel]

/-- Second-order differential Casimir operator (`main.tex` line 198):
$\mathcal{C}_T = V_1^2 - V_2^2 - (1 - \kappa^2) V_3^2$. -/
@[nolint defsWithUnderscore]
noncomputable def jacobiCasimirOp (κ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
  V 0 (V 0 g) u - V 1 (V 1 g) u - (1 - κ ^ 2) * V 2 (V 2 g) u

/-- Explicit second-order ODE formula for the Casimir operator (`main.tex` line 198):
$\mathcal{C}_T g(u) = \kappa^2 \left((\mathrm{cn}^2(u; \kappa) - \mathrm{sn}^2(u; \kappa)) g''(u) -
2\,\mathrm{sn}(u; \kappa)\,\mathrm{cn}(u; \kappa)\,\mathrm{dn}(u; \kappa)\,g'(u)\right)$. -/
theorem jacobiCasimirOp_apply {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : ℝ) :
    jacobiCasimirOp κ g u =
      κ ^ 2 * ((jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * deriv (deriv g) u -
        2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u * deriv g u) := by
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hf0 : DifferentiableAt ℝ (jacobiFieldCoeff κ 0) u :=
    differentiableAt_jacobiFieldCoeff hk 0 u
  have hf1 : DifferentiableAt ℝ (jacobiFieldCoeff κ 1) u :=
    differentiableAt_jacobiFieldCoeff hk 1 u
  have hf2 : DifferentiableAt ℝ (jacobiFieldCoeff κ 2) u :=
    differentiableAt_jacobiFieldCoeff hk 2 u
  simp only [jacobiCasimirOp]
  rw [vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 0) hf0 hg,
    vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 1) hf1 hg,
    vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 2) hf2 hg]
  simp only [deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
  have hcoeff2 :
      (-jacobiDn κ u) * (-jacobiDn κ u) - jacobiSn κ u * jacobiSn κ u -
          (1 - κ ^ 2) * ((-jacobiCn κ u) * (-jacobiCn κ u)) =
        κ ^ 2 * (jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) := by
    linear_combination hds - hsc
  have hcoeff1 :
      (-jacobiDn κ u) * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
          jacobiSn κ u * (jacobiCn κ u * jacobiDn κ u) -
          (1 - κ ^ 2) * ((-jacobiCn κ u) * (jacobiSn κ u * jacobiDn κ u)) =
        κ ^ 2 * (-2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u) := by
    ring
  calc
    _ = ((-jacobiDn κ u) * (-jacobiDn κ u) - jacobiSn κ u * jacobiSn κ u -
            (1 - κ ^ 2) * ((-jacobiCn κ u) * (-jacobiCn κ u))) * deriv (deriv g) u +
          ((-jacobiDn κ u) * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
            jacobiSn κ u * (jacobiCn κ u * jacobiDn κ u) -
            (1 - κ ^ 2) * ((-jacobiCn κ u) * (jacobiSn κ u * jacobiDn κ u))) * deriv g u := by
      ring
    _ = κ ^ 2 * ((jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * deriv (deriv g) u -
          2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u * deriv g u) := by
      rw [hcoeff2, hcoeff1]
      ring

/-- Trigonometric degeneration at $\kappa = 0$ (`main.tex` line 197):
$f_1(u; 0) = -1$, $f_2(u; 0) = \sin u$, and $f_3(u; 0) = -\cos u$. -/
theorem jacobiFieldCoeff_zero_modulus (u : ℝ) :
    jacobiFieldCoeff 0 0 u = -1 ∧
    jacobiFieldCoeff 0 1 u = Real.sin u ∧
    jacobiFieldCoeff 0 2 u = -Real.cos u := by
  simp [jacobiFieldCoeff, jacobiDn_zero_modulus, jacobiSn_zero_modulus, jacobiCn_zero_modulus]

/-- At $\kappa = 0$, the differential Casimir $\mathcal{C}_T$ vanishes identically. -/
theorem jacobiCasimirOp_zero_modulus {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (u : ℝ) :
    jacobiCasimirOp 0 g u = 0 := by
  have hk : (0 : ℝ) ^ 2 < 1 := by norm_num
  rw [jacobiCasimirOp_apply hk hg u]
  ring

/-- Remark 1 (`main.tex` lines 200–202): for $\gamma = \sin\vartheta$, we have
$0 \le |\gamma| \le 1$, and the degenerate boundary $|\gamma| = 1$ coincides with
$\cos\vartheta = 0$ (where the frame factor $\omega = \cos\vartheta$ vanishes). -/
theorem remark1_parameter_bounds (θ : ℝ) :
    0 ≤ |Real.sin θ| ∧ |Real.sin θ| ≤ 1 ∧ (|Real.sin θ| = 1 ↔ Real.cos θ = 0) := by
  refine ⟨abs_nonneg _, Real.abs_sin_le_one θ, ?_⟩
  have habs : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs _
  have h1 : |Real.sin θ| = 1 ↔ Real.sin θ ^ 2 = 1 := by
    constructor
    · intro h
      rw [← habs, h]
      norm_num
    · intro h
      have h2 : |Real.sin θ| ^ 2 = 1 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · exact h3
      · linarith [abs_nonneg (Real.sin θ)]
  rw [h1]
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · intro h
    have hcos2 : Real.cos θ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hcos2
  · intro h
    rw [h] at hsc
    linarith

/-- Remark 1 (`main.tex` lines 200–202): for $\gamma = \sin\vartheta$, the deformed matrix Lie
algebra `deformedLieSubalgebra (Real.sin θ : ℂ)` is semi-simple if and only if
$|\sin\vartheta| \neq 1$ (equivalently $\cos\vartheta \neq 0$). -/
theorem remark1_deformedLieSubalgebra_isSemisimple_iff (θ : ℝ) :
    LieAlgebra.IsSemisimple ℂ (deformedLieSubalgebra (Real.sin θ : ℂ)) ↔ Real.cos θ ≠ 0 := by
  rw [deformedLieSubalgebra_isSemisimple_iff]
  have hsq : ((Real.sin θ : ℂ) ^ 2 ≠ 1) ↔ Real.sin θ ^ 2 ≠ 1 := by
    constructor <;> intro h h0
    · apply h; exact_mod_cast h0
    · apply h; exact_mod_cast h0
  rw [hsq]
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · intro hsin hcos
    apply hsin
    rw [hcos] at hsc
    linarith
  · intro hcos hsin
    apply hcos
    have : Real.cos θ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp this

end

end Papers.arxiv_2502_02604
