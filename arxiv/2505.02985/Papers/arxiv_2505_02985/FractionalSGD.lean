module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Caputo Fractional Derivative, 2SED Exponent Adaptation, and the 2SEDFOSGD Algorithm

Formalization of Section III (Algorithm 1) and the fractional step-size and Gamma-function bounds of
Section IV-A from `arXiv:2505.02985v1`, proved under standard Lean axioms:

1. **Caputo Fractional Derivative** (Definition 5, Eq. (7)): formalized
   directly on Mathlib integrals (`MeasureTheory.setIntegral`, `Real.Gamma`, and `iteratedDeriv`)
   via `Papers.arxiv_2505_02985.caputoDerivOrder` and `Papers.arxiv_2505_02985.caputoDeriv`,
   proving exact interval-integral representations (`caputoDerivOrder_eq_intervalIntegral`,
   `caputoDeriv_eq_intervalIntegral`), vanishing on constant functions
   (`caputoDerivOrder_const_eq_zero`, `caputoDeriv_const_eq_zero`), and explicit evaluation on
   affine functions yielding $\frac{a}{\Gamma(2 - \alpha)} t^{1 - \alpha}$ (`caputoDeriv_affine`).
2. **Fractional Gradient Updates and 2SED Exponent Adaptation** (Section III-A,
   Eqs. (8)–(9); Section III-B, Eq. (10);
   Algorithm 1, Eqs. (11)–(12)): `fracGdUpdate`, `taylorFracGdUpdate`,
   layerwise adaptive fractional exponent `adaptiveFracOrder`, normalized ratio bounds in $[0, 1]$,
   exponent containment in $[\alpha_0 - \beta, \alpha_0] \subseteq (0, 1]$, antitonicity in the
   2SED curvature measure, effective step size `effectiveStepSize`, and the 2SEDFOSGD layerwise
   and multi-layer update operators.
3. **Gamma Function and Fractional Term Bounds** (Section IV-A, Eq. (14), lines 515–541):
   sharp Gamma bounds $\frac{1}{2} \le \frac{1}{1 + \alpha} \le \Gamma(2 - \alpha) \le 1$ on
   $\alpha \in [0, 1]$ (with counterexample `not_one_le_gamma_two_sub_half` at $\alpha = 1 / 2$
   to the unadjusted lower bound $1 \le \Gamma(2 - \alpha)$), sharp fractional-power bounds
   `cDelta` and `CDelta` valid for all $\delta > 0$ (reducing to $\delta^{1 - \alpha_{\max}}$ and
   $(\delta + R_\Delta)^{1 - \alpha_{\min}}$ when $\delta \ge 1$, with counterexamples for
   $0 < \delta < 1$ and $0 < \delta + R_\Delta < 1$), and the effective step-size sandwich
   $\eta_t^j \in [\mu_t c_\Delta / C_\Gamma, \mu_t C_\Delta / c_\Gamma]$.

## Main declarations

- `Papers.arxiv_2505_02985.caputoDerivOrder`,
  `Papers.arxiv_2505_02985.caputoDeriv`,
  `Papers.arxiv_2505_02985.caputoDerivOrder_eq_intervalIntegral`,
  `Papers.arxiv_2505_02985.caputoDeriv_eq_intervalIntegral`,
  `Papers.arxiv_2505_02985.caputoDerivOrder_const_eq_zero`,
  `Papers.arxiv_2505_02985.caputoDeriv_const_eq_zero`,
  `Papers.arxiv_2505_02985.caputoDeriv_affine`.
- `Papers.arxiv_2505_02985.fracGdUpdate`, `Papers.arxiv_2505_02985.taylorFracGdUpdate`,
  `Papers.arxiv_2505_02985.adaptiveFracOrder`,
  `Papers.arxiv_2505_02985.adaptiveFracOrder_mem_Icc`,
  `Papers.arxiv_2505_02985.adaptiveFracOrder_mem_Ioc`,
  `Papers.arxiv_2505_02985.adaptiveFracOrder_antitone`.
- `Papers.arxiv_2505_02985.effectiveStepSize`,
  `Papers.arxiv_2505_02985.twoSedFosgdInitStep`,
  `Papers.arxiv_2505_02985.twoSedFosgdLayerStep`,
  `Papers.arxiv_2505_02985.twoSedFosgdMultiLayerStep`.
- `Papers.arxiv_2505_02985.cGamma`, `Papers.arxiv_2505_02985.CGamma`,
  `Papers.arxiv_2505_02985.gamma_two_sub_le_one`,
  `Papers.arxiv_2505_02985.inv_one_add_le_gamma_two_sub`,
  `Papers.arxiv_2505_02985.cGamma_le_gamma_two_sub`,
  `Papers.arxiv_2505_02985.not_one_le_gamma_two_sub_half`.
- `Papers.arxiv_2505_02985.cDelta`, `Papers.arxiv_2505_02985.CDelta`,
  `Papers.arxiv_2505_02985.cDelta_eq_of_one_le`,
  `Papers.arxiv_2505_02985.CDelta_eq_of_one_le`,
  `Papers.arxiv_2505_02985.cDelta_le_rpow_step_add_delta`,
  `Papers.arxiv_2505_02985.rpow_step_add_delta_le_CDelta`,
  `Papers.arxiv_2505_02985.not_delta_rpow_one_sub_max_le_of_lt_one`,
  `Papers.arxiv_2505_02985.not_rpow_step_add_delta_le_of_lt_one`,
  `Papers.arxiv_2505_02985.effectiveStepSize_mem_Icc`.

## Source correspondence

- `nonconvex-cdc25.tex`:
  - Definition 5, Eq. (7): `caputoDerivOrder`, `caputoDeriv`,
    `caputoDerivOrder_eq_intervalIntegral`, `caputoDeriv_eq_intervalIntegral`,
    `caputoDerivOrder_const_eq_zero`, `caputoDeriv_const_eq_zero`, `caputoDeriv_affine`.
  - Section III-A, Eqs. (8)–(9):
    `fracGdUpdate`, `taylorFracGdUpdate`.
  - Section III-B, Eq. (10): `adaptiveFracOrder`,
    `adaptiveFracOrder_mem_Icc`, `adaptiveFracOrder_mem_Ioc`, `adaptiveFracOrder_antitone`.
  - Algorithm 1, Eqs. (11)–(12): `effectiveStepSize`,
    `twoSedFosgdInitStep`, `twoSedFosgdLayerStep`, `twoSedFosgdMultiLayerStep`.
  - Section IV-A (Eq. (14), lines 515–541): `cGamma`, `CGamma`, `gamma_two_sub_le_one`,
    `inv_one_add_le_gamma_two_sub`, `cGamma_le_gamma_two_sub`, `not_one_le_gamma_two_sub_half`,
    `cDelta`, `CDelta`, `cDelta_le_rpow_step_add_delta`, `rpow_step_add_delta_le_CDelta`,
    `not_delta_rpow_one_sub_max_le_of_lt_one`, `not_rpow_step_add_delta_le_of_lt_one`,
    `effectiveStepSize_mem_Icc`.

## Formalization Notes

- Section IV-A, Eq. (14) (lines 516–524): states $c_\Gamma = \Gamma(1) = 1 \le
  \Gamma(2 - \alpha_j) \le 1.6$ for $\alpha_j \in (0, 1]$, while simultaneously noting
  $\Gamma(1.5) = \sqrt{\pi}/2 \approx 0.886$. Since $\Gamma$ is strictly convex on $[1, 2]$
  with $\Gamma(1) = \Gamma(2) = 1$, we have $\Gamma(2 - \alpha_j) < 1$ for every
  $\alpha_j \in (0, 1)$ (`not_one_le_gamma_two_sub_half`). Here we formalize the sharp upper
  bound $C_\Gamma = 1$ (`gamma_two_sub_le_one`) together with the positive lower bound
  $c_\Gamma = 1 / 2 \le 1 / (1 + \alpha_j) \le \Gamma(2 - \alpha_j)$
  (`cGamma_le_gamma_two_sub`).
- Section IV-A (lines 530–536): sets $c_\Delta = \delta^{1 - \alpha_{j,\max}}$ and
  $C_\Delta = (\delta + R_\Delta)^{1 - \alpha_{j,\min}}$ without restricting to
  $\delta \ge 1$ or $\delta + R_\Delta \ge 1$; for $0 < \delta < 1$ (respectively
  $0 < \delta + R_\Delta < 1$), $p \mapsto x^p$ is decreasing so
  $\delta^{1 - \alpha_{j,\max}} > \delta^{1 - \alpha_{j,\min}}$
  (`not_delta_rpow_one_sub_max_le_of_lt_one`) and
  $(\text{stepNorm} + \delta)^{1 - \alpha_j} > (\delta + R_\Delta)^{1 - \alpha_{j,\min}}$
  (`not_rpow_step_add_delta_le_of_lt_one`). Here we define the symmetric bounds
  `cDelta δ α_min α_max = min (δ ^ (1 - α_max)) (δ ^ (1 - α_min))` and
  `CDelta δ R_Delta α_min α_max = max ((δ + R_Delta) ^ (1 - α_min)) ((δ + R_Delta) ^ (1 - α_max))`,
  which hold for all $\delta > 0$ and reduce to the paper's expressions when $\delta \ge 1$
  and $\delta + R_\Delta \ge 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Filter Finset MeasureTheory Set

/-! ### Section III-A: Caputo Fractional Derivative -/

section CaputoDerivative

/-- Order-$n$ Caputo fractional derivative at basepoint $0$ (Definition 5, Eq. (7)):
$$D_t^\alpha f(t) =
\frac{1}{\Gamma(n - \alpha)} \int_0^t \frac{f^{(n)}(\tau)}{(t - \tau)^{\alpha - n + 1}}\,d\tau,$$
formalized directly via Mathlib's `MeasureTheory.setIntegral` over `Set.Ioo (0 : ℝ) t`,
`Real.Gamma`, and `iteratedDeriv`. -/
@[nolint defsWithUnderscore]
def caputoDerivOrder (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) - α))⁻¹ *
    ∫ τ in Set.Ioo (0 : ℝ) t, iteratedDeriv n f τ / (t - τ) ^ (α - (n : ℝ) + 1)

/-- Definitional expansion of `caputoDerivOrder`. -/
theorem caputoDerivOrder_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivOrder n α f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ τ in Set.Ioo (0 : ℝ) t, iteratedDeriv n f τ / (t - τ) ^ (α - (n : ℝ) + 1) := by
  rfl

/-- First-order ($n = 1$) Caputo fractional derivative at basepoint $0$:
$$D_t^\alpha f(t) =
  \frac{1}{\Gamma(1 - \alpha)} \int_0^t \frac{f'(\tau)}{(t - \tau)^\alpha}\,d\tau.$$ -/
@[nolint defsWithUnderscore]
def caputoDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDerivOrder 1 α f t

/-- Definitional expansion of `caputoDeriv`. -/
theorem caputoDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α f t = caputoDerivOrder 1 α f t := by
  rfl

/-- Interval-integral representation of the order-$n$ Caputo fractional derivative
`caputoDerivOrder` at basepoint $0$ for $t \ge 0$ (Definition 5, Eq. (7)):
$$D_t^\alpha f(t) =
\frac{1}{\Gamma(n - \alpha)} \int_0^t \frac{f^{(n)}(\tau)}{(t - \tau)^{\alpha - n + 1}}\,d\tau.$$ -/
theorem caputoDerivOrder_eq_intervalIntegral (n : ℕ) (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    caputoDerivOrder n α f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ τ in (0 : ℝ)..t, iteratedDeriv n f τ / (t - τ) ^ (α - (n : ℝ) + 1) := by
  rw [caputoDerivOrder_def, intervalIntegral.integral_of_le ht,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- First-order ($n = 1$) interval-integral representation of the Caputo fractional derivative
`caputoDeriv` at basepoint $0$ for $t \ge 0$:
$$D_t^\alpha f(t) =
\frac{1}{\Gamma(1 - \alpha)} \int_0^t \frac{f'(\tau)}{(t - \tau)^\alpha}\,d\tau.$$ -/
theorem caputoDeriv_eq_intervalIntegral (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    caputoDeriv α f t =
      (Real.Gamma (1 - α))⁻¹ * ∫ τ in (0 : ℝ)..t, deriv f τ / (t - τ) ^ α := by
  rw [caputoDeriv_def, caputoDerivOrder_eq_intervalIntegral 1 α f ht]
  simp [iteratedDeriv_one]

/-- The order-$n$ Caputo fractional derivative of a constant function vanishes for all $n \ge 1$
(Definition 5, line 294: *"and the derivative of a constant is zero"*). -/
theorem caputoDerivOrder_const_eq_zero {n : ℕ} (hn : 1 ≤ n) (α c t : ℝ) :
    caputoDerivOrder n α (fun _ ↦ c) t = 0 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simp [caputoDerivOrder_def, iteratedDeriv_const, hn0]

/-- The first-order Caputo fractional derivative of a constant function vanishes identically
(Definition 5, line 294). -/
theorem caputoDeriv_const_eq_zero (α c t : ℝ) :
    caputoDeriv α (fun _ ↦ c) t = 0 := by
  rw [caputoDeriv_def]
  exact caputoDerivOrder_const_eq_zero le_rfl α c t

/-- First-order Caputo fractional derivative of an affine function $f(\tau) = a \tau + b$ for
$\alpha < 1$ and $t \ge 0$:
$$D_t^\alpha (\tau \mapsto a \tau + b)(t) = \frac{a}{\Gamma(2 - \alpha)} t^{1 - \alpha},$$
providing the exact first-order Taylor expansion underlying
Eq. (9). -/
theorem caputoDeriv_affine {α : ℝ} (hα1 : α < 1) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    caputoDeriv α (fun τ ↦ a * τ + b) t = (a / Real.Gamma (2 - α)) * t ^ (1 - α) := by
  rw [caputoDeriv_eq_intervalIntegral α _ ht]
  have hderiv : ∀ τ : ℝ, deriv (fun u : ℝ ↦ a * u + b) τ = a := fun τ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ a * u + b) a τ := by
      simpa using ((hasDerivAt_id τ).const_mul a).add_const b
    exact hd.deriv
  simp_rw [hderiv, div_eq_mul_inv, intervalIntegral.integral_const_mul]
  have hsub : (∫ τ in (0 : ℝ)..t, ((t - τ) ^ α)⁻¹) = ∫ u in (0 : ℝ)..t, u ^ (-α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (u ^ α)⁻¹) t, sub_self, sub_zero]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu
    exact (Real.rpow_neg hu.1 α).symm
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  have hrpow : (∫ u in (0 : ℝ)..t, u ^ (-α)) = t ^ (1 - α) / (1 - α) := by
    rw [integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
      Real.zero_rpow hpos.ne', sub_zero]
  have hgamma : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one hpos.ne']
  rw [hsub, hrpow, hgamma, div_eq_mul_inv, mul_inv_rev]
  ring

end CaputoDerivative

/-! ### Section III-A & III-B: Fractional GD Updates and 2SED Exponent Adaptation -/

section FractionalUpdates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fractional-order gradient descent update $\Theta_{t+1} = \Theta_t - \eta D_t^\alpha f(\Theta_t)$
(Section III-A, Eq. (8)). -/
@[nolint defsWithUnderscore]
def fracGdUpdate (η : ℝ) (Θ Dαf : E) : E :=
  Θ - η • Dαf

/-- Definitional expansion of `fracGdUpdate`. -/
theorem fracGdUpdate_def (η : ℝ) (Θ Dαf : E) :
    fracGdUpdate η Θ Dαf = Θ - η • Dαf := by
  rfl

/-- Taylor-expanded fractional-order gradient descent update for $\alpha \in (0, 1)$ and
$\delta > 0$ (Section III-A, Eq. (9)):
$$\Theta_{t+2} = \Theta_{t+1} - \mu_t \frac{\nabla f(\Theta_{t+1})}{\Gamma(2 - \alpha)}
\bigl(\|\Theta_{t+1} - \Theta_t\| + \delta\bigr)^{1 - \alpha}.$$ -/
@[nolint defsWithUnderscore]
def taylorFracGdUpdate (μ α δ : ℝ) (Θ_curr Θ_prev grad_curr : E) : E :=
  Θ_curr - ((μ / Real.Gamma (2 - α)) * (‖Θ_curr - Θ_prev‖ + δ) ^ (1 - α)) • grad_curr

/-- Definitional expansion of `taylorFracGdUpdate`. -/
theorem taylorFracGdUpdate_def (μ α δ : ℝ) (Θ_curr Θ_prev grad_curr : E) :
    taylorFracGdUpdate μ α δ Θ_curr Θ_prev grad_curr =
      Θ_curr - ((μ / Real.Gamma (2 - α)) * (‖Θ_curr - Θ_prev‖ + δ) ^ (1 - α)) • grad_curr := by
  rfl

/-- Layerwise 2SED-adapted fractional exponent
$$\alpha_t^{(\ell)} = \alpha_0 - \beta \times \frac{d_\zeta^{(\ell)}(\varepsilon)|_t}{d_{\max}}$$
(Section III-B, Eq. (10), and Algorithm 1). -/
@[nolint defsWithUnderscore]
def adaptiveFracOrder (α₀ β dCur dMax : ℝ) : ℝ :=
  α₀ - β * (dCur / dMax)

/-- Definitional expansion of `adaptiveFracOrder`. -/
theorem adaptiveFracOrder_def (α₀ β dCur dMax : ℝ) :
    adaptiveFracOrder α₀ β dCur dMax = α₀ - β * (dCur / dMax) := by
  rfl

/-- The normalized 2SED ratio $d_\zeta^{(\ell)}(\varepsilon)|_t / d_{\max}$ lies in $[0, 1]$
whenever $0 \le d_{\mathrm{cur}} \le d_{\max}$ and $0 < d_{\max}$ (Section III-B, line 338). -/
theorem div_dMax_mem_Icc {dCur dMax : ℝ} (h0 : 0 ≤ dCur) (hle : dCur ≤ dMax) (hMax : 0 < dMax) :
    dCur / dMax ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg h0 hMax.le, (div_le_one hMax).mpr hle⟩

/-- Interval containment of the adaptive fractional exponent: when $0 \le d_{\mathrm{cur}} \le
d_{\max}$, $0 < d_{\max}$, and $0 \le \beta$,
$\alpha_t^{(\ell)} \in [\alpha_0 - \beta, \alpha_0]$. -/
theorem adaptiveFracOrder_mem_Icc {α₀ β dCur dMax : ℝ} (hβ : 0 ≤ β)
    (h0 : 0 ≤ dCur) (hle : dCur ≤ dMax) (hMax : 0 < dMax) :
    adaptiveFracOrder α₀ β dCur dMax ∈ Set.Icc (α₀ - β) α₀ := by
  obtain ⟨hr0, hr1⟩ := div_dMax_mem_Icc h0 hle hMax
  rw [adaptiveFracOrder_def, Set.mem_Icc]
  constructor
  · linarith [mul_le_of_le_one_right hβ hr1]
  · linarith [mul_nonneg hβ hr0]

/-- When $0 < \alpha_0 - \beta$, $\beta \ge 0$, $\alpha_0 \le 1$, and $0 \le d_{\mathrm{cur}} \le
d_{\max}$ with $d_{\max} > 0$, the adaptive fractional order lies in $(0, 1]$
(Section IV-A, line 514). -/
theorem adaptiveFracOrder_mem_Ioc {α₀ β dCur dMax : ℝ} (hβ : 0 ≤ β)
    (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (h0 : 0 ≤ dCur) (hle : dCur ≤ dMax) (hMax : 0 < dMax) :
    adaptiveFracOrder α₀ β dCur dMax ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨hlow, hhigh⟩ := adaptiveFracOrder_mem_Icc hβ h0 hle hMax
  exact ⟨hαβ.trans_le hlow, hhigh.trans hα1⟩

/-- Antitonicity of `adaptiveFracOrder` with respect to the layer 2SED measure $d_{\mathrm{cur}}$
for $\beta \ge 0$ and $d_{\max} > 0$ (Section III-B, line 324: higher 2SED reduces $\alpha$, lower
2SED raises $\alpha$). -/
theorem adaptiveFracOrder_antitone {α₀ β d₁ d₂ dMax : ℝ} (hβ : 0 ≤ β) (hMax : 0 < dMax)
    (hd : d₁ ≤ d₂) :
    adaptiveFracOrder α₀ β d₂ dMax ≤ adaptiveFracOrder α₀ β d₁ dMax := by
  rw [adaptiveFracOrder_def, adaptiveFracOrder_def]
  have hdiv : d₁ / dMax ≤ d₂ / dMax := div_le_div_of_nonneg_right hd hMax.le
  linarith [mul_le_mul_of_nonneg_left hdiv hβ]

/-- Effective step size
$$\eta_t^j = \frac{\mu_t}{\Gamma(2 - \alpha_j)}
\bigl(\|\theta_t^j - \theta_{t-1}^j\| + \delta\bigr)^{1 - \alpha_j}$$
(Section IV-A, line 512, and Algorithm 1, Eq. (11)). -/
@[nolint defsWithUnderscore]
def effectiveStepSize (μ α δ stepNorm : ℝ) : ℝ :=
  (μ / Real.Gamma (2 - α)) * (stepNorm + δ) ^ (1 - α)

/-- Definitional expansion of `effectiveStepSize`. -/
theorem effectiveStepSize_def (μ α δ stepNorm : ℝ) :
    effectiveStepSize μ α δ stepNorm =
      (μ / Real.Gamma (2 - α)) * (stepNorm + δ) ^ (1 - α) := by
  rfl

/-- Initial classical SGD step $\theta^1 = \theta^0 - \mu_0 g(\theta^0)$
(Algorithm 1, line 422, and Proposition 5.1, line 569). -/
@[nolint defsWithUnderscore]
def twoSedFosgdInitStep (μ₀ : ℝ) (θ₀ g₀ : E) : E :=
  θ₀ - μ₀ • g₀

/-- Definitional expansion of `twoSedFosgdInitStep`. -/
theorem twoSedFosgdInitStep_def (μ₀ : ℝ) (θ₀ g₀ : E) :
    twoSedFosgdInitStep μ₀ θ₀ g₀ = θ₀ - μ₀ • g₀ := by
  rfl

/-- Single-layer 2SEDFOSGD update step
$$\theta_{t+1}^{(\ell)} = \theta_t^{(\ell)} - \eta_t^{(\ell)} g^{(\ell)}(\theta^t)$$
(Algorithm 1, Eq. (12), line 444, and Section IV-A, line 508). -/
@[nolint defsWithUnderscore]
def twoSedFosgdLayerStep (μ α δ : ℝ) (θ_curr θ_prev g_curr : E) : E :=
  θ_curr - effectiveStepSize μ α δ ‖θ_curr - θ_prev‖ • g_curr

/-- Definitional expansion of `twoSedFosgdLayerStep`. -/
theorem twoSedFosgdLayerStep_def (μ α δ : ℝ) (θ_curr θ_prev g_curr : E) :
    twoSedFosgdLayerStep μ α δ θ_curr θ_prev g_curr =
      θ_curr - effectiveStepSize μ α δ ‖θ_curr - θ_prev‖ • g_curr := by
  rfl

/-- Consistency of `twoSedFosgdLayerStep` with `taylorFracGdUpdate`. -/
theorem twoSedFosgdLayerStep_eq_taylorFracGdUpdate (μ α δ : ℝ) (θ_curr θ_prev g_curr : E) :
    twoSedFosgdLayerStep μ α δ θ_curr θ_prev g_curr =
      taylorFracGdUpdate μ α δ θ_curr θ_prev g_curr := by
  rfl

/-- Multi-layer 2SEDFOSGD update on the $L^2$ product parameter space $\mathrm{PiLp}\ 2\ H$
(Algorithm 1 and Section IV-A, lines 476 & 508). -/
@[nolint defsWithUnderscore]
def twoSedFosgdMultiLayerStep {ι : Type*} {H : ι → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
    (μ : ℝ) (α : ι → ℝ) (δ : ℝ) (θ_curr θ_prev g_curr : PiLp 2 H) : PiLp 2 H :=
  WithLp.toLp 2 fun j ↦ twoSedFosgdLayerStep μ (α j) δ (θ_curr j) (θ_prev j) (g_curr j)

/-- Definitional expansion of `twoSedFosgdMultiLayerStep`. -/
theorem twoSedFosgdMultiLayerStep_def {ι : Type*} {H : ι → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
    (μ : ℝ) (α : ι → ℝ) (δ : ℝ) (θ_curr θ_prev g_curr : PiLp 2 H) :
    twoSedFosgdMultiLayerStep μ α δ θ_curr θ_prev g_curr =
      WithLp.toLp 2 fun j ↦
        twoSedFosgdLayerStep μ (α j) δ (θ_curr j) (θ_prev j) (g_curr j) := by
  rfl

/-- Layerwise projection of `twoSedFosgdMultiLayerStep`. -/
@[simp, grind =]
theorem twoSedFosgdMultiLayerStep_apply {ι : Type*} {H : ι → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
    (μ : ℝ) (α : ι → ℝ) (δ : ℝ) (θ_curr θ_prev g_curr : PiLp 2 H) (j : ι) :
    twoSedFosgdMultiLayerStep μ α δ θ_curr θ_prev g_curr j =
      twoSedFosgdLayerStep μ (α j) δ (θ_curr j) (θ_prev j) (g_curr j) := by
  rfl

end FractionalUpdates

/-! ### Section IV-A: Gamma Function Bounds and Fractional Step-Size Interval -/

section GammaAndStepBounds

/-- Positive lower bound constant $c_\Gamma = 1 / 2$ for $\Gamma(2 - \alpha)$ on $\alpha \in [0, 1]$
(repaired lower bound for Section IV-A, Eq. (14)). -/
@[nolint defsWithUnderscore]
def cGamma : ℝ := 1 / 2

/-- Definitional expansion of `cGamma`. -/
theorem cGamma_def : cGamma = 1 / 2 := by
  rfl

/-- Strict positivity of `cGamma`. -/
theorem cGamma_pos : 0 < cGamma := by
  rw [cGamma_def]
  norm_num

/-- Sharp upper bound constant $C_\Gamma = 1$ for $\Gamma(2 - \alpha)$ on $\alpha \in [0, 1]$
(Section IV-A, line 524). -/
@[nolint defsWithUnderscore]
def CGamma : ℝ := 1

/-- Definitional expansion of `CGamma`. -/
theorem CGamma_def : CGamma = 1 := by
  rfl

/-- Strict positivity of `CGamma`. -/
theorem CGamma_pos : 0 < CGamma := by
  rw [CGamma_def]
  norm_num

/-- Sharp upper bound $\Gamma(x) \le 1$ for all $x \in [1, 2]$ by convexity of $\Gamma$ on
$(0, \infty)$ with $\Gamma(1) = \Gamma(2) = 1$. -/
theorem gamma_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    Real.Gamma x ≤ 1 := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  have h2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  have ha : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
  have hb : 0 ≤ x - 1 := sub_nonneg.mpr hx.1
  have hab : (2 - x) + (x - 1) = 1 := by ring
  have hcomb : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  have hconv := Real.convexOn_Gamma.2 h1 h2 ha hb hab
  rw [hcomb, Real.Gamma_one, Real.Gamma_two, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    hab] at hconv
  exact hconv

/-- For all $\alpha \in [0, 1]$, $\Gamma(2 - \alpha) \le C_\Gamma = 1$ (and hence $\le 1.6$,
Section IV-A, lines 520–524). -/
theorem gamma_two_sub_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.Gamma (2 - α) ≤ CGamma := by
  rw [CGamma_def]
  exact gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Conservative upper bound $\Gamma(2 - \alpha) \le 8 / 5 = 1.6$ for all $\alpha \in [0, 1]$
(Section IV-A, line 524). -/
theorem gamma_two_sub_le_one_point_six {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.Gamma (2 - α) ≤ 8 / 5 := by
  have hle := gamma_two_sub_le_one hα0 hα1
  rw [CGamma_def] at hle
  linarith

/-- Sharp rational lower bound $\frac{1}{3 - x} \le \Gamma(x)$ for all $x \in [1, 2]$, derived from
convexity of $\Gamma$ on $1 = (x - 1) \cdot (x - 1) + (2 - x) \cdot x$ and the functional equation
$\Gamma(x) = (x - 1) \Gamma(x - 1)$. -/
theorem inv_three_sub_le_gamma_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    (3 - x)⁻¹ ≤ Real.Gamma x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · norm_num [Real.Gamma_one]
  · set y : ℝ := x - 1
    have hy0 : 0 < y := sub_pos.mpr hgt
    have hy1 : y ≤ 1 := by dsimp [y]; linarith [hx.2]
    have hy_mem : y ∈ Set.Ioi (0 : ℝ) := hy0
    have hy1_mem : y + 1 ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi]
      positivity
    have ha : 0 ≤ y := hy0.le
    have hb : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    have hab : y + (1 - y) = 1 := by ring
    have hcomb : y • y + (1 - y) • (y + 1) = 1 := by
      simp only [smul_eq_mul]
      ring
    have hconv := Real.convexOn_Gamma.2 hy_mem hy1_mem ha hb hab
    rw [hcomb, Real.Gamma_one, smul_eq_mul, smul_eq_mul, ← Real.Gamma_add_one hy0.ne'] at hconv
    have hsum : y + 1 = x := sub_add_cancel x 1
    have hfac : Real.Gamma (y + 1) + (1 - y) * Real.Gamma (y + 1) = (3 - x) * Real.Gamma x := by
      rw [hsum]
      dsimp [y]
      ring
    rw [hfac] at hconv
    have h3x : 0 < 3 - x := by linarith [hx.2]
    rwa [inv_le_iff_one_le_mul₀' h3x]

/-- For all $\alpha \in [0, 1]$, $\frac{1}{1 + \alpha} \le \Gamma(2 - \alpha)$. -/
theorem inv_one_add_le_gamma_two_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + α)⁻¹ ≤ Real.Gamma (2 - α) := by
  have h := inv_three_sub_le_gamma_of_mem_Icc (x := 2 - α) ⟨by linarith, by linarith⟩
  rwa [show 3 - (2 - α) = 1 + α by ring] at h

/-- Lower bound $c_\Gamma = 1 / 2 \le \Gamma(2 - \alpha)$ for all $\alpha \in [0, 1]$. -/
theorem cGamma_le_gamma_two_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    cGamma ≤ Real.Gamma (2 - α) := by
  rw [cGamma_def]
  refine le_trans ?_ (inv_one_add_le_gamma_two_sub hα0 hα1)
  rw [one_div]
  exact inv_anti₀ (by linarith) (by linarith)

/-- Counterexample to the unadjusted lower bound $1 \le \Gamma(2 - \alpha_j)$ in Section IV-A,
Eq. (14) (lines 519–524): at $\alpha = 1 / 2 \in (0, 1]$, $2 - \alpha = 3 / 2 \in [1, 2]$ and
$\Gamma(3 / 2) < 1$. -/
theorem not_one_le_gamma_two_sub_half :
    (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧ ¬ (1 ≤ Real.Gamma (2 - (1 / 2 : ℝ))) := by
  refine ⟨⟨by norm_num, by norm_num⟩, not_le.mpr ?_⟩
  rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by ring]
  exact Real.Gamma_three_div_two_lt_one

/-- Lower bound $c_\Delta = \min(\delta^{1 - \alpha_{\max}}, \delta^{1 - \alpha_{\min}})$ for the
fractional factor $(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha_j}$, valid for all
$\delta > 0$ (Section IV-A, lines 530–536). -/
@[nolint defsWithUnderscore]
def cDelta (δ α_min α_max : ℝ) : ℝ :=
  min (δ ^ (1 - α_max)) (δ ^ (1 - α_min))

/-- Definitional expansion of `cDelta`. -/
theorem cDelta_def (δ α_min α_max : ℝ) :
    cDelta δ α_min α_max = min (δ ^ (1 - α_max)) (δ ^ (1 - α_min)) := by
  rfl

/-- Upper bound $C_\Delta = \max((\delta + R_\Delta)^{1 - \alpha_{\min}},
(\delta + R_\Delta)^{1 - \alpha_{\max}})$ for the fractional factor
$(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha_j}$, valid for all $\delta > 0$
(Section IV-A, lines 530–536). -/
@[nolint defsWithUnderscore]
def CDelta (δ R_Delta α_min α_max : ℝ) : ℝ :=
  max ((δ + R_Delta) ^ (1 - α_min)) ((δ + R_Delta) ^ (1 - α_max))

/-- Definitional expansion of `CDelta`. -/
theorem CDelta_def (δ R_Delta α_min α_max : ℝ) :
    CDelta δ R_Delta α_min α_max =
      max ((δ + R_Delta) ^ (1 - α_min)) ((δ + R_Delta) ^ (1 - α_max)) := by
  rfl

/-- Strict positivity of `cDelta` for $\delta > 0$. -/
theorem cDelta_pos {δ : ℝ} (hδ : 0 < δ) (α_min α_max : ℝ) :
    0 < cDelta δ α_min α_max := by
  rw [cDelta_def]
  exact lt_min (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)

/-- Strict positivity of `CDelta` for $\delta > 0$ and $R_\Delta \ge 0$. -/
theorem CDelta_pos {δ R_Delta : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R_Delta) (α_min α_max : ℝ) :
    0 < CDelta δ R_Delta α_min α_max := by
  rw [CDelta_def]
  exact lt_max_of_lt_left (Real.rpow_pos_of_pos (by linarith) _)

/-- When $\delta \ge 1$ and $\alpha_{\min} \le \alpha_{\max}$, `cDelta` reduces to the paper's
expression $\delta^{1 - \alpha_{\max}}$ (Section IV-A, line 531). -/
theorem cDelta_eq_of_one_le {δ α_min α_max : ℝ} (hδ : 1 ≤ δ) (hα : α_min ≤ α_max) :
    cDelta δ α_min α_max = δ ^ (1 - α_max) := by
  rw [cDelta_def, min_eq_left]
  exact Real.rpow_le_rpow_of_exponent_le hδ (by linarith)

/-- When $\delta + R_\Delta \ge 1$ and $\alpha_{\min} \le \alpha_{\max}$, `CDelta` reduces to the
paper's expression $(\delta + R_\Delta)^{1 - \alpha_{\min}}$ (Section IV-A, line 531). -/
theorem CDelta_eq_of_one_le {δ R_Delta α_min α_max : ℝ} (hδR : 1 ≤ δ + R_Delta)
    (hα : α_min ≤ α_max) :
    CDelta δ R_Delta α_min α_max = (δ + R_Delta) ^ (1 - α_min) := by
  rw [CDelta_def, max_eq_left]
  exact Real.rpow_le_rpow_of_exponent_le hδR (by linarith)

/-- Lower bound $c_\Delta \le (\text{stepNorm} + \delta)^{1 - \alpha}$ for all $\delta > 0$,
$\text{stepNorm} \ge 0$, and $\alpha \in [\alpha_{\min}, \alpha_{\max}]$ with $\alpha_{\max} \le 1$
(Section IV-A, line 535). -/
theorem cDelta_le_rpow_step_add_delta {δ stepNorm α α_min α_max : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ stepNorm)
    (hα_min : α_min ≤ α) (hα_max : α ≤ α_max) (hα1 : α_max ≤ 1) :
    cDelta δ α_min α_max ≤ (stepNorm + δ) ^ (1 - α) := by
  have hexp_nonneg : 0 ≤ 1 - α := by linarith
  have hbase : δ ^ (1 - α) ≤ (stepNorm + δ) ^ (1 - α) :=
    Real.rpow_le_rpow hδ.le (by linarith) hexp_nonneg
  refine le_trans ?_ hbase
  rw [cDelta_def]
  rcases le_total 1 δ with h1δ | hδ1
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h1δ (by linarith))
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))

/-- Upper bound $(\text{stepNorm} + \delta)^{1 - \alpha} \le C_\Delta$ for all $\delta > 0$,
$0 \le \text{stepNorm} \le R_\Delta$, and $\alpha \in [\alpha_{\min}, \alpha_{\max}]$ with
$\alpha_{\max} \le 1$ (Section IV-A, line 535). -/
theorem rpow_step_add_delta_le_CDelta {δ stepNorm R_Delta α α_min α_max : ℝ}
    (hδ : 0 < δ) (hs0 : 0 ≤ stepNorm) (hsR : stepNorm ≤ R_Delta)
    (hα_min : α_min ≤ α) (hα_max : α ≤ α_max) (hα1 : α_max ≤ 1) :
    (stepNorm + δ) ^ (1 - α) ≤ CDelta δ R_Delta α_min α_max := by
  have hexp_nonneg : 0 ≤ 1 - α := by linarith
  have hbase : (stepNorm + δ) ^ (1 - α) ≤ (δ + R_Delta) ^ (1 - α) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hexp_nonneg
  refine hbase.trans ?_
  rw [CDelta_def]
  have hδR_pos : 0 < δ + R_Delta := by linarith
  rcases le_total 1 (δ + R_Delta) with h1 | hlt1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hδR_pos hlt1 (by linarith)).trans (le_max_right _ _)

/-- Counterexample showing that for $0 < \delta < 1$ (specifically $\delta = 1 / 4$,
$\alpha_{\min} = 1 / 2$, $\alpha_{\max} = 1$, $\alpha = 1 / 2$, and $\|\theta_t^j - \theta_{t-1}^j\|
= 0$), the unadjusted formula $\delta^{1 - \alpha_{\max}}$ exceeds
$(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha}$ (Section IV-A, lines 531–535). -/
theorem not_delta_rpow_one_sub_max_le_of_lt_one :
    let δ : ℝ := 1 / 4
    let α_min : ℝ := 1 / 2
    let α_max : ℝ := 1
    let α : ℝ := 1 / 2
    let stepNorm : ℝ := 0
    0 < δ ∧ α ∈ Set.Icc α_min α_max ∧ α_max ≤ 1 ∧
      ¬ (δ ^ (1 - α_max) ≤ (stepNorm + δ) ^ (1 - α)) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, zero_add,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
    show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Counterexample showing that for $0 < \delta + R_\Delta < 1$ (specifically $\delta = 1 / 4$,
$R_\Delta = 1 / 4$, $\alpha_{\min} = 1 / 2$, $\alpha_{\max} = 1$, $\alpha = 1$, and
$\|\theta_t^j - \theta_{t-1}^j\| = R_\Delta$), the unadjusted upper formula
$(\delta + R_\Delta)^{1 - \alpha_{\min}}$ is strictly smaller than
$(\|\theta_t^j - \theta_{t-1}^j\| + \delta)^{1 - \alpha}$ (Section IV-A, lines 531–535). -/
theorem not_rpow_step_add_delta_le_of_lt_one :
    let δ : ℝ := 1 / 4
    let R_Delta : ℝ := 1 / 4
    let α_min : ℝ := 1 / 2
    let α_max : ℝ := 1
    let α : ℝ := 1
    let stepNorm : ℝ := R_Delta
    0 < δ ∧ 0 ≤ stepNorm ∧ stepNorm ≤ R_Delta ∧ α ∈ Set.Icc α_min α_max ∧ α_max ≤ 1 ∧
      ¬ ((stepNorm + δ) ^ (1 - α) ≤ (δ + R_Delta) ^ (1 - α_min)) := by
  intro δ R_Delta α_min α_max α stepNorm
  refine ⟨by norm_num [δ], by norm_num [stepNorm, R_Delta], le_rfl,
    ⟨by norm_num [α, α_min], by norm_num [α, α_max]⟩, by norm_num [α_max], ?_⟩
  dsimp only [stepNorm, δ, α, R_Delta, α_min]
  rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  have hlt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Effective step-size interval sandwich (Section IV-A, line 540):
for $\mu_t \ge 0$, $\delta > 0$, $0 \le \text{stepNorm} \le R_\Delta$, and
$\alpha_j \in [\alpha_{\min}, \alpha_{\max}] \subseteq [0, 1]$,
$$\mu_t \frac{c_\Delta}{C_\Gamma} \le \eta_t^j \le \mu_t \frac{C_\Delta}{c_\Gamma}.$$ -/
theorem effectiveStepSize_mem_Icc {μ δ stepNorm R_Delta α α_min α_max : ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 < δ) (hs0 : 0 ≤ stepNorm) (hsR : stepNorm ≤ R_Delta)
    (hα0 : 0 ≤ α_min) (hα_min : α_min ≤ α) (hα_max : α ≤ α_max) (hα1 : α_max ≤ 1) :
    effectiveStepSize μ α δ stepNorm ∈
      Set.Icc (μ * (cDelta δ α_min α_max / CGamma))
        (μ * (CDelta δ R_Delta α_min α_max / cGamma)) := by
  rw [effectiveStepSize_def, Set.mem_Icc]
  have hα_ge0 : 0 ≤ α := hα0.trans hα_min
  have hα_le1 : α ≤ 1 := hα_max.trans hα1
  have hg_low : cGamma ≤ Real.Gamma (2 - α) := cGamma_le_gamma_two_sub hα_ge0 hα_le1
  have hg_high : Real.Gamma (2 - α) ≤ CGamma := gamma_two_sub_le_one hα_ge0 hα_le1
  have hg_pos : 0 < Real.Gamma (2 - α) := cGamma_pos.trans_le hg_low
  have hd_low : cDelta δ α_min α_max ≤ (stepNorm + δ) ^ (1 - α) :=
    cDelta_le_rpow_step_add_delta hδ hs0 hα_min hα_max hα1
  have hd_high : (stepNorm + δ) ^ (1 - α) ≤ CDelta δ R_Delta α_min α_max :=
    rpow_step_add_delta_le_CDelta hδ hs0 hsR hα_min hα_max hα1
  have hd_pos : 0 < cDelta δ α_min α_max := cDelta_pos hδ α_min α_max
  have hrpow_nn : 0 ≤ (stepNorm + δ) ^ (1 - α) := hd_pos.le.trans hd_low
  constructor
  · calc μ * (cDelta δ α_min α_max / CGamma)
        = (μ / CGamma) * cDelta δ α_min α_max := by ring
      _ ≤ (μ / Real.Gamma (2 - α)) * (stepNorm + δ) ^ (1 - α) :=
          mul_le_mul (div_le_div_of_nonneg_left hμ hg_pos hg_high) hd_low hd_pos.le
            (div_nonneg hμ hg_pos.le)
  · calc (μ / Real.Gamma (2 - α)) * (stepNorm + δ) ^ (1 - α)
        ≤ (μ / cGamma) * CDelta δ R_Delta α_min α_max :=
          mul_le_mul (div_le_div_of_nonneg_left hμ cGamma_pos hg_low) hd_high hrpow_nn
            (div_nonneg hμ cGamma_pos.le)
      _ = μ * (CDelta δ R_Delta α_min α_max / cGamma) := by ring

end GammaAndStepBounds

end Papers.arxiv_2505_02985

end
