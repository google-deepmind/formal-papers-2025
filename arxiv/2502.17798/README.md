# Fractional Order Induced Bifurcations in Caputo-Type Denatured Morris–Lecar Neurons

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical models, stability analyses, and
bifurcation results from:

> Indranil Ghosh and Hammed Olawale Fatoyinbo,
> *Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons*,
> [`arXiv:2502.17798`](https://arxiv.org/abs/2502.17798) (`2025-02-24`).

All proofs are checked in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with all paper-local definitions, theorems, and lemmas placed inside
`namespace Papers.arxiv_2502_17798`.

## Source & Attribution

- **Title**: *Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons*
- **Author(s)**: Indranil Ghosh, Hammed Olawale Fatoyinbo
- **Copyright**: Copyright © 2025 Indranil Ghosh, Hammed Olawale Fatoyinbo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17798 (`arXiv:2502.17798v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Boundaries

This formalization proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
all analytical dynamical-systems definitions, equilibrium characterizations, spectral Matignon
stability/saddle/fold conditions, linearized Mittag-Leffler trajectory convergence/blowup bridges,
critical Hopf fractional orders $\beta^*$, and analytical benchmark verifications across Sections
2–5 of `arXiv:2502.17798`:

- **Caputo Fractional Differential Equations (`§2–§3`)**: Commensurate single-cell (2D) and coupled
  dimer (4D, linear diffusive and sigmoidal synaptic) Caputo systems on `Fin 2 → ℝ` and
  `Fin 4 → ℝ` (`IsCaputo2DSol`, `IsCaputo4DLinearSol`, `IsCaputo4DSigmoidSol` as
  `ODE.IsCaputoGlobalSol`), exact Fréchet differentiability of the vector fields,
  constant-equilibrium characterizations via `caputoDeriv_const`, non-constant global Caputo
  solutions for every `β ∈ (0, 1)` (`exists_nonconst_isCaputo*Sol`), nonlinear Caputo Matignon
  asymptotic stability (`isCaputoLocallyAsymptoticallyStable_*`), recovery of the classical
  integer-order ODE as `β → 1⁻` for uniformly convergent `β`-indexed solution families
  `X β → X₁` (`deriv_eq_*_of_caputo_nhdsLT_one`, with non-constant solution-family witnesses), and
  linearized trajectory convergence (`O((1 + t)^(-r))`) / saddle blowup via
  `Matrix.IsCaputoLinearSol`.
- **Single-Cell 2D Analysis (`§4`)**: Nullcline calculus (`IInf`, its derivatives through all orders,
  strict convexity of `dIInf/dx`, asymptotic limits `±∞`), existence of two critical points under the
  paper's parameters (4.9), the 1 / 2 / 3 equilibrium trichotomy, Matignon stability
  and critical-order characterization (Theorem 4.4 on the outer branches), saddle-node fold
  theorem at the extrema, and numerical benchmark verifications at `I = 0.0001` (`< I_min`),
  `I = 0.011 ∈ (I_min, I_max)`, `I = 0.019` (`betaStar2D ∈ (0.98, 0.99)`), and `I = 0.022`
  (`betaStar2D ∈ (0.986, 0.989)`).
- **Coupled 4D Dimers (`§5`)**: Symmetric block matrix reduction of the `4 × 4` Jacobians into sum
  and difference `2 × 2` modes (`J₁ ± Θ` and `J₂ ± Σ`), repaired stability criteria, saddle and
  fold theorems, order-independent Matignon/Hurwitz stability, critical-order formulas
  (5.3) and (5.7) (under the paper's positive-trace
  hypotheses `τ⁻ > 0` / `S^± ≥ γ`, together with general lower-bound and mixed-trace stability
  equivalences), proof that linear coupling preserves `β*_{4D} = β*_{2D}` for `τ⁻ > 0` and
  reduces stability to `β < betaStar2D` whenever `τ⁺ > 0`, and numerical equilibrium/Hopf
  verification at `I = 0.019` for linear coupling (`θ ∈ {0.008, 0.001}`) and sigmoidal coupling
  (`σ = 0.001` with `betaStar4DSigmoid ∈ (0.985, 0.99)` and `σ = 0.0001` with
  `betaStar4DSigmoid ∈ (0.98, 0.985)`).

**Explicit boundaries**:
- For fractional orders `β ∈ (0, 1)`, equilibrium stability is formalized both via Matignon's
  spectral criterion `|arg λ| > β π / 2` on the exact Fréchet Jacobian (`Matrix.IsMatignonStable`),
  via nonlinear Caputo asymptotic stability (`ODE.IsCaputoLocallyAsymptoticallyStable`), and via
  exact Mittag-Leffler decay (`O((1 + t)^(-r))`) / saddle blowup of trajectories of the linearized
  system (2.5) (`Matrix.IsCaputoLinearSol`), rather than proving a nonlinear
  fractional Hartman–Grobman theorem (which the paper cites from `[LiMa13]` and `[Ma96]`) or
  nonlinear fractional Hopf limit-cycle existence. At `β = 1`, nonlinear local asymptotic
  stability (`ODE.IsLocallyAsymptoticallyStable`) and nonlinear Lyapunov instability for
  negative-determinant saddles (`¬ ODE.IsLyapunovStable`) are proved directly for the full
  nonlinear 2D vector field `dml2DField`, and classical Hurwitz stability (`Matrix.IsHurwitzStable`)
  is established for all three Jacobians.
- Numerical FDE solver trajectories computed with `FdeSolver.jl` (`Appendix A`) and trajectory /
  bifurcation plots generated in `Python` (`Figures 1–14`) are represented analytically by the
  equilibrium existence, uniqueness, eigenvalue, and critical-order bounds verified at every
  cited parameter regime.

## Section-to-Module Map

| Paper Section / Topic | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §2 Caputo `β → 1⁻` Limit Helpers | [`Papers.arxiv_2502_17798.CaputoLimit`](Papers/arxiv_2502_17798/CaputoLimit.lean) | `hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol`, `tendsto_integral_abs_rpow_sub_one_div_gamma_sub_one`, `norm_rl_sub_interval_le` |
| §2–§3 Models, Caputo ODEs, Jacobians | [`Papers.arxiv_2502_17798.Model`](Papers/arxiv_2502_17798/Model.lean) | `DMLParams`, `dml2DField`, `dml4DLinearField`, `dml4DSigmoidField`, `IsCaputo2DSol`, `IsCaputo4DLinearSol`, `IsCaputo4DSigmoidSol`, `deriv_eq_dml2DField_of_caputo_nhdsLT_one`, `deriv_eq_dml4DLinearField_of_caputo_nhdsLT_one`, `deriv_eq_dml4DSigmoidField_of_caputo_nhdsLT_one`, `IsEq2D`, `IsSymmEq4DLinear`, `IsSymmEq4DSigmoid`, `hasFDerivAt_dml2DField`, `hasFDerivAt_dml4DLinearField_symm`, `hasFDerivAt_dml4DSigmoidField_symm` |
| §3 Nonlinear Caputo Matignon Stability | [`Papers.arxiv_2502_17798.CaputoStability`](Papers/arxiv_2502_17798/CaputoStability.lean) | `isCaputoLocallyAsymptoticallyStable_dml2DField`, `isCaputoLocallyAsymptoticallyStable_dml4DLinearField_symm`, `isCaputoLocallyAsymptoticallyStable_dml4DSigmoidField_symm` |
| §2–§3 Lyapunov Caputo Families | [`Papers.arxiv_2502_17798.CaputoLimitFamily`](Papers/arxiv_2502_17798/CaputoLimitFamily.lean) | `exists_lyapunov_caputo_family`, `exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov` |
| §2–§3 Non-Constant Caputo Witnesses | [`Papers.arxiv_2502_17798.CaputoDynamics`](Papers/arxiv_2502_17798/CaputoDynamics.lean) | `exists_nonconst_isCaputo2DSol`, `exists_nonconst_isCaputo4DLinearSol`, `exists_nonconst_isCaputo4DSigmoidSol`, `exists_nonconst_caputo2DSol_nhdsLT_one_limit`, `exists_nonconst_caputo4DLinearSol_nhdsLT_one_limit`, `exists_nonconst_caputo4DSigmoidSol_nhdsLT_one_limit` |
| §4 Single-Cell Analysis & Hopf `β*` | [`Papers.arxiv_2502_17798.SingleCell`](Papers/arxiv_2502_17798/SingleCell.lean) | `IInfDeriv`, `strictConvex_IInfDeriv`, `TwoExtremaData`, `eq2D_branch_trichotomy`, `eqStab2D_iff`, `eqUnstab2D_middle_branch`, `saddleNode2D_at_extremum`, `betaStar2D_classification`, `betaStar2D_outer_branch`, `isCaputoLinearSol_dml2DJacobian_tendsto_zero`, `exists_isCaputoLinearSol_dml2DJacobian_saddle_unbounded` |
| §4 Single-Cell Numerical Benchmarks | [`Papers.arxiv_2502_17798.SingleCellBenchmarks`](Papers/arxiv_2502_17798/SingleCellBenchmarks.lean) | `exists_twoExtremaData_paperDefault`, `paperDefault_branch_example_I_0001`, `paperDefault_hopf_transition_at_I_0019`, `paperDefault_hopf_transition_at_I_0022` |
| §5 Linearly Coupled 4D Dimer | [`Papers.arxiv_2502_17798.CoupledLinear`](Papers/arxiv_2502_17798/CoupledLinear.lean) | `tau4DLinearPlus`, `delta4DLinearPlus`, `tau4DLinearMinus`, `delta4DLinearMinus`, `symmEq4DLinear_stable_repaired`, `symmEq4DLinear_saddle`, `symmEq4DLinear_fold_condition`, `symmEq4DLinear_stable_all_orders`, `betaStar4DLinear_iff`, `betaStar4DLinear_eq_betaStar2D`, `isMatignonStable_dml4DLinearJacobian_iff_betaStar2D`, `isCaputoLinearSol_dml4DLinearJacobian_tendsto_zero`, `paperDefault_dimer_linear_hopf_at_I_0019` |
| §5 Sigmoidally Coupled 4D Dimer | [`Papers.arxiv_2502_17798.CoupledSigmoid`](Papers/arxiv_2502_17798/CoupledSigmoid.lean) | `tau4DSigmoid`, `delta4DSigmoid`, `symmEq4DSigmoid_stable_iff_repaired`, `symmEq4DSigmoid_saddle`, `symmEq4DSigmoid_fold_condition`, `symmEq4DSigmoid_stable_all_orders`, `symmEq4DSigmoid_stable_all_orders_hurwitz`, `betaStar4DSigmoid_iff`, `betaStar4DSigmoid_iff_of_lower_bound`, `symmEq4DSigmoid_stable_iff_of_mixed_trace`, `betaStar4DSigmoid_zero`, `isCaputoLinearSol_dml4DSigmoidJacobian_tendsto_zero` |
| §5 Sigmoidal Hopf Benchmarks | [`Papers.arxiv_2502_17798.CoupledSigmoidBenchmarks`](Papers/arxiv_2502_17798/CoupledSigmoidBenchmarks.lean) | `paperDefault_dimer_sigmoid_hopf_at_I_0019` |
| §4–§5 Source-Discrepancy Counterexamples | [`Papers.arxiv_2502_17798.ErrataWitnesses`](Papers/arxiv_2502_17798/ErrataWitnesses.lean) | `thmEqStab2D_printed_radicand_neg`, `thmEqStab2D_printed_not_sufficient`, `thmEqStab2D_printed_not_necessary`, `thmEqUnstab2D_branch_counterexample`, `symmEq4DLinear_printed_not_sufficient`, `symmEq4DSigmoid_printed_not_necessary`, `betaStar4DSigmoid_eq_betaStar2D_at_positive_coupling` |
| Package Umbrella | [`Papers.arxiv_2502_17798`](Papers/arxiv_2502_17798/) | Re-exports all eleven modules above |

## Formalization Notes

The items below document mathematical discrepancies verified during the formalization of
[`arXiv:2502.17798`](https://arxiv.org/abs/2502.17798) (*Fractional order induced bifurcations in
Caputo-type denatured Morris-Lecar neurons*, Indranil Ghosh and Hammed Olawale Fatoyinbo,
`2025-02-24`). All counterexamples are formalized on genuine biophysical carriers in
[`ErrataWitnesses.lean`](Papers/arxiv_2502_17798/ErrataWitnesses.lean), and the sharp repaired statements are proved in
[`SingleCell.lean`](Papers/arxiv_2502_17798/SingleCell.lean), [`CoupledLinear.lean`](Papers/arxiv_2502_17798/CoupledLinear.lean), and
[`CoupledSigmoid.lean`](Papers/arxiv_2502_17798/CoupledSigmoid.lean).

### 1. Theorem 4.1 — Sign and Trace Typo (`arXiv:2502.17798`, `main.tex:312-320`)

**Source statement.** Theorem 4.1 asserts that an equilibrium `(x*, y*)` of
(3.1) is asymptotically stable if:
1. $x^*(2 - 3x^*) - \gamma > 0$, and
2. $-\gamma x^*(2 - 3x^*) + \alpha A e^{\alpha x^*} < 2\sqrt{-\gamma - x^*(2 - 3x^*)}\cos(\beta\pi/2)$.

**Discrepancy.** By comparison with Kaslik's planar Matignon criterion (2.6),
condition `(i)` should be the determinant positivity condition $\delta(x^*) = -\gamma x^*(2 - 3x^*)
+ \alpha A e^{\alpha x^*} > 0$, and condition `(ii)` should be the trace bound
$\tau(x^*) = x^*(2 - 3x^*) - \gamma < 2\sqrt{\delta(x^*)}\cos(\beta\pi/2)$. In the printed
text, the positive-trace inequality $\tau(x^*) > 0$ was placed in `(i)`, while $\delta(x^*)$ and
the inverted expression $-\gamma - x^*(2 - 3x^*)$ were swapped into `(ii)`:
- Whenever $\gamma > 0$ and printed `(i)` holds ($x^*(2 - 3x^*) > \gamma$), the printed radicand
  satisfies $-\gamma - x^*(2 - 3x^*) < -2\gamma < 0$, so the square root fails to be real-valued
  (`thmEqStab2D_printed_radicand_neg`).
- Even with real totalization of the square root (or at $\beta = 1$ where $\cos(\pi/2) = 0$),
  printed `(i)` and `(ii)` do not imply stability (`thmEqStab2D_printed_not_sufficient`): for
  `p = ⟨1/1000, 1, 3/10⟩` (`Positive`), `x* = 1/3`, `I = IInf p (1/3)`, and `β = 1`, both
  printed inequalities hold strictly while `delta2D p x* < 0`, so `(x*, y*)` is a Matignon saddle
  and not Lyapunov-stable for `dml2DField p I`.
- Conversely, equilibrium points with negative trace ($\tau(x^*) < 0$, $\delta(x^*) > 0$) are
  asymptotically stable for all $\beta \in [0, 1]$, yet fail printed `(i)` (`thmEqStab2D_printed_not_necessary`,
  witnessed at `DMLParams.paperDefault`, `x* = 0`, `I = 0.0041 / 0.3`).

**Repaired formalization.** `eqStab2D_iff` and `isMatignonStable_of_tau_pos_of_lt_two_sqrt_delta_cos`
in [`SingleCell.lean`](Papers/arxiv_2502_17798/SingleCell.lean).

### 2. Theorem 4.2 — Branch Domain vs. Slope (`arXiv:2502.17798`, `main.tex:326-337`)

**Source statement.** Theorem 4.2 states: *"Suppose $I \in (I_{\rm min}, I_{\rm max})$.
Then this branch of equilibrium points is completely unstable."* In the proof (`main.tex:332-336`),
the text further writes that this implies $\frac{dI_\infty(x^*)}{dx} < 0$, followed by the second-derivative
formula $\frac{\alpha^2 A}{\gamma}e^{\alpha x^*} - 2(1 - 3x^*) < 0$.

**Discrepancy.** As noted in Section 4 (`main.tex:275` and Figure 2(e)), any parameter value
$I \in (I_{\rm min}, I_{\rm max})$ produces three equilibrium points: two outer equilibria
($x_1^* < x_{\rm max}$ and $x_3^* > x_{\rm min}$) with $\frac{dI_\infty}{dx} > 0$, and one middle
equilibrium ($x_2^* \in (x_{\rm max}, x_{\rm min})$) with $\frac{dI_\infty}{dx} < 0$. Only the
middle equilibrium $x^* \in (x_{\rm max}, x_{\rm min})$ has $\delta(x^*) < 0$; the outer equilibria
can be stable. In addition, the inequality displayed at `main.tex:334` is $\frac{d^2 I_\infty}{dx^2} < 0$
rather than $\frac{dI_\infty}{dx} < 0$, which fails on the middle branch near $x_{\rm min}$.

**Counterexample (`thmEqUnstab2D_branch_counterexample`).** Under `DMLParams.paperDefault` and
`I = 0.011` (the exact value in Figure 2(e)), `0.011 ∈ Ioo (IInf p e.xMin) (IInf p e.xMax)`, yet the
left outer equilibrium `u₀` with `u₀ 0 ∈ (-0.03, -0.025)` has `tau2D < 0` and `delta2D > 0`, so it
is Matignon-stable for all `β ∈ [0, 1]` and locally asymptotically stable for `dml2DField` at
`β = 1`. Also, at `x = 1 / 4 ∈ (x_max, x_min)`, `IInf p (1/4) ∈ (I_min, I_max)` and
`IInfDeriv p (1/4) < 0`, while `IInfDeriv2 p (1/4) > 0`.

**Repaired formalization.** `eqUnstab2D_middle_branch` in [`SingleCell.lean`](Papers/arxiv_2502_17798/SingleCell.lean).

### 3. Section 5, Theorem 5.1 (Linear Coupling) — Missing Linear Term (`arXiv:2502.17798`, `main.tex:490-506`)

**Source statement.** Theorem 5.1 (unlabeled in `main.tex`) assumes:
- (i) $-\gamma x^*(2 - 3x^*) > -\alpha A e^{\alpha x^*}$,
- (ii) $-\gamma x^*(2 - 3x^*) < 2\sqrt{-\gamma x^*(2 - 3x^*) + \alpha A e^{\alpha x^*}}\cos(\beta\pi/2)$,
- (iii) $-\gamma x^*(2 - 3x^*) < 2\big[\theta + \sqrt{-\gamma x^*(2 - 3x^*) + \alpha A e^{\alpha x^*} + 2\theta\gamma}\cos(\beta\pi/2)\big]$,

and concludes that $(x^*, y^*, x^*, y^*)$ of (3.2) is asymptotically stable.

**Discrepancy.** As seen in (5.2), $\tau^+(x^*) = x^*(2 - 3x^*) - \gamma$ and
$\tau^-(x^*) = x^*(2 - 3x^*) - \gamma - 2\theta$. The left-hand side $-\gamma x^*(2 - 3x^*)$ in
printed conditions `(ii)` and `(iii)` should be $x^*(2 - 3x^*) - \gamma$.

**Counterexample (`symmEq4DLinear_printed_not_sufficient`).** Under `DMLParams.paperDefault`,
`θ = 0.001 > 0`, `x* = 1/3`, `I = IInf p (1/3)`, and `β = 0.99` (or `β = 1`), `(x*, y*, x*, y*)` is
a symmetric equilibrium satisfying printed `(i)–(iii)` strictly (since `-γ x*(2 - 3 x*) = -0.1 < 0`),
yet `tau4DLinearPlus p x* = 1/30 > 2 √(delta4DLinearPlus p x*) cos (0.99 π / 2)` so the Jacobian
is unstable at both `β = 0.99` and `β = 1`.

**Repaired formalization.** `symmEq4DLinear_stable_repaired` in
[`CoupledLinear.lean`](Papers/arxiv_2502_17798/CoupledLinear.lean).

### 4. Section 5, Sigmoidal Stability `iff` — Omitted `-γ` Term (`arXiv:2502.17798`, `main.tex:678-682`)

**Source statement.** The sigmoidal stability characterization states that $(x^*, y^*, x^*, y^*)$ of
(3.3) is asymptotically stable if and only if:
- (i) $S^\pm(x^*) < \frac{\alpha A e^{\alpha x^*}}{\gamma}$, and
- (ii) $S^\pm(x^*) < 2\sqrt{\alpha A e^{\alpha x^*} - \gamma S^\pm(x^*)}\cos(\beta\pi/2)$.

**Discrepancy.** Because $\tau^\pm(x^*) = S^\pm(x^*) - \gamma$ (equation (5.6)),
condition `(ii)` omits $-\gamma$ on the left-hand side and should read
$S^\pm(x^*) - \gamma < 2\sqrt{\alpha A e^{\alpha x^*} - \gamma S^\pm(x^*)}\cos(\beta\pi/2)$.

**Counterexample (`symmEq4DSigmoid_printed_not_necessary`).** For `p = ⟨1/100, 5, 3/10⟩`
(`Positive`), `σ = 0.001 > 0`, `λ = 10 > 0`, `q = -0.25`, `v_s = 2 > 0.1 = x*`, and
`I = IInfSigmoid p σ λ q v_s 0.1`, the symmetric equilibrium is Matignon-stable for every
`β ∈ [0, 1]`, yet at `β = 1` printed `(ii)` requires `S⁺(0.1) < 0` while `S⁺(0.1) > 0.16`.

**Repaired formalization.** `symmEq4DSigmoid_stable_iff_repaired` in
[`CoupledSigmoid.lean`](Papers/arxiv_2502_17798/CoupledSigmoid.lean).

### 5. Section 5, Sigmoidal `β*` Reduction Remark — Degenerate Positive-Coupling Cancellation (`arXiv:2502.17798`, `main.tex:692`)

**Source statement.** Following (5.7), `main.tex:692` writes that formula
(5.7) *"reduces to (4.14) if and only if $\sigma = 0$"*.

**Discrepancy.** While $\sigma = 0$ is sufficient for `betaStar4DSigmoid` to reduce identically as a
function of all parameters `(x*, v_s, λ, q)` to `betaStar2D`, it is not a pointwise necessary
condition for numerical equality $\beta^*_{\mathrm{chem}} = \beta^*_{\mathrm{2D}}$ when `σ > 0`,
`λ > 0`, and `v_s > x*`. Whenever $\zeta(x^*) = (v_s - x^*) R(x^*)$ (which occurs whenever
$e^{-\lambda(x^* - q)} = \lambda(v_s - x^*) - 1 > 0$), we have $S^+(x^*) = x^*(2 - 3x^*)$ and
$S^-(x^*) < S^+(x^*)$, so the `+` mode dominates the minimum and `betaStar4DSigmoid = betaStar2D`.

**Counterexample (`betaStar4DSigmoid_eq_betaStar2D_at_positive_coupling`).** At
`p = DMLParams.paperDefault`, `x* = 0.4`, `q = 0.4`, `λ = 1 > 0`, `v_s = 2.4 > x*`, `σ = 0.001 > 0`,
and `I = IInfSigmoid p σ λ q v_s 0.4`, `(x*, yInf p x*)` gives a symmetric equilibrium with
`σ > 0` where `betaStar4DSigmoid p σ λ q v_s x* = betaStar2D p x*` holds identically.
