# Solving the Riccati Equation (`arXiv:2502.20688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Everardo Rivera-Oliva, *"Solving the Riccati Equation"* (`arXiv:2502.20688v1`).

## Formalization Notes

Formalization notes for Everardo Rivera-Oliva, *"Solving the Riccati Equation"* (`main.tex`, `arXiv:2502.20688v1`). All four statement discrepancies below are accompanied by compiling Lean 4 counterexamples in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean) and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statements with Verified Counterexamples

#### 1.1 `β(x) = 0` in Example 1 `(a4)` and Example 2 `(a11)` (`main.tex` lines 336–338, 367–369)

- **Source statement**: After finding `p(x) = 0` in Example 1 (`(a3)`) and Example 2 (`(a10)`), Eqs. `(a4)` and `(a11)` state `β(x) = 0`.
- **Discrepancy & repair**: Under both Eq. `(2.1.14)` (`β(x) = exp(∫₀^x p(t)/2 dt)`) and Eq. `(Riccati 5)` (`β(x) = exp(-½ ∫₀^x q₁(t) dt) / √(q₂(x))`), `p(x) = 0` yields `β(x) = exp(0) = 1 ≠ 0` everywhere (for Example 2, both `exp(∫₁^x 0 dt) = 1` and `exp(-½ sin x) / √(exp(-sin x)) = 1` hold on all of `ℝ`). Moreover, `β = 0` would render `β' / β` in `(R6)` undefined, whereas `(a7)` and `(a14)` use `β' / β = 0`, matching `β = 1`.
- **Lean verification**: `ex1_beta_eq_one`, `ex2_beta_eq_one`, and `erratum_a4_and_a11_beta_ne_zero` in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean).

#### 1.2 Sign discrepancy and missing differential in `(extra1)` (`main.tex` lines 232–237)

- **Source statement**: Eq. `(extra1)` gives the explicit general solution to `y'' + p y' + q y = f` with `τ[e^{-∫₀^t (t - t')(-q(t') + ½ p'(t') + p(t')²/4) dt'}]²` in the denominators of both the `C₁` term and the `f` term, and omits `dt'` inside the inner `f`-integral numerator.
- **Discrepancy & repair**: By Eq. `(2.1.13)`, the denominator in both terms is `α(t)²`, where `α(t)` is the Volterra series for `+h(t')` (`h = -q + ½ p' + p²/4`), not `-h` or `α(t)⁻¹`. Taking `p = 0, q = -1, f = 0, C₁ = 1, C₂ = 0` on `y'' - y = 0`:
  - Interpreting the negative sign as negating `h` yields `y₁(x) = cosh(x) tan(x)` on `(-π/2, π/2)`, which satisfies `(y₁'' - y₁)(π/4) ≠ 0`;
  - Interpreting the negative sign as taking `α(t)⁻¹` yields `y₂(x) = cosh(x) ∫₀^x cosh(t)² dt`, which satisfies `(y₂'' - y₂)(1) ≠ 0`;
  - With the repaired `+` exponent (positive `α(t)²` denominator and explicit `dt'`), the formula evaluates to `sinh(x)`, solving `y'' - y = 0` globally on `ℝ`.
- **Lean verification**: `erratum_extra1_neg_sign_counterexample` in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean); repaired general solution theorem `isSecondOrderLinearSolOn_explicitVolterraGeneralSol` in [`VolterraSeries.lean`](Papers/arxiv_2502_20688/VolterraSeries.lean).

#### 1.3 Omitted factor `h(t₄)` in `(2.1.21)` (`main.tex` lines 190–192)

- **Source statement**: Substituting `(2.1.20)` once into itself, Eq. `(2.1.21)` writes
  `α(x) = 1 + ∫₀^x ∫₀^{t₁} h(t₂) dt₂ dt₁ + ∫₀^x ∫₀^{t₁} ∫₀^{t₂} ∫₀^{t₃} h(t₂) α(t₄) dt₄ dt₃ dt₂ dt₁`.
- **Discrepancy & repair**: Since `(2.1.20)` has integrand `h(t₄) α(t₄)`, the four-fold integrand is `h(t₂) h(t₄) α(t₄)` (which also matches Eq. `(2.1.22)`). For `h ≡ 2` and `α(x) = cosh(√2 x)` at `x = 1`, the printed expression strictly underestimates `α(1)` by at least `1/12`.
- **Lean verification**: `erratum_2_1_21_missing_h_t4` in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean); repaired recursion `alpha_integralEq_one_step` in [`VolterraSeries.lean`](Papers/arxiv_2502_20688/VolterraSeries.lean).

#### 1.4 Univariate exponential notation in `(2.1.29)`–`(extra)` and `(R11)`–`(R14)` (`main.tex` lines 218–229, 298–319)

- **Source statement**: Eq. `(2.1.29)` defines a single-argument function `H(t_n) = (t_{n-1} - t_n) h(t_n)`, and `(extra)` writes `α(x) = τ[exp(∫₀^x H(t) dt)]` (repeated in `(R12)`–`(R14)`).
- **Discrepancy & repair**: The true Volterra Neumann series `(2.1.28)` uses the bivariate kernel `K(t, s) = (t - s) h(s)` (`volterraSecondOrderKernel`), which does not reduce to a scalar exponential of a univariate integral `exp(∫₀^x (x - t) h(t) dt)`. For `h ≡ 1` at `x = 1`, the Volterra series gives `alphaVolterraSeries (fun _ ↦ 1) 1 = cosh 1`, whereas the literal scalar exponential evaluates to `exp(1/2) > cosh 1`.
- **Lean verification**: `erratum_extra_univariate_exp_ne_alpha` in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean); faithful bivariate kernel `volterraSecondOrderKernel` and convergent series `alphaVolterraSeries` in [`VolterraSeries.lean`](Papers/arxiv_2502_20688/VolterraSeries.lean).

### 2. Notation and Normalization Notes

- **Normalization in `(Riccati 5)` (`main.tex` lines 291–293)**: Substituting `p = -q₁ - (ln q₂)'` into `(2.1.14)` (`exp(∫_{x₀}^x p(t)/2 dt)`) produces `√(q₂(x₀)) * exp(-½ ∫_{x₀}^x q₁(t) dt) / √(q₂(x))`, differing from `(Riccati 5)` by the nonzero constant factor `√(q₂(x₀))` (`betaFactor_riccatiToSecondOrderP_eq` in [`RiccatiExplicit.lean`](Papers/arxiv_2502_20688/RiccatiExplicit.lean)). Since the integrating-factor pair equations `(2.1.7)`–`(2.1.8)` are homogeneous in `β`, this constant cancels in `β'/β` and in all Riccati solution formulas.
- **Integration variable typo in `(R11)` (`main.tex` lines 299–300)**: Inside the `x'`-kernel for `H`, Eq. `(R11)` prints `d² ln q₂ / dx²` instead of `d² ln q₂ / dx'²` (matched by `(R10)` and `(R12)` using the integration variable `t`); formalized using `riccatiAuxiliaryH` in [`RiccatiExplicit.lean`](Papers/arxiv_2502_20688/RiccatiExplicit.lean).
- **Connected-component basepoints in Example 2 (`main.tex` lines 359–388)**: Because `q₀(x) = -(2/x²) exp(sin x)` is singular at `x = 0` and `α(x)⁻² = x⁻⁴` is not integrable at `0`, the quadrature integral `∫ α⁻²` in `(R6)` requires nonzero basepoints on the two connected components `(0, ∞)` (basepoint `1`, integration constant `C - 1/3`) and `(-∞, 0)` (basepoint `-1`, integration constant `C + 1/3`); formalized in `ex2_quadrature_eq` and `ex2_quadrature_eq_neg` in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean).

## Source & Attribution

- **Title**: *Solving the Riccati Equation*
- **Author(s)**: Everardo Rivera-Oliva
- **Copyright**: Copyright © 2025 Everardo Rivera-Oliva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20688 (`arXiv:2502.20688v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions and theorems live inside `namespace Papers.arxiv_2502_20688`, built on `ODE.IsSecondOrderLinearSolOn` / `ODE.IsRiccatiSolOn` (`PaperLib.Analysis.ODE.{LinearScalar,Riccati}`) and `MeasureTheory.volterraOp` / `MeasureTheory.iteratedVolterraOp` (`PaperLib.Analysis.IntegralEquation.Volterra`). Every formalized claim is proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

- **Section 2**: Heuristic review of the recursive substitution idea; contains no formal theorems or lemmas.
- **Section 3 & Section 4**: Formalized in full across five modules, on open intervals `J ⊆ ℝ` with standard `C²`/`C¹` regularity and nonvanishing/positivity assumptions (`q₂ > 0` for `ln q₂` and `√q₂`, nonvanishing integrating factors `α, β`, and nonvanishing quadrature denominators).
- **Source repairs**: Four statement discrepancies in `arXiv:2502.20688v1`—namely `(a4)`/`(a11)` (`β = 0`), `(extra1)` (sign in denominator exponent and missing `dt'`), `(2.1.21)` (missing `h(t₄)`), and `(2.1.29)`/`(extra)`/`(R11)`–`(R14)` (univariate notation for the bivariate Volterra Neumann series)—are amended in the theorem statements and backed by compiling Lean counterexamples; see `## Formalization Notes`.
- **Regularity & domain notes**: In Example 1 `(a6)`–`(a8)`, the Volterra series with `α(0) = 1, α'(0) = 0` evaluates to `cosh(√λ x)` (`ex1_alphaVolterraSeries_eq`), while the exponential fundamental solution `exp(√λ x)` used in `(a6)` satisfies the same normal-form ODE and recursive integrating-factor pair conditions (`ex1_alpha_sol`). In Example 2 (Eqs. `(a9)`–`(a14)` and its general-solution equation), `q₀(x)` has a pole at `x = 0` and `α(x)⁻²` is not integrable across `0`, so the quadrature term `y_q` is identified separately on `(0, ∞)` (basepoint `1`, constant `C - 1/3`) and `(-∞, 0)` (basepoint `-1`, constant `C + 1/3`).

## Module Map

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2502_20688.lean`](Papers/arxiv_2502_20688/) | Root export umbrella | Publicly imports all five paper modules |
| [`SecondOrderIntegratingFactor.lean`](Papers/arxiv_2502_20688/SecondOrderIntegratingFactor.lean) | Section 3, `(2.1.1)`–`(2.1.18)` | `IsRecursiveIntegratingPairOn`, `integratingFirstIntegral`, `secondOrderGeneralSol`, `betaFactor`, `riccatiAuxKernel`, `isSecondOrderLinearSolOn_iff_exists_secondOrderGeneralSol`, `isRecursiveIntegratingPairOn_betaFactor_iff` |
| [`VolterraSeries.lean`](Papers/arxiv_2502_20688/VolterraSeries.lean) | Section 3, `(2.1.19)`–`(extra1)` | `volterraSecondOrderKernel`, `doubleIntegralIter`, `alphaVolterraSeries`, `isSecondOrderLinearSolOn_alphaVolterraSeries`, `eq_alphaVolterraSeries_of_isSecondOrderLinearSolOn`, `isSecondOrderLinearSolOn_explicitVolterraGeneralSol` |
| [`RiccatiTransformation.lean`](Papers/arxiv_2502_20688/RiccatiTransformation.lean) | Section 4, `(Riccati 1)`–`(R6)` | `riccatiToSecondOrderP`, `riccatiToSecondOrderQ`, `riccatiFromSecondOrder`, `isRiccatiSolOn_riccatiFromSecondOrder`, `riccatiParticularSol`, `riccatiQuadratureSol`, `riccatiGeneralSol`, `isRiccatiSolOn_iff_eqOn_particular_or_general` |
| [`RiccatiExplicit.lean`](Papers/arxiv_2502_20688/RiccatiExplicit.lean) | Section 4, `(Riccati 5)`, `(R10)`–`(R14)` | `riccatiBeta`, `betaFactor_riccatiToSecondOrderP_eq`, `riccatiAuxiliaryH`, `riccatiExplicitParticularSol`, `riccatiExplicitQuadratureSol`, `riccatiExplicitGeneralSol`, `eqOn_riccatiExplicit_of_isRiccatiSolOn`, `exists_isRiccatiSolOn_riccatiExplicit_nhds_zero` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2502_20688/ExamplesAndErrata.lean) | Section 4 Examples 1–2 (Eqs. `(a1)`–`(a14)` and final general-solution equation) & formalization notes counterexamples | `isRiccatiSol_ex1Yp`, `isRiccatiSolOn_ex1Sol`, `isRiccatiSolOn_ex2Yp`, `isRiccatiSolOn_ex2Sol`, `exists_ex1_and_ex2_nonempty_solution_witness`, `erratum_a4_and_a11_beta_ne_zero`, `erratum_extra1_neg_sign_counterexample`, `erratum_2_1_21_missing_h_t4`, `erratum_extra_univariate_exp_ne_alpha` |
