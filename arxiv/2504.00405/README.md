# Formalization of arXiv:2504.00405 — *Adaptive Step Selection for a Filtered Implicit Method*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All mathematical statement discrepancies and minor pseudocode typographical notes found in
`ex_article.tex` (*Adaptive Step Selection for a Filtered Implicit
Method*, Stephen M. McGovern) are documented below with:
(1) exact source location, (2) mathematical explanation of the counterexample, (3) compiling Lean 4
disproofs satisfying all remaining original hypotheses, and (4) sharp amended theorems.

---

### 1. Unrestricted variable-step third-order claim in Proposition 2 (Section 3.2, lines 222–284)

1. **Source location**: `ex_article.tex`, Section 3.2
   (*Adaptive Step Post-filter*), Proposition 2 (lines 222–231), cubic monomial proof
   (lines 233–283), and post-proof order assertion (line 284: *"The adaptive method is third order
   with this choice of $\beta_n$ and the given value of $\alpha_n$ in the previous subsection"*).

2. **Counterexample explanation**:
   In lines 233–283, McGovern eliminates the intermediate Step 2 iterate $y_4^*$ in favor of the
   post-filtered values and solves for $\beta_n = \beta_{n1} / \beta_{n2}$ by requiring exactness
   solely on the single unshifted cubic monomial $y(t) = t^3$ starting at $t_0 = 0$
   ($t_1 = k_0$, $t_2 = k_0 + k_1$, $t_3 = k_0 + k_1 + k_2$, $t_4 = k_0 + k_1 + k_2 + k_3$),
   implicitly assuming that the degree-$\le 2$ exactness already achieved by Step 1 + Step 2
   ($\alpha_n = k_n^2 / (k_{n-1} k_{n-2})$, Proposition 1) is preserved by Step 3
   ($y_{n+1}^{\mathrm{3rd}} = y_{n+1} - \beta_n (\kappa_n - \kappa_{n-1})$).

   However, on the quadratic polynomial $y(t) = t^2$, the Guzel–Layton discrete curvature satisfies
   $\kappa_n(t^2) = 2 k_{n-1} k_n$ (`discreteCurvature_sq`), so the curvature difference subtracted
   in Step 3 is
   $$\kappa_n(t^2) - \kappa_{n-1}(t^2) = 2 k_{n-1} (k_n - k_{n-2})$$
   (`discreteCurvature_sub_sq`). Whenever $k_{n-2} \ne k_n$, this quadratic curvature difference is
   nonzero, causing two distinct failures of unrestricted Proposition 2 on strictly positive step
   sizes:
   - **Zero-denominator pole on positive steps ($k_{n-2} > k_n$)**: Because the proof only tested
     $y(t) = t^3$ rather than all shifted cubics $(t - c)^3$, the denominator $\beta_{n2}$ retains a
     spurious time-origin-dependent term $6 k_{n-1} k_{n-3} (k_{n-2} - k_n)(k_{n-1} + k_n)$ and can
     vanish on strictly positive step sizes while $\beta_{n1} \ne 0$. Explicitly, for
     $(k_{n-3}, k_{n-2}, k_{n-1}, k_n) = (5, 6, 3, 3)$, all four steps are strictly positive,
     $\beta_{n2}(5, 6, 3, 3) = 0$, and $\beta_{n1}(6, 3, 3) = -972 \ne 0$.
   - **Breakdown of quadratic exactness and $\Theta(h^2)$ local error ($k_{n-2} \ne k_n$)**:
     Because Step 1 + Step 2 is already exact on quadratics, Step 3 introduces a quadratic error
     $-2 \beta_n k_{n-1} (k_n - k_{n-2})$ on $y(t) = t^2$. Choosing $\beta_n = 0$ preserves
     quadratics but leaves the nonzero Step 2 cubic error $-\frac{1}{6} k_n (k_n + k_{n-1})
     (k_n + k_{n-1} + k_{n-2}) y'''$, whereas any $\beta_n \ne 0$ destroys quadratic exactness when
     $k_{n-2} \ne k_n$; hence *no* scalar $\beta_n \in \mathbb{R}$ makes Step 1–3 exact on
     polynomials of degree $\le 3$ when $k_{n-2} \ne k_n$. Concretely, on the halving-and-doubling
     step tuple $(k_{n-3}, k_{n-2}, k_{n-1}, k_n) = (h, h, h, 2h)$ ($h > 0$) produced immediately
     after a step-doubling event in Algorithm 1, for the smooth autonomous-equivalent quadratic IVP
     $y'(t) = 2t$, $y(t) = t^2$, we have $\beta_{n2}(h, h, h, 2h) = -104 h^4 \ne 0$,
     $\beta_n(h, h, h, 2h) = \frac{21}{26}$, exact Step 2 iterate $y_{n+1}^{\mathrm{2nd}} = t_{n+1}^2$,
     and exact post-filtered error
     $$y_{n+1}^{\mathrm{3rd}} - y(t_{n+1}) = -\frac{21}{13} h^2,$$
     while the step-eliminated multistep residual equals $+\frac{7}{2} h^2$. Since $h^2$ cannot be
     bounded by $C (4h)^4 = 256 C h^4$ (or $C (4h)^3 = 64 C h^3$) as $h \to 0^+$, unrestricted
     third-order local accuracy fails under both the one-step and step-eliminated multistep
     formulations.

   Conversely, under the step-symmetry condition $k_{n-2} = k_n$ (which includes constant steps
   $k_{n-3} = k_{n-2} = k_{n-1} = k_n = k$ as well as alternating step sequences $(k_a, k_b, k_a)$),
   the spurious $k_{n-3}$ term vanishes identically, $\beta_{n2} = -2 k_{n-1} k_n (k_{n-1}^2 +
   5 k_{n-1} k_n + 5 k_n^2) < 0$ is strictly negative for all $k_{n-1}, k_n > 0$, $\kappa_n(t^2) -
   \kappa_{n-1}(t^2) = 0$, both the one-step operator and the step-eliminated multistep defect vanish
   on all polynomials of degree $\le 3$ regardless of time origin, and the full nonlinear Banach-space
   method achieves $O((2 k_n + k_{n-1})^4)$ local error. (McGovern's algebraic derivation on the
   unshifted cubic $y(t) = t^3$ starting at $t_0 = 0$ is itself algebraically correct and is
   formalized verbatim in `postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`.)

3. **Compiling Lean counterexamples** (`Papers/arxiv_2504_00405/AdaptivePostFilter.lean`):
   - `Papers.arxiv_2504_00405.adaptiveBetaDenom_five_six_three_three`
   - `Papers.arxiv_2504_00405.exists_pos_steps_adaptiveBetaDenom_eq_zero`
   - `Papers.arxiv_2504_00405.filteredIE23IdealStep_sq_sub_eq`
   - `Papers.arxiv_2504_00405.not_exists_beta_poly_degree_le_three_of_ne`
   - `Papers.arxiv_2504_00405.postFilter_doubling_step_sq_sub_eq`
   - `Papers.arxiv_2504_00405.not_exists_order_three_bound_doubling_step`
   - `Papers.arxiv_2504_00405.postFilteredMultistepDefect_doubling_step_sq_eq`
   - `Papers.arxiv_2504_00405.not_exists_multistep_order_three_bound_doubling_step`

4. **Sharp amended theorems & faithful source-derivation theorems**
   (`Papers/arxiv_2504_00405/AdaptivePostFilter.lean`):
   - `Papers.arxiv_2504_00405.postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`
     (exact algebraic equivalence of McGovern's lines 258–275 derivation on $y(t) = t^3$)
   - `Papers.arxiv_2504_00405.adaptiveBetaDenom_neg_of_eq`
   - `Papers.arxiv_2504_00405.adaptiveBeta_pos_of_eq`
   - `Papers.arxiv_2504_00405.adaptiveBeta_lt_adaptiveAlpha_of_eq`
   - `Papers.arxiv_2504_00405.filteredIE23IdealStep_poly_degree_le_three_iff`
     (sharp `iff`: degree-$\le 3$ exactness holds **if and only if** $k_{n-2} = k_n$ and
     $\beta_n = \mathrm{adaptiveBeta}\, k_{n-3}\, k_{n-2}\, k_{n-1}\, k_n$)
   - `Papers.arxiv_2504_00405.postFilteredMultistepDefect_poly_degree_le_three_of_eq`
   - `Papers.arxiv_2504_00405.norm_filteredIE23IdealStep_sub_le_exact`
   - `Papers.arxiv_2504_00405.norm_filteredIE23IdealStep_sub_le`
   - `Papers.arxiv_2504_00405.norm_postFilter_isImplicitEulerStep_sub_le`
   - `Papers.arxiv_2504_00405.existsUnique_filteredIE23_step_of_eq`

---

### 2. Minor pseudocode typographical slips in Algorithm 1 (Section 4, lines 322, 331, 334)

- **Source location**: `ex_article.tex`, Section 4,
  Algorithm 1 (*Halving and Doubling Adaptive Time Step*), lines 322,
  331, and 334.
- **Note**: Line 322 omits a comma in `f(t_{n+1} y_{n+1})` for `f(t_{n+1}, y_{n+1})` (compare
  lines 68, 78, 124, 155, 218); line 331 prints `$k_n = k_2 \cdot 2$` in the doubling branch
  `EST < TOL * k_n / 2^5` where `$k_n = k_n \cdot 2$` (`2 * k_n`) is intended by the algorithm
  title and Section 1/4 prose (*"halving and doubling"*); and line 334 writes `Continue` in the
  `ELSE` branch (`TOL * k_n / 2^5 ≤ EST ≤ TOL * k_n`) where the trial step is accepted without
  modifying $k_n$ and exits the inner trial loop to line 337 (`Append t, y, e values`). These are
  modeled faithfully by `StepControlAction.{halve, acceptDouble, acceptKeep}`,
  `StepControlAction.nextStep`, and `stepControlAction` in
  `Papers/arxiv_2504_00405/AdaptiveController.lean`. Notice also that unconditional termination of
  the inner halving loop (`exists_halvedStep_accepted`, `exists_first_halvedStep_accepted`) holds for
  *arbitrary* positive history steps $(k_{n-3}, k_{n-2}, k_{n-1})$ without requiring $k_{n-2} = k_n$,
  because $\lim_{k \to 0^+} \beta_{n2}(k_{n-3}, k_{n-2}, k_{n-1}, k) = 2 k_{n-1}^2 k_{n-2}
  (2 k_{n-2} + k_{n-1} + 3 k_{n-3}) > 0$ (`adaptiveBetaDenom_zero_right_pos`) while
  $\beta_{n1}(k_{n-2}, k_{n-1}, k) = O(k^2)$, forcing $\mathrm{EST}(k) / k \to 0$ as $k \to 0^+$.

## Source & Attribution

- **Title**: *Adaptive Step Selection for a Filtered Implicit Method*
- **Author(s)**: Stephen M. McGovern
- **Copyright**: Copyright © 2025 Stephen M. McGovern (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00405 (`arXiv:2504.00405v1`); DOI: https://doi.org/10.1007/s10915-025-02861-w; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

- **Source TeX**: `ex_article.tex`
- **Root module**: `Papers/arxiv_2504_00405.lean` (namespace `Papers.arxiv_2504_00405`)
- **Reused `PaperLib` & `Mathlib` foundations**:
  - `PaperLib.NumericalAnalysis.TimeIntegration.Multistep.{Basic,Dahlquist}` (`LinearMultistep`, `multistepDefect`, `errorConstant`, `IsConsistentOfOrder`, `SatisfiesDahlquistRootCondition`, `IsZeroStable`, `IsMultistepAStable`, `stabilityPoly`)
  - `PaperLib.NumericalAnalysis.FiniteDifference.Stencil`
  - `Mathlib` Banach-space calculus (`taylorWithinEval`, `taylor_mean_remainder_bound`), contracting fixed-point solver (`ContractingWith`), Lagrange interpolation (`Lagrange.interpolate`), `EuclideanSpace ℝ (Fin n)`, and irrationality of $\pi$ (`irrational_pi`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Mathematical Overview & Highlights

1. **Discrete Curvature, Filtering Operators, and Constant-Step Methods (`CurvatureAndFilters.lean`)**:
   - Formalizes the three-node quadratic Lagrange interpolant `quadraticLagrange`, its exact second derivative `iteratedDeriv_two_quadraticLagrange_steps_eq`, Guzel–Layton discrete curvature `discreteCurvature` on arbitrary real modules, the scalar bridge `discreteCurvature_real_eq_mul_iteratedDeriv_two`, and constant-step reductions (`discreteCurvature_const_step`, `discreteCurvature_sub_const_step`).
   - Formalizes variable-step `preFilter`, `IsImplicitEulerStep`, Banach fixed-point existence/uniqueness `existsUnique_isImplicitEulerStep` & `implicitEulerSolve` on arbitrary real Banach spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`, zero `[FiniteDimensional]` restriction), nonlinear step perturbation bound `norm_sub_of_isImplicitEulerStep`, `postFilter`, and embedded error estimator `errorEstimator`.
   - Models the constant-step methods `iePre2` and `iePrePost3` on `LinearMultistep 3`, proving exact order-$2$ consistency ($C_3 = -5/6 \ne 0$), Dahlquist root condition, zero-stability, `A`-stability, and `L`-stability (`isLStable_iePre2`) for `iePre2`; exact order-$3$ consistency ($C_4 = -13/22 \ne 0$), zero-stability, unit-circle boundary witness (`iePrePost3_boundary_witness`), and loss of `A`-stability (`not_isMultistepAStable_iePrePost3`) for `iePrePost3`; and the step-elimination bridges (`multistepDefect_iePrePost3_eq_of_postFilter`, `multistepDefect_iePrePost3_linear_eq_zero`).

2. **Adaptive Step Pre-Filter — Proposition 1 (`AdaptivePreFilter.lean`)**:
   - Formalizes `adaptiveAlpha` ($\alpha_n = k_n^2 / (k_{n-1} k_{n-2})$), `preFilteredDefect`, its variable-step multistep expansion `preFilteredDefect_eq_multistep`, and the Taylor coefficients around $t_{n+1}$ (`preFilter_taylorCoeff_zero`, `preFilter_taylorCoeff_one`, `preFilterTaylorCoeffTwo_eq_zero_iff`).
   - Proves the sharp bidirectional characterization `preFilteredDefect_poly_degree_le_two_eq_zero_iff` (degree-$\le 2$ polynomial exactness holds **iff** $\alpha_n = k_n^2 / (k_{n-1} k_{n-2})$), strict negative cubic residual `preFilteredDefect_adaptiveAlpha_centered_cube_lt_zero`, and $C^3$ Banach-space local truncation and nonlinear one-step $O((k_n + k_{n-1} + k_{n-2})^3)$ error bounds (`norm_preFilteredDefect_adaptiveAlpha_le`, `norm_sub_isImplicitEulerStep_adaptiveAlpha_le`, `existsUnique_isImplicitEulerStep_adaptiveAlpha`).

3. **Adaptive Step Post-Filter — Proposition 2, Lemma 3.1, and Statement Repair (`AdaptivePostFilter.lean`)**:
   - Formalizes `adaptiveBetaNum` ($\beta_{n1}$), `adaptiveBetaDenom` ($\beta_{n2}$), `adaptiveBeta` ($\beta_n = \beta_{n1}/\beta_{n2}$), the constant-step reduction $\beta_n(k, k, k, k) = 5/11$ (`adaptiveBeta_const_step`), step-elimination `postFilterInv`, `postFilteredMultistepDefect`, and McGovern's exact algebraic derivation on $y(t) = t^3$ starting at $t_0 = 0$ (`postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`).
   - Documents and proves compiling counterexamples refuting unrestricted variable-step third-order accuracy when $k_{n-2} \ne k_n$ (`exists_pos_steps_adaptiveBetaDenom_eq_zero` at $(5, 6, 3, 3)$, `not_exists_beta_poly_degree_le_three_of_ne`, `not_exists_order_three_bound_doubling_step`, `not_exists_multistep_order_three_bound_doubling_step`), and proves the sharp repaired $k_{n-2} = k_n$ theory (`filteredIE23IdealStep_poly_degree_le_three_iff`, `postFilteredMultistepDefect_poly_degree_le_three_of_eq`, `norm_postFilter_isImplicitEulerStep_sub_le`, `existsUnique_filteredIE23_step_of_eq`).

4. **Halving-and-Doubling Adaptive Controller & Estimator Fidelity (`AdaptiveController.lean`)**:
   - Formalizes Algorithm 1 (`StepControlAction`, `stepControlAction`, `halvedStep`), proving unconditional finite-halving inner-loop termination on arbitrary real Banach spaces for *arbitrary* positive history steps $(k_{n-3}, k_{n-2}, k_{n-1})$ (`eventually_halvedStep_accepted`, `exists_halvedStep_accepted`, `exists_halvedStep_accepted_of_continuousOn`, `exists_first_halvedStep_accepted`), asymptotic $O((2 k_n + k_{n-1})^4)$ estimator fidelity (`abs_norm_sub_errorEstimator_filteredIE23_le`, `norm_sub_le_tol_mul_add_of_isAccepted`), and a concrete joint intended-domain witness on `EuclideanSpace ℝ (Fin 4)` along the non-periodic trajectory `quasiPeriodicCurve` at non-constant alternating steps $(2h, 5h, 3h, 5h)$ (`quasiPeriodic_joint_intended_domain_witness`).

5. **Numerical Benchmark ODE Problems (`Benchmarks.lean`)**:
   - Formalizes all four Section 5 benchmark ODEs: Section 5.1 scalar model IVP $y' = \lambda y$ (`eq_modelProblemSol_iff`), Section 5.2 4th-order quasi-periodic IVP $x'''' + (\pi^2 + 1)x'' + \pi^2 x = 0$ on `ℝ` and `EuclideanSpace ℝ (Fin 4)` with strict non-periodicity (`quasiPeriodicSol_ode`, `hasDerivAt_quasiPeriodicCurve`, `not_periodic_quasiPeriodicSol`), Section 5.3 stiff nonautonomous IVP $y' = (\gamma - 2t)y$ (`eq_nonautoModelSol_iff`), and Section 5.4 van der Pol oscillator on `EuclideanSpace ℝ (Fin 2)` with bidirectional planar Liénard equivalence and verification of all classical Liénard limit-cycle hypotheses for every $\mu > 0$ at threshold $a = \sqrt{3}$ (`isVanDerPolSolution_iff_exists_lienard`, `satisfiesLienardHypotheses_vanDerPol`, `vanDerPolLienardField_eq_zero_iff`).

## Source-to-Lean Correspondence

| Paper Item (`ex_article.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (lines 65–90): constant-step `IE-Pre-2` & `IE-Pre-Post-3`, variable-step `Filtered-IE23` operators, error estimator `EST` | `CurvatureAndFilters.lean`, `AdaptiveController.lean` | `iePre2`, `isConsistentOfOrder_iePre2`, `isZeroStable_iePre2`, `isMultistepAStable_iePre2`, `isLStable_iePre2`, `iePrePost3`, `isConsistentOfOrder_iePrePost3`, `isZeroStable_iePrePost3`, `not_isMultistepAStable_iePrePost3`, `preFilter`, `IsImplicitEulerStep`, `implicitEulerSolve`, `postFilter`, `errorEstimator`, `abs_norm_sub_errorEstimator_filteredIE23_le` |
| Sec. 2 (lines 97–136): quadratic Lagrange interpolant $\phi(t)$, $\phi''(t)$, Guzel–Layton discrete curvature $\kappa_n$, constant-step reductions | `CurvatureAndFilters.lean` | `quadraticLagrange`, `eval_quadraticLagrange_eq`, `iteratedDeriv_two_quadraticLagrange_eq`, `iteratedDeriv_two_quadraticLagrange_steps_eq`, `discreteCurvature`, `discreteCurvature_real_eq_mul_iteratedDeriv_two`, `discreteCurvature_const_step`, `discreteCurvature_sub_const_step` |
| Sec. 3.1 (Proposition 1 & Taylor proof, lines 143–211): $\alpha_n = k_n^2 / (k_{n-1} k_{n-2})$, multistep form, second-order local accuracy, constant-step reduction $\alpha_n = 1$ | `AdaptivePreFilter.lean` | `adaptiveAlpha`, `adaptiveAlpha_const_step`, `preFilteredDefect`, `preFilteredDefect_eq_multistep`, `preFilter_taylorCoeff_zero`, `preFilter_taylorCoeff_one`, `preFilterTaylorCoeffTwo_eq_zero_iff`, `preFilteredDefect_poly_degree_le_two_eq_zero_iff`, `norm_preFilteredDefect_adaptiveAlpha_le`, `norm_sub_isImplicitEulerStep_adaptiveAlpha_le`, `existsUnique_isImplicitEulerStep_adaptiveAlpha` |
| Sec. 3.2 (Proposition 2, cubic derivation, & Lemma 3.1, lines 212–298): $\beta_n = \beta_{n1}/\beta_{n2}$, step elimination, constant-step reduction $\beta_n = 5/11$, formalization notes disproofs & repaired $k_{n-2} = k_n$ order-3 theory | `AdaptivePostFilter.lean` | `adaptiveBetaNum`, `adaptiveBetaDenom`, `adaptiveBeta`, `adaptiveBeta_const_step`, `postFilterInv`, `postFilteredMultistepDefect`, `postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`, `exists_pos_steps_adaptiveBetaDenom_eq_zero`, `not_exists_beta_poly_degree_le_three_of_ne`, `not_exists_order_three_bound_doubling_step`, `filteredIE23IdealStep_poly_degree_le_three_iff`, `norm_postFilter_isImplicitEulerStep_sub_le`, `existsUnique_filteredIE23_step_of_eq` |
| Sec. 4 (Algorithm 1, lines 300–343): halving-and-doubling controller, inner-loop termination, joint benchmark witness | `AdaptiveController.lean` | `StepControlAction`, `stepControlAction`, `isAccepted_stepControlAction_iff`, `halvedStep`, `tendsto_adaptiveBeta_div_zero`, `eventually_halvedStep_accepted`, `exists_halvedStep_accepted`, `exists_first_halvedStep_accepted`, `norm_sub_le_tol_mul_add_of_isAccepted`, `quasiPeriodic_joint_intended_domain_witness` |
| Sec. 5.1–5.4 (lines 346–535): model problem, quasi-periodic 4th-order ODE, nonautonomous stiff analog, van der Pol oscillator & Liénard hypotheses | `Benchmarks.lean` | `modelProblemRHS`, `modelProblemSol`, `eq_modelProblemSol_iff`, `quasiPeriodicSol`, `quasiPeriodicSol_ode`, `quasiPeriodicVecField`, `quasiPeriodicCurve`, `not_periodic_quasiPeriodicSol`, `nonautoModelRHS`, `nonautoModelSol`, `eq_nonautoModelSol_iff`, `IsVanDerPolSolution`, `vanDerPolLienardField`, `isVanDerPolSolution_iff_exists_lienard`, `SatisfiesLienardHypotheses`, `satisfiesLienardHypotheses_vanDerPol` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2504_00405/CurvatureAndFilters.lean` | 1,279 |
| `Papers/arxiv_2504_00405/AdaptivePreFilter.lean` | 962 |
| `Papers/arxiv_2504_00405/AdaptivePostFilter.lean` | 1,478 |
| `Papers/arxiv_2504_00405/AdaptiveController.lean` | 1,006 |
| `Papers/arxiv_2504_00405/Benchmarks.lean` | 910 |
| `Papers/arxiv_2504_00405.lean` | 119 |
| **Total (`Papers/arxiv_2504_00405*`)** | **5,754** |
