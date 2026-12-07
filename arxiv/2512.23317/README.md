# Essential Convergence Rates of Continuous-Time Models for Optimization Methods (`arXiv:2512.23317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kansei Ushiyama, Shun Sato, and Takayasu Matsuo, *"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"* (`arXiv:2512.23317v1`, `arxiv.tex`).

## Source & Attribution

- **Title**: *Essential Convergence Rates of Continuous-Time Models for Optimization Methods*
- **Author(s)**: Kansei Ushiyama, Shun Sato, Takayasu Matsuo
- **Copyright**: Copyright © 2025 Kansei Ushiyama, Shun Sato, Takayasu Matsuo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23317 (`arXiv:2512.23317v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are formalized inside `namespace Papers.arxiv_2512_23317` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled definition, lemma, proposition, theorem, remark, example, and appendix construction in `arxiv.tex` (`1,292` compiled lines, zero figures) is verified in Lean.

Where the literal compiled source exhibits statement, formula, or proof discrepancies under its stated hypotheses, this repository includes both explicit counterexample theorems (under standard Lean axioms) and sharp repaired theorems; see [Formalization Notes](#formalization-notes) for details. Qualitative prose remarks regarding Armijo line-search numerical experiments (`arxiv.tex` L1037) and general conclusions (`arxiv.tex` Section 5.3 & Section 6) lie outside formal theorem statements; all analytical statements in Section 5.1 and Section 5.2 are formalized.

## Module Map

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2512_23317.Defs` | Sections 2.1, 2.2, 3 | `linearSpectralRadius`, `vecFieldJacobian`, `vecFieldSpectralRadius`, `stabilityRadius`, `SmoothStronglyConvex`, `IsTimeRescaling`, `rescaledVecField`, `TimeRescalingEquiv`, `IsOdeSolution`, `IsWellPosedOn`, `convergingDomain`, `IsEssentialDynamics`, `IsWorstCaseRate`, `essentialRate` |
| `Papers.arxiv_2512_23317.SpectralBlocks` | Sections 4, 5 (Hessian spectrum & $2\times 2$ block ODEs) | `hessianOperator_rayleigh_bounds`, `mem_complexifiedSpectrum_hessianOperator_mem_Icc`, `quadObj`, `blockTwoOp`, `mem_complexifiedSpectrum_blockTwoOp_iff`, `norm_le_of_nag_quadratic`, `norm_le_of_nags_quadratic`, `norm_eq_of_agmsc_quadratic`, `norm_le_of_tmm_quadratic` |
| `Papers.arxiv_2512_23317.WellDefinedness` | Section 3 (`\label{prop:welldef}`, Remark L499–508) | `prop_welldef_counterexample`, `rescaling_deriv_tendsto`, `prop_welldef_repaired_transported`, `tightWorstCaseRate`, `prop_welldef_repaired_tight_sup`, `poly_exponent_unique_of_essential_equiv`, `exp_exponent_unique_of_essential_equiv`, `rem_welldef_sharpness_a_lt_one`, `rem_welldef_exp_vs_exp_div_t` |
| `Papers.arxiv_2512_23317.MainTheorem` | Section 3 & Appendix A (`\label{thm}`, `\eqref{asm5-1}`–`\eqref{asm5-2}`) | `silverman_toeplitz_lower_triangular`, `tSeq`, `discretization_rate_bound`, `discretization_rate_bound_subseq`, `continuous_spectralRadius_ge_of_isEssential`, `discretization_rate_bound_of_essential`, `gradFlow_oneD_quadratic_rate`, `steepestDescent_oneD_quadratic_rate`, `linearRescaled_euler_bound`, `polyRescaled_euler_bound` |
| `Papers.arxiv_2512_23317.GradientAndNesterovExamples` | Sections 4.1 & 4.2 (`\eqref{eq:ode:gf}`, `\eqref{NAG}`, `\eqref{NAGLODE}`) | `gradFlowVec`, `gradFlowEssentialScale`, `isEssentialDynamics_gradFlow`, `gradFlow_rate_convex`, `gradFlow_rate_stronglyConvex`, `isWorstCaseRate_gradFlow_convex`, `isWorstCaseRate_gradFlow_stronglyConvex`, `nagVec`, `nagEssentialScale`, `isEssentialDynamics_nag`, `nag_essential_secondOrder_ode`, `nag_agm_secondOrder_ode`, `nag_of_secondOrder_ode`, `nag_rate_convex`, `isWorstCaseRate_nag_convex` |
| `Papers.arxiv_2512_23317.ShiftedNesterovExample` | Section 4.3 (`\eqref{NAGS}`, L860–899) | `nagsShiftCoord`, `nagsVec`, `nagsEssentialScale`, `nagsEssentialSlope`, `isTimeRescaling_nagsEssentialScale`, `vecFieldJacobian_nagsVec`, `vecFieldSpectralRadius_nagsVec_le`, `vecFieldSpectralRadius_nagsVec_quadObj_tendsto`, `isEssentialDynamics_nags` |
| `Papers.arxiv_2512_23317.ShiftedNesterovRate` | Section 1 & Section 4.3 (`\eqref{ODEshifted}`, `\eqref{eq:rate:NAGS}`, L870–904) | `nagsShiftCoord_eq_add_smul_deriv`, `nags_secondOrder_ode_of_id`, `nags_of_secondOrder_ode_id`, `nags_rate_convex_asymptotic`, `nags_essentialRate_convex_le`, `nags_essentialRate_convex_gt`, `isWorstCaseRate_nags_le`, `isWorstCaseRate_nags_gt`, `nagsRateConst`, `nags_optimal_b` |
| `Papers.arxiv_2512_23317.ShiftedNesterovCounterexample` | Section 1 & Section 4.3 (`\eqref{eq:rate:NAGS}`, L186 & L873) | `ceG`, `ceY`, `ceX`, `ceV`, `ceZ`, `exists_ceZ_eq_clamp`, `cePhi`, `ceF`, `ceF_smoothStronglyConvex`, `ceF_isMinOn`, `isOdeSolution_ce`, `nags_finite_t_counterexample` |
| `Papers.arxiv_2512_23317.StronglyConvexAgmExample` | Section 4.4 (`\eqref{agmsc}`, L905–932) | `agmscVec`, `agmscEssentialScale`, `isEssentialDynamics_agmsc`, `agmsc_essential_secondOrder_ode`, `agmsc_of_secondOrder_ode`, `agmsc_rate`, `agmsc_essentialRate`, `isWorstCaseRate_agmsc` |
| `Papers.arxiv_2512_23317.TmmExample` | Section 4.5 (`\eqref{tmm}`, L933–992) | `tmmVec`, `tmmEssentialScale`, `tmmEssentialSlope`, `isEssentialDynamics_tmm`, `tmm_rate`, `tmm_essentialRate_le`, `tmm_essentialRate_gt`, `isWorstCaseRate_tmm`, `tmm_agm_exponent_comparison`, `tmm_essential_secondOrder_ode`, `tmm_of_secondOrder_ode`, `tmm_secondOrder_ode_counterexample` |
| `Papers.arxiv_2512_23317.DiscussionExamples` | Sections 5.1 & 5.2 (`\eqref{x3}`, `\eqref{nlin}`, `\eqref{x31}`, `\eqref{fattouch}`, `\eqref{NAG2}`) | `quarticObj`, `quarticGradFlow`, `not_isEssentialDynamics_quarticGradFlow`, `quarticRescaling`, `isEssentialDynamics_quarticRescaled`, `quarticObj_rescaledSol_bounds`, `quartic_linear_stability_exp_growth`, `quarticExplicitEuler_closed_form`, `fattouchObj`, `fattouchObj_smoothStronglyConvex`, `fattouchSol`, `fattouchSol_fails_unshifted_nag`, `shiftedNagVec`, `isOdeSolution_fattouch_shifted`, `fattouchSol_solves_shifted_second_order`, `vecFieldSpectralRadius_fattouch_O_inv_t` |
| `Papers.arxiv_2512_23317.AppendixFirstOrder` | Appendix B (`\label{app:firstorder}`, `\eqref{sysx}`, `\eqref{sysv}`) | `sysXVec`, `sysVVec`, `sysXJac`, `sysVJac`, `isOdeSolution_sysXVec_iff_sysVVec`, `app_firstorder_counterexample`, `app_firstorder_counterexample_vecField`, `app_firstorder_time_independent`, `app_firstorder_repaired_henrici`, `app_firstorder_nag_verification` |

## Upstream Foundations Reused

- Linear stability domains: `Dahlquist.stabilityRegion` (`PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection`)
- Silverman–Toeplitz characterization: `Filter.toeplitzTransform`, `Filter.IsRegularMatrix`, `Filter.isRegularMatrix_iff_forall_tendsto` (`PaperLib.Analysis.SpecificLimits.StolzCesaro`)
- Smooth & strongly convex optimization: `StrongConvexOn` (`Mathlib.Analysis.Convex.Strong`), `TauCeti.HasLipschitzGrad`, `StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt`, `StrongConvexOn.half_mul_norm_sub_sq_le_of_isMin` (`PaperLib.Optimization.FirstOrder.Smoothness`), and smooth convex interpolation (`PaperLib.Optimization.FirstOrder.SmoothConvexInterpolation`)
- Second-order Hessian operators & matrices: `TauCeti.hessianOperator` (`TauCeti.Analysis.Calculus.Morse.Linearization`), `TauCeti.hessianMatrix` (`PaperLib.Analysis.Convex.LegendreHessian`)
- ODE curves & complexified spectral radii: `IsIntegralCurveOn` (`Mathlib.Analysis.ODE.Basic`), `Dynamics.complexifiedSpectrum` (`PaperLib.Dynamics.Flow.InvariantSubmanifold`), `Dynamics.realMatrixSpectralRadius` (`PaperLib.Dynamics.FixedPoints.OstrowskiStability`), Schur & Henrici perturbation bounds (`PaperLib.Analysis.Matrix.SchurTriangular`, `PaperLib.Analysis.Matrix.HenriciPerturbation`)

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_23317'
lake exe axioms --module 'Papers.arxiv_2512_23317'
```

## Formalization Notes

All entries below document verified statement, equation, or proof discrepancies in `arxiv.tex` (`arXiv:2512.23317v1`) under all standing hypotheses of the paper, together with Lean 4 counterexamples and sharp repairs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition `\label{prop:welldef}` (`arxiv.tex:458-463`)

- **Discrepancy**: The literal statement of Proposition `\label{prop:welldef}` asserts that for any $c_i$-essential dynamics $g_i \in [g]$ ($i = 1, 2$) and any worst-case rate functions $\beta_{c_i}$ satisfying Definition `\label{def:ec}`, $\beta_{c_1}(t/c_1) = \mathrm{O}(\beta_{c_2}(at/c_2))$ and $\beta_{c_2}(t/c_2) = \mathrm{O}(\beta_{c_1}(at/c_1))$ hold for every $a < 1$. The proof (`arxiv.tex:492-498`) uses three hypotheses omitted from the proposition statement: $0 < a$, monotonicity (and nonnegativity) of the worst-case upper bounds, and consistency between the chosen upper bounds $\beta_{c_1}$ and $\beta_{c_2}$ (Definition `\label{def:ec}` allows arbitrary loose upper bounds on each representative independently).
- **Counterexample (`Papers.arxiv_2512_23317.WellDefinedness`)**: `Papers.arxiv_2512_23317.prop_welldef_counterexample` exhibits $g_1 = g_2$ equal to the $1$-essential gradient flow on $\mathbb{R}$ with objective `quadObj 1` and domain $[-1, 1]$, where $\beta_1(t) = \mathrm{e}^{-2t}$ and $\beta_2(t) = 1$ are both nonnegative, nonincreasing worst-case rates, yet `essentialRate β₂ 1` is not $\mathrm{O}(\text{essentialRate } \beta_1\, 1\, (t/2))$.
- **Repairs**:
  - `Papers.arxiv_2512_23317.prop_welldef_repaired_transported`: proves the two-sided equivalence under `0 < a < 1`, `AntitoneOn β₁ (Set.Ioi 0)`, `0 ≤ β₁`, and rate transport `∀ t > 0, β₂ t = β₁ (α t)`.
  - `Papers.arxiv_2512_23317.prop_welldef_repaired_tight_sup`: proves that canonical pointwise suprema (`tightWorstCaseRate`) are valid worst-case rates and satisfy both $\mathrm{O}$-bounds under rescaling invariance and trajectory monotonicity of $\Phi$.
  - `Papers.arxiv_2512_23317.rem_welldef_sharpness_a_lt_one` additionally confirms sharpness of the strict bound `a < 1` (`arxiv.tex:504-507`).

### 2. Proof of Theorem `\label{thm}` (`arxiv.tex:770-772`)

- **Discrepancy**: In the proof of Theorem `\label{thm}`, the divergence $\sum_{j=1}^{\infty} \gamma^{-(j-1)} E_{\ell_j}^{-1} (\ell_{j+1} - \ell_j) = \infty$ (`arxiv.tex:768`) is used to conclude that the $j$-th summand is $\Omega(1/j^2)$ (`arxiv.tex:772`). Divergence of a series of positive terms does not imply an $\Omega(1/j^2)$ pointwise lower bound along every term (individual terms may be $0$ infinitely often or decay faster along sparse subsequences).
- **Repair (`Papers.arxiv_2512_23317.MainTheorem`)**: `Papers.arxiv_2512_23317.discretization_rate_bound` and `Papers.arxiv_2512_23317.discretization_rate_bound_subseq` establish the theorem's conclusion directly without using line 772, via blockwise estimation of $d_i = E_i - 1$ and the convergent bound $\sum_j (j + 1) / c^j < \infty$ ($c > 1$).

### 3. Shifted-Gradient AGM Rate `\eqref{eq:rate:NAGS}` (`arxiv.tex:186, 873`)

- **Discrepancy**: `arxiv.tex:873` omits the exponent `^2` on `‖x_0 - x^\star‖` (compare `\eqref{eq:rate:NAGS}` at `arxiv.tex:186`). Moreover, even with `‖x_0 - x^\star‖^2` restored, the universal finite-time bound $\min_{0 \le s \le t} \|\nabla f(x(s) + b\dot{x}(s))\|^2 \le \frac{18\|x_0 - x^\star\|^2}{7 b t^3}$ for all $t > 0$ fails on $\mathcal{S}_{0, L}$.
- **Counterexample (`Papers.arxiv_2512_23317.ShiftedNesterovCounterexample`)**: `Papers.arxiv_2512_23317.nags_finite_t_counterexample` constructs `ceF : ℝ → ℝ` in $\mathcal{S}_{0, 20}$ with global minimizer `0` (`ceF_smoothStronglyConvex`, `ceF_isMinOn`) and an explicit piecewise rational ODE solution `(ceX, ceV)` (`isOdeSolution_ce`) starting at `(1, 1)` for `b = 1`, `α = id`, where at `t = 2` the infimum of $\|\nabla f(x(s) + \dot{x}(s))\|^2$ over both $[0, 2]$ and $(0, 2]$ equals `9 / 25`, strictly exceeding `18 * ‖1 - 0‖ ^ 2 / (7 * 1 * 2 ^ 3) = 9 / 28`.
- **Asymptotic Repair (`Papers.arxiv_2512_23317.ShiftedNesterovRate`)**: `Papers.arxiv_2512_23317.nags_rate_convex_asymptotic` proves the bound holds for all sufficiently large $t \ge T$ via a shifted Lyapunov energy valid once $\alpha(t) \ge 16b$, yielding the essential rates `nags_essentialRate_convex_le` and `nags_essentialRate_convex_gt` and unique optimality at $b = 2/\sqrt{L}$ (`nags_optimal_b`).

### 4. TMM Second-Order ODE (`arxiv.tex:968`)

- **Discrepancy**: For the $1$-essential TMM first-order system (`\eqref{tmm}`, `arxiv.tex:938-939`) in the regime $2\mu \le L$ with $\alpha(t) = t/\sqrt{2L}$, `arxiv.tex:968` prints the second-order ODE as
  $$\ddot{x} + \sqrt{\frac{2\mu}{L}}\,\dot{x} + \frac{1}{2L}\nabla f(x) = 0.$$
  Eliminating $v = x + \sqrt{\frac{L}{2\mu}}\,\dot{x}$ from the first-order equations actually yields
  $$\ddot{x} + 3\sqrt{\frac{\mu}{2L}}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0.$$
- **Counterexample (`Papers.arxiv_2512_23317.TmmExample`)**: `Papers.arxiv_2512_23317.tmm_secondOrder_ode_counterexample` sets $\mu = 1$, $L = 2$, `f = quadObj 1` on $\mathbb{R}$ and exhibits an explicit solution solving `tmmVec 1 (tmmEssentialScale 1 2) f` from `(1, 1)` whose left-hand side in `arxiv.tex:968` equals `-(1 / 4) * exp (-t) < 0` for all `t : ℝ`.
- **Repairs**: `Papers.arxiv_2512_23317.tmm_essential_secondOrder_ode` and `Papers.arxiv_2512_23317.tmm_of_secondOrder_ode` establish bidirectional equivalence between `tmmVec` under $\alpha(t) = t/\sqrt{2L}$ ($2\mu \le L$) and the repaired second-order ODE.

### 5. Section 5.1 Linear-Stability Step Sizes (`arxiv.tex:1035`)

- **Discrepancy**: `arxiv.tex:1035` states that for $\dot{x} = -x^3$ (`\eqref{x3}`), step sizes inside the linear stability domain grow only linearly and therefore cannot achieve exponential decay. However, because the Jacobian at `x(t) = (2t + 1)^{-1/2}` is `-3 / (2t + 1)`, the maximal linear-stability step size $h_k = (r/3)(2t_k + 1)$ grows linearly in the continuous time $t_k$, which makes $2t_k + 1 = (1 + 2r/3)^k$ grow **exponentially** in iteration count $k$.
- **Formalization (`Papers.arxiv_2512_23317.DiscussionExamples`)**: `Papers.arxiv_2512_23317.quartic_linear_stability_exp_growth` proves `quarticObj (quarticSol (quarticLinStabTime r k)) - quarticObj 0 = (1 / 4) * (1 + 2 * r / 3) ^ (-2 * k)` (exponential decay in $k$), while confirming Theorem `\label{thm}` since the asymptotic rescaled time per iteration `(3 / 2) * log (1 + 2 * r / 3)` stays strictly below `r` (`quarticExplicitEuler_closed_form` proves the matching explicit-Euler closed form `x_k = (1 - r / 3)^k`).

### 6. Section 5.2 Shifted AGM Trajectory (`arxiv.tex:1060-1071`)

- **Discrepancy**: `arxiv.tex:1060-1071` states that $x(t) = (2 / (t + 2))^{2/(c-2)}$ (`fattouchSol c t`) solves the unshifted 1-essential AGM ODE `\eqref{NAG2}` ($\dot{x} = \frac{2}{t}(v - x)$, $\dot{v} = -\frac{t}{2L}\nabla f(x)$) with $(x(0), v(0)) = (1, 1)$ for $f = \mathrm{fattouchObj}\,L\,c$.
- **Counterexample (`Papers.arxiv_2512_23317.DiscussionExamples`)**: `Papers.arxiv_2512_23317.fattouchSol_fails_unshifted_nag` proves that for every $L > 0$, $c > 3$, and $t > 0$, substituting `fattouchSol c` into `\eqref{NAG2}` leaves a strictly negative residual `-(12 / ((c - 2) * t * (t + 2)^2)) * fattouchSol c t < 0`.
- **Repair**: `Papers.arxiv_2512_23317.isOdeSolution_fattouch_shifted` and `Papers.arxiv_2512_23317.fattouchSol_solves_shifted_second_order` prove that `(fattouchSol c t, ((c - 3) / (c - 2)) * fattouchSol c t)` is the global solution of the shifted 1-essential AGM ODE (`shiftedNagVec L (fattouchObj L c)` with `2/(t+2)` and `(t+2)/(2L)`) from `(1, (c - 3)/(c - 2))`, preserving all downstream conclusions (`fattouchObj_sol_value`, `tendsto_fattouch_exponent`, `vecFieldSpectralRadius_fattouch_O_inv_t`).

### 7. Appendix B First-Order Reformulations (`arxiv.tex:1170-1173, 1235, 1240, 1257`)

- **Discrepancy (missing boundedness, `arxiv.tex:1170-1173`)**: The Proposition in Appendix B asserts that $\frac{\mathrm{d}A^{-1}}{\mathrm{d}t} A \to O$ as $t \to \infty$ suffices for the eigenvalues of the Jacobian of `\eqref{sysv}` and `\eqref{sysx}` to coincide asymptotically. Because $A^{-1} J_X A$ may grow unboundedly as $t \to \infty$, vanishing of `(A⁻¹)' A` alone is insufficient (`app_firstorder_counterexample`, `app_firstorder_counterexample_vecField`, where `sysXJac` has spectrum `{±i}` while `sysVJac` has eigenvalues of modulus `≥ √((t + 1)^8 + 1) → ∞`).
- **Repairs (`Papers.arxiv_2512_23317.AppendixFirstOrder`)**:
  - `Papers.arxiv_2512_23317.app_firstorder_time_independent`: exact spectral invariance when `A` is time-independent (`AinvDeriv = 0`).
  - `Papers.arxiv_2512_23317.app_firstorder_repaired_henrici`: Hausdorff convergence of complex spectra under uniform boundedness of `A⁻¹ J_X A` together with `(A⁻¹)' A → 0`, proved via Schur triangularization and Henrici's perturbation theorem.
- **Discrepancy (sign and coefficient typos, `arxiv.tex:1235, 1240, 1257`)**:
  - `arxiv.tex:1235, 1240` print `+a_2 \nabla^2 f(x)` in the `(2, 1)` block of the Jacobian of `\eqref{sysx}` instead of `-a_2 \nabla^2 f(x)`.
  - `arxiv.tex:1257` prints `(\dot{\alpha})^2 / (2\alpha) \nabla f(x)` instead of `(\dot{\alpha})^2 / (4\alpha) \nabla f(x)` for the similarity `A(t)` in `arxiv.tex:1250-1253`.
  - Both corrected identities and the asymptotic spectral coincidence for NAG (`\alpha(t) = t^2 / L`) are proved in `Papers.arxiv_2512_23317.app_firstorder_nag_verification`.
