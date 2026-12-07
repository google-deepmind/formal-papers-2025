# A Structure-Preserving Rational Integrator for the Replicator Dynamics on the Probability Simplex (`arXiv:2507.22609v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Title:** A Structure-Preserving Rational Integrator for the Replicator Dynamics on the Probability Simplex  
> **Author:** Mario Pezzella  
> **Venue:** *Communications in Nonlinear Science and Numerical Simulation*, Vol. 152, Part E, 2026 (`doi:10.1016/j.cnsns.2025.109425`)  
> **Formalized source version:** `arXiv:2507.22609v1`

## Source & Attribution

- **Title**: *A Structure-Preserving Rational Integrator for the Replicator Dynamics on the Probability Simplex*
- **Author(s)**: Mario Pezzella
- **Copyright**: Copyright © 2025 Mario Pezzella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22609 (`arXiv:2507.22609v1`); DOI: https://doi.org/10.1016/j.cnsns.2025.109425; Communications in Nonlinear Science and Numerical Simulation, Volume 152, Part E, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope:**
  - All continuous-time replicator dynamics properties, quotient rules, and global well-posedness results (Sections 1, 2, and 4.1).
  - The normalized two-stage `[2/2]` Padé rational integrator, unconditional invariance of the probability simplex and all faces (Theorem 3.1), and exact preservation of corner and internal equilibria (Theorems 3.2 and 3.3; Section 3 and Section 3.1).
  - Complete error analysis: second-order consistency (Theorem 4.1) and second-order convergence on nonuniform meshes (Theorem 4.2), the discrete quotient rule and quadrature comparison (Theorem 4.3), and the embedded auxiliary first-order scheme, local truncation error reproduction (Theorem 4.4), and adaptive PI stepsize controller (Eq. (24)) (Section 4, Section 4.1, and Section 4.2).
  - Section 5 deterministic problem definitions, equilibria, residual/error diagnostics, global convergence and residual decay proofs for Tests 1–4 (Eqs. (25)–(28) and Test 4), and verified counterexamples and adjusted formulations for two proof display discrepancies (detailed in `## Formalization Notes`).
- **Explicitly outside deductive scope:**
  - The empirical MATLAB floating-point ODE simulations, runtime experiments, figures, and numerical data tables in Section 5 (comparing the rational integrator against `ode15s`, `ode45`, `ode78`, Forward Euler, Heun, Bogacki–Shampine, classical RK4, and Dormand–Prince) lie outside the deductive scope of this Lean formalization.
  - Commented-out uncompiled LaTeX material in `main.tex` (notably the commented draft subsection on Applications in Section 2) is excluded.

## Module Architecture and Source Correspondence

All declarations live strictly in `namespace Papers.arxiv_2507_22609`.

| Module | Paper sections / references | Key Lean declarations (`Papers.arxiv_2507_22609.*`) |
|:--- |:--- |:--- |
| [`../arxiv_2507_22609.lean`](Papers/arxiv_2507_22609/) | Umbrella re-export (`arXiv:2507.22609v1`) | Publicly imports all seven submodules below |
| [`SimplexAndPade.lean`](Papers/arxiv_2507_22609/SimplexAndPade.lean) | Sec. 2–4 (Eqs. (3), (6), (7), (11), `[2/2]` Padé factor in Eq. (12)) | `simplexEquivStdSimplex`, `faceSimplex`, `cornerVec`, `simplexNormalize`, `timeGrid`, `maxStepsize`, `nonuniform_discrete_gronwall` (`_cube`, `_sq`), `pade22`, `pade22Slope`, `pade22Vec`, `pade22_sub_exp_isBigO`, `pade22_sub_exp_bound_on_Icc`, `lipschitzWith_pade22` |
| [`ContinuousModel.lean`](Papers/arxiv_2507_22609/ContinuousModel.lean) | Sec. 1, Sec. 2, Sec. 4.1 (Eqs. (1)–(6), (8)–(10), (21)) | `fitnessDiff`, `replicatorExcess`, `replicatorField`, `IsInternalEquilibrium`, `coord_eq_mul_exp_integral_on_Icc`, `mem_massSimplex_of_replicator_Ici`, `mem_faceSimplex_of_replicator_Ici`, `eq_cornerVec_of_replicator_Ici`, `hasDerivAt_const_isInternalEquilibrium`, `eq_of_isInternalEquilibrium_of_replicator_Ici`, `hasDerivAt_div_replicator`, `div_eq_mul_exp_integral_quotient_on_Icc`, `existsUnique_replicatorSol_on_Ici`, `existsUnique_replicatorSol_on_Icc` |
| [`RationalIntegrator.lean`](Papers/arxiv_2507_22609/RationalIntegrator.lean) | Sec. 3, Sec. 3.1 (Eqs. (12)–(14), Theorems 3.1–3.3) | `rationalHalfStage`, `rationalStep`, `rationalIterate`, `rationalHalfIterate`, `mem_massSimplex_rationalIterate`, `discrete_linear_invariant`, `mem_faceSimplex_rationalIterate`, `rationalIterate_pos`, `rationalIterate_cornerVec`, `rationalIterate_eq_self_of_isInternalEquilibrium`, `rationalStep_sub_self_norm_le`, `exists_step_lipschitz_rationalStep` |
| [`ConsistencyAndConvergence.lean`](Papers/arxiv_2507_22609/ConsistencyAndConvergence.lean) | Sec. 4 (Eqs. (15)–(20), Theorems 4.1–4.2) | `localTruncError`, `replicatorSecondDeriv`, `replicatorSol_taylor_order1`, `replicatorSol_taylor_order2`, `norm_rationalHalfStage_sub_taylor1_le`, `norm_rationalStep_sub_taylor2_le`, `localTruncError_uniform_bound`, `localTruncError_isBigO`, `norm_sol_sub_rationalIterate_le`, `sup_norm_sol_sub_rationalIterate_le` |
| [`DiscreteQuotientRule.lean`](Papers/arxiv_2507_22609/DiscreteQuotientRule.lean) | Sec. 4.1 (Theorem 4.3, Eq. (22), left-point quadrature remark) | `inv_pade22`, `abs_log_pade22_le`, `exp_neg_three_abs_le_pade22`, `pade22_le_exp_three_abs`, `abs_pade22_div_pade22_sub_exp_le`, `discrete_quotient_rule_step`, `discrete_quotient_rule`, `discrete_quotient_rule_isBigO`, `exists_ratio_upper_bound_rationalIterate`, `integral_fitnessDiff_sub_step_mul_le`, `integral_fitnessDiff_sub_discrete_step_mul_le` |
| [`AdaptiveController.lean`](Papers/arxiv_2507_22609/AdaptiveController.lean) | Sec. 4.2 (Eqs. (23)–(24), Theorem 4.4) | `auxFactor`, `auxStep`, `auxIterate`, `auxLocalTruncError`, `mem_massSimplex_auxIterate`, `norm_auxStep_sub_taylor1_le`, `norm_sol_sub_auxIterate_le`, `sup_norm_sol_sub_auxIterate_le`, `norm_auxStep_sub_rationalStep_sub_localTruncError_le`, `auxStep_sub_rationalStep_sub_localTruncError_isBigO`, `adaptiveThreshold`, `normalizedErrorEstimate`, `IsAdaptiveStepAccepted`, `piControllerMinThreshold`, `piStepUpdate`, `piOrder`, `piAlpha`, `piBeta`, `piGamma`, `piGammaMin`, `piGammaMax`, `piStepUpdate_rejected_le`, `adaptive_errorEstimate_uniform_bound` |
| [`NumericalExperiments.lean`](Papers/arxiv_2507_22609/NumericalExperiments.lean) | Sec. 5 Tests 1–4 (Eqs. (25)–(28) and Test 4), formalization notes verification | `rpsMatrix`, `rpsFitness`, `rpsEquilibrium`, `rps_continuous_product_invariant`, `meanL2Error`, `experimentalOrder`, `rps_rationalIterate_meanL2Error_le`, `rps_auxIterate_convergence`, `abs_rationalStep_denom_sub_one_le`, `abs_unnormalized_halfStage_sub_sol_le`, `erratum1_counterexample`, `erratum2_counterexample`, `test2Fitness`, `test2Equilibrium1`, `test2Equilibrium2`, `equilibriumL1Distance_test2_eq_zero`, `test3Fitness`, `test3RawInit`, `test3Init`, `quotientResidualMatrix`, `quotientResidualAvg`, `globalQuotientResidual`, `globalQuotientResidual_le_sq`, `test3_globalQuotientResidual_le`, `test4Fitness`, `test4Init`, `test4_rationalIterate_invariance`, `test4_rationalIterate_convergence`, `test4_discrete_quotient_rule`, `test4_adaptive_errorEstimate_bound` |

## Formalization Notes

All seven main theorems (Theorems 3.1–3.3 and Theorems 4.1–4.4) are formalized as stated and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we record four minor typographical or intermediate-display clarifications encountered while formalizing `arXiv:2507.22609v1`.

### 1. Excess-Fitness Argument Typo in Eq. (17) (Section 4, Proof of Theorem 4.1)

- **Source location:** `arXiv:2507.22609v1`, Section 4, Eq. (17) (`main.tex` line 380).
- **Note:** Eq. (17) defines $F_i(\bm{\xi}) = f_i(\bm{\xi}) - \sum_{j=1}^N x_j f_j(\bm{\xi})$, writing $x_j$ in place of $\xi_j$ inside the sum. In accordance with the rest of Section 4, `Papers.arxiv_2507_22609.replicatorExcess` in [`ContinuousModel.lean`](Papers/arxiv_2507_22609/ContinuousModel.lean#L129) defines $F_i(\bm{\xi}) = f_i(\bm{\xi}) - \sum_{j=1}^N \xi_j f_j(\bm{\xi})$.

### 2. Stage Evaluation Point in Eq. (19) (Section 4, Proof of Theorem 4.1)

- **Source location:** `arXiv:2507.22609v1`, Section 4, Eq. (19) (`main.tex` line 410).
- **Compiled display:** Within the proof of Theorem 4.1, Eq. (19) writes
  $$x_i(t_n)\,\rho\!\left(h_n F_i(\bm{x}(t_n))\right) = x_i(t_{n+1}) + \mathcal{O}(h_n^3), \qquad i = 1,\dots,N.$$
- **Clarification:** The full rational step Eq. (15) (`main.tex` line 364) evaluates the excess fitness at the half-stage predictor $\bm{\eta}(\bm{x}(t_n))$ rather than at $\bm{x}(t_n)$. Because $\bm{\eta}(\bm{x}(t_n)) - \bm{x}(t_n) = \frac{h_n}{2}\,\frac{d\bm{x}}{dt}(t_n) + \mathcal{O}(h_n^2)$, expanding the expression at $\bm{x}(t_n)$ misses the directional derivative contribution:
  $$x_i(t_n)\,\rho\!\left(h_n F_i(\bm{x}(t_n))\right) - x_i(t_n + h_n) = -\frac{h_n^2}{2}\,x_i(t_n)\left(\nabla F_i(\bm{x}(t_n))^{\mathsf{T}}\frac{d\bm{x}}{dt}(t_n)\right) + \mathcal{O}(h_n^3).$$
  Whenever $x_i(t_n) > 0$ and $\nabla F_i(\bm{x}(t_n))^{\mathsf{T}}\frac{d\bm{x}}{dt}(t_n) \neq 0$, the error is strictly of order $h_n^2$ rather than $\mathcal{O}(h_n^3)$. Replacing $F_i(\bm{x}(t_n))$ by $F_i(\bm{\eta}(\bm{x}(t_n)))$ restores $\mathcal{O}(h_n^3)$ accuracy and matches Eq. (15) and Eq. (20). Theorem 4.1 itself remains valid as stated.
- **Lean verification:** [`Papers.arxiv_2507_22609.erratum1_counterexample`](Papers/arxiv_2507_22609/NumericalExperiments.lean#L672) constructs the $N = 3$, $C^\infty$ zero-sum rock–paper–scissors system (`rpsFitness`), the strictly positive interior initial distribution `rpsErrataPoint` $= [1/2, 1/3, 1/6]^{\mathsf{T}} \in \Delta^2$, and the unique continuous-time solution $\bm{x}(t)$ on $[0,\infty)$, proving at coordinate $i = 0$ that
  $$x_0(0)\,\rho\!\left(h F_0(\bm{x}(0))\right) - x_0(h) = \frac{5}{144}\,h^2 + \mathcal{O}(h^3)$$
  and hence $\neg\bigl((h \mapsto x_0(0)\,\rho(h F_0(\bm{x}(0))) - x_0(h)) = \mathcal{O}_{h \to 0^+}(h^3)\bigr)$.
- **Adjusted formulation:** Evaluating at $\bm{\eta}(\bm{x}(t))$ (`Papers.arxiv_2507_22609.rationalHalfStage`) recovers full third-order accuracy for the unnormalized stage numerator (`Papers.arxiv_2507_22609.abs_unnormalized_halfStage_sub_sol_le` in [`NumericalExperiments.lean`](Papers/arxiv_2507_22609/NumericalExperiments.lean#L558)), third-order closeness of the normalization denominator to $1$ already under $C^1$ regularity (`Papers.arxiv_2507_22609.abs_rationalStep_denom_sub_one_le` in [`NumericalExperiments.lean`](Papers/arxiv_2507_22609/NumericalExperiments.lean#L390)), and Theorem 4.1 in full generality (`Papers.arxiv_2507_22609.localTruncError_uniform_bound` and `Papers.arxiv_2507_22609.localTruncError_isBigO` in [`ConsistencyAndConvergence.lean`](Papers/arxiv_2507_22609/ConsistencyAndConvergence.lean#L843)).

### 3. Step Factor $1/2$ in the Auxiliary Expansion (Section 4.2, Proof of Theorem 4.4)

- **Source location:** `arXiv:2507.22609v1`, Section 4.2, `main.tex` line 505.
- **Compiled display:** After establishing $\chi_i(\bm{x}(t_n)) = x_i(t_n)\,(1 + h_n F_i(\bm{x}(t_n)) + \mathcal{O}(h_n^2))(1 + \mathcal{O}(h_n^2))$ on line 503, the proof of Theorem 4.4 writes
  $$\bm{\chi}(\bm{x}(t_n)) = \bm{x}(t_n) + \frac{h_n}{2}\,\frac{d\bm{x}}{dt}(t_n) + \mathcal{O}(h_n^2) = \bm{x}(t_{n+1}) + \mathcal{O}(h_n^2).$$
- **Clarification:** By Eq. (23) (`main.tex` line 492), $\tilde{\varrho}_i^n = \rho(2\varphi_i^n) = \rho(h_n F_i(\bm{x}^n))$ carries unit stepsize weight $1$ rather than $1/2$. Consistent with line 503 and with $\bm{x}(t_{n+1}) = \bm{x}(t_n) + h_n \frac{d\bm{x}}{dt}(t_n) + \mathcal{O}(h_n^2)$, the actual expansion is $\bm{\chi}(\bm{x}(t_n)) = \bm{x}(t_n) + h_n\,\frac{d\bm{x}}{dt}(t_n) + \mathcal{O}(h_n^2)$; replacing $h_n$ by $h_n / 2$ differs from $\bm{\chi}(\bm{x}(t_n))$ by $\frac{h_n}{2}\,\frac{d\bm{x}}{dt}(t_n) + \mathcal{O}(h_n^2)$ whenever $\frac{d\bm{x}}{dt}(t_n) \neq \bm{0}$. Theorem 4.4 itself (first-order convergence of $\bm{\chi}^n$ and $\mathcal{O}(h_n^2)$ reproduction of $\delta_i(h_n; t_{n+1})$ by $\chi_i^{n+1} - x_i^{n+1}$) holds unconditionally.
- **Lean verification:** [`Papers.arxiv_2507_22609.erratum2_counterexample`](Papers/arxiv_2507_22609/NumericalExperiments.lean#L759) uses the same $C^\infty$ rock–paper–scissors system (`rpsFitness`) and strictly positive interior initial point `rpsErrataPoint` $= [1/2, 1/3, 1/6]^{\mathsf{T}} \in \Delta^2$ ($\frac{dx_0}{dt}(0) = -1/12$), showing that the first coordinate of $\bm{\chi}(\bm{x}(0)) - \bigl(\bm{x}(0) + \frac{h}{2}\bm{x}'(0)\bigr)$ has linear part $\frac{1}{24}h$ and proving
  $$\neg\left(\left(h \mapsto \bm{\chi}(\bm{x}(0)) - \left(\bm{x}(0) + \frac{h}{2}\,\bm{x}'(0)\right)\right) = \mathcal{O}_{h \to 0^+}(h^2)\right).$$
- **Adjusted formulation:** [`Papers.arxiv_2507_22609.norm_auxStep_sub_taylor1_le`](Papers/arxiv_2507_22609/AdaptiveController.lean#L298) proves the corrected first-order expansion $\lVert \bm{\chi}(\bm{\xi}) - (\bm{\xi} + h\,\bm{v}(\bm{\xi})) \rVert \le C h^2$ uniformly for $h \in [0, T]$ and $\bm{\xi} \in \Delta^{N-1}$, and `Papers.arxiv_2507_22609.norm_sol_sub_auxIterate_le`, `Papers.arxiv_2507_22609.sup_norm_sol_sub_auxIterate_le`, `Papers.arxiv_2507_22609.norm_auxStep_sub_rationalStep_sub_localTruncError_le`, and `Papers.arxiv_2507_22609.auxStep_sub_rationalStep_sub_localTruncError_isBigO` in [`AdaptiveController.lean`](Papers/arxiv_2507_22609/AdaptiveController.lean#L389) formalize both parts of Theorem 4.4.

### 4. Test 3 Initial Vector Normalization (Section 5)

- **Note:** The rational vector $\bm{x}^0$ printed in Section 5 Test 3 (`Papers.arxiv_2507_22609.test3RawInit`) sums to within $10^{-15}$ of $1$ (`Papers.arxiv_2507_22609.abs_sum_test3RawInit_sub_one_lt`) rather than to $1$ identically. The formalization provides both the normalized simplex point `Papers.arxiv_2507_22609.test3Init := simplexNormalize test3RawInit` (`test3Init_mem_massSimplex`) and the property that a single rational step from `test3RawInit` itself immediately normalizes into `ODE.massSimplex (Fin 6) 1` (`rationalStep_test3RawInit_mem_massSimplex`).

## Building

```bash
lake build
```
