# Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems (`arXiv:2501.09346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shih-Wei Chou, Ying-Chieh Lin, and Naoki Tsuge, *"Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems"* (`arXiv:2501.09346v1`, math.AP, 2025-01-16), placed entirely in `namespace Papers.arxiv_2501_09346` and exported via [`Papers.arxiv_2501_09346`](Papers/arxiv_2501_09346/).

All mathematical definitions, inductive bounds, characteristic representations, recurrent integral estimates, Arzelà–Ascoli compactness arguments, local existence and uniqueness (Theorem 0.1 and Lemma 0.2), and concrete non-vacuity and counterexample witnesses from `main.tex` (`arXiv:2501.09346v1`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems*
- **Author(s)**: Shih-Wei Chou, Ying-Chieh Lin, Naoki Tsuge
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.09346 (`arXiv:2501.09346v1`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Typographical symbol and inequality sign in Lemma 0.2 (Eq. (19), `main.tex:241-244`)**:
   - **Compiled source**: Lemma 0.2 (`main.tex:234-245`) assumes $Z_\nu(\tau) \ge 0$ with $Z_0(\tau) \le \bar{Z} e^{\alpha \tau}$ and the recurrent inequality $Z_\nu(\tau) \le \int_0^\tau [\alpha Z_\nu(\eta) + \beta Z_{\nu-1}(\eta)]\,d\eta$ for $\nu \ge 1$ (Eq. (18)), and prints Eq. (19) (`main.tex:243`) as
     $$Z_\nu(\tau) \le \frac{(\beta \tau)^\nu e^{\alpha \tau}}{\nu!} \bar{Z} \quad\text{and}\quad \sum_{\nu=0}^\infty Z_\nu(\tau) = e^{(\alpha+\beta)\tau}\bar{Y}.$$
   - **Discrepancy**: First, the constant $\bar{Y}$ in the series sum is a typographical slip for the initial bound parameter $\bar{Z}$ introduced on `main.tex:235` (whereas $\bar{Y}$ was the Step 1 Riccati ODE solution on `main.tex:134`). Second, because all hypotheses are upper inequalities ($Z_0(\tau) \le \bar{Z} e^{\alpha\tau}$ and $Z_\nu(\tau) \le \dots$), the series satisfies the upper bound $\sum_{\nu=0}^\infty Z_\nu(\tau) \le e^{(\alpha+\beta)\tau}\bar{Z}$ rather than literal equality.
   - **Formalization & witnesses**:
     - `recurrent_lemma` and `recurrent_lemma_nonneg` in [`RecurrentLemma.lean`](Papers/arxiv_2501_09346/RecurrentLemma.lean) prove the factorial bound $Z_\nu(\tau) \le \frac{(\beta \tau)^\nu e^{\alpha\tau}}{\nu!}\bar{Z}$, summability, and the sharp series bound $\sum_{\nu=0}^\infty Z_\nu(\tau) \le e^{(\alpha+\beta)\tau}\bar{Z}$ (used via Weierstrass M-test in `uniform_tail_bound_of_recurrent` for Step 3).
     - `not_tsum_eq_exp_of_recurrent_zero_witness` in [`RecurrentLemma.lean`](Papers/arxiv_2501_09346/RecurrentLemma.lean) formally verifies under all hypotheses of Lemma 0.2 that taking $Z_\nu(\tau) \equiv 0$ and $T = \alpha = \beta = \bar{Z} = 1$ yields $\sum_{\nu=0}^\infty Z_\nu(0) = 0 \ne 1 = e^{(\alpha+\beta)\cdot 0}\bar{Z}$.

## Direct Proofs of Cited External Results

- Where `main.tex:167` cites Bressan (2000, Theorem 3.6) and Douglis (1952, Theorem 6) for classical solutions and broad-solution characteristic equations of the decoupled semilinear system Eq. $(4)_\nu$, [`TransportCharacteristics.lean`](Papers/arxiv_2501_09346/TransportCharacteristics.lean) constructs the explicit solution along characteristics (`semilinearSol`, `semilinearUx`, `semilinearUt`) and proves full $C^1$ regularity (`isSemilinearIterateSolutionOn_semilinearSol`) and the characteristic derivative equations Eqs. (12)–(13) directly from ODE flows and integrating factors.
- Where `main.tex:423` cites Douglis (1952, Theorem 1) for uniqueness of classical solutions on $\mathcal{D}_{\Lambda, T}$, [`LocalExistence.lean`](Papers/arxiv_2501_09346/LocalExistence.lean) proves `classical_solution_unique_on_domainD` directly via backward characteristics and Grönwall's inequality.

## Module Structure & Source Mapping

| Source Section / Label | Module | Summary of Formalized Content |
| :--- | :--- | :--- |
| Eqs. (1)–(3), Assumption (A), Step 1 (Eqs. (5)–(9)) | [`Defs.lean`](Papers/arxiv_2501_09346/Defs.lean) | Spatial slices `sliceX` and trapezoidal domain `domainD` (compactness, convexity, `UniqueDiffOn`), diagonal system `diagMatrix`, `AssumptionA`, classical and semilinear iterate solution predicates (`IsClassicalSolutionOn`, `IsSemilinearIterateSolutionOn`), `constC0`, explicit Riccati majorant `majorantYBar` and `majorantBlowUpTime`, and short-time horizon `exists_shortTime_horizon` ($\int_0^t n\bar{Y}(s)\,ds \le 1$). |
| Lemma 0.2 (Eqs. (18)–(19)) & Step 3 convergence (`main.tex:232-264`) | [`RecurrentLemma.lean`](Papers/arxiv_2501_09346/RecurrentLemma.lean) | Auxiliary integral `recurrentW`, integrating-factor bound `recurrentW_le_integral_exp`, factorial induction `recurrent_factorial_bound_nonneg`, series sum `tsum_recurrent_majorant`, `recurrent_lemma`, Weierstrass M-test `uniform_tail_bound_of_recurrent`, and counterexample `not_tsum_eq_exp_of_recurrent_zero_witness`. |
| 2D $C^1$ calculus & Step 1 constants (Eqs. (7)–(8), `main.tex:107-133, 218-222`) | [`TrapezoidCalculus.lean`](Papers/arxiv_2501_09346/TrapezoidCalculus.lean) | Candidate differential `partialsCLM`, 2D $C^1$ regularity `contDiffOn_one_domainD_of_integrals`, characteristic chain rule `hasDerivWithinAt_along_curve_domainD`, partial derivative decomposition `fderiv_uncurry3_apply`, and compact-cylinder constant extraction `exists_step1_constants`. |
| Step 2 inductive bounds (Eqs. $(4)_\nu$, $(6)_\nu$, $(10)_\nu$, (12)–(14)) | [`TransportCharacteristics.lean`](Papers/arxiv_2501_09346/TransportCharacteristics.lean) | Tangent-line $C^1$ extension `extC1`, flow differentiability `hasDerivAt_nonautFlow_init_real`, domain-of-determinacy trapping `charCurve_mem_domainD`, explicit decoupled semilinear solution `semilinearSol` and $C^1$ verification `isSemilinearIterateSolutionOn_semilinearSol`, broad-solution characteristic ODEs `hasDerivWithinAt_semilinearUx_along_charCurve` and `hasDerivWithinAt_semilinearUt_along_charCurve`, and Riccati comparison induction `step2_inductive_bounds`. |
| Step 3 uniform convergence (Eqs. (15)–(17)) | [`UniformConvergence.lean`](Papers/arxiv_2501_09346/UniformConvergence.lean) | Successive iterate differences `picardDiffU`, along-iterate coefficients `iterLam` and `iterH`, difference PDE `picardDiffU_pde`, characteristic derivative `hasDerivWithinAt_picardDiffU_along_charCurve`, slice supremum `picardSliceDiffSup`, recurrent inequality `picardSliceDiffSup_recurrent_le`, and uniform convergence `step3_uniform_convergence`. |
| Step 4 equicontinuity of $u^{(\nu)}_x$ (Eqs. (20)–(37)) | [`Equicontinuity.lean`](Papers/arxiv_2501_09346/Equicontinuity.lean) | Uniform Lipschitz constant `constC5` and `norm_picardU_sub_le`, rescaled characteristics `rescaledTime` and separation bound `charCurve_rescaled_separation_le` (`constC6`), convex-subdivision oscillation scaling `oscillation_mul_le_of_convex`, $I_1 + I_2 = J_1 + \dots + J_8 + I_2$ decomposition `uxCharRhs_sub_eq_sum_J`, `equiHorizon`, and `step4_equicontinuity_picardUx`. |
| Theorem 0.1 & Step 5 (Eqs. (38)–(41)) | [`LocalExistence.lean`](Papers/arxiv_2501_09346/LocalExistence.lean) | Arzelà–Ascoli subsequence extraction `exists_subseq_tendstoUniformlyOn_of_bounded_equicontinuous`, time-derivative convergence and classical solution verification `step5_classical_solution_of_subseq`, Grönwall uniqueness `classical_solution_unique_on_domainD`, headline `local_existence`, and non-vacuity witness `exists_quasilinear_hyperbolic_witness`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_09346
```
