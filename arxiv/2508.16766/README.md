# Koopman Operator Framework for Nonlinear SIRSD Epidemic Dynamics (`arXiv:2508.16766v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi,
**"A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application to an SIRSD Model"**
(`arXiv:2508.16766v1`). All declarations live inside `namespace Papers.arxiv_2508_16766`.

## Source & Attribution

- **Title**: *A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application to an SIRSD Model*
- **Author(s)**: Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi
- **Copyright**: Copyright © 2025 Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16766 (`arXiv:2508.16766v1`); DOI: https://doi.org/10.1016/j.nls.2025.100095; arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Preprint TeX source `paper.tex` (`arXiv:2508.16766v1`, `arxiv_metadata.json`). Only compiled material strictly before `\end{document}` (lines 91–946) is covered; commented blocks and post-`\end{document}` text are excluded.
- **Covered material**: All mathematical formulations, theorems, corollaries, observable-space properties, EDMD matrix optimality/spectral-mode/stability theory, Jacobian and Koopman generator identities, nonstandard finite difference (NSFD) discretization analysis, and Table 1 epidemic and equilibrium witnesses across Sections 2–6.
- **Outside formal scope**: Qualitative literature survey remarks (Section 1), visual trajectory/spectral plots generated from external MATLAB simulations (Figures 1–5), and informal future-work commentary (Section 7).

## Section-to-Module Mapping

All symbols below reside in `namespace Papers.arxiv_2508_16766`.

| Source Section | Module | Key Declarations |
| :--- | :--- | :--- |
| Sections 2.1–2.2, Corollary 1 | [Papers/arxiv_2508_16766/SIRSDModel.lean](Papers/arxiv_2508_16766/SIRSDModel.lean) | `livingPop`, `vectorField`, `contDiffOn_vectorField`, `existsUnique_global_sol_of_nonneg_omega`, `corollary_one`, `exists_covid19_global_sol` |
| Section 2.3 & Section 4.1 | [Papers/arxiv_2508_16766/Normalization.lean](Papers/arxiv_2508_16766/Normalization.lean) | `reducedVectorField`, `normalizeState`, `normalizedField`, `epidemicSimplex`, `existsUnique_global_normalized_sol`, `exists_covid19_normalized_global_sol` |
| Sections 3, 3.1, 4.1 | [Papers/arxiv_2508_16766/KoopmanDictionaries.lean](Papers/arxiv_2508_16766/KoopmanDictionaries.lean) | `flowMap`, `flowOnSimplex`, `isContinuousSemigroup_flowOnSimplex`, `psi1`–`psi12`, `dict1`, `dict2`, `dict1_linearIndependent_on_epidemicSimplex`, `dict2_linearIndependent_on_normalizedDomain`, `dict2_enrichment_not_mem_span_dict1`, `dict2SimplexAnnihilator` |
| Sections 3.2–3.4, 4.2, 6 | [Papers/arxiv_2508_16766/KoopmanEDMD.lean](Papers/arxiv_2508_16766/KoopmanEDMD.lean) | `snapshotY`, `snapshotY'`, `nsfdSnapshotY`, `nsfdSnapshotY'`, `edmdMatrix`, `edmdMatrix_frobenius_le`, `edmdMatrix_normal_eq`, `edmd_left_eigenvector_koopman_mode`, `frobenius_norm_sketched_edmd_le`, `normalizedJacobian`, `hasFDerivAt_normalizedField`, `koopmanGeneratorOp`, `hasKoopmanGenerator_flowOnSimplex`, `koopmanGeneratorOp_psi8_not_mem_span_dict1`, `covid19_edmd_witness`, `nsfd_edmd_tab1_witness`, `diseaseFree_flow_and_generator_witness`, `nsfd_diseaseFree_edmd_witness` |
| Section 5 & Section 6, Table 1 | [Papers/arxiv_2508_16766/NSFDScheme.lean](Papers/arxiv_2508_16766/NSFDScheme.lean) | `phiExp`, `phiExp_pos`, `tendsto_phiExp_nhds_zero`, `phiExp_sub_self_isBigO`, `nsfdSequentialStep`, `nsfdCoupledStep`, `exists_nsfdSequentialStep_deceased_neg`, `exists_line604_sum_ne_one`, `exists_nsfdCoupledStep_ne_sequential`, `existsUnique_sol_E5_1`, `nsfdCoupledStep_mem_epidemicSimplex`, `nsfdTrajectory`, `covid19_tab1_wellPosed_and_nsfd`, `seasonalInfluenza_tab1_wellPosed_and_nsfd`, `ebola_tab1_wellPosed_and_nsfd`, `measles_tab1_wellPosed_and_nsfd` |

## Key Formalization Highlights

- **Canonical ODE & Semiflow Carriers**: Compartmental states are modeled in `EuclideanSpace ℝ (Fin 4)` (and reduced states in `EuclideanSpace ℝ (Fin 3)`), with maximal ODE uniqueness on the open living domains `Papers.arxiv_2508_16766.livingDomain` and `Papers.arxiv_2508_16766.normalizedDomain`. Global forward extension in `Papers.arxiv_2508_16766.corollary_one` and `Papers.arxiv_2508_16766.existsUnique_global_normalized_sol` rules out finite-time escape via compact trapping slices, producing a genuine continuous semiflow `Papers.arxiv_2508_16766.flowOnSimplex` on `Papers.arxiv_2508_16766.epidemicSimplex` (`IsSemiflow`, `IsContinuousSemigroup`).
- **Observable Dictionaries & Spectral Degeneracy**: The minimal dictionary `Papers.arxiv_2508_16766.dict1` (`{s, i, r, d, si/(1-d)}`) and enriched dictionary `Papers.arxiv_2508_16766.dict2` (`12` observables) are proven $C^\infty$ on `Papers.arxiv_2508_16766.normalizedDomain`, linearly independent (`Papers.arxiv_2508_16766.dict1_linearIndependent_on_epidemicSimplex`, `Papers.arxiv_2508_16766.dict2_linearIndependent_on_normalizedDomain`), strictly ordered in expressive power (`Papers.arxiv_2508_16766.dict2_enrichment_not_mem_span_dict1`), and incompatible with invariance of `span(dict1)` under the Koopman generator (`Papers.arxiv_2508_16766.koopmanGeneratorOp_psi8_not_mem_span_dict1`). Because `dict2` contains both $s, i, r, d$ and their squares/cross-products, $(s + i + r + d)^2 = 1$ induces a concrete nontrivial kernel vector `Papers.arxiv_2508_16766.dict2SimplexAnnihilator` for EDMD snapshot matrices (`Papers.arxiv_2508_16766.dict2_snapshotY_vecMul_not_injective`, `Papers.arxiv_2508_16766.dict2_nsfdSnapshotY_vecMul_not_injective`).
- **Section 5 Discretization Analysis**: Two statement discrepancies in Section 5 concerning the mixed-level Eq. (9) update, the line 604 mortality difference relation, and the coupled Eq. (10) update are resolved with concrete counterexamples (`Papers.arxiv_2508_16766.exists_nsfdSequentialStep_deceased_neg`, `Papers.arxiv_2508_16766.exists_line604_sum_ne_one`, `Papers.arxiv_2508_16766.exists_nsfdCoupledStep_ne_sequential`) and the unique coupled closed-form solver `Papers.arxiv_2508_16766.nsfdCoupledStep` preserving `Papers.arxiv_2508_16766.epidemicSimplex` unconditionally; see [Formalization Notes](#formalization-notes).
- **Non-Vacuity Across Benchmark Regimes**: Continuous ODE well-posedness, NSFD invariance, Koopman pullback bounds, generator action, and EDMD exactness/optimality are instantiated on all four Table 1 epidemic regimes (COVID-19, Seasonal Influenza, Ebola, Measles) at `Papers.arxiv_2508_16766.standardNormInit` and on `Papers.arxiv_2508_16766.diseaseFreeState`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2508_16766
```

## Formalization Notes

All references below are to the compiled LaTeX source `paper.tex` (`arXiv:2508.16766v1`, strictly lines 91–946 before `\end{document}`). All Lean declarations live in `namespace Papers.arxiv_2508_16766`.

---

### 1. Section 5 (`paper.tex:588–605`): Mortality Difference in Eq. (9) and Simplex Nonnegativity for $\omega > 0$

### Source Statements

- Eq. (9) (`paper.tex:588–594`) defines the step $(s^n, i^n, r^n) \mapsto (s^{n+1}, i^{n+1}, r^{n+1})$ by
  $$
  \frac{s^{n+1} - s^n}{\varphi(k)} = -\beta \frac{s^{n+1} i^n}{1 - d^n} + \omega r^n, \quad
  \frac{i^{n+1} - i^n}{\varphi(k)} = \beta \frac{s^{n+1} i^n}{1 - d^n} - (\gamma + \mu) i^{n+1}, \quad
  \frac{r^{n+1} - r^n}{\varphi(k)} = \gamma i^{n+1} - \omega r^{n+1}.
  $$
- Line 604 (`paper.tex:604`) writes the corresponding mortality update under $d^j = 1 - s^j - i^j - r^j$ (Eq. (5)) as
  $$
  \frac{d^{n+1} - d^n}{\varphi(k)} = \mu i^{n+1} + \omega \frac{r^{n+1} - r^n}{\varphi(k)}.
  $$

### Statement Discrepancy

1. **Missing $\varphi(k)$ cancellation in the mortality balance**: Summing the three equations of Eq. (9) gives
   $$
   \frac{(s^{n+1} + i^{n+1} + r^{n+1}) - (s^n + i^n + r^n)}{\varphi(k)} = -\mu i^{n+1} - \omega (r^{n+1} - r^n),
   $$
   so setting $d^j = 1 - s^j - i^j - r^j$ yields
   $$
   \frac{d^{n+1} - d^n}{\varphi(k)} = \mu i^{n+1} + \omega (r^{n+1} - r^n)
   $$
   (`Papers.arxiv_2508_16766.nsfdSequentialStep_deceased_diff`), rather than line 604's extra division by $\varphi(k)$ on $\omega (r^{n+1} - r^n)$. Consequently, updating $d^{n+1}$ directly by line 604 violates $s^{n+1} + i^{n+1} + r^{n+1} + d^{n+1} = 1$ whenever $\omega > 0$, $\varphi(k) \neq 1$, and $r^{n+1} \neq r^n$.
2. **Simplex exit of Eq. (9) when $\omega > 0$**: Even under $d^{n+1} = 1 - s^{n+1} - i^{n+1} - r^{n+1}$, the discrepancy $\omega (r^{n+1} - r^n)$ can be negative when $r^n$ is large relative to $i^n$ and $d^n$, making $d^{n+1} < 0$.

### Lean Counterexamples and Repaired Formulation (`Papers/arxiv_2508_16766/NSFDScheme.lean`)

- **Simplex exit counterexample** (`Papers.arxiv_2508_16766.exists_nsfdSequentialStep_deceased_neg`): At admissible Table 1 Seasonal Influenza parameters $\beta = 2/5$, $\gamma = 1/5$, $\mu = 1/10000$, $\omega = 3/10$, step size $\varphi = 1/10$, and admissible initial state $x_0 = (1/200, 1/200, 99/100, 0) \in \mathcal{S}$ (`Papers.arxiv_2508_16766.IsAdmissibleInit x₀`), the sequential step `Papers.arxiv_2508_16766.nsfdSequentialStep` produces $d^{1} < 0$ and exits `Papers.arxiv_2508_16766.epidemicSimplex`.
- **Line 604 normalization counterexample** (`Papers.arxiv_2508_16766.exists_line604_sum_ne_one`): At the exact same Seasonal Influenza parameters and initial state $x_0$, the state $d_{\mathrm{bad}} := x_{0,3} + \varphi(\mu y_1 + \omega(y_2 - x_{0,2})/\varphi)$ satisfies line 604 while $y_0 + y_1 + y_2 + d_{\mathrm{bad}} \neq 1$.
- **Exact repaired conditions**:
  - `Papers.arxiv_2508_16766.nsfdSequentialStep_deceased_diff` establishes the exact algebraic difference $(y_3 - x_3)/\varphi = \mu y_1 + \omega (y_2 - x_2)$ for Eq. (9).
  - `Papers.arxiv_2508_16766.nsfdSequentialStep_mem_epidemicSimplex_of_omega_zero`, `Papers.arxiv_2508_16766.nsfdSequentialStep_mem_epidemicSimplex_iff`, and `Papers.arxiv_2508_16766.nsfdSequentialStep_mem_epidemicSimplex_of_threshold` establish exact nonnegativity when $\omega = 0$ and the sharp algebraic threshold preserving $\mathcal{S}$ when $\omega > 0$.

---

### 2. Section 5 (`paper.tex:624–645`): Coupled Structure and Unconditional Invariance of Eq. (10)

### Source Statement

Line 624 (`paper.tex:624`) states that Eq. (9) can be rewritten and solved sequentially as Eq. (10) (`paper.tex:625–632`), where $s^{n+1}$ has numerator $s^n + \omega r^{n+1} \varphi(k)$, $i^{n+1}$ uses $s^{n+1}$, $r^{n+1}$ uses $i^{n+1}$, and $d^{n+1} = 1 - s^{n+1} - i^{n+1} - r^{n+1}$. Lines 642–645 further state that Eq. (10) keeps all compartments nonnegative and summing to $1$.

### Statement Discrepancy

- When $\omega = 0$, the term $\omega r^{n+1}$ vanishes, so Eq. (9) and Eq. (10) coincide and admit the same sequential evaluation (`Papers.arxiv_2508_16766.nsfdCoupledStep_omega_zero_eq_sequential`).
- When $\omega > 0$, Eq. (10) differs from Eq. (9) by replacing $\omega r^n$ with $\omega r^{n+1}$ in the susceptible equation. As a result, the first three equations of Eq. (10) form a **linearly coupled** $3 \times 3$ system for $(s^{n+1}, i^{n+1}, r^{n+1})$ rather than a sequentially decoupled triangular update, and its unique solution differs strictly from Eq. (9) (`Papers.arxiv_2508_16766.exists_nsfdCoupledStep_ne_sequential`).

### Lean Disproof, Repaired Closed-Form Solver, and Invariance (`Papers/arxiv_2508_16766/NSFDScheme.lean`)

- **Scheme non-equivalence counterexample** (`Papers.arxiv_2508_16766.exists_nsfdCoupledStep_ne_sequential`): Under the admissible Table 1 Seasonal Influenza parameters and initial state $x_0 = (1/200, 1/200, 99/100, 0) \in \mathcal{S}$, the unique solution `Papers.arxiv_2508_16766.nsfdCoupledStep` of Eq. (10) remains in `Papers.arxiv_2508_16766.epidemicSimplex` whereas the unique solution `Papers.arxiv_2508_16766.nsfdSequentialStep` of Eq. (9) exits it, so the two updates are strictly unequal.
- Eliminating $(s^{n+1}, i^{n+1}, r^{n+1})$ in Eq. (10) produces the closed-form solver `Papers.arxiv_2508_16766.nsfdCoupledStep` with determinant `Papers.arxiv_2508_16766.nsfdCoupledDet`:
  - `Papers.arxiv_2508_16766.one_le_nsfdCoupledDet` and `Papers.arxiv_2508_16766.det_pos`: prove $\mathrm{det} \ge 1 > 0$ for all nonnegative parameters, $\varphi \ge 0$, and $x \in \mathcal{S}$.
  - `Papers.arxiv_2508_16766.nsfdCoupledStep_satisfies_E5_1` and `Papers.arxiv_2508_16766.existsUnique_sol_E5_1`: prove that `nsfdCoupledStep` is the unique solution of Eq. (10).
  - `Papers.arxiv_2508_16766.nsfdCoupledStep_deceased_eq`: proves $(d^{n+1} - d^n)/\varphi(k) = \mu i^{n+1}$ exactly (zero $\omega$ discrepancy).
  - `Papers.arxiv_2508_16766.nsfdCoupledStep_mem_epidemicSimplex` and `Papers.arxiv_2508_16766.nsfdCoupledStep_strict_pos`: prove unconditional simplex invariance and positivity preservation of Eq. (10) for all $\beta, \gamma, \mu, \omega, \varphi \ge 0$ without needing any threshold restriction.
