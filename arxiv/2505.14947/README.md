# Formalization of *A finite dimensional trace formula* (`arXiv:2505.14947v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`, 2025), constructed on top of `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations scoped strictly inside `namespace Papers.arxiv_2505_14947`.

## Formalization Notes

This file documents mathematical statement discrepancies observed in the compiled source text `document.tex` of Tianhong Zhao, *A finite dimensional trace formula* (`arXiv:2505.14947v1`, 2025), together with the mechanized counterexamples and adjusted formulations in `Papers/arxiv-2505.14947/`.

### 1. Theorem 1.1 and Theorem 2.4 (`document.tex`, lines 99–103 and 185–200): Divergence of the Unpaired Right-Hand Side on $\mathcal{S}(\mathbb{R})$ Without Growth/Pairing Assumptions

- **Compiled claim in `arXiv:2505.14947v1`**:
  In Theorem 2.4 (`document.tex`, lines 185–200) and its summary Theorem 1.1 (lines 99–103; Theorem 1.1 also alludes informally to `"with some growth condition"` in the introductory prose on line 99), the paper assumes that $U(k)$ is a smooth family of unitary matrices, $A(k)$ is a smooth uniformly bounded matrix family, $f(k) = \det(U(k) - I)$ has only simple zeros with nonzero eigenvalue speed, and the Fourier-trace coefficients $c_m(g) = \int_{-\infty}^\infty \mathrm{tr}(U(k)^m A(k))\, g(k)\, dk$ are absolutely summable on $\mathcal{S}(\mathbb{R})$, and concludes that
  $$\frac{1}{2\pi} \sum_{m \in \mathbb{Z}} \mathrm{tr}(U(k)^m A(k)) = \sum_{k_0} \frac{\langle \lambda(k_0) \mid A(k_0) \mid \lambda(k_0) \rangle}{|\langle \lambda(k_0) \mid U'(k_0) \mid \lambda(k_0) \rangle|}\, \delta(k - k_0)$$
  converges in the sense of tempered distributions on $\mathcal{S}(\mathbb{R})$.

- **Mathematical issue**:
  When $A(k)$ is sign-indefinite (unlike Theorem 2.2, where weights are positive, or Corollary 2.5 / Theorem 1.2, where weights have constant phase $i$), pairs of nearby simple roots $(k_0, k_0')$ of $\det(U(k) - I)$ with opposite Rayleigh signs and rapid local slowing of the eigenphases can cancel inside the Fourier trace integral $\int \mathrm{tr}(U(k)^m A(k))\, g(k)\, dk$ so that $\sum_{m \in \mathbb{Z}} |c_m(g)| < \infty$ holds for every $g \in \mathcal{S}(\mathbb{R})$, while the individual inverse-speed point-mass coefficients grow super-polynomially and the unpaired right-hand side series $\sum_{k_0} c(k_0)\, \delta(k - k_0)$ diverges in $\mathcal{S}'(\mathbb{R})$.

- **Mechanized counterexample (`Papers/arxiv-2505.14947/`)**:
  In `Papers/arxiv-2505.14947/ErrataCounterexample.lean`, `Papers/arxiv-2505.14947/ErrataFourier.lean`, and `Papers/arxiv-2505.14947/Errata.lean`, we construct a smooth $2 \times 2$ diagonal unitary matrix family `counterexampleU` and constant uniformly bounded matrix `counterexampleA = diag(1, -1)` satisfying all literal hypotheses of Theorem 2.4:
  - `counterexampleU_mem_unitaryGroup`, `contDiff_counterexampleU`, `contDiff_counterexampleA`, `isUniformlyBoundedMatrix_counterexampleA`;
  - `hasSimpleUnitZeros_counterexampleU` and `eigenvalue_speed_ne_zero_counterexampleU` (every zero of $\det(U(k) - I)$ is simple and both eigenphases have positive derivative everywhere);
  - `summable_norm_weightedTraceDist_counterexample`: for every $g \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, $\sum_{m \in \mathbb{Z}} \|\mathrm{weightedTraceDist}\ \mathrm{counterexampleU}\ \mathrm{counterexampleA}\ m\ g\| < \infty$;
  - `not_tendsto_rhsPointMass_gaussian_counterexample`, `not_summable_rhsPointMass_counterexample`, and `not_tendsto_symmetric_partial_sum_rhsPointMass_gaussian`: when tested against the Gaussian `gaussianSchwartz` ($k \mapsto e^{-k^2}$), the individual point-mass terms tend to $+\infty$, so the unpaired point-mass series is not `Summable` in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ and even symmetric partial sums over $|k_0| \le R$ fail to converge as $R \to +\infty$.

- **Adjusted formulations proved in Lean (`Papers/arxiv-2505.14947/WeightedTraceFormula.lean`)**:
  We formalize three complementary sharp versions under standard Lean axioms:
  1. `theorem_2_4_weighted_trace_formula_hasCompactSupport`: exact statement on compactly supported test functions $g \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ without any extra growth assumption on the right-hand side;
  2. `theorem_2_4_weighted_trace_formula_of_summable_rhs`: full $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ `HasSum` equality assuming summability of the spectral point-mass series on $\mathcal{S}(\mathbb{R}, \mathbb{C})$;
  3. `theorem_2_4_weighted_trace_formula` and `theorem_1_1_weighted_trace_formula`: full $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ `HasSum` equality (and Abel–Poisson limit `theorem_2_4_abelPoisson_eigenvalue_limit`) assuming a local unit-interval polynomial growth bound $\sum_{k_0 \in [m - 1/2, m + 1/2]} |c(k_0)| \le C(1 + |m|)^K$ on the spectral weights.

  By contrast, for the unweighted trace formula (`theorem_2_2_unweighted_trace_formula` in `UnweightedTraceFormula.lean`) and positive-generator trace formula (`corollary_2_5_positive_generator_trace_formula` and `theorem_1_2_positive_generator_trace_formula` in `WeightedTraceFormula.lean`), constant-phase positivity of the point-mass weights automatically yields local polynomial growth from Fourier-trace summability on $\mathcal{S}(\mathbb{R}, \mathbb{C})$, so no extra right-hand side hypothesis is required.

## Source & Attribution

- **Title**: *A finite dimensional trace formula*
- **Author(s)**: Tianhong Zhao
- **Copyright**: Copyright © 2025 Tianhong Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14947 (`arXiv:2505.14947v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theorem 1.1 and Theorem 2.4 (`## Formalization Notes`)**: Under the literal standing assumptions stated in `arXiv:2505.14947v1` (Theorem 2.4, `document.tex` lines 185–200, and Theorem 1.1, lines 99–103), Fourier-trace summability on $\mathcal{S}(\mathbb{R})$ alone does not imply convergence of the unpaired point-mass sum $\sum_{k_0} c(k_0)\, \delta(k - k_0)$ in $\mathcal{S}'(\mathbb{R})$ when $A(k)$ is sign-indefinite. We formalize a smooth $2 \times 2$ unitary dipole counterexample (`ErrataCounterexample.lean`, `ErrataFourier.lean`, `Errata.lean`) together with three sharp amended theorems (`WeightedTraceFormula.lean`): on compactly supported Schwartz functions (`theorem_2_4_weighted_trace_formula_hasCompactSupport`), under summable spectral point masses (`theorem_2_4_weighted_trace_formula_of_summable_rhs`), and under a local unit-interval polynomial growth bound on spectral weights (`theorem_2_4_weighted_trace_formula`, `theorem_1_1_weighted_trace_formula`).
- **Expository remarks**: All mathematical theorems, lemmas, corollaries, examples, and identities in `document.tex` are formalized; the software visualization remark in Section 3 (line 225) has no mathematical statement beyond the Abel–Poisson and Newton-remainder identities formalized in `EigenvalueSpeed.lean`, `UnweightedTraceFormula.lean`, and `NewtonIdentities.lean`.

## Module Map

### Supporting Reusable Prerequisite
- [`PaperLib/Analysis/Matrix/SimpleEigenvalue.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/SimpleEigenvalue.lean): Jacobi adjugate-trace identity for the characteristic polynomial, local smooth simple eigenvalue/unit-eigenvector branches, Hellmann–Feynman derivative formula at normal matrices, determinant-derivative simplicity criterion, and $2 \times 2$ positive/sharpness examples.

### Paper Formalization (`Papers.arxiv_2505_14947`)
- [`Papers/arxiv-2505.14947.lean`](Papers/arxiv_2505_14947/): root export module importing all 13 paper modules.
- [`Defs.lean`](Papers/arxiv_2505_14947/Defs.lean): `spectralDet`, `HasSimpleUnitZeros`, `fixedSubspace`, `fixedSpaceProj`, `fixedProjMatrix`, `fixedRayleigh`, `eigenvalueSpeed`, `unitaryGenerator`, `IsUniformlyBoundedMatrix`, `boundedFunToTemperedDist`, `weightedTraceDist`, `traceDist`, `exists_hasSum_temperedDistribution_of_forall_summable`, `crystallineDiag`, `crystallineUnitary`, and `newtonRemainder`.
- [`PoissonAndErgodic.lean`](Papers/arxiv_2505_14947/PoissonAndErgodic.lean): Theorem 2.1 (circle Poisson summation on $S^1$), line Poisson summation and $\delta(e^{2\pi i t} - 1)$ pullback in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$, and Von Neumann's mean ergodic theorem for unitary matrices.
- [`EigenvalueSpeed.lean`](Papers/arxiv_2505_14947/EigenvalueSpeed.lean): Lemma 2.3 (Hellmann–Feynman eigenvalue speed and local unitary eigenpair branch), spectral Abel–Poisson matrix trace formula, unitary resolvent identity, and dominated-convergence / Abel-limit lemmas.
- [`LocalPoissonLimits.lean`](Papers/arxiv_2505_14947/LocalPoissonLimits.lean): zero-free resolvent decay and local simple-zero rank-one splitting / scalar phase-pullback Abel–Poisson limits as $t \to 1^-$.
- [`UnweightedTraceFormula.lean`](Papers/arxiv_2505_14947/UnweightedTraceFormula.lean): local finiteness of roots under `HasSimpleUnitZeros`, compact-support weighted trace formula, nonnegativity-induced polynomial-growth bridge, and Theorem 2.2 (`theorem_2_2_unweighted_trace_formula`, `theorem_2_2_abelPoisson_eigenvalue_limit`).
- [`WeightedTraceFormula.lean`](Papers/arxiv_2505_14947/WeightedTraceFormula.lean): Theorem 2.4 & Theorem 1.1 (compact-support, summable-RHS, polynomial-growth, and Abel–Poisson forms) and Corollary 2.5 & Theorem 1.2 (positive-generator trace formula).
- [`CrystallineExpansion.lean`](Papers/arxiv_2505_14947/CrystallineExpansion.lean): Example 2.1 algebraic path-sum Fourier expansion (`trace_crystallineUnitary_zpow_mul`), local frequency finiteness (`finite_crystalline_frequencies_le`), and distributional rewrite (`weightedTraceDist_crystallineUnitary_eq`).
- [`CrystallineBounds.lean`](Papers/arxiv_2505_14947/CrystallineBounds.lean): uniform path-sum coefficient bound (`norm_crystallineCoeff_le`), unconditional $O(|m|^{-2})$ Schwartz Fourier-trace summability (`summable_crystalline_weightedTraceDist`), uniform Jensen zero-counting bound (`card_zeros_Icc_crystallineUnitary_le`), and degree-$0$ spectral weight bound (`crystalline_polyGrowth_Icc`) for $\ell_r > 0$.
- [`CrystallineExample.lean`](Papers/arxiv_2505_14947/CrystallineExample.lean): unconditional Example 2.1 crystalline trace formulas (`example_2_1_crystalline_trace_formula_hasCompactSupport`, `example_2_1_crystalline_trace_formula`) and concrete non-abelian $2 \times 2$ joint witness (`crystallineWitness_joint_trace_formulas`).
- [`NewtonIdentities.lean`](Papers/arxiv_2505_14947/NewtonIdentities.lean): Section 3 Cayley–Hamilton identity, doubly-infinite $\mathbb{Z}$-indexed Newton trace identities, boundary cancellation, uniform remainder bound, and division identity.
- [`ErrataCounterexample.lean`](Papers/arxiv_2505_14947/ErrataCounterexample.lean), [`ErrataFourier.lean`](Papers/arxiv_2505_14947/ErrataFourier.lean), [`Errata.lean`](Papers/arxiv_2505_14947/Errata.lean): $2 \times 2$ smooth unitary dipole counterexample establishing divergence of the unpaired point-mass sum in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ under the literal assumptions of Theorems 1.1 and 2.4.

## Source Correspondence

| Source Location (`document.tex`, `arXiv:2505.14947v1`) | Lean Declarations (`Papers.arxiv_2505_14947`) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (lines 99–103) | `theorem_1_1_weighted_trace_formula` | Repaired with local polynomial-growth condition on spectral weights (see `## Formalization Notes`) |
| Section 1, Theorem 1.2 (lines 104–107) | `theorem_1_2_positive_generator_trace_formula` | Positive-definite generator; no extra RHS growth assumption required |
| Section 2, Theorem 2.1 (lines 111–116) | `tendsto_integral_poissonKernel_mul_circle`, `tendsto_integral_poissonKernel_mul_periodic`, `theorem_2_1_circle_fourier` | Both Abel–Poisson $t \to 1^-$ kernel limit and Fourier-summable form |
| Section 2, line Poisson & Dirac pullback (lines 117–124) | `poissonSummation_line_schwartz`, `poissonPullback_line_schwartz`, `poissonSummation_line_temperedDist`, `poissonPullback_line_temperedDist` | Proved in $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ |
| Section 2, Von Neumann unitary ergodic theorem (lines 131–139) | `tendsto_symmetricAverage_unitary_matrix`, `tendsto_symmetricAverage_two_mul_add_one_unitary_matrix`, `tendsto_trace_symmetricAverage_unitary`, `fixedProjMatrix_eq_zero_iff_not_hasEigenvalue_one`, `fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero` | Symmetric averages $(2N)^{-1}\sum_{m=-N}^N U^m$ and $(2N+1)^{-1}\sum_{m=-N}^N U^m$ |
| Section 2, Theorem 2.2 (lines 140–171) | `theorem_2_2_unweighted_trace_formula`, `theorem_2_2_abelPoisson_eigenvalue_limit`, `summable_inv_speed_mul_of_forall_summable`, `exists_pos_tendsto_scalar_eigenvalue_poisson_simple_zero` | Unconditional automatic RHS summability from Fourier-trace summability |
| Section 2, Lemma 2.3 (lines 173–183) | `exists_contDiffAt_unitary_simple_eigenpair_at_one`, `lemma_2_3_eigenvalue_speed` | Derives nonzero eigenvalue speed directly from `HasSimpleUnitZeros` |
| Section 2, Theorem 2.4 (lines 185–200) | `theorem_2_4_weighted_trace_formula_hasCompactSupport`, `theorem_2_4_weighted_trace_formula_of_summable_rhs`, `theorem_2_4_weighted_trace_formula`, `theorem_2_4_abelPoisson_eigenvalue_limit` | Plus counterexample `not_summable_rhsPointMass_counterexample` in `Errata.lean` |
| Section 2, Corollary 2.5 (lines 201–208) | `weightedPointMassCoeff_deriv_eq_I_of_posDef`, `corollary_2_5_positive_generator_trace_formula` | Positive-definite generator; automatic Dirac-comb summability |
| Section 2, Example 2.1 (lines 209–222) | `crystallineIndexSet`, `crystallineCoeff`, `trace_crystallineUnitary_zpow_mul`, `finite_crystalline_frequencies_le`, `norm_crystallineCoeff_le`, `summable_crystalline_weightedTraceDist`, `card_zeros_Icc_crystallineUnitary_le`, `crystalline_polyGrowth_Icc`, `example_2_1_crystalline_trace_formula_hasCompactSupport`, `example_2_1_crystalline_trace_formula`, `crystallineWitness_joint_trace_formulas` | Path-sum Fourier expansion, unconditional Fourier/spectral summability from $\ell_r > 0$, and non-abelian $2 \times 2$ witness |
| Section 3, Cayley–Hamilton & Newton remainder (lines 224–251) | `cayleyHamilton_matrix`, `cayleyHamilton_unitary`, `newton_identity_zpow`, `newtonRemainder_eq_boundary_sum`, `norm_newtonRemainder_le_uniform`, `exists_uniform_bound_newtonRemainder`, `sum_trace_zpow_eq_newtonRemainder_div_det` | Uniform bound in $N$ and $k$ and division identity away from $\det(I - U(k)) = 0$ |

## Verification

Verified on a single frozen commit under `lean-toolchain` (`v4.36.0`):

- `lake build PaperLib.Analysis.Matrix.SimpleEigenvalue`
- `lake exe runLinter --no-build PaperLib.Analysis.Matrix.SimpleEigenvalue`
- `lake exe module-system 'Papers.arxiv_2505_14947' PaperLib.Analysis.Matrix.SimpleEigenvalue`
- `lake exe axioms --module 'Papers.arxiv_2505_14947'` and `lake exe axioms --module PaperLib.Analysis.Matrix.SimpleEigenvalue`
