# Mutual Compatibility/Incompatibility of Quasi-Hermitian Quantum Observables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miloslav Znojil, *Mutual compatibility/incompatibility of quasi-Hermitian quantum observables*, `arXiv:2505.00791v1` (`Symmetry` 17 (2025) 708), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Displayed One-Parameter Formula for the $3 \times 3$ Metric Linear System (Section 5)

- **Source location**: Section 5, unnumbered display equations following Eq.  (lines 1270–1287 of `main.tex` in `arXiv:2505.00791v1`).
- **Note**: For the $3 \times 3$ benchmark matrices $A_1(1/2)$ (`exampleA₁Half`) and $A_2(1/2)$ (`exampleA₂Half`) with Dyson diagonalizers $\Omega_1(1/2)$ (`exampleOmega₁Half`) and $\Omega_2(1/2)$ (`exampleOmega₂Half`), Section 5 displays a one-parameter family of complex weights $(x_1, x_2, x_3, y_1, y_2, y_3)$ in terms of $\varrho$ (`paperAnsatzX`, `paperAnsatzY`) as a solution to the linear matrix equation
  $$\Omega_1(1/2)^\dagger \mathrm{diag}(x_1, x_2, x_3) \Omega_1(1/2) = \Omega_2(1/2)^\dagger \mathrm{diag}(y_1, y_2, y_3) \Omega_2(1/2).$$
  Direct expansion of the $(0, 1)$ entry shows that at $\varrho = 1$ (and hence for every $\varrho \neq 0$) the two sides are unequal (`example_paper_formula_not_solution`).
- **Sharp resolution**: Solving the full $3 \times 3$ Hermitian system over $\mathbb{C}^6$ shows that the homogeneous coefficient matrix has full rank $6$: the only solution $(x, y) \in \mathbb{C}^3 \times \mathbb{C}^3$ is $x_1 = x_2 = x_3 = y_1 = y_2 = y_3 = 0$ (`example_half_linear_system_eq_zero`). Consequently, no positive weights exist (`example_half_not_exists_pos_diag`), and the section's main conclusion—that $A_1(1/2)$ and $A_2(1/2)$ share no positive-definite quasi-Hermiticity metric (`example_half_not_mutuallyCompatible`)—holds unconditionally.
- **Lean declarations**: `Papers.arxiv_2505_00791.paperAnsatzX`, `Papers.arxiv_2505_00791.paperAnsatzY`, `Papers.arxiv_2505_00791.example_paper_formula_not_solution`, `Papers.arxiv_2505_00791.example_half_linear_system_eq_zero`, and `Papers.arxiv_2505_00791.example_half_not_mutuallyCompatible` in `Papers/arxiv_2505_00791/ThreeByThreeExample.lean`.

## Source & Attribution

- **Title**: *Mutual compatibility/incompatibility of quasi-Hermitian quantum observables*
- **Author(s)**: Miloslav Znojil
- **Copyright**: Copyright © 2025 Miloslav Znojil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00791 (`arXiv:2505.00791v1`); DOI: https://doi.org/10.3390/sym17050708; Symmetry 17 (2025) 708
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, equivalences, constructive criteria, and $3 \times 3$ case study of `arXiv:2505.00791v1`:

1. **Shared Quasi-Hermiticity Metrics and Dyson Maps** (`Papers/arxiv_2505_00791/Compatibility.lean`):
   - `MutuallyCompatible` and `FamilyMutuallyCompatible`: existence of a common positive-definite Hermitian metric $\Theta$ making two (or $K$) operators simultaneously quasi-Hermitian ($\Theta A_j = A_j^\dagger \Theta$), together with reality of all eigenvalues (`MutuallyCompatible.im_eigenvalue_eq_zero`).
   - `IsDysonDiagonalization` and `dysonMetric`: Dyson similarity $\Omega A \Omega^{-1} = \mathrm{diag}(a)$ ($a \in \mathbb{R}^n$) and the $n$-parameter positive-definite metric family $\Theta(\mathfrak{c}) = \Omega^\dagger \mathfrak{c}^2 \Omega$ ($\mathfrak{c}_i > 0$).
   - Metric-coincidence criterion (`mutuallyCompatible_iff_exists_dysonMetric_eq`, Lemma 1): for observables with pairwise distinct real eigenvalues, mutual compatibility is equivalent to the existence of positive diagonal weights $\mathfrak{c}_1, \mathfrak{c}_2$ such that $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$.
   - Off-diagonal linear elimination (`exists_dysonMetric_eq_iff_offDiag_eq_zero`): with $M = \Omega_1 \Omega_2^{-1}$, $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ holds if and only if $(M^\dagger \mathfrak{c}_1^2 M)_{m,n} = 0$ for all $m < n$ and $\mathfrak{c}_{2,m}^2 = (M^\dagger \mathfrak{c}_1^2 M)_{m,m} > 0$.
   - Unitarity criterion and constructive synthesis (`mutuallyCompatible_iff_exists_scaledIntertwiner_mem_unitaryGroup`, Lemma 2; `constructive_compatible_of_unitary`): $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ is equivalent to $\mathcal{U}(\mathfrak{c}_1, \mathfrak{c}_2) = \mathfrak{c}_1 M \mathfrak{c}_2^{-1} \in \mathrm{U}(n)$, and conversely any $U \in \mathrm{U}(n)$ and invertible $\Omega_1$ yield compatible non-Hermitian observables via $\Omega_2 = \mathfrak{c}_2^{-1} U^\dagger \mathfrak{c}_1 \Omega_1$.
   - Two-dimensional exponential unitary parametrization (`twoByTwoUnitaryGenerator`, `exp_twoByTwoUnitaryGenerator_mem_unitaryGroup`): explicit $2 \times 2$ skew-Hermitian generator $\mathcal{G}(u, \varphi, \chi, \psi)$ whose matrix exponential lies in $\mathrm{U}(2)$.
   - Multi-observable extension (`familyMutuallyCompatible_iff_exists_dysonMetric_eq`, `familyMutuallyCompatible_iff_exists_offDiag_eq_zero`): simultaneous metric-coincidence and off-diagonal linear conditions for $K$-tuples of non-degenerate observables.

2. **Three-Dimensional Benchmark Models and Incompatibility Proof** (`Papers/arxiv_2505_00791/ThreeByThreeExample.lean`):
   - Parametric $3 \times 3$ non-Hermitian models `exampleA₁` ($A_1(s)$) and `exampleA₂` ($A_2(a)$) with real eigenvalues $(0, -2s, 2s)$ and $(0, -2\sqrt{1-a^2}, 2\sqrt{1-a^2})$, together with closed-form Dyson diagonalizers `exampleOmega₁` and `exampleOmega₂Half` at $s = a = 1/2$.
   - Verification that `exampleA₁Half` and `exampleA₂Half` have pairwise distinct real eigenvalues (`exampleEig₁Half_injective`, `exampleEig₂Half_injective`) and are Dyson-diagonalizable (`exampleA₁Half_isDysonDiagonalization`, `exampleA₂Half_isDysonDiagonalization`).
   - Exact rank-$6$ uniqueness of the trivial solution $x = y = 0$ to $\Omega_1(1/2)^\dagger \mathrm{diag}(x) \Omega_1(1/2) = \Omega_2(1/2)^\dagger \mathrm{diag}(y) \Omega_2(1/2)$ (`example_half_linear_system_eq_zero`), disproof of the displayed one-parameter $\varrho$-ansatz (`example_paper_formula_not_solution`), and proof that $A_1(1/2)$ and $A_2(1/2)$ are not mutually compatible (`example_half_not_mutuallyCompatible`).
   - Non-degenerate non-Hermitian compatible $3 \times 3$ witness (`compatibleBenchmarkA₁`, `compatibleBenchmarkA₂`, `compatibleBenchmarkA₂_is_compatible`).

## Section-to-Module Mapping

| Source (`main.tex`, `arXiv:2505.00791v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1–2 (Shared metrics, Dyson maps, inner products) | `Papers/arxiv_2505_00791/Compatibility.lean` | `MutuallyCompatible`, `IsDysonDiagonalization`, `dysonMetric`, `dyson_inner_product_eq` |
| Section 3, Lemma 1 | `Papers/arxiv_2505_00791/Compatibility.lean` | `mutuallyCompatible_of_dysonMetric_eq`, `mutuallyCompatible_iff_exists_dysonMetric_eq` |
| Section 3, Eqs. – | `Papers/arxiv_2505_00791/Compatibility.lean` | `intertwiningMatrix`, `dysonMetric_eq_iff_intertwiningMatrix`, `exists_dysonMetric_eq_iff_offDiag_eq_zero` |
| Section 4, Lemma 2 & Eq.  | `Papers/arxiv_2505_00791/Compatibility.lean` | `scaledIntertwiner`, `mutuallyCompatible_iff_exists_scaledIntertwiner_mem_unitaryGroup`, `constructive_compatible_of_unitary`, `exp_twoByTwoUnitaryGenerator_mem_unitaryGroup` |
| Section 5 ($3 \times 3$ models & incompatibility proof) | `Papers/arxiv_2505_00791/ThreeByThreeExample.lean` | `exampleA₁`, `exampleA₂`, `exampleA₁Half`, `exampleA₂Half`, `example_half_linear_system_eq_zero`, `example_half_not_mutuallyCompatible` |
| Section 5 ($K$-observable generalization) | `Papers/arxiv_2505_00791/Compatibility.lean` | `FamilyMutuallyCompatible`, `familyMutuallyCompatible_iff_exists_dysonMetric_eq`, `familyMutuallyCompatible_iff_exists_offDiag_eq_zero` |
