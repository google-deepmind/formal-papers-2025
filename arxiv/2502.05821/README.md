# Probabilistic Construction of Some Extremal $p$-Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: *Probabilistic construction of some extremal $p$-groups*
- **Authors**: Sean Eberhard, Luca Sabatini
- **Version**: `arXiv:2502.05821v2` (`https://arxiv.org/abs/2502.05821`)
- **Journal / DOI**: *Journal of Algebra* (2025), DOI `10.1016/j.jalgebra.2025.06.013`
- **Lean Namespace**: `Papers.arxiv_2502_05821` (`Papers/arxiv-2502.05821.lean`)

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, main existence theorems, and explicit Appendix A.2 computational witnesses from `main.tex` (`arXiv:2502.05821v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Extremal bounds for ab-maximal and $d$-maximal $p$-groups (Section 2)**:
   - Thompson's theorem (`Theorem 2.1`: $G' \le Z(G)$ for ab-maximal $p$-groups) and the sharp bound $|G : G'| \ge |Z(G)| p^3$ for nonabelian ab-maximal $p$-groups (`Lemma 2.2`).
   - Structural properties of extremal ab-maximal $p$-groups (`Lemma 2.5`: $G' = Z(G)$, elementary abelian $G/G'$ and $G'$, exponent $p$ or $p^2$) and exclusion of $|G| = p^7$ via Alperin's theorem (`Lemma 2.6`).
   - Laffey's theorem (`Theorem 2.7`: $G' \le Z(G)$, $G' = \Phi(G)$, exponent dividing $p^2$ for $d$-maximal $p$-groups with $p$ odd) and the sharp bound $|G : G'| \ge |G'| p^2$ (`Lemma 2.8`), together with the explicit order-$p^4$ extremal $d$-maximal witness.
2. **Higman group construction and linear-algebraic reduction (Section 3)**:
   - Explicit group $G_{B, F}$ on $\mathbb{F}_p^n \times \mathbb{F}_p^m$ in the Higman class $\mathcal{H}_p(n, m)$ associated to an alternating bilinear map $B : \mathbb{F}_p^n \times \mathbb{F}_p^n \to \mathbb{F}_p^m$ and a linear ($p \ne 2$) or quadratic ($p = 2$) power map $F : \mathbb{F}_p^n \to \mathbb{F}_p^m$.
   - `Proposition 3.1`: characterization of ab-maximality via $\dim(W / B(U, U)) < \dim(V / U)$ and of $d$-maximality via $\dim(W / (B(U, U) + F(U))) < \dim(V / U)$ for all proper subspaces $U < V$.
3. **Probabilistic existence and Poisson limit (Section 4 & Appendix A)**:
   - `Lemma 4.2`: $\dim \sum_{i=1}^k H_i \wedge H_i \ge \dim \sum_{i=1}^k H_i$ for distinct $3$-dimensional subspaces $H_1, \dots, H_k \le \mathbb{F}_p^n$, with equality if and only if $H_1, \dots, H_k$ are linearly independent.
   - `Proposition 4.1` and `Appendix A.1`: Poisson convergence with parameter $\lambda_p = \prod_{j=1}^3 (1 - p^{-j})^{-1}$ for the number of totally isotropic $3$-dimensional subspaces of a uniform random alternating map $B \in \mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^{n-3})$, and positive avoidance probability when $(p \ge 13 \wedge n \ge 12)$ or $(p \ge 2 \wedge n \ge 160)$ (with limiting probability $e^{-\lambda_p}$ as $n \to \infty$).
   - `Proposition 4.4` and `Proposition 4.5` with `Appendix A.2`: existence and asymptotic probability-$1$ avoidance of bad subspaces for random alternating maps with a surjective linear map ($p$ odd, $n \ge 2$) and random quadratic maps over $\mathbb{F}_2$ ($n \ge 2$, including verified explicit witnesses for $n \in \{3, 4, 5, 6\}$).
4. **Main existence theorems (Section 1)**:
   - `Theorem 1.1` (`exists_extremalAbMaximal`): existence of extremal ab-maximal $p$-groups $G \in \mathcal{H}_p(n, n - 3)$ (of exponent $p$ when $p \ne 2$) with $[G : G'] = p^n$ and $|G'| = p^{n - 3}$ whenever $(p \ge 13 \wedge n \ge 12)$ or $(p \ge 2 \wedge n \ge 160)$.
   - `Theorem 1.2` (`exists_dMaximal`, `exists_extremalDMaximal`): existence of $d$-maximal $p$-groups with $[G : G'] = p^n$ and $|G'| = p^{n - 2}$ for every prime $p$ and $n \ge 2$ (extremal $d$-maximal for all $n \ge 3$).

*(Note: Section 5 consists solely of open problems of Mann, Pyber, and Ol'shanskii rather than theorems proved in the paper.)*

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.05821.lean` | Root export | Re-exports all 11 modules below |
| `Papers/arxiv-2502.05821/GroupTheoryDefs.lean` | Sections 1–3 | `IsAbMaximal`, `IsDMaximal`, `IsExtremalAbMaximal`, `IsExtremalDMaximal`, `HigmanClass`, small witnesses |
| `Papers/arxiv-2502.05821/ThompsonLaffey.lean` | Section 2 | `IsAbMaximal.commutator_le_center`, `IsAbMaximal.natCard_center_mul_cube_le_index_commutator`, `IsDMaximal.commutator_le_center_of_odd`, `IsDMaximal.natCard_commutator_mul_sq_le_index_commutator_of_odd` |
| `Papers/arxiv-2502.05821/ExteriorIsotropy.lean` | Section 4 (`Lemma 4.2`) | `wedgeSq`, `bilinSpan`, `finrank_iSup_le_finrank_iSup_wedgeSq`, `finrank_iSup_wedgeSq_eq_iff` |
| `Papers/arxiv-2502.05821/HigmanAlperin.lean` | Sections 2.1 & 3 | `exists_three_dim_totally_isotropic_of_finrank_five`, `not_isExtremalAbMaximal_of_natCard_eq_pow_seven`, `HigmanClass.le_half_mul_succ` |
| `Papers/arxiv-2502.05821/HigmanReduction.lean` | Sections 2.2 & 3 | `HigmanGroup`, `higmanClass_higmanGroup`, `prop_reduction_abMaximal`, `prop_reduction_dMaximal`, `exists_isExtremalDMaximal_natCard_pow_four` |
| `Papers/arxiv-2502.05821/PoissonBounds.lean` | Section 4 | `poissonLambda`, `tendsto_descFactorial_qBinom_three_atTop`, `qBinom_le_neumannPraeger`, `qBinom_le_four_mul_pow` |
| `Papers/arxiv-2502.05821/SectionFourBounds.lean` | Section 4 & Appendix A.1 | `sum_high_dim_bound_le`, `sum_prop41_qBinom_error_bound_le`, `prop43_bound_lt_one`, `prop44_bound_lt_one` |
| `Papers/arxiv-2502.05821/BonferroniBounds.lean` | Appendix A.1 | `bonferroni_bound_large_prime_lt_one`, `bonferroni_bound_large_dim_lt_one` |
| `Papers/arxiv-2502.05821/RandomAltMaps.lean` | Section 4 (`Props 4.1, 4.4`) | `uniformAltBilinMeasure`, `tendstoInDistribution_badAltThreeCount_poisson`, `exists_no_badAltSubspace`, `tendsto_probReal_no_badAltSubspace_atTop`, `exists_no_badAltWithLinear` |
| `Papers/arxiv-2502.05821/QuadraticCharTwo.lean` | Section 4 (`Prop 4.5`) & App. A.2 | `QuadParamTwo`, `uniformQuadTwoMeasure`, `witnessQuadThree`..`witnessQuadSix`, `exists_no_badQuadSubspace`, `exists_isDMaximal_higmanGroup_two` |
| `Papers/arxiv-2502.05821/MainTheorems.lean` | Section 1 (`Thms 1.1, 1.2`) | `exists_extremalAbMaximal_of_large_prime`, `exists_extremalAbMaximal_of_large_dim`, `exists_extremalAbMaximal`, `exists_dMaximal`, `exists_extremalDMaximal` |

## Formalization Notes

- **Proposition 3.1 (`prop_reduction_abMaximal`, `prop_reduction_dMaximal`)**: The Lean formalization includes the non-degeneracy side condition `0 < n ∨ m = 0`. When $n = 0$ and $m > 0$, $V = \mathbb{F}_p^0$ has no proper subspaces, so conditions (2) and (4) hold vacuously whereas $B(V, V) = W = \mathbb{F}_p^m$ is impossible. Adding `0 < n ∨ m = 0` rules out this degenerate boundary case without affecting any genuine instance ($n \ge 1$ or $m = 0$).
- All theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Probabilistic construction of some extremal p-groups*
- **Author(s)**: Sean Eberhard, Luca Sabatini
- **Copyright**: Copyright © 2025 Sean Eberhard, Luca Sabatini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05821 (`arXiv:2502.05821`); DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
