# `arxiv-2504.17589`: MacWilliams Theory over $\mathbb{Z}_k$ and $\nu$-Functions over Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Swapped arguments in homogeneous Klemm MacWilliams identity (Equation (1.4))**:
   - **Location**: `main.tex`, Section 1.1, Theorem 1, lines 56–59 (`arXiv:2504.17589v1`).
   - **Note**: Equation (1.4) prints
     $$W_{C^{\perp}}(z_1, z_2) = \frac{1}{|C|} W_C(z_2 + (k - 1)z_1, z_2 - z_1),$$
     reversing the two arguments compared to Equation (1.2) and the affine form (1.3) under $z = z_1 / z_2$, where $W_C(z_1, z_2) = \sum_{x \in C} z_1^{w(x)} z_2^{n - w(x)}$.
   - **Counterexample (`Papers.arxiv_2504_17589.klemm_homogeneous_printed_false`)**: For $n = 1$, $k = 2$, $C = \{0\} \subseteq \mathbb{Z}_2^1$ (so $C^{\perp} = \mathbb{Z}_2^1$ and $|C| = 1$), $z_1 = 1$, and $z_2 = 0$, the left-hand side is $W_{C^{\perp}}(1, 0) = 1^0 \cdot 0^1 + 1^1 \cdot 0^0 = 1$, whereas the printed right-hand side is $1^{-1} W_C(0 + 1, 0 - 1) = W_C(1, -1) = 1^0 \cdot (-1)^1 = -1$.
   - **Amended statement (`Papers.arxiv_2504_17589.klemm_homogeneous_macWilliams`)**:
     $$W_{C^{\perp}}(z_1, z_2) = \frac{1}{|C|} W_C(z_2 - z_1, z_2 + (k - 1)z_1).$$

2. **Monicity / free-basis hypothesis for $R = \mathbb{Z}_k[\xi]$ in Theorem 3**:
   - **Location**: `main.tex`, Section 1.1, lines 77–90, and Section 2, line 311 (`arXiv:2504.17589v1`).
   - **Note**: The paper states $R = \mathbb{Z}_k[\xi]$ where $\xi$ is the root of an irreducible polynomial of degree $t$ and implicitly uses that $\{1, \xi, \dots, \xi^{t-1}\}$ is a free $\mathbb{Z}_k$-basis of $R$ of cardinality $k^t$ (line 77), and writes $\mathbb{R}^n$ as a typographical slip for $R^n$ on line 83. For composite $k$, an irreducible polynomial over $\mathbb{Z}_k$ need not be monic unless assumed so (whereas `AdjoinRoot g` for monic $g \in \mathbb{Z}_k[X]$ of degree $t$ always has free $\mathbb{Z}_k$-basis $\{1, \xi, \dots, \xi^{t-1}\}$ by `AdjoinRoot.powerBasisAux'`). We formalize Theorem 3 (`polyRing_complete_weightEnumerator_macWilliams`) for `AdjoinRoot g` with `g.Monic`, which is strictly more general than monic irreducible polynomials over $\mathbb{Z}_k$.

## Source & Attribution

- **Title**: *MacWilliams Theory over $\mathbb{Z}_k$ and $\nu$-functions over Lattices*
- **Author(s)**: Zhiyong Zheng, Fengxia Liu, Kun Tian
- **Copyright**: Copyright © 2025 Zhiyong Zheng, Fengxia Liu, Kun Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17589 (`arXiv:2504.17589v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, properties, and counterexamples in `arXiv:2504.17589v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1.1 & Section 2 (`Defs.lean`, `MatrixMacWilliams.lean`)**:
  - Character orthogonality (2.1), Lemma 2.1 (`indicator_euclideanDual_eq`), vector Poisson summation (2.2) (`vec_poisson_summation`), finite-field MacWilliams identities (1.1)–(1.2) (`finiteField_affine_macWilliams`, `finiteField_homogeneous_macWilliams`), and Theorem 1 / Klemm's MacWilliams identities (1.3)–(1.4) (`klemm_affine_macWilliams`, `klemm_homogeneous_macWilliams`, with the argument-order discrepancy in printed (1.4) corrected and documented in `## Formalization Notes`).
  - Effective length weight (`effectiveWeight`), product block codes (`blockCode`, `dualBlockCode`), $m$-tuple support enumerator (`mTupleWeightEnumerator`), Definition 2.1 matrix finite Fourier transform (`matrixFourierTransform`) and inversion (`matrixFourierTransform_inversion`), Lemma 2.2 (`indicator_dualBlockCode_eq`), Lemma 2.3 (`matrix_poisson_summation`), and Theorem 2 (`mTuple_macWilliams_identity`, `mTuple_macWilliams_poly`).
  - Theorem 3 (`polyRing_complete_weightEnumerator_macWilliams`) over quotient polynomial rings `AdjoinRoot g` for monic $g \in \mathbb{Z}_k[X]$ of degree $t$ (`g.Monic`, which ensures `{1, ξ, …, ξ^{t-1}}` is a free $\mathbb{Z}_k$-basis; see `## Formalization Notes` regarding irreducibility/monicity over composite $k$).
- **Section 1.2 & Section 3 (`LatticeNuFunction.lean`)**:
  - Lattice $L^1$-norm (`l1Norm`), $\nu$-function (`nuFunction`, plus `intNuFunction`), Construction $A_k(C)$ lattices in `EuclideanSpace ℝ (Fin n)` (`constructionALattice`) with `DiscreteTopology` and `IsZLattice ℝ` instances, Property (`alpha_beta_symmetry`), Lemma 3.1 (`nuFunction_three_smul`, `nuFunction_three_smul_nat`), Lemma 3.2 (`dual_constructionALattice_three`), Lemma 3.3 (`nuFunction_constructionALattice_three`, `intNuFunction_constructionALattice_three`), Lemma 3.4 (`card_mul_covolume_constructionALattice_three`), and Theorem 4 (`ternary_lattice_nuFunction_macWilliams`).
- **Section 4 (`Counterexamples.lean`)**:
  - Solé's 1995 conjecture predicate (`soleNuConjecture`), 1D closed-form $\nu$-function formulas on $c\mathbb{Z}$ and $A_k(\{0\})^*$ (`nuFunction_smul_constructionALattice_one_bot`, `nuFunction_constructionALattice_bot_oneDim`, `nuFunction_dual_constructionALattice_bot_oneDim`), explicit disproofs of Solé's conjecture for $k = 5, \alpha = 1$ (`soleNuConjecture_counterexample_k5`) and $k = 3, \beta = 1$ (`soleNuConjecture_counterexample_k3`), and an explicit counterexample to printed Equation (1.4) (`klemm_homogeneous_printed_false`).

*Note on Table 1*: Table 1 in Section 4 lists floating-point approximations for $k = 3, \dots, 10$ at $\beta = 1$; we formalize the exact counterexamples for $k = 5$ (Eq. (4.1)) and $k = 3$ (Table 1) rigorously via proven rational exponential bounds (`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`) without axiomatizing decimal approximations.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2504_17589.Defs`](Papers/arxiv_2504_17589/Defs.lean) | Additive characters, Lemma 2.1, Poisson summation, Theorem 1, `m`-tuple setup, Definition 2.1 |
| [`Papers.arxiv_2504_17589.MatrixMacWilliams`](Papers/arxiv_2504_17589/MatrixMacWilliams.lean) | Lemmas 2.2–2.3, Theorem 2 (`m`-tuple MacWilliams), Theorem 3 (complete weight enumerator over `AdjoinRoot g`) |
| [`Papers.arxiv_2504_17589.LatticeNuFunction`](Papers/arxiv_2504_17589/LatticeNuFunction.lean) | `l1Norm`, `nuFunction`, `constructionALattice`, Property, Lemmas 3.1–3.4, Theorem 4 |
| [`Papers.arxiv_2504_17589.Counterexamples`](Papers/arxiv_2504_17589/Counterexamples.lean) | Solé's conjecture predicate, 1D `nuFunction` formulas, Section 4 counterexamples, Eq. (1.4) witness |
| [`Papers.arxiv_2504_17589`](Papers/arxiv_2504_17589/) | Root export module |
