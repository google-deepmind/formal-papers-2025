# Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological Signal Processing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kurt Butler, Guanchao Feng, and Petar M. Djurić**, *"Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological Signal Processing"*, `arXiv:2510.06165v2` (ICASSP 2026, pp. 5261–5265), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

Regularity hypotheses (`ContDiff ℝ 1 f` for first-order completeness, `ContDiff ℝ 2 f` for the second-order Hessian integral formulas, symmetry, and marginalization, and `ContDiff ℝ L f` for order-`L` permutation invariance and tensor contraction) are standard standing smoothness conventions for interchanging differentiation and integration and applying Schwarz's theorem.

## Source & Attribution

- **Title**: *Higher-Order Feature Attribution: Bridging Statistics, Explainable AI, and Topological Signal Processing*
- **Author(s)**: Kurt Butler, Guanchao Feng, Petar Djuric
- **Copyright**: Copyright © 2026 Kurt Butler, Guanchao Feng, Petar Djuric (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06165 (`arXiv:2510.06165v2`); DOI: https://doi.org/10.1109/ICASSP55912.2026.11461829; ICASSP 2026 - 2026 IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP), Barcelona, Spain, 2026, pp. 5261-5265
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, analytical formulas, algebraic identities, topological signal representations, and ground-truth polynomial interaction properties in `arXiv:2510.06165v2` are formalized on `EuclideanSpace ℝ (Fin D)` and `SimpleGraph (Fin D)` under standard Lean axioms:

- **Section 2 (`Defs.lean`)**: Straight-line interpolation path $\gamma(\mathbf{x}, t) = t\mathbf{x} + (1 - t)\tilde{\mathbf{x}}$, first-order Integrated Gradients (IG) operator $A_i f(\mathbf{x}) = (x_i - \tilde{x}_i) \int_0^1 \partial_i f(\gamma(\mathbf{x}, t))\,dt$, operator linearity, first-order completeness $f(\mathbf{x}) - f(\tilde{\mathbf{x}}) = \sum_i A_i f(\mathbf{x})$ for $C^1$ functions, and exact closed-form attributions for linear and additive models.
- **Section 3 (`SecondOrder.lean`)**: Smoothness preservation ($f \in C^{n+1} \implies A_i f \in C^n$), analytical Integrated Hessians double-integral formulas for mixed ($i \neq j$, Eq. 6) and repeated ($i = j$, Eq. 7) second-order attributions $a_{ij}(\mathbf{x}) = A_i A_j f(\mathbf{x})$ on $C^2$ functions, operator commutativity $A_i A_j f = A_j A_i f$, marginalization $\sum_j A_i A_j f = A_i f$ (Eq. 8), second-order completeness $\sum_{i,j} A_i A_j f(\mathbf{x}) = f(\mathbf{x}) - f(\tilde{\mathbf{x}})$ (Eq. 9), and diagonal recovery / off-diagonal vanishing on additive and linear models (Eqs. 10–11).
- **Section 3 & Subsection 3.1 (`HigherOrderTopology.lean`)**: Arbitrary $L$-th order iterated attribution operators $A_{i_1} \cdots A_{i_L}$, linearity, full permutation invariance on $C^L$ functions, marginalization across orders, third-order and general $L$-th order completeness, order-$L$ tensor representation (`(Fin L → Fin D) → ℝ`) with last-index tensor contraction, second-order interaction graphs (`SimpleGraph (Fin D)`) with node-to-edge signal conservation, and third-order simplicial edge aggregation $a_{iij} + a_{ijj}$ (Figure 1 and Subsection 3.1).
- **Section 4.1 (`SyntheticExamples.lean`)**: Exact first-, second-, and third-order IG attributions for general multilinear monomials $\prod_{m \in S} x_m$ at baseline $0$, the bivariate monomial example $3 x_1 x_2$, and exact characterization of the second-order interaction graph and third-order cubic vs. quadratic interaction structure for the 8-feature synthetic benchmark polynomial $f(\mathbf{x}) = 3 x_1 x_2 x_3 + x_4 + x_5 + x_5 x_6 + x_6 x_7 x_8$ (Eq. 14).

Empirical Gaussian process regression fitting, finite-sample quadrature plots, and Taipei real-estate dataset visualizations in Section 4 (`Figures/synthetic.pdf`, `Figures/taipei.pdf`) are numerical experiments rather than mathematical theorems and are outside the formalization scope.

## Module Structure

| Module | Lines | Description |
|:--- |:---: |:--- |
| `Papers/arxiv_2510_06165/Defs.lean` | 448 | Path $\gamma$, IG operator $A_i$, iterated compositions, linearity, $C^1$ completeness, linear/additive models |
| `Papers/arxiv_2510_06165/SecondOrder.lean` | 504 | $C^{n+1} \to C^n$ regularity, mixed & repeated IG Hessian formulas, symmetry, marginalization, completeness, additive vanishing |
| `Papers/arxiv_2510_06165/HigherOrderTopology.lean` | 408 | Arbitrary-order permutation symmetry, tensor contraction, interaction graphs, node-edge & simplicial edge signal aggregation |
| `Papers/arxiv_2510_06165/SyntheticExamples.lean` | 403 | Multilinear monomial IG formulas and ground-truth interaction recovery on the Section 4.1 polynomial |
| `Papers/arxiv_2510_06165.lean` | 49 | Top-level umbrella re-exporting all modules |
