# Equivalence of Informations Characterizes Bregman Divergences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip S. Chodrow's preprint *Equivalence of Informations Characterizes Bregman Divergences* (`arXiv:2501.02104v1`).

## Formalization Notes

The following discrepancies occur in the compiled source `content.tex` of Philip S. Chodrow, *Equivalence of Informations Characterizes Bregman Divergences* (`arXiv:2501.02104v1`).

### 1. Factor of $\tfrac{1}{2}$ in the Squared Mahalanobis Example (`content.tex`, lines 9–11)

- **Source statement (`arXiv:2501.02104v1`, `content.tex`, lines 9–11)**:
  Line 10 specifies $\phi(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T \mathbf{W} \mathbf{x}$ for a positive-definite matrix $\mathbf{W}$ (with $\mathbf{W} = \mathbf{I}$ giving the squared Euclidean case on line 11), while line 9 writes the induced Bregman divergence as
  $$d_\phi(\mathbf{x}_1, \mathbf{x}_2) = (\mathbf{x}_1 - \mathbf{x}_2)^T \mathbf{W} (\mathbf{x}_1 - \mathbf{x}_2).$$
- **Note**:
  By Eq. (1) (`content.tex`, line 5), differentiating $\phi(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T \mathbf{W} \mathbf{x}$ yields $\nabla \phi(\mathbf{x}_2) = \mathbf{W} \mathbf{x}_2$ and therefore
  $$d_\phi(\mathbf{x}_1, \mathbf{x}_2) = \frac{1}{2}(\mathbf{x}_1 - \mathbf{x}_2)^T \mathbf{W} (\mathbf{x}_1 - \mathbf{x}_2),$$
  with a factor of $\frac{1}{2}$ (which also matches information equivalence $I_\phi = I_{d_\phi}$ and cancels on both sides of Eq. (6) on line 91). Without the factor $\frac{1}{2}$, $d(\mathbf{x}_1, \mathbf{x}_2) = (\mathbf{x}_1 - \mathbf{x}_2)^T \mathbf{W} (\mathbf{x}_1 - \mathbf{x}_2)$ equals $2\,d_\phi(\mathbf{x}_1, \mathbf{x}_2)$ and does not satisfy information equivalence with $\phi$.
- **Lean verification and repair**:
  - Counterexample: [`erratum_mahalanobis_half_factor_counterexample`](Papers/arxiv_2501_02104/Examples.lean) exhibits $\mathbf{W} = \mathbf{I}$ on $\mathbb{R}^2$, $\mathbf{x}_1 = \mathbf{e}_0$, and $\mathbf{x}_2 = \mathbf{0}$, showing $d_\phi(\mathbf{x}_1, \mathbf{x}_2) = 1/2 \neq 1$.
  - Formalized result: `mahalanobisDiv`, `bregmanDivergence_mahalanobisPotential`, and `informationEquivalence_mahalanobisDiv` in [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) use the $\frac{1}{2}$ factor.

### 2. Ambient Interior and Domain Restrictions in Section 3 (`content.tex`, lines 127 and 146–244)

- **Source statements (`arXiv:2501.02104v1`, `content.tex`, lines 127 and 146–244)**:
  1. Line 127 opens the proof of Theorem 1 with "For any $\mathbf{x} \in \mathcal{C}$ and $\mathbf{y} \in \mathrm{int}\;\mathcal{C}$..." rather than $\mathbf{y} \in \mathcal{C}_*$ (the relative interior used in Theorem 1 on line 122 and line 131).
  2. Lines 146–244 introduce $g_{\mathbf{y}}(\mathbf{v}) = f(\mathbf{v} + \mathbf{y}, \mathbf{y})$ and state Lemmas 2–5 without requiring displacements to lie in $\mathcal{C} - \mathbf{y}$; their proofs evaluate $g_{\mathbf{y}}$ at $-\mathbf{v}$, $-\sum_{i=1}^k \tilde{\gamma}_i \mathbf{v}_i$, and $-c\mathbf{v}$, which need not belong to $\mathcal{C} - \mathbf{y}$ when $\mathcal{C} \subsetneq \mathbb{R}^\ell$ (and the proof of Lemma 5 normalizes by $\sum_i |\gamma_i|$ without excluding the case $\gamma_1 = \dots = \gamma_k = 0$).
  3. Lines 250–269 write $f(\mathbf{x}, \mathbf{y}) = h_1(\mathbf{y})^T \mathbf{x} + h_2(\mathbf{y})$ and $\nabla_1 d(\mathbf{y}, \mathbf{y}) = \nabla \phi(\mathbf{y}) + h_1(\mathbf{y})$ as ambient vectors in $\mathbb{R}^\ell$, which are only uniquely determined modulo the orthogonal complement $(\mathrm{span}(\mathcal{C} - \mathcal{C}))^\perp$ when $\mathcal{C}$ is lower-dimensional.
- **Note**:
  1. For the probability simplex $\mathcal{C} = \Delta_\ell \subset \mathbb{R}^\ell$ ($\ell \ge 1$), $\mathrm{int}\;\Delta_\ell = \emptyset$ while $(\Delta_\ell)_* \neq \emptyset$.
  2. On a proper convex subset $\mathcal{C} \subsetneq \mathbb{R}^\ell$ (e.g., $\mathcal{C} = [0, 1] \subset \mathbb{R}$ with $\phi(x) = x^2$), even when $\mathbf{y} \in \mathcal{C}_*$ and $\mathbf{v} \in \mathcal{C} - \mathbf{y}$, points such as $-\mathbf{v}$, $2\mathbf{v}$, and $-\sum_i \tilde{\gamma}_i \mathbf{v}_i$ need not lie in $\mathcal{C} - \mathbf{y}$, and any ambient extension of $d$ off $\mathcal{C} \times \mathcal{C}$ (such as $d(x, y) = 2(x - y)^2$ outside $[0, 1]^2$, preserving all standing assumptions of Theorem 1 on $\mathcal{C}$) violates the unrestricted statements of Lemmas 2–5.
- **Lean verification and repair**:
  - Counterexamples: [`erratum_probSimplex_empty_interior`](Papers/arxiv_2501_02104/Examples.lean) proves $\mathrm{interior}(\Delta_2) = \emptyset$ while $(\mathrm{intrinsicInterior}\,\mathbb{R}\,\Delta_2).\mathrm{Nonempty}$, and [`erratum_section3_domain_omission_counterexamples`](Papers/arxiv_2501_02104/Examples.lean) checks all standing hypotheses of Theorem 1 on $\mathcal{C} = [0, 1]$ while giving a counterexample to unrestricted oddness, scaling, and convex-combination/linear preservation for `shiftedResidual`.
  - Formalized repair: [`Main.lean`](Papers/arxiv_2501_02104/Main.lean) proves domain-guarded versions (`shiftedResidual_neg`, `shiftedResidual_convexComb`, `shiftedResidual_smul`, `shiftedResidual_linearComb`) alongside `Set.univ` specializations, constructs `shiftedResidualLinearMap` via radial scaling on $(\mathrm{affineSpan}\,\mathbb{R}\,\mathcal{C}).\mathrm{direction}$, and proves Theorem 1 (`eq_bregmanDivOn_of_informationEquivalence`, `thm_main`, `thm_main_relInt`) for arbitrary convex subsets of real normed vector spaces.

## Source & Attribution

- **Title**: *Equivalence of Informations Characterizes Bregman Divergences*
- **Author(s)**: Philip S. Chodrow
- **Copyright**: Copyright © 2025 Philip S. Chodrow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02104 (`arXiv:2501.02104v1`); arXiv cs.IT / math.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, main theorems, canonical examples, and discussion claims in `arXiv:2501.02104v1` (`content.tex`) are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no custom axioms, and no external unproved pillars.

Two source nuances are handled explicitly in the formalization (documented in `## Formalization Notes`):

1. **Intrinsic Bregman divergence on lower-dimensional convex sets**: On a general convex subset $C$ of a real normed space $E$ (such as the probability simplex $\Delta_\ell \subset \mathbb{R}^\ell$, whose ambient interior is empty), the Bregman divergence `bregmanDivOn C φ` differentiates $\mathbf{w} \mapsto \phi(\mathbf{y} + \mathbf{w})$ along the affine direction $(\mathrm{affineSpan}\,\mathbb{R}\,C).\mathrm{direction}$ at relative-interior anchors $\mathbf{y} \in \mathrm{intrinsicInterior}\,\mathbb{R}\,C$. When $\phi$ is Fréchet differentiable at $\mathbf{y}$ (e.g., on $C = \mathrm{Set.univ}$ or on $\mathrm{intrinsicInterior}\,\mathbb{R}\,\Delta_\ell$), `bregmanDivOn C φ` agrees with the ambient `bregmanDivergence φ` and its Hilbert-space gradient inner-product formula.
2. **Domain-restricted Section 3 linearity and the Mahalanobis factor $\tfrac{1}{2}$**: For general convex subsets $C \subsetneq E$, Section 3's auxiliary linearity lemmas hold on displacements satisfying $\mathbf{v} + \mathbf{y} \in C$ (and extend to a linear functional `shiftedResidualLinearMap` on $(\mathrm{affineSpan}\,\mathbb{R}\,C).\mathrm{direction}$); unrestricted ambient statements are also proved in the `C = Set.univ` case. The squared Mahalanobis example uses the exact factor $\tfrac{1}{2}$ induced by $\phi(\mathbf{x}) = \tfrac{1}{2}\mathbf{x}^T \mathbf{W} \mathbf{x}$.

## Source-to-Module Map

All formalized items are exposed via [`Papers/arxiv_2501_02104.lean`](Papers/arxiv_2501_02104/) inside `namespace Papers.arxiv_2501_02104`.

| Paper reference (`content.tex`) | Mathematical topic | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (1) | Intrinsic & ambient Bregman divergence | `bregmanDivOn`, `bregmanDivOn_eq_of_hasFDerivWithinAt`, `bregmanDivOn_eq_bregmanDivergence`, `bregmanDivOn_eq_sub_inner_gradient`, `bregmanDivOn_nonneg`, `bregmanDivOn_pos_of_ne` | [`Defs.lean`](Papers/arxiv_2501_02104/Defs.lean) |
| Sec. 1, Mahalanobis & Euclidean examples | Quadratic potential $\tfrac{1}{2}\mathbf{x}^T\mathbf{W}\mathbf{x}$ and divergence $\tfrac{1}{2}(\mathbf{x}-\mathbf{y})^T\mathbf{W}(\mathbf{x}-\mathbf{y})$ | `mahalanobisPotential`, `mahalanobisDiv`, `bregmanDivergence_mahalanobisPotential`, `strictConvexOn_mahalanobisPotential`, `isDivergenceOn_mahalanobisDiv`, `mahalanobisDiv_one_eq_half_norm_sq` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Sec. 1, KL & probability simplex | Probability simplex $\Delta_\ell$, relative interior, negative entropy, KL divergence | `probSimplex`, `intrinsicInterior_probSimplex`, `negEntropy`, `klSimplexDiv`, `strictConvexOn_negEntropy`, `bregmanDivOn_negEntropy`, `isRelIntDivergenceOn_klSimplexDiv` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Sec. 2, Def. 1 | Jensen gap information $I_\phi(\mu, \mathbf{X})$ and equality criterion | `jensenGapInfo`, `jensenGapInfo_nonneg`, `jensenGapInfo_eq_zero_iff` | [`Defs.lean`](Papers/arxiv_2501_02104/Defs.lean) |
| Sec. 2, Defs. 2–3, Eq. (4) | Divergences on $C$ and $C \times C_*$, divergence information $I_d(\mu, \mathbf{X})$ | `IsDivergenceOn`, `IsRelIntDivergenceOn`, `isRelIntDivergenceOn_bregmanDivOn`, `divergenceInfo`, `divergenceInfo_nonneg`, `divergenceInfo_eq_zero_iff` | [`Defs.lean`](Papers/arxiv_2501_02104/Defs.lean) |
| Sec. 2, Def. 4, Eq. (5) & Lemma 1 | Information equivalence and forward Bregman agreement | `InformationEquivalence`, `InformationEquivalence.eq_of_fintype`, `jensenGapInfo_eq_divergenceInfo_bregmanDivOn`, `informationEquivalence_bregmanDivOn`, `bregmanAgreement`, `informationEquivalence_bregmanDivergence` | [`Defs.lean`](Papers/arxiv_2501_02104/Defs.lean) |
| Sec. 2, Eq. (6) | Euclidean variance-centroid identity | `euclidean_information_agreement`, `euclideanSpace_information_agreement` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Sec. 2, Mutual information | $I_\phi = H(B) - H(B \mid A)$ and measure-theoretic KL bridge | `jointPMF`, `jointMeasure`, `prodMarginalMeasure`, `jensenGapInfo_negEntropy_eq_conditionalEntropy_sub`, `klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_jensenGapInfo`, `klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_divergenceInfo` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Sec. 3, Eqs. (9)–(11) | Residual functions $f(\mathbf{x},\mathbf{y})$, $g_\mathbf{y}(\mathbf{v})$ and zero-mean equations | `residualFn`, `shiftedResidual`, `sum_mul_residualFn_eq_zero`, `sum_mul_shiftedResidual_eq_zero`, `shiftedResidual_zero` | [`Main.lean`](Papers/arxiv_2501_02104/Main.lean) |
| Sec. 3, Lemmas 2–5 | Oddness, convex combinations, homogeneity, and linearity of $g_\mathbf{y}$ (domain-guarded and `Set.univ`) | `shiftedResidual_neg`, `shiftedResidual_neg_univ`, `shiftedResidual_convexComb`, `shiftedResidual_convexComb_univ`, `shiftedResidual_smul`, `shiftedResidual_smul_univ`, `shiftedResidualLinearMap`, `shiftedResidual_eq_linearMap_on`, `shiftedResidual_linearComb`, `shiftedResidual_linearComb_univ` | [`Main.lean`](Papers/arxiv_2501_02104/Main.lean) |
| Sec. 3, Theorem 1 | Converse characterization of Bregman divergences and uniqueness on examples | `eq_bregmanDivOn_of_informationEquivalence`, `thm_main`, `thm_main_relInt`, `thm_main_bregmanDivergence`, `thm_main_gradient`; `mahalanobisDiv_unique_of_informationEquivalence`, `klSimplexDiv_unique_of_informationEquivalence` | [`Main.lean`](Papers/arxiv_2501_02104/Main.lean), [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Sec. 4, Discussion | Centroid loss $L(\mu, \mathbf{X})$ monotonicity and $\rho = -\psi$ | `centroidLoss`, `centroidLoss_pairwise_merge_lt_iff_strictConvexOn`, `centroidLoss_eq_jensenGapInfo_of_const_zero` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
| Witnesses & formalization notes | Joint intended-domain witnesses and compiling counterexamples | `exists_mahalanobis_joint_hypotheses`, `exists_probSimplex_kl_joint_hypotheses`, `erratum_mahalanobis_half_factor_counterexample`, `erratum_probSimplex_empty_interior`, `erratum_section3_domain_omission_counterexamples` | [`Examples.lean`](Papers/arxiv_2501_02104/Examples.lean) |
