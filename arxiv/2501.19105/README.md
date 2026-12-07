# Formalization of `arXiv:2501.19105v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Abhijeet Mulgund and Chirag Pabbaraju,
*Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss*
(`arXiv:2501.19105v2`).

## Source & Attribution

- **Title**: *Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss*
- **Author(s)**: Abhijeet Mulgund, Chirag Pabbaraju
- **Copyright**: Copyright © 2025 Abhijeet Mulgund, Chirag Pabbaraju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19105 (`arXiv:2501.19105v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, fact, lemma, theorem, corollary, and Table 1 identity in
  `arXiv:2501.19105v2` (Sections 3, 4, and Appendix Sections A.1–A.2, including the
  coordinate-independent simplex chart invariance remark in Appendix Section A.2.3 and the
  closed-image exact minimizer claim at `arxiv/main-result.tex:57`) is formalized under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two local discrepancies found in `arXiv:2501.19105v2` (a missing boundary/interior-closure
  hypothesis in Theorem 4.1 (`thm:main-result-conv-bg`) and sign errors in the Itakura–Saito row
  of Table 1) are documented with machine-checked counterexamples and sharp repairs in
  [Formalization Notes](#formalization-notes). All downstream classification theorems (Corollary 4.2
  (`thm:main-result-conv`), Corollary A.1 (`thm:multi-main-result-conv`), Theorem 4.3
  (`thm:main-result`), and Theorem A.2 (`thm:multi-main-result`)) are proved under their original
  hypotheses.
- In Lemma A.5 (`thm:jensen-gap-entropy`, `arxiv/appendix.tex:177`), both the sharp Popoviciu bound
  $\frac{1}{8k}(\sum_i a_i)(1 - \sum_j a_j^{-1})^2$ and the literal printed intermediate bound
  $\frac{1}{8k}\sum_i a_i (1 - \sum_j a_i^{-1})^2 \le \frac{1}{8k}\sum_i a_i$ hold (the latter by
  Cauchy–Schwarz) and are proved together in `jensen_gap_entropy`.
- Section 5 (`arxiv/experiments.tex`) and Appendix Section A.4 (`arxiv/appendix.tex:360-406`)
  report empirical experiments and plots; Appendix Section A.3 (`arxiv/appendix.tex:316-322`) is
  an informal discussion of infinite-support generalizations with no numbered statements.

## Module Overview

- `Papers/arxiv_2501_19105.lean`: Umbrella entry point re-exporting all six modules.
- `Papers/arxiv_2501_19105/Defs.lean`: Finite-support `PMF` expectations (`expPMF`,
  `PMF.sum_toReal_eq_one`), probability simplices (`Convexity.openSimplex`,
  `ProbabilityTheory.IsProbDist`, `TauCeti.fullSimplex`, `interior (TauCeti.fullSimplex m)`),
  binary and multi-class entropy, KL divergence, and cross-entropy (`Real.binEntropy`,
  `InformationTheory.finiteShannonEntropy`, `InformationTheory.binaryKLDiv`,
  `InformationTheory.discreteKLDiv`, `ProbabilityTheory.binaryPrior`), sigmoid (`Real.sigmoid`)
  and logit maps, $k$-convex hulls $\mathrm{co}^k S$, i.i.d. empirical means, and the Jensen
  approximation gap $\mathrm{Gap}(k; \varphi)$.
- `Papers/arxiv_2501_19105/BregmanGeometry.lean`: Bregman divergence (`_root_.bregmanDivergence`)
  properties (nonnegativity, strict positivity, convexity, continuity, Legendre duality),
  Generalized Law of Cosines (`thm:cosines`), forward Bregman projection existence/uniqueness under
  interior-closure or boundary steepness, Generalized Pythagorean Inequality (`thm:bg_pyth_main`),
  expectations of Bregman divergences (`sec:exp_bregman`, weighted $L^2(P_X)$ inner product and
  Fréchet/Legendre identities), and Table 1 generator identities (`table:bg-ex`).
- `Papers/arxiv_2501_19105/MultiClassKL.lean`: Multi-class negative Shannon entropy on the reduced
  simplex, logit/log-sum-exp/softmax duality, smoothness, strict convexity, boundary steepness,
  Pinsker's inequality and sequential consistency, uniform log-ratio bound (Lemma A.7,
  `thm:kl-loginf-bd`), and coordinate invariance across affine dropped-coordinate simplex charts
  (Appendix Section A.2.3, `sec:coordinate-independent`).
- `Papers/arxiv_2501_19105/BregmanMisfitGain.lean`: Sequential consistency, extended-real
  counterexample (`counterexPsiEReal`, `bregman_misfit_gain_literal_counterexample`) and sharp
  repairs (`bregman_misfit_gain_of_steep`, `bregman_misfit_gain_of_closure_subset`) for Theorem 4.1
  (`thm:main-result-conv-bg`), exact-minimizer (`bregman_misfit_gain_of_isMin`) and $\ell_2$
  (`squaredLoss_misfit_gain`) specializations, convex multi-class (Corollary A.1,
  `thm:multi-main-result-conv`) and binary (Corollary 4.2, `thm:main-result-conv`) cross-entropy
  misfit-gain corollaries, and unique existence and exact inequality for closed-image minimizers
  (`existsUnique_crossEntropy_minimizer_of_isClosed`, `crossEntropy_misfit_gain_exact_of_isClosed`).
- `Papers/arxiv_2501_19105/JensenGap.lean`: Probabilistic Bregman approximation lemma (Lemma A.4,
  `thm:bregman-approximation`), entropy Jensen approximation gap bound (Lemma A.5,
  `thm:jensen-gap-entropy`), and functional Jensen approximation gap corollary (Corollary A.6,
  `thm:jensen-gap-entropy-func`).
- `Papers/arxiv_2501_19105/NonConvexMisfitGain.lean`: Explicit and asymptotic non-convex
  multi-class (Theorem A.2, `thm:multi-main-result`) and binary (Theorem 4.3, `thm:main-result`)
  cross-entropy misfit-gain theorems over $\mathrm{co}^k \mathcal{F}$, plus non-degenerate
  non-vacuity witnesses.

## Statement Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2501_19105`.

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Bregman divergence & properties | `arxiv/preliminaries.tex:36-45` | `bregmanDivergence_nonneg_of_convexOn`, `bregmanDivergence_eq_zero_iff`, `bregmanDivergence_legendreDual_eq` |
| Fact `thm:cosines` (Generalized Law of Cosines) | `arxiv/preliminaries.tex:62-65` | `bregmanDivergence_law_of_cosines`, `expBregman_law_of_cosines` |
| Forward Bregman projection & uniqueness | `arxiv/preliminaries.tex:68-71` | `IsBregmanProjection`, `existsUnique_bregmanProjection`, `existsUnique_bregmanProjection_of_steep` |
| Fact `thm:bg_pyth_main` (Generalized Pythagorean Inequality) | `arxiv/preliminaries.tex:73-76` | `bregman_pythagorean_ineq`, `bregman_pythagorean_ineq_of_subset`, `expBregman_pythagorean_ineq` |
| Expectations of Bregman divergences (`sec:exp_bregman`) | `arxiv/preliminaries.tex:78-81` | `expBregman`, `expPMFInner`, `expPMFL2Dist`, `hasFDerivAt_expPMF_comp`, `expPMF_inner_gradient_eq`, `expPMF_legendreDual_eq`, `bregmanDivergence_expPMF_eq_expBregman`, `existsUnique_expBregmanProjection`, `existsUnique_expBregmanProjection_of_steep` |
| Theorem 4.1 (`thm:main-result-conv-bg`, Bregman Misfit-Gain Inequality) | `arxiv/main-result.tex:7-26`, `arxiv/appendix.tex:46-61` | `counterexPsiEReal`, `convex_epigraph_counterexPsiEReal`, `interior_dom_counterexPsiEReal`, `bregman_misfit_gain_literal_counterexample`, `bregman_misfit_gain_of_steep`, `bregman_misfit_gain_of_closure_subset`, `bregman_misfit_gain_of_isMin`, `squaredLoss_misfit_gain` |
| Corollary 4.2 (`thm:main-result-conv`) & closed-image exact minimizer | `arxiv/main-result.tex:35-57` | `crossEntropy_misfit_gain_convex`, `crossEntropy_misfit_gain_exact`, `existsUnique_crossEntropy_minimizer_of_isClosed`, `crossEntropy_misfit_gain_exact_of_isClosed` |
| Theorem 4.3 (`thm:main-result`, Binary Non-Convex Misfit-Gain Inequality) | `arxiv/main-result.tex:62-79` | `binary_misfit_gain_nonconvex`, `nonvacuity_binary_nonconvex_witness` |
| Table 1 (`table:bg-ex`, Common Bregman Divergences) | `arxiv/appendix.tex:6-17` | `l2_bregmanDivergence`, `binNegEntropy_bregmanDivergence_eq_binaryKLDiv`, `logistic_bregmanDivergence_eq_binaryKLDiv`, `itakuraSaito_bregmanDivergence`, `itakuraSaito_deriv_corrected`, `itakuraSaito_legendreDual_corrected`, `itakuraSaito_table_erratum` |
| Multi-class KL as Bregman divergence (Appendix Section A.2.1) | `arxiv/appendix.tex:25-44` | `bregmanDivergence_negEntropyGen_eq_discreteKLDiv`, `hasGradientAt_negEntropyGen`, `hasGradientAt_logSumExp`, `legendreDual_negEntropyGen` |
| Corollary A.1 (`thm:multi-main-result-conv`, Multi-Class Misfit-Gain Inequality) | `arxiv/appendix.tex:98-110` | `multiClass_misfit_gain_convex` |
| Theorem A.2 (`thm:multi-main-result`, Multi-Class Non-Convex Misfit-Gain) | `arxiv/appendix.tex:126-138` | `multiClass_misfit_gain_nonconvex_explicit`, `multiClass_misfit_gain_nonconvex`, `nonvacuity_multiClass_nonconvex_witness` |
| Jensen approximation gap definition | `arxiv/appendix.tex:148-152` | `jensenApproxGap` |
| Lemma A.4 (`thm:bregman-approximation`) | `arxiv/appendix.tex:154-159` | `bregman_approximation_lemma`, `exists_kConvexHull_expDiscreteKLDiv_le` |
| Lemma A.5 (`thm:jensen-gap-entropy`) | `arxiv/appendix.tex:175-178` | `jensen_gap_entropy` |
| Corollary A.6 (`thm:jensen-gap-entropy-func`) | `arxiv/appendix.tex:203-206` | `jensen_gap_entropy_func` |
| Lemma A.7 (`thm:kl-loginf-bd`) | `arxiv/appendix.tex:219-222` | `sup_abs_log_sub_le_of_discreteKLDiv` |
| Coordinate-independent simplex charts (Appendix Section A.2.3) | `arxiv/appendix.tex:306-314` | `dropCoord_comp_embedCoord_affine`, `bregmanDivergence_coord_invariant`, `bregmanDivergence_dropCoord_eq_discreteKLDiv` |

## Formalization Notes

This section records discrepancies identified while formalizing Abhijeet Mulgund and Chirag Pabbaraju,
*Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss*
(`arXiv:2501.19105v2`), together with machine-checked counterexamples and repairs proved under
standard Lean axioms.

### 1. Missing Boundary / Interior-Closure Hypothesis in Theorem 4.1 (`thm:main-result-conv-bg`)

- **Source location**: Theorem 4.1 (`thm:main-result-conv-bg`, `arxiv/main-result.tex:7-26`, restated
  in `arxiv/appendix.tex:46-61`, `arXiv:2501.19105v2`).
- **Issue**: The literal statement assumes only that $\psi$ is strictly convex, $C^1(U_\psi)$, and
  sequentially consistent on $U_\psi$, and that $\mathcal{F}$ is a convex class of functions
  $\mathbb{R}^{d_s} \to U_\psi$ realizing $g = f_* \circ h_s$. In the proof
  (`arxiv/appendix.tex:65-68`), the Generalized Pythagorean Inequality (`thm:bg_pyth_main`,
  which requires the projection set $\mathcal{W} \subset U_\psi$) is applied to the closure
  $\overline{\mathcal{F} \circ h_s}$, which need not remain inside $U_\psi^{\mathcal{X}}$. Without
  a boundary condition on $\psi$ (such as Legendre steepness on $\partial U_\psi$) or an
  interior-closure condition on $\mathcal{F} \circ h_s$, the infimum of
  $\mathbb{E}[D_\psi(f(h_s(X)), f_w(h_w(X)))]$ over $\mathcal{F}$ can be approached along a
  sequence converging to $\partial U_\psi$ where the misfit-gain inequality fails.
- **Counterexample**: Proved in
  `Papers.arxiv_2501_19105.bregman_misfit_gain_literal_counterexample`
  (`Papers/arxiv_2501_19105/BregmanMisfitGain.lean`). Take $\mathcal{X} = \{\star\}$ with point
  mass $P_X = \delta_\star$, proper nonnegative globally convex
  `counterexPsiEReal` $: \mathbb{R}^2 \to \mathbb{R} \cup \{\infty\}$ (`convex_counterexPsiEReal`,
  `convex_epigraph_counterexPsiEReal`) given by $\psi(x, y) = x^2/y + x^2 + y^2$ on
  $U_\psi = \operatorname{int}(\operatorname{dom}\psi) = \{(x, y) \in \mathbb{R}^2 : y > 0\}$
  (`interior_dom_counterexPsiEReal`), $0$ at $(0, 0)$, and $\infty$ elsewhere (strictly convex,
  $C^1$, and sequentially consistent on $U_\psi$ since $D_\psi(p, q) \ge \|p - q\|_2^2$),
  $g(\star) = (0, 1)$, $f_w(0) = (2, 1)$, and $\mathcal{F} = \{f : \mathbb{R} \to U_\psi \mid f(0)_0 \le 0\}$.
  Approaching $(0, 0)$ along $p_k = (-k^{-2}, k^{-3}) \in U_\psi$ drives $D_\psi(p_k, f_w(0))$ to
  its infimum while $D_\psi(g(\star), p_k)$ grows without bound, violating the claimed inequality
  for $\varepsilon = 1$ and every $\delta > 0$.
- **Repairs**: Two sharp repaired versions are formalized in
  `Papers/arxiv_2501_19105/BregmanMisfitGain.lean`:
  1. `Papers.arxiv_2501_19105.bregman_misfit_gain_of_steep` (Repair A): assumes $\psi$ extends
     continuously and convexly to $\overline{U_\psi}$ and satisfies boundary steepness
     (`IsBoundarySteep`) on $\partial U_\psi$, with no additional assumption on $\mathcal{F}$.
     Because negative Shannon entropy satisfies these conditions on the open simplex
     (`negEntropyGen_steep`), both Corollary 4.2 (`thm:main-result-conv`,
     `crossEntropy_misfit_gain_convex`) and Corollary A.1 (`thm:multi-main-result-conv`,
     `multiClass_misfit_gain_convex`) follow directly with their original hypotheses unchanged.
  2. `Papers.arxiv_2501_19105.bregman_misfit_gain_of_closure_subset` (Repair B): drops the
     boundary-steepness hypothesis on $\psi$ and instead assumes
     $\overline{\mathcal{F} \circ h_s} \subseteq U_\psi^{\mathcal{X}}$ (which holds automatically
     when $U_\psi = \mathbb{R}^n$, yielding `squaredLoss_misfit_gain` for the $\ell_2$ loss).

### 2. Sign Errors in the Itakura–Saito Row of Table 1

- **Source location**: Table 1 (`table:bg-ex`), row 4 (`arxiv/appendix.tex:14`,
  `arXiv:2501.19105v2`).
- **Issue**: For the Itakura–Saito generator $\psi(x) = -\log x$ on $(0, \infty)$, the table lists
  the dual map as $x^* = 1/x$ and the Legendre dual as $\psi^*(x^*) = 1 - \log x^*$. Since
  $\psi'(x) = -1/x$, the dual map is $x^* = -1/x < 0$ and the Legendre dual is
  $\psi^*(x^*) = x \cdot x^* - \psi(x) = -1 - \log(-x^*)$ for $x^* < 0$.
- **Counterexample and correction**: Formalized in `Papers/arxiv_2501_19105/BregmanGeometry.lean`
  via `Papers.arxiv_2501_19105.itakuraSaito_table_erratum` (at $x = 1$), together with the
  verified divergence (`itakuraSaito_bregmanDivergence`) and corrected dual map and Legendre dual
  identities (`itakuraSaito_deriv_corrected`, `itakuraSaito_legendreDual_corrected`).
