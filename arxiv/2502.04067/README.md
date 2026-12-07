# Formalization of `arXiv:2502.04067v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> Matthew J. Penn, Neil Scheidwasser, Mark P. Khurana, Christl A. Donnelly, David A. Duchêne, and
> Samir Bhatt, *Generalised Bayesian distance-based phylogenetics for the genomics era*,
> `arXiv:2502.04067v1` (2025).

## Source & Attribution

- **Title**: *Generalised Bayesian distance-based phylogenetics for the genomics era*
- **Author(s)**: Matthew J. Penn, Neil Scheidwasser, Mark P. Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt
- **Copyright**: Copyright © 2025 Matthew J. Penn, Neil Scheidwasser, Mark P. Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04067 (`arXiv:2502.04067v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes all definitions, analytical lemmas, asymptotic approximations, and the
main theorem (`th:bme`) of `arXiv:2502.04067v1` (`main.tex` and `Appendix.tex`), together with
formal counterexamples and sharp repairs for six algebraic and sign discrepancies in the source
text (documented in [`## Formalization Notes`](#formalization-notes) below). Empirical simulations
and biological dataset benchmarks (DS1–DS3 and B10K in Sections 2.4.6, 2.5.1, and 3) are
data-analysis sections without formal theorem statements and lie outside the formal theorem scope.

Every declaration in `Papers/arxiv_2502_04067/` is placed inside `namespace Papers.arxiv_2502_04067`,
compiled with zero `sorry`, and verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorem axioms.

## Formalized Results (1:1 Source Correspondence)

### Shared Library Extension (`PaperLib/`)

- **[`PaperLib/Combinatorics/PhylogeneticTree/PauplinLength.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PhylogeneticTree/PauplinLength.lean)**:
  - Unrooted binary trees (`SimpleGraph.IsUnrootedBinaryTree`), vertex/edge/leaf counting
    (`card_verts_add_two_eq_two_mul_card_leafFinset`, `card_edgeFinset_add_three_eq_two_mul_card_leafFinset`).
  - Binary rooted-sector and leaf-pair Kraft equalities (`Parker and Ram 1999`; `Pauplin 2000`):
    `SimpleGraph.IsTree.sum_two_zpow_neg_dist_sector_leaves`,
    `SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_erase_eq_half`,
    `SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_offDiag_eq_half_card`.
  - Balanced minimum evolution (BME) tree-length functional `SimpleGraph.bmeTreeLength`, affine
    transformation law (`bmeTreeLength_affine_of_isUnrootedBinaryTree`), and Pauplin's tree-length
    formula (`SimpleGraph.IsUnrootedBinaryTree.bmeTreeLength_uniquePath_weight`).

### Paper Modules (`Papers/arxiv_2502_04067/`)

| Source Reference | Description | Lean Declaration (`Papers.arxiv_2502_04067.*`) | Module |
| :--- | :--- | :--- | :--- |
| §2.1, Eq. (`eq:Pijeqn`), Table 1 | Reversible substitution CTMC `(Q, π)`, transition matrix `P(t) = exp(t • Q)`, expected rate `K`, branch entropy `S(t)`, stationary entropy, and Jukes–Cantor model | `ReversibleSubstitutionCTMC`, `transitionMatrix`, `substitutionRate`, `branchEntropy`, `expectedLogTransition`, `stationaryEntropy`, `jukesCantorModel` | `Defs.lean` |
| §2.1.1, Eq. (`eq:FelForm`), (`eq:pgt`) | Full-tree site-pattern probability `p(g, U, b)`, Felsenstein's single-site and multi-site likelihoods `λ_F`, `ℓ_F` | `sitePatternProb`, `felsensteinSiteLikelihood`, `felsensteinLikelihood` | `Defs.lean` |
| §2.2–2.3, Eq. (`eq:Lu`), (`eq:bmeobj`) | Single-site and `N`-site expected tree log-likelihood and entropic likelihood `ℓ_S` | `treeExpectedLogLikelihood`, `multiSiteTreeExpectedLogLikelihood`, `entropicLikelihood` | `Defs.lean` |
| Appendix `lem:sim` (`Appendix.tex:110-116`) | Independence of `p(g, r)`, Felsenstein's likelihood, and expected tree log-likelihood from the simulation root `r` | `sitePatternProb_root_invariant`, `felsensteinSiteLikelihood_root_invariant`, `felsensteinLikelihood_root_invariant`, `treeExpectedLogLikelihood_root_invariant` | `TreeLikelihood.lean` |
| §2.1.1 (`main.tex:162`) | Postorder tree traversal recursion for Felsenstein's likelihood | `felsensteinSubtreeCond`, `felsensteinSiteLikelihood_eq_sum_felsensteinSubtreeCond` | `TreeLikelihood.lean` |
| Appendix `lem:pairs` (`Appendix.tex:134-140`) | Pairwise marginal distribution `(V_x, V_y) =^d (M_0, M_t)` via MRCA and detailed balance | `mrca_transitionProb_identity`, `sum_sitePatternProb_filter_pair_eq_mrca` | `TreeLikelihood.lean` |
| §2.3.2–2.3.3, Eq. (`eq:entexact`), (`eq:bmeobj`) | Exact decomposition of `E[log p(G, U)]` into `-H(π) - ∑_e S(b_e)` and equivalence with `-N · bmeTreeLength(d^S)` | `treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy`, `multiSiteTreeExpectedLogLikelihood_eq_neg_mul_stationaryEntropy_add_entropicLikelihood` | `TreeLikelihood.lean` |
| §2.3.6, Eq. (`eq:approxbme`) | Affine transformation of `ℓ_S` under `d^S_{ij} = a + b d_{ij}`, BME optimality equivalence, and constant-offset counterexample (`n/2` vs `1`) | `entropicLikelihood_affine_eq`, `entropicLikelihood_bme_optimality_iff`, `entropicLikelihood_affine_mainText_eq_310_counterexample` | `TreeLikelihood.lean` |
| §2.3.4, Eq. (`eq:renewal_eq`), (`eq:ode`) | Renewal equation for expected branching-process subtree and pairwise entropic distances | `branchingRenewalForcing`, `branchingSubtreeEntropicDist`, `branchingPairEntropicDist`, `branchingSubtreeEntropicDist_eq_add`, `eq_branchingSubtreeEntropicDist_of_renewal` | `BranchingProcess.lean` |
| Appendix `lem:branchgen` (`Appendix.tex:177-184`, `main.tex:264`) | Repaired Laplace-transform formula for the renewal equation and 2-state Jukes–Cantor counterexample | `laplaceOf`, `lem_branchgen_repaired`, `eqOn_Ici_of_laplaceOf_eq`, `lem_branchgen_erratum1_counterexample` | `BranchingProcess.lean` |
| Appendix `lem:branchexp` (`Appendix.tex:211-217`, `main.tex:274-278`) | Closed-form integral solution for exponential branch lengths `Exp(θ)` and resulting entropic likelihood | `branchingSubtreeEntropicDist_exp_branchEntropy`, `branchingPairEntropicDist_exp_branchEntropy`, `entropicLikelihood_exp_eq` | `MarkovBranching.lean` |
| Appendix `lem:theta` (`Appendix.tex:240-246`, `main.tex:408`) | Time-to-next-event memoryless property, joint event-time density factorization, and unique MLE `θ̂ = (n - 2) / L` | `hasLaw_activeBranch_min_exp`, `map_sub_cond_activeBranch_exp`, `branchingProcess_jointPDF_factorization`, `branchingRateMLE`, `branchingLogLikelihood_lt_branchingRateMLE`, `branchingLikelihood_lt_branchingRateMLE` | `MarkovBranching.lean` |
| Appendix `lem:largeSdd` (`Appendix.tex:364-370`) | Spectral similarity `Π^{1/2} Q Π^{-1/2}`, ergodic convergence `P_{ab}(t) → π_b`, and `lim_{t → ∞} S''(t) = 0` | `isSymm_symmetrizedGenerator`, `tendsto_transitionProb_atTop`, `tendsto_iteratedDeriv_transitionProb_atTop`, `tendsto_deriv_deriv_branchEntropy_atTop` | `EntropyAsymptotics.lean` |
| Appendix `lem:Better0` (`Appendix.tex:405-422`) | Small-`Kt` asymptotics of `S(t)`, `S'(t)`, `S''(t)` and sign-convention disproof | `branchEntropy_small_time`, `deriv_branchEntropy_small_time`, `deriv_deriv_branchEntropy_small_time`, `branchEntropy_scale_small_time`, `lemBetter0_appendix_sign_disproof` | `EntropyAsymptotics.lean` |
| Appendix `th:bme` (`Appendix.tex:4-25`, `main.tex:296-298`) | Main theorem: linear BME approximation `f(k₂)` to `E[D^S_{ij}(k₂/θ)]` has relative increment and percentage error `O(1 / log(K/θ))` as `K/θ → 0` | `bmeSubtreeLinearApprox`, `bmePairLinearApprox`, `eq_bigfrac_subtree_isBigO`, `th_bme_subtree`, `th_bme_pair`, `bmePairApprox_half_percentage_error`, `th_bme_tendsto_theta_atTop`, `th_bme_tendsto_rate_nhdsGT_zero` | `BMEApproximation.lean` |
| §2.3.6 (`main.tex:296, 339`) | Disproof of literal `main.tex:296` coefficient `(θ d_{ij}/2 - κ)` and stray `d_{ij}` factor in `main.tex:339` | `eq_bmeapprox1_mainText_disproof`, `eq_bmeapprox1_mainText_disproof_jukesCantor`, `b_mainText_eq_339_stray_dist_factor` | `BMEApproximationDisproof.lean` |
| §2.4.2, Eq. (`eq:approx1`) | Information-theoretic decomposition `H(X, Y) = H(X) + H(Y | X)`, monotonicity `H(X) ≤ H(X, Y)`, small-branch limit `H(X)/H(X, Y) → 1`, and large-branch limit `H(X)/H(X, Y) → n / (2n - 2) → 1/2` | `shannonEntropyRVReal_leaf_internal_eq_add`, `shannonEntropyRVReal_leaf_le_leaf_internal`, `tendsto_entropy_ratio_nhdsGT_zero`, `tendsto_entropy_ratio_atTop`, `tendsto_binaryTree_leaf_div_verts_atTop` | `FelsensteinComparison.lean` |
| §2.4.3 & Appendix `lem:k2` (`Appendix.tex:280-361`) | Exact Lagrange stationarity, `χ²` cross-entropy ratio `κ₂ = 1 + χ²(p ‖ q) / (λ C)`, and algebraic counterexamples | `hasDerivAt_k2Lagrangian`, `k2_lagrange_multiplier_eq`, `k2_stationary_chiSq_ratio`, `k2_exp_threshold_iff`, `lem_k2_erratum4_counterexamples` | `FelsensteinComparison.lean` |
| §2.4.4, Eq. (`eq:distribution_difference`) | Linear scaling of entropic likelihood under two branching models | `linearEntropicDist`, `entropicLikelihood_linearEntropicDist_ratio` | `FelsensteinComparison.lean` |
| §2.4.7 & Joint Non-Vacuity | Generalized Bayesian KL divergence `D_KL(p_f ‖ w p_* + (1 - w) p_c)` (nonnegativity, convexity in `w`, unique zero at `w = 1` when `p_* = p_f`), Gibbs shift invariance, and joint 4-taxon Jukes–Cantor non-vacuity witness | `genBayesKL`, `genBayesKL_nonneg`, `convexOn_genBayesKL`, `genBayesKL_eq_zero_iff_one`, `gibbsPosterior_shift_invariant`, `joint_nonvacuity_four_taxon_jukesCantor` | `FelsensteinComparison.lean` |

## Formalization Notes

During formalization of `arXiv:2502.04067v1`, six local algebraic or sign discrepancies were
identified in the compiled source text. Each admits a sharp repair without affecting the paper's
main theorem (`th:bme`), and both the counterexamples and the repaired statements are formally
verified under standard Lean axioms in `namespace Papers.arxiv_2502_04067`:

1. **Forward Laplace transform of the branching-process renewal equation (`lem:branchgen`,
   `Appendix.tex:181-183, 203-207` and `main.tex:264-266`, `arXiv:2502.04067v1`):**
   Starting from the renewal equation (`Appendix.tex:195`, `main.tex:269`)
   $$h(\tau) = (1 - F(\tau)) S(\tau) + \int_0^\tau \bigl(h(\tau - t) + S(t)\bigr) f(t)\,dt,$$
   where $F(\tau) = \int_0^\tau f(t)\,dt$ is the branch-length CDF and
   $\bar{\varphi}(p) = \int_0^\infty \varphi(t) e^{-pt}\,dt$ denotes the Laplace transform for
   $p > 0$, the manuscript uses a single symbol $\bar{g}(p)$ with two incompatible definitions:
   `Appendix.tex:183` defines $\bar{g}(p) = \mathcal{L}[S \cdot F](p)$, whereas `main.tex:266` and
   `Appendix.tex:197` define $\bar{g}(p) = \mathcal{L}[S \cdot f](p)$. Taking Laplace transforms
   term-by-term gives
   $$\mathcal{L}[(1 - F)S](p) = \bar{S}(p) - \mathcal{L}[S \cdot F](p), \qquad \mathcal{L}\!\left[\int_0^\tau S(t)f(t)\,dt\right](p) = \frac{1}{p}\mathcal{L}[S \cdot f](p),$$
   so $\bar{h}(p)$ retains both $\mathcal{L}[S \cdot F](p)$ and $\mathcal{L}[S \cdot f](p)$.
   In addition, `Appendix.tex:181` prints $(p - 1)\bar{g}(p)$ in the numerator instead of
   $(\frac{1}{p} - 1)\bar{g}(p)$ (as written in `Appendix.tex:207` and `main.tex:264`).
   - **Sharp repair (`Papers.arxiv_2502_04067.lem_branchgen_repaired` in `BranchingProcess.lean`):**
     $$\bar{h}(p) = \frac{\bar{S}(p) - \mathcal{L}[S \cdot F](p) + \frac{1}{p}\mathcal{L}[S \cdot f](p)}{1 - \bar{f}(p)} \qquad (p > 0).$$
   - **Counterexample (`Papers.arxiv_2502_04067.lem_branchgen_erratum1_counterexample` in `BranchingProcess.lean`):**
     On the 2-state Jukes–Cantor substitution CTMC (`jukesCantorModel Bool (1/2)`) with unit-rate
     exponential branch lengths $f(t) = e^{-t}$, the exact renewal solution satisfies
     `lem_branchgen_repaired` for all $p > 0$ and strictly differs from all four single-$\bar{g}$
     combinations of $(p - 1)$ vs. $(\frac{1}{p} - 1)$ and $\mathcal{L}[S \cdot F]$ vs.
     $\mathcal{L}[S \cdot f]$.
   - Because Lemma `lem:branchexp` (`Appendix.tex:211-238`) solves the exponential renewal equation
     directly in the time domain by differentiation rather than via `lem:branchgen`, all downstream
     results (`lem:branchexp`, `lem:theta`, `th:bme`) are unaffected.

2. **Constant offset in the affine entropic-likelihood / BME relation (`main.tex:309-310`,
   `arXiv:2502.04067v1`):**
   Substituting $d^S_{ij} \approx a + b\,d_{ij}$ into
   $\ell_S(\mathcal{T}) = -N \sum_{i \neq j} 2^{-e_{ij}} d^S_{ij}$ (`main.tex:244, 305`),
   `main.tex:309-310` simplifies the constant sum over ordered distinct leaf pairs $(i, j)$ in an
   $n$-leaf unrooted binary tree to $1$ rather than $n/2$. By the Kraft equality on unrooted binary
   trees, each leaf $i$ satisfies $\sum_{j \neq i} 2^{-e_{ij}} = 1/2$, so
   $\sum_{i \neq j} 2^{-e_{ij}} = n/2$.
   - **Sharp repair (`SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_offDiag_eq_half_card`
     in `PaperLib/Combinatorics/PhylogeneticTree/PauplinLength.lean` and
     `Papers.arxiv_2502_04067.entropicLikelihood_affine_eq` in `TreeLikelihood.lean`):**
     $$\ell_S(\mathcal{T}) = -N b \sum_{i \neq j} 2^{-e_{ij}} d_{ij} - \frac{N n a}{2}.$$
   - **Counterexample (`Papers.arxiv_2502_04067.entropicLikelihood_affine_mainText_eq_310_counterexample`
     in `TreeLikelihood.lean`):** On the 4-leaf unrooted binary tree `doubleStar 2 2` with $N = 1$,
     $a = 1$, $b = 0$, $\ell_S(\mathcal{T}) = -2 \neq -1$.
   - Because $-N n a / 2$ is independent of tree topology $\mathcal{T}$, topology-independence of
     the additive constant and equivalence of BME-optimal trees
     (`Papers.arxiv_2502_04067.entropicLikelihood_bme_optimality_iff`) hold unchanged.

3. **Sign convention in the small-$Kt$ asymptotic formula (`lem:Better0`,
   `Appendix.tex:413-420, 437` and `main.tex:99, 229-231`, `arXiv:2502.04067v1`):**
   `main.tex:229-231` and `Appendix.tex:400` define the nonnegative branch entropy
   $S(t) = -\sum_{a,b} \pi_a P_{ab}(t) \log P_{ab}(t) \ge 0$, whereas the proof of `lem:Better0`
   (`Appendix.tex:437`) omits the leading minus sign (evaluating $\tilde{S}(t) = -S(t) \le 0$ as in
   `main.tex:99`), reversing the signs of the leading small-$Kt$ terms for $0 < Kt < 1$.
   - **Sharp repair (`EntropyAsymptotics.lean`):** Both conventions are proved explicitly:
     `branchEntropy_small_time`, `deriv_branchEntropy_small_time`, and
     `deriv_deriv_branchEntropy_small_time` establish
     $S(t) = -Kt\log(Kt) + \mathcal{O}(Kt)$, $S'(t) = -K\log(Kt) + o(K\log(Kt))$, and
     $S''(t) = -K/t + o(K/t)$ as $Kt \to 0^+$, while `expectedLogTransition_small_time` establishes
     $\tilde{S}(t) = -S(t) = Kt\log(Kt) + \mathcal{O}(Kt)$.
   - **Disproof (`Papers.arxiv_2502_04067.lemBetter0_appendix_sign_disproof` in `EntropyAsymptotics.lean`):**
     Proves that for every reversible substitution CTMC with positive rates on a nontrivial state
     space, nonnegative $S(t)$ does not satisfy $S(t) - Kt\log(Kt) = \mathcal{O}(Kt)$ as
     $t \to 0^+$.
   - Because $S$ enters `th:bme` (`Appendix.tex:19, 23, 46`) homogeneously in both numerator and
     denominator, all ratios in `th:bme` are invariant under the overall sign of $S$.

4. **Algebraic steps in the heuristic calibration argument (`lem:k2`, `Appendix.tex:280-361`,
   `arXiv:2502.04067v1`):**
   In the informal justification of `lem:k2` (introduced at `Appendix.tex:288` as a rough
   justification rather than a rigorous proof):
   (i) from $C = \phi \log(1/|\mathcal{G}|)$ and $\exp(C - 1/\lambda) = (1/|\mathcal{G}|)^\gamma$,
   taking logarithms yields $\lambda = 1 / (C(1 - \gamma/\phi))$ rather than
   $1 / (C(1 - \gamma\phi))$ (`Appendix.tex:345`);
   (ii) dividing the exact stationary-point identity (`Appendix.tex:350`)
   $\sum_i p_i^2/q_i = \lambda \sum_i p_i \log q_i + 1 - C\lambda$ by $\lambda C$ gives
   $\kappa_2 := (\sum_i p_i \log q_i)/(\sum_i q_i \log q_i) = 1 + (\sum_i (p_i - q_i)^2 / q_i)/(\lambda C)$
   rather than dropping the additive $1$ and writing $\kappa_2 = C(2 - \gamma\phi)$
   (`Appendix.tex:354, 360`, which is negative when $C < 0$);
   (iii) even for exact tree distributions $(p, q)$ on the 4-taxon unrooted binary tree
   `doubleStar 2 2` under the 4-state Jukes–Cantor model, mismatched branch lengths can produce
   $(-\sum_g p(g) \log q(g)) / (-\sum_g q(g) \log q(g)) > 2$ (`Appendix.tex:286, 360`).
   - **Formal verification (`FelsensteinComparison.lean`):** Proves the exact Lagrange stationarity
     equations (`hasDerivAt_k2Lagrangian`, `k2_lagrange_multiplier_eq`), the exact $\chi^2$
     cross-entropy ratio (`k2_stationary_chiSq_ratio`), the exponential threshold equivalence
     (`k2_exp_threshold_iff`), and concrete counterexamples to each of the three heuristic
     expressions (`lem_k2_erratum4_counterexamples`).

5. **Factor of $1/2$ on $\kappa$ in the main-text half-pairwise BME linearization (`eq:bmeapprox1`,
   `main.tex:296`, `arXiv:2502.04067v1`):**
   Dividing Theorem `th:bme`'s pairwise linear approximation (`Appendix.tex:14`, with $k_1 = \kappa$
   and $k_2 = \theta d_{ij}$) by $2$ yields
   $$\frac{1}{2}\mathbb{E}\bigl[D^S_{ij}(d_{ij})\bigr] \approx \frac{1}{2}\mathbb{E}\!\left[D^S_{ij}\!\left(\frac{\kappa}{\theta}\right)\right] + \left(\frac{\theta d_{ij}}{2} - \frac{\kappa}{2}\right)\int_0^\infty \theta S(s) e^{-\theta s}\,ds,$$
   whereas `main.tex:296` omits the factor of $1/2$ on $\kappa$ and prints
   $(\frac{\theta d_{ij}}{2} - \kappa)$. That omission leaves a non-vanishing $\mathcal{O}(1)$
   relative offset as $K/\theta \to 0^+$.
   - **Sharp repair (`Papers.arxiv_2502_04067.bmePairApprox_half_percentage_error` in
     `BMEApproximation.lean`):** Proves $\mathcal{O}(1 / \log(K/\theta))$ percentage error for
     $(1/2)\,\text{bmePairLinearApprox}$ (with $\theta d_{ij}/2 - \kappa/2$).
   - **Disproof (`Papers.arxiv_2502_04067.eq_bmeapprox1_mainText_disproof` and
     `Papers.arxiv_2502_04067.eq_bmeapprox1_mainText_disproof_jukesCantor` in
     `BMEApproximationDisproof.lean`):** Proves that for every positive-rate reversible CTMC and
     $0 < \kappa$, $2\kappa \le k_2$ (witnessed concretely on `jukesCantorModel (Fin 4) 1` at
     $\kappa = 1$, $k_2 = 3$), the literal `main.tex:296` right-hand side does not have
     $\mathcal{O}(1 / \log(K/\theta))$ percentage error as $K/\theta \to 0^+$.

6. **Stray $d_{ij}$ factor in the slope expression (`main.tex:339`, `arXiv:2502.04067v1`):**
   In the affine approximation $\mathbb{E}[D^S_{ij}(d_{ij})] \approx a + b\,d_{ij}$
   (`main.tex:305`), the constant slope is
   $b = \theta \int_0^\infty \theta S(s) e^{-\theta s}\,ds = \mathbb{E}[S(T)] / \mathbb{E}[T]$,
   while the linear term is $b\,d_{ij} = (d_{ij}\theta)\int_0^\infty \theta S(s) e^{-\theta s}\,ds$.
   At `main.tex:339`, the left-hand side prints $b$ instead of $b\,d_{ij}$.
   - **Formal verification (`Papers.arxiv_2502_04067.integral_branchEntropy_div_integral_id_expMeasure`
     in `FelsensteinComparison.lean` and
     `Papers.arxiv_2502_04067.b_mainText_eq_339_stray_dist_factor` in
     `BMEApproximationDisproof.lean`):** Proves both
     $b = \mathbb{E}[S(T)] / \mathbb{E}[T] = \int_0^\infty S(s)\theta^2 e^{-\theta s}\,ds$ and
     $b\,d_{ij} = (d_{ij}\theta)\int_0^\infty \theta S(s) e^{-\theta s}\,ds \neq b$ whenever
     $d_{ij} \neq 1$.
