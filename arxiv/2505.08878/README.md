# Optimized Couplings for Watermarking Large Language Models (`arXiv:2505.08878v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
remarks, and proofs of *Optimized Couplings for Watermarking Large Language Models*
(`arXiv:2505.08878v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered when formalizing *Optimized
Couplings for Watermarking Large Language Models* (`arXiv:2505.08878v1`, `main_arxiv.tex` and
`appendix.tex`). Every item below applies to compiled source text prior to `\end{document}` and is
accompanied by a compiling counterexample on canonical finite probability carriers under the
paper's standing assumptions, together with the amended theorem proved in Lean.

1. **Proposition 1 (`main_arxiv.tex`, Eq. (2), line 263; `appendix.tex`, lines 38–42) under
   asymmetric priors ($\pi_0 \ne \pi_1$)**
   - **Compiled statement**: For priors $(\pi_0, \pi_1)$ with $\gamma = \pi_1 / \pi_0$, Eq. (2)
     writes $R_d = \pi_1 + \pi_0 \mathsf{E}_\gamma(Q_{X \mid S} P_S, Q_X P_S)$. In the derivation
     (`appendix.tex` line 39), the conditional true-positive event is written with reversed
     inequality $[L(a, s) \le \gamma]$ rather than $[L(a, s) \ge \gamma^{-1}]$.
   - **Counterexample**: `Papers.arxiv_2505_08878.counterexample_prop_tv_prob_asymmetric`
     (`Papers/arxiv-2505.08878/DetectionPerception.lean`). On $X = S = \mathrm{Fin}\,2$ with
     uniform $P_S$ and $Q_X$, diagonal Markov kernel $Q_{X \mid S}(s, x) = \mathbf{1}_{\{x = s\}}$,
     and priors $(\pi_0, \pi_1) = (1/4, 3/4)$ ($\gamma = 3$), optimal Bayesian detection is
     $R_d = 7/8$, whereas $\pi_1 + \pi_0 \mathsf{E}_3(Q_{X \mid S} P_S, Q_X P_S) = 3/4$.
   - **Formalization**: `optDetectionProb_eq_add_mul_condHockeyStickDiv_inv` proves
     $R_d = \pi_0 + \pi_1 \mathsf{E}_{\pi_0 / \pi_1}(Q_{X \mid S}, Q_X \mid P_S)$ for all
     $\pi_1 > 0$, and `optDetectionProb_eq_add_mul_hockeyStickDiv_swap` proves the dual form
     $R_d = \pi_1 + \pi_0 \mathsf{E}_{\pi_1 / \pi_0}(Q_X P_S, Q_{X \mid S} P_S)$ for all
     $\pi_0 > 0$. At symmetric priors $\pi_0 = \pi_1 = 1/2$ ($\gamma = 1$), both coincide with
     Eq. (2) (`optDetectionProb_symmetric_eq_condHockeyStickDiv`, `optDetectionProb_half_eq_tvInfo`).

2. **Theorem 2 (`main_arxiv.tex`, line 305; `appendix.tex`, lines 126–136) under asymmetric
   priors ($\pi_0 \ne \pi_1$)**
   - **Compiled statement**: Theorem 2 states $R_d \le 1 - \gamma Q_{\mathsf{min}} / 2$ with
     $\gamma = \pi_1 / \pi_0$, combining the uniform-prior prefactor $1/2$ (`appendix.tex` line
     136) with the asymmetric ratio $\gamma$.
   - **Counterexample**: `Papers.arxiv_2505_08878.counterexample_thm_universal_ub_asymmetric`
     (`Papers/arxiv-2505.08878/DetectionPerception.lean`). On the same $\mathrm{Fin}\,2$ instance
     ($Q_{\mathsf{min}} = 1/2$, $\pi_0 = 1/4$, $\pi_1 = 3/4$, $\gamma = 3$),
     $R_d = 7/8 > 1/4 = 1 - \gamma Q_{\mathsf{min}} / 2$.
   - **Formalization**: `thm_universal_ub_uniform_prior` proves $R_d \le 1 - Q_{\mathsf{min}}/2$
     under uniform priors $\pi_0 = \pi_1 = 1/2$ (attained in
     `exists_kernel_optDetectionProb_eq_one_sub_half_minTokenProb`),
     `thm_universal_ub_general_prior` proves the sharp general-prior bound
     $R_d \le \max(\pi_0, 1 - \pi_0 Q_{\mathsf{min}})$ for all $\pi_0, \pi_1 > 0$ with
     $\pi_0 + \pi_1 = 1$ (attained in `exists_kernel_optDetectionProb_eq_max_general_prior`), and
     `condHockeyStickDiv_le_max_zero_one_sub_mul_minTokenProb` proves
     $\mathsf{E}_\gamma(Q_{X \mid S}, Q_X \mid P_S) \le \max(0, 1 - \gamma Q_{\mathsf{min}})$ for
     all $\gamma \ge 0$.

3. **Proposition 3 (`main_arxiv.tex`, Eq. (9), lines 397–399; `appendix.tex`, lines 386–448) for
   $|S| = k \ge 3$**
   - **Compiled statement**: Eq. (9) chains
     $R_d = \frac{1}{2}\bigl(1 + \mathrm{TV}(P_S, P_{S \mid Y} \mid P_Y)\bigr) =
     1 - \frac{1}{2k} - \frac{1}{2} \mathrm{TV}(P_Y, P_S)$. The proof in `appendix.tex` §A.7
     evaluates the binary case $S = \{0, 1\}$, where the partition-match detector
     $\mathbf{1}_{\{b(x) = s\}}$ coincides with the likelihood-ratio test. For $k \ge 3$, an
     off-diagonal transition $P_{S \mid Y}(s \mid y)$ can exceed $1/k$, so the indicator test is
     strictly suboptimal relative to the likelihood-ratio test.
   - **Counterexample**: `Papers.arxiv_2505_08878.counterexample_prop_detection_close_form_fin_three`
     (`Papers/arxiv-2505.08878/CorrelatedChannel.lean`). On $X = S = \mathrm{Fin}\,3$ with
     $Q_X = (4/5, 1/5, 0)$ and $b = \mathrm{id}$, the operational CC detection probability is
     $R_d = 3/5$, whereas $\frac{1}{2}\bigl(1 + \mathrm{TV}(P_S, P_{S \mid Y} \mid P_Y)\bigr) =
     19/30 \ne 3/5$.
   - **Formalization**: `ccDetectionProb_eq` proves the closed form
     $R_d = 1 - \frac{1}{2|S|} - \frac{1}{2} d_{\mathrm{TV}}(P_Y, P_S)$ for all $k = |S| \ge 1$
     (which is the exact expression used throughout Section 3.3);
     `tvInfo_ccWatermarkKernel_eq_channel_tvInfo` and `ccDetectionProb_le_half_one_add_tvInfo`
     prove the channel TV-information reduction and upper bound for all $k \ge 1$; and
     `ccDetectionProb_fin_two_eq_tvInfo` and `ccDetectionProb_fin_two_eq_min` prove full equality
     when $k = 2$.

4. **Lemma 1 (`main_arxiv.tex`, lines 424–427; `appendix.tex`, lines 482–485) domain of
   permutations**
   - **Compiled statement**: Lemma 1 writes $\phi : \mathcal{S}^m \to \mathcal{S}^m$ as an
     arbitrary permutation of $\mathcal{S}^m$, whereas its proof (`appendix.tex` lines 484 and 489)
     acts simultaneously on $b \in \mathcal{S}^m$ and $q \in \Delta_m$ via the $C = m!$ coordinate
     permutations of an $m$-length sequence.
   - **Counterexample**:
     `Papers.arxiv_2505_08878.counterexample_lem_permutation_invariance_general_bijection`
     (`Papers/arxiv-2505.08878/PartitionSymmetry.lean`). On $X = S = \mathrm{Fin}\,2$ at
     $\lambda = 1/2$, the uniform law $P^\star$ over balanced partitions $\{(0, 1), (1, 0)\}$
     maximizes $F$ with $F(P^\star) = 3/4$, while composing $P^\star$ with a bijection on
     $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2$ swapping balanced and constant maps yields
     $F(P^\star \circ \phi) = 1/2 \ne 3/4$.
   - **Formalization**: `worstCaseDetection_comp_coordPerm` proves $F(P_B \circ (\cdot \circ
     \sigma)) = F(P_B)$ for every coordinate permutation $\sigma \in \mathrm{Perm}(X)$ and every
     partition law $P_B$, and `worstCaseDetection_comp_alphabetPerm` proves $F(P_B \circ (\tau \circ
     \cdot)) = F(P_B)$ for every side-information permutation $\tau \in \mathrm{Perm}(S)$.

## Source & Attribution

- **Title**: *Optimized Couplings for Watermarking Large Language Models*
- **Author(s)**: Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Haim Permuter,
  Flavio P. Calmon
- **Copyright**: Copyright © 2025 Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu,
  Haim Permuter, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08878 (`arXiv:2505.08878v1`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2505_08878` and its companion reusable finite-urn module
`PaperLib.Probability.Distributions.HypergeometricSampling` depend exclusively on **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved conjecture hypotheses.

Synthetic simulation plots (Section 5) and empirical WaterBench LLM evaluation tables (Section 6,
Table 1) are numerical experiments outside formal theorem scope; all mathematical results in
Sections 2–4, Eq. (16) and Remark 3 in Section 6, Appendix A, and the matrix/epigraph
linear-programming reformulations in Appendix B are formalized. Statement discrepancies in asymmetric-prior and
$k \ge 3$ / unrestricted-bijection specializations in `arXiv:2505.08878v1` are documented with
compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2505.08878.lean`](Papers/arxiv_2505_08878/): top-level umbrella module exporting
  the formalization.
- [`Papers/arxiv-2505.08878/Defs.lean`](Papers/arxiv_2505_08878/Defs.lean): Bayesian watermark hypothesis tests (Section
  2.1–2.2, Definition 1), hockey-stick ($\mathsf{E}_\gamma$) divergence and TV-information
  identities (Remark 1), min-entropy constraint `IsBoundedInfDist`, and correlated-channel (CC)
  operational definitions (`ccOptimalCoupling`, `ccChannelKernel`, `ccWatermarkKernel`,
  `ccIndicatorTest`, `ccDetectionProb`).
- [`Papers/arxiv-2505.08878/DetectionPerception.lean`](Papers/arxiv_2505_08878/DetectionPerception.lean): optimal Bayesian
  detection and perception characterizations and data-processing monotonicity (Proposition 1),
  zero-perception corner-point bounds and tightness (Theorem 1), universal $Q_{\mathsf{min}}$
  detection upper bounds and attainment (Theorem 2), and perturbation-matrix / epigraph LP
  reformulations (Appendix B).
- [`Papers/arxiv-2505.08878/CorrelatedChannel.lean`](Papers/arxiv_2505_08878/CorrelatedChannel.lean): Dobrushin maximal
  coupling optimality and binary Z-channel transitions (Proposition 2, Figure 2), CC Markov-kernel
  validity and zero perception (Algorithm 1), null-hypothesis match distribution and moments
  (Section 3, Section 6 Remark 3), closed-form CC detection probability and binary LRT equivalence
  (Proposition 3, Remark 2), and sequential i.i.d. Hellinger detection bounds (Section 4,
  Proposition 4).
- [`Papers/arxiv-2505.08878/PartitionSymmetry.lean`](Papers/arxiv_2505_08878/PartitionSymmetry.lean): randomized partition
  expectations, minimax affine duality, coordinate- and alphabet-permutation invariance and
  symmetrization (Lemma 1), and Robin Hood extreme-point reduction to the adversarial token
  distribution $Q^\star_\lambda$.
- [`Papers/arxiv-2505.08878/PartitionOptimization.lean`](Papers/arxiv_2505_08878/PartitionOptimization.lean):
  permutation-class distributions, orbit decomposition, discrete convexity of subset $\ell^1$
  deviations, and global minimax optimality of nearly-balanced and balanced partitions (Theorem 3
  optimality).
- [`Papers/arxiv-2505.08878/PartitionClosedForms.lean`](Papers/arxiv_2505_08878/PartitionClosedForms.lean): exact
  hypergeometric minimax detection closed form (Theorem 3), $\lambda = 1 / k$ binomial-ratio
  simplification, two-atom identity and binary balanced-class maximizer (Appendix A.8 Remark), and
  piecewise closed forms for $k = 2$ on $[1 / 3, 1]$ (Corollary 1).
- [`Papers/arxiv-2505.08878/PartitionApproximation.lean`](Papers/arxiv_2505_08878/PartitionApproximation.lean): i.i.d.
  uniform partition sampling, exact binomial closed form, $2 k \lceil 1 / \lambda \rceil / m$ error
  bound via Diaconis–Freedman finite exchangeability (Theorem 4), and concrete intended-domain
  joint non-vacuity witnesses.
- [`PaperLib/Probability/Distributions/HypergeometricSampling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/HypergeometricSampling.lean):
  paper-independent finite binomial and hypergeometric count distributions, Ehm's (1991)
  Stein-method total-variation bound $r / m$, multi-color urn sampling without and with
  replacement, permutation-class prefix marginals, and Diaconis–Freedman's (1980, Theorem 3)
  $(k - 1) r / m$ total-variation bound.
