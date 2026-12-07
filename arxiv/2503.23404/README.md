# Multi-Pass Streaming Lower Bounds for Approximating Max-Cut

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multi-Pass Streaming Lower Bounds for Approximating Max-Cut*
- **Author(s)**: Yumou Fei, Dor Minzer, Shuo Wang
- **Copyright**: Copyright © 2025 Yumou Fei, Dor Minzer, Shuo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23404 (`arXiv:2503.23404v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* by Yumou Fei, Dor Minzer, and Shuo Wang (`arXiv:2503.23404`) in Lean 4 under `namespace Papers.arxiv_2503_23404`. Every result is proved unconditionally under standard Lean axioms, building on `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.Streaming.MultiPass`, `Cslib.BitString` Boolean Fourier analysis, `Cslib.lpNorm`, and `Cslib.Probability.PMF`).

The formalization proves:

- **Theorem 1.1** (`maxCut_streaming_lower_bound`, `maxCut_streaming_lower_bound_linear`): for every $\varepsilon > 0$, any randomized $k$-pass streaming algorithm achieving a $(1/2 + \varepsilon)$-approximation to Max-Cut with error at most $0.01$ requires $\Omega_\varepsilon(n^{1/3} / k)$ bits of space.
- **Theorem 1.2** (`maxDiCut_streaming_lower_bound`): the same $\Omega_\varepsilon(n^{1/3} / k)$ space lower bound for Maximum Directed Cut.
- **Theorem 1.5** (`dihp_communication_lower_bound_det`, `dihp_communication_lower_bound`): any deterministic or public-coin $K$-player number-in-hand protocol solving $\mathrm{DIHP}(n, \alpha, K)$ with advantage at least $0.1$ requires $\Omega(n^{1/3} / K^2)$ bits of communication.
- **Global Hypercontractivity for Matchings (Section 4)**: Theorem 4.20 (`projected_level_d_inequality`), proved via the sparse Rademacher hypercontractivity inequality (Lemma 4.18, `klm_hypercontractivity`) and the matching Fourier transform (`MatchingFourier`).
- **Structure vs. Randomness and Discrepancy of Global Rectangles (Sections 2–3)**: Lemmas 2.6, 2.9–2.11, Claim 2.12, Lemmas 3.3–3.4, Proposition 3.10, Lemmas 3.11–3.12, and the four-regime Fourier restriction analysis (`NormRegimes`, `GlobalRectangle`, `GlobalProtocol`).
- **Max-Cut Separation (Appendix A)**: Lemma A.1 (`separating_yes_no`) via sequential random-matching MGF and Chebyshev bounds (`MatchingConcentration`, `CutSeparation`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2503_23404/Defs.lean) | Signed graphs, matchings, `LabeledMatching`, restrictions, global sets/rectangles, `NIHProtocol`, `GlobalProtocol`, `distYes`/`distNo`, `maxCut`, `maxDiCut`, `ApproximatesMaxCut`, `ApproximatesMaxDiCut`. |
| [MatchingCounting.lean](Papers/arxiv_2503_23404/MatchingCounting.lean) | Exact matching counts, `psi` ratios, restriction densities, and `card_affineSubspace_labeledMatching`. |
| [MatchingFourier.lean](Papers/arxiv_2503_23404/MatchingFourier.lean) | Fourier analysis on matchings, character expectations, and matching-to-product comparisons. |
| [SparseRademacher.lean](Papers/arxiv_2503_23404/SparseRademacher.lean) | Vector-valued sparse Rademacher hypercontractivity (Lemma 4.18, `klm_hypercontractivity`), O'Donnell Theorem 9.21, and multi-factor Hölder. |
| [FourierDecay.lean](Papers/arxiv_2503_23404/FourierDecay.lean) | `IsDecaying`, `decayBoundF`, Proposition 3.10, counterexample (`decay_to_K_norm_counterexample`), and repaired Lemma 3.11 (`decay_to_K_norm`). |
| [GlobalHypercontractivity.lean](Papers/arxiv_2503_23404/GlobalHypercontractivity.lean) | Global hypercontractivity for matchings (Theorem 4.20, `projected_level_d_inequality`) and level-weight decay of global sets (`global_implies_decay`). |
| [PartitionRestriction.lean](Papers/arxiv_2503_23404/PartitionRestriction.lean) | Vertex partitions, refinements, cube maps `fromCube`, compatible subsets, and restriction Fourier formulas (Lemma 3.12). |
| [ForestPartition.lean](Papers/arxiv_2503_23404/ForestPartition.lean) | Connected-component partitions of acyclic constraints, `nonSingletonMass`, and affine-subspace bijections. |
| [GlobalDecay.lean](Papers/arxiv_2503_23404/GlobalDecay.lean) | Globalness preservation under restriction (`GlobalDecay`) and affine-subspace density decay. |
| [ProtocolDecomposition.lean](Papers/arxiv_2503_23404/ProtocolDecomposition.lean) | Protocol discrepancy, Yao averaging, global decomposition (Lemma 2.6), and `NIHProtocol` to `GlobalProtocol` conversion (Lemma 2.9). |
| [RestrictionTransfer.lean](Papers/arxiv_2503_23404/RestrictionTransfer.lean) | Transfer of globalness and Fourier bounds across restriction embeddings `restrictEmbed`. |
| [NormRegimes.lean](Papers/arxiv_2503_23404/NormRegimes.lean) | Four-regime Fourier bounds (all-non-singleton, partial-non-singleton, medium-degree, high-degree tail) for Lemma 3.3. |
| [GlobalRectangle.lean](Papers/arxiv_2503_23404/GlobalRectangle.lean) | Lemma 3.3 (`global_set_norm_bound`), Lemma 3.4 (`relation_between_yes_no`), and Lemma 2.11 (`discrepancy_bound`). |
| [LowCycleProbability.lean](Papers/arxiv_2503_23404/LowCycleProbability.lean) | Lemma 2.10 (`low_cycle_probability`), potential conservation Eq. (2.3) (`weighted_potential_le`), and Claim 2.12 (`cycle_ancestor_bad_event`). |
| [GlobalProtocol.lean](Papers/arxiv_2503_23404/GlobalProtocol.lean) | Lemma 2.11 (`analysis_of_global_protocols`) and Theorem 1.5 (`dihp_communication_lower_bound_det`, `dihp_communication_lower_bound`). |
| [MatchingConcentration.lean](Papers/arxiv_2503_23404/MatchingConcentration.lean) | Graph streams `dihpStream`, `length_le_two_mul_maxCut`, sequential random-matching MGF, and bipartition balance concentration. |
| [CutSeparation.lean](Papers/arxiv_2503_23404/CutSeparation.lean) | Repaired Lemma A.1 (`separating_yes_no`) for crossing-edge streams (`dihpStream .neg`). |
| [CutSeparationCounterexample.lean](Papers/arxiv_2503_23404/CutSeparationCounterexample.lean) | Counterexample (`separating_yes_no_pos_label_counterexample`) for monochromatic-edge streams (`dihpStream .pos`). |
| [StreamingLowerBound.lean](Papers/arxiv_2503_23404/StreamingLowerBound.lean) | Multi-player multi-pass streaming simulation (`toNIHProtocol`), Theorem 1.1 (`maxCut_streaming_lower_bound`), Theorem 1.2 (`maxDiCut_streaming_lower_bound`), and non-vacuity witnesses. |

## Formalization Notes

During formalization of `arXiv:2503.23404`, two literal statements in the preprint required small, standard adjustments (both repairable without affecting any downstream main result):

1. **Convergence condition in Lemma 3.11 (`lem:decay-to-K-norm`, `global_rectangle.tex:311-313`, `arXiv:2503.23404`)**:
   The statement of Lemma 3.11 asserts $\|h\|_K \le \sqrt{\delta + 2\gamma K^2} + o_k(1)$ for every integer $K \ge 2$ and $\gamma \in (0, 1/4)$ whenever $h : \mathbb{F}_2^k \to \mathbb{R}$ is $(\gamma k, \delta, 1)$-decaying with $\|h\|_\infty \le 2^{o(k)}$. However, the geometric-series step $\sum_{d=1}^{\lfloor \gamma k \rfloor} (K - 1)^{2d} \gamma^d \le 2\gamma (K - 1)^2$ in its proof requires $\gamma (K - 1)^2 \le 1/2$ (otherwise the series diverges as $k \to \infty$).
   - **Counterexample (standard Lean axioms):** `Papers.arxiv_2503_23404.decay_to_K_norm_counterexample` (`FourierDecay.lean`) constructs an explicit family $h_k : \mathbb{F}_2^k \to \mathbb{R}$ for $K = 20$, $\gamma = 1/5 \in (0, 1/4)$, and $\delta = 0$ that is $(k/5, 0, 1)$-decaying for all $k \ge 100$ with $\|h_k\|_\infty \le 2^{\lfloor \sqrt{k} \rfloor} = 2^{o(k)}$, yet $\|h_k\|_{20} \to +\infty$.
   - **Repair:** `Papers.arxiv_2503_23404.decay_to_K_norm` (`FourierDecay.lean`) proves the sharp bound under the hypothesis $\gamma (K - 1)^2 \le 1/2$ (yielding $\|h\|_K \le \sqrt{\delta + 2\gamma (K - 1)^2} + (\sqrt{2\gamma^{\gamma k}} M^{K-1})^{1/K}$). In `NormRegimes.lean` and `GlobalRectangle.lean`, Lemma 3.3 (`global_set_norm_bound`) is proved unconditionally for all $K \ge 1$ and $\gamma, \eta \in (0, 1/10)$ via the four-regime Fourier decomposition.

2. **Edge-label sign in the Max-Cut stream construction (`lem:separatingYesNo`, `main.tex:86,89-91`, `arXiv:2503.23404`)**:
   Under the DIHP sign convention $y_{uv} = (-1)^{x_u + x_v}$ (`introduction.tex:127-129,144`), edges crossing the planted bipartition $x$ carry label $y_{uv} = -1$, while monochromatic edges carry label $y_{uv} = +1$. The reduction in `main.tex:86` writes $y^{(i)}_{uv} = 1$, which in the YES distribution retains only edges *inside* the two sides of $x$ rather than crossing $x$, causing the Max-Cut separation in `lem:separatingYesNo` to fail.
   - **Counterexample (standard Lean axioms):** `Papers.arxiv_2503_23404.separating_yes_no_pos_label_counterexample` (`CutSeparationCounterexample.lean`) proves that for $\alpha = 10^{-7}$, $\varepsilon = 1/4$, and $K = \lceil 512 / (\alpha \varepsilon^2) \rceil$, for all sufficiently large $n$ and $m \in [(\alpha/2)n, \alpha n]$, no threshold $k_0 \in \mathbb{R}$ separates `maxCut (dihpStream .pos y)` under `distNo` and `distYes` by a factor of $2 - \varepsilon$ with probability at least $1 - 1/\sqrt{n}$.
   - **Repair:** `Papers.arxiv_2503_23404.separating_yes_no` (`CutSeparation.lean`) retains edges labeled $y^{(i)}_{uv} = -1$ (`dihpStream .neg y`), establishing the full $(2 - \varepsilon)$-factor separation of Lemma A.1 and completing Theorems 1.1 and 1.2 unconditionally.
