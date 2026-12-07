# Greedy Selection under Independent Increments: A Toy Model Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huitao Yang, *"Greedy Selection under Independent
Increments: A Toy Model Analysis"* (`arXiv:2506.17941v1`, submitted 2025-06-22).

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing Huitao Yang, *"Greedy
Selection under Independent Increments: A Toy Model Analysis"* (`arXiv:2506.17941v1`, submitted
2025-06-22, compiled `main.tex`). Every entry below cites the compiled TeX location, gives a
compiling Lean counterexample in `Papers/arxiv_2506_17941/Errata.lean`, and identifies the sharp
amended statement proved in the main formalization.

### 1. Index collisions in the Temporal Index System

- **Source location**: `main.tex`, Section 3 (*Greedy Selection and Alignment*), lines 98–106
  (Definition 3.2, *Temporal Index System*).
- **Note**: At time $t_1$, all $N$ processes receive rank indices in $\{1, \dots, N\}$. At
  each later time $t_j$ ($j > 1$), the literal rule re-indexes the previously surviving set
  $W_{j-1}$ to $\{1, \dots, n_{j-1}\}$ while leaving every previously rejected process in $L_{j-1}$
  at its earlier index. Whenever a process that had rank $\le n_{j-1}$ at $t_1$ is rejected by a
  non-greedy algorithm at stage $1$, its old index remains inside $\{1, \dots, n_1\}$, colliding with
  the newly assigned stage-$2$ index of a surviving process in $W_1$.
- **Lean counterexample**: `Papers.arxiv_2506_17941.errata_temporalIndex_collision`
  (`Errata.lean`) constructs the $3$-process, $2$-stage schedule `errataSchedule`, the valid
  deterministic algorithm `dropZeroAlg` (dropping process `0` at stage `0`), and the sample path
  `errataPath`. Under `literalSourceTemporalIndex`, at stage `1` both the rejected process `0` and
  the surviving process `2` carry index `0`.
- **Formalized statement**: `rankOrderPerm`, `stagePerm`, and `greedyPerm` (`Alignment.lean`) map
  surviving processes in $\Sigma_j$ bijectively onto $\{0, \dots, n_j - 1\}$ in descending value
  order and rejected processes in $[N] \setminus \Sigma_j$ onto $\{n_j, \dots, N - 1\}$.

### 2. Stage-index ambiguity and non-predictability in the Alignment Map definition

- **Source location**: `main.tex`, Section 3 (*Greedy Selection and Alignment*), lines 112–118
  (Definition 3.4, *Alignment Map*).
- **Note**: On the interval $(t_{i-1}, t_i]$, the literal definition matches the increment
  $Y_m(t) - Y_m(t_{i-1})$ with $X_n(t) - X_n(t_{i-1})$ when "$Y_m$'s greedy index at $t_i$ equals
  $X_n$'s temporal index under the original algorithm." Because $Y$'s greedy index at the endpoint
  $t_i$ depends on the increments on $(t_{i-1}, t_i]$ itself, this condition is circular (multiple
  distinct permutations of increments can satisfy it on the same input path $X$), and it disagrees
  with Appendix A.2 (lines 200–204), which explicitly requires $(X_n, Y_m)$ to be paired by their
  indices at the *start* $t_{i-1}$ of the interval $(t_{i-1}, t_i]$ so that
  $X_n(t_i) - X_n(t_{i-1}) = Y_m(t_i) - Y_m(t_{i-1})$.
- **Lean counterexample**: `Papers.arxiv_2506_17941.errata_alignment_stageIndex_nonunique_and_mismatch`
  (`Errata.lean`) proves on `errataPath` under `dropZeroAlg` that two distinct permutations
  $\pi_1 = 1$ and $\pi_2 = \mathrm{swap}(0, 1)$ both produce paths `swapPath π₁` and `swapPath π₂`
  satisfying the literal stage-$2$ endpoint matching predicate `satisfiesLiteralStageOneMatching`,
  while the causal stage-$1$-paired path `alignMap` fails the literal stage-$2$ endpoint
  matching condition for every permutation $\pi$.
- **Formalized statement**: `alignMap`, `alignMapInv`, and `alignEquiv` (`Alignment.lean`) match
  increments on $(t_{j-1}, t_j]$ using the predictable stage-$(j-1)$ pairing
  `stagePerm s alg x (j-1) * (greedyPerm s y (j-1))⁻¹`, making $\phi$ well-defined, bijective,
  predictable, and compatible with Appendix A.2.

### 3. Stronger Appendix A.2 inequality fails on rejected ranks

- **Source location**: `main.tex`, Appendix A.2 (*Proof for Proposition 3.6*), lines 191–195
  (Proposition A.1) and line 204 (with a sign/direction typo $X_n(t_j) \ge Y_m(t_j)$ in the running
  text).
- **Note**: Proposition A.1 in Appendix A.2 claims that at every stage $t_j$, **every** paired
  $(X_n, Y_m)$ satisfies $Y_m(t_j) \ge X_n(t_j)$. This fails for rejected processes (ranks
  $r \ge n_j$), because a rejected process of a non-greedy algorithm can surpass a surviving or
  lower-ranked process once it is no longer tracked among the top $n_j$. Moreover, line 204
  reverses the inequality sign in prose ("$X_n(t_j) \ge Y_m(t_j)$"), whereas the induction requires
  the reverse direction. Only the surviving ranks ($0 \le r < n_j$) are needed to establish
  Proposition 3.6.
- **Lean counterexample**: `Papers.arxiv_2506_17941.errata_appendix_stronger_prop_false_rejected`
  (`Errata.lean`) proves that on `errataPath` under `dropZeroAlg` at stage $j = 1$ ($n_1 = 1$), the
  rejected rank $r = 2 \ge 1$ satisfies $Y_{m}(t_2) = 1 < 6 = X_n(t_2)$.
- **Formalized statement**: `surviving_rank_le_aligned_greedy` (`Dominance.lean`) proves the
  inductive invariant $X_{\pi_x(r)}(t_j) \le Y_{\pi_y(r)}(t_j)$ strictly for surviving ranks
  $r < n_j$, which implies `greedy_dominance` at the final stage $k-1$ (where $n_{k-1} = 1$).

### 4. Almost-everywhere differentiability and signed Jacobian determinant in Proposition 3.5

- **Source location**: `main.tex`, Section 3 (Proposition 3.5, lines 120–122) and Appendix A.1
  (lines 178–189).
- **Note**: Proposition 3.5 asserts without regularity hypotheses on the algorithm that $\phi$ is
  almost-everywhere differentiable with Jacobian determinant $+1$, and Appendix A.1 claims that
  every permutation $\sigma$ satisfies $\det(\sigma) = 1$. Both statements fail in general:
  1. For a Borel-measurable iterative selection algorithm whose choice at $t_1$ depends on a
     nowhere-continuous measurable indicator (such as $X_0(t_1) \in \mathbb{Q}$), $\phi$ is
     discontinuous (and hence nowhere differentiable) on a nonempty open set of positive Lebesgue
     measure. Even deterministic threshold-free rules only guarantee a.e. differentiability when the
     rank-and-algorithm partition regions are open a.e. (and Appendix A.1 additionally restricts
     attention to points where processes have distinct values, though tie sets could have positive
     measure for discrete or atomic distributions unless a density is assumed).
  2. When the local stagewise permutation on increments has odd parity (e.g., a single
     transposition of two processes on $(t_1, t_2]$), the Jacobian determinant is
     $\mathrm{sgn}(\sigma) = -1$, so $|\det(\Phi^{-1} \sigma \Phi)| = 1$ rather than $\det = +1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_17941.errata_measurable_alg_non_differentiable_ae` (`Errata.lean`)
    constructs the Borel-measurable algorithm `ratBranchAlg` and proves that the set of points
    where `alignCoordMap errataSchedule ratBranchAlg` is not differentiable contains a nonempty open
    set of positive Lebesgue measure (`volume D ≠ 0`).
  - `Papers.arxiv_2506_17941.errata_jacobian_det_neg_one` (`Errata.lean`) constructs the
    deterministic algorithm `oddSwapAlg` and proves that at `z₁` in a nonempty open neighborhood,
    `alignCoordMap` is Fréchet differentiable with derivative `L` satisfying `LinearMap.det L = -1`.
- **Formalized statement**:
  - `measurePreserving_alignCoordMap` and `law_alignMap_eq` (`MeasurePreserving.lean`) prove the
    actual measure-preservation conclusion unconditionally for arbitrary measurable algorithms and
    arbitrary i.i.d. increment laws (including discrete/atomic distributions) by decomposing
    `alignCoordMap` into triangular slice-by-slice permutations (`sliceStep`, `sliceSeq`) and
    integrating via Tonelli/Fubini without differentiability or change-of-variables.
  - `hasFDerivAt_alignCoordMap_of_locallyConst` (`MeasurePreserving.lean`) proves the repaired
    local Jacobian statement: on any neighborhood where `stagePerm` and `greedyPerm` are locally
    constant, `alignCoordMap` is Fréchet differentiable with $|\det(D\phi)| = 1$.

## Source & Attribution

- **Title**: *Greedy Selection under Independent Increments: A Toy Model Analysis*
- **Author(s)**: Huitao Yang
- **Copyright**: Copyright © 2025 Huitao Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17941 (`arXiv:2506.17941v1`, submitted 2025-06-22); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, proofs, and counterexamples in `Papers.arxiv_2506_17941` are proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no `sorry`s, no
custom axioms, and no external theorem placeholders.

- **Exact formalized source**: `main.tex` (`arXiv:2506.17941v1`, submitted 2025-06-22).
- **Main theorems proved**:
  - **Measure preservation (Proposition 3.5)**: `measurePreserving_alignCoordMap` and
    `law_alignMap_eq` establish distribution preservation unconditionally via a triangular
    slice-by-slice permutation decomposition on independent increments (`HasIndepIncrements`,
    `iIndepFun`, `IdentDistrib`), without requiring continuity, density, or differentiability.
    The repaired local differentiability and unit-modulus Jacobian statement is proved as
    `hasFDerivAt_alignCoordMap_of_locallyConst`.
  - **Greedy dominance (Proposition 3.6, Proposition A.1, and Lemma A.2)**:
    `orderStatistic_add_le_add`, `surviving_rank_le_aligned_greedy`, and `greedy_dominance`.
  - **Main Result (Theorem 4.1)**: `expected_alg_le_greedy` (under terminal integrability of each
    `X i (Fin.last T)` so expectations exist cleanly in Bochner integration), plus the
    unconditional nonnegative positive-part Lebesgue integral variant
    `lintegral_posPart_alg_le_greedy` and an explicit joint consistency witness
    `witness_expected_alg_le_greedy` on a 3-process, 2-stage symmetric Rademacher random walk.
- **Discrepancies documented & repaired**: Four mathematical discrepancies in the compiled source
  `main.tex` are formally disproved by Lean counterexamples in `Papers/arxiv_2506_17941/Errata.lean`
  and repaired in the main formalization; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Problem Setting, Iterative Selection Algorithm (Definition 2.1) | `Defs.lean` | `PathSpace`, `CoordPathSpace`, `SelectionSchedule`, `IterativeSelectionAlg`, `selected`, `history`, `evalIndex`, `eval` |
| Section 3: Greedy Selection Algorithm (Definition 3.1) | `Defs.lean` | `descRel`, `topByValue`, `greedyAlg` |
| Section 3: Temporal & Greedy Index Systems (Definitions 3.2–3.3), Alignment Map (Definition 3.4) | `Alignment.lean` | `rankOrderPerm`, `stagePerm`, `greedyPerm`, `alignMap`, `alignMapInv`, `alignEquiv`, `alignCoordMap`, `alignCoordEquiv` |
| Section 3 (Proposition 3.5) & Appendix A.1 | `MeasurePreserving.lean` | `diffCoord`, `cumSumCoord`, `diffLinearEquiv`, `diffEquiv`, `slicePerm`, `sliceSeq`, `diffCoord_alignCoordMap`, `measurePreserving_alignCoordMap`, `law_alignMap_eq`, `hasFDerivAt_alignCoordMap_of_locallyConst` |
| Section 3 (Proposition 3.6) & Appendix A.2 (Proposition A.1, Lemma A.2) | `Dominance.lean` | `orderStatistic_add_le_add`, `surviving_rank_le_aligned_greedy`, `greedy_dominance` |
| Section 4: Main Result (Theorem 4.1) & Joint Witness | `Dominance.lean` | `expected_alg_le_greedy`, `lintegral_posPart_alg_le_greedy`, `witnessSchedule`, `witnessProcess`, `witness_expected_alg_le_greedy` |
| Source Counterexamples | `Errata.lean` | `errata_temporalIndex_collision`, `errata_alignment_stageIndex_nonunique_and_mismatch`, `errata_appendix_stronger_prop_false_rejected`, `errata_measurable_alg_non_differentiable_ae`, `errata_jacobian_det_neg_one` |
