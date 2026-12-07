# Communication Complexity is NP-hard (`arXiv:2507.10426`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Communication Complexity is NP-hard"* by Shuichi Hirahara, Rahul Ilango,
and Bruno Loff (`arXiv:2507.10426`), verified under standard Lean axioms on canonical
`Cslib.Communication`, `Cslib.Complexity`, and `Mathlib` carriers.

## Source & Attribution

- **Title**: *Communication Complexity is NP-hard*
- **Author(s)**: Shuichi Hirahara, Rahul Ilango, Bruno Loff
- **Copyright**: \Copyright{Rahul Ilango, Bruno Loff, and Shuichi Hirahara}
- **Source**: https://arxiv.org/abs/2507.10426 (`arXiv:2507.10426v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

The paper resolves Yao's 1979 question by proving that deciding whether deterministic two-way
communication complexity satisfies $\mathsf{CC}(f) \le k$, given the communication matrix of $f$ and
a number $k$, is $\mathsf{NP}$-complete, building on Jiang and Ravikumar's reduction from minimum
vertex cover to the $1$-partition number $\chi_1(f)$.

All six numbered paragraphs (`\npar 1`–`\npar 6`) of `main.tex` are formalized under namespace
`Papers.arxiv_2507_10426`:

| Source Locator | Mathematical Content | Lean 4 Declarations |
| --- | --- | --- |
| `\npar 1` (`main.tex:35-38`) | Problem definitions and $\mathsf{NP}$-completeness of deciding $\mathsf{CC}(f) \le k$ and $\chi_1(f) \le k$ | `CommMatrixInstance`, `encCommMatrixInstance`, `CommComplexity`, `OnePartitionProblem`, `CommComplexity_mem_NP`, `CommComplexity_npHard`, `CommComplexity_npComplete`, `OnePartitionProblem_mem_NP`, `OnePartitionProblem_npHard`, `OnePartitionProblem_npComplete` |
| `\npar 2` (`main.tex:40-48`) | Deterministic protocols, $1$-monochromatic rectangles, $\chi_1(f)$, and $\mathsf{CC}(f) \ge \lceil \log_2 \chi_1(f) \rceil$ | `communicationComplexity`, `IsOneMonochromaticRectangle`, `IsDisjointOnePartition`, `onePartitionNumber`, `onePartitionNumber_le_true_leaves`, `clog_onePartitionNumber_le_communicationComplexity` |
| `\npar 3` (`main.tex:58-101`, `f_G.pdf`) | Jiang–Ravikumar graph gadget $f_G$ and exact identity $\chi_1(f_G) = n + 4|E| + \kappa(G)$ | `OrderedEdge`, `minVertexCoverSize`, `graphMatrix`, `onePartitionNumber_graphMatrix_le_of_isVertexCover`, `le_onePartitionNumber_graphMatrix`, `onePartitionNumber_graphMatrix_eq` |
| `\npar 4` (`main.tex:113-140`, `fig1.pdf`) | Non-binary protocol trees, `NFCV` split, subtree leaf counts $4|E|$ and $2n + 4|E| + 2|C|$, and $\mathsf{CC}(f_G) \le \lceil \log_2(n + 2|E| + \kappa(G)) \rceil + 2$ | `MultiaryProtocol`, `MultiaryProtocol.toProtocol`, `isNfcvCol`, `card_nfcvCol`, `card_leftRowClass`, `graphMultiaryProtocol`, `leafCount_graphSubtrees`, `run_graphMultiaryProtocol`, `communicationComplexity_graphMatrix_le` |
| `\npar 5` & Conclusion (`main.tex:142-160, 192-197`) | Block-diagonal padding, direct-sum additivity $\chi_1(\mathrm{diag}(f_1, f_2)) = \chi_1(f_1) + \chi_1(f_2)$, exact gap $\mathsf{CC} = \ell^* + 2$ vs. $\ge \ell^* + 3$, and polynomial-time Karp reductions from `VertexCover` | `directSum`, `identityMatrix`, `paddedGraphMatrix`, `onePartitionNumber_directSum`, `onePartitionNumber_identityMatrix`, `onePartitionNumber_paddedGraphMatrix_eq`, `repairedPaddedGraphMatrix`, `communicationComplexity_repairedPaddedGraphMatrix_eq_of_le`, `communicationComplexity_repairedPaddedGraphMatrix_ge_of_gt`, `minVertexCoverSize_le_iff_communicationComplexity_repairedPaddedGraphMatrix_le`, `polyTimeReducible_VertexCover_OnePartitionProblem`, `polyTimeReducible_VertexCover_CommComplexity` |
| `\npar 6` (`main.tex:162-186`) | Strengthened lower bound $\mathsf{CC}(f) \ge \lceil \log_2 \chi_1(f) \rceil + 1$ for every non-constant Boolean matrix $f$ | `IsNonConstantMatrix`, `one_le_communicationComplexity_of_isNonConstantMatrix`, `onePartitionNumber_eq_one_of_depth_eq_one`, `clog_onePartitionNumber_add_one_le_communicationComplexity` |

## Module Map

- `Papers/arxiv_2507_10426.lean` — Top-level umbrella re-exporting all modules of the package.
- `Papers/arxiv_2507_10426/Defs.lean` — Core definitions, non-binary protocol compilation, graph
  communication matrices, and multi-tape Turing-machine problem encodings.
- `Papers/arxiv_2507_10426/PartitionLowerBound.lean` — Partition-number lower bounds
  (`⌈log₂ χ₁(f)⌉ + 1 ≤ CC(f)` for non-constant `f`) and direct-sum additivity of `χ₁`.
- `Papers/arxiv_2507_10426/GraphGadget.lean` — Upper and lower bounds proving
  `χ₁(f_G) = n + 4|E| + κ(G)` and `χ₁(f_G') = 2^(ℓ + 1) + κ(G) - k`.
- `Papers/arxiv_2507_10426/ProtocolUpperBound.lean` — Non-binary protocol upper bound for `f_G`,
  analysis and `K₂` witnesses for `paddedGraphMatrix`, and unconditional gap theorems for
  `repairedPaddedGraphMatrix`.
- `Papers/arxiv_2507_10426/NPMembership.lean` — Protocol tree pruning (`exists_pruned_protocol`) and
  polynomial-time `NP` verifiers for `OnePartitionProblem` and `CommComplexity`.
- `Papers/arxiv_2507_10426/Hardness.lean` — Polynomial-time Karp reductions from
  `Cslib.Complexity.VertexCover`, `NP`-hardness and `NP`-completeness theorems, and non-degenerate
  joint witnesses on `K₃`.

## Formalization Notes

In Paragraph 5 (`main.tex:159-160`, echoed at `main.tex:194-195`, `arXiv:2507.10426`), after
establishing $\chi_1(f_G') = 2^{\ell + 1} + \kappa(G) - k$ (`main.tex:157`) for
$f_G' = \mathrm{diag}(f_G, \mathrm{Id}_d)$ with $d = d_0 + d_1$, $d_0 = 2^\ell - n - 2|E| - k$, and
$d_1 = 2^\ell - 2|E|$, the text writes *"if $k \le \kappa(G)$, $\mathsf{CC}(f_G') = \ell + 2$"* and
*"if $k > \kappa(G)$, $\chi_1(f_G') > 2^{\ell + 1}$, which by paragraph 6 implies
$\mathsf{CC}(f_G') \ge \ell + 3$"*:

1. **Transposed comparison direction (`main.tex:159-160, 194-195`):** Relative to the reduction goal
   at `main.tex:144` (distinguishing $\kappa(G) \le k$ from $\kappa(G) > k$) and the formula
   $\chi_1(f_G') = 2^{\ell + 1} + \kappa(G) - k$, the inequality signs $k \le \kappa(G)$ and
   $k > \kappa(G)$ are transposed: when $k < \kappa(G)$ (so $k \le \kappa(G)$ holds),
   $\chi_1(f_G') > 2^{\ell + 1}$ gives $\mathsf{CC}(f_G') \ge \ell + 3$
   (`Papers.arxiv_2507_10426.paddedGraphMatrix_cc_ge_of_lt`), whereas when $\kappa(G) < k$ (so
   $k > \kappa(G)$ holds, for $n \ge 1$), $\mathsf{CC}(f_G') = \ell + 2$
   (`Papers.arxiv_2507_10426.paddedGraphMatrix_cc_eq_of_gt`). Concrete counterexamples to both
   literal directions on $G = K_2$ ($n = 2, |E| = 1, \kappa(K_2) = 1$) at $k = 0$ ($\ell = 2$,
   $\mathsf{CC}(f_{K_2}') \ge 5 \ne 4$) and $k = 2$ ($\ell = 3$, $\mathsf{CC}(f_{K_2}') = 5 < 6$)
   are verified in `Papers.arxiv_2507_10426.paddedGraphMatrix_k2_zero_counterexample` and
   `Papers.arxiv_2507_10426.paddedGraphMatrix_k2_two_counterexample`.
2. **Boundary row class on Bob's `0`-branch (`main.tex:159`):** In the upper-bound protocol for
   $f_G' = \mathrm{diag}(f_G, \mathrm{Id}_d)$ at `main.tex:159`, when Bob's input lies in the left
   branch (outside `NFCV` and outside the last $d_1$ columns of $\mathrm{Id}_d$), the last $d_1$
   rows of $\mathrm{Id}_d$ are identically zero across all left-branch columns, whereas every row of
   $f_G$ and every one of the first $d_0$ rows of $\mathrm{Id}_d$ attains $1$ on at least one
   left-branch column (`Papers.arxiv_2507_10426.paddedGraphMatrix_leftBranch_zero_row`). When
   $\kappa(G) < k$, this additional all-zero row class still fits within
   $(n + 2|E| + \kappa(G)) + d_0 + 1 \le 2^\ell$ messages
   (`Papers.arxiv_2507_10426.paddedGraphMatrix_cc_eq_of_gt`). To cover the equality boundary
   $\kappa(G) = k$ uniformly as well, `Papers.arxiv_2507_10426.repairedPaddedGraphMatrix` sets
   $\ell^* = \lceil \log_2(n + 2|E| + k + 1) \rceil$ (ensuring $d_0 \ge 1$) and replaces
   $\mathrm{Id}_d$ by `pinnedIdentityMatrix d d₀`, which sets entry $(i, 0) = 1$ for rows
   $i \ge d_0$ so they share the left-branch profile of extra row $0$ while preserving
   $\chi_1 = d$ (`Papers.arxiv_2507_10426.onePartitionNumber_pinnedIdentityMatrix`). This yields
   $\mathsf{CC}(f_G^*) = \ell^* + 2$ whenever $\kappa(G) \le k$ and
   $\mathsf{CC}(f_G^*) \ge \ell^* + 3$ whenever $\kappa(G) > k$ unconditionally for all $G$ and $k$
   (`Papers.arxiv_2507_10426.minVertexCoverSize_le_iff_communicationComplexity_repairedPaddedGraphMatrix_le`),
   completing the polynomial-time reduction in
   `Papers.arxiv_2507_10426.polyTimeReducible_VertexCover_CommComplexity`.
