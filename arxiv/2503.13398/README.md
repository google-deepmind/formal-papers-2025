# Deciding if a DAG is Interesting is Hard (`arXiv:2503.13398v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Deciding if a DAG is Interesting is Hard*
- **Author(s)**: Jean-Lou De Carufel, Anil Maheshwari, Saeed Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna
- **Copyright**: Copyright © 2025 Jean-Lou De Carufel, Anil Maheshwari, Saeed Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13398 (`arXiv:2503.13398v1`); arXiv cs.CC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes the main results of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, compiled source `main.tex`, lines 1–571) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Interestingness score and decision problems (Section 1)**:
   For an edge-weighted finite directed graph $G = (V, E)$ with weights $w : E \to \mathbb{N}$ and a directed path $\Pi = e_1, \dots, e_\ell$, the interestingness score is
   $$\mathrm{score}(\Pi) := \sum_{i=1}^{\ell} w(e_i) \cdot \log_2(i + 1), \qquad \mathrm{score}(\mathcal{C}) := \sum_{\Pi \in \mathcal{C}} \mathrm{score}(\Pi).$$
   We formalize the decision problems $\mathrm{IP}$ (`ipLanguage`: deciding whether a directed acyclic graph admits an edge-disjoint path partition of score at least $\log_2 t$) and $k$-$\mathrm{IP}$ (`kipLanguage k`: deciding whether a directed acyclic graph admits a collection of edge-disjoint $k$-paths of score at least $\log_2 t$) relative to canonical binary-and-unary Turing-machine encodings (`encodeIPInstance`, `encodeKIPInstance`, with encoding-invariance theorems `mem_ipLanguage_iff_of_encode_eq` and `mem_kipLanguage_iff_of_encode_eq`).
2. **NP-hardness of $\mathrm{IP}$ on DAGs (Section 2, Theorem `thm:ip`)**:
   - Polynomial-time 3-SAT normalization (`normalizeThreeSAT`, `computableInPolyTime_normalizeThreeSAT`) ensuring every clause has three distinct variables and every variable appears at least once ($\sum_{i=1}^n \ell_i = 3m$).
   - Construction of the 7-layer weighted gadget DAG $G^*_f$ (`ipReductionGraph`) with two distinct edge weights ($1$ and $29m$) and threshold $t = (2^5 \cdot 3^2 \cdot 5! \cdot (6!)^3)^m \cdot (7^{87})^{m^2}$ (`ipReductionTarget`), acyclicity (`ipReductionGraph_isDAG`), bidirectional satisfiability equivalence (`ipReduction_mem_ipLanguage_iff`), polynomial-time computability (`computableInPolyTime_ipReduction_normalizeThreeSAT`), and NP-hardness (`ipLanguage_isNPHard`).
3. **NP-hardness of $k$-$\mathrm{IP}$ on DAGs for fixed $k \ge 3$ (Section 3, Theorem `thm:kip`)**:
   - Polynomial-time reduction from Independent Set to Vertex Cover on cubic graphs (`polyTimeManyOneReducible_independentSet_cubicVertexCover`, Garey–Johnson–Stockmeyer 1976) and dual incidence reduction to $(3,2)$-Set-Cover (`cubicVertexCoverToThreeTwoSetCover`, `cubicVertexCoverToThreeTwoSetCover_mem_iff`).
   - Construction of the unit-weight gadget DAG $G_k$ (`kipReductionGraph`) with $(k-3)$-edge subdivided entry paths and threshold $t = (k+1)!^{2n+m-\tau}$ (`kipReductionTarget`), acyclicity (`kipReductionGraph_isDAG`), bidirectional $(3,2)$-Set-Cover equivalence (`kipReduction_mem_kipLanguage_iff`), polynomial-time computability (`computableInPolyTime_cubicVertexCoverToKIP`), and NP-hardness for every fixed $k \ge 3$ (`kipLanguage_isNPHard`).

## Module Organization

| Source Section / Item | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex:182–230`) | `Papers/arxiv_2503_13398/Basic.lean` | `WeightedFinDigraph`, `pathScore`, `IsPathPartition`, `IsEdgeDisjointKPaths`, `collectionScore`, `IPInstance`, `ipLanguage`, `KIPInstance`, `kipLanguage`, `encodeIPInstance`, `encodeKIPInstance` |
| Section 2 (`thm:ip`, `main.tex:232–406`, `figs/pic2.pdf`) | `Papers/arxiv_2503_13398/IPGraph.lean` | `IsIPReadyThreeSAT`, `ipVarOccCount`, `sum_ipVarOccCount`, `IPVert`, `ipReductionGraph`, `ipReductionTarget`, `ipReduction`, `ipReductionGraph_isDAG` |
| Section 2 (`thm:ip`, logarithmic bounds) | `Papers/arxiv_2503_13398/IPScore.lean` | `logb_ipReductionTarget`, `step1_logb_ineq`, `step2_logb_ineq` |
| Section 2 (`thm:ip`, forward direction) | `Papers/arxiv_2503_13398/IPForward.lean` | `fwd_paths_exists` |
| Section 2 (`thm:ip`, backward direction & equivalence) | `Papers/arxiv_2503_13398/IPBackwardStep1.lean`, `Papers/arxiv_2503_13398/IPHardness.lean` | `bwd_step1_all_typeT_at_pos5`, `bwd_satisfiable_of_score`, `ipReduction_mem_ipLanguage_iff` |
| Section 2 (`thm:ip`, 3-SAT normal form) | `Papers/arxiv_2503_13398/ThreeSATNormalForm.lean` | `IsNormalizedThreeSAT`, `normalizeThreeSAT`, `normalizeThreeSAT_isSatisfiable_iff`, `computableInPolyTime_normalizeThreeSAT` |
| Section 2 (`thm:ip`, poly-time & NP-hardness) | `Papers/arxiv_2503_13398/PolyTimeBinary.lean`, `Papers/arxiv_2503_13398/PolyTimeIP.lean` | `binaryAdd`, `binaryMulConst`, `binaryPowConst`, `computableInPolyTime_ipReduction_normalizeThreeSAT`, `polyTimeManyOneReducible_threeSAT_ip`, `ipLanguage_isNPHard` |
| Section 3 (`thm:kip`, cubic graphs & $(3,2)$-Set-Cover) | `Papers/arxiv_2503_13398/CubicVertexCover.lean`, `Papers/arxiv_2503_13398/PolyTimeCubic.lean` | `IsCubicFinGraph`, `cubicVertexCoverLanguage`, `polyTimeManyOneReducible_independentSet_cubicVertexCover`, `cubicVertexCoverToThreeTwoSetCover`, `cubicVertexCoverToThreeTwoSetCover_mem_iff` |
| Section 3 (`thm:kip`, $k$-IP gadget & equivalence) | `Papers/arxiv_2503_13398/KIPGraph.lean`, `Papers/arxiv_2503_13398/DualEdgeIndex.lean`, `Papers/arxiv_2503_13398/KIPBackward.lean`, `Papers/arxiv_2503_13398/KIPHardness.lean` | `IsThreeTwoSetCover`, `KIPVertex`, `kipReductionGraph`, `kipReductionTarget`, `kipReduction`, `kipReductionGraph_isDAG`, `kipReduction_mem_kipLanguage_iff`, `cubicVertexCoverToKIP_mem_iff` |
| Section 3 (`thm:kip`, poly-time & NP-hardness) | `Papers/arxiv_2503_13398/PolyTimeKIP.lean` | `cubicVertexCoverToKIP`, `computableInPolyTime_cubicVertexCoverToKIP`, `polyTimeManyOneReducible_threeSAT_kip`, `kipLanguage_isNPHard` |
| Top-level export | `Papers/arxiv_2503_13398.lean` | Re-exports all 16 modules of `Papers.arxiv_2503_13398` |
