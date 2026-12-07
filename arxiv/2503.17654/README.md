# LZMidi: Compression-Based Symbolic Music Generation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Connor Ding, Abhiram Gorle, Sagnik Bhattacharya, Divija Hasteer, Naomi Sagan, and Tsachy Weissman, *LZMidi: Compression-Based Symbolic Music Generation* (`arXiv:2503.17654v1`).

## Source & Attribution

- **Title**: *LZMidi: Compression-Based Symbolic Music Generation*
- **Author(s)**: Connor Ding, Abhiram Gorle, Sagnik Bhattacharya, Divija Hasteer, Naomi Sagan, Tsachy Weissman
- **Copyright**: Copyright © 2025 Connor Ding, Abhiram Gorle, Sagnik Bhattacharya, Divija Hasteer, Naomi Sagan, Tsachy Weissman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17654 (`arXiv:2503.17654v1`); arXiv cs.SD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every mathematical definition, lemma, fact, corollary, and theorem in Section III (`Mathematical_Background.tex`, Equation `(1)` and Theorem III.1), Section IV-A (`Methods.tex`, discrete MIDI alphabet encoding), and Appendix A–B (`Appendix.tex`, LZ78 prefix-tree parsing, node counts, Dirichlet-smoothed sequential probability assignment, empirical log loss, Definition B.1, Remark B.2, Definition B.3, Fact B.5, Corollaries B.6–B.7, and Theorem B.4).
- **Excluded empirical material**: Experimental benchmarks, audio quality metrics, and neural baseline descriptions in Sections IV-B–C, Section V, and Appendix C contain no mathematical theorems and are not formalized.

## Module Structure

- [`Papers/arxiv_2503_17654/TreeParsing.lean`](Papers/arxiv_2503_17654/TreeParsing.lean):
  - Symbolic MIDI alphabet (`MidiSymbol := Fin 90`, rest `0`, continuation `1`, pitches `2..89`, Section IV-A).
  - Finite- and infinite-sequence prefixes (`prefixList`, `seqPrefix`), symbol counts (`symbolCount`, Definition B.3), and empirical corpus prefix counts (`prefixSampleCount`).
  - LZ78 prefix-tree state (`LZ78State`, tracking the ordered node symbol history $\mathcal{S}(u)$ via `history` and derived transition counts `counts`), incremental parsing (`step`, `parseFrom`, `parseSeq`, `trainCorpus`), and test-time context lookup (`traceNode`, Appendix A & B).
  - Prefix-closedness and depth bound `≤ n` (`isValidTree_trainCorpus`, Remark B.2), finite tree cardinality bound (`tree_card_le_maxTreeNodes`), test-time node stabilization (`traceNode_eq_prefixList`), and deterministic sandwich bounds on node visits and symbol counts (`counts_sandwich_bounds`, `nodeVisits_sandwich_bounds`, Fact B.5).
- [`Papers/arxiv_2503_17654/SequentialAssignment.lean`](Papers/arxiv_2503_17654/SequentialAssignment.lean):
  - General sequence-dependent node-wise sequential probability assignments (`NodeSPA`, mapping observed node symbol histories `List α` to `PMF α`) and asymptotic empirical consistency along individual sequences (`IsAsymptoticallyConsistent`, Theorem B.4).
  - Dirichlet-smoothed LZ78 sequential probability assignment (`dirichletWeight`, `dirichletNodeSPA`, Equation `(1)` in Section III and Equation `(7)` in Appendix A), positivity, normalization, and asymptotic empirical consistency (`dirichletNodeSPA_isAsymptoticallyConsistent`).
  - Induced sequence probability measure $Q^m_{X^n}$ (`lz78SeqPMF`, Definition B.1), chain-rule log-probability decomposition (`neg_log_lz78SeqPMF_eq_sum`), empirical log loss $L(x^n)$ (`lz78LogLoss`, Appendix A), and discrete Kullback–Leibler divergence identity on `PMF` (`klDiv_pmf_eq_ofReal_sum`).
- [`Papers/arxiv_2503_17654/UniversalConvergence.lean`](Papers/arxiv_2503_17654/UniversalConvergence.lean):
  - Prefix probabilities (`prefixProb`) and telescoping conditional product identity (`prod_prefixProb_ratio_eq`).
  - Almost-sure convergence of empirical prefix frequencies via the Strong Law of Large Numbers (`tendsto_all_prefixSampleCount_div_ae`).
  - Almost-sure unbounded node visits (`tendsto_nodeVisits_ae`, Corollary B.6), convergence of node empirical conditional symbol ratios (`tendsto_empirical_condRatio_ae`, Fact B.5), and convergence of node SPA conditional probabilities (`tendsto_nodeSPA_prob_ae`, Corollary B.7).
  - Universal almost-sure Kullback–Leibler divergence convergence $D(P_{X^n} \| Q^m_{X^n}) \to 0$ for general asymptotically consistent SPAs (`tendsto_klDiv_lz78_ae`, `tendsto_toReal_klDiv_lz78_ae`, Theorem B.4) and for the Dirichlet-smoothed LZ78-SPA (`tendsto_klDiv_dirichletLZ78_ae`, `tendsto_toReal_klDiv_dirichletLZ78_ae`, Theorem III.1).
  - Concrete non-vacuity instantiation on the MIDI alphabet (`midi_dirichletLZ78_universal_convergence`).

## Formalization Notes

- In Appendix B (Fact B.5), the statement in the manuscript contains minor typographical index slips ($Y^{t-1} \in \mathcal{A}^n$ and $P_{X_t \mid X^{t-1}}(a \mid Y^t)$) where its proof uses $Y^{t-1} \in \mathcal{A}^{t-1}$ and $P_{X_t \mid X^{t-1}}(a \mid Y^{t-1})$; `tendsto_empirical_condRatio_ae` formalizes the intended length-$(t-1)$ conditioning prefix (`prefixList y t.val`).
