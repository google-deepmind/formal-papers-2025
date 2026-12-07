# Searching for Falsified Clause in Random $(\log n)$-CNFs is Hard for Randomized Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Searching for Falsified Clause in Random $(\log n)$-CNFs is Hard for Randomized Communication"* by Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (`arXiv:2507.12124v1`), proving that with high probability a uniformly random $\Delta$-CNF formula $\varphi \sim \mathfrak{F}(m, n, \Delta)$ with $\Delta \ge c \log_2 n$ ($c \ge 160$) and $m \le \alpha n 2^{\Delta}$ under a uniformly random variable partition $(A, A^c)$ requires $\Omega(n)$ randomized (public-coin, private-coin, and deterministic) communication complexity to solve the falsified-clause search problem $\mathsf{Search}(\varphi, A)$.

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Searching for Falsified Clause in Random (log n)-CNFs is Hard for Randomized Communication*
- **Author(s)**: Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, Weiqiang Yuan
- **Copyright**: Copyright © 2025 Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, Weiqiang Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12124 (`arXiv:2507.12124v1`, updated 2025-07-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_12124` and are exported via `Papers/arxiv_2507_12124.lean`. The formalization directly builds on canonical upstream carriers from `Mathlib`, `Cslib`, and `CslibFrontier` (`BitString`, `Protocol`, `PublicCoin.ecomplexity`, `PrivateCoin.ecomplexity`, `Protocol.ecomplexity`, `CNF`, `PMF.minEntropy`, `PMF.uniformOfFinset`, `PMF.uniformOfFintype`, `PMF.filter`, `Real.binEntropy`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_12124/Defs.lean` | `KClause`, `KCNF`, `randomCNF`, `searchRel`, `BipartiteGraph`, `IsExpander`, `errClauses`, `IsGoodPartition`, `BipartiteCNF`, `binEntropyTwo`, `coordMarginal`, `IsSpreadOn`, `IsSpread`, `IsStructured`, `fixedCoords`, `IsSubcubeLikeRect`, `rectDeficiency`, and `ProtocolTree` (`Valid`, `IsTotal`, `IsSubcubeLike`, `run`, `shave`, `codim`, `leafCodim`). |
| `Papers/arxiv_2507_12124/Concentration.lean` | Exponential-tail MGF bound (`mgf_le_of_exp_tail`), adaptive supermartingale concentration (`adaptive_exp_tail_concentration`), and the density-restoring partition (`exists_densityRestoringPartition_on`, `exists_densityRestoringPartition`). |
| `Papers/arxiv_2507_12124/SubcubeConversion.lean` | Total subcube-like protocol conversion (`general_to_subcube_total`), exponential-error conversion (`exists_subcube_protocol_exp_error`), and constant/polynomial-error conversion (`exists_subcube_protocol_of_eps`). |
| `Papers/arxiv_2507_12124/ExpanderClosure.lean` | Tree expander closure (`exists_tree_expander_closure`, `exists_protocol_expander_closure`), leaf falsification bounds (`clause_falsify_prob_le_of_not_mem_closure`), subcube-like protocol error bound (`subcube_protocol_error_bound`), and the bipartite expander CNF lower bound (`bipartite_cnf_communication_bound`). |
| `Papers/arxiv_2507_12124/RandomExpansion.lean` | Chvátal–Szemerédi unsatisfiability (`randomCNF_satisfiable_prob_le`, `chvatal_szemeredi_unsat_whp`) and high-probability expansion of random bipartite clause-variable incidence graphs (`randomCNF_not_expander_prob_le`, `random_bipartite_graph_expander_whp`). |
| `Papers/arxiv_2507_12124/GoodPartition.lean` | Deterministic unique-neighbor decomposition (`exists_disjoint_private_neighbors`, `partition_expander_of_isExpander`), error-clause expectation and satisfaction bounds (`expected_card_errClauses_le`, `prob_exists_errClause_unsat_le`), and high-probability existence of good partitions (`random_partition_isGood_prob_le`, `random_partition_isGood_whp`). |
| `Papers/arxiv_2507_12124/RandomCNF.lean` | Direct large-width bound (`large_width_protocol_success_le`), good-partition reduction (`good_partition_protocol_success_le`), main randomized/private-coin/deterministic communication lower bounds (`main_random_cnf_communication_lower_bound`, `main_random_cnf_privateCoin_lower_bound`, `main_random_cnf_det_lower_bound`), and joint non-vacuity witnesses (`bipartite_cnf_nonvacuity_witness`, `main_random_cnf_nonvacuity_witness`). |

## Statement-to-Lean Mapping

Every compiled definition, fact, claim, lemma, algorithm, and theorem in `arXiv:2507.12124v1` (`intro.tex`, `random-cnf-cc.tex`, `appendix.tex`, `defs.tex`) is formalized under `Papers.arxiv_2507_12124`:

| Source item | Lean declaration(s) |
| :--- | :--- |
| Definition 1 ($\mathsf{Search}(\varphi)$, Section 1) | `searchRel`, `searchRel_iff` |
| Definition 2 (Random $\Delta$-CNF $\mathfrak{F}(m, n, \Delta)$, Section 1.1) | `KClause`, `KCNF`, `randomCNF`, `toOuterMeasure_randomCNF_toReal` |
| Theorem 3 (Chvátal–Szemerédi, Section 1.1) | `randomCNF_satisfiable_prob_le`, `randomCNF_satisfiable_prob_le_exp`, `chvatal_szemeredi_unsat_whp` |
| Theorem 4 (Main randomized lower bound, Section 1.1) | `main_random_cnf_communication_lower_bound`, `main_random_cnf_privateCoin_lower_bound`, `main_random_cnf_det_lower_bound` |
| Definition 5 ($(r, \Delta, \alpha\Delta)$-expander, Section 2) | `BipartiteGraph`, `BipartiteGraph.IsExpander`, `BipartiteGraph.isExpander_iff` |
| Lemma 6 (Expansion of random bipartite graphs, Section 2) | `expanderRadiusConst`, `randomCNF_not_expander_prob_le`, `random_bipartite_graph_expander_whp` |
| Theorem 7 (Bipartite expander CNF lower bound, Section 3) | `BipartiteCNF`, `bipartite_cnf_communication_bound` |
| Lemma 8 (Good random variable partition, Section 3.1 & Appendix A) | `IsGoodPartition`, `randomCNFWithPartition`, `partition_expander_of_isExpander`, `random_partition_isGood_prob_le`, `random_partition_isGood_whp` |
| Reduction of Theorem 4 to Theorem 7 (Section 3.1) | `good_partition_protocol_success_le`, `large_width_protocol_success_le`, `le_publicCoin_ecomplexity_of_det_success_lt` |
| Definition 9 (Min-entropy, Section 3.2) | `PMF.minEntropy` (upstream `CslibFrontier.Probability.MinEntropy`) |
| Definition 10 ($\gamma$-spread variables, Section 3.2) | `coordMarginal`, `IsSpreadOn`, `IsSpread` |
| Definition 11 ($(I, \gamma)$-structured variables, Section 3.2) | `IsStructured`, `fixedCoords`, `eq_fixedCoords_of_isStructured` |
| Definition 12 ($\gamma$-subcube-like rectangle, Section 3.2) | `IsSubcubeLikeRect`, `isSubcubeLikeRect_iff` |
| Definition 13 ($\gamma$-subcube-like protocol, Section 3.2) | `ProtocolTree`, `ProtocolTree.Valid`, `ProtocolTree.IsSubcubeLike`, `ProtocolTree.run` |
| Definition 14 (Codimension, Section 3.2) | `ProtocolTree.nodeCodim`, `ProtocolTree.codim`, `ProtocolTree.leafCodim` |
| Lemma 15 (Density Restoring Partition, Section 3.2) | `DRPPiece`, `exists_densityRestoringPartition_on`, `exists_densityRestoringPartition` |
| Lemma 16 (GGJL25 $\varepsilon$-error conversion, Section 3.3) | `exists_subcube_protocol_of_eps` |
| Lemma 17 (Exponential-error subcube conversion, Section 3.3) | `exists_subcube_protocol_exp_error` |
| Algorithm 2, Fact 18, Claim 19 & Claim 20 (Section 3.3 & Appendix D) | `rectDeficiency`, `general_to_subcube_total` (internalizing Fact 18, Claim 19, and Claim 20 via `ProtocolTree.shave`) |
| Lemma 21 (Adaptive exponential-tail concentration, Section 3.3 & Appendix C) | `mgf_le_of_exp_tail`, `adaptive_exp_tail_concentration` |
| Lemma 22 (Protocol expander closure, Section 3.4) | `LabeledTree`, `ProtocolTree.aliceFixedTree`, `ProtocolTree.bobFixedTree`, `exists_protocol_expander_closure` |
| Lemma 23 (Subcube-like protocol error bound, Section 3.4) | `subcube_protocol_error_bound` |
| Claim 24 (Leaf falsification outside closure, Section 3.4) | `clause_falsify_card_le_of_left_deg`, `clause_falsify_card_le_of_right_deg`, `clause_falsify_prob_le_of_not_mem_closure` |
| Claim 25 (Leaf expectation bound inside Lemma 23, Section 3.4) | Internalized via `subcube_tree_falsify_core` inside `subcube_protocol_error_bound` (see Formalization Notes) |
| Lemma 26 (Technical tree expander closure, Appendix B) | `LabeledTree.IsMonotoneBound`, `LabeledTree.IsClosureFor`, `exists_tree_expander_closure` |
| Non-vacuity witnesses | `bipartite_cnf_nonvacuity_witness`, `main_random_cnf_nonvacuity_witness` |

## Formalization Notes

- **Internalization of the leaf-expectation claim inside `subcube_protocol_error_bound`**: In the proof of Lemma 23 (Section 3.4), the paper states an unlabelled intermediate expectation claim (Claim 25) bounding $\mathbb{E}_{\bm{\ell}}[\sum_{i \in J_{\bm{\ell}}} p_i(\bm{\ell})] \le 2^{-\gamma\alpha\Delta/2} \cdot d$. In the Lean formalization, `subcube_protocol_error_bound` establishes Lemma 23 directly via the private inductive potential helper `subcube_tree_falsify_core`, obtaining the explicit bound $(1 + 4 \cdot \mathrm{codim}(\Pi) / (\alpha \Delta)) \cdot 2^{-\gamma \alpha \Delta / 2}$ (which also covers $\mathrm{codim}(\Pi) = 0$) without needing a separate top-level lemma for Claim 25. The tree and protocol expander-closure lemmas (`exists_tree_expander_closure` and `exists_protocol_expander_closure`) are nevertheless formalized independently in `ExpanderClosure.lean`.
- **Minor index typos in the source preprint**: In Definition 11 and Lemma 15, the source `.tex` writes $[m] \setminus I$ and $[m] \setminus I^j$ for the unfixed coordinates of a length-$n$ boolean vector; the formalization uses the intended variable complement $[n] \setminus I$ (`Iᶜ` / `p.fixedᶜ` in `Fin n`). Similarly, Lemma 26 makes the implicit $0 < \beta < \alpha \le 1$ hypothesis explicit.

## Explicit Constants

Where the paper states asymptotic constants ("large enough constant $c$", "$O(d/(1-\gamma))$", "$\Omega(n)$"), the formalization proves explicit elementary values:

- `mainCommConst = expanderRadiusConst (1 / 40) / 44800 > 0`, where `expanderRadiusConst η = (1 / (16 * Real.exp 1)) ^ (2 / η)`.
- Width threshold `c ≥ 160` (so `(1 / 20) * Δ / 4 ≥ 2 log₂ n`), error parameter `ε < 1 - exp (-5)` (covering `ε = 1 / 3` and every `ε ≤ 0.99`, witnessed by `exp_neg_five_lt_one_hundredth`).
- Subcube conversion codimension `≤ (7 / (1 - γ)) * d` for exponential error `exp (-d)` (`exists_subcube_protocol_exp_error`), and `≤ (4 / ((1 - γ) * ε)) * d` for error `ε` (`exists_subcube_protocol_of_eps`).
