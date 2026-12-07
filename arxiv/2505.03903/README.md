# Maximizing Alternating Paths via Entropy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Chen, Felix Christian Clemen, and Jonathan A. Noel,
*"Maximizing Alternating Paths via Entropy"* (`arXiv:2505.03903v1`).

## Formalization Notes

- **Title**: *Maximizing Alternating Paths via Entropy*
- **Authors**: Hao Chen, Felix Christian Clemen, Jonathan A. Noel
- **Source**: https://arxiv.org/abs/2505.03903 (`arXiv:2505.03903v1`, `arXiv:2505.03903v1`)

None.

## Source & Attribution

- **Title**: *Maximizing Alternating Paths via Entropy*
- **Author(s)**: Hao Chen, Felix Christian Clemen, Jonathan A. Noel
- **Copyright**: Copyright © 2025 Hao Chen, Felix Christian Clemen, Jonathan A. Noel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03903 (`arXiv:2505.03903v1`, `arXiv:2505.03903v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2505.03903v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, two-color auxiliary forest construction (Figures 1–3), example,
lemma, proposition, theorem, Appendix A polynomial identity, and Section 5 algebraic-expansion /
domination proof in `SemiInducibility.tex` (`arXiv:2505.03903v1`)
is formalized inside `namespace Papers.arxiv_2505_03903` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional
conjecture hypotheses. The two closing open-problem paragraphs of Section 5 discussing general
trees and multicolor ($r > 2$) edge colorings (including Figure 4) are informal
future-work remarks without theorems or proofs.

### Headline Results

- **Odd-length alternating paths** (`\label{thm:paths}`, `homDensity_altPath_odd_le`,
  `homDensity_altPath_odd_le_div`, `homCount_altPath_odd_le`): for every integer $k \ge 1$ and
  every finite red/blue edge-colored simple graph $G$ on vertex type $W$,
  $$t(P_{2k+1}^A, G) \le k^k (k+1)^{k+1} (2k+1)^{-(2k+1)},$$
  and equivalently $(2k+1)^{2k+1}\,\mathrm{hom}(P_{2k+1}^A, G) \le k^k (k+1)^{k+1}\,\lvert W\rvert^{2k+2}$.
- **Even-length alternating paths** (`\label{thm:even}`, `homDensity_altPath_even_le`,
  `homCount_altPath_even_le`): for every integer $k \ge 1$ and finite red/blue edge-colored simple
  graph $G$,
  $$t(P_{2k}^A, G) \le \left(\frac{1}{2}\right)^{2k}.$$
- **Key auxiliary forest theorem** (`\label{lem:key}`, `exists_odd_forest_key_bounds`): for every
  $k \ge 1$, constructs the finite nonempty acyclic red/blue forest $H_{2k+1}$ (`oddForest k`) with
  $e(H_{2k+1}) > 2k+1$, $k\,e_R(H_{2k+1}) = (k+1)\,e_B(H_{2k+1})$, entropy lower bound
  $t(P_{2k+1}^A, G)^{1/e(P_{2k+1}^A)} \le t(H_{2k+1}, G)^{1/e(H_{2k+1})}$, and local-pruning upper
  bound $t(H_{2k+1}, G) \le \bigl(k^{k/(2k+1)}(k+1)^{(k+1)/(2k+1)}(2k+1)^{-1}\bigr)^{e(H_{2k+1})-(2k+1)} t(P_{2k+1}^A, G)$.
- **Concluding algebraic-expansion and domination bounds** (Section 5,
  `homDensity_altPath_three_le_algebraic`, `homDensity_oneBlueFourCycle_le`,
  `homDensity_fourCycle_one_blue_le`): self-contained proofs of
  $t(P_3^A, G) \le \frac{1}{3}\left(\frac{2}{3}\right)^2$ via Sidorenko's inequality for $P_3$ and
  $t(C_4^{(B,R,R,R)}, G) \le \frac{1}{4}\left(\frac{3}{4}\right)^3$ via the domination inequality
  $t(P_3, R)^{4/3} \le t(C_4, R)$.

## Shared Mathematical Carriers

The formalization builds on shared library definitions across `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Graphs & colorings (`Mathlib` / `TauCeti`)**: `SimpleGraph`, `SimpleGraph.EdgeLabeling`,
  `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.IsAcyclic`,
  `List.IsOneDegenerateOrder`, and `TauCeti.DenseGraphLimits.homDensityFin`.
- **Discrete probability & Shannon entropy (`Mathlib` / `TauCeti` / `PaperLib`)**:
  `PMF`, `PMF.uniformFintype`, `InformationTheory.shannonEntropyRVReal`,
  `InformationTheory.condEntropyRVReal`, `InformationTheory.condMutualInfoRVReal`, and `Real.logb`.

## Module Map & Source Correspondence

| Module | Paper Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_03903/Basic.lean` | Section 1, Section 3 coverings, Section 4 walk/degree bounds, Footnote 1 | `EdgeColor`, `EdgeColoredGraph`, `ColoredHom`, `homCount`, `homDensity`, `edgeGraph`, `altPath`, `coversVertexTimes`, `coversEdgeTimes`, `pow_mul_pow_le_of_add_le` |
| `Papers/arxiv_2505_03903/Entropy.lean` | Section 3 | `rvRange`, `condProb`, `condRange`, `entropy2`, `condEntropyGiven2`, `condEntropy2`, `entropy2_le_logb2_card_rvRange`, `entropy2_pi_fin_succ`, `CondIndep`, `condEntropy2_prod_right_le`, `gluedPMF`, `exists_glued_rv` |
| `Papers/arxiv_2505_03903/PathEntropy.lean` | Section 3 | `uniformHomPMF`, `entropy2_uniform_altPath`, `exists_forest_pmf_entropy2`, `forest_entropy2_eq_mul_of_covers`, `homDensity_altPath_le_of_covers`, `homDensity_altPath_odd_le_of_covers` |
| `Papers/arxiv_2505_03903/Examples.lean` | Section 2, Section 3 | `h3FirstForest`, `h3FirstCoverHom`, `homDensity_altPath_three_le_h3FirstForest`, `homDensity_h3FirstForest_le`, `h3SecondForest`, `h3SecondCoverHom`, `exists_h3SecondForest_pmf_entropy2`, `homDensity_altPath_three_le_h3SecondForest`, `homDensity_h3SecondForest_le` |
| `Papers/arxiv_2505_03903/EvenPath.lean` | Section 1, Section 2 | `evenForest`, `evenForest_isAcyclic`, `evenForestCoverHom`, `homDensity_altPath_even_le_evenForest`, `homDensity_evenForest_le`, `homDensity_altPath_even_le`, `homCount_altPath_even_le` |
| `Papers/arxiv_2505_03903/Sequences.lean` | Section 4 | `seqXQ`, `seqYQ`, `seqZQ`, `seqQ_nonneg_int`, `seqX`, `seqY`, `seqZ`, `cVertex0`, `cVertex1`, `cEdge0`, `cEdge1`, `vertexCovered_even`, `vertexCovered_odd`, `edgeCovered_even`, `edgeCovered_odd` |
| `Papers/arxiv_2505_03903/OddConstruction.lean` | Section 4 (construction of $H_{2k+1}$, `\eqref{eq:PH}`) | `SeqForestVert`, `seqForest`, `seqForest_isAcyclic`, `oddForest`, `oddForest_isAcyclic`, `oddCoverMult`, `oddForestCoverHom`, `oddForestCoverHom_unique`, `oddForest_coversVertex`, `oddForest_coversEdge`, `oddForest_red_blue_ratio`, `homDensity_altPath_le_oddForest`, `h5FigureForest` |
| `Papers/arxiv_2505_03903/MainTheorem.lean` | Section 1, Section 4 (`\label{lem:key}`, `\eqref{eq:stripLeaves}`, `\eqref{eq:cut2Paths}`, `\eqref{eq:isolatedEdges}`, `\eqref{eq:HP}`) | `EdgeColoredGraph.walkRBCount_add_walkBBCount_add_blueDeg_le`, `oddForestPrime`, `oddForestDoublePrime`, `oddForestTriplePrime`, `oddPathBase`, `homDensity_oddForest_le_prime`, `homDensity_oddForestPrime_le_triplePrime`, `homDensity_oddForestTriplePrime_le_altPath`, `homDensity_oddForest_le_altPath`, `exists_odd_forest_key_bounds`, `homDensity_altPath_odd_le`, `homDensity_altPath_odd_le_div`, `homCount_altPath_odd_le` |
| `Papers/arxiv_2505_03903/Conclusion.lean` | Section 5 | `homDensity_altPath_three_add_homDensityFin_pathGraph_four_le`, `homDensityFin_top_fin_two_pow_three_le_pathGraph_four`, `homDensity_altPath_three_le_algebraic`, `oneBlueFourCycle`, `homDensity_oneBlueFourCycle_add_homDensityFin_cycleGraph_four_le`, `homDensityFin_pathGraph_four_rpow_le_cycleGraph_four`, `homDensity_oneBlueFourCycle_le`, `homDensity_fourCycle_one_blue_le` |
