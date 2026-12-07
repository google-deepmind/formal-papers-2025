# Formalization of `arXiv:2512.00896v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Jiang Zhou and Changjiang Bu, *Spectral characterizations of local structures of graphs and hypergraphs*, `arXiv:2512.00896v1` (`Spectral_characterizations_of_local_structures_of_graphs_and_hypergraphs.tex`).

All four discrepancies below are statement-level edge cases verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with concrete counterexamples in `Papers/arxiv_2512_00896/Counterexamples.lean` and sharp amended theorems proved in `PaperLib` and `Papers/arxiv_2512_00896/`.

1. **Lemma 2.8 (`Spectral_characterizations_of_local_structures_of_graphs_and_hypergraphs.tex:196-198`, `arXiv:2512.00896v1`, citing Balla–Janzer–Sudakov 2024)**:
   - **Note**: The lemma states $\chi_v(G) = \vartheta'(\overline{G})$ for every graph $G$. When $G$ is nonempty and edgeless ($G = \bot$), $\chi_v(G) = 2$ (because vector colorings are constrained to $k \ge 2$ in the paper's definition at line 195), whereas $\vartheta'(\overline{G}) = \vartheta'(K_n) = 1$.
   - **Counterexample and formalization**: Formalized by `Papers.arxiv_2512_00896.lemma2_8_counterexample` on `⊥ : SimpleGraph (Fin 2)`. The sharp identity $\chi_v(G) = \max(2, \vartheta'(\overline{G}))$ (and $\chi_v(G) = \vartheta'(\overline{G})$ whenever $G \neq \perp$) is proved in `PaperLib.Combinatorics.AssociationScheme.VectorChromatic` (`SimpleGraph.vectorChromaticNumber_eq_max_schrijverTheta_compl` and `SimpleGraph.vectorChromaticNumber_eq_schrijverTheta_compl`). Note that $\vartheta'(\overline{G}) \le \chi_v(G)$ still holds for all finite graphs $G$, so the downstream application in Theorem 5.1 remains valid.

2. **Theorem 3.2 (`Spectral_characterizations_of_local_structures_of_graphs_and_hypergraphs.tex:251-256`, `arXiv:2512.00896v1`)**:
   - **Note**: The proof at line 260 invokes the monotonicity inequality $\mathrm{spex}_{\mathcal{H}}(\max_{i \in V(H)} |N(i)|, F) \ge \mathrm{spex}_{\mathcal{H}}(|N(u)|, F)$, which requires $\mathcal{H}$ to be closed under adding isolated vertices (up to isomorphism). Without that closure assumption on $\mathcal{H}$, a finite family $\mathcal{H}$ containing only the link hypergraphs $\{H(i) : i \in V(H)\}$ can satisfy all three strict inequalities while $K_1 \ast F$ fails to embed in $H$.
   - **Counterexample and formalization**: Formalized by `Papers.arxiv_2512_00896.theorem3_2_counterexample` on $H = K_4^{(3)} \sqcup \mathrm{Star}_2$ (`Fin 9`), $F = K_4$, and $\mathcal{H} = \{H(i) : i \in \mathrm{Fin}\,9\}$. The sharp statement under `IsClosedUnderIsolatedVertex r ℋ` is proved in `Papers.arxiv_2512_00896.thm_3_2_repaired` (and `thm_3_2_repaired_part1`–`3`), and Corollary 3.3 verifies this closure property for linear hypergraphs.

3. **Section 5 Display Inequality (403) (`Spectral_characterizations_of_local_structures_of_graphs_and_hypergraphs.tex:403`, `arXiv:2512.00896v1`)**:
   - **Note**: Line 403 asserts $\omega(G) \le \phi(G) \le 1 + \max_{u \in V(G)} \chi(G_u) \le \psi(G) \le \chi(G)$ for general graphs $G$. On any nonempty triangle-free graph (for example $K_2$), every neighborhood $G_u$ is edgeless with $\chi(G_u) = 1$, giving $1 + \max_u \chi(G_u) = 2$, whereas $\chi_v(G_u) = 2$ gives $\phi(G) = 3 > 2$.
   - **Counterexample and formalization**: Formalized by `Papers.arxiv_2512_00896.eq403_counterexample` on $K_2$. When $G$ contains a triangle (`¬ G.CliqueFree 3`), some vertex $u$ has an edge in $G_u$, so $\max_u \chi(G_u) \ge 2$ and all four inequalities hold, proved in `Papers.arxiv_2512_00896.eq_403_repaired`.

4. **Theorem 5.1 (`Spectral_characterizations_of_local_structures_of_graphs_and_hypergraphs.tex:419-424`, `arXiv:2512.00896v1`)**:
   - **Note**: The proof correctly derives $\mu_f(G) \le (\phi(G) - 2)\rho_2(H)$, i.e. $\phi(G) \ge 2 + \mu_f(G) / \rho_2(H)$, but line 422 (and line 447) writes the ceiling $\phi(G) \ge 2 + \lceil \mu_f(G) / \rho_2(H) \rceil$. Since $\phi(G)$ is real-valued rather than integral, the ceiling inequality fails in general.
   - **Counterexample and formalization**: Formalized by `Papers.arxiv_2512_00896.theorem5_1_counterexample` on the wheel graph $W_5$ with the Lovász umbrella $2$-distance representation, where $\phi(W_5) \le 13 / 4 < 4 \le 2 + \lceil \mu_f(W_5) / \rho_2(W_5) \rceil$. The sharp real bound $\phi(G) \ge 2 + \mu_f(G) / \rho_2(H)$ is proved in `Papers.arxiv_2512_00896.thm_5_1_repaired_phi`, and the ceiling bound $\psi(G) \ge 2 + \lceil \mu_f(G) / \rho_2(H) \rceil$ for the integer-valued local chromatic number $\psi(G)$ is proved in `Papers.arxiv_2512_00896.thm_5_1_repaired_psi`.

## Source & Attribution

- **Title**: *Spectral characterizations of local structures of graphs and hypergraphs*
- **Author(s)**: Jiang Zhou, Changjiang Bu
- **Copyright**: Copyright © 2025 Jiang Zhou, Changjiang Bu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00896 (`arXiv:2512.00896v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and examples of Jiang Zhou and Changjiang Bu, *Spectral characterizations of local structures of graphs and hypergraphs* (`arXiv:2512.00896v1`).

All definitions, background lemmas proved in `PaperLib`, Section 3 (Theorems 3.1, 3.2 (repaired), Corollary 3.3, Theorem 3.4, and Example 3.5), all of Section 4 (Theorem 4.1, Corollary 4.2, Theorem 4.3, Theorem 4.4), all of Section 5 (repaired Eq. (403) and amended Theorem 5.1), and all counterexamples and non-vacuity witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four statement discrepancies in `arXiv:2512.00896v1` (Lemma 2.8, Theorem 3.2, Section 5 Eq. (403), and Theorem 5.1) are documented in `## Formalization Notes`, refuted by explicit standard-Lean-axiom counterexamples in `Counterexamples.lean`, and proved in sharpened amended form. Minor typographic slips in the source TeX (such as `1/(k-1)!` for `1/(r-1)!` in the adjacency-tensor definition, `C_t(G)` for `C_r(G)`, `\alpha(H)` for `\beta(H)` in Theorem 3.1, `\beta_r(G)` for `\gamma_r(G)` in Theorem 4.1, `3c_3(G)` for `3|C_3(G)|`, and `i, k` for `j, k` in the proof of Theorem 5.1) are normalized directly to the intended definitions.

## Module Map

- `Papers/arxiv_2512_00896.lean`: top-level umbrella module exporting the formalization.
- `Papers/arxiv_2512_00896/HypergraphDefs.lean`: spectral radius ratio $\beta(H)$, link hypergraph $H(u)$, cone hypergraph $K_1 \ast F$, isolated-vertex addition and spectral invariance, and `spexFamily` / `spex` monotonicity.
- `Papers/arxiv_2512_00896/Defs.lean`: $r$-clique hypergraph $H_r$, $\rho_r(G)$, $r$-clique edge subgraph $\widetilde{G}$, $\gamma_r(G)$, local induced graph $G_u$, local chromatic number $\psi(G)$, local vector chromatic number $\phi(G)$, $2$-distance representations, and weighted $3$-clique tensors $\mathcal{A}_f(G)$ with $\mu_f(G)$.
- `Papers/arxiv_2512_00896/HypergraphLocal.lean`: Section 3 (`thm_3_1`, `thm_3_2_repaired_part1`–`3`, `thm_3_2_repaired`, `cor_3_3`, `thm_3_4`, `thm_3_4_part1`–`3`, and `example_3_5`).
- `Papers/arxiv_2512_00896/CliqueLocal.lean`: Lemma 2.5 (`lem_2_5`) and Section 4 (`thm_4_1`, `cor_4_2`, `thm_4_3_part1`–`3`, `thm_4_3`, and `thm_4_4`).
- `Papers/arxiv_2512_00896/LocalChromatic.lean`: Section 5 (`vectorChromaticNumber_le_of_hom`, repaired Eq. (403) chain `eq_403_repaired`, and amended Theorem 5.1 bounds `thm_5_1_repaired_phi` and `thm_5_1_repaired_psi`).
- `Papers/arxiv_2512_00896/Counterexamples.lean`: standard-Lean-axiom counterexamples (`lemma2_8_counterexample`, `theorem3_2_counterexample`, `eq403_counterexample`, `theorem5_1_counterexample`) and `standing_hypotheses_nonvacuity`.
- `## Formalization Notes`: statement discrepancies and adjusted formulations log.

## Key Declarations (`namespace Papers.arxiv_2512_00896`)

- `spectralRadiusRatio`, `linkHypergraph`, `coneHypergraph`, `IsClosedUnderIsolatedVertex`, `spexFamily`, `spex`: hypergraph and spectral Turán definitions.
- `cliqueHypergraph`, `cliqueSpectralRadius`, `cliqueEdgeSubgraph`, `cliqueSpectralRatio`, `localInducedGraph`, `localColorMax`, `localChromaticNumber`, `localVectorChromaticNumber`, `IsTwoDistanceRep`, `weightedThreeCliqueTensor`, `muF`: clique-hypergraph and local-chromatic definitions.
- `lem_2_5`: Cooper–Dutle $r$-clique count bound $|C_r(G)| \le (|V(G)| / r)\rho_r(G)$.
- `thm_3_1`, `thm_3_2_repaired`, `cor_3_3`, `thm_3_4`, `example_3_5`: Section 3 local hypergraph spectral theorems and matching example.
- `thm_4_1`, `cor_4_2`, `thm_4_3`, `thm_4_4`: Section 4 local $r$-clique spectral theorems, book subgraph containment $B_p \sqsubseteq G$, cone containment $K_1 \vee F \sqsubseteq G$, and clique-number spectral bound.
- `eq_403_repaired`, `thm_5_1_repaired_phi`, `thm_5_1_repaired_psi`: Section 5 repaired local chromatic chain and $2$-distance tensor lower bounds.
- `lemma2_8_counterexample`, `theorem3_2_counterexample`, `eq403_counterexample`, `theorem5_1_counterexample`, `standing_hypotheses_nonvacuity`: counterexamples and joint non-vacuity witness.

## Shared Library Dependencies

Built on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.LinearAlgebra.NonnegativeTensor.CollatzWielandt`: Yang–Yang tensor Collatz–Wielandt min-max theorem (Lemma 2.2) under standard Lean axioms.
- `PaperLib.Combinatorics.Hypergraph.LinearSpectral`: Cooper–Dutle degree bounds (Lemma 2.3), 2-uniform Mantel/Nosal bound, and `Hypergraph.gao_chang_hou_linear_spectral_radius` (Lemma 2.4), all proved under standard Lean axioms.
- `PaperLib.Combinatorics.Hypergraph.HypergraphLagrangian`: hypergraph Lagrangians and Lagrangian densities under standard Lean axioms.
- `PaperLib.Combinatorics.Hypergraph.MatchingLagrangian`: uniform matchings and `TauCeti.UniformHypergraph.jiang_peng_wu_matching_lagrangianDensity`, proved under standard Lean axioms.
- `PaperLib.Combinatorics.SpectralGraph.CliqueLagrangian`: generalized Motzkin–Straus $t$-clique Lagrangian maximization (Lemma 2.6) under standard Lean axioms.
- `PaperLib.Combinatorics.AssociationScheme.SchrijverGram`: Gram-matrix maximum-eigenvalue characterization of $\vartheta'(G)$ (Lemma 2.7) under standard Lean axioms.
- `PaperLib.Combinatorics.AssociationScheme.VectorChromatic`: $\chi_v(G)$ and repaired Balla–Janzer–Sudakov identity $\chi_v(G) = \max(2, \vartheta'(\overline{G}))$ (Lemma 2.8) under standard Lean axioms.
- `PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`: canonical book graph `SimpleGraph.bookGraph` and graph join `SimpleGraph.join`.
