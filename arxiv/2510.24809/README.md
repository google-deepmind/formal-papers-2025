# On the Hyperbolic Sombor Index and Its Counterpart (`arXiv:2510.24809v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Hyperbolic Sombor Index and Its Counterpart* (`arXiv:2510.24809v1`), proving all mathematical propositions, lemmas, and theorems in Sections 2 and 3 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for compiled discrepancies identified in `Arxiv.tex` (`arXiv:2510.24809v1`).

### Note

#### Proposition 3.4 (`\label{prop-G+uv>G-CDSO}`, `Arxiv.tex` lines 434–455)

- **Compiled statement and proof (`Arxiv.tex` lines 437–439, 450)**: Under the assumptions that $u, v \in V(G)$ are non-adjacent in a graph $G$ with $\delta(G) \ge 1$ satisfying $d_G(u) + 1 \le \min_{u' \in N_G(u)} d_G(u')$ and $d_G(v) + 1 \le \min_{v' \in N_G(v)} d_G(v')$, Proposition 3.4 prints the conclusion
  $$\mathcal{HSO}(G + uv) > \mathcal{HSO}(G),$$
  and line 450 repeats $\mathcal{HSO}(G) - \mathcal{HSO}(G + uv) < 0$, even though the preceding paragraph (lines 409–410) and the auxiliary weight $\phi(x,y) = (\max\{x,y\})^{-1}\sqrt{x^2 + y^2}$ in line 448 belong to ${}^c\mathcal{DSO}$.
- **Counterexample (`Papers.arxiv_2510_24809.prop_3_4_printed_counterexample`)**: Take $G = P_5$ (`pathGraph 5`), $u = 0$, and $v = 4$. All standing and local hypotheses of Proposition 3.4 hold: $P_5$ is finite, simple, connected, and has $\delta(P_5) = 1$, $0 \ne 4$, $0 \not\sim 4$, $d_{P_5}(0) + 1 = 2 \le d_{P_5}(1) = 2$, and $d_{P_5}(4) + 1 = 2 \le d_{P_5}(3) = 2$. However, $P_5 + 04 \cong C_5$, so
  $$\mathcal{HSO}(P_5 + 04) = 5\sqrt{2} < 2\sqrt{5} + 2\sqrt{2} = \mathcal{HSO}(P_5),$$
  refuting $\mathcal{HSO}(G + uv) > \mathcal{HSO}(G)$.
- **Adjusted formulation (`Papers.arxiv_2510_24809.prop_3_4_repaired`)**: Replacing $\mathcal{HSO}$ with the complementary diminished Sombor index ${}^c\mathcal{DSO}$ gives
  $${}^c\mathcal{DSO}(G) < {}^c\mathcal{DSO}(G + uv)$$
  under the same neighbor-degree hypotheses (indeed, the hypothesis $1 \le \delta(G)$ is not needed for ${}^c\mathcal{DSO}$ and is verified jointly in the non-vacuity witness `Papers.arxiv_2510_24809.prop_3_4_nonvacuity` on $P_5$, $u = 0$, $v = 4$).

### Minor Proof Typographical Notes

- **Proposition 2.4 proof (`Arxiv.tex` line 271)**: The second subcase states $3 \le s \le 8$; at $s = 8$, the linear coefficient $(2\sqrt{5} - 3\sqrt{2}) s - 2(\sqrt{5} - \sqrt{2})$ of $r$ in $F(r, s)$ is already strictly positive, so $r = 1$ minimizes $F(\cdot, 8)$ rather than $r = s$. Splitting at $3 \le s \le 7$ vs. $s \ge 8$ resolves both regimes (`hso_bidLinearPhi_pos`).
- **Lemma 2.2 proof (`Arxiv.tex` line 311)**: The expression $(i + j) / (j\sqrt{j^2 + j^2})$ is a misprint for $(i + j) / (j\sqrt{i^2 + j^2})$ matching line 307 (`lemma_2_2`).

## Source & Attribution

- **Title**: *On the Hyperbolic Sombor Index and Its Counterpart*
- **Author(s)**: Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, Amjad E. Hamza
- **Copyright**: Copyright © 2025 Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, Amjad E. Hamza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24809 (`arXiv:2510.24809v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Section coverage**: All formal mathematical claims in Sections 2 and 3 of `Arxiv.tex` are formalized inside `namespace Papers.arxiv_2510_24809`:
  - **Proposition 3.4 discrepancy**: The compiled source prints $\mathcal{HSO}(G + uv) > \mathcal{HSO}(G)$ where ${}^c\mathcal{DSO}$ was intended; [`prop_3_4_printed_counterexample`](Papers/arxiv_2510_24809/ComplementaryDiminishedSombor.lean) provides a counterexample to the literal printed claim on `pathGraph 5` (`u = 0`, `v = 4`), and [`prop_3_4_repaired`](Papers/arxiv_2510_24809/ComplementaryDiminishedSombor.lean) proves the sharp ${}^c\mathcal{DSO}(G) < {}^c\mathcal{DSO}(G + uv)$ bound (see `## Formalization Notes`).
  - **Concluding remarks (Section 4)**: Lines 497–498 contain no numbered theorems or formal conjectures—only informal discussion and open questions suggested by small-order numerical tests for connected graphs of cyclomatic number $\ell \ge 1$ and $\ell \ge 2$—and are outside formalizable theorem scope.
  - **Sharp hypothesis discipline**: Mathematically unused explicit hypotheses from printed statements are omitted on the corresponding formal lemmas (documented in docstrings): `2 ≤ |V|` in `prop_2_1_i`, `1 ≤ G.minDegree` in `prop_2_3` and `prop_3_4_repaired`, and nonnegativity/off-diagonal positivity of `w` in `lemma_2_1_ge`, `lemma_2_1_le`, and `theorem_2_1`. For the Section 3 observation (`L350–351`), `obs_3_1` states the general `IsComponentRegular` criterion, `obs_3_1_connected` states `IsRegular` for connected graphs, and `obs_3_1_disconnected_counterexample` exhibits $K_2 \sqcup K_3$.

## Module Map

| File | Contents | Key Declarations (`Papers.arxiv_2510_24809.*`) |
|:--- |:--- |:--- |
| [HyperbolicSombor.lean](Papers/arxiv_2510_24809/HyperbolicSombor.lean) | Section 2 ($\mathcal{HSO}$) | `prop_2_1_i`, `prop_2_1_ii`, `prop_2_1_iii`, `prop_2_1`, `hso_pathGraph_two`, `hso_pathGraph_two_ne_formula`, `hso_pathGraph_of_three_le`, `prop_2_2`, `prop_2_2_nonvacuity`, `prop_2_3`, `prop_2_3_nonvacuity`, `lemma_2_1_ge`, `lemma_2_1_le`, `prop_2_4`, `theorem_2_1`, `lemma_2_2`, `prop_2_5`, `tree_hyperbolicSombor_bounds`, `tree_hyperbolicSombor_bounds_witness` |
| [ComplementaryDiminishedSombor.lean](Papers/arxiv_2510_24809/ComplementaryDiminishedSombor.lean) | Section 3 (${}^c\mathcal{DSO}$) | `obs_3_1`, `obs_3_1_connected`, `obs_3_1_disconnected_counterexample`, `prop_3_1`, `cor_3_1`, `prop_3_2_i`, `prop_3_2_ii`, `prop_3_2`, `prop_3_3`, `prop_3_3_nonvacuity`, `prop_3_4_printed_counterexample`, `prop_3_4_repaired`, `prop_3_4_nonvacuity`, `prop_3_5`, `prop_3_6`, `prop_3_6_nonvacuity` |
| [../arxiv-2510.24809.lean](Papers/arxiv_2510_24809/) | Umbrella module | Re-exports both section modules |

## Supporting Mathematical Infrastructure

Paper-independent definitions and reusable graph-index infrastructure live in `PaperLib/Combinatorics/TopologicalIndex/`:

- `PaperLib/Combinatorics/TopologicalIndex/HyperbolicSombor.lean`: definitions and basic evaluations/comparisons of `hyperbolicSomborWeight`, `complementaryDiminishedSomborWeight`, `diminishedSomborWeight`, and the corresponding `SimpleGraph` indices.
- `PaperLib/Combinatorics/TopologicalIndex/BondIncidentDegree.lean`: single-edge insertion variation (`edgeDegreeSum_sup_edge_sub`), Ali et al. linear bond-incident-degree bounds (`bidLinearPhi`), and Deng et al.'s star upper bound (`edgeDegreeSum_le_star_of_deng_condition`).
