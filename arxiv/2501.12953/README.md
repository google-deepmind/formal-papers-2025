# Formalization of `arxiv-2501.12953`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zichao Dong, Jun Gao, and Hong Liu,
*Bipartite Turán problems via graph gluing* (`arXiv:2501.12953`).

## Formalization Notes

The notes below record the one small-graph boundary discrepancy observed while formalizing Zichao Dong,
Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing*
(`turan_merge_arxiv.tex`, `arXiv:2501.12953`).

### Discrepancy 1 — Single-Edge Boundary Case ($|E(H)| \le 1$, e.g. $H = K_2$) in Conjectures 1.1–1.2 and Theorem 1.5

1. **Source location**: `turan_merge_arxiv.tex`, Section 1:
   Conjecture 1.1 (lines 79–84), Conjecture 1.2 (lines 88–93), Theorem 1.4 (lines 114–116), and
   Theorem 1.5 (lines 120–125).
2. **Explanation**:
   - Let $H = K_2$ (`completeGraph (Fin 2)`), which is connected and bipartite with bipartition
     $(\{0\}, \{1\})$. Every graph containing at least one edge contains $K_2$, so
     $\mathrm{ex}(n, K_2) = 0$ for every $n \in \mathbb{N}$.
   - Gluing two copies of $K_2$ at the same vertex $u = v = 0$ yields the $2$-edge path
     $P_3 = K_2^0 \odot K_2^0$. Any matching on $n$ vertices is $P_3$-free and has
     $\lfloor n / 2 \rfloor$ edges, so $\mathrm{ex}(n, K_2^0 \odot K_2^0) \ge \lfloor n / 2 \rfloor$,
     which is not $\Theta(\mathrm{ex}(n, K_2)) = \Theta(0)$. (The proof of Theorem 1.5 on line 240
     remarks that the extremal number of every tree is linear in $n$, which holds for trees with
     at least $2$ edges / $3$ vertices but not for $K_1$ or $K_2$.)
   - Consequently, without excluding bipartite graphs with $|E(H)| \le 1$, Conjecture 1.1 and
     Conjecture 1.2 fail at $H_1 = H_2 = K_2$ (and Theorem 1.5 fails for $H = K_2$), whereas
     Conjecture 1.3 holds trivially when $|E(H)| \le 1$ (since
     $z(n, n, H) = \mathrm{ex}(n, n, H) = 0$ for $n \ge |V(H)|$) and remains open in general.
3. **Compiling Lean counterexample** (`Papers/arxiv_2501_12953/Defs.lean`):
   - `Papers.arxiv_2501_12953.extremalNumber_completeGraph_fin_two`:
     `extremalNumber n (completeGraph (Fin 2)) = 0` for all `n`.
   - `Papers.arxiv_2501_12953.div_two_le_extremalNumber_vertexGlue_completeGraph_fin_two`:
     `n / 2 ≤ extremalNumber n (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0)`.
   - `Papers.arxiv_2501_12953.not_isTheta_extremalNumber_vertexGlue_completeGraph_fin_two` and
     `Papers.arxiv_2501_12953.completeGraph_fin_two_vertexGlue_counterexample`:
     `completeGraph (Fin 2)` is connected and bipartite with `IsBipartiteWith {0} {1}`, yet
     `¬ ((fun n ↦ (extremalNumber n (vertexGlue K₂ K₂ 0 0) : ℝ)) =Θ[atTop] (fun n ↦ (extremalNumber n K₂ : ℝ)))`.
4. **Sharp amended statements** (`Defs.lean`, `GluingMain.lean`):
   - `Papers.arxiv_2501_12953.GluingExtremalConjecture` and
     `Papers.arxiv_2501_12953.GluingSelfExtremalConjecture` add `2 ≤ H.edgeSet.ncard`
     (equivalently, for connected `H`, `3 ≤ Fintype.card W`, excluding `K₁` and `K₂`).
   - `Papers.arxiv_2501_12953.gluing_conjectures_tfae` proves Theorem 1.4
     (`GluingExtremalConjecture`, `GluingSelfExtremalConjecture`, and
     `ErdosSimonovitsZarankiewiczConjecture` are all equivalent), with
     `ErdosSimonovitsZarankiewiczConjecture` kept for all finite bipartite graphs.
   - `Papers.arxiv_2501_12953.extremalNumber_vertexGlue_isTheta_of_same_part` proves Theorem 1.5
     for every connected finite bipartite graph `H` with `2 ≤ H.edgeSet.ncard` and `u, v` in the
     same part.

## Source & Attribution

- **Title**: *Bipartite Turán problems via graph gluing*
- **Author(s)**: Zichao Dong, Jun Gao, Hong Liu
- **Source**: https://arxiv.org/abs/2501.12953 (`arXiv:2501.12953v3`; source file
  `turan_merge_arxiv.tex`), published in *Bulletin of the London
  Mathematical Society* (2025), DOI: https://doi.org/10.1112/blms.70243
- **Copyright**: Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu (retained under CC BY 4.0)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of the CC BY 4.0 license).
- **Modifications / Adaptation Notice**: This directory and its `.lean` and `.md` files are an
  AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or
  publisher is implied.

## Scope

This formalization covers all compiled definitions, conjectures, propositions, lemmas, facts,
claims, constructions, and theorems in `turan_merge_arxiv.tex` under standard Lean axioms
(Sections 1–3, including the self-contained proofs of the cited Jiang–Seiver regularization lemma,
Erdős–Simonovits `4`-cycle supersaturation, Gao–Janzer–Liu–Xu `P_t □ K_2` embedding lemma, and
Janzer's asymmetric good even-cycle lemmas), with a boundary guard `2 ≤ H.edgeSet.ncard` on the
gluing conjectures and same-part self-gluing theorem documented in `## Formalization Notes`. The
Section 1 open gluing conjectures are defined as `Prop` predicates (not assumed by any theorem)
and proved equivalent via `Papers.arxiv_2501_12953.gluing_conjectures_tfae`, while the
Erdős–Simonovits degeneracy conjecture is refuted unconditionally.

## Architecture & Module Map

- **Root umbrella**: `Papers/arxiv-2501.12953.lean` (`Papers.arxiv_2501_12953`)
- **`Defs.lean`**: vertex gluing `Papers.arxiv_2501_12953.vertexGlue`, bipartite extremal number
  `Papers.arxiv_2501_12953.bipartiteExtremalNumber`, asymmetric Zarankiewicz number
  `Papers.arxiv_2501_12953.zarankiewiczGraph`,
  `Papers.arxiv_2501_12953.zarankiewiczGraph_le_bipartiteExtremalNumber_vertexGlue`, critical
  `r`-degeneracy `Papers.arxiv_2501_12953.IsCriticalDegenerate` and
  `Papers.arxiv_2501_12953.not_isSubgraphDegenerate_vertexGlue_of_isCriticalDegenerate`, Section 1
  conjecture predicates, and the `K₂` boundary witness
  `Papers.arxiv_2501_12953.completeGraph_fin_two_vertexGlue_counterexample`.
- **`BasicLemmas.lean`**: Fact 2.2 (`Papers.arxiv_2501_12953.exists_balanced_bipartite_subgraph`),
  Proposition 2.3 (`Papers.arxiv_2501_12953.chernoff_two_sided_bernoulli`), Fact 2.4
  (`Papers.arxiv_2501_12953.exists_subgraph_card_edgeFinset_ge_half_and_minDegree`), Lemma 2.5
  (`Papers.arxiv_2501_12953.exists_isEpsGoodPartition`), forest vs. cyclic extremal bounds,
  Lemma 3.3 `4`-cycle supersaturation (`Papers.arxiv_2501_12953.card_fourCycleTuples_ge`,
  `Papers.arxiv_2501_12953.card_fourCycleTuples_ge_of_avgDegree`), and Lemma 3.4 `P_t □ K_2`
  embedding (`Papers.arxiv_2501_12953.exists_copy_pathProdK2`).
- **`CriticalConstruction.lean`**: `3r + 2`-vertex bipartite critical `r`-degenerate family
  `Papers.arxiv_2501_12953.criticalDegenerateGraph` (`r ≥ 2`, Figure 1 at `r = 2`).
- **`GluingKey.lean`**: acyclicity of vertex gluing
  (`Papers.arxiv_2501_12953.vertexGlue_isAcyclic`), shared bipartite/extremal helpers, and
  Lemma 2.1 / Claim 2.6 (`Papers.arxiv_2501_12953.exists_copy_vertexGlue_of_dense_bipartite`).
- **`GluingMain.lean`**: Theorem 1.5
  (`Papers.arxiv_2501_12953.extremalNumber_vertexGlue_isTheta_of_same_part`), Theorem 1.4
  (`Papers.arxiv_2501_12953.gluing_conjectures_tfae` and pairwise equivalences), and the Section 1
  disproof of Conjectures 1.6 and 1.7
  (`Papers.arxiv_2501_12953.not_erdosSimonovitsDegeneracyConjecture`,
  `Papers.arxiv_2501_12953.not_erdosSimonovitsDegeneracyConjecture_two`).
- **`PrismGraphs.lean`**: prism graphs `Papers.arxiv_2501_12953.prismGraph`, edge-glued double
  prisms `Papers.arxiv_2501_12953.doublePrismGraph` (`C^{\Join}_{2\ell}`, `54` vertices at
  `ℓ = 7`), deleted double prisms `Papers.arxiv_2501_12953.doublePrismMinusGraph`
  (`C^{\Join-}_{2\ell}`, Figure 2), exact vertex degrees, `2`-degeneracy ordering, pairwise
  non-isomorphism, and the `P_{4\ell} □ K_2` embedding bridge
  (`Papers.arxiv_2501_12953.doublePrismGraph_isContained_of_copy_pathProdK2`).
- **`HomCycles.lean`**: homomorphic even-cycle counts
  `Papers.arxiv_2501_12953.homEvenCycleCount`, Lemma 3.7 spectral moment inequality
  (`Papers.arxiv_2501_12953.homEvenCycleCount_pred_le`), Lemma 3.6 asymmetric degenerate cycle
  bound (`Papers.arxiv_2501_12953.card_bad_homEvenCycle_le`), and Lemma 3.5 relation-avoiding
  even cycles (`Papers.arxiv_2501_12953.exists_good_homEvenCycle_of_isBetaNice`).
- **`AlmostRegularThreeHalves.lean`**: Lemma 3.2 Jiang–Seiver `10³`-almost-regularization at
  exponent `3 / 2` (`Papers.arxiv_2501_12953.exists_almostRegular_subgraph_three_halves`).
- **`DoublePrismExtremal.lean`**: Theorem 3.1
  (`Papers.arxiv_2501_12953.isBigO_extremalNumber_doublePrismGraph`,
  `Papers.arxiv_2501_12953.isBigO_extremalNumber_doublePrismMinusGraph`) and Theorem 1.8
  (`Papers.arxiv_2501_12953.doublePrismMinusGraph_main_three`,
  `Papers.arxiv_2501_12953.exists_infinitely_many_critical_two_degenerate`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_12953'
```
