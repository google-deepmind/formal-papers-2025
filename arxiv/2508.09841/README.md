# Formalization of *The Brown-Erdős-Sós conjecture in dense triple systems* (`arXiv:2508.09841`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `BES_dense.tex` (`arXiv:2508.09841`, Giovanne Santos and Mykhaylo Tyomkyn, *"The Brown-Erdős-Sós conjecture in dense triple systems"*).

### 1. Missing Positivity Hypothesis in Lemma 2.4 (`lemma:avg_degree`, `BES_dense.tex:260–269`)

### Statement in the preprint

Lemma 2.4 (`BES_dense.tex:260–269`) states that for any linear `3`-graph `H` on `n` vertices with `d^{lin}(H) ≥ δ`, the bow-tie graph `B_H` satisfies

`d^{avg}(B_H) ≥ 16 - 8n / (δ(n - 1) - 1)`,

and in particular, for any `ε > 0` and sufficiently large `n ≥ n_3(ε)`, if `d^{lin}(H) ≥ 4/5 + ε`, then `d^{avg}(B_H) ≥ 6 + ε`.

### Discrepancy and counterexample

Without assuming `1 < δ(n - 1)` (the positivity of the denominator `δ(n - 1) - 1`), the first inequality does not hold in general: when `δ(n - 1) < 1`, the term `-8n / (δ(n - 1) - 1)` becomes positive and the right-hand side exceeds `16`, whereas `d^{avg}(B_H) ≤ 8` always holds by Lemma 2.3(i).

Concretely, on `V = Fin 5` with `H = {{0, 1, 2}, {0, 3, 4}}` and `δ = 1 / 5 ∈ (0, 1]`:
- `H` is linear with `d^{lin}(H) = 3 * 2 / 10 = 3 / 5 ≥ 1 / 5 = δ`;
- `B_H` has `1` vertex (the single bow-tie `{{0, 1, 2}, {0, 3, 4}}`) and `0` edges, so `B_H` is genuinely nonempty with `d^{avg}(B_H) = 0`;
- the denominator is `δ(5 - 1) - 1 = -1 / 5 ≠ 0`, and the right-hand side evaluates to `16 - 40 / (-1 / 5) = 216 > 0 = d^{avg}(B_H)`.

This counterexample is formalized under standard Lean axioms as
`Papers.arxiv_2508_09841.lemma_avg_degree_counterexample` in
`Papers/arxiv_2508_09841/Preliminaries.lean`.

### Adjusted formulation and downstream impact

Adding the sharp hypothesis `0 < δ` and `1 < δ(n - 1)` makes the denominator positive and validates the paper's proof (handling `2(δ(n - 1) - 1) ≤ n` trivially via `d^{avg}(B_H) ≥ 0`, and guaranteeing `|B_H| > 0` and `2 κ_cherry(U_H) - 3 e(H) n ≥ 0` when `n < 2(δ(n - 1) - 1)`).

- Amended inequality: `Papers.arxiv_2508_09841.bowTieGraph_averageDegree_ge`
  (`Papers/arxiv_2508_09841/Preliminaries.lean`).
- The second assertion of Lemma 2.4 (`Papers.arxiv_2508_09841.exists_bowTieGraph_averageDegree_ge_six_add`)
  and Theorem 1.2 (`Papers.arxiv_2508_09841.brown_erdos_sos_dense`) require `n` sufficiently
  large relative to `ε > 0`, where `1 < (4/5 + ε)(n - 1)` holds automatically, so both hold
  verbatim without modification.

## Source & Attribution

- **Title**: *The Brown-Erdős-Sós conjecture in dense triple systems*
- **Author(s)**: Giovanne Santos, Mykhaylo Tyomkyn
- **Copyright**: Copyright © 2025 Giovanne Santos, Mykhaylo Tyomkyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09841 (`arXiv:2508.09841v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the complete mathematical content of Giovanne Santos and Mykhaylo Tyomkyn, *"The Brown-Erdős-Sós conjecture in dense triple systems"* (`arXiv:2508.09841`, source `BES_dense.tex`), strictly inside `namespace Papers.arxiv_2508_09841` on top of the canonical carriers `TauCeti.UniformHypergraph` (`IsLinear`, `primalGraph`, `BrownErdosSosConjecture`) and `SimpleGraph` (`triangleCount`, `averageDegree`, `ConnectedComponent`).

- **Axioms**: All declarations (including self-contained proofs of the cited Shapira–Tyomkyn [ST21] bow-tie graph properties in Lemma 2.3 and Propositions 2.6–2.7) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external megatheorems and no conjecture axioms.
- **Formalization notes**: The first inequality in Lemma 2.4 (`lemma:avg_degree`, `BES_dense.tex:260-269`) omits the positivity hypothesis `1 < δ(n - 1)` needed to avoid division by a negative or zero denominator; we formalize a concrete `Fin 5` counterexample (`lemma_avg_degree_counterexample`), the sharp amended inequality (`bowTieGraph_averageDegree_ge`), and the verbatim second assertion (`exists_bowTieGraph_averageDegree_ge_six_add`) used in Theorem 1.2. See `## Formalization Notes`.
- **Concluding remarks**: Section 4 (`BES_dense.tex:416-430`) consists of informal discussion and mentions without proof that applying the paper's method to `k = 4` yields a threshold of `4/7`; no numbered claim or proof is given there, so it is outside the formalized theorem set.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2508_09841` | Root export module importing all submodules. |
| `Papers.arxiv_2508_09841.Defs` | `linearDensity`, `HasConfig`, `BESCLinearConjecture` (Conjecture 1.1) and equivalence with `TauCeti.UniformHypergraph.BrownErdosSosConjecture`, `cherryCount`, `card_primalGraph_edgeFinset`, `BowTieVertex`, `bowTieGraph`, `IsDenseComponent` (reusing `SimpleGraph.triangleCount` and `TauCeti.UniformHypergraph.primalGraph`). |
| `Papers.arxiv_2508_09841.Preliminaries` | Lemmas 2.1, 2.2, 2.3 (parts (i) and (ii)), 2.5, and Lemma 2.4 (counterexample, adjusted formulation, and threshold bound `d^{avg}(B_H) ≥ 6 + ε`). |
| `Papers.arxiv_2508_09841.Components` | Connected bow-tie traversal, Proposition 2.6 (`hasConfig_of_large_component`), degree-`1` pruning (`exists_dense_connected_minDegree_ge_two`), defect and core-anchored petal bounds, and Proposition 2.7 (`hasConfig_of_many_dense_components`) via the Erdős–Rado sunflower lemma. |
| `Papers.arxiv_2508_09841.MainTheorem` | Component average-degree decomposition (`eq:up_avg`, `bowTieGraph_averageDegree_le_six_add_dense`), Theorem 1.2 (`brown_erdos_sos_dense`, `brown_erdos_sos_dense_fin`), and joint non-vacuity witness on the Fano plane (`nonvacuity_fanoLinearHypergraph`). |

## Paper-to-Lean Correspondence

| Source Reference (`BES_dense.tex`) | Lean Declaration (`Papers.arxiv_2508_09841.*`) |
| --- | --- |
| Section 1 (`BES_dense.tex:153-155`): linear density `d^{lin}(H)` | `linearDensity`, `linearDensity_nonneg`, `linearDensity_le_one` |
| Section 1 (`BES_dense.tex:143-144`): `(k + 3, k)`-configuration | `HasConfig`, `hasConfig_iff_exists_induce`, `hasConfig_mapEquiv` |
| Conjecture 1.1 (`conj:besclinear`, `BES_dense.tex:157-162`) | `BESCLinearConjecture`, `bescLinearConjecture_iff_brownErdosSosConjecture` |
| Theorem 1.2 (`thm:main`, `BES_dense.tex:171-177`) | `brown_erdos_sos_dense`, `brown_erdos_sos_dense_fin` |
| Section 2 (`BES_dense.tex:187-189`): `κ_△(G)` and `κ_cherry(G)` | `SimpleGraph.triangleCount` (upstream), `cherryCount` |
| Lemma 2.1 (`lemma:triangles`, `BES_dense.tex:192-199`) | `three_mul_triangleCount_ge`, `two_mul_cherryCount_le_three_mul_triangleCount_add` |
| Section 2 (`BES_dense.tex:220-232`): `U_H` and `B_H` | `TauCeti.UniformHypergraph.primalGraph` (upstream), `card_primalGraph_edgeFinset`, `BowTieVertex`, `bowTieGraph` |
| Lemma 2.2 (`obs:upper_vtx_b`, `BES_dense.tex:237-239`) | `four_mul_card_bowTieVertex_le_cherryCount` |
| Lemma 2.3 (`lemma:eB`, `BES_dense.tex:250-255`) | `bowTieGraph_degree_le_eight`, `bowTieGraph_maxDegree_le_eight`, `card_bowTieGraph_edges_add_three_mul`, `card_bowTieGraph_edges_eq_real` |
| Lemma 2.4 (`lemma:avg_degree`, `BES_dense.tex:260-269`) | `lemma_avg_degree_counterexample`, `bowTieGraph_averageDegree_ge`, `exists_bowTieGraph_averageDegree_ge_six_add` |
| Lemma 2.5 (`lemma:bowties`, `BES_dense.tex:318-328`) | `card_bowTieVertex_eq_sum_choose`, `card_bowTieVertex_ge_of_linearDensity`, `exists_card_bowTieVertex_ge` |
| Proposition 2.6 (`lemma:large_config`, `BES_dense.tex:343-349`) | `hasConfig_of_large_component` |
| Section 2 (`BES_dense.tex:350`): dense component | `IsDenseComponent`, `isDenseComponent_iff_three_mul_card_le` |
| Proposition 2.7 (`lemma:dense_config`, `BES_dense.tex:353-361`) | `hasConfig_of_many_dense_components` |
| Section 3 (`eq:up_avg`, `BES_dense.tex:380-390`) | `bowTieGraph_averageDegree_le_six_add_dense` |
| Joint non-vacuity witness | `nonvacuity_fanoLinearHypergraph` |
