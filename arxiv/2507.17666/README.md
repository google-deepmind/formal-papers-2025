# Formalization of `arXiv:2507.17666v1` — *A simple proof that the edge density of Fon-der-Flaass $(3,4)$-graph is $\geq\frac{7}{16}(1-o(1))$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Veronica Phan's elementary proof that the
edge density of every Fon-der-Flaass $(3,4)$-graph is at least $\frac{7}{16}(1 - o(1))$.

## Source & Attribution

- **Title**: *A simple proof that the edge density of Fon-der-Flaass $(3,4)$-graph is $\geq\frac{7}{16}(1-o(1))$*
- **Author / Creator**: Veronica Phan
- **Copyright**: Copyright © 2025 Veronica Phan (retained under the Creative Commons Attribution
  4.0 International license; no separate copyright line appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2507.17666](https://arxiv.org/abs/2507.17666)
  (`arXiv:2507.17666v1`, dated 2025-07-23; `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: As stated in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source work is offered as-is without warranties of any kind.
- **Modifications & Adaptation Notice**: These Lean 4 formalization files
  (`Papers/arxiv_2507_17666.lean`, `Papers/arxiv_2507_17666/*.lean`) and `README.md` are an
  AI-generated formalization adapted from the source preprint, translating its definitions, lemmas,
  and proofs into Lean 4 (replacing the paper's computer-algebra verification of the final
  three-variable polynomial inequality with an explicit sum-of-squares and barycentric certificate)
  and documenting two intermediate proof-step repairs in `## Formalization Notes`. No endorsement
  by, or affiliation with, the original author is implied.

## Formalization Notes

All main theorem and lemma statements in `main.tex`
(`arXiv:2507.17666v1`) hold as intended. Two intermediate proof steps in Section 3 (proof of Lemma
) do not hold as written under all standing hypotheses and are formally disproved
and repaired under standard Lean axioms:

1. **Zero-weight vertex-deletion swap (`main.tex:83`, `arXiv:2507.17666v1`)**:
   - *Compiled claim*: Line 83 states that when $w(a) = 0$, $\mathcal{L}_{BF}(G) =
     \mathcal{L}_{BF}(G_a)$, where $G_a = G - b$ deletes vertex $b$ and assigns $w(a) + w(b)$ to
     $a$.
   - *Counterexample & Lean disproof*: On the $3$-vertex simple graph on $\mathrm{Fin}\,3$ with sole
     edge $\{1, 2\}$, non-adjacent vertices $a = 0, b = 1$, and weights $w = (0, 1/2, 1/2)$, all
     standing hypotheses hold ($a \neq b$, $(a, b) \notin E(G)$, $w \ge 0$, $\sum_x w(x) = 1$,
     $w(a) = 0$), yet
     $\mathcal{L}_{BF}(G, w) = \frac{3}{32} \neq 0 = \mathcal{L}_{BF}(G_a, w_a)$. Formalized in
     `Papers.arxiv_2507_17666.erratum_reduce_zero_weight_left_false`
     ([`Errata.lean`](Papers/arxiv_2507_17666/Errata.lean)).
   - *Sharp repair & downstream proofs*: When $w(a) = 0$, deleting $a$ preserves the Lagrangian
     ($\mathcal{L}_{BF}(G, w) = \mathcal{L}_{BF}(G_b, w_b)$), while
     $\mathcal{L}_{BF}(G, w) = \mathcal{L}_{BF}(G_a, w_a)$ holds when $w(b) = 0$. Proved in
     `Papers.arxiv_2507_17666.bfLagrangian_eq_delete_right_of_zero` and
     `Papers.arxiv_2507_17666.bfLagrangian_eq_delete_left_of_zero`
     ([`CompleteReduction.lean`](Papers/arxiv_2507_17666/CompleteReduction.lean)), and used to prove Lemma 
     (`Papers.arxiv_2507_17666.bfLagrangian_le_delete_left_or_right`) and all downstream
     theorems.

2. **Quadratic-to-absolute-value step (`main.tex:89–90`, `arXiv:2507.17666v1`)**:
   - *Compiled claim*: The displayed derivation writes an equality ($=$) between
     $w(a)w(b)(w(a)+w(b))\left(\frac{1}{2}(S_a + S_b - (S_a - S_b)^2) - S_{a,b}\right)$ and
     $w(a)w(b)(w(a)+w(b))\left(\frac{1}{2}(S_a + S_b - |S_a - S_b|) - S_{a,b}\right)$.
   - *Counterexample & Lean disproof*: On the $3$-vertex simple graph on $\mathrm{Fin}\,3$ with sole
     edge $\{0, 2\}$, non-adjacent vertices $a = 0, b = 1$, and uniform weights
     $w = (1/3, 1/3, 1/3)$, all standing hypotheses hold ($0 < w(a), w(b)$), with $S_a = 1/3$,
     $S_b = 0$, $S_{a,b} = 0$, and the two expressions evaluate to $\frac{2}{243}$ and $0$
     respectively. Formalized in `Papers.arxiv_2507_17666.erratum_reduce_sq_eq_abs_false`
     ([`Errata.lean`](Papers/arxiv_2507_17666/Errata.lean)).
   - *Sharp repair & downstream proofs*: Since $|S_a - S_b| \le 1$ implies
     $(S_a - S_b)^2 \le |S_a - S_b|$, the inequality $\ge$ holds in place of $=$. Proved in
     `Papers.arxiv_2507_17666.bfLagrangian_reduce_sq_ge_abs` ([`Errata.lean`](Papers/arxiv_2507_17666/Errata.lean)) and
     used in `Papers.arxiv_2507_17666.bfLagrangian_le_delete_left_or_right`
     ([`CompleteReduction.lean`](Papers/arxiv_2507_17666/CompleteReduction.lean)) and all downstream theorems.

## Scope

- **Root umbrella**: [`Papers/arxiv_2507_17666.lean`](Papers/arxiv_2507_17666/)
  (`Papers.arxiv_2507_17666`).
- **Scope**: Formalizes every mathematical definition, construction, lemma, and theorem in
  `main.tex` under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external pillar axioms, and zero
  open-conjecture hypotheses: the `(3, 4)`-graph property of $F(\Gamma)$, both Lagrangians
  $\mathcal{L}_{CF}(\Gamma)$ and $\mathcal{L}_{BF}(G)$, all reduction steps, an unconditional
  algebraic proof of the three-variable cubic/quartic bound in Section 4, the
  $\frac{9}{16}(1 + o(1))$ upper bound on $CF(\Gamma)$, and the $\frac{7}{16}(1 - o(1))$ lower
  bound on $F(\Gamma)$. Following the paper's edge-partition convention in Section 2, "simple
  directed graph" in Construction 1, Lemma , and Theorem  is
  formalized as an oriented digraph (`Digraph.IsOriented`), whereas the cardinality and edge-density
  bounds for $CF(D)$ and $F(D)$ (`card_edges_complFdfHypergraph_le`,
  `complFdfHypergraph_edgeDensity_le`, `fdfHypergraph_edgeDensity_ge`, and their asymptotic forms)
  are proved for arbitrary finite digraphs `D : Digraph V` without requiring orientation.
- **Intermediate Proof-Step Repairs**: Two intermediate proof steps in Section 3 (`main.tex:83` and
  `main.tex:89–90`) are formally disproved and repaired in [`Errata.lean`](Papers/arxiv_2507_17666/Errata.lean) and
  [`CompleteReduction.lean`](Papers/arxiv_2507_17666/CompleteReduction.lean); see [Formalization Notes](#formalization-notes).

## Module Breakdown

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2507_17666/Defs.lean) | `(3, 4)`-graphs, `directedC4`, Fon-der-Flaass constructions $F(\Gamma)$ and $CF(\Gamma)$, $BF(G)$, $\mathcal{L}_{CF}(\Gamma)$, $\mathcal{L}_{BF}(G)$, complement duality, and the $(3, 4)$-graph theorem `isThreeFourGraph_fdfHypergraph`. |
| [`UndirectedReduction.lean`](Papers/arxiv_2507_17666/UndirectedReduction.lean) | Symmetric-difference characterization `mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff`, exact difference identity for $\mathcal{L}_{BF}(G(\Gamma)) - \mathcal{L}_{CF}(\Gamma)$, Cauchy–Schwarz proof of Lemma , and `Fin 3` equality/strictness witnesses. |
| [`VertexDeletionIdentity.lean`](Papers/arxiv_2507_17666/VertexDeletionIdentity.lean) | Weight merging, neighborhood weights $S_a, S_b, S_{a,b}$, and exact vertex-deletion Lagrangian identity. |
| [`CompleteReduction.lean`](Papers/arxiv_2507_17666/CompleteReduction.lean) | Zero-weight deletion identities, Lemma , isomorphism invariance, and inductive reduction to complete graphs. |
| [`CompleteLagrangian.lean`](Papers/arxiv_2507_17666/CompleteLagrangian.lean) | Power-sum formula for $\mathcal{L}_{BF}(K_n)$, explicit sum-of-squares certificate for the three-variable polynomial bound, complete-graph $\frac{3}{32}$ upper bound, and $K_2$ sharpness witness. |
| [`MainTheorem.lean`](Papers/arxiv_2507_17666/MainTheorem.lean) | Theorems , ,  (both quantitative and asymptotic forms), the $\frac{7}{16}(1 - o(1))$ edge-density theorem for $F(\Gamma)$, and a `Fin 4` non-vacuity witness. |
| [`Errata.lean`](Papers/arxiv_2507_17666/Errata.lean) | Counterexamples and sharp repairs for two Section 3 intermediate proof steps (`main.tex:83` and `main.tex:89–90`). |

## Source-to-Lean Correspondence

All paper-specific Lean declarations live inside `namespace Papers.arxiv_2507_17666`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1, $(3, 4)$-graph & Construction 1 ($F(\Gamma)$, lines 17–24) | `Defs` | `IsThreeFourGraph`, `directedC4`, `fdfHypergraph`, `isThreeFourGraph_fdfHypergraph` |
| Sec. 1, Construction  ($CF(\Gamma)$, lines 28–31) | `Defs` | `complFdfHypergraph`, `compl_fdfHypergraph_eq`, `card_edges_fdfHypergraph_add_complFdfHypergraph` |
| Sec. 1, **Theorem ** ($\mathrm{dens}(CF(\Gamma)) \le \frac{9}{16}(1 + o(1))$, lines 32–35, 42) | `MainTheorem` | `complFdfHypergraph_edgeDensity_le`, `exists_tendsto_zero_complFdfHypergraph_edgeDensity_le`, `eventually_complFdfHypergraph_edgeDensity_le` |
| Abstract & Sec. 1, **Fon-der-Flaass density** ($\mathrm{dens}(F(\Gamma)) \ge \frac{7}{16}(1 - o(1))$, lines 8–14, 25) | `MainTheorem` | `fdfHypergraph_edgeDensity_ge`, `exists_tendsto_zero_fdfHypergraph_edgeDensity_ge`, `isThreeFourGraph_and_eventually_edgeDensity_ge_fdfHypergraph`, `isThreeFourGraph_and_exists_tendsto_zero_fdfHypergraph_edgeDensity_ge`, `fdfHypergraph_fin4_nonvacuous_witness` |
| Sec. 1, $\mathcal{L}_{CF}(\Gamma)$ & **Theorem ** ($\mathcal{L}_{CF}(\Gamma) \le \frac{3}{32}$, lines 36–41) | `Defs`, `MainTheorem` | `cfLagrangian`, `cfLagrangian_le` |
| Sec. 2, Construction  ($BF(G)$, $\mathcal{L}_{BF}(G)$, lines 45–51) | `Defs` | `inducedEdgeCount`, `bfHypergraph`, `bfLagrangian`, `bfLagrangian_eq_double_sum` |
| Sec. 2, **Lemma ** ($\mathcal{L}_{CF}(\Gamma) \le \mathcal{L}_{BF}(G(\Gamma))$, lines 52–70) | `UndirectedReduction` | `mem_edges_bfHypergraph_sdiff_complFdfHypergraph_iff`, `bfLagrangian_sub_cfLagrangian_eq`, `cfLagrangian_le_bfLagrangian`, `cfLagrangian_le_bfLagrangian_fin3_witness` |
| Sec. 2, **Theorem ** ($\mathcal{L}_{BF}(G) \le \frac{3}{32}$, lines 72–75) | `MainTheorem` | `bfLagrangian_le` |
| Sec. 3, $G_a, G_b, S_a, S_b, S_{a,b}$ & **Lemma ** (lines 76–98) | `VertexDeletionIdentity`, `CompleteReduction`, `Errata` | `deleteVertex`, `mergeWeight`, `nbrWeight`, `commonNbrWeight`, `bfLagrangian_reduce_identity`, `bfLagrangian_le_delete_left_or_right`, `exists_top_fin_bfLagrangian_ge` |
| Sec. 4, Complete-graph formula, 3-variable bound, $\le \frac{3}{32}$ (lines 99–110) | `CompleteLagrangian` | `bfLagrangian_top_eq`, `three_var_lagrangian_le`, `bfLagrangian_top_fin_le`, `bfLagrangian_top_le`, `bfLagrangian_top_fin2_half_eq` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2507_17666'
```
