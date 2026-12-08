# Concerning FAT Colorings of Graphs (`arXiv:2512.11153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saeed Shaebani**, *"Concerning FAT Colorings of Graphs"* (`arXiv:2512.11153v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers in namespace `Papers.arxiv_2512_11153`, with zero `sorry`s, zero external `megatheorem` axioms, zero open-conjecture hypotheses, and zero omitted sections.

## Source & Attribution

- **Title**: *Concerning FAT Colorings of Graphs*
- **Author**: Saeed Shaebani (School of Mathematics and Computer Science, Damghan University, Damghan, Iran)
- **Copyright**: Copyright © 2025 Saeed Shaebani, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2512.11153 — exact formalized version: `arXiv:2512.11153v1` (posted 2025-12-11, `math.CO`; MSC 2020: Primary `05C15`, Secondary `05C07`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv_2512_11153.lean` and `Papers/arxiv_2512_11153/*.lean`) and companion documentation (`Papers/arxiv_2512_11153/README.md`) are an AI-generated formalization adapted from `arXiv:2512.11153v1` by translating and formalizing its definitions, remarks, graph constructions, theorems, and proofs in Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Overview & Scope

Let $G$ be a finite nonempty simple graph and $c : V(G) \to C$ be a surjective vertex coloring into a $k$-element color set $C$ with nonempty color classes $V_1, \dots, V_k$. Introduced by Beers and Mulas (`arXiv:2510.18494v2`), $c$ is a **Fair and Tolerant (FAT) $k$-coloring** of $G$ with real parameters $\alpha, \beta \in [0, 1]$ if for every vertex $v \in V(G)$ and every color class $V_i$:

$$|V_i \cap N_G(v)| = \begin{cases} \alpha \deg_G(v) & \text{if } v \notin V_i, \\ \beta \deg_G(v) & \text{if } v \in V_i. \end{cases}$$

Whenever $G$ has a vertex of positive degree or at least one edge, summing over $i = 1, \dots, k$ forces $\beta + (k - 1)\alpha = 1$, hence $\alpha \le \frac{1}{k - 1}$ for $k > 1$, with equality $\alpha = \frac{1}{k - 1}, \beta = 0$ attained on the complete graph $K_k$. Beers and Mulas asked (Question 1, formalized as `Papers.arxiv_2512_11153.question1_affirmative`) whether every pair $(\alpha, \beta)$ with $\alpha \in [0, \frac{1}{k - 1})$, $\beta \in [0, 1]$, and $\beta + (k - 1)\alpha = 1$ is realized by some graph.

Shaebani observes in Remark 1 that the edgeless graph $\overline{K}_k$ realizes all real $\alpha, \beta \in [0, 1]$, whereas in Remark 2 (formalized as `Papers.arxiv_2512_11153.mem_range_ratCast_of_minDegree_pos`) any graph with positive minimum degree $\delta(G) > 0$ admitting a FAT $k$-coloring ($k > 1$) necessarily has rational parameters $\alpha, \beta \in \mathbb{Q}$. This refines the problem to Question 2 (formalized as `Papers.arxiv_2512_11153.exists_minDegree_pos_isFairTolerantColorableWith`): for fixed $k > 1$ and rational $\alpha \in [0, \frac{1}{k - 1}) \cap \mathbb{Q}$, $\beta \in [0, 1] \cap \mathbb{Q}$ satisfying $\beta + (k - 1)\alpha = 1$, does there exist a finite graph $G$ with $\delta(G) > 0$ admitting a FAT $k$-coloring with parameters $\alpha$ and $\beta$?

Theorem 2.1 (formalized as `Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith`) settles Question 2 in the affirmative in a strong form: for every such $(k, \alpha, \beta)$, there exists an infinite sequence $\{G_n\}_{n=1}^{\infty}$ of finite nonempty regular graphs of positive degree, pairwise non-homomorphically equivalent (distinguished by their clique numbers $\omega(G_n)$), each admitting a FAT $k$-coloring with parameters $\alpha$ and $\beta$ — built from disjoint unions of complete graphs `SimpleGraph.uniformDisjointCliques` when $\alpha = 0$ and from the Cartesian product graphs `Papers.arxiv_2512_11153.shaebaniGraph` (`SimpleGraph.completeEquipartiteGraph k a □ ⊤`) when $\alpha > 0$.

**Formalization scope**: All compiled content of `arXiv:2512.11153v1` (Sections 1 and 2, lines 1–480 of `Fat_Alpha_Less_Than.tex`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). A minor index-boundary note in the $\alpha = 0$ case of the proof of Theorem 2.1 (where $G_1 \cong \overline{K}_k$ has degree $0$, resolved by indexing clique orders from $2$ upward while leaving the statement of Theorem 2.1 unchanged) is recorded in `## Formalization Notes` below.

### Canonical Upstream Carriers

- `Papers.arxiv_2512_11153.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring`: `SimpleGraph.neighborInterCard`, `SimpleGraph.IsFairTolerantColoringWith`, `SimpleGraph.IsFairTolerantColoring`, `SimpleGraph.IsFairTolerantColorable`, `SimpleGraph.fatChromaticNumber`.
- `PaperLib.Combinatorics.SimpleGraph.HomomorphicEquivalence`: `SimpleGraph.HomEquiv`, `SimpleGraph.cliqueNum_boxProd`, `SimpleGraph.cliqueNum_uniformDisjointCliques`.
- `PaperLib.Combinatorics.SimpleGraph.DisjointCliques`: `SimpleGraph.uniformDisjointCliques`.
- `Mathlib`: `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.boxProd`.

## Formalization Notes

In the $\alpha = 0$ case of the proof of Theorem 2.1 (`Fat_Alpha_Less_Than.tex:318-328` in `arXiv:2512.11153v1`), the sequence $\{G_n\}_{n=1}^{\infty}$ is indexed from $n = 1$ with $G_n$ defined as the vertex-disjoint union of $k$ complete graphs of order $n$. At the boundary index $n = 1$ (for $k > 1$), the graph `uniformDisjointCliques k 1` ($k K_1 \cong \overline{K}_k$ on `Fin k × Fin 1`) is finite, nonempty, and admits a FAT $k$-coloring with parameters $(0, 1)$ (`Papers.arxiv_2512_11153.isFairTolerantColoringWith_uniformDisjointCliques`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_uniformDisjointCliques`), yet is $0$-regular (edgeless) rather than of positive degree (`Papers.arxiv_2512_11153.not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one` and concrete $k = 2$ witness `Papers.arxiv_2512_11153.counterexample_alpha_zero_n_one`). Indexing clique orders from $n + 2 \ge 2$ (`uniformDisjointCliques k (n + 2)` for `n : ℕ`) yields positive-degree $(n + 1)$-regular graphs (`Papers.arxiv_2512_11153.exists_pos_isRegularOfDegree_uniformDisjointCliques`) with pairwise distinct clique numbers (`Papers.arxiv_2512_11153.cliqueNum_uniformDisjointCliques`, `Papers.arxiv_2512_11153.pairwise_not_homEquiv_uniformDisjointCliques`), so Theorem 2.1 (`Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith`) holds as stated.

## Module Breakdown & Source Correspondence

| Module | Source Coverage (`Fat_Alpha_Less_Than.tex`) | Key Lean Declarations (`Papers.arxiv_2512_11153`) |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_11153/FatColoring.lean`](Papers/arxiv_2512_11153/FatColoring.lean) | Section 1 (lines 151–196) & Section 2 intro, Question 1, and Remarks 1–2 (lines 202–274) | `Papers.arxiv_2512_11153.IsFairTolerantColorableWith`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_iff_exists_color_set`, `Papers.arxiv_2512_11153.isFairTolerantColoringWith_iff_degree`, `Papers.arxiv_2512_11153.beta_add_mul_alpha_eq_one_of_pos_degree`, `Papers.arxiv_2512_11153.beta_add_mul_alpha_eq_one_of_edgeSet_nonempty`, `Papers.arxiv_2512_11153.alpha_le_one_div_of_edgeSet_nonempty`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_one`, `Papers.arxiv_2512_11153.isGreatest_isFairTolerantColorable_fatChromaticNumber`, `Papers.arxiv_2512_11153.isFairTolerantColoringWith_top_id`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_top`, `Papers.arxiv_2512_11153.fatChromaticNumber_top`, `Papers.arxiv_2512_11153.isFairTolerantColoringWith_bot_id`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_bot`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_compl_top`, `Papers.arxiv_2512_11153.question1_affirmative`, `Papers.arxiv_2512_11153.exists_eq_div_degree_of_minDegree_pos`, `Papers.arxiv_2512_11153.mem_range_ratCast_of_minDegree_pos`, `Papers.arxiv_2512_11153.remark2_witness_nondegenerate` |
| [`Papers/arxiv_2512_11153/Constructions.lean`](Papers/arxiv_2512_11153/Constructions.lean) | Section 2 homomorphic equivalence (lines 292–301) & regular graph constructions (lines 318–411) | `Papers.arxiv_2512_11153.HomEquiv`, `Papers.arxiv_2512_11153.HomEquiv.cliqueNum_eq`, `Papers.arxiv_2512_11153.not_homEquiv_of_cliqueNum_ne`, `Papers.arxiv_2512_11153.HomEquiv.chromaticNumber_eq`, `Papers.arxiv_2512_11153.uniformDisjointCliques`, `Papers.arxiv_2512_11153.uniformDisjointCliquesIsoComplCompleteEquipartite`, `Papers.arxiv_2512_11153.isRegularOfDegree_uniformDisjointCliques`, `Papers.arxiv_2512_11153.exists_pos_isRegularOfDegree_uniformDisjointCliques`, `Papers.arxiv_2512_11153.not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one`, `Papers.arxiv_2512_11153.cliqueNum_uniformDisjointCliques`, `Papers.arxiv_2512_11153.shaebaniGraph`, `Papers.arxiv_2512_11153.shaebaniGraphSliceIso`, `Papers.arxiv_2512_11153.shaebaniGraphFiberIso`, `Papers.arxiv_2512_11153.isRegularOfDegree_shaebaniGraph`, `Papers.arxiv_2512_11153.cliqueNum_shaebaniGraph`, `Papers.arxiv_2512_11153.cliqueNum_shaebaniGraph_of_lt` |
| [`Papers/arxiv_2512_11153/MainResult.lean`](Papers/arxiv_2512_11153/MainResult.lean) | Section 2 Question 2 (lines 282–288) & Theorem 2.1 (lines 307–412) | `Papers.arxiv_2512_11153.isFairTolerantColoringWith_uniformDisjointCliques`, `Papers.arxiv_2512_11153.isFairTolerantColorableWith_uniformDisjointCliques`, `Papers.arxiv_2512_11153.pairwise_not_homEquiv_uniformDisjointCliques`, `Papers.arxiv_2512_11153.counterexample_alpha_zero_n_one`, `Papers.arxiv_2512_11153.isRegularOfDegree_shaebaniGraph_of_le`, `Papers.arxiv_2512_11153.isFairTolerantColoringWith_shaebaniGraph`, `Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith`, `Papers.arxiv_2512_11153.exists_minDegree_pos_isFairTolerantColorableWith`, `Papers.arxiv_2512_11153.isFairTolerantColoringWith_shaebaniGraph_three_five_six`, `Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith_three_one_third`, `Papers.arxiv_2512_11153.exists_minDegree_pos_isFairTolerantColorableWith_three_one_third` |
| [`Papers/arxiv_2512_11153.lean`](Papers/arxiv_2512_11153/) | Paper umbrella re-export | Re-exports `Papers.arxiv_2512_11153.FatColoring`, `Papers.arxiv_2512_11153.Constructions`, and `Papers.arxiv_2512_11153.MainResult` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
