# Hypercube Minor-Universality (`arXiv:2501.13730`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hypercube minor-universality*
- **Author(s)**: Itai Benjamini, Or Kalifa, and Elad Tzalik
- **Source**: https://arxiv.org/abs/2501.13730
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> Itai Benjamini, Or Kalifa, and Elad Tzalik, *Hypercube minor-universality* (`arXiv:2501.13730v3`,
> `main.tex`).

## Upstream `PaperLib` Dependencies

- `PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor` (`SimpleGraph.IsMinorModel`,
  `SimpleGraph.IsMinor`)
- `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`SimpleGraph.hypercubeGraph`,
  `SimpleGraph.uniformHammingGraph`)
- `PaperLib.Combinatorics.SimpleGraph.HammingBurning` (`hypercubeGraphTwoIsoCycleGraphFour`)
- `PaperLib.Combinatorics.SpectralGraph.BoxProduct` (`SimpleGraph.piBoxProd`)
- `PaperLib.Combinatorics.EdgeColoring.Vizing` (Vizing's theorem)
- `PaperLib.Combinatorics.Digraph.Isoperimetry` (`SimpleGraph.edgeIsoperimetric`)
- `PaperLib.Combinatorics.SpectralGraph.{SpectralExpander,SpectralCutBounds,ExpanderFamily}`
  (constant-degree spectral expanders and Cheeger's inequality)

## Module Overview

- `Papers/arxiv-2501.13730.lean`: umbrella export for the entire paper.
- `Papers/arxiv-2501.13730/CombinatorialEmbedding.lean`: `IsMinorUniversal`, box-product minor
  monotonicity, combinatorial embeddings, `lemma: minor => comb emb`, the $K_3$ vs. $K_{1,3}$
  counterexample, simple subdivisions, and `lemma: comb emb of simple subdivision => minor`.
- `Papers/arxiv-2501.13730/BoxPermutation.lean`: $i$-permutations, one-dimensional permutations,
  well-dispersed matrices, alternating-chain lemmas, the Well-dispersed Lemma, and both upper and
  lower bounds of `thm: box permutation decomposition`.
- `Papers/arxiv-2501.13730/LowerBound.lean`: matching graphs, piecewise embeddings, Steps 1–3
  (`lemma: step 1`, `lemma: step 2`, `thm: reduced lower bound`), degree-3 minor reduction,
  `thm: generalized lower bound`, cycle minors in hypercubes, and the $\Omega(2^d / d)$ hypercube
  minor-universality lower bound.
- `Papers/arxiv-2501.13730/UpperBound.lean`: spectral-to-Cheeger bridge, Hamming sphere volumes and
  discrete intermediate value theorem, sphere-cut expander obstruction via Vizing's theorem,
  Stirling/Hellinger–KL sphere bounds, and upper bounds for $Q_d$ and $\square_{i=1}^n G_i$.
- `Papers/arxiv-2501.13730/Main.lean`: headline Theorems A (`hypercube_minor_universality`) and B
  (`product_graph_minor_universality`), `IsMinorUniversal` upper bounds, the $k = 1$ counterexample
  (`not_exists_const_not_isMinorUniversal_piBoxProd_one`), and joint intended-domain non-vacuity
  witnesses.

## Formalization Notes

### Note 1: Missing `k \ge 2` restriction in Theorem B(2)

1. **Exact source location (`main.tex`)**:
   - **Section 1, Theorem B** (lines 153–163)
     begins *"Let $k, n \in \mathbb{N}$, and let $G_1, \dots, G_n$ be a sequence of graphs, each one
     with $\le k$ vertices"* and asserts in item 2: *"There exists a constant $C = C(k)$ such that
     the graph $G_1 \times \cdots \times G_n$ is not $\frac{C k^n}{\sqrt{n}}$-minor-universal."*
   - By contrast, the body restatement in **Section 5.1** (lines 814–816) explicitly restricts to
     $2 \le k \in \mathbb{N}$: *"Let $2 \le k \in \mathbb{N}$, there exists a constant $C = C(k)$ that
     satisfies the following: Let $n \in \mathbb{N}$ and let $G_1, \ldots, G_n$ be sequence of
     graphs, each with $\leq k$ vertices. The graph $G_1 \times \ldots \times G_n$ is not
     $\frac{Ck^n}{\sqrt n}$-minor-universal."*

2. **Mathematical explanation of the $k = 1$ counterexample**:
   For $k = 1$, take $G_i = K_1$ (the single-vertex graph `⊥ : SimpleGraph (Fin 1)`) for every
   $i \in \{1, \dots, n\}$. Then each $G_i$ is connected and satisfies $|V(G_i)| = 1 \le 1$, so all
   remaining hypotheses of Theorem B hold (including connectedness). For any candidate constant
   $C \in \mathbb{R}$, choosing $n = (\lceil \max(C, 0) \rceil + 1)^2 \ge 1$ gives
   $$
   \frac{C \cdot 1^n}{\sqrt{n}} = \frac{C}{\lceil \max(C, 0) \rceil + 1} < 1.
   $$
   Any finite simple graph $H$ with no isolated vertices and strictly fewer than $1$ edge has $0$
   edges, and therefore $0$ vertices (since any vertex in a $0$-edge graph would be isolated). The
   empty graph is vacuously a minor of every graph, so $\square_{i=1}^n K_1$ *is*
   $(C \cdot 1^n / \sqrt{n})$-minor-universal for all sufficiently large $n$, giving a counterexample to the
   existence of $C = C(1)$.

3. **Lean 4 counterexample and formalization**:
   `SimpleGraph.not_exists_const_not_isMinorUniversal_piBoxProd_one` in
   `Papers/arxiv-2501.13730/Main.lean` proves that `G_i := (⊥ : SimpleGraph (Fin 1))` is connected
   with `Fintype.card (Fin 1) ≤ 1`, yet no `C : ℝ` can make
   `piBoxProd (fun _ : Fin n ↦ (⊥ : SimpleGraph (Fin 1)))` fail to be
   `(C * 1 ^ n / Real.sqrt n)`-minor-universal for all `n ≥ 1`.

4. **Sharp amended theorem**:
   Adding the sharp hypothesis `2 ≤ k` (matching Section 5.1, lines 814–816) repairs the claim in
   `SimpleGraph.product_graph_minor_universality` (Part 2, `Papers/arxiv-2501.13730/Main.lean`)
   and `SimpleGraph.exists_const_not_isMinorUniversal_piBoxProd` (`Papers/arxiv-2501.13730/Main.lean`),
   backed by `SimpleGraph.exists_const_not_isMinor_piBoxProd`
   (`Papers/arxiv-2501.13730/UpperBound.lean`).
