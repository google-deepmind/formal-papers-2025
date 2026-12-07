# When a Forest, Narrowed to an Atom of Subset Algebra, Turns Out to Be a Tree

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasily Buslov, *"When a forest, narrowed to an atom of subset algebra,
turns out to be a tree"* (`arXiv:2501.19068v3`, 2025), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Vasily Buslov, *"When a forest, narrowed to an atom of subset algebra, turns out to be a
tree"*, `arXiv:2501.19068v3` (2025).

### Note

1. **Non-minimal vs. minimal forests in Example 2 (`arXiv:2501.19068v3`, `main.tex:1424, 1507`)**:
   - Line 1424 asserts that on the weighted digraph `V` of Figure 10 (with arcs `(b, a)` of weight
     `1`, `(a, c)` and `(b, d)` of weight `2`, and `(c, b)` of weight `3`), each family of all
     spanning `k`-component entering forests coincides with the single minimal forest:
     `{F_k} = \mathcal{F}^k = \tilde{\mathcal{F}}^k` for `k ∈ {1, 2, 3, 4}`.
   - Line 1507 correspondingly writes that `F_1|_{\{a,b,c\}}` (arcs `(a, c)` and `(c, b)`) is not
     contained in `\mathcal{F}^2|_{\{a,b,c\}}`, asserting that `\mathcal{F}^2|_{\{a,b,c\}}`
     consists solely of `F_2|_{\{a,b,c\}}` (missing the minimal-weight tilde, unlike lines 1419
     and 1504 which write `\tilde{\mathcal{F}}^k`).
   - **Lean 4 counterexample and formalization**: On `ex2Graph` (`Papers/arxiv_2501_19068/Examples.lean`,
     `ex2_errata_nonminimal_counterexample`), the non-minimal `2`-component entering forest
     `H₂ = {(a, c), (c, b)}` (`ex2Graph.kInForests 2`, weight `5`) satisfies `H₂ ≠ ex2Forest2` and
     `H₂.induce {a, b, c} = ex2Forest1.induce {a, b, c}`, so
     `ex2Forest1.induce {a, b, c} ∈ inducedForests (ex2Graph.kInForests 2) {a, b, c}`; likewise
     `H₃ = {(a, c)}` (`ex2Graph.kInForests 3`, weight `2`) satisfies `H₃ ≠ ex2Forest3`.
   - **Formalization**: Both statements hold verbatim when `\mathcal{F}^k` is replaced by the
     minimal-weight family `\tilde{\mathcal{F}}^k` (`ex2WeightedDigraph.minKInForests k`), proved
     in `ex2WeightedDigraph_weights_minKInForests_and_strictConvex` and
     `ex2_sharpness_restrictions`.

## Source & Attribution

- **Title**: *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*
- **Author(s)**: Vasily Buslov
- **Copyright**: Copyright © 2025 Vasily Buslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19068 (`arXiv:2501.19068v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Mathematical Scope

All definitions, claims, lemmas, propositions, theorems, corollaries, remarks, and concrete digraph
examples of `arXiv:2501.19068v3` (§§1–8, including Figures 1–10) are formalized unconditionally
under standard Lean axioms on canonical `Mathlib` / `TauCeti` / `PaperLib` carriers
(`Digraph V`, `SimpleGraph.toDigraph`, `Digraph.IsInForest`, `Digraph.IsInTree`,
`Digraph.IsStrictRootedInTree`, `Digraph.extBoundary`, `Digraph.arcReplace`, `WeightedDigraph V`,
`WeightedDigraph.IsEqConvexAt`, `WeightedDigraph.IsStrictConvexAt`, `Digraph.forestAlgebra`,
`Digraph.forestAtoms`, `Digraph.labeledForestAtoms`, `Digraph.unlabeledForestAtoms`):

- **Equality-convexity reductions & three-atom arrangements**: Subset-algebra notations, three-atom
  arrangement lemma, boundary cases $k = 1$ and $k = |V|$, equality-convexity chain invariance, and
  reduction of the atom-tree hypothesis to indices satisfying strict convexity.
- **Outgoing arc constraints & component optimality**: Restrictions on arcs leaving an unlabeled
  atom under strict convexity (outside a minimal forest's tree, into another atom, into a labeled
  atom, or into a union of separated unlabeled atoms), plus weight invariance, arc replacement, and
  variational optimality for connected components on an unlabeled atom.
- **Tree partitions & quotient forests**: Subtree dichotomy, maximal-subtree comparison,
  unreachable elements, arc-replacement path invariance, tree-partition root characterization,
  maximal-subtree indivisibility, quotient-forest reachability equivalence, and tree-preserving
  detachment of incoming subtrees.
- **Main theorems, sharpness & specializations**: Unconditional atom-tree theorem for minimal
  $k$-component forests and minimal $(k - 1)$-component forests ($1 \le k \le |V|$), incoming-subtree
  detachment, tree-partition realization of atoms, specialization to unweighted digraphs and
  undirected simple graphs with symmetric weights, and the concrete 6-vertex and 4-vertex digraph
  examples demonstrating unlabeled atoms and sharpness at $\mathfrak{A}_{k+1}$.

Section 9 discusses motivational Markov-chain Laplace-matrix time-scale asymptotics from prior
literature without new numbered mathematical theorems in the paper.

## Module Map

- [Papers/arxiv_2501_19068.lean](Papers/arxiv_2501_19068/) — Umbrella module importing all paper
  modules.
- [Defs.lean](Papers/arxiv_2501_19068/Defs.lean) — Section 1 & 3.2 notations, Lemma 2 (`lemma2_three_atoms_arrangement`),
  `AtomTreeHypothesis`, $k = 1$ / $k = |V|$ base cases, Proposition 1, Remark 2, and Theorem 1.
- [OutgoingArcs.lean](Papers/arxiv_2501_19068/OutgoingArcs.lean) — Induced component subtrees (`inducedComponentVerts`),
  Lemma 3 (`lemma3_atMostOne_outArc_outside_tree`), Corollary 1 (`cor1_atMostOne_outArc_to_atom`),
  Theorem 2 & Remark 3 (`thm2_unique_outArc_of_enters_labeledAtom`), Lemma 4
  (`lemma4_atMostOne_outArc_to_union_of_inBoundary_empty`), and Theorem 3
  (`thm3_part1_exists_inBoundary_empty`, `thm3_part2_setWeight_eq_and_arcReplace_mem`,
  `thm3_part3_variational_component`).
- [TreePartition.lean](Papers/arxiv_2501_19068/TreePartition.lean) — Section 7.1–7.2 Claims 1–4 (`claim1_*`–`claim4_*`),
  tree partitions (`IsTreePartition`, `treePartition`), Lemma 5 (`lemma5_*`), quotient forests
  (`quotientForest`), Lemma 6 (`lemma6_*`), Lemma 7 (`lemma7_*`), and Remark 5.
- [MainResults.lean](Papers/arxiv_2501_19068/MainResults.lean) — Section 7.3 Theorem 4 & Remark 6
  (`thm4_exists_inBoundary_empty_preserving_tree`), Section 8.1 Theorem 5
  (`thm5_atomTreeHypothesis`, `thm5_induce_atom_isInTree`), Proposition 2
  (`prop2_detach_incoming_subtrees`), Theorem 5' (`thm5_prime_atoms_isTreePartition`), Section 8.2
  Theorem 6 (`thm6_pred_induce_atom_isInTree`), Section 8.3 unweighted Theorem 7
  (`thm7_unweighted_induce_atom_isInTree`), and Section 8.4 undirected graphs
  (`undirectedWeightedDigraph`, `atomTreeHypothesis_undirectedWeightedDigraph`).
- [Examples.lean](Papers/arxiv_2501_19068/Examples.lean) — Section 8.1 Example 1 (6-vertex digraph, Figure 9) and
  Section 8.2 Example 2 (4-vertex digraph, Figure 10, sharpness counterexample for $\mathfrak{A}_{k+1}$).
- `## Formalization Notes` — One minor notational discrepancy in Example 2 (`\mathcal{F}^k` vs.
  `\tilde{\mathcal{F}}^k`), repaired with compiling counterexamples.

## Supporting `PaperLib` Modules

Reusable, paper-independent theory for entering forests, subset algebras, discrete convexity, and
minimal-forest refinements lives in:

- [InForest.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/InForest.lean) — Entering forests, roots,
  maximal subtrees, induced tree characterizations, outgoing-arc cuts, and arc replacement.
- [SetAlgebra.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/SetAlgebra.lean) — Subset Boolean
  algebras, atoms, forest algebras, and labeled/unlabeled atoms.
- [WeightedInForest.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/WeightedInForest.lean) —
  `WeightedDigraph`, restricted/total weights, minimal $k$-component forests, and dual optimality.
- [ForestRefinement.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/ForestRefinement.lean) —
  Hamming distance, discrete convexity inequalities, forward refinement, and algebra monotonicity.
- [ConvexForestAlgebra.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/ConvexForestAlgebra.lean) —
  Subset-algebra coincidence and induced-forest inclusions under equality convexity.
- [LabeledAtomTree.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/LabeledAtomTree.lean) — Root-atom
  bijection, additive weight measure, variational characterizations, labeled-atom tree theorem, and
  $(k - 1)$-component forest refinement under strict convexity.
