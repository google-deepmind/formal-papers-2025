# Impartial Avoidance Games on Convex Geometries (`arXiv:2512.06267v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seomgeun Shim, *"Impartial Avoidance Games on Convex Geometries"* (`arXiv:2512.06267v1`, December 6, 2025).

## Source & Attribution

- **Title**: *Impartial Avoidance Games on Convex Geometries*
- **Author(s)**: Seomgeun Shim
- **Copyright**: Copyright © 2025 Seomgeun Shim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06267 (`arXiv:2512.06267v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 6's open full-spectrum conjecture (`Set.AvoidanceNimSpectrumConjecture`, recalled as `Papers.arxiv_2512_06267.conjecture_avoidanceNim_spectrum`) is defined as an explicit `Prop` predicate in `PaperLib.Combinatorics.GraphConvexity.AvoidanceGame` without asserting any axiom.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2512_06267`, built on top of reusable convex-geometry and impartial-game foundations in `PaperLib`:

- **Reusable `PaperLib` modules:**
  - `PaperLib.Combinatorics.ImpartialGame.Grundy`: Sprague–Grundy theorem, Bouton's XOR theorem for Cartesian game sums, `Nat.mex`, and `Finset.mex`.
  - `PaperLib.Combinatorics.GraphConvexity.Accessibility`: Finite/accessible convex geometries, extreme points (`Set.hullExt`), anti-exchange, and examples.
  - `PaperLib.Combinatorics.GraphConvexity.AvoidanceGame`: Avoidance digraph `Set.avoidanceDigraph`, Nim-number `Set.avoidanceNim`, `optionFamily` (giving Nim-number `^^^ 1`), `Set.AvoidanceNimSpectrumConjecture`, and explicit convex-geometry witnesses for Nim-numbers `0..5`.
  - `PaperLib.Combinatorics.GraphConvexity.TreeVertex`: Vertex geometry `SimpleGraph.treeVertexConvexity`, component deletion bijection, and extreme-point characterization on trees.
  - `PaperLib.Combinatorics.GraphConvexity.TreeEdge`: Edge geometry `SimpleGraph.treeEdgeConvexity`, `SimpleGraph.treeDeletedEdgesComponents`, and extreme-point characterization on trees.
- **Paper modules (`Papers/arxiv_2512_06267/`):**
  - `Papers/arxiv_2512_06267.lean`: Umbrella module re-exporting all five submodules.
  - `Papers/arxiv_2512_06267/StructureTheory.lean`: Sections 2–3 (preliminaries, convex geometries, `DNG(S, W)`, `realConvexTrace`, structure classes `structureClass`, parity invariance, type calculus recursion, and affine examples).
  - `Papers/arxiv_2512_06267/ExtremePoints.lean`: Section 4 (invariance under `hullExt`/`convexityHull`, extreme-point winning sets, deficiency and type calculus, `{0, 1}` spectrum, and iterated game sums).
  - `Papers/arxiv_2512_06267/SignatureFormula.lean`: Abstract signature and disjoint-complement structure-class induction formulas backing Section 5.
  - `Papers/arxiv_2512_06267/TreeVertex.lean`: Section 5 Part 1 (vertex geometry on trees, Examples 26 & 30, Propositions 28, 31, 32 with sharp repairs and counterexamples, Corollary 33, and Theorem 34).
  - `Papers/arxiv_2512_06267/TreeEdge.lean`: Section 5 Part 2 and Section 6 (edge geometry on trees, Definition 35, Example 36, Propositions 37, 38, 39 with sharp repairs and counterexamples, Corollary 40, Theorem 41, and the Section 6 conjecture + small realizations).

## Summary of Main Results

All definitions, examples, lemmas, propositions, corollaries, and theorems from `main.tex` (`arXiv:2512.06267v1`) are formalized under standard Lean axioms only:

- **Sections 2–3 (`StructureTheory.lean`)**: `pty`, `mex_example_one`, `avoidance_sprague_grundy`, `avoidance_bouton_xor`, `example6FamilyA`/`B`, `realConvexTrace`, `example8Set` (`avoidanceNim = 1`), `IsGenerating`/`IsNonGenerating`, `maxNonGenSets`, `prop9_convex_of_mem_maxNonGenSets`, `intersectionSubsets`, `frattiniSubset`, `ceiling`, `structureClass`, `thm12_parity_invariance`, `classType`, `classOptions`, `thm15_type_recursion`, `lem17_terminal_classType`, and `example16Points`/`example16Winning` (`avoidanceNim = 1`).
- **Section 4 (`ExtremePoints.lean`)**: `prop18_avoidanceNim_hullExt_and_convexityHull`, `prop20_maxNonGenSets_of_subset_hullExt`, `cor21_intersectionSubsets_of_subset_hullExt`, `deficiency`, `classType_of_mem_intersectionSubsets_subset_hullExt`, `prop23_avoidanceNim_of_subset_hullExt`, `prop19_avoidanceNim_eq_hullExt_univ`, `cor24_avoidanceNim_spectrum` (`{0, 1}`), and iterated sum theorems `prop25_cartSum_spectrum` / `prop25_iterCartSum_spectrum` (`{0, 1}`).
- **Section 5, Vertex Geometry (`TreeVertex.lean`)**: `example26Tree`, `treeNeighborSet`, `prop28_mem_hullExt_treeVertexConvexity`, `vertexSingletonSignature`, `example30Tree` (`avoidanceNim = 2`), `prop31_avoidanceNim_singleton`, `vertexNontrivialSignature`, `prop32_avoidanceNim_nontrivial`, `cor33_treeVertex_spectrum` (`{0, 1, 2, 3}`), and `thm34_treeVertex_cartSum_spectrum` / `thm34_treeVertex_iterCartSum_spectrum` (`{0, 1, 2, 3}`).
- **Section 5, Edge Geometry & Section 6 (`TreeEdge.lean`)**: `def35_deletedEdgesComponents`, `example36Tree`, `prop37_mem_hullExt_treeEdgeConvexity`, `edgeSingletonSignature`, `prop38_avoidanceNim_singleton`, `edgeNontrivialSignature`, `prop39_avoidanceNim_nontrivial`, `cor40_treeEdge_spectrum` (`{0, 1, 2, 3}`), `thm41_treeEdge_cartSum_spectrum` / `thm41_treeEdge_iterCartSum_spectrum` (`{0, 1, 2, 3}`), `conjecture_avoidanceNim_spectrum`, and `section6_small_nim_witnesses` (`0..5`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2512.06267v1`), the following minor repairable discrepancies in the source text were identified, verified by explicit Lean counterexamples, and repaired with full downstream proofs:

1. **Corollary 21 (`main.tex:425–427`, `arXiv:2512.06267v1`)**: The source states $\mathcal{I} = \{S \setminus V \mid V \subseteq W\}$, overlooking that $V = \emptyset$ yields $S \notin \mathcal{I}$ because Definition 10 (`main.tex:267–273`) excludes $\bigcap \emptyset = S$ from $\mathcal{I}$. Formalized with the sharp condition `V.Nonempty` in `Papers.arxiv_2512_06267.cor21_intersectionSubsets_of_subset_hullExt`, together with the 1-point counterexample `Papers.arxiv_2512_06267.cor21_counterexample_empty_subset`.
2. **Proposition 23 proof labels (`main.tex:435–514`, `arXiv:2512.06267v1`)**: The statement of Proposition 23 is true (for nonempty `W`, as required throughout Section 2 at `main.tex:220`), while its proof writes swapped types $(0,0,1)/(1,0,1)$ (and $(1,1,0)/(0,1,0)$) in place of the true types $(0,1,0)/(1,1,0)$ when $\mathrm{pty}(S) = 0$ and $(1,0,1)/(0,0,1)$ when $\mathrm{pty}(S) = 1$ (matching the accompanying TikZ diagram in `main.tex:445–475`). The corrected type formula and Nim-number proof appear in `Papers.arxiv_2512_06267.classType_of_mem_intersectionSubsets_subset_hullExt` and `Papers.arxiv_2512_06267.prop23_avoidanceNim_of_subset_hullExt`.
3. **Propositions 28 and 37 wording (`main.tex:574–576`, `main.tex:956–958`, `arXiv:2512.06267v1`)**: Literally state that $w \in \mathrm{Ex}(W)$ iff $W \setminus \{w\}$ *equals* a single connected component of $T \setminus w$, whereas the intended and proved condition (`main.tex:578–583`) is that $W \setminus \{w\}$ is *contained* in a single connected component of $T \setminus w$ (or empty). Formalized sharply in `Papers.arxiv_2512_06267.prop28_mem_hullExt_treeVertexConvexity` and `Papers.arxiv_2512_06267.prop37_mem_hullExt_treeEdgeConvexity`, with literal-equality counterexamples `Papers.arxiv_2512_06267.prop28_counterexample_literal_component` (on `pathGraph 3`) and `Papers.arxiv_2512_06267.prop37_counterexample_literal_component` (on `pathGraph 4`).
4. **Propositions 31 and 38 singleton mixed-parity branch (`main.tex:650–661`, `main.tex:966–977`, `arXiv:2512.06267v1`)**: Both claim $\mathrm{nim}(\mathrm{DNG}(S, W)) = 3$ when $e \ge 1, o \ge 1$ (or $e = 1, o = 1$ for edge geometry). Because even-parity options have type $(0,0,1)$ and odd-parity options have type $(1,1,0)$, the root calculation gives $\mathrm{nim}_0(X_\emptyset) = \mathrm{mex}(\{0, 1\}) = 2$ rather than $3$ (indeed, Example 30 at `main.tex:624–649` computes `nim = 2` for $(e, o) = (2, 2)$). Formalized with the sharp value `2` in `Papers.arxiv_2512_06267.prop31_avoidanceNim_singleton` and `Papers.arxiv_2512_06267.prop38_avoidanceNim_singleton`, with counterexamples `Papers.arxiv_2512_06267.prop31_counterexample_literal_three` (on `example30Tree`) and `Papers.arxiv_2512_06267.prop38_counterexample_one_one` (on `pathGraph 5`). Also, in Proposition 38, `e + o ≤ 2` allows `(2, 0)` and `(0, 2)` in addition to `(1, 0)` and `(0, 1)`, so the sharp branches are `1 ≤ e ∧ o = 0 → 0` and `e = 0 ∧ 1 ≤ o → 1`.
5. **Propositions 32 and 39 (`main.tex:732–752`, `main.tex:990–1010`, `arXiv:2512.06267v1`)**:
   - When $\mathrm{pty}(S) = 1$ and $o = e$, the `2` and `3` branches are swapped in `main.tex`: $o \equiv 1 \pmod 2$ gives `2` (not `3`), and $o \equiv 0 \pmod 2$ gives `3` (not `2`). Formalized with the exact 8-branch formulas in `Papers.arxiv_2512_06267.prop32_avoidanceNim_nontrivial` and `Papers.arxiv_2512_06267.prop39_avoidanceNim_nontrivial`, alongside counterexamples for both parities: `Papers.arxiv_2512_06267.prop32_counterexample_odd_eq_odd`, `Papers.arxiv_2512_06267.prop32_counterexample_odd_eq_even`, `Papers.arxiv_2512_06267.prop39_counterexample_odd_eq_odd`, and `Papers.arxiv_2512_06267.prop39_counterexample_odd_eq_even`.
   - Proposition 39 (`main.tex:991`) says "vertex geometry" by typographical slip in the edge-geometry subsection; formalized for edge geometry (`SimpleGraph.treeEdgeConvexity`) as intended.
