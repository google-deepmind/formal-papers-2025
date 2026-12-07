# Computing All Minimal Markov Bases in Macaulay2 (`arXiv:2502.19031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, algorithms, enumerative identities,
random-sampling distributions, and concrete toric-ideal examples from Oliver Clarke and Alexander
Milner, *"Computing all minimal Markov bases in Macaulay2"* (`arXiv:2502.19031v1`, February 2025).

## Formalization Notes

Notes on mathematical discrepancies identified during the Lean 4 formalization of Oliver Clarke and
Alexander Milner, *"Computing all minimal Markov bases in Macaulay2"*, `arXiv:2502.19031v1`
(`main.tex`), together with compiling counterexamples and verified
repairs under standard Lean axioms.

### 1. Non-uniformity of two-stage `randomMarkov` sampling on unequal component sizes

- **Location**: `main.tex` (`arXiv:2502.19031v1`), Section 2.3
  ("Random sampling"), line 344.
- **Source statement**: *"In lines 6 and 7 of Algorithm 1, we sample uniformly an element of
  $\mathcal{T}$ and a random collection of choice functions respectively. This produces a single
  uniformly distributed minimal Markov basis of $A$."*
- **Mathematical note**: Under Algorithm 1's bijection (`Papers.arxiv_2502_19031.allMarkovEquiv`),
  a spanning-tree tuple $T = (T_t)_t \in \mathcal{T}$ admits
  $\prod_t \prod_{c \in C_t} |c|^{\deg_{T_t}(c)}$ edge-choice families
  (`Papers.arxiv_2502_19031.card_treeEdgeChoices`). Sampling $T \in \mathcal{T}$ uniformly first
  and then sampling a collection of choice functions uniformly conditional on $T$ therefore assigns
  each minimal Markov basis associated to $T$ probability proportional to
  $\prod_t \prod_{c \in C_t} |c|^{-\deg_{T_t}(c)}$
  (`Papers.arxiv_2502_19031.twoStageChoicesPMF_apply`), which varies with the vertex degrees of
  $T_t$ whenever some generating fiber $t$ has $n_t \ge 3$ connected components of unequal sizes.
- **Counterexample**: In `Papers/arxiv_2502_19031/RandomMarkov.lean`, the $1 \times 4$
  configuration matrix $A = \begin{pmatrix} 2 & 3 & 4 & 6 \end{pmatrix}$
  (`Papers.arxiv_2502_19031.counterexample2346Matrix`,
  `Papers.arxiv_2502_19031.isConfigMatrix_counterexample2346Matrix`) satisfies $\ker(A) \cap
  \mathbb{N}^4 = \{0\}$ and has `countMarkov = 8` minimal Markov bases
  (`Papers.arxiv_2502_19031.countMarkov_counterexample2346`), so the uniform probability of each
  minimal Markov basis is $1/8$ (`Papers.arxiv_2502_19031.uniformPMF_counterexample2346_apply`).
  At the generating fiber $t_6 = (6)$, $G_{t_6}$ has $3$ connected components of sizes $1, 1, 2$
  (`Papers.arxiv_2502_19031.card_fiberComp_counterexample2346_deg6`). Over any nontrivial
  commutative ring $k$, the two-stage sampler `twoStageRandomMarkovPMF` assigns probability $1/12$
  to `counterexample2346BasisStar2` (whose tree on $C_{t_6}$ is the star centered at the size-$2$
  component; `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_basisStar2`) and probability $1/6$
  to `counterexample2346BasisStar1` (centered at a size-$1$ component;
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_basisStar1`), establishing
  `twoStageRandomMarkovPMF k _ ≠ uniformPMF _`
  (`Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_counterexample2346_ne_uniform`).
  (Note that for all four concrete examples in Section 1.1 and Section 2 — $[1,2,3]$, $[7,8,9,10]$,
  $[51,52,53,54,55,56]$, and the $\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$ Segre matrix
  $A''$ — every generating fiber with $n_t \ge 3$ components is discrete with all components of size
  $1$, so the two-stage procedure happens to be uniform on those specific matrices.)
- **Sharp characterization and uniform repair**:
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_eq_uniform_iff` proves that
  `twoStageRandomMarkovPMF k hA` equals `uniformPMF` if and only if for every generating fiber $t$,
  either $|C_t| \le 2$ or all connected components of $G_t$ have equal cardinality. To sample
  uniformly across **all** configuration matrices,
  `Papers.arxiv_2502_19031.modifiedPruferRandomMarkovPMF` samples uniformly from
  `ModifiedPruferCode hA` (selecting for each generating fiber $t$ a vertex tuple in $\prod_{c \in
  C_t} c$ together with a sequence of length $|C_t| - 2$ in $\mathcal{F}_t$) and pushes forward
  along the modified Prüfer bijection of Section 2.2
  (`Papers.arxiv_2502_19031.modifiedPruferAllMarkovEquiv`), achieving exact uniformity for every
  configuration matrix (`Papers.arxiv_2502_19031.modifiedPruferRandomMarkovPMF_eq_uniform`).

### 2. Typographical sequence in prose before `pruferSequence {0,0,2,4}`

- **Location**: `main.tex` (`arXiv:2502.19031v1`), Section 2.2
  ("The all-Markov algorithm"), line 317.
- **Source statement**: *"For example, the spanning tree associated to the sequence $\{0,1,2,3\}$ is
  given computed as follows, see Figure 2."* followed by Macaulay2 input `i6: pruferSequence
  {0,0,2,4}`, output `o6 = {set {0, 1}, set {0, 3}, set {0, 2}, set {4, 2}, set {4, 5}}` (lines
  319–320), and Figure 2's caption *"Spanning tree on $\{0,1,\dots,5\}$ associated to the Prüfer
  sequence $\{0,0,2,4\}$"* (line 326).
- **Mathematical note and verification**: In line 317, `{0,1,2,3}` is a prose typographical slip
  for `{0,0,2,4}`. In `Papers/arxiv_2502_19031/Prufer.lean`, `pruferSequence_0123` and
  `pruferSequence_0123_ne_example` verify that on `Fin 6`, `[0, 1, 2, 3]` decodes to the path
  `{s(0, 4), s(1, 0), s(2, 1), s(3, 2), s(3, 5)}` rather than the displayed edge set, while
  `pruferSequence_example` verifies that `[0, 0, 2, 4]` decodes to
  `{s(0, 1), s(0, 3), s(0, 2), s(4, 2), s(4, 5)}` in agreement with `o6` and Figure 2.

## Source & Attribution

- **Title**: *Computing all minimal Markov bases in Macaulay2*
- **Author(s)**: Oliver Clarke, Alexander Milner
- **Copyright**: Copyright © 2025 Oliver Clarke, Alexander Milner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19031 (`arXiv:2502.19031v1`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom usage**: Every theorem in `Papers.arxiv_2502_19031` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.
- **Canonical carriers**: Toric ideals are modeled via `TauCeti.toricIdeal` over `MvPolynomial ι k` (`matrixToricIdeal`), configuration matrices via `Matrix κ ι ℤ`, fiber and move graphs via `SimpleGraph` and `SimpleGraph.IsTree`, minimal generating sets via `Minimal`, and discrete probability distributions via `PMF` (bridged to `MeasureTheory.Measure.uniformOfFinset` and `ProbabilityTheory.uniformOn`). While the source restricts to a base field $k$, the algebraic and combinatorial characterizations are proved over arbitrary nontrivial commutative rings `[CommRing k] [Nontrivial k]`.
- **Non-theorem software boundary**: Empirical Macaulay2 wall-clock timings (`elapsedTime` annotations in Section 1.1, lines 193–206) and external C/Macaulay2 package plumbing (`FourTiTwo`, `Graphs`) are software artifacts rather than mathematical claims; every mathematical output displayed by those commands (generating fibers, fiber graphs, basis counts, explicit Markov bases, indispensable sets, universal Markov bases, Prüfer decodings, and polynomial ideal presentations) is formalized and proved.
- **Formalization notes & repairs**: Section 2.3's two-stage `randomMarkov` procedure is uniform if and only if every generating fiber with at least three connected components has equal component sizes (`twoStageRandomMarkovPMF_eq_uniform_iff`), as witnessed by a compiling $1 \times 4$ counterexample $A = \begin{pmatrix} 2 & 3 & 4 & 6 \end{pmatrix}$ (`counterexample2346Matrix`); exact uniformity for arbitrary configuration matrices is restored by sampling modified Prüfer codes (`modifiedPruferRandomMarkovPMF_eq_uniform`). A typographical sequence slip in Section 2.2 line 317 (`{0,1,2,3}` vs `{0,0,2,4}`) is also verified (`pruferSequence_0123_ne_example`, `pruferSequence_example`). See `## Formalization Notes` for details.

## Module Structure

All declarations live in `namespace Papers.arxiv_2502_19031` and are re-exported by `Papers/arxiv_2502_19031.lean`:

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `FiberGraph.lean` | Configuration matrices, toric ideals $I_A$, affine semigroups $\mathbb{N}A$, Dickson finiteness of $t$-fibers $\mathcal{F}_t$, fiber graphs $G_t$, move graphs $G_{M,t}$, Diaconis–Sturmfels Theorem 3.1, Markov and minimal Markov bases, $S(A)$, and $U(A)$. | `IsConfigMatrix`, `matrixToricIdeal`, `IsConfigMatrix.finite_fiberSet`, `fiberGraph`, `moveGraph`, `diaconis_sturmfels_markov_iff`, `IsMarkovBasis`, `IsMinimalMarkovBasis`, `indispensableSet`, `universalMarkovBasis` |
| `Prufer.lean` | Spanning trees, minimal connectivity, star trees, constructive Prüfer decoder and encoder, Cayley's formula, edge choice functions, and modified Prüfer enumeration. | `spanningTreeFinset`, `minimal_connected_iff_isTree`, `pruferSequence`, `pruferEquiv`, `card_spanningTreeFinset_top`, `TreeEdgeChoices`, `modifiedPruferEquiv`, `sum_spanningTreeFinset_card_treeEdgeChoices` |
| `AllMarkov.lean` | Charalambous–Katsabekis–Thoma Theorems 2.6 & 2.7: spanning-tree characterization of minimal Markov bases on component graphs, ring independence, disconnectedness characterization of generating fibers, and invariance of $A$-degree multisets. | `FiberComp`, `pairCompGraph`, `isMinimalMarkovBasis_iff_fiber_trees`, `isMinimalMarkovBasis_ring_independent`, `mem_generatingFibers_iff_not_connected`, `generatingFiberFinset`, `multiset_deg_eq_of_isMinimalMarkovBasis` |
| `Counting.lean` | Algorithm 1 (`allMarkov`), `countMarkov` product formula (CKT Theorem 2.9), `toricIndispensableSet` characterization (CKT Corollary 2.10), and Algorithm 2 (`toricUniversalMarkov`) with exact slice/total cardinalities. | `allMarkovBasis`, `allMarkovEquiv`, `countMarkov`, `natCard_minimalMarkovBases_eq_countMarkov`, `card_minimalMarkovBasesFinset`, `indispensableSet_eq_toricIndispensableSet`, `universalMarkovBasis_eq_universalMarkovSet`, `card_universalMarkovFinset` |
| `RandomMarkov.lean` | Uniform `PMF` API, two-stage `randomMarkov` distribution, necessary and sufficient uniformity characterization, $1 \times 4$ counterexample $A = (2\ 3\ 4\ 6)$, and universally uniform modified-Prüfer sampler. | `uniformPMF`, `twoStageRandomMarkovPMF`, `twoStageRandomMarkovPMF_eq_uniform_iff`, `counterexample2346Matrix`, `twoStageRandomMarkovPMF_counterexample2346_ne_uniform`, `modifiedPruferRandomMarkovPMF`, `modifiedPruferRandomMarkovPMF_eq_uniform` |
| `FiberPartition.lean` | Certified connected-component partitions of `fiberFinset`, normal-form move-graph connectivity, and one-row evaluation combinators. | `FiberPartition`, `FiberPartition.compEquiv`, `fiberPartitionDiscrete`, `fiberPartitionTwoParts`, `moveGraph_connected_of_normalForm` |
| `MonomialCurveExamples.lean` | Complete formalization of the running example $A = [1,2,3]$ (including polynomial ideal outputs `o11`, `o12`, `o13`) and the monomial curve $A = [7,8,9,10]$ (`countMarkov = 4`, all $4$ minimal Markov bases, $|S(A)| = 4$, $|U(A)| = 8$). | `matrix123`, `countMarkov_matrix123`, `minimalMarkovBases_matrix123`, `minimalMarkovBasisIdeals_matrix123`, `binomialSpan_indispensableSet_matrix123`, `binomialSpan_universalMarkovBasis_matrix123`, `matrix78910`, `countMarkov_matrix78910`, `minimalMarkovBases_matrix78910`, `indispensableSet_matrix78910`, `ncard_universalMarkovBasis_matrix78910` |
| `AperyCurveExamples.lean` | Complete formalization of $A' = [51,52,53,54,55,56]$ (`countMarkov = 24300`, $15$-move sample minimal Markov basis `o7`, $4$-element $S(A')$, $|U(A')| = 33$, and displayed rows of `o9`). | `matrix51to56`, `countMarkov_matrix51to56`, `isMinimalMarkovBasis_sampleBasis51to56`, `indispensableSet_matrix51to56`, `ncard_universalMarkovBasis_matrix51to56`, `sample_universal_moves_mem_matrix51to56` |
| `SegreExample.lean` | Complete formalization of the $7 \times 27$ Segre matrix $A''$ of $\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$: column-reindexing invariance, degree-$2$ generation, fiber classification, `countMarkov = 16^27`, $|S(A'')| = 81$, and $|U(A'')| = 243$. | `segreMatrix`, `isConfigMatrix_segreMatrix`, `countMarkov_segreMatrix`, `ncard_indispensableSet_segreMatrix`, `card_universalMarkovFinset_segreMatrix`, `ncard_universalMarkovBasis_segreMatrix` |
