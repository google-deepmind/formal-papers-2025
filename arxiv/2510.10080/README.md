# Metric Topologies on Multiset Spaces as Topological Monoids and Their Group Completion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Donghan Kim, *Metric Topologies on Multiset Spaces as Topological Monoids and Their Group Completion* (`arXiv:2510.10080v1`), together with explicit counterexamples and adjusted formulations formalized in Lean 4 under standard Lean axioms.

---

### 1. Non-Closedness of $K = \{[1], [1/2], [1/3], \dots\}$ in $\mathrm{SP}([0, 1])$ and Non-First-Countability Argument (Section 3, Example 3.10)

- **Compiled source statement (`main.tex`, lines 1034–1050)**: Setting $X = [0, 1]$ with basepoint $e = 0$ and $K := \{[1], [1/2], [1/3], \dots\} \subset \mathrm{SP}(X)$, the text states that $K \cap \mathrm{SP}^n(X)$ is finite for each $n$ (hence $K$ is closed in $\mathrm{SP}(X)$) and deduces from $[1/n] \to [e]$ in $\mathbb{N}[[0, 1]]$ with $[e] \notin K$ that $[e]$ does not admit a countable local basis in $\mathrm{SP}([0, 1])$.
- **Note**: In the pointed infinite symmetric product, every singleton $[1/(k+1)]$ already lies in $\mathrm{SP}^1([0, 1]) \cong [0, 1]$. Consequently, $K \cap \mathrm{SP}^n([0, 1]) = K$ is infinite for every $n \ge 1$, and $[1/(k+1)] \to [0] \notin K$ inside $\mathrm{SP}^1([0, 1])$, so $K$ is not closed in $\mathrm{SP}([0, 1])$. Moreover, a single non-convergent sequence in $\mathrm{SP}^1([0, 1])$ cannot by itself obstruct first-countability because $\mathrm{SP}^1([0, 1]) \cong [0, 1]$ is metrizable.
- **Formalized counterexample and repair (`Papers/arxiv_2510_10080/SymmetricPowerTopology.lean`)**:
  - `not_isClosed_infiniteSymProd_unitRecipSet` proves that $K$ (`unitRecipSet`) is not closed in $\mathrm{SP}([0, 1])$.
  - Replacing $K$ by the growing-multiplicity family $K'' := \{(k + 1) \cdot [1/(k + 1)^2] \mid k \in \mathbb{N}\}$ (`unitRecipSquareMultiSet`) ensures that $K'' \cap \mathrm{SP}^n([0, 1])$ has at most $n$ elements for every $n$, so $K''$ is closed in $\mathrm{SP}([0, 1])$ (`isClosed_infiniteSymProd_unitRecipSquareMultiSet`), while $d_{\mathbb{N}[[0,1]]}((k + 1) \cdot [1/(k + 1)^2], [0]) = \frac{1}{k + 1} \to 0$ with $[0] \notin K''$, proving that $K''$ is not closed in $\mathbb{N}[[0, 1]]$ and that the two topologies differ (`not_isClosed_multisetSpace_unitRecipSquareMultiSet`, `multisetTopology_ne_infiniteSymProdTopology_unitIcc`).
  - `not_firstCountableTopology_infiniteSymProd_unitIcc` and `not_metrizableSpace_infiniteSymProd_unitIcc` establish via Cantor diagonalization across all symmetric powers $k \ge 1$ that $\mathrm{SP}([0, 1])$ is neither first-countable nor metrizable.

---

### 2. Infinitely Many Basepoint Insertions/Removals in $\tilde{d}_\ell(\mathbf{x}, \mathbf{y}) = 0$ (Section 4, Definition 4.5)

- **Compiled source statement (`main.tex`, lines 1178–1182)**: Defining $\mathbf{x} \sim \mathbf{y}$ on $X^\ast$ by $\tilde{d}_\ell(\mathbf{x}, \mathbf{y}) = 0$, the text states: *"Equivalently, $\mathbf{x}$ and $\mathbf{y}$ differ by a bijection of $\mathbb{N}$ (permutation of coordinates) and by inserting or removing finitely many copies of $e$."*
- **Note**: Inserting or removing *infinitely* many copies of the basepoint $e$ also preserves $\tilde{d}_\ell$-distance zero.
- **Formalized counterexample and repair (`Papers/arxiv_2510_10080/Completion.lean`)**:
  - On $(X, d, e) = (\mathbb{R}, |\cdot|, 0)$, let $\mathbf{x} = (2^{-(k+1)})_{k \in \mathbb{N}}$ (`erratum2_xSeq`) and $\mathbf{y} = (0, 2^{-1}, 0, 2^{-2}, \dots)$ (`erratum2_ySeq`). Theorem `l1PseudoDist_erratum2_eq_zero` proves $\tilde{d}_\ell(\mathbf{x}, \mathbf{y}) = 0$, while `erratum2_not_finite_base_diff` proves that $\mathbf{x}$ contains zero occurrences of $0$ whereas $\mathbf{y}$ contains infinitely many occurrences of $0$.
  - Theorem `l1PseudoDist_eq_zero_iff_offBaseCount` gives the exact characterization over any metric space $(X, d)$: $\tilde{d}_\ell(\mathbf{x}, \mathbf{y}) = 0$ if and only if for every $z \ne e$, the fiber cardinalities $\{i \in \mathbb{N} \mid x_i = z\}.\mathrm{encard}$ and $\{i \in \mathbb{N} \mid y_i = z\}.\mathrm{encard}$ coincide.

---

### 3. Quotient Metric Topology vs. Quotient Topology for Non-Compact Closed $H \subseteq M$ (Section 6, Proposition 6.4)

- **Compiled source statement (`main.tex`, lines 1623–1649)**: For any metric space $(M, d)$ and nonempty closed subset $H \subseteq M$, Proposition 6.4 states that the topology $\mathcal{T}_{\mathrm{met}}$ induced by $\overline{d}([x], [y]) = \min\{d(x, y), d(x, H) + d(y, H)\}$ on $M / H$ coincides with the quotient topology $\mathcal{T}_{\mathrm{quo}}$. In the case $x \in H$ of the proof (line 1644), it is asserted that for any open set $W \supseteq H$, $\rho := d(H, M \setminus W) > 0$.
- **Note**: When $H$ is closed but non-compact, an open neighborhood $W \supseteq H$ need not contain a uniform $\rho$-thickening of $H$, so $\mathcal{T}_{\mathrm{met}}$ can be strictly coarser than $\mathcal{T}_{\mathrm{quo}}$ and $M / H$ need not even be first-countable.
- **Formalized counterexample and repair (`Papers/arxiv_2510_10080/QuotientMetric.lean`)**:
  - For $M = \mathbb{R}$ and the nonempty closed subset $H = \mathbb{Z}$, the open neighborhood $W = \bigcup_{n \in \mathbb{Z}} B(n, \frac{1}{2(|n| + 2)})$ (`intCastCollapseOpenSet`) projects to a quotient-open neighborhood of $[0]$ in $\mathbb{R} / \mathbb{Z}$ containing no $\overline{d}$-ball (`isOpen_quotient_intCastCollapseQuotientSet`, `not_isOpen_collapsedMetric_intCastCollapseQuotientSet`, `collapsedMetricTopology_ne_quotientTopology_intCastRange`), and $\mathbb{R} / \mathbb{Z}$ with the quotient topology is neither first-countable nor metrizable (`not_firstCountableTopology_collapsedQuotient_intCastRange`, `not_metrizableSpace_collapsedQuotient_intCastRange`).
  - Theorem `quotientTopology_le_collapsedMetricTopology` proves the unconditional inclusion $\mathcal{T}_{\mathrm{met}} \subseteq \mathcal{T}_{\mathrm{quo}}$; `collapsedMetricTopology_eq_quotientTopology_iff` characterizes equality $\mathcal{T}_{\mathrm{met}} = \mathcal{T}_{\mathrm{quo}}$ by the uniform-thickening property ($\forall W \text{ open} \supseteq H,\ \exists \rho > 0,\ \mathrm{thickening}_\rho(H) \subseteq W$); and `collapsedMetricTopology_eq_quotientTopology_of_isCompact` / `collapsedQuotientHomeomorphOfCompact` prove equality and construct the canonical homeomorphism whenever $H$ is nonempty and compact.

## Source & Attribution

- **Title**: *Metric Topologies on Multiset Spaces as Topological Monoids and Their Group Completion*
- **Author(s)**: Donghan Kim
- **Copyright**: Copyright © 2025 Donghan Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10080 (`arXiv:2510.10080v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, examples, and proofs in Sections 2–6 of Donghan Kim, *Metric Topologies on Multiset Spaces as Topological Monoids and Their Group Completion* (`arXiv:2510.10080v1`, `main.tex`). All results are proved in Lean 4 inside `namespace Papers.arxiv_2510_10080` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statement/proof discrepancies in `arXiv:2510.10080v1` (Example 3.10, Definition 4.5, and Proposition 6.4) are documented in `## Formalization Notes` together with explicit counterexamples on genuine carriers and sharp amended theorems.

---

## Module Map

| Module | Paper Section | Summary of Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2510_10080/Preliminaries.lean) | Section 2 | Compactness vs. sequential compactness on metrizable spaces; compactly generated spaces ($k$-spaces) and their four equivalent characterizations; metrizable $\implies$ compactly generated; direct limit topologies; pointed multiset monoid (`PointedMultiset X e`); infinite symmetric product $\mathrm{SP}(X)$ (`InfiniteSymProd X e`). |
| [`MultisetMetric.lean`](Papers/arxiv_2510_10080/MultisetMetric.lean) | Section 3 (Part 1) | Matching distance $d_{\mathbb{N}[X]}$ on pointed multisets (`multisetDist`); well-definedness, metric axioms, $N \ge \max(m, n)$ attainment, $1$-Lipschitz addition, translation invariance, and metrizable abelian topological monoid structure on $\mathbb{N}[X]$ (`MultisetSpace X e`). |
| [`SymmetricPowerTopology.lean`](Papers/arxiv_2510_10080/SymmetricPowerTopology.lean) | Section 3 (Part 2) | Isometric actions on metric balls; quotient metric $d_n$ on $\mathrm{SP}^n(X)$ (`SymMetricSpace X n`); isometric embeddings $\mathrm{SP}^n(X) \hookrightarrow \mathbb{N}[X]$; comparison with $\mathrm{SP}(X)$ and equality when $e$ is isolated; non-closedness of $K = \{[1/(k+1)]\}$ and non-metrizability of $\mathrm{SP}([0, 1])$ (Note 1). |
| [`Completion.lean`](Papers/arxiv_2510_10080/Completion.lean) | Section 4 | Connectedness and path-connectedness of $\mathbb{N}[X]$; incompleteness of $\mathbb{N}[\mathbb{R}]$; $\ell^1$-sequence pseudometric $\tilde{d}_\ell$ (`L1Seq X e`) and $\ell^1$-multiset quotient $\overline{\mathbb{N}}[X]$ (`L1MultisetSpace X e`); Note 2 counterexample and fiber-cardinality criterion; completeness of $\overline{\mathbb{N}}[X]$, density of $\mathbb{N}[X]$, and isometric equivalence `UniformSpace.Completion (MultisetSpace X e) ≃ᵢ L1MultisetSpace X e`. |
| [`GroupCompletion.lean`](Papers/arxiv_2510_10080/GroupCompletion.lean) | Section 5 | Grothendieck group completion $\mathbb{Z}[X]$ (`FreeAbelianCompletion X e`) and isomorphism with $\{e\}^c \to_0 \mathbb{Z}$; matching metric $d_{\mathbb{Z}[X]}$ (`freeAbelianDist`) via positive/negative multiset parts; metrizable abelian topological group structure (`IsTopologicalAddGroup`); isometric embeddings $X \hookrightarrow \mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$. |
| [`QuotientMetric.lean`](Papers/arxiv_2510_10080/QuotientMetric.lean) | Section 6 | Distance to a nonempty subset $d(x, H)$; shortcut pseudometric $d'$ and quotient metric $\overline{d}$ on $M / H$ (`CollapsedQuotient M H`, `CollapsedMetricSpace M H`); $1$-Lipschitz quotient map; $\mathbb{R} / \mathbb{Z}$ counterexample, uniform-thickening criterion, and topology equivalence for compact $H$ (Note 3). |
| [`../arxiv-2510.10080.lean`](Papers/arxiv_2510_10080/) | Sections 2–6 | Root module re-exporting all six formalization modules. |

---

## Source-to-Lean Statement Correspondence

| Paper Item | Source Label (`main.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Lemma (compact $\leftrightarrow$ seq. compact) | Line 382 | `compactSpace_iff_seqCompactSpace`, `isCompact_iff_isSeqCompact` |
| Definition 2.2 ($k$-space) | Lines 390–407 | `IsKSpace`, `isKSpace_iff`, `isKSpace_iff_isClosed`, `isKSpace_iff_eq_finalTopology_compact`, `isKSpace_iff_quotient_sigma_compact`, `isKSpace_iff_quotient_weaklyLocallyCompact` |
| Proposition 2.3 | `prop:metrizable_is_compactly_generated` | `metrizableSpace_isKSpace`, `metrizableSpace_compactlyGeneratedSpace` |
| Proposition 2.4 | `prop:dl-open-iff-intersections` | `directLimitTopology`, `isOpen_directLimitTopology_iff`, `directLimitTopologyOfMaps`, `isOpen_directLimitTopologyOfMaps_iff` |
| Definition 3.1 & Proposition 3.2 | `def:SP(X)_metric`, `prop:SP(X)_metric` | `multisetDist`, `multisetDist_nonneg`, `multisetDist_self`, `multisetDist_comm`, `multisetDist_triangle`, `eq_of_multisetDist_eq_zero` |
| Remark 3.3 | `remark:d_SP_suff_condition` | `multisetDist_inclSym_eq_symDist_of_max_le` |
| Theorem 3.4 | `thm:N[X]_top_monoid` | `MultisetSpace`, `MultisetSpace.dist_add_le`, `MultisetSpace.instLipschitzAdd`, `MultisetSpace.instContinuousAdd` |
| Lemma 3.5 | `lem:isometric_action_balls` | `image_ball_eq_ball_of_isometric`, `sum_dist_comp_perm` |
| Lemma 3.6 | `lem:top_equal_SPn` | `symMetricTopology_eq_quotient`, `symMetricSpaceHomeomorph` |
| Theorem (isometric embedding of $\mathrm{SP}^n$) | `thm:SPn_iso_embed` | `symMetricSpace_isometry_ofSym`, `isometry_multisetSpace_ofSym`, `isometry_multisetSpace_ofPoint` |
| Theorem 3.7 & Remark 3.8 | `thm:SP(X)_topology_equivalence` | `multisetTopology_le_infiniteSymProdTopology`, `multisetTopology_eq_infiniteSymProdTopology_of_isolated`, `homeomorph_infiniteSymProd_multisetSpace_of_isolated` |
| Example 3.10 (Note 1) | `example:non_met` | `not_isClosed_infiniteSymProd_unitRecipSet`, `isClosed_infiniteSymProd_unitRecipSquareMultiSet`, `not_isClosed_multisetSpace_unitRecipSquareMultiSet`, `not_firstCountableTopology_infiniteSymProd_unitIcc`, `not_metrizableSpace_infiniteSymProd_unitIcc` |
| Proposition 4.1 | `prop:SPX_connectedness_family` | `connectedSpace_multisetSpace`, `pathConnectedSpace_multisetSpace` |
| Example 4.2 | `example:incomplete` | `cauchySeq_incompleteSeq`, `not_completeSpace_multisetSpace_real` |
| Definition 4.3 & Lemma 4.4 | `def:l1_pseudometric`, `lem:l1_pseudometric` | `L1Seq`, `l1PseudoDist`, `instPseudoMetricSpaceL1Seq` |
| Definition 4.5 (Note 2) | `def:complete_criterion` | `L1MultisetSpace`, `instMetricSpaceL1MultisetSpace`, `l1PseudoDist_erratum2_eq_zero`, `erratum2_not_finite_base_diff`, `l1PseudoDist_eq_zero_iff_offBaseCount` |
| Remark 4.6 & Lemma 4.7 | `lem:d1_metric` | `L1MultisetSpace.ofMultisetSpace`, `isometry_ofMultisetSpace` |
| Proposition 4.8 | `prop:barSP_complete` | `completeSpace_l1MultisetSpace` |
| Proposition 4.9 | `prop:finite_dense` | `denseRange_ofMultisetSpace` |
| Theorem 4.10 | `thm:completion_NX` | `completionIsometryEquiv`, `completionIsometryEquiv_coe` |
| Definition 5.1 & Proposition 5.2 | `def:Z[X]_metric`, `prop:Z[X]_metric` | `FreeAbelianCompletion`, `freeAbelianDist`, `freeAbelianDist_eq_of_decomp`, `FreeAbelianCompletion.instMetricSpace` |
| Theorem 5.3 | `thm:Z[X]_topology_equivalence` | `FreeAbelianCompletion.dist_add_le`, `FreeAbelianCompletion.isometry_neg`, `FreeAbelianCompletion.instIsTopologicalAddGroup` |
| Theorem 5.4 | `thm:top_monoid_seq` | `FreeAbelianCompletion.isometry_ofMultisetSpace`, `FreeAbelianCompletion.isometry_ofPoint`, `FreeAbelianCompletion.continuous_ofMultisetSpace` |
| Proposition 6.1 & Lemma 6.2 | `prop:quotient-metric`, `lem:distance-to-H` | `infDist_le_dist_add_infDist'`, `CollapsedQuotient`, `collapsedDist`, `collapsedMetricSpace`, `CollapsedMetricSpace`, `lipschitzWith_one_collapsedQuotientMk` |
| Remark 6.3 | Lines 1614–1621 | `collapsePseudoDist`, `collapsePseudoMetricSpace`, `collapsePseudoDist_eq_zero_iff` |
| Proposition 6.4 (Note 3) | `prop:quot-top=metric-top` | `quotientTopology_le_collapsedMetricTopology`, `collapsedMetricTopology_ne_quotientTopology_intCastRange`, `not_metrizableSpace_collapsedQuotient_intCastRange`, `collapsedMetricTopology_eq_quotientTopology_iff`, `collapsedMetricTopology_eq_quotientTopology_of_isCompact`, `collapsedQuotientHomeomorphOfCompact` |
