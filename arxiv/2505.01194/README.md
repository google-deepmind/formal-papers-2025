# A Combinatorial Proof of Universal Optimality for Computing a Planar Convex Hull

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivor van der Hoog, Eva Rotenberg, and Daniel Rutschmann, *"A Combinatorial Proof of Universal Optimality for Computing a Planar Convex Hull"* (`arXiv:2505.01194v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A Combinatorial Proof of Universal Optimality for Computing a Planar Convex Hull*
- **Author(s)**: Ivor van der Hoog, Eva Rotenberg, Daniel Rutschmann
- **Copyright**: Ivor van der Hoog, Eva Rotenberg, and Daniel Rutschmann
- **Source**: https://arxiv.org/abs/2505.01194 (`arXiv:2505.01194v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes the universal optimality of the Kirkpatrick–McQueen–Seidel planar convex-hull algorithm (`kmsAlgorithm`) in the witness-certifying comparison-based decision-tree model (`main.tex:320-322`, `main.tex:786-810`). For every nonempty finite planar point set $P \subset \mathbb{R}^2$ in general position, the algorithm outputs the canonically ordered convex-hull vertex list together with a triangle witness for every strictly interior point, and its universal running time is within an explicit constant factor (`c = 44000`) of the universal running time of every correct comparison-based algorithm on $P$.

The formalization builds directly on canonical `Mathlib` and `Cslib` carriers:

- `EuclideanSpace ℝ (Fin 2)` and `convexHull ℝ` from `Mathlib` for planar geometry and convexity.
- `Cslib.DecisionTree` (`eval`, `path`, `depth`, `leafCount`, `leafCount_le_two_pow_depth`) for abstract, oblivious, clairvoyant, and comparison-query decision trees.
- `Cslib.FreeM`, `Cslib.Query.LEQuery`, `Cslib.Query.select`, `Cslib.Query.select_countQueries_le`, `Cslib.Query.select_isOrderStatistic`, and `List.IsOrderStatistic` for deterministic linear-time median selection inside the bridge-finding and upper-hull decision trees.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2505_01194.PlanarGeometry` | `Point2D`, `orient`, `InGeneralPosition`, `convexHullRegion`, `hullVertices`, `IsTriangleWitness`, Observation 1 (`notMem_frontier_iff_exists_witness`), lexicographic extrema, and `canonicalHullOrder`. |
| `Papers.arxiv_2505_01194.UpperHull` | `IsUpperHullEdge`, `IsRootedUpperSet`, `IsLexSplit`, `IsUpperBridge`, `existsUnique_upperBridge`, subproblem partitions (`upperLeftSub`, `upperRightSub`, `upperDiscarded`), quadrangle interior witnesses, and upper/lower half decomposition. |
| `Papers.arxiv_2505_01194.DecisionTrees` | `InputArray`, `WitnessList`, `IsHullList`, `hullLists`, `IsWitnessList`, `validInputs`, `vMax`, `AbstractDecisionTree`, `QueryDecisionTree`, `ComparisonAlgorithm`, `IsCorrectAlgorithm`, Observations 2–3, Theorem 2 (`universal_lower_bound`), and multilinear predicates (`IsMultilinearFunction`, `IsMultilinearAlgorithm`). |
| `Papers.arxiv_2505_01194.QuadrangleTree` | `QuadTree`, `IsValidQuadTree`, `IsBalancedQuadTree`, `quadLocate`, `quadLt`, `doubleQuadLt`, global cut invariants (`IsGlobalCut`), and witness corner ascension (`exists_witness_corner_quadLt`, `exists_witness_corner_doubleQuadLt`). |
| `Papers.arxiv_2505_01194.OrderedDowndraft` | `FiberOrdering`, `Downdraft`, `OrderedDowndraft`, exact fiber-factorial cardinality formula, single-point insertion bounds, and disjoint-union product decomposition. |
| `Papers.arxiv_2505_01194.DowndraftRecursion` | Repaired Lemma 1 (`card_orderedDowndraft_split`), repaired Lemma 2 (`mcqueen_recursion_bound_sharp`, `mcqueen_recursion_bound`), and upper/lower ordered-downdraft product factorization (`card_orderedDowndraft_doubleQuadLt`). |
| `Papers.arxiv_2505_01194.QueryPrimitives` | Decision-tree combinators (`dtBind`, `dtQuery`, `dtFilter`, `dtLexMin`, `dtLexMax`) and the bridge (`leFreeMToTree`, `dtSelectLex`) embedding `Cslib.Query.select` into `Cslib.DecisionTree`. |
| `Papers.arxiv_2505_01194.BridgeFinding` | Linear-time Kirkpatrick–Seidel prune-and-search upper-bridge decision tree (`findBridgeTree`, `findBridgeTree_pathLength_le`, `findBridgeTree_correct`). |
| `Papers.arxiv_2505_01194.KirkpatrickSeidelUpper` | Canonical balanced upper quadrangle tree (`canonicalUpperQuadTree`, `isBalancedQuadTree_canonicalUpperQuadTree`), `quadTreeWork`, and recursive upper-hull decision tree (`kmsUpperTree`, `kmsUpperTree_spec`). |
| `Papers.arxiv_2505_01194.KirkpatrickSeidel` | Full two-sided Kirkpatrick–McQueen–Seidel comparison algorithm (`kmsAlgorithm`), correctness (`kmsAlgorithm_isCorrect`), Observation 4 (`kms_quadrangleTree_independent_of_order`), and Theorem 3 (`kms_upper_bound_rooted`, `kms_universal_upper_bound`). |
| `Papers.arxiv_2505_01194.UniversalOptimality` | `CornerAssignment`, Lemma 3 (`exists_injective_validInputs`), Corollary 1 (`vMax_le_card_orderedDowndraft_mul`), and Main Theorem (`kms_universally_optimal`). |
| `Papers.arxiv_2505_01194.WitnessesAndNotes` | Non-degenerate 4-point joint-hypothesis witness (`witnessSet4`, `nondegenerate_witness_4`) and standard-Lean-axioms counterexample proofs for the two quantitative notes below (`not_downdraft_split_literal`, `not_mcqueen_recursion_same_constant`). |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2505_01194` and are re-exported by `Papers.arxiv_2505_01194`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Convex hull & hull vertices (`main.tex:202-208`) | `convexHullRegion`, `hullVertices` |
| Witness triangle (`main.tex:216-218`) | `IsTriangleWitness` |
| Observation 1 (`main.tex:220-222`) | `notMem_frontier_iff_exists_witness` |
| Definition 4 (correct algorithm, `main.tex:249-253`) | `ComparisonAlgorithm`, `IsCorrectAlgorithm`, `IsCorrectAlgorithm.exists_obliviousDecisionTree` |
| Observation 2 (`main.tex:265-270`) | `minObliviousHeight_le_worstCase` |
| Observation 3 (`main.tex:287-294`) | `minClairvoyantHeight_le_universal` |
| Multilinear functions & model (`main.tex:300-310`, prior work) | `IsMultilinearFunction`, `IsMultilinearTest`, `IsMultilinearAlgorithm` |
| Main Theorem (`main.tex:320-322`, `main.tex:786-810`) | `kms_universally_optimal` |
| Valid inputs & $V_{\max}(P)$ (`main.tex:367-376`) | `validInputs`, `vMax` |
| Theorem 2 (`main.tex:379-384`) | `universal_lower_bound` |
| Algorithm 1 (`main.tex:447-464`) | `kmsUpperTree`, `kmsFullTree`, `kmsAlgorithm`, `kmsAlgorithm_isCorrect` |
| Rooted convex polygon & quadrangle tree (`main.tex:470-486`) | `IsRootedUpperSet`, `QuadTree`, `IsValidQuadTree`, `IsBalancedQuadTree` |
| Observation 4 (`main.tex:492-495`) | `kms_quadrangleTree_independent_of_order` |
| Quadrangle-tree partial order $\prec_{\mathcal{Q}}$ (`main.tex:519-529`) | `quadLocate`, `quadLt`, `doubleQuadLt` |
| Downdraft & ordered downdraft (`main.tex:535-549`) | `Downdraft`, `FiberOrdering`, `OrderedDowndraft` |
| Theorem 3 (`main.tex:559-566`) | `kms_upper_bound_rooted`, `kms_universal_upper_bound` |
| Lemma 1 (`main.tex:575-581`) | `card_orderedDowndraft_split` (repaired; see Formalization Notes) |
| Lemma 2 (`main.tex:606-611`) | `mcqueen_recursion_bound`, `mcqueen_recursion_bound_sharp` (repaired; see Formalization Notes) |
| Corner assignments & hull lists (`main.tex:661-671`) | `CornerAssignment`, `card_cornerAssignment_le`, `hullLists`, `card_hullLists` |
| Lemma 3 (Section 5 injection lemma, `main.tex:676-683`) | `exists_injective_validInputs` |
| Corollary 1 (`main.tex:775-780`) | `vMax_le_card_orderedDowndraft_mul_of_asc`, `vMax_le_card_orderedDowndraft_mul` |

*Note on cited prior work:* Theorem 1 (`main.tex:312-315`) recalls Theorems 3.5–3.6 of Afshani, Barbay, and Chan (2009) in the multilinear decision-tree model without witness certification; the paper explicitly notes that this prior-work definition is not used in its proof (`main.tex:298`). The definitions from `main.tex:300-310` are provided in `DecisionTrees.lean`, while the paper's main result (`kms_universally_optimal`) holds unconditionally across all correct witness-certifying comparison-based algorithms.

## Formalization Notes

During formalization of `arXiv:2505.01194v2` (`main.tex`), three localized quantitative/notational discrepancies were identified in intermediate statements of Section 4. All three are repairable with explicit constant adjustments, and all downstream results—Theorem 3 (`kms_upper_bound_rooted`, `kms_universal_upper_bound`), Corollary 1 (`vMax_le_card_orderedDowndraft_mul`), and the Main Theorem (`kms_universally_optimal`)—hold unconditionally as stated.

1. **Factor $|S|$ versus $2|S|$ in Lemma 1 (`main.tex:575-581`, `arXiv:2505.01194v2`).**
   When inserting a single discarded point $x \in S^* = S \setminus (S_1 \cup S_2)$ into an ordered downdraft $\overline{\varphi}$ on $U = S_1 \cup S_2$, $x$ can be assigned to any point $q \in U$ with $x \prec_{\mathcal{Q}} q$ and inserted into any of the $|\varphi^{-1}(\{q\})| + 1$ slots of that fiber. Summing over all valid targets $q$ gives the exact insertion factor $\sum_{q : x \prec_{\mathcal{Q}} q} (|\varphi^{-1}(\{q\})| + 1) = |U \setminus \operatorname{ch}(S)| + |\{q \in U : x \prec_{\mathcal{Q}} q\}|$, which can strictly exceed $|S|$ when most points of $U$ are interior to $S$ and also lie strictly above $x$.
   - **Disproof of the literal $|S|^{|S^*|}$ bound:** `Papers.arxiv_2505_01194.not_downdraft_split_literal` constructs an explicit 11-point planar set in general position (`|S| = 11`, `|S₁| = 5`, `|S₂| = 5`, `|S*| = 1`) with a balanced quadrangle tree where $|\operatorname{OD}(S, \mathcal{Q}(S))| = 12 \cdot |\operatorname{OD}(S_1, \mathcal{Q}(S_1))| \cdot |\operatorname{OD}(S_2, \mathcal{Q}(S_2))| > 11^1 \cdot |\operatorname{OD}(S_1, \mathcal{Q}(S_1))| \cdot |\operatorname{OD}(S_2, \mathcal{Q}(S_2))|$.
   - **Sharp repair:** `Papers.arxiv_2505_01194.card_orderedDowndraft_split` proves the unconditionally valid bound $|\operatorname{OD}(S, \mathcal{Q}(S))| \le (2|S|)^{|S^*|} \cdot |\operatorname{OD}(S_1, \mathcal{Q}(S_1))| \cdot |\operatorname{OD}(S_2, \mathcal{Q}(S_2))|$.

2. **Same-constant $c$ versus $3c$ in Lemma 2 (`main.tex:606-611`, `arXiv:2505.01194v2`).**
   The recurrence $T(S) \le T(S_1) + T(S_2) + c \cdot |S|$ with base case $T(\{p\}) \le c$ cannot satisfy $T(S) \le c \cdot (|S| + |S| \log |S| - \log |\operatorname{OD}(S, \mathcal{Q}(S))|)$ with the same constant $c$ (in either base-2 or natural logarithm): for $|S| = 3$, the median split has sizes $n_1 = 1, n_2 = 2$ (noting also that $n_2 = 2 > 3/2$ at odd $n$, whereas `main.tex:620` writes $n_1, n_2 \le n/2$), and the exact recurrence evaluates to $8c > c(3 + 3 \log_2 3 - \log_2 1)$. Moreover, replacing $|S|^{|S^*|}$ by $(2|S|)^{|S^*|}$ from Note 1 contributes an additional $|S^*|$ linear term in $\log_2$.
   - **Disproof of the literal same-constant bound:** `Papers.arxiv_2505_01194.not_mcqueen_recursion_same_constant` proves, for every $c > 0$, that the literal bound fails for both $\log_2$ and $\ln$ on the 3-point general-position balanced quadrangle tree $\{(0, 0), (1, 1), (2, 0)\}$.
   - **Sharp repair:** `Papers.arxiv_2505_01194.mcqueen_recursion_bound_sharp` and `Papers.arxiv_2505_01194.mcqueen_recursion_bound` prove $T(S) \le 3c \cdot (|S| + |S| \log_2 |S| - \log_2 |\operatorname{OD}(S, \mathcal{Q}(S))|)$ for every balanced quadrangle tree ($n_1, n_2 \le \lceil n/2 \rceil$, i.e. $2 n_i \le n + 1$), feeding directly into Theorem 3 (`kms_upper_bound_rooted`, `kms_universal_upper_bound`) and the Main Theorem (`kms_universally_optimal`).

3. **Quadrangle-tree child-endpoint indices (`main.tex:483-484`, `arXiv:2505.01194v2`).**
   In the definition of a quadrangle tree of a rooted convex polygon $(C, p, q)$ with bridge edge $rs$, `main.tex:483-484` writes *"If $q \neq r$, then the root has a child node ... of $(C^{pr}, p, r)$"* and *"If $s \neq p$, then the root has a child node ... of $(C^{qs}, q, s)$"*. As confirmed by `main.tex:482` (*"We allow for $p = r$ and/or $q = s$"*) and `main.tex:490` (*"$r$ if $p \neq r$ and $s$ if $q \neq s$"*), the intended non-degeneracy conditions are $p \neq r$ for $(C^{pr}, p, r)$ and $q \neq s$ for $(C^{qs}, q, s)$. The formalization uses these intended conditions in `IsValidQuadTree`, `IsBalancedQuadTree`, and `quadLocate`.
