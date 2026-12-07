# A Query-Driven Approach to Space-Efficient Range Searching (`arXiv:2502.13653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, lemmas, theorems, corollaries, and algorithmic correctness/complexity guarantees in *A Query-Driven Approach to Space-Efficient Range Searching* (`arXiv:2502.13653v1`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero new axioms.

## Source & Attribution

- **Title**: *A Query-Driven Approach to Space-Efficient Range Searching*
- **Author(s)**: Dimitris Fotakis, Andreas Kalavas, Ioannis Psarros
- **Copyright**: Copyright © 2025 Dimitris Fotakis, Andreas Kalavas, Ioannis Psarros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13653 (`arXiv:2502.13653v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All formal mathematical statements in Sections 2–4 and Appendices A–C of `main.tex` (along with the informal headline summaries in Section 1) are formalized inside `namespace Papers.arxiv_2502_13653` and exported by `Papers/arxiv_2502_13653.lean`. Section 5 (`main.tex:533-630`, empirical MNIST / neural-network benchmarks) and Appendix D (`main.tex:787-817`, Algorithm 3 local-search heuristic) contain experimental results and a heuristic without formal theorems and are outside mathematical proof scope. Because several geometric and statistical constructions are defined noncomputably over abstract measure spaces and `ℝ^d`, wall-clock RAM runtime bounds in the paper are formalized via combinatorial work proxies (see Formalization Note 6).

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_13653/Defs.lean` | Core definitions (`empiricalMean`, `dEta`, `stabs`, `edgeStabbed`, `graphStabbingNumber`, `pathStabbingNumber`, `PartitionTree`, `metricRing`, `closedRing`, `HasDoublingBound`, `doublingConst`, `RingSeparator`, `RingTree`, `IsSparseMeasure`, `IsSparsePDF`) and semantic API lemmas. |
| `Papers/arxiv_2502_13653/VCDimBounds.lean` | VC-dimension bounds for binary Boolean combinations (`≤ 8 (d₁ + d₂)`), Euclidean balls (`≤ d + 2`), and closed Euclidean annuli (`≤ 16 (d + 2)`). |
| `Papers/arxiv_2502_13653/RelativeApprox.lean` | Section 2 & Appendix A: Theorem 2.1 (`etaEpsilonApprox_functions`) and Corollary 2.2 (`relativeApprox_functions`), plus boundary formalization-note witnesses. |
| `Papers/arxiv_2502_13653/PartitionTree.lean` | Section 3 & Appendix B: Lemma 3.1 (`visitingStabbing_item1`–`3`), Corollary 3.2 (`ubStabbing_minSpanningTree`), and Corollary 3.3 (`ubVisiting_of_spanningTree`). |
| `Papers/arxiv_2502_13653/PartitionTreeLearning.lean` | Section 3 & Appendix C: Lemma 3.4 (`spanningTreesPreserved`, plus `log n` witness) and Theorem 3.5 (`empiricalMST_isTree_and_min`, `length_graphEdges_top_mul_le`, `samplingComplexity_partitionTree`, `samplingComplexity_partitionTree_log`). |
| `Papers/arxiv_2502_13653/RingArrangement.lean` | Section 4: Algorithm 2 exactness (`RingTree.query_eq_filter`), Euclidean doubling bound (`euclidean_doublingConst_le`), Lemma 4.4 (`ringSampleSize_countable`, `ringSampleSize_borel`), and parabolic arrangement sampling (`ncard_affineSignPattern_le`, `exists_ringArrangement_sampleSet`). |
| `Papers/arxiv_2502_13653/RingSeparator.lean` | Section 4: Lemma 4.3 (`separatorExistence`, `separatorExistence_pdf`, `separatorExistence_outer_of_separated`) and Theorem 4.5 (`findRingSeparator`, `computingRingSeparator`, `computingRingSeparator_pdf`). |
| `Papers/arxiv_2502_13653/SeparatorTree.lean` | Section 4: Theorem 4.6 (`buildRingTree`, `RingTree.totalSubsetWork_le_height_mul`, `ringTree_guarantees`, `ringTree_guarantees_pdf`, `isSparsePDF_uniformCubePDF`). |
| `Papers/arxiv_2502_13653/Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses for headline theorems and structures. |

### Statement Correspondence

Theorem numbers below follow the compiled LaTeX shared `theorem` counter in `main.tex` (where `lemma`, `corollary`, `definition`, `question`, and `restatable` environments all share the per-section `theorem` counter: Section 1 has Question 1.1 and Theorems 1.2–1.3; Section 2 has Theorem 2.1 and Corollary 2.2; Section 3 has Lemma 3.1, Corollaries 3.2–3.3, Lemma 3.4, and Theorem 3.5; Section 4 has Definitions 4.1–4.2, Lemmas 4.3–4.4, and Theorems 4.5–4.6).

| Source Reference (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Theorem 1.2 (`main.tex:105-107`, informal summary of Theorem 3.5) | `empiricalPartitionTree`, `samplingComplexity_partitionTree`, `samplingComplexity_partitionTree_log`, `length_graphEdges_top_mul_le` | `O(n (D log(2n) + log(2/δ)))` samples, `28 log n` expected visiting-number competitive ratio, and `≤ n² · m` edge-query evaluations; see Notes 3 and 6. |
| Theorem 1.3 (`main.tex:117-119`, informal summary of Theorem 4.6) | `buildRingTree`, `ringTree_guarantees`, `ringTree_guarantees_pdf` | Simultaneous `1 - δ` guarantees on FRB exactness, space, expected visited nodes, and combinatorial subset work; see Notes 5 and 6. |
| Theorem 2.1 (`main.tex:174-182`) | `etaEpsilonApprox_of_measurable`, `etaEpsilonApprox_functions`, `etaEpsilonApprox_functions_of_le_half`, `etaEpsilonApprox_literal_counterexample` | Proved unconditionally via double-sampling symmetrization, Chebyshev concentration, Haussler packing, and dyadic chaining; see Note 1 for `log(2/η)` vs `log(1/η)` near `η → 1⁻`. |
| Corollary 2.2 (`main.tex:184-198`, App. A `main.tex:647-678`) | `relativeApprox_of_dEta`, `relativeApprox_of_measurable`, `relativeApprox_functions`, `relativeApprox_literal_counterexample` | Derived from Theorem 2.1 at `ε = 1/9`; see Note 1. |
| Lemma 3.1(1) (`main.tex:220-224`, App. B `main.tex:684-686`) | `visitingStabbing_item1` | Exact `σ(Π, q) ≤ 2 · σ(T, q)` via DFS tour and tree-edge separation (`TauCeti` `EdgeSide`). |
| Lemma 3.1(2) (`main.tex:226`, App. B `main.tex:688-692`) | `balancedBinaryTree`, `visitingStabbing_item2`, `visitingStabbing_item2_of_stabs`, `visitingStabbing_item2_literal_counterexample` | Sharp `ζ(T, q) ≤ 2 ⌈log₂ n⌉ · σ(Π, q) + 1`, plus exact multiplicative bound when `q` stabs `P`; see Note 2. |
| Lemma 3.1(3) (`main.tex:227`, App. B `main.tex:694-698`) | `visitingStabbing_item3` | Stronger `σ(Π, q) + 1 ≤ ζ(T, q)`. |
| Corollary 3.2 (`main.tex:231-238`) | `ubStabbing_minSpanningTree`, `exists_minExpectedStabbing_tree` | Stronger `E[σ(Φ, q)] + 1 ≤ E[ζ(T, q)]` using `Mathlib` MST existence. |
| Corollary 3.3 (`main.tex:240-245`) | `ubVisiting_of_spanningTree`, `ubVisiting_of_spanningTree_of_ae_stabs`, `ubVisiting_literal_counterexample` | Sharp `E[ζ(T, q)] ≤ 4 ⌈log₂ n⌉ · E[σ(Φ, q)] + 1` and exact multiplicative version for a.e.-stabbing queries; see Notes 2 and 6. |
| Lemma 3.4 (`main.tex:253-259`, App. C `main.tex:702-785`) | `spanningTreeSampleSize`, `spanningTreesPreserved`, `spanningTreesPreserved_literal_counterexample` | Proved with `O(n (D log(2n) + log(2/δ)))` samples matching Appendix C (`main.tex:715`); see Note 3 for the missing `log n` in the main-body display. |
| Theorem 3.5 (`main.tex:262-296`) | `empiricalMST`, `empiricalMST_isTree_and_min`, `empiricalPartitionTree`, `empiricalPartitionTree_spec`, `length_graphEdges_top_mul_le`, `samplingComplexity_partitionTree`, `samplingComplexity_partitionTree_log` | Explicit sample-dependent Kruskal MST (`Cslib`) + balanced binary tree achieving `E[ζ(T̃, q)] ≤ 28 log n · E[ζ(T, q)]` for `n ≥ 2` with `O(n (D log(2n) + log(2/δ)))` samples and `≤ n² · m` edge-query evaluations; see Notes 3 and 6. |
| Definition 4.1 & Algorithms 1–2 (`main.tex:317-388`) | `metricRing`, `closedRing`, `RingSeparator`, `RingTree`, `RingTree.query`, `RingTree.query_eq_filter` | Exact FRB query correctness for arbitrary metric spaces and valid ring trees. |
| Definition 4.2 (`main.tex:400-402`) | `IsSparseMeasure`, `IsSparsePDF`, `IsSparsePDF.isSparseMeasure`, `uniformCubePDF`, `isSparsePDF_uniformCubePDF` | Covers both general Borel probability measures and Lebesgue PDFs on `ℝ^d`. |
| Lemma 4.3 (`main.tex:418-438`) | `separatorExistence`, `separatorExistence_pdf`, `separatorExistence_outer_of_separated`, `separatorExistence_literal_counterexample` | Unconditional `(innerSet, outerSet)` balance with ring mass `≤ 2 α^{1/(8d)}`, plus literal outer-ring balance under point separation; see Note 4. |
| Lemma 4.4 (`main.tex:447-464`) | `ringSampleSize`, `ringSampleSize_countable`, `ringSampleSize_borel`, `ringSampleSize_literal_counterexample` | Both countable-domain and full Borel-measure versions via rational-annulus monotone approximation; see Note 1. |
| Section 4.3 Arrangement & Theorem 4.5 (`main.tex:466-491`) | `ncard_affineSignPattern_le`, `exists_ringArrangement_sampleSet`, `findRingSeparator`, `computingRingSeparator`, `computingRingSeparator_pdf` | Parabolic lifting into `ℝ^{d+2}` gives candidate set `|𝒞| ≤ (6(|P| + m) + 5)^{d+2}` and ring mass `≤ (22/5) α^{1/(8d)} + (6/5) η`; see Notes 4 and 6. |
| Theorem 4.6 (`main.tex:498-530`) | `buildRingTree`, `RingTree.totalSubsetWork_le_height_mul`, `ringTree_guarantees`, `ringTree_guarantees_pdf`, `ringTree_queryTime_literal_counterexample` | Simultaneous `1 - δ` guarantees on FRB exactness, height `≤ (c + 1) log n`, space `≤ (2d + 1) n`, expected visited nodes, and combinatorial preprocessing work `totalSubsetWork`; see Notes 5 and 6. |

## Formalization Notes

During formalization of `arXiv:2502.13653v1`, five minor boundary or presentation discrepancies were identified in the compiled LaTeX statements (`main.tex`), along with one modeling abstraction for algorithmic runtime bounds. For each mathematical discrepancy we ship a compiling counterexample theorem under standard Lean axioms together with the sharp repaired statement (and, where applicable, an exact specialization recovering the literal form under the missing boundary condition):

1. **`log(1/η)` threshold near `η → 1⁻` in Theorem 2.1 (`main.tex:174-182`), Corollary 2.2 (`main.tex:184-198`), and Lemma 4.4 (`main.tex:447-461`)**:
   As `η → 1⁻`, `log(1/η) → 0`, so `O((1/η)(d log(1/η) + log(1/δ)))` can be made smaller than `d / 2` (for fixed `δ = 1/2`), allowing a VC-dimension-`d` concept class to shatter a support of size `d` while missing more than half its mass with probability `1`. This is witnessed by `etaEpsilonApprox_literal_counterexample` (Theorem 2.1), `relativeApprox_literal_counterexample` (Corollary 2.2), and `ringSampleSize_literal_counterexample` (Lemma 4.4, using the standard basis `{e₀, ..., e_{d-1}} ⊂ ℝ^d` and closed balls). Replacing `log(1/η)` by `log(2/η)` (matching the classic Li–Long–Srinivasan formula when `η` is bounded away from `1`) resolves the boundary completely (`etaEpsilonApprox_functions`, `relativeApprox_functions`, `ringSampleSize_countable`, `ringSampleSize_borel`), and `etaEpsilonApprox_functions_of_le_half` recovers the literal `log(1/η)` form whenever `η ≤ 1/2`.

2. **Root visit additive `+ 1` in Lemma 3.1(2) (`main.tex:226`) and Corollary 3.3 (`main.tex:240-245`)**:
   Every query visits at least the root of a partition tree (`ζ(T, q) ≥ 1`), whereas a query that contains all of `P` or none of `P` stabs zero edges (`σ(Π, q) = 0`), making the purely multiplicative inequality `ζ(T, q) ≤ (2 ⌈log₂ n⌉ + 1) · σ(Π, q)` (and `E[ζ(T, q)] ≤ 4 ⌈log₂ n⌉ · E[σ(Φ, q)]`) fail when `σ = 0`. Note that the paper's own proof in Appendix B (`main.tex:692`) derives "twice the number of stabbed node-pointsets plus the root", i.e. `2 ⌈log₂ n⌉ · σ(Π, q) + 1`. This is witnessed by `visitingStabbing_item2_literal_counterexample` and `ubVisiting_literal_counterexample`. We prove both the unconditional additive-`+ 1` bounds (`visitingStabbing_item2`, `ubVisiting_of_spanningTree`, which suffice unchanged for Theorem 3.5 since `E[ζ(T*)] ≥ 1`) and the literal multiplicative inequalities when queries stab `P` (`visitingStabbing_item2_of_stabs`, `ubVisiting_of_spanningTree_of_ae_stabs`).

3. **Missing `log n` factor in the main-body statements of Lemma 3.4 (`main.tex:253-259`) and Theorem 3.5 (`main.tex:262-266`)**:
   Both the main-body statement of Lemma 3.4 (`main.tex:256`) and the statement of Theorem 3.5 (`main.tex:264`) write `m ∈ O(n (D + log(1/δ)))` without a `log n` factor (and Theorem 3.5's runtime display accordingly writes `O(n³ (D + log(1/δ)))`), whereas the paper's own Appendix C proof (`main.tex:715`) invokes Corollary 2.2 with `η = 1/n`, requiring `m ∈ O(n (D log n + log(1/δ)))` (matching the informal `Õ(n)` sample complexity in Theorem 1.2). Without the `log n` factor, the literal bound of Lemma 3.4 fails even for `D = 1` and `δ = 1/2`: `spanningTreesPreserved_literal_counterexample` constructs a range space on `Fin n` with countably infinite query support `ℕ`, dual VC dimension `1`, and star spanning trees where a balls-into-bins second-moment (Paley–Zygmund) argument shows that `m = B · n` samples fail the upper bound with probability strictly greater than `1/2` once `n` is large relative to `B`. The repaired sample size `spanningTreeSampleSize n D δ = O(n (D log(2n) + log(2/δ)))` matches Appendix C (`main.tex:715`) and is used in both `spanningTreesPreserved` (Lemma 3.4) and `samplingComplexity_partitionTree` / `samplingComplexity_partitionTree_log` (Theorem 3.5).

4. **Inner/outer balance radius in Lemma 4.3(1) (`main.tex:422`) and Theorem 4.5(1) (`main.tex:480`)**:
   Item (1) of Lemma 4.3 and Theorem 4.5 asks for `|{x ∈ P | ‖x - p‖ ≤ r_s}| ≥ n/(c+1)` and `|{x ∈ P | ‖x - p‖ ≥ r_s + 2r}| ≥ n/(c+1)`, which is impossible by the triangle inequality whenever `diam(P) < 2r` (witnessed by `separatorExistence_literal_counterexample` on `{0, (r/2) e₀}`). In contrast, Algorithms 1–2 (`main.tex:345-350`) partition `P` at the middle sphere of radius `r_s + r` (`ϱ.innerSet r` vs `ϱ.outerSet r`), matching the paper's own commented `Definition D423` (`main.tex:413-415`). Under middle-sphere balance, Lemma 4.3 (`separatorExistence`, `separatorExistence_pdf`) and Theorem 4.5 (`computingRingSeparator`, `computingRingSeparator_pdf`) hold unconditionally for all finite `P` with `|P| ≥ 2`, and `separatorExistence_outer_of_separated` further proves the literal outer-ring balance whenever no closed ball of radius `4r` contains at least `|P|/(c+1)` points.

5. **Additive `+ O(c log n)` / `+ 1` query-time term in Theorem 4.6(1) (`main.tex:502`)**:
   Theorem 4.6(1) states the expected query time as `O(n α^{O(1/d)} c log n)`, whereas the proof (`main.tex:518`) obtains `(E[b] + 1) · h = (O(n) · 2 α^{O(1/d)} + O(1)) · h`. Because every ring tree visits at least the root (`queryNodes ≥ 1`) while `n α^{c_exp / d} c log n → 0` as `α → 0⁺`, the bound without an additive constant fails for sufficiently small `α` (witnessed by `ringTree_queryTime_literal_counterexample` using `uniformCubePDF 1 L` as `L → ∞`). Both `ringTree_guarantees` and `ringTree_guarantees_pdf` prove the exact bound from `main.tex:518`: `((22/5) n α^{1/(8d)} + 11/5) · ((c + 1) log n + 1)`.

6. **Combinatorial work proxies for noncomputable MST and arrangement definitions**:
   Because the formalization works over abstract measure spaces and real Euclidean space `ℝ^d` using noncomputable definitions (`empiricalMST`, `empiricalPartitionTree`, `findRingSeparator`, `buildRingTree`), wall-clock RAM runtime clauses in the paper (e.g., `O(n)` tree construction in Corollary 3.3, `Õ(n³)` / `O(n² m)` preprocessing in Theorems 1.2 and 3.5, `O(n)^{d+2} · 2^{O(d)}` arrangement construction in Theorem 4.5, and `O(log n) · O(n)^{d+2} · 2^{O(d)}` preprocessing and per-node query time in Theorems 1.3 and 4.6) are abstracted into explicit combinatorial work proxies:
   - **Edge-query evaluation counts** (`length_graphEdges_top_mul_le`): bounds the number of edge-weight evaluations on the complete graph by `≤ n² · m` (Theorems 1.2 and 3.5).
   - **Arrangement candidate-set sizes** (`ncard_affineSignPattern_le`, `exists_ringArrangement_sampleSet`): bounds the number of combinatorially distinct sign-pattern candidates in the parabolic lifting into `ℝ^{d+2}` by `(6(|P| + m) + 5)^{d+2}` (Theorem 4.5).
   - **Visited-node counts** (`expectedVisiting`, `RingTree.queryNodes`): formalizes expected query cost as the expected number of visited partition-tree or ring-tree nodes (Theorems 1.2, 1.3, 3.5, and 4.6).
   - **Recursive subset work** (`RingTree.totalSubsetWork`, `RingTree.totalSubsetWork_le_height_mul`): bounds the sum of `|S|^{d+2}` over all internal nodes of the ring tree by `height · |P|^{d+2}` (Theorems 1.3 and 4.6).

## Upstream Reuse

The formalization directly builds on canonical upstream declarations across `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Cslib`**: `Cslib.Algorithms.Lean.Kruskal.kruskalGraph`, `kruskalGraph_isForest`, `kruskalGraph_connected_of_connected`, and `kruskalGraph_isMST` (Theorem 3.5 empirical MST construction).
- **`CslibFrontier`**: `CslibFrontier.MachineLearning.PACLearning.SetShatters`, `SetShatters.card_le_sauer_shelah`, and `DualVCDimension` (Theorem 2.1, Corollary 2.2, Lemma 3.4, Lemma 4.4, `VCDimBounds`).
- **`TauCeti`**: `TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide` (Lemma 3.1(1) tree-edge separation) and `TauCeti.Analysis.Normed.Module.CoveringNumber.exists_finset_isCover_of_subset_closedBall` (Euclidean doubling constant and Lemma 4.3 sparse covering bound).
- **`Mathlib`**: `SimpleGraph.IsTree`, `SimpleGraph.exists_isMST`, `MeasureTheory.Measure.pi`, `EuclideanSpace`, `SignType`, and Bochner/Lebesgue integration.
