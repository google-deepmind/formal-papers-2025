# Formalization of `arXiv:2502.00841`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **all** definitions, lemmas, theorems, worked examples,
remarks, and hardness propositions in Bampis, Escoffier, Fotakis, Patsilinakos, and Xefteris,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`), verified completely `sorry`-free under standard Lean axioms.

## Source & Attribution

- **Title**: *Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
- **Author(s)**: Evripidis Bampis, Bruno Escoffier, Dimitris Fotakis, Panagiotis Patsilinakos, Michalis Xefteris
- **Copyright**: Evripidis Bampis, Bruno Escoffier, Dimitris Fotakis, Panagiotis Patsilinakos, Michalis Xefteris
- **Source**: https://arxiv.org/abs/2502.00841 (`arXiv:2502.00841v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit complexity hypotheses (not kernel axioms):** Section 4 hardness propositions
  (`prop_permutationClique_eth`, `prop_posEnhancedPermClique_promise_eth`,
  `prop_posEnhancedPermClique_eth`, `prop_hardloc`, `prop_hardloc_monotone`, `prop_tsphard`,
  `prop_tsphard_monotone`) take `hETH : Cslib.Complexity.ETH` explicitly as a `Prop` hypothesis,
  each backed by an unconditional subexponential complexity transfer theorem.

## Module Structure

All declarations live in `namespace Papers.arxiv_2502_00841` and are re-exported by
[`Papers/arxiv_2502_00841.lean`](Papers/arxiv_2502_00841/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2502_00841/Defs.lean) | `QueryMatrix`, `IsNoisyPredictionModel`, `score`, `IsSOptimal`, `IsKClose`, `posDisplacement`, `IsKPositionEnhancedMin`/`Max`, `Decomposition`, `IsDecomposable`, `CLocal`, `IsCLocal` |
| [`Examples.lean`](Papers/arxiv_2502_00841/Examples.lean) | Decomposability of Max Acyclic Subgraph, NSWR `score`, Min Linear Arrangement, `1\|prec\|∑ C_j`; `c`-locality of Open-Path TSP, Start-Pinned Cyclic TSP, and Keyword Auctions with Externalities |
| [`DPDecomp.lean`](Papers/arxiv_2502_00841/DPDecomp.lean) | Lemma 2 (`lem:presort_decomp`): `dpDecompMin`/`Max`, exact optimality, `dpDecompWork_root_le`, polynomial work when `k = O(log n)` |
| [`DPLocal.lean`](Papers/arxiv_2502_00841/DPLocal.lean) | Lemma 3 (`lem:presort_local`): `dpLocalMin`/`Max`, exact optimality, `dpLocalWork_le`, polynomial work when `k = O(log n)`, plus `dpCyclicTspMin` |
| [`BravermanMosselPrep.lean`](Papers/arxiv_2502_00841/BravermanMosselPrep.lean) | Restricted query matrices, `UpperPair`, relabeling, Hoeffding tail bounds, cut-crossing & window-sorting lemmas, Lehmer-code generating-function bound |
| [`BravermanMosselBound.lean`](Papers/arxiv_2502_00841/BravermanMosselBound.lean) | Unconditional proof of Theorem 2 (`theo:log`): `nswr_max_displacement_bound` and `theorem_log` |
| [`QueryModel.lean`](Papers/arxiv_2502_00841/QueryModel.lean) | Syntactic adaptive query tree `QueryProg`, `run`, `maxQueries`, `QueriesIn`, measurability, disjoint-pair independence |
| [`NoisyBinarySearch.lean`](Papers/arxiv_2502_00841/NoisyBinarySearch.lean) | Zero-resampling multiplicative-weights noisy binary search (`mwuSearchProg`) and exponential failure bound |
| [`SubsamplingChain.lean`](Papers/arxiv_2502_00841/SubsamplingChain.lean) | Doubling subsampling chain (`CoinSpace`, `coinMeasure`, `subSet`), banded exact DP refinement (`bandedRefineProg`), Chernoff sparsity bounds |
| [`BravermanMosselAlgDefs.lean`](Papers/arxiv_2502_00841/BravermanMosselAlgDefs.lean) | Full Braverman–Mossel algorithm `nswrAlgProg` and deterministic `O(n log n)` query and `n^{O((α+1)ε^{-4})}` work bounds |
| [`BravermanMosselAlg.lean`](Papers/arxiv_2502_00841/BravermanMosselAlg.lean) | Unconditional proof of Theorem 1 (`theorem:mainbraverman`): `nswrAlgProg_fail_prob_le` and `theorem_mainbraverman` |
| [`MainTheorem.lean`](Papers/arxiv_2502_00841/MainTheorem.lean) | Relabeling preservation, Lemma 1 (`lemma:polytime`), Theorem 3 (`theo:main`), all five worked-example instantiations, and `n = 4` non-degenerate joint witnesses |
| [`HardnessPermClique.lean`](Papers/arxiv_2502_00841/HardnessPermClique.lean) | Section 4.1 Propositions 1–2: unconditional transfers from Permutation Clique & `(c log₂ t)`-Position-Enhanced Permutation Clique to `ThreeColoring`, ETH corollaries, and `t = 4` witness |
| [`HardnessTight.lean`](Papers/arxiv_2502_00841/HardnessTight.lean) | Section 4.2 Proposition 3 (`prop:hardloc`): `VertexCover → MaxAcyclicSubgraph` transfer, ETH corollaries, MLA & `1\|prec\|∑ C_j` structural padding remarks, and `n = 4` witness |
| [`HardnessTSP.lean`](Papers/arxiv_2502_00841/HardnessTSP.lean) | Section 4.2 Proposition 4 (`prop:tsphard`): `TSP ↔ cyclicTspObj` bridge, city-`0` cloning (`padTSP`), `HamCycle → Metric TSP` transfer, ETH corollaries, and `n = 4` witness |

## Fidelity Table

Every formalizable compiled item in `main.tex` (777 compiled lines)
is mapped 1:1 below:

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition (`def:pred`, `main.tex:141-153`) | `QueryMatrix`, `IsNoisyPredictionModel` | `n : ℕ`, probability measure `μ`, hidden permutation `σStar : Equiv.Perm (Fin n)`, bias `ε ∈ (0, 1/2)`, measurable `q : Ω → QueryMatrix n` with `q(a_i, a_j) ∈ {-1, 1}`, antisymmetry, mutual independence over unordered pairs, and `Pr[q(a_i, a_j) = 1] ≥ 1/2 + ε` when `σStar⁻¹(i) < σStar⁻¹(j)`; matches source verbatim (generalizing `= 1/2 + ε` to `≥ 1/2 + ε`) | Predicate packaging the independent pairwise noisy comparison model with bias `ε` | Canonical Mathlib `MeasureTheory.Measure`, `ProbabilityTheory.iIndepFun`, `Equiv.Perm (Fin n)` | Inhabited on non-degenerate `n = 4` product Bernoulli space with `ε = 1/4`, `σStar = swap 0 2 ≠ 1` (`nondegenerate_joint_witness_maxAcyclic`) | `GENERALIZES` |
| Definition (`eq:score`, `main.tex:159-168`) | `score`, `IsSOptimal`, `inversions` | `q : QueryMatrix n`, `π : Equiv.Perm (Fin n)`; matches source verbatim | `score q π = ∑_{i < j} q(π i, π j)` and `IsSOptimal q π ↔ ∀ τ, score q τ ≤ score q π` | `Finset.sum`, `Equiv.Perm (Fin n)`, `QueryMatrix` | Exact equivalence with `2 * (# forward agreements) - n(n-1)/2` verified; non-degenerate `n = 4` witness | `FAITHFUL` |
| Definition (`main.tex:180-182`) | `IsKClose`, `isKClose_symm_iff`, `posDisplacement`, `posDisplacement_le_iff_isKClose`, `IsKPositionEnhancedMin`, `IsKPositionEnhancedMax` | `k : ℕ`, objective `f : Equiv.Perm (Fin n) → α` (`[Preorder α]`); matches source verbatim | Existence of an optimal `σStar` with `|σStar(i) - i| ≤ k` for all `i` (equivalently `|σStar⁻¹(x) - x| ≤ k` via `isKClose_symm_iff`) | `Equiv.Perm (Fin n)`, `Int.natAbs`, `IsOptimalMin`/`IsOptimalMax` | Element-position and rank-position displacements for a single permutation proved equivalent (`isKClose_symm_iff`); pairwise rank displacement characterized via `posDisplacement_le_iff_isKClose`; non-degenerate `n = 4` witnesses | `FAITHFUL` |
| Theorem 1 (`theorem:mainbraverman`, `main.tex:189-192`) | `nswrAlgProg`, `nswrAlgProg_maxQueries_le`, `nswrAlgOps_le`, `nswrAlgProg_fail_prob_le`, `theorem_mainbraverman` | `2 ≤ n`, `α > 0`, `0 < ε < 1/2`, `IsNoisyPredictionModel μ σStar ε q`; zero extra hypotheses | Explicit randomized adaptive query program `nswrAlgProg` making `O((α+1)ε^{-4} n log n)` queries, `n^{O((α+1)ε^{-4})}` operations, and outputting an `s`-optimal permutation except with probability `≤ n^{-α}` under `μ.prod (coinMeasure ...)` | Explicit syntactic `QueryProg`, Mathlib `Measure.prod`, `coinMeasure`, `IsSOptimal` | Zero resampling enforced syntactically via `QueriesIn` + disjoint-pair independence; proved unconditionally under standard Lean axioms | `FAITHFUL` |
| Theorem 2 (`theo:log`, `main.tex:199-203`) | `nswrDisplacementBound`, `nswr_max_displacement_bound`, `theorem_log` | `2 ≤ n`, `α > 0`, `0 < ε < 1/2`, `IsNoisyPredictionModel μ σStar ε q`; matches source verbatim | Every `s`-optimal permutation `π` of `q ω` satisfies `posDisplacement σStar π = max_x |σStar⁻¹(x) - π⁻¹(x)| ≤ c(α, ε) log n` (explicitly `640 (α+1) ε^{-4} log n`) except with probability `≤ n^{-α}` (see Formalization Notes for the rank-displacement repair of `.tex`'s `max_i |σ*(i) - π*(i)|`) | `QueryMatrix`, `IsNoisyPredictionModel`, `IsSOptimal`, `posDisplacement`, Mathlib `Measure.real` | Proved unconditionally under standard Lean axioms via Hoeffding + Lehmer generating-function bound; `n = 4` witness | `FAITHFUL` |
| Lemma 1 (`lemma:polytime`, `main.tex:208-218`) | `warmStartRadius`, `warmStartProg`, `lemma_polytime_min`, `lemma_polytime_max`, `lemma_polytime_total_work_poly` | `2 ≤ n`, `α > 0`, `0 < ε < 1/2`, `IsNoisyPredictionModel μ σStar ε q`, `σStar` optimal for `f`, and any family of exact `k`-position-enhanced solvers for relabeled objectives `τ ↦ f (π * τ)` with `k = warmStartRadius n α ε` | Two-stage randomized adaptive program making `O(n log n)` queries and returning a global optimum of `f` with probability `≥ 1 - n^{-α}`, with polynomial total work whenever the enhanced solver runs in `O(n^{d_0 + c_0 k / log n})` time | `nswrAlgProg`, `warmStartProg`, `IsOptimalMin`/`Max`, `IsKPositionEnhancedMin`/`Max` | Both minimization and maximization proved; relabeling uses `π.symm * σStar` (repairing `.tex`'s `σ* ∘ π*⁻¹` slip; see Formalization Notes) | `FAITHFUL` |
| Definition (`def:decomp`, `main.tex:264-278`) | `subperm`, `leftSet`, `midSet`, `rightSet`, `Decomposition`, `IsDecomposable` | `f : Equiv.Perm (Fin n) → α` (`[AddCommMonoid α]`); `g(i, j, L, R, subperm σ i j)` and `h(L, R, S₁, S₂)` with `g(0, n-1, ∅, ∅, σ) = f(σ)` and split identity for `i ≤ s < j` | Exact Lean structure `Decomposition f` and existential `IsDecomposable f` | `Finset (Fin n)`, `List (Fin n)`, `Equiv.Perm (Fin n)` | Inhabited by Max Acyclic Subgraph, NSWR `score`, Min Linear Arrangement, and `1\|prec\|∑ C_j` | `FAITHFUL` |
| Section 3.1 Examples (`main.tex:283-423`, Figs. 1–2) | `decomposition_maxAcyclic`, `isDecomposable_maxAcyclic`, `decomposition_score`, `decomposition_minLinearArrangement`, `isDecomposable_minLinearArrangement`, `decomposition_completionTime`, `isDecomposable_completionTime` | Arbitrary directed arc predicate `arc`, undirected `SimpleGraph (Fin n)`, or processing times `p` + precedence relation `prec` (with `[DecidableRel]`) | Concrete `Decomposition` witnesses for Max Acyclic Subgraph, NSWR `score`, Min Linear Arrangement (`g = N₁ + N₂ + N₃`, `h = C₁ + C₂ + C₃`), and `1\|prec\|∑ C_j` (over `WithTop ℕ`) | Mathlib `SimpleGraph`, `WithTop ℕ`, `Finset`, `orderedPairSum` | Exact match with Figures 1–2 (`N₁, N₂, N₃, C₁, C₂, C₃`); verified without dummy hypotheses | `FAITHFUL` |
| Definition (`def:c-local`, `main.tex:429-437`) | `CLocal`, `CLocalPosIndep`, `IsCLocal` | Window width `c : ℕ`, `f : Equiv.Perm (Fin n) → α` (`[AddCommMonoid α]`) | Local cost `cost` over `(c+1)`-windows with `f(σ) = ∑_{i=0}^{n-1} cost(i, window)` | `Equiv.Perm (Fin n)`, `List (Fin n)`, `Finset.sum` | Inhabited by Open-Path TSP, Start-Pinned Cyclic TSP, and Keyword Auctions with Externalities | `FAITHFUL` |
| Section 3.2 Examples (`main.tex:439-465`) | `cLocalPosIndep_openTsp`, `cLocal_pinnedCyclicTsp`, `cyclicTsp_kClose_start_le`, `cLocal_keywordAuction`, `isCLocal_keywordAuction` | Arbitrary distance matrix `d : Fin n → Fin n → ℕ`, starting city `u`, or click-through rates `slotCtr`, valuations `val`, click probabilities `clickProb`, and window-bounded externalities `influence` | `1`-locality of Open-Path TSP and Start-Pinned Cyclic TSP (over `WithTop ℕ`); `c`-locality of Keyword Auctions with Externalities | `Fin n`, `WithTop ℕ`, `openTspObj`, `cyclicTspObj`, `pinnedCyclicTspObj`, `KeywordAuctionInstance`, `keywordAuctionWelfareSlot` | Exact match with Section 3.2; start-pinning reduces `k`-position-enhanced cyclic TSP to `min (k+1) n` `1`-local instances | `FAITHFUL` |
| Lemma 2 (`lem:presort_decomp`, `main.tex:480-640`, Fig. 3) | `dpDecompMin`, `dpDecompMin_optimal`, `dpDecompMax`, `dpDecompMax_optimal`, `dpDecompWork_root_le`, `dpDecompWork_root_poly_of_log` | Any `Decomposition f` (`[AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]`) and `IsKPositionEnhancedMin`/`Max f k` | Balanced binary-tree DP returns an exact global optimum in `≤ 4 n · 2^{8k}` DP transitions, yielding polynomial work `O(n^{1 + 8 c})` when `k ≤ c log₂ n` | `LSet`, `SSet`, `RSet`, `validPartitions`, `validSplits`, `dpDecompMin`/`Max` | Works for all `n` (not just powers of 2) via length-1/2 base cases; exact cardinality bounds matching Figure 3 | `GENERALIZES` |
| Lemma 3 (`lem:presort_local`, `main.tex:642-680`) | `dpLocalMin`, `dpLocalMin_optimal`, `dpLocalMax`, `dpLocalMax_optimal`, `dpLocalWork_le`, `dpLocalWork_poly_of_log`, `dpCyclicTspMin`, `dpCyclicTspMin_optimal` | Any `CLocal c f` (`[AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]`) and `IsKPositionEnhancedMin`/`Max k f` | Prefix-window DP returns an exact global optimum in `≤ n · 2^{2k} (2k+1)^{c+1}` transitions, polynomial for fixed `c` and `k ≤ C log₂ n`; plus exact `k`-position-enhanced cyclic TSP via `≤ min (k+1) n` `1`-local runs | `localStates`, `dpLocalTable`, `dpLocalMin`/`Max`, `dpCyclicTspMin` | Exact transition count proved; handles both minimization and maximization + cyclic TSP | `FAITHFUL` |
| Theorem 3 (`theo:main`, `main.tex:122-125`, `467-705`) | `theo_main_decomp_min`, `theo_main_decomp_max`, `theo_main_cLocal_min`, `theo_main_cLocal_max`, `theo_main_maxAcyclic`, `theo_main_minLinearArrangement`, `theo_main_completionTime`, `theo_main_openTsp`, `theo_main_cyclicTsp`, `theo_main_keywordAuction` | `2 ≤ n`, `α > 0`, `0 < ε < 1/2`, `IsNoisyPredictionModel μ σStar ε q`, `σStar` optimal for `f`, and `Decomposition f` or `CLocal c f` | Explicit randomized adaptive query algorithm making `O(n log n)` queries, polynomial DP + NSWR work, and returning a global optimum of `f` with probability `≥ 1 - n^{-α}` | `decompSolveMinProg`/`MaxProg`, `cLocalSolveMinProg`/`MaxProg`, `cyclicTspSolveProg` | End-to-end instantiation on all five Section-3 problems + `n = 4` joint non-degenerate witnesses (`nondegenerate_joint_witness_maxAcyclic`, `nondegenerate_joint_witness_tsp`) | `FAITHFUL` |
| Proposition 1 (`main.tex:720-722`) | `PermutationCliqueInstance`, `encPermutationClique`, `PermutationClique`, `bpisToPermClique`, `decidableInSubexpTime_threeColoring_of_permutationClique`, `prop_permutationClique_eth` | `hETH : Cslib.Complexity.ETH` (explicit `Prop` hypothesis); zero extra assumptions | Under ETH, `PermutationClique` is not decidable in time `2^{o(t log t)}` (backed by unconditional transfer to `2^{o(|V|)}` `ThreeColoring` via `BipartitePermutationIS`) | Upstream `CslibFrontier` `ETH`, `DecidableInSubexpTime`, `ThreeColoring`, `BipartitePermutationIS`, `ComputableInPolyTime` | Genuine reduction from `BipartitePermutationIS`; never uses `not_ETH`; `t = 4` non-degenerate witness (`nondegenerate_witness_permClique`) | `FAITHFUL` |
| Proposition 2 (`main.tex:730-743`) | `PositionEnhancedPermutationClique`, `PromisePermClique`, `padPermClique`, `decidableInSubexpTime_threeColoring_of_posEnhancedPermClique`, `prop_posEnhancedPermClique_promise_eth`, `prop_posEnhancedPermClique_eth` | `hETH : Cslib.Complexity.ETH`, `c > 0`; matches source verbatim | Under ETH, `(c log₂ t)`-Position-Enhanced Permutation Clique is not solvable in polynomial time (proved in both promise and decision-problem forms via unconditional transfer to `ThreeColoring`) | `SolvableInPolyTimeOn`, `PromisePermClique`, `padPermClique`, `ComputableInPolyTime`, `ETH` | Diagonal padding `t' = 2^{⌈1/c⌉ t + 1}` proved poly-time in unary; `t = 4` witness | `FAITHFUL` |
| Proposition 3 (`prop:hardloc`, `main.tex:751-760`) | `MaxAcyclicInstance`, `encMaxAcyclic`, `MaxAcyclicSubgraph`, `PromiseMAS`, `padMAS`, `vcToMAS`, `decidableInSubexpTime_vertexCover_of_posEnhancedMAS`, `prop_hardloc`, `prop_hardloc_monotone` | `hETH : Cslib.Complexity.ETH`, unbounded `f : ℕ → ℝ` (`Tendsto f atTop atTop`, with monotone unbounded corollary `prop_hardloc_monotone`) | Under ETH, `f(n) log₂ n`-Position-Enhanced Max Acyclic Subgraph is not solvable in polynomial time (backed by unconditional `VertexCover → FeedbackVertexSet → FeedbackArcSet → MaxAcyclicSubgraph` transfer) | Upstream `CslibFrontier` `VertexCover`, `FeedbackVertexSet`, `FeedbackArcSet`, `ETH`, `ComputableInPolyTime` | Avoids circularity in unbounded padding via `decidableInSubexpTime_of_polyTime_pad_family`; `n = 4` witness (`nondegenerate_witness_maxAcyclic`) | `GENERALIZES` |
| Section 4.2 Remark (`main.tex:762`) | `padGraphMLA`, `padMLA_spec`, `shiftPermId`, `restrictShiftPerm`, `isKClose_shiftPermId`, `padCompletionTime_spec` | `n ≤ N`, undirected `G : SimpleGraph (Fin n)` or processing times `p` + precedence `prec` | Adding `N - n` isolated vertices (for MLA) or prepending `N - n` zero-processing-time dummy jobs (for `1\|prec\|∑ C_j`) preserves the exact optimum while admitting an `n`-close optimal ordering | `minLinearArrangementObj`, `completionTimeObj`, `extendPermId`, `restrictPerm`, `shiftPermId` | Exact objective preservation and `IsKClose n` optimality proved | `FAITHFUL` |
| Proposition 4 (`prop:tsphard`, `main.tex:765-772`) | `tspDistFn`, `IsMetricTSPInstance`, `tsp_mem_iff_cyclicTspObj`, `PromiseTSP`, `padTSP`, `hcToMetricTSP`, `decidableInSubexpTime_hamCycle_of_posEnhancedTSP`, `prop_tsphard`, `prop_tsphard_monotone` | `hETH : Cslib.Complexity.ETH`, unbounded `f : ℕ → ℝ` (`Tendsto f atTop atTop`, with monotone unbounded corollary `prop_tsphard_monotone`) | Under ETH, `f(n) log₂ n`-Position-Enhanced Metric TSP is not solvable in polynomial time (backed by unconditional `HamCycle → Metric TSP` transfer and city-`0` cloning `padTSP`) | Upstream `CslibFrontier` `TSPInstance`, `encTSP`, `TSP`, `HamCycle`, `HamCycle.toTSP`, `ETH`, `ComputableInPolyTime` | Exact `TSP ↔ cyclicTspObj` bridge; metric-preserving city-`0` cloning; `n = 4` witness (`nondegenerate_witness_tsp`) | `GENERALIZES` |

## Formalization Notes

- **Element-at-position vs. rank indexing (Theorem 2 & Lemma 1)**: In Lean we represent an ordering
  of `n` elements as `σ : Equiv.Perm (Fin n)` where `σ i` is the element placed at position `i` and
  `σ.symm x` is the position (rank) of element `x`. For a single permutation, `isKClose_symm_iff`
  equates element-index displacement and rank displacement: `∀ i, |σ i - i| ≤ k` holds if and only
  if `∀ x, |σ.symm x - x| ≤ k`. For a pair of permutations `σ` and `π`, however, element-index
  difference `|σ i - π i|` and rank difference `|σ.symm x - π.symm x|` are not equivalent in
  general: under the paper's element-at-position convention, the source statement of Theorem 2
  (`max_i |σ*(i) - π*(i)| ≤ c log n`) fails for arbitrary `σ*` (e.g., if `σ*` places elements `0`
  and `n - 1` adjacently, a flipped comparison can yield `|σ*(0) - π*(0)| = n - 1` with constant
  probability). The formalization therefore repairs Theorem 2 (`nswr_max_displacement_bound`,
  `theorem_log`) to rank displacement `posDisplacement σStar π = max_x |σStar.symm x - π.symm x|`,
  matching Braverman–Mossel Theorem 2.3. The lemma `posDisplacement_le_iff_isKClose` then
  characterizes `posDisplacement σ π ≤ k` as `IsKClose k (π.symm * σ)` (i.e., `π⁻¹ ∘ σ`), and
  accordingly Lemma 1's proof (`lemma_polytime_min`, `lemma_polytime_max`) repairs the source
  proof's `σ* ∘ π*⁻¹` composition to `π.symm * σStar`, so that solving the `k`-position-enhanced
  relabeled objective `τ ↦ f (π * τ)` recovers `σStar = π * (π.symm * σStar)`.
- **Arbitrary `n` in Lemma 2**: The balanced binary-tree dynamic program `dpDecompMin`/`Max`
  handles arbitrary `n : ℕ` (not only powers of two) by using direct length-1 and length-2 base
  cases and strict midpoints `i < s < j` on intervals of length `≥ 3`.
- **Prefix dummy jobs for `1|prec|∑ C_j` (`main.tex:762`)**: Appending zero-processing-time dummy
  jobs at the end of a schedule would contribute `(N - n) ∑ p_j` to `∑ C_j`, whereas prepending
  them at positions `[0, N - n)` (`shiftPermId`) gives every dummy job completion time `0` while
  still guaranteeing `IsKClose n` displacement and exact objective preservation
  (`padCompletionTime_spec`).
- **Genuine unconditional ETH transfers**: Every Section 4 proposition is proved by an
  unconditional complexity reduction from polynomial-time position-enhanced solvability to a
  `2^{o(·)}`-time algorithm for `ThreeColoring`, `VertexCover`, or `HamCycle`, composed with the
  upstream `CslibFrontier` ETH lower bounds (`ETH.not_decidableInSubexpTime_ThreeColoring_vertices`,
  `ETH.not_decidableInSubexpTime_VertexCover`, `ETH.not_decidableInSubexpTime_HamCycle`).

## Upstream Libraries Reused

- **`Mathlib`**: `Equiv.Perm`, `SimpleGraph`, `WithTop ℕ`, `MeasureTheory` / `ProbabilityTheory`
  (`iIndepFun`, `Measure.prod`, `Measure.real`), `Real.log` / `Real.logb`, `Filter.Tendsto`.
- **`Cslib` & `CslibFrontier`**: `Cslib.PolynomiallyBounded`, `Turing.MultiTapeTM.ComputableInPolyTime`,
  `Cslib.Complexity.ETH`, `DecidableInExpTime`, `DecidableInSubexpTime`, `P`, `Graph`,
  `ThreeColoring`, `BipartitePermutationIS`, `VertexCover`, `FeedbackVertexSet`,
  `FeedbackArcSet`, `HamCycle`, `TSPInstance`, `encTSP`, `TSP`, `HamCycle.toTSP`, and their
  polynomial-time Karp / ETH reductions.
