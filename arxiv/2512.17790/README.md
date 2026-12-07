# A Linear Upper Bound for Zero-Sum Ramsey Numbers of Bounded Degree Graphs (`arXiv:2512.17790v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A linear upper bound for zero-sum Ramsey numbers of bounded degree graphs*
- **Author(s)**: Jasmin Katz, Xiaopan Lian, Alexandru Malekshahian, Andrey Shapiro
- **Copyright**: Copyright © 2026 Jasmin Katz, Xiaopan Lian, Alexandru Malekshahian, Andrey Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17790 (`arXiv:2512.17790v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, algorithms, and theorems of `boosted__degree.tex` (`arXiv:2512.17790v2`) in Lean 4 inside `namespace Papers.arxiv_2512_17790`. Every declaration in `Papers.arxiv_2512_17790` and all imported `PaperLib` combinatorics and finite abelian group prerequisites are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms.

In particular, the cited Chvátal–Rödl–Szemerédi–Trotter linear Ramsey theorem for bounded-degree graphs (Theorem 1.3), together with the canonical definitions of zero-sum Ramsey numbers, ordered non-abelian zero-sum Ramsey numbers, graph degeneracy, Kneser's addition theorem, and finite abelian group structure/exponent bounds, are proved unconditionally in `PaperLib` and reused directly.

- **Main theorem (Theorem 1.2)**: `Papers.arxiv_2512_17790.main_theorem` (and its `maxDegree ≤ Δ` arrow-relation and edge-count forms `exists_linear_isZeroSumRamsey_maxDegree`, `exists_linear_zeroSumRamseyNumber_maxDegree`, `exists_linear_zeroSumRamseyNumber_edgeSet_of_no_isolated`) proves unconditionally under standard Lean axioms that for every `Δ : ℕ`, there exists `C > 0` such that `zeroSumRamseyNumber G Γ₀ ≤ C * Fintype.card W` whenever `G.maxDegree ≤ Δ` and `|Γ₀| ∣ |E(G)|`.
- **Source repairs**: Four local statement/proof discrepancies in intermediate steps are accompanied by explicit machine-checked counterexamples and sharp repairs preserving all downstream proofs; see `## Formalization Notes` below.
- **Open conjecture and problem in Section 11**: Conjecture 1 (`SimpleGraph.DegenerateZeroSumLinearConjecture`) and Problem 2 (`SimpleGraph.BoundedDegreeOrderedZeroSumProblem`) are stated canonically in `PaperLib.Combinatorics.Ramsey.ZeroSum`; Section 11's verified special cases—bounded-degree graphs in `boundedDegree_degenerateZeroSum` and commutative finite groups in `abelian_orderedZeroSum_linear`—are proved unconditionally in `Main.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.DegenerateZeroSumLinearConjecture` (Conjecture 1, `PaperLib.Combinatorics.Ramsey.ZeroSum`) and `SimpleGraph.BoundedDegreeOrderedZeroSumProblem` (Problem 2, `PaperLib.Combinatorics.Ramsey.ZeroSum`) are defined canonically as `Prop` predicates; their verified special cases (`boundedDegree_degenerateZeroSum` and `abelian_orderedZeroSum_linear`) are proved unconditionally.

## Module Architecture

Root export module: [`Papers/arxiv-2512.17790.lean`](Papers/arxiv_2512_17790/).

### Paper-Specific Modules (`Papers/arxiv_2512_17790/`)

| Module | Source sections | Role |
| :--- | :--- | :--- |
| [`AlgebraBasics.lean`](Papers/arxiv_2512_17790/AlgebraBasics.lean) | §3, Appendix A | Primary & invariant-factor decompositions, Kneser coset disjunction, sumset criterion, `ψ(H, H')` subgroup lift, torsion-rank bound |
| [`Blueprints.lean`](Papers/arxiv_2512_17790/Blueprints.lean) | §4 | `Blueprint`, `BlueprintPair`, types `(d₁, d₂, m)`, `alpha` & `beta`, `edgeDegreeGcd`, `nonBlueprintParts` |
| [`BlueprintGreedy.lean`](Papers/arxiv_2512_17790/BlueprintGreedy.lean) | §4 | Most common degree-gcd selection, maximal non-overlapping pair pool, greedy auxiliary-vertex grouping |
| [`BlueprintPartition.lean`](Papers/arxiv_2512_17790/BlueprintPartition.lean) | §4 | Repaired Proposition 4.2 (`exists_blueprint_pool_and_partition`) and counterexamples at `Δ = 1` and `e(G) = 6` |
| [`Gadgets.lean`](Papers/arxiv_2512_17790/Gadgets.lean) | §5 | `Gadget`, `StarGadget`, `RealizationFamily`, `⊕` composition, `evalMap`, `evalSet`, `BlueprintRealization` |
| [`WellBehaved.lean`](Papers/arxiv_2512_17790/WellBehaved.lean) | §6.1–§6.2 | `WellBehavedTuple` (`κ`-well-behaved coloring), Remark 6.2, Phase 0 minimal tuple, `phase1Pool`/`phase2Pool`, `shiftedEdgeColoring` |
| [`Algorithm.lean`](Papers/arxiv_2512_17790/Algorithm.lean) | §6.3–§6.4 | `phase2PoolAfter`, `FinderRun`/`FinderResult` (`Realization-Finder`), `AlgoRun` (`Embedding-Algorithm`), `CompleteEmbeddingOutput`, Theorem 6.4 |
| [`PhaseCommon.lean`](Papers/arxiv_2512_17790/PhaseCommon.lean) | §9 | Failed realization to no-gadget reduction (Lemma 9.1) and repaired color extraction (Lemma 9.2) |
| [`Counts.lean`](Papers/arxiv_2512_17790/Counts.lean) | §7–§8 | Counterexample at `20Δ⁷ ≤ n`, non-emptiness of `K_i` (Theorem 7.1), vertex-step/jump bounds (Lemma 8.1, Corollary 8.2), `8Δ²n` bound (Theorem 8.3) |
| [`PhaseOne.lean`](Papers/arxiv_2512_17790/PhaseOne.lean) | §9.1 | `phase1Threshold` and Phase 1 blueprint realization (Section 9.1) |
| [`PhaseTwo.lean`](Papers/arxiv_2512_17790/PhaseTwo.lean) | §9.2 | Counterexample for unrepaired `R_size` branch (Definition 6.1 (iii)), cross-class shifts, torsion & affine correctness, Phase 2 realization (Section 9.2) |
| [`Main.lean`](Papers/arxiv_2512_17790/Main.lean) | §1, §6.3, §9, §10 | Recursive termination, normalized `|Γ₀| = e(G)` theorem, `main_theorem`, §1 examples/obstructions, §10 subcases |

### Shared Foundations Used (`PaperLib/`)

- `PaperLib.Combinatorics.Ramsey.ZeroSumRamsey`: `SimpleGraph.IsZeroSumEmbedding`, `SimpleGraph.IsZeroSumRamsey`, `SimpleGraph.zeroSumRamseyNumber`, host monotonicity, target isomorphism invariance, exponent divisibility finiteness, and multicolor upper comparison.
- `PaperLib.Combinatorics.Ramsey.ZeroSum`: `SimpleGraph.EdgeLabeling.edgeSum`, `SimpleGraph.Copy.edgeSum`, homomorphism monotonicity, cardinality-divisibility criteria, isolated-vertex reduction, `2K₂`/`C₄` non-monotonicity, cyclic/exponent obstructions, `SimpleGraph.DegenerateZeroSumLinearConjecture`, `SimpleGraph.IsOrderedZeroSumRamsey`, `SimpleGraph.orderedZeroSumRamseyNumber`, and `SimpleGraph.BoundedDegreeOrderedZeroSumProblem`.
- `PaperLib.Combinatorics.Ramsey.BoundedDegreeLinear`: Chvátal–Rödl–Szemerédi–Trotter linear Ramsey theorem for bounded-degree graphs (`SimpleGraph.exists_linear_isEdgeRamsey_maxDegree`, `SimpleGraph.exists_linear_edgeRamseyNumber_maxDegree`).
- `PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows`: `SimpleGraph.IsEdgeRamsey` and `SimpleGraph.edgeRamseyNumber`.
- `PaperLib.Combinatorics.SimpleGraph.Degeneracy`: `SimpleGraph.IsSubgraphDegenerate` and `SimpleGraph.isSubgraphDegenerate_maxDegree`.
- `PaperLib.Combinatorics.Additive.Kneser`: `Finset.kneser_add` and `Finset.card_add_card_le_card_add_add_natCard_stabilizer`.
- `PaperLib.GroupTheory.FiniteAbelian.{InvariantFactors,SubgroupExponents}`: finite abelian decompositions and the torsion/rank generation inequality `AddCommGroup.natCard_closure_mul_card_ker_nsmul_le`.

## Source Correspondence

All compiled items from `boosted__degree.tex` (`arXiv:2512.17790v2`) up to `\end{document}`:

| Source item (`boosted__degree.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| §1 Definition 1.1 of $R(G, \Gamma)$ (`L218`) | `SimpleGraph.IsZeroSumRamsey`, `SimpleGraph.zeroSumRamseyNumber` | Shared carriers in `PaperLib.Combinatorics.Ramsey.ZeroSumRamsey` (bridged in `ZeroSum`) |
| §1 Monochromatic & $\mathbb{Z}_d$ criteria (`L221`) | `monochromatic_obstruction_nsmul_ne_zero`, `zeroSumRamsey_zmod_necessary_and_sufficient` | General exponent condition vs cyclic order |
| §1 Non-monotonicity example (`L229`) | `nonmonotone_zeroSumRamsey_c4_matching` | Verifies $2K_2 \sqsubseteq C_4$, $R(C_4, \mathbb{Z}_2) = 4 < 5 = R(2K_2, \mathbb{Z}_2)$ |
| Theorem 1.2 (`L232`) | `main_theorem`, `exists_linear_isZeroSumRamsey_maxDegree`, `exists_linear_zeroSumRamseyNumber_maxDegree`, `exists_linear_zeroSumRamseyNumber_edgeSet_of_no_isolated` | Formalized for all `Δ : ℕ` (generalizing `Δ ≥ 1`) |
| Theorem 1.3 (`L242`) | `SimpleGraph.exists_linear_isEdgeRamsey_maxDegree`, `SimpleGraph.exists_linear_edgeRamseyNumber_maxDegree` | CRST theorem proved unconditionally in `PaperLib` |
| Theorem 3.1 (`L317`) | `primaryComponent_antitone_zmod_pow`, `fundamental_theorem_primary_decomposition`, `invariant_factor_decomposition` | Both primary and invariant-factor forms |
| Theorem 3.2 (`L338`) | `kneser_coset_or_card_le`, `card_lt_natCard_of_no_coset` | Coset/expansion dichotomy and iterative consequences |
| Sumset criterion (`§3`) | `sumset_coset_eq_univ` | Full-group generation from a coset and quotient-covering set |
| Definition 4.1 (`L355`) | `Blueprint`, `BlueprintPair`, `BlueprintPair.NonOverlapping` | Blueprints, pairs, free/fixed vertices, types `(d₁, d₂, m)` |
| Equations `(2)` & `(4)` (`L466`, `L476`) | `nonBlueprintParts`, `alpha`, `beta` | Non-blueprint parts and `α = 10Δ⁶`, `β = 20Δ⁶` |
| Proposition 4.2 (`L482`) | `exists_blueprint_pool_and_partition`, `parts_eq_nonBlueprintParts_union` | Repaired under `2 ≤ Δ`, `20Δ⁷ ≤ e(G)`, `u ≠ v`; see `## Formalization Notes` |
| Definition 5.1, Equation `(5)` (`L499`, `L506`) | `Gadget`, `StarGadget`, `gadgetEval` | Both `(d₁, d₂, m, λ)`-gadgets and `(d, λ)`-star gadgets |
| Definition 5.2, condition (1) (`L688`, `L692`) | `BlueprintRealization`, `RealizationFamily` | Realization maps and bundle cardinalities |
| Remark 5.3 (`L733`) | `RealizationFamily.oplus`, `evalSetSub_oplus`, `evalSet_oplus` | Affine edge-sum additivity under family composition |
| Definition 6.1 (i)–(iii) (`L745`) | `WellBehavedTuple`, `c_correct`, `T_order`, `R_size` | Repaired in `R_size`; see `## Formalization Notes` |
| Remark 6.2 (`L796`) | `exists_wellBehavedTuple_card_T_mul_le` | Normalize so `|T| * |Γ| ≤ |Γ₀|` |
| §6.2 Phase 0 (`L813`, `L817`) | `initialWellBehavedTuple`, `exists_min_wellBehavedTuple`, `shiftedEdgeColoring` | Minimal well-behaved tuple and shifted edge coloring |
| Remark 6.3 (`L825`) | `phase1Pool`, `phase2Pool`, `card_phase1Pool_ge`, `card_phase2Pool_ge` | Sharp non-strict inequalities |
| `Embedding-Algorithm`, `Realization-Finder` (`L845`, `L881`) | `liftSubgroup` (`ψ`), `FinderState`, `FinderRun`, `FinderResult`, `AlgoPhaseState`, `AlgoRun` | Exact state-transition models of both algorithms |
| §6.3 Theorem 6.4 (`L910`) | `exists_zeroSum_copy_of_completeEmbeddingOutput`, `exists_zeroSum_copy_of_algoRun`, `exists_zeroSum_copy_of_card_eq_card_edgeSet` | Full zero-sum extraction and termination proof |
| Theorem 7.1 (`L971`) | `AlgoRun.finder_K_nonempty`, `AlgoRun.K_nonempty` | Repaired with `200Δ⁹ ≤ n`; see `## Formalization Notes` |
| Lemma 8.1 (`L1010`) | `finderResult_card_R_sub_le_phase1`, `finderResult_card_R_sub_le_phase2`, `AlgoRun.phase1_card_R_sub_le`, `AlgoRun.phase2_card_R_sub_le` | Repaired in Phase 1 step cost; see `## Formalization Notes` |
| Corollary 8.2 (`L1024`) | `AlgoRun.phase1_card_R_sub_le`, `AlgoRun.phase2_card_R_sub_le` | Telescoped multi-step vertex-loss bounds |
| Theorem 8.3 (`L1035`) | `AlgoRun.eight_mul_sq_card_le_R`, `AlgoRun.eight_mul_sq_card_le_effPool`, `AlgoRun.eight_mul_sq_card_le_finder_R` | `8Δ²n ≤ |Rᵢ|` throughout execution |
| Lemma 9.1 (`L1067`) | `no_gadget_of_no_blueprintRealization`, `no_gadgets_of_no_blueprintRealization` | Absence of `(d, λ)`, `(d', λ)`, `(d, d', m, λ)` gadgets |
| Lemma 9.2 (`L1102`) | `exists_phase_coloring_of_no_gadgets` | Repaired for `m ≥ 1` and matching deletion; see `## Formalization Notes` |
| §9.1 Phase 1 (`L1153`) | `phase1Threshold`, `nonempty_blueprintRealization_phase1` | Realization at multiplicity `β` in effective Phase 1 |
| Lemma 9.3 (`L1179`), Appendix A | `card_closure_mul_torsion_le`, `natCard_sup_closure_mul_card_ker_nsmul_le`, `subgroup_zmod_prime_pow_le`, `rank_eq_length_invariantFactors_of_addEquiv` | Torsion-element vs generated-subgroup bound proved in full |
| §9.2 Phase 2 (`L1220`), Lemmas 9.5–9.7 | `phase2_cross_shift`, `phase2_order_bound`, `phase2_c_correct`, `nonempty_blueprintRealization_phase2` | Phase 2 realization at multiplicity `2` |
| §10 Conjecture 1 | `SimpleGraph.DegenerateZeroSumLinearConjecture`, `boundedDegree_degenerateZeroSum` | Open conjecture `Prop` + unconditional bounded-degree case |
| §10 Problem 2 | `SimpleGraph.BoundedDegreeOrderedZeroSumProblem`, `abelian_orderedZeroSum_linear` | Open problem `Prop` + unconditional commutative case |

Schematic TikZ figures in `boosted__degree.tex` (Figures 1–8) illustrate definitions and constructions formalized in `Blueprints.lean`, `Gadgets.lean`, `WellBehaved.lean`, and `PhaseTwo.lean`.

## Formalization Notes

Every statement and proof discrepancy identified while formalizing `boosted__degree.tex` (`arXiv:2512.17790v2`) is local to an intermediate step: machine-checked counterexamples confirm the missing hypotheses or weakened bounds on the literal unamended statements under standard Lean axioms, and sharp repairs preserve all downstream claims through `Papers.arxiv_2512_17790.main_theorem` (Theorem 1.2).

### 1. Lower bounds and `u ≠ v` guard in Proposition 4.2 (`boosted__degree.tex:452-491`, `arXiv:2512.17790v2`)

- **Source location**: `boosted__degree.tex:452-491` (Proposition 4.2 and its preceding greedy count).
- **Statement discrepancies**:
  1. Proposition 4.2 (`boosted__degree.tex:482-491`) is stated without requiring `Δ ≥ 2` or a lower bound on `e(G)`. When `Δ = 1`, `K₂` (`⊤ : SimpleGraph (Fin 2)`) has maximum degree `1` and `e(G) = 1`, yet every partition of `V(K₂)` has a part of cardinality at least `1 = Δ²`, refuting condition `(v)` (`|π| < Δ²`).
  2. Even for `Δ = 3`, the 6-vertex graph consisting of a triangle with three pendant edges (`v = 6`, `e(G) = 6`, most common edge degree-gcd `κ' = 3`, `κ = 3`) satisfies all literal standing and local hypotheses of Proposition 4.2, yet admits no nonempty pool `K` satisfying the degree-gcd, part-sum divisibility, and disjointness conditions `(i)`–`(iv)` simultaneously.
  3. Condition `(iv)` (`boosted__degree.tex:488`) asserts `π_u ∩ π_v = ∅` for vertices `u, v` of blueprint pairs in `K` without explicitly noting `u ≠ v`.
  4. In the greedy count (`boosted__degree.tex:454`), `(n/(2Δ⁴) - 2Δ³) / (2Δ²)` equals `(n - 4Δ⁷) / (4Δ⁶)` rather than `(n - 2Δ⁷) / (4Δ⁶)`, giving `|K| ≥ n/(5Δ⁶)` once `n ≥ 20Δ⁷` (rather than `n ≥ 10Δ⁷`).
- **Counterexamples**:
  - `Papers.arxiv_2512_17790.erratum_delta_one_counterexample` (`BlueprintPartition.lean`) witnesses the failure at `Δ = 1` on `⊤ : SimpleGraph (Fin 2)`.
  - `Papers.arxiv_2512_17790.erratum_small_graph_counterexample` (`BlueprintPartition.lean`) proves no `(K, P0)` satisfies `(i)`–`(iv)` on `Papers.arxiv_2512_17790.triangleWithPendants` (`maxDegree = 3`, `e(G) = 6`, `κ = 3`).
- **Repair**: `Papers.arxiv_2512_17790.exists_blueprint_pool_and_partition` assumes `2 ≤ Δ` and `20 * Δ ^ 7 ≤ Fintype.card G.edgeSet` (which holds whenever `e(G) ≥ 200 * Δ⁹`, while smaller graphs are handled in `main_theorem` via the Chvátal–Rödl–Szemerédi–Trotter theorem) and explicitly includes `u ≠ v` in condition `(iv)`.

### 2. Missing `- 6Δ²(n/|Γ|)` term in the `|Γ| ≥ n/α` branch of Definition 6.1 (iii) (`boosted__degree.tex:751-753`, `arXiv:2512.17790v2`)

- **Source location**: `boosted__degree.tex:751-753` (Definition 6.1, condition (iii)) and the Phase 2 size estimate (`Section 9.2`).
- **Discrepancy**: In Definition 6.1 (iii), the `|Γ| ≥ n/α` branch omits `- 6Δ²(n/|Γ|)` while the `|Γ| < n/α` branch subtracts it. In Phase 2 (`Section 9.2`), when the initial tuple satisfies `|Γ| ≥ n/α` (`|R| ≥ |R₀| - 14Δ³(n - |Γ|)`), Phase 0 preserves `|Γ| ≥ n/α` and runs Phase 1 until reaching a subgroup `H' < Γ` whose quotient has `|Γ/H'| < n/α`, where the Phase 1 to Phase 2 pool reset drops up to `2Δ²|T|` vertices; however, if `|H'| ≥ n/α` (even though `|Γ/H'| < n/α`), then the new tuple `(I, H', T', C', s')` must satisfy the `|H'| ≥ n/α` branch, which without `- 6Δ²(n/|H'|)` fails for concrete valid parameters because Phase 0/Phase 2 loses `6Δ²(n/|Γ|)` vertices from small color classes while only gaining `7Δ³|Γ| - 14Δ³|H'|`.
- **Counterexample**: `Papers.arxiv_2512_17790.erratum_R_size_if_branch_counterexample` (`PhaseTwo.lean`) verifies explicit integers `Δ = 128`, `n = 5 * 2⁷¹`, `|R₀| = 2⁹⁵`, `|Γ| = 2²⁹ ≥ n/α`, and `|H'| = 2²⁸ ≥ n/α` with `2|H'| ≤ |Γ|` (`|Γ/H'| = 2 < n/α`) for which the resulting pool cardinality falls strictly below `|R₀| - 14Δ³(n - |H'|)`.
- **Repair**: `Papers.arxiv_2512_17790.WellBehavedTuple.R_size` (`WellBehaved.lean`) includes `- 6 * Δ² * (n / |Γ|)` in both branches of the lower bound. This keeps the Phase 0/Phase 1/Phase 2 invariant closed and suffices for the Phase 1 and Phase 2 vertex counts (`PhaseOne.lean`, `PhaseTwo.lean`, `Counts.lean`).

### 3. Lower bound `20Δ⁷ ≤ n` insufficient for Theorem 7.1 (`boosted__degree.tex:1002-1003`, `arXiv:2512.17790v2`)

- **Source location**: `boosted__degree.tex:1002-1003` (proof of Theorem 7.1).
- **Discrepancy**: The inequality `n/(β - 1) + n/α + log₂(n) < 2n/α` used to ensure `K_{l+1} ≠ ∅` requires `3α log₂(n) < n`, i.e., `30Δ⁶ log₂(n) < n`. This fails near `n = 20Δ⁷` (e.g., at `Δ = 2`, `20Δ⁷ = 2560`, where `α = 640`, `β = 1280`, `log₂(2560) = 11`, and `n/(β - 1) + n/α + log₂(n) > 2n/α`).
- **Counterexample**: `Papers.arxiv_2512_17790.erratum_K_size_ineq_counterexample` (`Counts.lean`) checks `Δ = 2`, `n = 2560` directly.
- **Repair**: Increasing the large-graph threshold in the main reduction from `20Δ⁷ ≤ n` to `200Δ⁹ ≤ n` (`Papers.arxiv_2512_17790.log2_mul_pow6_lt_of_ge`, `Papers.arxiv_2512_17790.kSize_sum_lt_of_ge`, `Papers.arxiv_2512_17790.AlgoRun.K_nonempty` in `Counts.lean`) makes `30Δ⁶ log₂(n) < n` hold cleanly for all `Δ ≥ 2`, while graphs with `e(G) < 200Δ⁹` are covered by the bounded-degree multicolor Ramsey theorem (`SimpleGraph.exists_linear_isEdgeRamsey_maxDegree`) in `Main.lean`.

### 4. Star-overlap and matching-deletion guards in Lemma 9.2 (`boosted__degree.tex:1102-1151`) and Phase 1 slack in Lemma 8.1 (`boosted__degree.tex:1016-1021`, `arXiv:2512.17790v2`)

- **Source locations**: `boosted__degree.tex:1102-1151` (Lemma 9.2) and `boosted__degree.tex:1016-1021` (Lemma 8.1).
- **Proof-step refinements**:
  1. *Self-overlapping star argument for `m ≥ 1` (`boosted__degree.tex:1115-1140`)*: In the proof of Lemma 9.2, `w'` is tested in `c(Uw'v_i)` and `c(u_iw'V)`, where `U` has size `d - 1` and `V` has size `d' - 1`. In the algebraic elimination on lines `1132-1136`, subtracting `c(w'U)` and `(d - 1) · c(w'V)` cancels star terms with centers in `M = U ∩ V` using `d' - 1` star sums centered outside `V` plus `d - 1` star sums centered outside `U`, which in the case `m ≥ 1` leaves `U \ M` and `V \ M` rather than all `d - 1` vertices of `U` unless `w'` avoids overlapping `U` or `V` differently. In `Papers.arxiv_2512_17790.exists_phase_coloring_of_no_gadgets` (`PhaseCommon.lean`), we fix an auxiliary `(d - 1)`-element set `A ⊆ X \ M` (chosen inside `D₁ ∪ D₂` when `|D₁ ∪ D₂| ≥ d - 1` and otherwise completed in `X \ M`) together with three star filters at `w`, keeping the total number of `(λ - 1)`-way pigeonhole branchings at `≤ d + d'` while cleanly proving `d · c(ww')` and `d' · c(ww')` constancy for all `m ≥ 0`.
  2. *Edge coloring on pairs `x ≠ y` (`boosted__degree.tex:1148-1150`)*: Since avoiding a `(d, d', m, λ)`-gadget prevents finding `λ` distinct values on *vertex-disjoint* pairs `(x, y)` (specifically `|X₁|, |X₂| ≤ λ` with `X₁ ∩ X₂ = ∅`), restricting `(x, y)` arbitrarily in `I` can hit pairs that fail to extend to disjoint `X₁, X₂`. Deleting a maximal vertex-disjoint matching `M₀` of at most `λ - 1` pairs witnessing distinct colors leaves a subset `I' = I \ V(M₀)` of size `|I'| ≥ |X| / (λ - 1)^{d + d'} - (d + d') - 2(λ - 1)` where `c(UxyV)` takes at most `λ - 1` values across all `x ≠ y ∈ I'`. Both Phase 1 and Phase 2 vertex budgets easily absorb the extra `2(λ - 1)` term (`PhaseOne.lean`, `PhaseTwo.lean`).
  3. *Phase 1 discard bound in Lemma 8.1 (`boosted__degree.tex:1018-1021`)*: The proof of Lemma 8.1 assumes at most `|Γᵢ|(1 - 1/|Hᵢ|)/(λ - 1)` blueprint pairs are used, whereas Theorem 7.1 yields `(p - 1)(λ - 1) + 1 ≤ |Γᵢ|(1 - 1/|Hᵢ|)` (`FinderResult.card_usedPairs_bound` in `Algorithm.lean`). In Phase 1 (`λ = β = 20Δ⁶`), the `+1` final step multiplied by the general multi-color discard estimate `(2Δ² - 1)(2β + 2Δ)` exceeds `7Δ³`. Because `C ≡ 0` is constant on `R₁` in Phase 1, at most `2Δ² - 1` vertices can be discarded per gadget (`Counts.lean`, `finderResult_card_R_sub_le_phase1`), giving a per-step cost `≤ 3(β - 1)` and `≤ 60Δ⁶` and preserving `7Δ³(|Γᵢ| - |Γᵢ|/|Hᵢ|)` unconditionally in both phases.

### 5. Minor Editorial and Scope Notes

- **Remark 6.3 (`boosted__degree.tex:825-830`)**: States strict inequalities `|R₁| > |R|/|T|` (Phase 1) and `|R₁| > |R| - 2Δ²|T|` (Phase 2). In fact equality holds when all color classes in `T` have equal cardinality in Phase 1, or when `R` and `T` are empty in Phase 2; `card_phase1Pool_ge` and `card_phase2Pool_ge` (`WellBehaved.lean`) prove the sharp non-strict inequalities `≥`, which suffice everywhere downstream.
- **Notation typo (`boosted__degree.tex:256`)**: Writes `E(R) = {{x, y} : x, y ∈ R'}` (`R'` for `R`); formalized as `SimpleGraph.TopEdgeLabeling R Γ`.
- **Theorem 1.2 hypotheses (`boosted__degree.tex:232-238`)**: Theorem 1.2 states `Δ` positive (`Δ ≥ 1`); `Papers.arxiv_2512_17790.main_theorem` holds for all `Δ : ℕ` (including `Δ = 0`) by internally normalizing `Δ' = max Δ 2`.
- **Section 10 open problems (`boosted__degree.tex`)**: Conjecture 1 (bounded-degeneracy linear zero-sum Ramsey) and Problem 2 (non-abelian ordered zero-sum Ramsey) are stated in `boosted__degree.tex` with upper bound `≤ C · n` (`n = e(G)`) under Section 1's convention that `G` has no isolated vertices (`boosted__degree.tex:238`; on general graphs with isolated vertices, `R ≥ v(G)` even when `n = 0` or `v(G) ≫ n`). `SimpleGraph.DegenerateZeroSumLinearConjecture` and `SimpleGraph.BoundedDegreeOrderedZeroSumProblem` in `PaperLib.Combinatorics.Ramsey.ZeroSum` state the sharp general bound `≤ C * |V(H)|` (also permitting `|M| ∣ e(H)` and all `Δ : ℕ`), matching Theorem 1.2; `Main.lean` proves unconditionally the bounded-degree specialization (`boundedDegree_degenerateZeroSum`) and commutative specialization (`abelian_orderedZeroSum_linear`).

## Verification

- All Lean modules in `Papers.arxiv_2512_17790` and their `PaperLib` dependencies compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- See `## Formalization Notes` above for detailed formalization notes and machine-checked counterexamples.
