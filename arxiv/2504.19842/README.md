# Near-Optimal Minimum Cuts in Hypergraphs at Scale (`arXiv:2504.19842`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes in Lean 4 the mathematical definitions, exact hypergraph minimum-cut
reduction rules, binary integer linear programming (BIP) formulation, absorption-clustering /
clique-expansion equivalence, Algorithm 1 (`HeiCut`) exact-mode invariant, `(k, 2)`-core
decomposition, and `Trimmer` `k`-trimmed certificate results from:

- Adil Chhabra, Christian Schulz, Bora Uçar, and Loris Wilwert,
  *Near-Optimal Minimum Cuts in Hypergraphs at Scale*, `arXiv:2504.19842` (2025).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, built directly on canonical `MultiHypergraph` and hypergraph cut definitions
from `PaperLib.Combinatorics.Hypergraph.MultiHypergraph` and
`PaperLib.Combinatorics.Hypergraph.Cut`. Sections 4–5 of the paper evaluate C++ implementations
experimentally on benchmark suites; those empirical measurements are computational experiments
rather than mathematical theorems, while the mathematical constructions appearing in Section 4
(`(k, 2)`-core) and Appendix A (`Trimmer`) are formalized in full.

## Source & Attribution

- **Title**: *Near-Optimal Minimum Cuts in Hypergraphs at Scale*
- **Author(s)**: Adil Chhabra, Christian Schulz, Bora Uçar, Loris Wilwert
- **Copyright**: Copyright © 2025 Adil Chhabra, Christian Schulz, Bora Uçar, Loris Wilwert
- **Source**: https://arxiv.org/abs/2504.19842 (`arXiv:2504.19842v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Main Results

All declarations live in `namespace Papers.arxiv_2504_19842`:

| Module | Source Reference (`main.tex`) | Key Definitions & Theorems |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1, Eq. (1) (`126–157`) | `weightedDegree`, `minWeightedDegree`, `IsNonTrivialCut`, `minCut`, `contractSet`, `contractEdge`, `IsConnectedEdgePath`, `minCut_le_minWeightedDegree`, `safeContraction_minCut`, `exactContraction_minCut`, `exists_isConnectedEdgePath_iff_vertReachable` |
| `ExactReductions.lean` | §3.1 Rules 1–4 (`218–248`) | `applySingletonRule`, `singletonRule_minCut_eq`, `heavyEdge_contract_minCut`, `heavyEdge_batch_contract_minCut`, `hyperedgeOverlap`, `heavyOverlap_contract_minCut`, `heavyOverlap_batch_contract_minCut`, `NoEscapeEdgePath`, `nestedSubstructure_preserves_minCut` |
| `GraphReductions.lean` | §3.1 Rules 5–7 (`249–278`) | `imbalancedVertex_single_contract_minCut`, `imbalancedVertex_strict_batch_contract_minCut`, `imbalancedTriangle_single_contract_minCut`, `imbalancedTriangle_strict_batch_contract_minCut`, `imbalancedTriangle_matching_contract_minCut`, `heavyNeighborhood_contract_minCut`, `heavyNeighborhood_batch_contract_minCut` |
| `BIPAndPipeline.lean` | §2.2, §3 Alg. 1, §3.2 Eq. (2)–(3), §3.3 Eq. (4), §4, App. A (`165–200`, `280–322`, `347`, `493–532`) | `IsBIPFeasible`, `bipOpt_eq_minCut`, `lpRelaxOpt_eq_zero`, `cliqueEdgeWeight`, `absorptionScore_eq_cliqueExpansion_sum`, `absorptionScoreLoopless_eq_cliqueExpansion_sum`, `absorptionScore_eq_loopless_add_selfLoop`, `sum_cliqueEdgeWeight_eq_weightedDegree`, `HeiCutInvariant`, `HeiCutExactStep`, `heiCutInvariant_rtc`, `heiCut_termination_exact`, `IsWeakSubhypergraph`, `restrictVerts`, `kTwoCore`, `isWeakSubhypergraph_kTwoCoreStep`, `isSubhypergraph_kTwoCoreStep`, `isWeakSubhypergraph_kTwoCore_self`, `isSubhypergraph_kTwoCore_self`, `kTwoCore_spec`, `isWeakSubhypergraph_kTwoCore_of_hasMinDegree`, `isSubhypergraph_kTwoCore_of_hasMinDegree`, `kTwoCore_pinRemoval_witness`, `IsKTrimmedCertificate`, `isKTrimmedCertificate_minCut_eq`, `trimmer_doubling_terminates`, `card_backwardEdges_union_le` |
| `Counterexamples.lean` | §3, §3.1, Fig. 2, §3.3 (`188–196`, `230–278`, `315–319`) | `heavyEdge_bound_tight_increase_witness`, `heicut_singleEdge_collapse_witness`, `nestedSubstructure_spanning_edge_counterexample`, `imbalancedVertex_nonstrict_simultaneous_counterexample`, `imbalancedTriangle_disjunction_counterexample`, `absorptionScore_selfLoop_argmax_witness`, `intended_domain_joint_nonvacuity_witness` |

### Upstream `PaperLib` Reuse

- `MultiHypergraph`, `MultiHypergraph.deleteEdges`, `MultiHypergraph.induce`,
  `MultiHypergraph.contract`, `MultiHypergraph.IsSubhypergraph`, `MultiHypergraph.HasMinDegree`,
  `MultiHypergraph.incEdges`, `MultiHypergraph.degree`, `MultiHypergraph.VertReachable`
  (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`).
- `MultiHypergraph.cutEdges`, `MultiHypergraph.cutVal`, `MultiHypergraph.cutCard`,
  `MultiHypergraph.optKCutVal`, `MultiHypergraph.IsKPartition`, `MultiHypergraph.IsTerminalCut`,
  `MultiHypergraph.IsMinTerminalCut` (`PaperLib.Combinatorics.Hypergraph.Cut`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2504.19842`), four
precise mathematical edge cases were identified, witnessed under standard Lean axioms in
`Counterexamples.lean`, and handled with sharp repaired statements:

1. **Reduction Rule 4 (`NestedSubstructure`, `main.tex:242–248`) — spanning hyperedge hypothesis**:
   The statement in `main.tex:242–243` omits the condition `e ⊂ V` (that the enclosing hyperedge
   `e` is a proper subset of `V`). When `e = V`, the complement `V \ e` is empty, so the condition
   that no path in `H \ {e' : e ⊆ e'}` leaves `e` holds vacuously for every strictly nested
   substructure `U ⊂ e`. Contracting `U` can then strictly increase the minimum cut even when all
   edge weights are strictly positive, all hyperedges have size at least `2`, Rules 1–3 are
   inapplicable, and `λ(H) < δ_ω(H)`.
   - **Compiling counterexample**: `Papers.arxiv_2504_19842.nestedSubstructure_spanning_edge_counterexample`
     (6-vertex weighted hypergraph with `λ(H) = 2 < 21 = δ_ω(H)`, `e = V`, `U = {0, 1}`, and
     contracted minimum cut `λ(H') = 21`).
   - **Sharp repair**: Requiring `H.inc e ⊂ H.verts` (more generally, that the reachable closure
     `nestedReachableClosure H e U` is a proper subset of `H.verts`) makes the contraction
     unconditionally exact (`Papers.arxiv_2504_19842.nestedSubstructure_preserves_minCut` and
     `Papers.arxiv_2504_19842.nestedSubstructure_preserves_minCut_of_reachable_ssubset`). The
     formal proof replaces any minimum cut splitting `U` with `C = nestedReachableClosure H e U`,
     noting that edges inside `e` may still connect `U` to `e \ U` without invalidating exactness
     provided `C ⊂ V`.

2. **Reduction Rule 6 (`ImbalancedTriangle`, `main.tex:263–267`) — conjunction vs. disjunction**:
   In `main.tex:265`, the triangle degree inequality for contracting `e_{uv}` in a triangle
   `{u, v, w}` is written as a disjunction:
   `d_ω(u) ≤ 2(ω(e_{uv}) + ω(e_{uw})) or d_ω(v) ≤ 2(ω(e_{uv}) + ω(e_{vw}))`.
   If only the inequality for `u` holds and a minimum cut `A` has `u, w ∈ A` and `v ∉ A`, moving
   `u` across the cut increases the cut by at most `ω(e_{uw})` rather than decreasing it; the
   matching inequality at `v` (as in Padberg–Rinaldi's original criterion) is required to bound
   the alternate shift of `v`.
   - **Compiling counterexample**: `Papers.arxiv_2504_19842.imbalancedTriangle_disjunction_counterexample`
     (4-vertex graph with `λ(H) = 2 < 10 = δ_ω(H)` where `d_ω(0) = 11 < 22 = 2(ω(e_{02}) + ω(e_{01}))`,
     yet contracting `e_{02}` raises the minimum cut to `10`).
   - **Sharp repair**: Requiring the conjunction `d_ω(u) ≤ 2(ω(e_{uv}) + ω(e_{uw}))` **and**
     `d_ω(v) ≤ 2(ω(e_{uv}) + ω(e_{vw}))` recovers exactness both for single contractions
     (`Papers.arxiv_2504_19842.imbalancedTriangle_single_contract_minCut`) and for simultaneous
     contraction of a vertex-disjoint matching as described in `main.tex:278`
     (`Papers.arxiv_2504_19842.imbalancedTriangle_matching_contract_minCut`), as well as
     simultaneous batch contraction when both inequalities are strict
     (`Papers.arxiv_2504_19842.imbalancedTriangle_strict_batch_contract_minCut`).

3. **Algorithm 1 (`HeiCut`, `main.tex:188, 192–198`) — `|V| = 1` / `|E| = 0` boundary and `min(λ̂, λ(H'))` invariant**:
   Line 188 updates `λ̂ ← min(λ̂, δ_ω(H))` unconditionally after contraction, and line 192 checks
   `|E| = 0` before `|V| = 1`. On a single hyperedge of weight `5` on `2` vertices, Rule 2 contracts
   the hypergraph to `|V'| = 1`, `E' = ∅`, and `δ_ω(H') = 0`, which would overwrite `λ̂ = 5` with
   `0` and trigger the `|E| = 0` branch returning `0` instead of `5`. Moreover, whenever the upper
   bound is tight (`λ(H) = λ̂`), bound-dependent rules (Rules 2, 3, 5, 6, 7) can produce
   `λ(H') > λ(H)`, so the exact cut value at termination with `|V'| ≥ 2` is `min(λ̂, λ(H'))`
   (matching the `min(λ̂, BIP(H'))` check).
   - **Compiling witnesses**: `Papers.arxiv_2504_19842.heicut_singleEdge_collapse_witness` and
     `Papers.arxiv_2504_19842.heavyEdge_bound_tight_increase_witness`.
   - **Formalization**: `HeiCutExactStep.updateBound` guards `λ̂ ← min(λ̂, δ_ω(H))` with `2 ≤ #H.verts`,
     and `heiCut_termination_exact` verifies all three termination cases (`#H.verts = 1 → lamHat = λ(H₀)`,
     `2 ≤ #H.verts ∧ H.edges = ∅ → 0 = λ(H₀)`, and `2 ≤ #H.verts → min lamHat (bipOpt H ω) = λ(H₀)`).

4. **Absorption clustering Eq. (4) (`main.tex:315, 319`) — self-loop term**:
   Literal Eq. (4) sums `|e ∩ C_l| · ω(e) / (|e| - 1)` over `e ∈ I(v)`, which includes `v` itself
   when `v ∈ C_l`. This equals clique-expansion label propagation *with* self-loops
   (`absorptionScore_eq_cliqueExpansion_sum`), whereas loopless clique expansion (`main.tex:319`)
   uses `|(e \ {v}) ∩ C_l|` (`absorptionScoreLoopless_eq_cliqueExpansion_sum`). They agree when
   `v ∉ C_l` and differ by `∑_{e ∈ I(v)} ω(e) / (|e| - 1)` when `v ∈ C_l`
   (`absorptionScore_eq_loopless_add_selfLoop`), which can reverse the argmax cluster when starting
   from singleton clusters (`Papers.arxiv_2504_19842.absorptionScore_selfLoop_argmax_witness`).
