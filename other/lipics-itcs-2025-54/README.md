# Partial Minimum Branching Program Size Problem Is ETH-Hard (`lipics-itcs-2025-54`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2025.54`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ludmila Glinskih and Artur Riazanov, *Partial Minimum Branching Program Size Problem Is ETH-Hard* (LIPIcs ITCS 2025), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Partial Minimum Branching Program Size Problem Is ETH-Hard*
- **Author(s)**: Ludmila Glinskih and Artur Riazanov
- **Copyright**: Copyright © Ludmila Glinskih and Artur Riazanov (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2025-54`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2025.54; LIPIcs ITCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All reductions, branching-program structural characterizations, `1-NBP` lower bounds, `(3, 4)-SAT` `NP`-completeness, partial `2-BP` oaBP-extension `NP`-hardness, and `4-BP` constant compression `coNP`-hardness are proved unconditionally under standard Lean axioms. Note that upstream `Cslib.Complexity.CountingNativeEndpoint.not_ETH` refutes `ETH` in this framework, so the `ETH`-conditional lower bounds also hold vacuously as implications from `ETH`; their `2^{O(n)}`-time reductions (`ComputableInTime`) and correctness equivalences are completely unconditional.

## Upstream `CslibFrontier` Declarations Reused

- `CslibFrontier.Computability.BranchingProgram.Basic`: `BranchingProgram`, `BranchingProgram.Nodes`, `BranchingProgram.eval`, `BranchingProgram.const`
- `CslibFrontier.Computability.BranchingProgram.Nondeterministic`: `NBP`, `NBP.IsReadOnce` (`1-NBP`)
- `CslibFrontier.Computability.BranchingProgram.ReadOnceParity`: parity and `1-NBP` lower-bound reduction infrastructure
- `CslibFrontier.Computability.Circuit.Boolean.ReadOnce` & `Support`: `LitFormula`, `LitFormula.toPosFormula`, `EssentialAt`, monotonicity from `posSupport`
- `CslibFrontier.Computability.MCSP.PartialETH`: `ETH`, `PartialMCSP`, `ilangoInstance`, `threeSAT_eth_bpis`, `trivialNoBPInstance`
- `CslibFrontier.Computability.Complexity.Problems.Coloring`: `ThreeColoring`, `ThreeColoring_npHard`
- `CslibFrontier.Computability.Complexity.Problems.ThreeSATThree`: `ThreeSATThree`, `toThreeSATThree`, `computableInPolyTime_toThreeSATThree`
- `CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet`: `BipartitePermutationGraph`, `BipartitePermutationIndependentSet`, `bpisOfColoring`

## Main Theorems

| Paper Statement | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1 & Theorem 9** (ETH-hardness of `PartialMBPSP`) | `theorem1_partialMBPSP_eth`, `theorem9_partialMBPSP_eth_encBinary`, `theorem1_partialMBPSP_eth_tableSize` | `ETHLowerBounds.lean` |
| **Corollary 3 & Corollary 26** (ETH-hardness for `𝒞-MCSP*`: `BP`, `OBDD`, `k-BP`) | `corollary26_collapsesToOaBP_eth`, `theorem1_partialMBPSP_eth_tableSize`, `corollary3_obdd_eth`, `corollary3_readK_eth` | `ETHLowerBounds.lean` |
| **Corollary 4 & Corollary 27** (`1-NBP` lower bounds for total `𝒞-MCSP`) | `corollary27_collapsesToOaBP_oneNBP`, `corollary27_collapsesToOaBP_oneNBP_exp`, `corollary4_mbpsp_oneNBP`, `corollary4_obdd_oneNBP`, `corollary4_readK_oneNBP` | `OneNBPLowerBound.lean` |
| **Corollary 5** (partial BP compression is both `NP`-hard and `coNP`-hard) | `partialBPCompression_npHard`, `partialBPCompression_coNPHard`, `corollary5_partialBPCompression_np_and_coNP_hard` | `PartialCompressionNP.lean`, `CompressionHardness.lean` |
| **Proposition 6** (read-once DeMorgan formula to oaBP) | `proposition6_readOnceFormula_to_oaBP` | `BranchingPrograms.lean` |
| **Proposition 7** (oaBP not computable by any read-once DeMorgan formula) | `proposition7_oaBP_not_readOnceFormula` | `BranchingPrograms.lean` |
| **Theorem 8** (`(n × n)`-BPIS is ETH-hard) | `theorem8_bpis_eth` | `ETHLowerBounds.lean` |
| **Theorem 11** (`(n × n)`-BPIS iff partial function extends to `3n`-node oaBP / BP) | `theorem11_bpis_iff_oaBP`, `theorem11_bpis_iff_bp_le` | `Theorem11.lean` |
| **Lemmas 12–16** (subfunction & triplet block structure) | `lemma12_triplet_blocks`, `lemma13_orAndStructure`, `lemma14_clause2_repaired`, `lemma14_clause3`, `lemma14_clause4`, `lemma15_neighbor_and_dagger`, `lemma16_ordered_repaired` | `SubfunctionStructure.lean`, `SubfunctionStructureClauses.lean`, `NeighborStructure.lean`, `TripletStructure.lean` |
| **Lemmas 17–20 & Claims 21–25** (topological order, `A_k`/`B_k`/`C_k`, last triplet) | Proven across `TopOrder.lean`, `LastTripletSetup.lean`, `LastTriplet.lean`, and `Theorem11.lean` | `TopOrder.lean` – `Theorem11.lean` |
| **Corollary 28** (partial `2-BP` extension to oaBP is `NP`-hard) | `bpis_npHard`, `partialRead2BPToOaBP_npHard`, `partialBPToOaBP_npHard` | `PartialCompressionNP.lean` |
| **Proposition 29** (`(3, 4)-SAT` is `NP`-complete) | `ThreeSATFour`, `ThreeSATFour_npComplete` | `CompressionHardness.lean` |
| **Corollary 30** (compressing `4-BP` to constant size is `coNP`-hard) | `read4BPConstantCompression_coNPHard`, `bpCompression_coNPHard` | `CompressionHardness.lean` |

## Build & Verification

```bash
lake build
lake exe module-system Papers.lipics_itcs_2025_54
lake exe axioms --module Papers.lipics_itcs_2025_54
lake exe runLinter --no-build
```

## Formalization Notes

- **Non-sink node count convention**: `nonSinkSize` counts query nodes rather than sink nodes, so the Ilango partial truth-table instance uses threshold `s = 6 * n` (corresponding to `3n`-triplet / `6n`-variable oaBPs without counting two sink nodes). In Proposition 7, the 3-variable selector `g(x, y, z) = (y ∧ x) ∨ (z ∧ ¬x)` is realized by the explicit 3-query-node oaBP `selectorOaBP`, and non-read-onceness is proved directly via positive support monotonicity of `F` and `F.neg` (`proposition7_oaBP_not_readOnceFormula`).
- **Small-graph boundary in Theorem 11 & Lemma 19 (`2 ≤ G.1`, i.e., paper `n ≥ 4`)**: In `theorem11_bpis_iff_oaBP`, `theorem11_bpis_iff_bp_le`, and `lemma19_independentSet`, we include the explicit hypothesis `hG : 2 ≤ G.1` (corresponding to `n ≥ 4` in the paper's indexing). When `G.1 = 1` (`n = 2`), Clause (1) collides with and shadows Clause (7) on `(zeros2n, zeros2n, ones2n)`. Downstream reductions (`ilangoBPReduction` and `partial2BPReduction`) decide the small cases `G.1 < 2` directly via `decideSmallBPIS'`, so all asymptotic and hardness statements hold for all input sizes.
- **Lemma 14(2) reachable-node dichotomy**: The literal statement that every reachable node in `B|_{x = 1^n}` computes `⋁_{j ∈ S(v)} z_j` admits an `n = 2` oaBP counterexample in which a reachable `y_0`-node computes the constant `true` function (`lemma14_clause2_counterexample` in `SubfunctionStructureClauses.lean`). The repaired theorem `lemma14_clause2_repaired` holds for arbitrary `n` via `remZ`, establishing the exact dichotomy (each reachable node computes either constant `true` or `⋁_{j ∈ remZ} z_j`, together with the `z = 0^n` and `z`-node behavior) required for all downstream steps.
- **Lemma 16 ordered 5-tuple formulation**: The literal unordered-set formulation of Lemma 16 is refuted by an explicit `Finset` counterexample on `(z_0, y_0, x_0, z_1, y_1, x_1)` (`lemma16_set_counterexample` in `TripletStructure.lean`). The repaired theorem `lemma16_ordered_repaired` establishes the ordered 5-tuple impossibility `(z_a, y_a, x_b, y_c, z_c)` actually used in the proof of Lemma 12.
- **Totalized edge cases in polynomial-time reductions**: In Corollary 28 (`partial2BPReduction`), small graphs (`G.1 < 2`) are decided directly by `decideSmallBPIS'` and mapped to tiny constant-size `2-BP`s (`yesRead2Inst` / `noRead2Inst`, using `id1BP` and `xor2BP` verified read-2 via `xor2BP_isReadK1`). In Corollary 30 (`threeSATFourComplToRead4BP`), valid formulas with `φ.compact.eval (fun _ => false) = true` are guaranteed satisfiable and mapped to non-constant `id1BP` with threshold `0`, while invalid instances map to the 0-variable constant false BP.
