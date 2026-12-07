# Morse-based Modular Homology for Evolving Simplicial Complexes (`arXiv:2508.14429`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, localized column-reduction algorithms,
topological gating criteria, stellar-subdivision invariance, and evolving-complex benchmark models
in Anqiao Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes*
(`arXiv:2508.14429`). Every formalized claim is proved with zero `sorry` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building directly on canonical `Mathlib` and
`TauCeti` carriers (`TauCeti.AbstractSimplicialComplex`, `TauCeti.orderedSimplicialChainComplex`,
`TauCeti.LinearSpecialContraction.perturb`, and
`TauCeti.PreAbstractSimplicialComplex.stellarSubdivision`).

## Source & Attribution

- **Title**: *Morse-based Modular Homology for Evolving Simplicial Complexes*
- **Author(s)**: Anqiao Ouyang
- **Copyright**: Copyright © 2025 Anqiao Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14429 (`arXiv:2508.14429v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Dependency-cone reset in localized column reduction (`main.tex:575`, `arXiv:2508.14429`)**:
  Section 2.3 describes updating a cached column-reduced boundary matrix `(M, low)` after a column
  edit by clearing the previous pivot of an edited column `j`, re-reducing column `j` against the
  remaining cached pivots, and updating `low` without resetting other columns whose reduced forms
  already incorporated column `j`. When earlier reductions added column `j` into later columns
  (i.e. entries `U_{j, k} = 1` with `k ≠ j` in the column-operation matrix `M = B * U`), replacing
  column `j` in place leaves those dependent columns representing stale combinations of the old
  matrix rather than the updated matrix `B'`.
  - **Compiling counterexample (under standard Lean axioms)**: On the `3 × 3` simplicial boundary
    matrix `∂_1` over `ZMod 2` of the 3-vertex triangle (`Papers.arxiv_2508_14429.triangleBoundaryComplex`,
    bridged entrywise by `Papers.arxiv_2508_14429.triangleBoundaryComplex_boundaryMatrix`),
    deleting edge `e₀ = {0, 2}` yields a connected 2-edge spanning path (`triangleBoundary₁Deleted`)
    of true rank `2`. Applying the literal pivot-only replacement
    `Papers.arxiv_2508_14429.naiveReplaceCol` produces a column-reduced matrix whose pivot count
    drops to `1 ≠ 2`, proved in
    `Papers.arxiv_2508_14429.naive_localized_update_rank_mismatch`.
  - **Verified repair**: Tracking the upper-triangular/invertible column-operation matrix `U`
    (`M = B * U`) and re-reducing the exact dependency closure
    `S = Papers.arxiv_2508_14429.dependencyClosure st.U R` of the edited column set `R` via
    `Papers.arxiv_2508_14429.localizedUpdate` restores exact rank invariance
    (`Papers.arxiv_2508_14429.localizedUpdate_rank_eq_pivotCount`) while leaving all columns
    outside `S` untouched (`Papers.arxiv_2508_14429.localizedUpdate_col_eq_of_notMem`) and
    retaining the `O(|S| · m)` column-addition envelope
    (`Papers.arxiv_2508_14429.localizedUpdate_ops_le`). The concrete witness
    `Papers.arxiv_2508_14429.triangle_localizedUpdate_repairs_rank` verifies that `localizedUpdate`
    recovers the exact rank `2` on `triangleBoundary₁Deleted`.
- **Empirical runtime measurements**: The experimental latency tables and plots in Section 3
  (Tables 1–2 and Figures 2, 4, 5, 9) are empirical hardware benchmarks; the formalization verifies
  the exact topological models, combinatorial deltas, Betti-number trajectories, and asymptotic
  operation bounds stated alongside them.

## Module Structure

All declarations live in `namespace Papers.arxiv_2508_14429` and are exported via
`Papers/arxiv_2508_14429.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_14429/SimplicialHomology.lean` | Chain-complex Betti/rank–nullity formulas, simplicial boundary matrices (`∂_{k+1} ∘ ∂_{k+2} = 0`), Euler–Poincaré formula, `nnz(B_k) = (k+1) n_k`, and `β_0 = |π_0(K^{(1)})|`. |
| `Papers/arxiv_2508_14429/DiscreteMorse.lean` | Discrete Morse matchings, gradient V-paths (`exists_closed_vpath_iff_transGen`), Forman's critical chain complex, nilpotency of `δ ∘ h₀`, and Basic Perturbation Lemma homology isomorphism `H_k(K; R) ≅ H_k(K^C; R)` over any ring `R`. |
| `Papers/arxiv_2508_14429/CriticalComplex.lean` | Field-coefficient critical Betti equality `β_k(K; F) = β_k(K^C; F)`, critical boundary matrices `B_k^C`, critical rank–nullity Betti formulas, weak Morse inequality, lacunary Morse principle, and critical Euler–Poincaré. |
| `Papers/arxiv_2508_14429/LocalizedReduction.lean` | `ZMod 2` column-reduced states, full reduction with exact rank and `O(N^3)` entry-operation bound, naive pivot-only counterexample, dependency-cone `localizedUpdate`, selective rank caching, periodic recompression, and assembly/local-reduction complexity envelopes. |
| `Papers/arxiv_2508_14429/TopologicalGating.lean` | Exact `ZMod 2` `β_2` boundary-edge criterion (`β_2 = 1[|E_∂| = 0]`) for triangulated `2`-manifolds, `O(1)` incremental edge-degree maintenance, and genus-`g` / genus-`0` surface Betti profiles and single-port transition laws. |
| `Papers/arxiv_2508_14429/StellarSubdivision.lean` | Maximal-simplex stellar subdivision, exact inverse coarsening, exact simplex-count and Euler-characteristic deltas (`+1, +4, +6, +3`, `Δχ = 0` for tetrahedra), and general homology/Betti invariance via an explicit acyclic discrete Morse matching. |
| `Papers/arxiv_2508_14429/Benchmarks.lean` | Concrete realizations and proofs for P1 (octahedron two-triangle window toggle with explicit Morse matchings and gating), P2 (`1 → 4` subdivision on `Δ³`), P3 (`DualForestSystem` and `b = 0, 1, 2` triangulated triangular prism shell), and the triangle simplicial witness for the Case-1 localized reduction counterexample and repair. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2508_14429.*`) |
| :--- | :--- |
| §2.1 Simplicial chain complex, boundary matrices, `∂_k ∘ ∂_{k+1} = 0` (`main.tex:448-470`) | `simplicialHomology`, `boundaryMatrix`, `toMatrix_boundary`, `boundaryMatrix_mul_boundaryMatrix` |
| §2.1 Betti numbers & rank–nullity formulas (`main.tex:472-484`) | `simplicialBetti`, `simplicialBetti_zero`, `simplicialBetti_eq_sub_boundaryRanks`, `simplicialBetti_top`, `eulerCharacteristic_eq_alternating_betti`, `simplicialBetti_zero_eq_card_connectedComponent` |
| §2.2 Discrete Morse matching, V-paths, acyclicity (`main.tex:493-501`) | `DiscreteMorseMatching`, `VStep`, `IsClosedVPath`, `exists_closed_vpath_iff_transGen`, `DiscreteMorseMatching.ofIsFreePair` |
| §2.2 Critical complex, chain-homotopy equivalence & Morse homology isomorphism (`main.tex:491`, `503-521`) | `CriticalCell`, `criticalChainComplex`, `criticalBoundary_single_apply_eq_vpath_sum`, `morseHomotopyEquiv`, `morseHomologyIso`, `simplicialBetti_eq_criticalBetti` |
| §2.2 & §2.5 Critical boundary matrices & Betti formulas (`main.tex:523-525`, `620-638`) | `criticalBoundaryMatrix`, `criticalBoundaryMatrix_mul_criticalBoundaryMatrix`, `criticalBoundaryRank`, `simplicialBetti_zero_critical`, `simplicialBetti_eq_sub_criticalBoundaryRanks`, `simplicialBetti_top_critical`, `weak_morse_inequality`, `eulerCharacteristic_eq_critical_alternating` |
| §2.3 Selective rank caching (`main.tex:532`) | `selective_rank_invariance`, `selective_betti_invariance` |
| §2.3 Localized column reduction, counterexample & dependency-cone repair (`main.tex:554-577`) | `fullReduce`, `fullReduce_rank_eq_pivotCount`, `naiveReplaceCol`, `naive_localized_update_rank_mismatch`, `dependencyClosure`, `localizedUpdate`, `localizedUpdate_rank_eq_pivotCount`, `localizedUpdate_col_eq_of_notMem`, `triangleBoundaryComplex_boundaryMatrix`, `triangle_localizedUpdate_repairs_rank` |
| §2.4 Topological `β_2` boundary-edge gate & incremental `O(1)` edge-degree maintenance (`main.tex:585-615`) | `edgeFaceDegree`, `boundaryEdges`, `dualGraph`, `IsTriangulated2ManifoldGate`, `betti_two_gate_zmod2`, `insertTriangleDeg_spec`, `deleteTriangleDeg_spec`, `surface_betti_profile`, `genus_zero_betti_profile`, `closed_surface_betti_profile`, `disk_port_open_betti_transition` |
| §2.6–2.7 Recompression policy & complexity envelopes (`main.tex:644-702`) | `boundaryMatrix_nnz`, `fullReduce_entry_ops_le_cube`, `localizedUpdate_ops_le`, `localityRatio`, `shouldRecompress`, `periodic_rebuild_count`, `periodic_recompression_amortized_bound`, `assembly_cost_bounds`, `local_reduction_quadratic_bounds` |
| §3.1 P1 octahedron minimal window perturbation (`main.tex:718-869`) | `octahedron`, `openedOctahedron`, `openedOctahedron_faces_eq`, `octahedron_counts`, `openedOctahedron_counts`, `octahedron_gate`, `openedOctahedron_gate`, `octahedronMorseMatching`, `openedOctahedronMorseMatching`, `octahedron_betti`, `openedOctahedron_betti`, `p1_toggle_betti_transition` |
| §3.2 P2 tetrahedral `1 → 4` stellar subdivision & inverse coarsening (`main.tex:872-986`) | `stellarSubdivide`, `coarsenMaximal`, `coarsenMaximal_stellarSubdivide`, `stellarSubdivide_simplexCount`, `stellarSubdivide_simplexCount_tetrahedron`, `stellarSubdivide_homologyIso`, `stellarSubdivide_betti_eq`, `standardTetrahedron_betti`, `subdividedTetrahedron_counts`, `subdividedTetrahedron_coarsen`, `subdividedTetrahedron_betti` |
| §3.3 P3 dual-forest cavity/duct model & genus-`0` shell (`main.tex:988-1180`) | `DualForestSystem`, `openPort`, `sealPort`, `openPortCount_openPort_of_sealed`, `openPortCount_sealPort_of_open`, `sealPort_openPort_of_sealed`, `exampleDualForest_toggle`, `prismClosed`, `prismOnePort`, `prismTwoPorts`, `prism_counts`, `prism_gates_and_connected`, `p3_prism_port_transitions` |
