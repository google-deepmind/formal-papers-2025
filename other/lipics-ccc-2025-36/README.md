# Lifting with Colourful Sunflowers (LIPIcs CCC 2025, Article 36)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2025.36`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lifting with Colourful Sunflowers*
- **Author(s)**: Susanna F. de Rezende and Marc Vinyals
- **Copyright**: Copyright © Susanna F. de Rezende and Marc Vinyals (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2025-36`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.36; LIPIcs CCC 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *Lifting with Colourful Sunflowers* in Lean 4 (`v4.36.0`, `module` system) under namespace `Papers.lipics_ccc_2025_36`, reusing upstream `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Clique`, `Cslib.BitString.Graph`, `Cslib.Communication.ExceedsAt`, `Cslib.Logic.PL.CuttingPlanes`, `Cslib.Complexity.P`, `Cslib.Complexity.Clique`, `Cslib.RotationMap.arithmeticExpander`, `Cslib.IntTable.powerColumn`, and `SimpleGraph.lovaszTheta`) together with three reusable `PaperLib` leaves:

- `PaperLib.Combinatorics.SetFamily.SpreadLemma`: full proof of the Spread Lemma (Robust Sunflower Lemma) under standard Lean axioms.
- `PaperLib.Computability.Circuit.SpectralThetaApprox`: bounded spectral relaxation of Lovász theta, exact shifted integer power iteration, and integer-grid projected subgradient convergence under standard Lean axioms.
- `PaperLib.Computability.Circuit.TardosSeparator`: Lovász theta sandwich separation, the unconditional `k = 2` base case in `P`, sharpness at `c = k`, and a complete proof of Tardos's (1988) monotone polynomial-time clique-colouring separator under standard Lean axioms.

Every theorem in the package (including Theorem 10 and Tardos's theorem) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Module Structure

- `Papers/lipics_ccc_2025_36.lean`: top-level umbrella re-exporting all submodules.
- `Papers/lipics_ccc_2025_36/Defs.lean`: communication problems, indexing gadget `Ind_m`, subcube-/rectangle-/triangle-DAGs, `MonotoneRealCircuit`, bridge from `Cslib.Circuits.Circuit Monotone.signature`, `BipartiteAdjGraph`, `cPHPSearch`, online matchings, `SemanticCPRefutation`, bridge from syntactic `Cslib.Logic.PL.CuttingPlanes.IsProof`, and `bitPHPCNF`.
- `Papers/lipics_ccc_2025_36/FullRange.lean`: blockwise min-entropy and the large-alphabet Full Range Lemma (Lemma 16).
- `Papers/lipics_ccc_2025_36/Lifting.lean`: Theorem 11 (DAG-like lifting theorem over arbitrary finite alphabets) and compositional subcube-DAG builders.
- `Papers/lipics_ccc_2025_36/LiftingCorollaries.lean`: Corollary 12 (CSP specialization) and Proposition 18 (gadget-size lower bound).
- `Papers/lipics_ccc_2025_36/Reductions.lean`: Lemmas 19–24, Observation 21, and vertex-restriction/monotonicity/embedding reductions.
- `Papers/lipics_ccc_2025_36/Expanders.lean`: probabilistic constant-degree and logarithmic-degree bipartite expanders (Lemmas 25–26) and an explicit constant-degree bipartite expander from `Cslib.RotationMap.arithmeticExpander`.
- `Papers/lipics_ccc_2025_36/OnlineMatching.lean`: Lemma 27 (online matchings from vertex expansion) and Theorem 28 (`cPHP` width bounds).
- `Papers/lipics_ccc_2025_36/Applications.lean`: Theorems 3, 29, 6, 5, and 8 (clique-colouring, colouring-cocolouring, and semantic/syntactic cutting planes lower bounds for `bitPHP`) and unconditional non-vacuity witnesses, strictly under standard Lean axioms.
- `Papers/lipics_ccc_2025_36/MonotoneVsP.lean`: Theorem 10 (uniform monotone language in `Cslib.Complexity.P encBits` with `exp(Ω((N / log² N)^(1/3)))` and `exp(Ω(N^(1/3 - ε)))` monotone circuit lower bounds).

## Main Formalized Results

| Paper Item | Lean Declaration | Module | Axioms |
| :--- | :--- | :--- | :--- |
| Lemma 13 (Spread Lemma) | `PaperLib.SetFamily.spread_lemma` | `PaperLib.Combinatorics.SetFamily.SpreadLemma` | Standard Lean axioms |
| Lemma 16 (Full Range) | `Papers.lipics_ccc_2025_36.lemma_16_full_range` | `FullRange` | Standard Lean axioms |
| Theorem 11 (Lifting) | `Papers.lipics_ccc_2025_36.theorem_11_lifting` | `Lifting` | Standard Lean axioms |
| Corollary 12 (CSP Lifting) | `Papers.lipics_ccc_2025_36.corollary_12_lifting_csp` | `LiftingCorollaries` | Standard Lean axioms |
| Proposition 18 (Gadget LB) | `Papers.lipics_ccc_2025_36.proposition_18_gadget_size_lower_bound` | `LiftingCorollaries` | Standard Lean axioms |
| Lemma 19 (`cPHP` → clique-col) | `Papers.lipics_ccc_2025_36.lemma_19_cphp_to_clique_col` | `Reductions` | Standard Lean axioms |
| Lemma 20 (Restricted clique-col) | `Papers.lipics_ccc_2025_36.lemma_20_cphp_to_restricted_clique_col` | `Reductions` | Standard Lean axioms |
| Observation 21 (`col-cocol` → clique-col) | `Papers.lipics_ccc_2025_36.observation_21_col_cocol_to_clique_col` | `Reductions` | Standard Lean axioms |
| Lemma 22 (clique-col → `col-cocol`) | `Papers.lipics_ccc_2025_36.lemma_22_clique_col_to_col_cocol` | `Reductions` | Standard Lean axioms |
| Lemma 23 (`col-cocol` scaling) | `Papers.lipics_ccc_2025_36.lemma_23_col_cocol_scaling` | `Reductions` | Standard Lean axioms |
| Lemma 24 (`col-cocol` ↔ `bitPHP`) | `Papers.lipics_ccc_2025_36.lemma_24_col_cocol_to_bitphp`, `lemma_24_bitphp_to_col_cocol`, `col_cocol_to_bitphp_ineqs` | `Reductions` | Standard Lean axioms |
| Lemma 25 (Const-deg expander) | `Papers.lipics_ccc_2025_36.lemma_25_constant_degree_expander` | `Expanders` | Standard Lean axioms |
| Lemma 26 (Log-deg expander) | `Papers.lipics_ccc_2025_36.lemma_26_log_degree_expander` | `Expanders` | Standard Lean axioms |
| Lemma 27 (Online matching) | `Papers.lipics_ccc_2025_36.lemma_27_expander_online_matching` | `OnlineMatching` | Standard Lean axioms |
| Theorem 28 (`cPHP` width) | `Papers.lipics_ccc_2025_36.theorem_28_cphp_width_bounds` | `OnlineMatching` | Standard Lean axioms |
| Theorem 3 (Clique-colouring) | `Papers.lipics_ccc_2025_36.theorem_3_clique_coloring_part1`, `theorem_3_clique_coloring_part2` (and `_dag`, `_real_circuit` forms) | `Applications` | Standard Lean axioms |
| Theorem 29 (`col-cocol` general) | `Papers.lipics_ccc_2025_36.theorem_29_col_cocol_general` | `Applications` | Standard Lean axioms |
| Theorem 6 (`col-cocol` poly) | `Papers.lipics_ccc_2025_36.theorem_6_col_cocol_poly` | `Applications` | Standard Lean axioms |
| Theorem 5 (`col-cocol` balanced) | `Papers.lipics_ccc_2025_36.theorem_5_col_cocol_balanced` | `Applications` | Standard Lean axioms |
| Theorem 8 (`bitPHP` Cutting Planes) | `Papers.lipics_ccc_2025_36.theorem_8_bitphp_cutting_planes`, `theorem_8_bitphp_cutting_planes_syntactic` | `Applications` | Standard Lean axioms |
| Theorem 10 (Monotone vs. `P`) | `Papers.lipics_ccc_2025_36.theorem_10_monotone_vs_P`, `theorem_10_monotone_vs_P_eps` | `MonotoneVsP` | Standard Lean axioms |
