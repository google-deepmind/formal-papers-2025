# Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices (`arXiv:2502.06730`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices*
- **Author(s)**: Angikar Ghosal, Andreas Karrenbauer
- **Copyright**: Copyright (c) 2025 Angikar Ghosal and Andreas Karrenbauer
- **Source**: https://arxiv.org/abs/2502.06730 (`arXiv:2502.06730v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, LP duality theory, Kronecker-product bounds, concrete Domino and Crown graph analyses, and verified asymptotic fractional binary rank bounds of *Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices* (`arXiv:2502.06730`) in Lean 4 (`v4.36.0`). All declarations live in `namespace Papers.arxiv_2502_06730` and are exported via `Papers/arxiv_2502_06730.lean`.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2502_06730/Defs.lean` | Zero-one matrices, bicliques, isolation sets, `i(A)`, `bc(A)`, `bp(A)`, `bc_f(A)`, `bp_f(A)`, Kronecker powers, `bp_f^\infty(A)`, `bp^\infty(A)`, binary rank multiplicativity conjecture, and `CslibFrontier` bridges |
| `Papers/arxiv_2502_06730/Duality.lean` | Weak and strong LP duality for `bp_f` and `bc_f`, rationality of `bp_f(A)`, matrix factorization characterizations, subbiclique counting, maximal-biclique properties, QUBO pricing linearization, and column-generation dual lower bounds |
| `Papers/arxiv_2502_06730/LowerBound.lean` | Sub-multiplicativity under Kronecker products, Fekete convergence of `bp_f^\infty` and `bp^\infty`, Lemma `lem:lower`, unconditional multiplicativity of `bc_f`, `k`-th root lower bound, and general rank chain |
| `Papers/arxiv_2502_06730/DominoBase.lean` | Domino (`D`) and Crown (`\overline{I}_5`) matrices, maximal bicliques of `D`, infeasibility of maximal-biclique partitions of `D`, exact invariants of `D` and `D ⊗ D`, disproof of `bp_f` multiplicativity, Domino Kronecker-power lower bounds and combinatorics, and strictness witness on `\overline{I}_5` |
| `Papers/arxiv_2502_06730/DominoSymmetry.lean` | Automorphism group `DomSym k` of `D^{\otimes k}`, edge orbit classification and transitivity, closed-form orbit cardinalities, double-counting symmetrization theorem, and packed base-`B` histogram extraction |
| `Papers/arxiv_2502_06730/DominoUpperBound.lean` | Exact kernel-checked rational certificates for `D^{\otimes 3}` (`2059 / 149`) and `D^{\otimes 5}` (`6142179470264484847 / 81676504073707584`), `bp_f^\infty(D) ≤ 2.372713`, Theorem `thm:main`, and joint non-vacuity witness |
| `Papers/arxiv_2502_06730.lean` | Umbrella module re-exporting all six submodules |

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_06730.*`) | Statement Summary |
|---|---|---|
| Theorem `thm:main` (L602–608) | `main_theorem` | `2 ≤ bp_f^\infty(D) ≤ 2.372713`, general chain `i(A) ≤ bc_f(A) ≤ bp_f^\infty(A) ≤ bp_f(A) ≤ bp(A)`, and strictness witnesses on `\overline{I}_5` and `D` |
| Lemma `lem:lower` (L622–625) | `lemma_lower_bound` | `max (bc_f(A) · bp_f(A')) (bp_f(A) · bc_f(A')) ≤ bp_f(A ⊗ A')` |
| Watts multiplicativity (L157, 432, 620, 664) | `fracBicliqueCoverNum_kronecker` | `bc_f(A ⊗ A') = bc_f(A) · bc_f(A')` (proved unconditionally) |
| Kronecker-power root bound (L664, 672) | `rpow_fracBicliquePartitionNum_kroneckerPow_ge` | `bc_f(A) · (bp_f(A) / bc_f(A))^{1/k} ≤ bp_f(A^{\otimes k})^{1/k}` |
| Fekete convergence (L153, 614) | `tendsto_asympFracBicliquePartitionNum`, `tendsto_asympBinaryRank` | Convergence of `bp_f(A^{\otimes k})^{1/k}` and `bp(A^{\otimes k})^{1/k}` to their infima |
| LP strong duality & rationality (Eqs. (3)–(5), L800) | `exists_primal_dual_eq_fracBicliquePartition`, `exists_primal_dual_eq_fracBicliqueCover`, `exists_rat_fracBicliquePartitionNum` | Strong LP duality over any linearly ordered field `K`, attainment, and rationality `bp_f(A) ∈ ℚ` |
| Matrix factorizations (L179, 202–209) | `bicliquePartitionNum_le_iff_exists_mul`, `bicliqueCoverNum_le_iff_exists_boolean_mul`, `fracBicliquePartitionNum_eq_sInf_factorization`, `fracBicliqueCoverNum_eq_sInf_factorization` | Equivalence between combinatorial biclique parameters and `{0, 1}` matrix factorizations |
| Subbiclique & maximal bicliques (L212–218, 733) | `card_subbicliques`, `exists_maximal_fracBicliqueCover_le`, `isMaximalBiclique_kronecker_iff`, `domino_not_partitionable_by_maximal` | `(2^{m*}-1)(2^{n*}-1)` subbicliques, maximal cover sufficiency, Kronecker product of maximal bicliques, and impossibility of maximal partitions on `D` |
| Pricing & column generation (L738–765) | `pricing_qubo_linearization_iff`, `column_generation_dual_lower_bound` | Exact binary McCormick linearization `s = r · c` and scaled dual lower bound `dualObjective A y / α ≤ bp_f(A)` |
| Domino base invariants (L220–241, 370–415, 676) | `isMaximalBiclique_domino_iff`, `domino_isolationNum`, `domino_bicliqueCoverNum`, `domino_fracBicliqueCoverNum`, `domino_fracBicliquePartitionNum`, `domino_bicliquePartitionNum` | `i(D) = bc_f(D) = bc(D) = 2`, `bp_f(D) = 5 / 2`, `bp(D) = 3` |
| `D ⊗ D` & disproof of multiplicativity (L432–596, 600) | `domino_kronecker_self_eq_six`, `fracBicliquePartitionNum_not_multiplicative`, `domino_strict_separation` | `bp_f(D ⊗ D) = 6 < 25 / 4 = bp_f(D)^2` and `bp_f^\infty(D) < bp_f(D) < bp(D)` |
| Domino `k`-th powers (L678–698) | `domino_kroneckerPow_rpow_ge`, `domino_asympFracBicliquePartitionNum_ge`, `card_edges_domino_kroneckerPow`, `exists_two_pow_biclique_domino_kroneckerPow` | `2 · (5/4)^{1/k} ≤ bp_f(D^{\otimes k})^{1/k}`, `2 ≤ bp_f^\infty(D)`, `7^k` edges, and `2^k × 2^k` biclique |
| Crown graph strictness (L610) | `crown_isolationNum`, `crown_fracBicliqueCoverNum`, `crown_isolation_lt_fracBicliqueCoverNum` | `i(\overline{I}_5) = 3 < 10 / 3 = bc_f(\overline{I}_5)` |
| Table 1 & upper bound (L605, 727, 786–800) | `domino_kroneckerPow_three_le`, `domino_kroneckerPow_five_le`, `domino_asympFracBicliquePartitionNum_le` | `bp_f(D^{\otimes 3}) ≤ 2059 / 149`, `bp_f(D^{\otimes 5}) ≤ 6142179470264484847 / 81676504073707584`, and `bp_f^\infty(D) ≤ 2.372713` |
| Non-vacuity witness | `main_theorem_nonvacuity` | Joint instantiation of main theorems on `dominoMatrix` and `crownMatrix` |

## Upstream Reuse

This formalization directly reuses and bridges to upstream `Mathlib` and `CslibFrontier` libraries:
- `Mathlib.Analysis.Subadditive` (`Submultiplicative`, `Submultiplicative.tendsto_lim`, `Submultiplicative.lim_le_rpow`) for Fekete's convergence theorem;
- `Mathlib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kronecker` / `⊗ₖ`, `Matrix.kroneckerMap`) for Kronecker products;
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` (`Matrix.exists_isGreatest_isLeast_dotProduct`, `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`) for strong LP duality over arbitrary linearly ordered fields;
- `CslibFrontier.Computability.Communication.FoolingSet` (`Cslib.Communication.IsFoolingSet`), `CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber` (`coverNumberFun`), `CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover` (`partitionCoverNumberFun`), and `CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank` (`Matrix.nonnegRank`) via explicit equivalence/inequality bridges in `Defs.lean`.

## Scope Notes

- All mathematical theorems, lemmas, definitions, exact values for `D`, `D ⊗ D`, `\overline{I}_5`, the symmetry-reduced upper bounds for `D^{\otimes 3}` (confirming the continued-fraction conjecture `2059 / 149` in Section 6) and `D^{\otimes 5}` (establishing `bp_f^\infty(D) ≤ 2.372713`), and Theorem `thm:main` are formally proved.
- Empirical solver runtimes, memory benchmarks, and the intermediate `k = 4` floating-point row of Table 1 are engineering measurements rather than mathematical claims required for Theorem `thm:main` and are not formalized.
- The open Binary Rank Multiplicativity Conjecture (`main.tex:426-431`) is represented strictly as a `Prop` definition (`BinaryRankMultiplicativityConjecture`) and never assumed as an axiom.
