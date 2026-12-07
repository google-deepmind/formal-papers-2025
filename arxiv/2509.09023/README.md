# Characterization of the near-null error components utilized in composite adaptive AMG solvers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical results in Sections 1–5 of Austen J. Nelson and Panayot S. Vassilevski, *Characterization of the near-null error components utilized in composite adaptive AMG solvers* (`arXiv:2509.09023`), placed inside `namespace Papers.arxiv_2509_09023` and built on canonical matrix, Loewner-order, energy-norm, smoother, aggregation, and multigrid carriers.

All formalized declarations in `Papers/arxiv_2509_09023/` are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Characterization of the near-null error components utilized in composite adaptive AMG solvers*
- **Author(s)**: Austen J. Nelson, Panayot S. Vassilevski
- **Copyright**: Copyright © 2025 Austen J. Nelson, Panayot S. Vassilevski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09023 (`arXiv:2509.09023v1`); arXiv math.NA (submitted 2025-09-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Empirical Sections

- **Formalized scope (Sections 1–5)**: Every compiled mathematical definition, lemma, proposition, theorem, and adaptive algorithm invariant across Sections 1–5 of `main.tex` (including Vassilevski [Vas08, Prop. 3.8], Eqs. (1)–(9), Lemma 1, Theorem 1, Proposition 1 (i)–(iii), Algorithm 1, finite `≤ n` orthogonal-direction termination, Newman modularity coarsening, parallel Luby weighted matching, near-null strength-of-connection matrices, and SA-AMG smoothing).
- **Empirical / prose sections (Sections 6–7 & Appendix)**: Section 6 (`\label{section: experiments}`, including the numerical test PDE Eq. (10), MFEM elasticity/anisotropic-diffusion discretizations, SPE10, SuiteSparse `G3_Circuit`, tables, and convergence plots for the Rust implementation), Section 7 (Conclusions), and the Appendix (`fig:3d_full_results`) are empirical numerical experiments and concluding remarks rather than mathematical theorems.

## Module Map

- `Papers/arxiv_2509_09023.lean`: Umbrella module exporting the full formalization.
- `Papers/arxiv_2509_09023/Basic.lean`: Foundational SPD Loewner and `ℓ₂` operator-norm inequalities, `IsAConvergent`, energy-norm adjointness, and symmetrized smoother positivity/convergence (`Matrix.rightSymmSmoother`, [Vas08, Prop. 3.8]).
- `Papers/arxiv_2509_09023/CompositeSolvers.lean`: Section 2: `compositeSolverInv`, `compositeSolver`, Eqs. (1)–(4), Lemma 1, and concrete `Fin 2` witness `exists_compositeSolver_lemma1_fin_two`.
- `Papers/arxiv_2509_09023/NearNullAndSmoothers.lean`: Section 3: `stationaryIterStep` (Eq. (5)), Theorem 1 (`\label{theorem: near null component}`, Eqs. (6)–(7), `nearNullComponent_norm_sq_le`, `nearNullComponent_energyNorm_le`, `abs_mulVec_le_sqrt_of_unit`), Proposition 1 (i)–(iii) (`l1Smoother`, `scaledL1Smoother`, `symmGaussSeidelSolver`, `iterSolver`, `twoGridSolver`, `MGCycleHierarchy`, `mgCycleSolver`, `compositeSolverList`), and concrete `Fin 2` witness.
- `Papers/arxiv_2509_09023/ModularityCoarsening.lean`: Section 5: `rowSums` (Eq. (8)), `totalRowSum`, `modularityMatrix` (Eq. (9)), `modularityFunctional`, positive modularity weight existence, parallel Luby weighted matching (`lubyMatching`, `lubyAggregates`, `IsAggregatePartition`), coarsening invariance (`B_c = Pᵀ B P`), `nearNullStrengthMatrix`, Subsection 5.1 SA-AMG (`saProlongation`, `saCoarseMatrix`), and concrete `Fin 4` witness.
- `Papers/arxiv_2509_09023/AdaptiveProcess.lean`: Section 4: `compositeErrorMatrix` (`E_{composite}` product factorization), Algorithm 1 tester iterates (`testerIterate`, `testerEnergyRatio`, `testerUnitVector`), Rayleigh quotient monotonicity (`testerEnergyRatio_le_succ`, `testerEnergyRatio_mono`), tester-to-Theorem-1 stall bridge (`nearNull_of_testerEnergyRatio_gt`), candidate prolongation (`candidateAggProlongation`), Subsection 5.1 orthonormal multi-candidate injectivity and `ω = 0.66` SA-AMG positivity, `≤ n` orthogonal direction bound (`card_le_of_aOrthogonal`), end-to-end invariant (`adaptive_step_invariant`), and concrete `Fin 4` witness.
