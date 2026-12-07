# Deterministic Underlying States are Incompatible with a Counterfactual Account of Lüders' Rule (`arXiv:2502.00546v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All definitions, lemmas, propositions, and proofs formalized from the compiled LaTeX source (`ImpossibilityTheorem.tex`, `arXiv:2502.00546v3`) hold faithfully under standard Lean axioms once Lüders state updates are explicitly guarded by positive outcome probability (`0 < probPure ψ A α` and `0 < probDensity ρ A α`) to prevent zero-probability normalization singularities.

## Source & Attribution

- **Title**: *Deterministic Underlying States are incompatible with a Counterfactual account of Lüders' rule*
- **Author(s)**: Alisson Tezzin, Bárbara Amaral, Jonte R. Hance
- **Copyright**: Copyright © 2025 Alisson Tezzin, Bárbara Amaral, Jonte R. Hance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00546 (`arXiv:2502.00546v3`); DOI: https://doi.org/10.1103/mrqr-sdyf; Phys. Rev. A 112, L050202 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This Lean 4 development faithfully formalizes the mathematical definitions, lemmas, propositions, and proofs of `arXiv:2502.00546v3` (`ImpossibilityTheorem.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

Key features of the formalization:

- **Canonical carriers**: Built directly on finite-dimensional complex inner product spaces (`NormedAddCommGroup`, `InnerProductSpace ℂ`, `FiniteDimensional ℂ`), eigenspace star projections (`Submodule.starProjection`), symmetric functional calculus (`LinearMap.IsSymmetric.cfc`), `QuantumInformation` states, projective measurements, density operators, and qubit Pauli observables, `ProbabilityTheory.cond`, and Kolmogorov projective limits (`MeasureTheory.projectiveLimit`).
- **Universe polymorphism**: The impossibility direction (`pairwiseCompatible_of_isStateUpdating`) holds for any measurable underlying-state space `Λ : Type v` in an arbitrary universe `v`, while the canonical Kolmogorov construction `CanonicalOnticSpace O` (`prop_impossibility`) holds at matching Hilbert-space universe level `u`.
- **Natural generalizations**: `prop_impossibility` drops the redundant source hypothesis that the observable set `O` is nonempty (since `CanonicalOnticSpace ∅` is a one-point probability space), and `listSeqProbPure_eq_measureReal_iInter` holds for any state-updating deterministic underlying-state model prior to invoking pairwise compatibility.
- **Domain guards**: Lüders state updates (`ludersPure` and `ludersDensity`) divide by outcome probability norms/traces; Bayesian update correspondence and density preservation explicitly guard against zero-probability events (`0 < probPure ψ A α` and `0 < probDensity ρ A α`).

## Module & Declaration Map

| Module | Source correspondence (`ImpossibilityTheorem.tex`) | Key declarations (`Papers.arxiv_2502_00546.*`) |
|:--- |:--- |:--- |
| `SpectralTheory.lean` | Spectral projections, POVM bridge, pure-state separation, Rehder's lemma | `realSpectrum`, `spectralProj`, `spectralMeasurement`, `sum_spectralProj_eq_one`, `sum_smul_spectralProj_eq_self`, `commute_iff_forall_spectralProj`, `ext_normalizedState_inner_self`, `commute_iff_mul_mul_eq_of_isStarProjection` |
| `BornAndLuders.lean` | Born probabilities, eigenspace/orthocomplement characterizations, direct-sum & distance minimization, pure & density Lüders' rule | `probPure`, `probNotPure`, `probDensity`, `probNotDensity`, `probPure_eq_one_iff_mem_eigenspace`, `probNotPure_eq_one_iff_mem_orthogonal`, `existsUnique_add_orthogonal`, `norm_sub_spectralProj_eq_infDist`, `probDensity_eq_one_iff_convex_comb`, `ludersPure`, `ludersDensity`, `ludersDensity_rankOne_eq`, `ludersDensity_convex_comb_eq` |
| `CompatibilityLemma.lean` | Sequential probabilities, two-step POVM completeness, Lemma 1, multi-observable distribution & non-disturbance | `condProbPure`, `seqEffectOp`, `sum_seqEffectOp_eq_one`, `seqProbPure`, `lemma_compatibility`, `commutatorOp_eq_zero_iff_seqProbPure_eq`, `seqLudersPure`, `listSeqKrausOp`, `listSeqProbPure`, `listSeqProbPure_perm`, `sum_listSeqProbPure_cons` |
| `UnderlyingStates.lean` | State-updating underlying-state models, joint intersection formula, forward obstruction, Kolmogorov extension, Proposition 1 | `PairwiseCompatible`, `IsStateUpdatingHiddenVariableRep`, `AdmitsStateUpdatingHiddenVariableRep`, `listSeqProbPure_eq_measureReal_iInter`, `pairwiseCompatible_of_isStateUpdating`, `CanonicalOnticSpace`, `finJointProjOp`, `finJointMeasure`, `isProjectiveMeasureFamily_finJointMeasure`, `canonicalStateMeasure`, `isStateUpdating_canonical`, `prop_impossibility` |
| `Witnesses.lean` | Eigenstate order-dependence argument and concrete two-qubit witnesses on `QubitSpace 2` | `seqProbPure_of_mem_eigenspace`, `seqProbPure_ne_of_eigenstate`, `commutingTwoQubitObservables`, `admitsStateUpdating_commutingTwoQubitObservables`, `incompatibleTwoQubitObservables`, `seqProbPure_ket00_pauliZOp_pauliXOp_ne`, `not_admitsStateUpdating_incompatibleTwoQubitObservables`, `rhoMixed`, `probDensity_rhoMixed_pauliZOp_one` |
