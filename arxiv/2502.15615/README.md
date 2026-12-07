# Formalization of `arXiv:2502.15615v3`: Sufficiency of the Counterfactual Account of Lüders' Rule to Rule Out Ontological Models of Quantum Mechanics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source `main.tex` (`arXiv:2502.15615v3`). Both items have compiling Lean counterexamples and amended statements proved in [`MainResults.lean`](Papers/arxiv_2502_15615/MainResults.lean).

### 1. Missing distinct-index assumption in Appendix A (`thm:kolmogorov`)

- **Source location**: `main.tex` (`arXiv:2502.15615v3`), Appendix A, Theorem `thm:kolmogorov` (ll. 770–795).
- **Note**: The theorem quantifies over *any finite sequence* $A_1, \dots, A_m \in \mathcal{O}$ without requiring the indices $A_1, \dots, A_m$ to be pairwise distinct (or imposing diagonal consistency $P[(A, A) \in \Delta_1 \times \Delta_2] = P[A \in \Delta_1 \cap \Delta_2]$).
  (Minor typographical slips also occur in the displayed equations of the same block: l. 776 repeats $A_1$ at index $m$ and Eq. `eq:kolmogorovViaSet` at l. 793 writes $\lambda_i$ for $\lambda_{A_i}$, though l. 799 clarifies $\bigcap_{i=1}^m f_{A_i}^{-1}(\Delta_i)$ with $f_{A_i}(\lambda) = \lambda_{A_i}$. In the proof of `prop:impossibility` at l. 925, the argument explicitly takes finite *subsets* $\{\hat{A}_1, \dots, \hat{A}_m\} \subset \mathcal{O}_S$.)
- **Counterexample (`kolmogorov_without_distinctness_counterexample`)**: Take the nonempty index set $\mathcal{O} = \mathrm{Unit}$ and finite sample space $\Lambda_{()} = \mathrm{Bool}$. For every finite sequence $A : \mathrm{Fin}\, m \to \mathrm{Unit}$, let $P[A \in \cdot]$ be the product of $m$ independent uniform Bernoulli($1/2$) measures (`iidBoolFamily A`). This family satisfies probability normalization, permutation invariance (condition (a)), and subsequence marginalization (condition (b)) for all finite sequences `Fin m → Unit` and index embeddings `Fin n ↪ Fin m`. However, no probability measure $\mu$ on $\mathrm{Unit} \to \mathrm{Bool}$ satisfies Eq. `eq:kolmogorovViaSet`, because the repeated-coordinate event $\{\lambda \mid \lambda_{()} \in \{\mathrm{true}\} \wedge \lambda_{()} \in \{\mathrm{false}\}\}$ is empty ($\mu$-measure $0$) whereas `iidBoolFamily (fun _ ↦ ())` assigns mass $(1/2) \cdot (1/2) = 1/4$ to $\{\mathrm{true}\} \times \{\mathrm{false}\}$.
- **Amended formalization**: `kolmogorov_finite_extension` and `existsUnique_kolmogorov_finite_extension` index finite marginals by injective embeddings `A : Fin m ↪ ι` (representing finite tuples of distinct coordinates, matching finite subsets `Finset ι` in Kolmogorov's theorem).

### 2. Missing dimension hypothesis $\dim_{\mathbb{C}} \mathcal{H} \ge 2$ in Section 6.2 (`cor:impossibility`)

- **Source location**: `main.tex` (`arXiv:2502.15615v3`), Section 6.2, Corollary `cor:impossibility` (ll. 603–606), under the standing setup of Section 2 (l. 94).
- **Note**: Section 2 (l. 94) defines a finite-dimensional quantum system via a finite-dimensional complex Hilbert space $\mathcal{H}$ without excluding dimension $1$ (or $0$). Corollary `cor:impossibility` states that no finite-dimensional quantum system admits a state-updating ontological model, claiming in l. 603 that incompatible observables are always present. When $\dim_{\mathbb{C}} \mathcal{H} = 1$, quantum states exist ($\mathrm{QuantumState}\;\mathbb{C}$ is nonempty), yet every self-adjoint operator is a real multiple of the identity, so all observables commute and are pairwise compatible; by `prop:impossibility`, the full set of observables admits a deterministic state-updating ontological model.
- **Counterexample (`cor_impossibility_one_dim_counterexample`)**: On $H = \mathbb{C}$, `Module.finrank ℂ ℂ = 1`, `QuantumState ℂ` is inhabited by `QuantumState.pure 1 norm_one`, `PairwiseCompatibleSet (Set.univ : Set (Observable ℂ))` holds, and `DeterministicOntologicalModel.canonicalModel` yields both a `DeterministicOntologicalModel` and a `StateUpdatingOntologicalModel` for all observables on `ℂ`.
- **Amended formalization**: `exists_noncompatible_observables`, `cor_impossibility`, and `cor_impossibility_not_exists` include the explicit hypothesis `2 ≤ Module.finrank ℂ H`, under which every finite-dimensional quantum system of dimension at least $2$ admits incompatible observables and no state-updating ontological model exists on any measurable ontic space.

## Source & Attribution

- **Title**: *Sufficiency of the counterfactual account of Lüders' rule to rule out ontological models of quantum mechanics*
- **Author(s)**: Alisson Tezzin, Bárbara Amaral, Jonte R. Hance
- **Copyright**: Copyright © 2025 Alisson Tezzin, Bárbara Amaral, Jonte R. Hance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15615 (`arXiv:2502.15615v3`); DOI: https://doi.org/10.1103/65zd-1lys; Phys. Rev. A 112, 052208 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate identities, lemmas, propositions, theorems, and corollaries in the compiled source (`main.tex`, version `arXiv:2502.15615v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses.

All declarations live in `namespace Papers.arxiv_2502_15615` and are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- observables as `selfAdjoint (H →L[ℂ] H)` and quantum states as `{ ρ : H →L[ℂ] H // QuantumInformation.IsDensityOperator (ρ : H →ₗ[ℂ] H) }`;
- spectral subspaces via `Module.End.eigenspace`, `Module.End.pointSpectralSubspace`, `Submodule.starProjection`, and symmetric continuous functional calculus;
- state-updating and deterministic ontological models via `ProbabilityTheory.Kernel`, `IsMarkovKernel`, `IsDeterministic`, `ProbabilityTheory.cond`, `MeasureTheory.ProbabilityMeasure`, and `MeasureTheory.tvDist`;
- product-space measures via `MeasureTheory.projectiveLimit`.

Two statements in the source require additional hypotheses for full mathematical validity: Appendix A Theorem `thm:kolmogorov` (distinct coordinate indices `Fin m ↪ ι`) and Section 6.2 Corollary `cor:impossibility` (`2 ≤ Module.finrank ℂ H`). Both amended statements and explicit Lean counterexamples to the unguarded formulations are included in `MainResults.lean` and detailed in `## Formalization Notes`. In Proposition 1 (`prop_impossibility`), the nonemptiness hypothesis on `O_S` is not needed (the empty scenario trivially admits a canonical deterministic model on `PUnit`), so the equivalence holds for every set of observables `O_S : Set (Observable H)`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Root re-export | Umbrella module export | [`Papers/arxiv_2502_15615.lean`](Papers/arxiv_2502_15615/) | Exports all submodules below |
| Section 2 (`sec:notation`) | Observables, states, spectrum, functional calculus, Born rule, pure states | [`QuantumSystem.lean`](Papers/arxiv_2502_15615/QuantumSystem.lean) | `Observable`, `QuantumState`, `expectation`, `Spectrum`, `spectralProjVal`, `spectralProj`, `funcCalc`, `prob`, `bornMeasure`, `QuantumState.eq_sum_pure`, `observable_eq_of_forall_expectation` |
| Section 3 (`sec:stateUpdate`) | Orthogonal splitting, minimal distance, Lüders rule, mixture decompositions | [`LudersRule.lean`](Papers/arxiv_2502_15615/LudersRule.lean) | `spectralProj_add_compl`, `spectralProj_minimal`, `prob_pure_eq_one_iff`, `ludersOp`, `ludersUpdate`, `ludersUpdateVal_pure`, `ludersUpdateVal_eq_sum_pure`, `ludersUpdate_eq_sum_disjoint`, `ludersUpdate_eq_sum_points` |
| Section 4 (`sec:compatibility`) | Sequential conditional and joint probabilities, finite-sequence Lüders operations | [`SequentialMeasurement.lean`](Papers/arxiv_2502_15615/SequentialMeasurement.lean) | `seqCondProb`, `seqProbVal`, `seqPairMeasure`, `seqProb`, `seqLudersOp`, `seqProbFin`, `seqLudersUpdate`, `seqCondProbFin`, `seqProbFin_eq_prod`, `seqProbFinMeasure` |
| Section 4 & App. B (`lemma:compatibility`) | Pairwise compatibility, Rehder criterion, non-disturbance, joint conditioning, $g(\hat{A}, \hat{B})$ | [`Compatibility.lean`](Papers/arxiv_2502_15615/Compatibility.lean) | `Compatible`, `PairwiseCompatibleSet`, `rehder_commute_of_sandwich`, `seqProjProd`, `seqProbFin_eq_expectation_prod_of_pairwise_commute`, `compatibility_iff`, `seqProb_univ_left_of_compatible`, `seqJointCondProb_eq_div`, `seqCondProb_funcCalc`, `jointFuncCalc` |
| Sections 5, 6.1, 7.2 & App. B (`def:ontologicalModel`, `def:detOntologicalModel`, `lemma:ontologicalModel`, `cor:DeterministicModel`, `lemma:deterministicUpdate`, `lemma:variationDistance`) | Ontological models, determinism equivalence, expectation/noncontextuality rules, conditioning laws, total variation minimality | [`OntologicalModels.lean`](Papers/arxiv_2502_15615/OntologicalModels.lean) | `kernelCondMeasure`, `StateUpdatingOntologicalModel`, `DeterministicOntologicalModel`, `exists_stateUpdating_deterministic_iff_exists_deterministic`, `StateUpdatingOntologicalModel.expectation_funcCalc_eq`, `StateUpdatingOntologicalModel.noncontextual_expectation_prod_eq`, `DeterministicOntologicalModel.cond_prob_eq`, `DeterministicOntologicalModel.cond_cond_eq`, `DeterministicOntologicalModel.cond_biUnion_eq`, `tvSupDist`, `tvSupDist_eq_iSup_abs`, `tvSupDist_detCondMeasure_eq_iInf` |
| Section 6.2 & App. A, B (`thm:kolmogorov`, `prop:impossibility`, `cor:impossibility`) | Repaired finite Kolmogorov extension, impossibility equivalence, repaired impossibility corollary, counterexamples, qubit witnesses | [`MainResults.lean`](Papers/arxiv_2502_15615/MainResults.lean) | `kolmogorov_finite_extension`, `existsUnique_kolmogorov_finite_extension`, `kolmogorov_without_distinctness_counterexample`, `PairwiseCompatibleSet.of_stateUpdatingModel`, `DeterministicOntologicalModel.canonicalModel`, `prop_impossibility`, `exists_noncompatible_observables`, `cor_impossibility`, `cor_impossibility_one_dim_counterexample`, `qubit_compatible_scenario_nonvacuous`, `qubit_impossibility_nonvacuous` |
