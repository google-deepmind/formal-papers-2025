# Formalization of *On the Closedness of Ergodic Measures in a Characteristic Class* (`arXiv:2510.26564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the closedness of ergodic measures in a characteristic class*
- **Author(s)**: Sejal Babel, Martha Łącka
- **Copyright**: Copyright © 2025 Sejal Babel, Martha Łącka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26564 (`arXiv:2510.26564v1`); DOI: https://doi.org/10.4064/cm9572-4-2025; *Colloquium Mathematicum* 178 (2025), 41–47
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Foundational Scope

- **Source file**: `main.tex` (`arXiv:2510.26564v1`)
- **Lean root module**: `Papers/arxiv-2510.26564.lean` (all paper declarations reside in `namespace Papers.arxiv_2510_26564`)
- **External citations & prerequisites**: Every external result cited in the paper — De la Rue's mod-$0$ factor–joining characterization ([TDLR, Prop. 2.7]), Bogachev's countable null-boundary topological basis lemma ([bogachev07, Prop. 8.2.8]), Kwietniak–Łącka–Oprocha's Besicovitch pseudometric equivalence and quasi-generic limit/ergodicity theorem ([KLO2, Lemma 2, Lemma 6, Thm. 15]), ergodic decomposition uniqueness, and Babel–Can–Kwietniak–Oprocha's $\bar{\rho}$-to-$D_B^{\mathbf{n}}$ realization ([Spec, Cor. 7.6]) — is proved unconditionally under standard Lean axioms in `PaperLib`.

## Module Map

### Supporting `PaperLib` Infrastructure

- `PaperLib/Dynamics/Ergodic/FactorJoining.lean`:
  almost-everywhere measurable factors `MeasureTheory.IsMeasureFactor`, mod-$0$ sub-$\sigma$-algebra inclusion `MeasureTheory.IsSubsigmaModZero`, De la Rue's factor–joining characterization `MeasureTheory.isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero` on compact metric Borel spaces via dyadic rational Urysohn separation and measurable sections, and countable/indexed joinings `MeasureTheory.IsIndexedJoining`, `MeasureTheory.indexedJoinings`, `MeasureTheory.ergodicIndexedJoinings`.
- `PaperLib/Dynamics/AverageShadowing/QuasiGeneric.lean`:
  subsequence upper asymptotic density `Dynamics.upperDensityAlong`, subsequence orbit Besicovitch pseudometrics `Dynamics.orbitBesicovitchDistAlong` and `Dynamics.orbitBesicovitchDensityDistAlong` with Kwietniak–Łącka–Oprocha quantitative bounds, quasi-generic points `Dynamics.IsQuasiGenericPoint` and generic points `Dynamics.genericPoints`, Bogachev's countable null-boundary basis theorem `MeasureTheory.exists_countable_isTopologicalBasis_measure_frontier_eq_zero`, the subsequence Besicovitch quasi-generic/ergodicity limit theorem `Dynamics.exists_isQuasiGenericPoint_of_tendsto_orbitBesicovitchDistAlong_zero`, and the BCKO realization theorem `Dynamics.exists_quasiGenericPoint_tendsto_orbitBesicovitchDistAlong_of_tendsto_joiningDist`.

### Paper Formalization (`namespace Papers.arxiv_2510_26564`)

- `Papers/arxiv-2510.26564/Defs.lean`:
  - Theorem 2.1 (label `thm:Factor`): `Papers.arxiv_2510_26564.isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant` and compiling finite counterexample on `Fin 3` and `Bool` (`Papers.arxiv_2510_26564.exists_joining_isSubsigmaModZero_not_exists_semiconj`).
  - Definition 2.2 (label `Characteristic class`): universe-polymorphic `Papers.arxiv_2510_26564.IsCharacteristicClass`, `Papers.arxiv_2510_26564.isCharacteristicClass_iff_nat`, `Papers.arxiv_2510_26564.characteristicMeasures`, `Papers.arxiv_2510_26564.ergodicCharacteristicMeasures`, `Papers.arxiv_2510_26564.genericCharacteristicPoints`, and `Papers.arxiv_2510_26564.quasiGenericCharacteristicPoints`.
  - Definitions 2.3 & 2.4 (labels `def:D_B-along`, `defn:rho_bar_metric`): topological/metric carriers `Papers.arxiv_2510_26564.BesicovitchOrbitSpace` (`PseudoMetricSpace`), `Papers.arxiv_2510_26564.BesicovitchOrbitSpaceAlong` (`PseudoMetricSpace`), and `Papers.arxiv_2510_26564.JoiningMetricSpace` (`MetricSpace`), together with `Papers.arxiv_2510_26564.JoiningMetricSpace.continuous_val` showing that the $\bar{\rho}$-topology refines the weak* topology.
  - Benchmark characteristic class `Papers.arxiv_2510_26564.IsRigidAlong` (`Papers.arxiv_2510_26564.isCharacteristicClass_isRigidAlong`), parity witnesses on `Bool`, and `Papers.arxiv_2510_26564.not_isCharacteristicClass_ergodic`.
- `Papers/arxiv-2510.26564/JoiningTheorem.lean`:
  - Subsequence pseudometric convergence equivalence (label `defn:equivalent-pseudometric-along-subseq`): `Papers.arxiv_2510_26564.tendsto_orbitBesicovitchDistAlong_zero_iff_tendsto_orbitBesicovitchDensityDistAlong_zero`.
  - Lemma 3.1 (label `lem:Generating_partition`): `Papers.arxiv_2510_26564.exists_countable_isTopologicalBasis_frontier_eq_zero_seq`.
  - Theorem 3.2 (label `thm:Besicovitch-quasi-genericity-and-ergodicity`): `Papers.arxiv_2510_26564.exists_quasiGeneric_weakStar_and_ergodic_of_tendsto_orbitBesicovitchDistAlong_zero`.
  - Theorem 3.3 (label `joining_thm`): `Papers.arxiv_2510_26564.exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero` (both the general joining in `indexedJoinings` and the ergodic "Furthermore" upgrade in `ergodicIndexedJoinings` via `PaperLib.Probability.Ergodic.ErgodicDecomposition`).
  - Lemma 3.5 (label `Besicovitch_rho_bar`): `Papers.arxiv_2510_26564.exists_quasiGenericPoint_of_tendsto_joiningDist_zero`.
- `Papers/arxiv-2510.26564/Closedness.lean`:
  - Corollary 3.4 (`main.tex`, lines 367–373): `Papers.arxiv_2510_26564.isClosed_genericCharacteristicPoints`, `Papers.arxiv_2510_26564.mem_genericCharacteristicPoints_of_tendsto_orbitBesicovitchDist_zero`, `Papers.arxiv_2510_26564.isClosed_quasiGenericCharacteristicPoints`, and `Papers.arxiv_2510_26564.mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero`. (In the source statement, an increasing sequence $\mathbf{n} \subset \mathbb{N}$ is introduced before concluding $D_B$-closedness of $\mathrm{Gen}(\mathscr{C})$; formalizing both `genericCharacteristicPoints` under $D_B$ and `quasiGenericCharacteristicPoints` under $D_B^{\mathbf{n}}$ captures both readings without an unused binder.)
  - Corollary 3.6 (label `Cor:Characteristic_rho_bar`): `Papers.arxiv_2510_26564.isClosed_ergodicCharacteristicMeasures` and `Papers.arxiv_2510_26564.mem_ergodicCharacteristicMeasures_of_tendsto_joiningDist_zero`.
  - Intended-domain joint non-vacuity and strict class separation witness: `Papers.arxiv_2510_26564.exists_intendedDomain_characteristicClass_closedness_witness` on the compact cylinder `Set.Icc (0 : ℝ) 1 × UnitAddCircle`.

## Formalization Notes

- **Pointwise vs. mod-$0$ intertwining in Theorem 2.1 (label `thm:Factor`, `main.tex:167-177`, `arXiv:2510.26564v1`)**:
  Section 2.2 (line 167) defines a factor of $(X, \mu, T)$ via a measurable map $\pi \colon X \to Y$ satisfying everywhere intertwining $\pi \circ T = S \circ \pi$ and $\pi_*(\mu) = \nu$, and Theorem 2.1 (label `thm:Factor`, lines 172–177, citing T. de la Rue [TDLR, Prop. 2.7]) asserts that $(Y, \nu, S)$ is a factor of $(X, \mu, T)$ if and only if there exists $\lambda \in J(\mu, \nu)$ with $\{X, \emptyset\} \otimes \mathcal{B}(Y) \subset \mathcal{B}(X) \otimes \{Y, \emptyset\} \pmod{\lambda}$. Under literal everywhere intertwining $\pi \circ T = S \circ \pi$, the backward implication does not hold for topological dynamical systems when $(X, T)$ admits $\mu$-null fixed points: `Papers.arxiv_2510_26564.exists_joining_isSubsigmaModZero_not_exists_semiconj` (`Papers/arxiv-2510.26564/Defs.lean`) constructs compact metric homeomorphisms $T \colon \mathrm{Fin}\,3 \simeq_t \mathrm{Fin}\,3$ (swapping $0 \leftrightarrow 1$ and fixing $2$) and $S = \mathrm{Bool.not} \colon \mathrm{Bool} \simeq_t \mathrm{Bool}$, ergodic invariant probability measures $\mu = \frac{1}{2}(\delta_0 + \delta_1)$ and $\nu = \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$, and a joining $\lambda \in J(\mu, \nu)$ satisfying the mod-$0$ $\sigma$-algebra inclusion, while proving that no map $\pi \colon \mathrm{Fin}\,3 \to \mathrm{Bool}$ satisfies $\pi \circ T = S \circ \pi$ everywhere (evaluating at $2$ forces $\pi(2) = \neg \pi(2)$). Replacing everywhere intertwining with $\mu$-almost-everywhere intertwining (`MeasureTheory.IsMeasureFactor`), matching the cited De la Rue [TDLR, Prop. 2.7], yields the full equivalence (`Papers.arxiv_2510_26564.isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant`) and allows Theorem 3.3 and Corollaries 3.4 and 3.6 to be proved unconditionally under standard Lean axioms.
