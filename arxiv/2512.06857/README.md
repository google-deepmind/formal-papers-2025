# On Laplace Transform on Semilattices (`arXiv:2512.06857v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Laplace transform on semitattices*
- **Author(s)**: A. R. Mirotin
- **Copyright**: Copyright © 2025 A. R. Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06857 (`arXiv:2512.06857v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization in Lean 4 (`v4.36.0`) of A. R. Mirotin's paper *"On Laplace transform on semilattices"* (`arXiv:2512.06857v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero unproven axioms or external pillars.

All paper-specific definitions, theorems, witnesses, and counterexamples live in `namespace Papers.arxiv_2512_06857` and are exported through [Papers/arxiv_2512_06857.lean](Papers/arxiv_2512_06857/).

Where three statements in `arXiv:2512.06857v1` are over-broad as written—(1) restricting support sets $U$ to *nonempty* open subsets in the semicharacter and topological inversion statements, (2) omitting explicit finiteness of the regular Borel measure $\mu$ in the topological inversion formula, and (3) asserting local compactness of every locally closed subset of the Vietoris hyperspace $\mathcal{K}(M)$ in the hit-and-miss topology without zero-dimensionality of $M$—we formalize both the sharp repaired theorems and compiling Lean counterexamples under all standing assumptions of the preprint (detailed under `## Formalization Notes` below).

## Module Organization & Paper Correspondence

| Paper Section / Item (`arXiv:2512.06857v1`) | Lean Module | Key Declarations (`Papers.arxiv_2512_06857`) |
| :--- | :--- | :--- |
| Section 1, Eq. (1.1)–(1.2), $\mathbb{I}_{\min}$, Def. 1.1 | [Semicharacters.lean](Papers/arxiv_2512_06857/Semicharacters.lean) | `semicharacter_spec_iff`, `bourbakiLaplaceTransform`, `unitIntervalMin_continuous_semicharacter_unique`, `BorelLaplaceDomain`, `borelLaplaceTransform` |
| Section 2.1, $\{0, 1\}$-dichotomy, Prop. 2.1 | [Semicharacters.lean](Papers/arxiv_2512_06857/Semicharacters.lean) | `setSemilattice_semicharacter_zero_or_one`, `discreteSemilattice_semicharacter_eq_supportIndicator`, `discreteSemilattice_semicharacter_iff`, `discreteSemilattice_empty_support_counterexample`, `discreteSemilattice_nonvacuity_witness` |
| Section 2.2, Ring $\mathfrak{R}$, $\mu_\Phi$, Eq. (2.1)–(2.3), Remark 2.1 | [DiscreteInversion.lean](Papers/arxiv_2512_06857/DiscreteInversion.lean) | `summableSetRing`, `phiMeasure`, `phiMeasure_apply`, `phiMeasure_laplaceTransform_finite`, `phiMeasure_laplaceTransform_hereditary`, `hereditaryFunctionLaplace_inversion` |
| Section 2.2, Example 2.2 ($C^*$-algebraic lattice Hamiltonians on $\mathbb{Z}^n$) | [DiscreteInversion.lean](Papers/arxiv_2512_06857/DiscreteInversion.lean) | `latticeHamiltonian_inversion`, `latticeHamiltonian_matrix2_witness` |
| Section 2.2, Eq. (2.5), Theorem 2.3, Eq. (2.4) | [DiscreteInversion.lean](Papers/arxiv_2512_06857/DiscreteInversion.lean) | `alternating_powerset_interval_sum`, `discrete_laplace_inversion_theorem`, `discrete_laplace_inversion_theorem_complex`, `discrete_laplace_inversion_infinite_witness` |
| Section 3, Examples 3.1–3.2, Hit-and-Miss Topology, Eq. (3.1), Lemma 3.3 | [TopologicalInversion.lean](Papers/arxiv_2512_06857/TopologicalInversion.lean) | `stoneBooleanAlgebra_openCompactSemilattice`, `compactZeroDim_base_openCompactSemilattice`, `hitMissSet_inter_eq`, `hitMiss_isTopologicalBasis_and_t2`, `hitMiss_isLawsonSemilattice` |
| Section 3, Remark 1 (Vietoris comparison & local compactness) | [TopologicalInversion.lean](Papers/arxiv_2512_06857/TopologicalInversion.lean) | `hitMissTopology_le_vietoris`, `hitMissTopology_isInducing_vietoris_of_zeroDimensional`, `hitMissTopology_locallyCompact_of_zeroDimensional_isLocallyClosed`, `remark_locallyC_locallyClosed_not_locallyCompact_counterexample` |
| Section 3.1, Prop. 3.4 & Eq. (3.2) | [TopologicalInversion.lean](Papers/arxiv_2512_06857/TopologicalInversion.lean) | `openCompactSemilattice_semicharacter_measurable_and_eq_supportIndicator`, `prop_semichar_top_empty_support_counterexample` |
| Section 3.2, Theorem 3.5 & Eq. (3.3) | [TopologicalInversion.lean](Papers/arxiv_2512_06857/TopologicalInversion.lean) | `topological_laplace_inversion_theorem`, `regular_borel_uniqueness_hitMissBasis`, `finite_regular_borel_uniqueness_laplace`, `theorem_laplace_inverse_top_infinite_regular_counterexample`, `theorem_laplace_inverse_top_empty_complement_witness`, `cantor_clopen_semilattice_joint_witness` |

## Formalization Notes

All citations below refer to A. R. Mirotin, *"On Laplace transform on semilattices"*, `arXiv:2512.06857v1` (`LaplaceTr.tex`).

1. **Inclusion of the empty support set $U = \varnothing$ in semicharacter descriptions and topological inversion (`LaplaceTr.tex:166`, `340`, `354`, `371–375`, `395`, `arXiv:2512.06857v1`)**:
   - Because $\varnothing \in \mathcal{S}$ is the identity element of $(\mathcal{S}, \cup)$, the map $\psi_\varnothing \colon \mathcal{S} \to \mathbb{C}$ given by $\psi_\varnothing(\varnothing) = 1$ and $\psi_\varnothing(A) = 0$ for $A \neq \varnothing$ is a valid Borel measurable semicharacter with $\{A \in \mathcal{S} : \psi_\varnothing(A) = 1\} = \{\varnothing\} = \mathcal{V}(M \setminus \varnothing; )$, and in Theorem `\ref{th:Laplace Inverse_Top}` the complement $M \setminus (F \cup U_1)$ equals $\varnothing$ whenever $F \cup U_1 = M$.
   - `Papers.arxiv_2512_06857.discreteSemilattice_empty_support_counterexample` and `Papers.arxiv_2512_06857.prop_semichar_top_empty_support_counterexample` construct $\psi_\varnothing$ on $\mathcal{S} = \mathcal{P}(\mathrm{Bool})$ and prove it is distinct from $\psi_U$ for every nonempty $U \subseteq \mathrm{Bool}$; `Papers.arxiv_2512_06857.theorem_laplace_inverse_top_empty_complement_witness` evaluates Eq. `\ref{Top_L-1}` when $F \cup U_1 = M$.
   - The sharp repaired theorems `Papers.arxiv_2512_06857.openCompactSemilattice_semicharacter_measurable_and_eq_supportIndicator` and `Papers.arxiv_2512_06857.topological_laplace_inversion_theorem` quantify over all open subsets $U \subseteq M$ (including $U = \varnothing$).

2. **Explicit finiteness of the regular Borel measure $\mu$ in Theorem `\ref{th:Laplace Inverse_Top}` (`LaplaceTr.tex:368`, `370–378`, `arXiv:2512.06857v1`)**:
   - Section 3.2 states that $\mu$ is a regular Borel measure on $\mathcal{S}$ without explicitly stating finiteness (`IsFiniteMeasure μ`), though evaluating $f(U) = \widetilde{\mu}(\psi_U)$ at $U = M$ (corresponding to $F = \varnothing$) requires $\mu(\mathcal{S}) < \infty$. For an infinite regular Borel measure, $\psi_{M \setminus F}$ need not be $\mu$-integrable and Eq. `\ref{Top_L-1}` can fail under Bochner-integral totalization.
   - `Papers.arxiv_2512_06857.theorem_laplace_inverse_top_infinite_regular_counterexample` constructs an infinite regular Borel measure $\mu = \sum_{k \in \mathbb{N}} \delta_{\{0, k+1\}}$ on the open-compact semilattice $\{A \subseteq \mathrm{OnePoint}\ \mathbb{N} : A\text{ finite},\ \infty \notin A\}$ where $\mu_{\mathbb{R}}(\mathcal{V}(\{2\}; \{1\})) = 1$ while $\psi_{M \setminus \{2\}}$ is not $\mu$-integrable and the Bochner-evaluated difference formula vanishes.
   - The sharp repaired results `Papers.arxiv_2512_06857.topological_laplace_inversion_theorem` and `Papers.arxiv_2512_06857.finite_regular_borel_uniqueness_laplace` require `[IsFiniteMeasure μ]`, while `Papers.arxiv_2512_06857.regular_borel_uniqueness_hitMissBasis` establishes uniqueness from hit-and-miss basis values for all `[Measure.Regular μ]` without finiteness.

3. **Zero-dimensionality for local compactness of locally closed subsets in Remark `\ref{locallyC}` (`LaplaceTr.tex:319–320`, `arXiv:2512.06857v1`)**:
   - Remark `\ref{locallyC}` notes that the hit-and-miss topology $\mathfrak{T}$ on $\mathcal{S}$ is coarser than the Vietoris ("myope") subspace topology induced from $\mathcal{K}(M)$, and asserts that $(\mathcal{S}, \mathfrak{T})$ is locally compact whenever $\mathcal{S}$ is locally closed in $\mathcal{K}(M)$. Passing to a coarser topology does not in general preserve local compactness without an additional hypothesis such as zero-dimensionality of $M$.
   - `Papers.arxiv_2512_06857.remark_locallyC_locallyClosed_not_locallyCompact_counterexample` constructs a compact Hausdorff space $M$ and an open-compact semilattice $\mathcal{S}$ that is locally closed in `TopologicalSpace.Compacts M` yet not locally compact in `TopologicalSpace.WithHitMiss (SetSemilattice S)`.
   - `Papers.arxiv_2512_06857.hitMissTopology_locallyCompact_of_zeroDimensional_isLocallyClosed` proves the sharp repaired statement under `[ZeroDimensionalSpace M]`.

## Non-Vacuity & Structural Witnesses

- `discreteSemilattice_nonvacuity_witness`: verifies the discrete semicharacter support theorem on the infinite semilattice of finite subsets of $\mathbb{N}$ for the set of even natural numbers.
- `latticeHamiltonian_matrix2_witness`: instantiates Example 2.2 on $\mathbb{Z}^2$ valued in the non-commutative $C^*$-algebra $M_2(\mathbb{C})$ with non-commuting Pauli-type interaction matrices.
- `discrete_laplace_inversion_infinite_witness`: verifies Theorem 2.3 on an infinite countable family $\mathcal{A} \in \mathfrak{R}$ over $\mathbb{N}$ with geometric weights $\Phi(A) = 2^{-(\sup A + 1)}$ and on the non-singleton $\{0, 1\}$.
- `cantor_clopen_semilattice_joint_witness`: instantiates Theorem 3.5 jointly on the uncountable Cantor space $\{0, 1\}^{\mathbb{N}}$ with the semilattice of all clopen sets, a finite regular Borel measure $\mu = 2\delta_{x_1} + \delta_{x_2}$, and a second-order hit-and-miss difference inversion identity.
