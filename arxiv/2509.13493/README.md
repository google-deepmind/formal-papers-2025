# Reinforced Dynamics for Interacting Agents in Competitive or Cooperative Environments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Paper**: *Reinforced dynamics for interacting agents in competitive or cooperative environments*
- **Authors**: Michele Aleandri, Paolo Dai Pra, and Ida Germana Minelli
- **Reference**: `arXiv:2509.13493` ([arXiv](https://arxiv.org/abs/2509.13493)), DOI `10.1214/26-ecp799`, *Electronic Communications in Probability* (2026)

## Formalization Notes

All references below are to the compiled source `Main-arxiv.tex` (`arXiv:2509.13493`). Counterexamples and amended theorems are formalized under standard Lean axioms inside `namespace Papers.arxiv_2509_13493`.

### Statement Discrepancies with Compiling Counterexamples

#### 1. Missing Directed Reachability Hypothesis in Forced Convergence
- **Compiled location**: Section 3.1, standing assumption at line 374 and Theorem 3.1 / Remark 2 at lines 392–416.
- **Note**: Line 374 assumes only that the interaction matrix $\mathbf{A}$ is row-substochastic ($\alpha_i = \sum_j \alpha_{ij} \le 1$ for all $i$) with at least one strictly substochastic row ($\alpha_h < 1$), without assuming irreducibility or directed reachability from every vertex to a strictly substochastic row. However, the proof at line 405 invokes Theorem 2.6(ii), which requires irreducibility. When an isolated closed class has row sums equal to `1`, $\mathbf{K}$ can be singular and initial-condition-independent convergence fails.
- **Compiling counterexample**: `erratumForcing_counterexample` (`Papers/arxiv_2509_13493/ForcingDynamics.lean`), using the two-agent reducible matrix `erratumForcingMatrix = ![![1, 0], ![0, 0]]` (`∑ j, A 0 j = 1`, `∑ j, A 1 j = 0`), `urnStepSize 1`, constant forcing `![1 / 2, 0]`, and `P = Measure.dirac ()`. Both `![0, 0]` and `![1, 0]` satisfy both `IsCompetitiveForcingDynamics` and `IsCooperativeForcingDynamics`, yet `competitiveK erratumForcingMatrix` and `cooperativeK erratumForcingMatrix` are singular and no common limit exists.
- **Formalization**: `competitiveForcing_isUnit_and_ae_tendsto` and `cooperativeForcing_isUnit_and_ae_tendsto` (with irreducible corollaries `*_of_irreducible` in `Papers/arxiv_2509_13493/ForcingDynamics.lean`) add the sharp Taussky reachability hypothesis `∀ i : V, ∃ h : V, Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1`, which holds automatically on every higher-level strongly connected class of a reducible graph (`isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ`).

#### 2. Identity-Matrix Sign Typo in Reducible Competitive Equilibrium Formula
- **Compiled location**: Section 3.2 (Theorem 3.2), display at line 565 (versus lines 389 and 516).
- **Note**: In the statement of Theorem 3.2 (Section 3.2), line 565 displays $\mathbf{K}_{(m,h)} = 2\,\mathrm{diag}(\mathbf{A}_{m,h}) + \mathrm{I}_{N_{m,h}} - \mathbf{A}_{m,h}$ for competitive higher-level classes $T_{m,h}$, whereas equations (3.6) (line 389), (3.7) (line 516), (3.8), and (3.9) define $\mathbf{K}_{(m,h)} = 2\,\mathrm{diag}(\mathbf{A}_{m,h}) - \mathrm{I}_{N_{m,h}} - \mathbf{A}_{m,h}$.
- **Compiling counterexample**: `erratumReducible_counterexample` (`Papers/arxiv_2509_13493/BoundaryCounterexamples.lean`), using the two-agent reducible row-stochastic matrix `erratumReducibleMatrix = ![![1, 0], ![1 / 2, 1 / 2]]` (`C₀ = {0}` at level `0`, `C₁ = {1}` at level `1`), `urnStepSize 1`, and stationary mixed trajectory `Z_n ≡ ![0, 1]`. For `Z_∞(0) = 0`, the level-`1` forcing drift is `q = 1 / 2`, where `-(competitiveK A₁₁)⁻¹ *ᵥ q = 1` matches the limit `Z_n(1) → 1`, whereas the literal line-565 formula `erratumReducibleWrongK A₁₁ = !![3 / 2]` predicts `-1 / 3 ∉ [0, 1]`.
- **Formalization**: `reducible_mixed_ae_convergence` (`Papers/arxiv_2509_13493/ReducibleConvergence.lean`), `reducible_two_class_ae_convergence` (`Papers/arxiv_2509_13493/ReducibleConvergence.lean`), and `reducible_mixed_with_stubborn_ae_convergence` (`Papers/arxiv_2509_13493/StubbornAgents.lean`) all state the higher-level competitive equilibrium in terms of `competitiveK` (`2 diag(A_{m,h}) - I_{N_{m,h}} - A_{m,h}`).

#### 3. Missing Conditional Uncorrelatedness and Non-Polarity Hypotheses for Non-Degeneracy
- **Compiled location**: Section 2, Theorem 2.1 (line 232) and Theorem 2.5 (lines 285–296); Section 3.2, Theorem 3.2 (lines 553–556).
- **Note**: Theorems 2.1, 2.5, and 3.2 conclude $P(Z_\infty = x) < 1$ for every $x \in [0, 1]$ without stating conditional uncorrelatedness of the component innovations $(Y_{n+1}(i))_i$ given $\mathcal{F}_n$ or ruling out deterministic polar initializations (such as $Z_0 \equiv 0$, $Z_0 \equiv 1$, or $(0, 1)$ on a bipartite partition $(I, J)$). In addition, Theorem 2.5 inherits strong connectivity of the interaction graph implicitly from Section 2's context without restating it in the theorem block.
- **Compiling counterexamples**:
  - `cooperative_polar_counterexample_prob_eq_one` and `competitive_bipartite_polar_counterexample_prob_eq_one` (`Papers/arxiv_2509_13493/IrreducibleConvergence.lean`): on `Fin 2` with `swapStochastic = ![![0, 1], ![1, 0]]`, `urnStepSize 1`, and `P = Measure.dirac ()`, the deterministic trajectories `Z ≡ 0` (cooperative) and `Z ≡ ![1, 0]` (bipartite competitive) satisfy all stated hypotheses including `IsCondUncorrelated`, yet yield `P {ω | Z_inf ω = 0} = 1` and `P {ω | Z_inf ω = 1} = 1`.
  - `cooperative_nonpolar_correlated_counterexample` (`Papers/arxiv_2509_13493/BoundaryCounterexamples.lean`): on `ℕ → unitInterval` with uniform product measure `antiCorrMeasure` and deterministic non-polar initialization `Z 0 = ![0, 1]` under `swapStochastic` and `urnStepSize 1`, anti-correlated `{0, 1}` innovations satisfy `IsCooperativeDynamics` while preserving `Z_n(0) + Z_n(1) = 1`, forcing `P {ω | Z_inf ω = 1 / 2} = 1`.
- **Formalization**: `cooperative_convergence_and_nondegenerate`, `competitive_bipartite_convergence_and_nondegenerate`, `competitive_irreducible_convergence`, `reducible_mixed_ae_convergence`, `reducible_two_class_ae_convergence`, and `reducible_mixed_with_stubborn_ae_convergence` include `(interactionDigraph A).IsStronglyConnected` on level-`0` classes and guard `P {ω | Z_inf ω = x} < 1` by `IsCondUncorrelated` and non-polarity of `Z 0`.

### Boundary Notes

- **One-vertex (`N = 1`) edge case**: In `Main-arxiv.tex` lines 242 and 263, nonempty bipartition parts $V_1, V_2 \neq \emptyset$ and strict negativity $k_{ii} = \alpha_{ii} - 1 < 0$ reflect an implicit $N \ge 2$ convention (`oneVertex_boundary_properties` in `Papers/arxiv_2509_13493/BoundaryCounterexamples.lean` records that `oneVertexStochastic = !![1]` has `competitiveK = 0` and admits no partition into two nonempty subsets; `SimpleGraph.IsBipartite` holds via `(Set.univ, ∅)`, so `isUnit_competitiveK_iff_not_isBipartite` holds even on `Fin 1`).
- **Zero initial balls (`m = 0`)**: For the Polya urn step-size family $r_n = 1 / (m + n + 1)$ (`Main-arxiv.tex` line 206), `m ≥ 1` is required so that $r_0 < 1$ (`not_isStepSize_urnStepSize_zero` in `Papers/arxiv_2509_13493/BoundaryCounterexamples.lean`).

## Source & Attribution

- **Title**: *Reinforced dynamics for interacting agents in competitive or cooperative environments*
- **Author(s)**: Michele Aleandri, Paolo Dai Pra, Ida Germana Minelli
- **Copyright**: Copyright © 2026 Michele Aleandri, Paolo Dai Pra, Ida Germana Minelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13493 (`arXiv:2509.13493v1`); DOI: https://doi.org/10.1214/26-ecp799; *Electronic Communications in Probability*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, non-vacuity witnesses, and counterexamples live inside `namespace Papers.arxiv_2509_13493` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorems assumed.

Every formalizable result from the compiled source (`Main-arxiv.tex`) is proved, subject to the statement repairs documented with compiling counterexamples in `## Formalization Notes`:

1. **Forced convergence reachability**: Theorem 3.1 and Remark 2 (`ForcingDynamics.lean`) require directed reachability from every agent to at least one strictly substochastic row (or strong connectivity of `interactionDigraph A`).
2. **Reducible competitive drift sign**: The reducible competitive equilibrium formula in Theorem 3.2 (Section 3.2) uses `competitiveK = 2 diag(A_{m,h}) - I_{N_{m,h}} - A_{m,h}` rather than the `+ I_{N_{m,h}}` typo at `Main-arxiv.tex` line 565 (`ReducibleConvergence.lean`, `BoundaryCounterexamples.lean`).
3. **Limiting non-degeneracy hypotheses**: Theorems 2.5 and 2.1 (and the level-`0` conclusions in Theorem 3.2) include strong connectivity of the level-`0` class together with conditional uncorrelatedness (`IsCondUncorrelated`) and non-polarity of the initial state `Z 0` to rule out degenerate point-mass limits (`IrreducibleConvergence.lean`, `BoundaryCounterexamples.lean`).
4. **Informal prose remark**: Remark 1 at the end of Section 2 (`Main-arxiv.tex`, lines 338–340) is an expository discussion of potential fluctuation/CLT extensions (explicitly noting that the non-diagonalizable bipartite case is open in the literature) and states no theorem.

## Module Map

- [`Papers/arxiv_2509_13493.lean`](Papers/arxiv_2509_13493/): Root umbrella module exporting all formalized submodules.
- [`Defs.lean`](Papers/arxiv_2509_13493/Defs.lean): Directed/undirected interaction graphs (`interactionDigraph`, `interactionGraph`), drift matrices (`competitiveK`, `cooperativeK`) and forcing vectors (`competitiveC`, `competitiveForcingC`, `cooperativeForcingC`), step-size predicates (`IsStepSize`, `urnStepSize`), and reinforced dynamics predicates (`IsCompetitiveDynamics`, `IsCooperativeDynamics`, `IsCompetitiveForcingDynamics`, `IsCooperativeForcingDynamics`, `IsMixedDynamics`, `IsCondUncorrelated`).
- [`Innovations.lean`](Papers/arxiv_2509_13493/Innovations.lean): Scalar and `EuclideanSpace ℝ V` martingale-difference innovations, uniform `L²` bounds, almost-sure vector-form stochastic approximation equations, and the bipartite spin-flip gauge `bipartiteFlip`.
- [`DriftSpectra.lean`](Papers/arxiv_2509_13493/DriftSpectra.lean): Markov chain periodicity iff graph bipartiteness (`even_matrixPeriod_iff_isBipartite`), invertibility criterion for `competitiveK` (`isUnit_competitiveK_iff_not_isBipartite`), Gershgorin eigenvalue localization and irreducible diagonal-dominance criteria, and Hurwitz stability / stationary distribution uniqueness.
- [`StochasticApprox.lean`](Papers/arxiv_2509_13493/StochasticApprox.lean): Bounded Robbins–Monro stochastic approximation convergence (`benaim_ae_tendsto`, `benaim_perturbed_ae_tendsto`) and Hurwitz-stable affine ODE equilibrium convergence (`hurwitz_affine_reinforced_ae_tendsto`).
- [`GraphHierarchy.lean`](Papers/arxiv_2509_13493/GraphHierarchy.lean): Inductive level decomposition (`sccAtLevel`, `sccUpToLevel`, `sccLevel`) of strongly connected classes, lower block-triangular structure (`diagBlock`, `influenceBlock`), level-`0` stochasticity, and Taussky reachability on higher levels.
- [`ForcingDynamics.lean`](Papers/arxiv_2509_13493/ForcingDynamics.lean): Competitive and cooperative forced convergence under Taussky reachability and irreducible substochasticity, plus the reducible forcing counterexample (`erratumForcing_counterexample`) and non-vacuity witness (`exists_irreducible_forcing_nonvacuous_witness`).
- [`IrreducibleConvergence.lean`](Papers/arxiv_2509_13493/IrreducibleConvergence.lean): Cooperative almost-sure synchronization (`cooperative_ae_synchronization`, `cooperative_convergence_and_nondegenerate`), the irreducible competitive bipartite/non-bipartite convergence dichotomy (`competitive_irreducible_convergence`), and polar non-degeneracy counterexamples.
- [`ReducibleForcing.lean`](Papers/arxiv_2509_13493/ReducibleForcing.lean): Finite-subtype class blocks (`finsetDiagBlock`, `finsetInfluenceBlock`), class subprocesses (`finsetState`), normalized inter-class forcing (`finsetCompetitiveForcing`, `finsetCooperativeForcing`), and dynamics-reduction lemmas.
- [`ReducibleConvergence.lean`](Papers/arxiv_2509_13493/ReducibleConvergence.lean): Main mixed reducible convergence theorem (`reducible_mixed_ae_convergence`), two-class `(R₁, T₁)` corollary (`reducible_two_class_ae_convergence`), and a four-agent multi-level mixed witness (`exists_reducible_mixed_nonvacuous_witness`).
- [`StubbornAgents.lean`](Papers/arxiv_2509_13493/StubbornAgents.lean): Extension to closed stubborn agents at level `0` (`IsStubbornAgent`, `IsMixedWithStubbornDynamics`, `reducible_mixed_with_stubborn_ae_convergence`) and a three-agent random stubborn witness (`exists_stubborn_mixed_nonvacuous_witness`).
- [`BoundaryCounterexamples.lean`](Papers/arxiv_2509_13493/BoundaryCounterexamples.lean): Reducible competitive `+ I` sign-error counterexample (`erratumReducible_counterexample`), infinite-product non-polar correlated-innovation counterexample (`cooperative_nonpolar_correlated_counterexample`), and `N = 1` / `m = 0` boundary verifications.

## Source Mapping

| Source item (`Main-arxiv.tex`) | Lean declarations |
|:--- |:--- |
| Section 2, eqs. (2.1)–(2.2) | `IsStepSize`, `urnStepSize`, `IsCompetitiveDynamics`, `competitiveK`, `competitiveC`, `ae_vecState_succ_competitive` |
| Theorem 2.1 | `competitive_irreducible_convergence`, `competitive_ae_tendsto_half_of_not_isBipartite`, `competitive_bipartite_ae_synchronization`, `competitive_bipartite_convergence_and_nondegenerate` |
| Lemma 2.2 | `even_matrixPeriod_iff_isBipartite` |
| Proposition 2.3 | `isUnit_competitiveK_iff_not_isBipartite` |
| Theorem 2.4 | `benaim_ae_tendsto`, `benaim_perturbed_ae_tendsto` |
| Theorem 2.5 | `cooperative_ae_synchronization`, `cooperative_convergence_and_nondegenerate` |
| Theorem 2.6 | `gershgorin_re_neg_of_diag_nonpos`, `gershgorin_re_neg_of_nonpos`, `gershgorin_isUnit_of_irreducible` |
| Section 3, eqs. (3.1)–(3.4) | `reducible_two_class_ae_convergence` |
| Section 3.1, eqs. (3.5)–(3.6), Theorem 3.1 | `IsCompetitiveForcingDynamics`, `competitiveForcing_isUnit_and_ae_tendsto`, `competitiveForcing_isUnit_and_ae_tendsto_of_irreducible` |
| Remark 2 | `IsCooperativeForcingDynamics`, `cooperativeForcing_isUnit_and_ae_tendsto`, `cooperativeForcing_isUnit_and_ae_tendsto_of_irreducible` |
| Section 3.2, hierarchical decomposition | `sccAtLevel`, `sccUpToLevel`, `sccLevel`, `diagBlock`, `influenceBlock`, `finsetDiagBlock`, `finsetInfluenceBlock` |
| Section 3.2, Theorem 3.2 | `reducible_mixed_ae_convergence` |
| Section 3.2, Remark 3 (Stubborn Agents) | `IsStubbornAgent`, `IsMixedWithStubbornDynamics`, `reducible_mixed_with_stubborn_ae_convergence` |
