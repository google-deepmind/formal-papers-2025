# Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and Discrete-Phase Beamforming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Luis F. Abanto-Leon and Setareh Maghsudi, *"Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and Discrete-Phase Beamforming"* (`arXiv:2501.00201v1`), under standard Lean axioms.

## Formalization Notes

None.

All mathematical statements, definitions, and proofs in the compiled source of `arXiv:2501.00201v1` (*Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and Discrete-Phase Beamforming*, by Luis F. Abanto-Leon and Setareh Maghsudi) are consistent and verified under standard Lean axioms.

### Routine Contextual Hypotheses Made Explicit

- **Sequential constraint propagation in Section III**: In the sequential reformulation of problem $\mathcal{P}'$ into the MILP $\mathcal{P}''$, Proposition 3 replaces $(\mathrm{D}_3, \mathrm{E}_1)$ with $(\mathrm{F}_1, \mathrm{F}_2, \mathrm{F}_3)$ while retaining the active binary one-hot constraints $(\mathrm{D}_1, \mathrm{D}_2)$ from Proposition 1, and Proposition 5 replaces $\mathrm{G}_1$ with $(\mathrm{H}_1, \mathrm{H}_2)$ while retaining $(\mathrm{D}_1, \mathrm{D}_2)$ and the unit-interval constraint $\mathrm{G}_3: [\mathbf{Y}_{n,m}]_{l,i} \in [0, 1]$ from Proposition 4. In the formal statements `proposition3` and `proposition5`, those active contextual constraints are stated explicitly as hypotheses; sharpness counterexamples (`not_proposition3_without_constraintD1`, `not_proposition3_without_constraintD2`, and `not_proposition5_without_nonneg`) confirm that they are necessary for the standalone equivalences.
- **Standing physical positivity assumptions in Lemma 1**: Standard physical positivity conditions ($N \ge 1$, $P_{\mathrm{tx}} > 0$, $\alpha > 0$, $\sigma_{\mathrm{sen}}^2 > 0$, and nonempty angular sample grid $C \ge 1$) are stated explicitly in `hierarchical_weights_interval_separation` and `isOptimalP_hierarchical_iff_lex`.

## Source & Attribution

- **Title**: *Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and Discrete-Phase Beamforming*
- **Author(s)**: Luis F. Abanto-Leon, Setareh Maghsudi
- **Copyright**: Copyright © 2024 Luis F. Abanto-Leon, Setareh Maghsudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00201 (`arXiv:2501.00201v1`); IEEE Communications Letters, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, optimization formulations, and analytical results in Sections II–IV of `arXiv:2501.00201v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **System Model & Hierarchical Prioritization (Section II)**:
   - Discrete constant-modulus phase constellation $\mathcal{S} = \{\delta e^{j\phi_1}, \dots, \delta e^{j\phi_L}\}$ with $\delta = \sqrt{P_{\mathrm{tx}}/N}$, total radiated power identity $\|\mathbf{w}\|_2^2 = P_{\mathrm{tx}}$, and constraint $\mathrm{C}_1$.
   - Binary user admission control $\boldsymbol{\mu} \in \{0, 1\}^U$ ($\mathrm{C}_2$), communication SNR $\mathsf{SNR}_{\mathrm{com}, u}(\mathbf{w}) = \mathbf{w}^\mathrm{H} \widetilde{\mathbf{H}}_u \mathbf{w}$ with $\widetilde{\mathbf{H}}_u = \mathbf{h}_u \mathbf{h}_u^\mathrm{H} / \sigma_{\mathrm{com}}^2$, and decoding threshold constraint $\mathrm{C}_3$.
   - Monostatic ULA half-wavelength steering vector $\mathbf{a}(\theta)$ ($\|\mathbf{a}(\theta)\|_2^2 = N$), target response matrix $\mathbf{G}(\theta) = \alpha \mathbf{a}(\theta)\mathbf{a}^\mathrm{H}(\theta)$, normalized sensing SNR $\mathsf{SNR}_{\mathrm{sen}}(\mathbf{w}, \theta) = \mathbf{w}^\mathrm{H} \widetilde{\mathbf{G}}(\theta) \mathbf{w}$, discrete angular uncertainty grid $\Theta$, and constraints $\mathrm{C}_4$–$\mathrm{C}_5$.
   - Joint tradeoff objective $f(\boldsymbol{\mu}, \tau) = \rho_{\mathrm{com}} f_{\mathrm{com}}(\boldsymbol{\mu}) + \rho_{\mathrm{sen}} f_{\mathrm{sen}}(\tau)$, nonconvex MINLP $\mathcal{P}$, global attainment (`exists_isOptimalP`), hierarchical weights $\rho_{\mathrm{com}} = 1$ and $\rho_{\mathrm{sen}} = \frac{\sigma_{\mathrm{sen}}^2}{2 \alpha N P_{\mathrm{tx}}}$ (Lemma 1), non-overlapping interval separation, and two-tier lexicographic equivalence (`isOptimalP_hierarchical_iff_lex`).
2. **Exact MILP Reformulation (Section III)**:
   - Rank-one matrix lifting $\mathbf{W} = \mathbf{w}\mathbf{w}^\mathrm{H}$ ($\mathrm{C}_6$) and lifted problem $\mathcal{P}'$.
   - Equivalence chain from $\mathcal{P}$ and $\mathcal{P}'$ to the MILP $\mathcal{P}''$:
     - Proposition 1 (`proposition1`): one-hot binary phase selection $\mathrm{C}_1 \Leftrightarrow (\mathrm{D}_1, \mathrm{D}_2, \mathrm{D}_3)$.
     - Proposition 2 (`proposition2`): entrywise rank-one representation $\mathrm{C}_6 \Leftrightarrow \mathrm{E}_1$.
     - Proposition 3 (`proposition3`): Hermitian upper-triangular trace reduction $(\mathrm{D}_3, \mathrm{E}_1) \Leftrightarrow (\mathrm{F}_1, \mathrm{F}_2, \mathrm{F}_3)$ with $\mathbf{S} = \mathbf{s}^*\mathbf{s}^\mathrm{T}$.
     - Proposition 4 (`proposition4`): continuous $[0, 1]$ outer-product substitution $\mathrm{F}_1 \Leftrightarrow (\mathrm{G}_1, \mathrm{G}_2, \mathrm{G}_3)$.
     - Proposition 5 (`proposition5`): exact row/column marginal linearization $\mathrm{G}_1 \Leftrightarrow (\mathrm{H}_1, \mathrm{H}_2)$ (`simplex_outer_product_eq_iff`).
   - Linear placeholder reconstruction `matrixWOfY` eliminating $\mathbf{W}$ (`constraintF2_F3_G2_iff_eq_matrixWOfY`), full feasibility and global optimality equivalence between $\mathcal{P}$, $\mathcal{P}'$, and $\mathcal{P}''$ (`isOptimalP_iff_exists_isOptimalPDP`, `exists_isOptimalPDP`), and exhaustive-search cardinality $\mathcal{C}_{\mathrm{ES}} = 2^{QN} \sum_{i=0}^U \binom{U}{U - i} = 2^{QN + U}$ (`exhaustiveSearchComplexity_eq`, `card_searchSpace_eq`).
3. **Simulation Models, Mode Collapse, & Baselines (Section IV)**:
   - Rician fading channel vectors, 3GPP UMa logarithmic path loss (`umaPathLossDb_strictMono_dist`), $Q$-bit uniform phase grid, and monostatic radar reflection coefficient.
   - Exact mode collapse of the optimal beampattern to the sensing-only problem when $\Gamma_{\mathrm{th}} = 0$ (`isOptimalP_zero_threshold_iff`) or when $\Gamma_{\mathrm{th}}$ exceeds the channel capacity bound (`isOptimalP_infeasible_threshold_iff`, `high_threshold_beampattern_equiv_zero_threshold`).
   - Soundness of the conservative convex inner-approximation baseline `BL2` (`isFeasibleP_of_isFeasibleBL2`, `tradeoffObj_bl2_le_of_isOptimalP`), strict suboptimality witness (`exists_bl2_strictly_suboptimal_witness`), angular uncertainty monotonicity (`tradeoffObj_opt_le_of_subset_uncertainty`), and non-degenerate benchmark witnesses.

Empirical solver runtimes and numerical simulation curves in Section IV are experimental evaluations and are not formalized.

## Module Structure

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_00201.SystemModel` | Section II | `ConstraintC1`–`ConstraintC5`, `commSNR`, `sensingSNR`, `angleUncertaintySet`, `IsFeasibleP`, `IsOptimalP`, `hierarchicalSenWeight`, `hierarchical_weights_interval_separation`, `isOptimalP_hierarchical_iff_lex`, `exists_isOptimalP` |
| `Papers.arxiv_2501_00201.Reformulation` | Section III (`\label{sec:proposed-approach}`, `\label{thm:proposition-1}`–`\label{thm:proposition-5}`) | `ConstraintC6`, `ConstraintD1`–`ConstraintH2`, `IsFeasiblePPrime`, `IsFeasiblePDP`, `IsOptimalPDP`, `proposition1`–`proposition5`, `simplex_outer_product_eq_iff`, `matrixWOfY`, `isOptimalP_iff_exists_isOptimalPDP`, `exists_isOptimalPDP`, `exhaustiveSearchComplexity_eq` |
| `Papers.arxiv_2501_00201.ScenariosAndBaselines` | Section IV | `uniformPhaseGrid`, `ricianUserChannel`, `umaPathLossDb`, `radarReflectionCoeff`, `IsOptimalSensingOnly`, `high_threshold_beampattern_equiv_zero_threshold`, `IsFeasibleBL2`, `isFeasibleP_of_isFeasibleBL2`, `exists_bl2_strictly_suboptimal_witness`, `tradeoffObj_opt_le_of_subset_uncertainty` |
| `Papers.arxiv_2501_00201` | Paper umbrella | Re-exports all three paper modules |
