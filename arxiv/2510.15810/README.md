# Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation (`arXiv:2510.15810v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the semi-infinite MINLP system model and exact MILP reformulation from
*Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal Timeslot
Allocation and Beam Selection* (`arXiv:2510.15810v2`), verified strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement notes and compiling counterexamples for the compiled LaTeX source of
`arXiv:2510.15810v2` (the source archive). All verified declarations depend strictly
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Worst-Case Combinatorial Count in Section III Remark (`sections/proposed-approach.tex`, Remark)

- **Source statement**: At the end of Section III (`sections/proposed-approach.tex`, line 238), the
  Remark states that the worst-case computational complexity of solving
  $\mathcal{P}'(\boldsymbol{\Omega}')$ is
  $\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}} L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$,
  and reduces this to $L_{\mathrm{rx}}^{M_{\mathrm{sen}}} L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$
  when the first $M_{\mathrm{sen}}$ timeslots are allocated for sensing and the remaining slots for
  communication.
- **Note**: Even under exact equality $\sum_{s \in \mathcal{S}} \zeta_s = M_{\mathrm{sen}}$
  and all slots active ($\gamma_s = 1$), constraints $\mathrm{C}_3$ and $\mathrm{C}_6$ require a
  transmit codeword selection $\chi_{b,s}$ in every active slot, including every sensing slot
  (because $\zeta_s = 1 \implies \gamma_s = 1 \implies \sum_b \chi_{b,s} = 1$). Consequently, a
  sensing slot requires choosing both a receive beam ($L_{\mathrm{rx}}$ options) and a transmit beam
  ($L_{\mathrm{tx}}$ options), giving $(L_{\mathrm{tx}} L_{\mathrm{rx}})^{M_{\mathrm{sen}}}$
  beam-pair combinations on the sensing slots rather than $L_{\mathrm{rx}}^{M_{\mathrm{sen}}}$
  (and additionally $\mathrm{C}_1, \mathrm{C}_4, \mathrm{C}_{13}$ permit $\sum_s \zeta_s > M_{\mathrm{sen}}$,
  concurrent ISAC operation $\kappa_s = \zeta_s = 1$, and idle slots $\gamma_s = 0$).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2510_15810.arbitrarySensingSlots_worstCase_card` and
    `Papers.arxiv_2510_15810.fixedSensingSlots_worstCase_card` (`Complexity.lean`) verify the two
    combinatorial identities for the restricted schedule model `SlotBeamSchedule` (where transmit
    beams are only assigned to the $S - M_{\mathrm{sen}}$ non-sensing slots).
  - `Papers.arxiv_2510_15810.remark_complexity_undercounts` (`Errata.lean`) proves on a
    well-posed instance `remarkComplexityParams` ($S = M_{\mathrm{sen}} = 1$, $L_{\mathrm{tx}} = 2$,
    $L_{\mathrm{rx}} = 1$) that the Remark's expression equals $1$ whereas at least two distinct
    feasible solutions of $\mathcal{P}'(\boldsymbol{\Omega}')$ exist.

### 2. Epigraph Non-Uniqueness in Procedure 2 (`sections/proposed-approach.tex`, `proc:procedure-2`)

- **Source statement**: Procedure 2 (`sections/proposed-approach.tex`, lines 103--129) splits
  $\mathrm{E}_{\mathrm{aux},3}$ into $\mathrm{E}_1$ ($z_s \geq 0$), $\mathrm{E}_2$
  ($|\mathbf{r}_s^{\mathrm{H}}\mathbf{A}(\theta)\mathbf{t}_s|^2 \geq z_s$), and $\mathrm{E}_3$,
  introducing $z_s$ as an auxiliary variable.
- **Note**: While the feasible objective set $\{f'(\boldsymbol{\Omega}') \mid
  \boldsymbol{\Omega}' \in \mathcal{X}'\}$ equals $\{f(\boldsymbol{\Omega}) \mid
  \boldsymbol{\Omega} \in \mathcal{X}\}$ (`problem_equiv`), the epigraph variable $z_s$ is not
  uniquely determined by a feasible original schedule $\boldsymbol{\Omega}$ whenever the sensing
  signal power strictly exceeds the worst-case interference-plus-noise lower bound in
  $\mathrm{E}_3$. Any $z_s$ in the closed interval between the $\mathrm{E}_3$ right-hand side and
  the $\mathrm{E}_2$ left-hand side is feasible in $\mathcal{X}'$.
- **Witness**: `Papers.arxiv_2510_15810.proc2_nonunique_z_witness` (`Errata.lean`) constructs two
  distinct feasible reformulated points on `remarkComplexityParams` with the same original
  schedule (`reformToOrig` projection) and different `z` values (`1 / 2` and `1 / 4`).

## Source & Attribution

- **Title**: *Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal Timeslot Allocation and Beam Selection*
- **Author(s)**: Luis F. Abanto-Leon, Setareh Maghsudi
- **Copyright**: Copyright © 2025 Luis F. Abanto-Leon, Setareh Maghsudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15810 (`arXiv:2510.15810v2`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Verified scope**: All analytical definitions, constraints, reformulation procedures, global
  equivalence, and combinatorial search-space counts from Sections II and III of `arXiv:2510.15810v2`
  are formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  reusing `Optimization.IsMcCormickEnv` from `PaperLib.Optimization.McCormick.Basic` for binary
  product linearization.
- **Empirical / numerical boundary**: Section IV (`sections/simulation-results.tex`, Scenarios I--IV)
  reports Monte Carlo numerical experiments using 3GPP UMa channel parameters and MILP solver plots;
  those simulation outputs and figures are empirical evaluations rather than mathematical theorems
  and are outside the theorem scope.
- **Statement clarifications**: Two minor discrepancies in Section III (`sections/proposed-approach.tex`,
  Remark worst-case cardinality expression and Procedure 2 epigraph variable non-uniqueness) are
  documented with compiling witnesses in `## Formalization Notes` and
  `Papers/arxiv_2510_15810/Errata.lean`.

## Module Map

- `Papers/arxiv_2510_15810.lean` (`Papers.arxiv_2510_15810`): Root module re-exporting all five
  paper modules.
- `Papers/arxiv_2510_15810/SystemModel.lean`: Physical parameters `SystemParams`, well-posedness
  `SystemParams.IsWellPosed`, ULA steering vectors `steeringVec`, near-field direct SI channel
  `directSiChannel`, uncertainty set `residualSiSet`, original MINLP variables `OriginalVars`,
  constraints $\mathrm{C}_1$--$\mathrm{C}_{13}$, throughput objective `throughputObj`,
  feasibility predicate `IsOrigFeasible`, and `benchmarkParams` witness.
- `Papers/arxiv_2510_15810/ReformulationDefs.lean`: Reformulated MILP variables `ReformulatedVars`,
  constraints $\mathrm{D}_1$--$\mathrm{D}_4$, $\mathrm{E}_1$--$\mathrm{E}_3$,
  $\mathrm{F}_1$--$\mathrm{F}_4$, $\mathrm{G}_1$--$\mathrm{G}_6$, objective
  `reformThroughputObj`, feasible domain `IsReformFeasible`, constructive maps `origToReform` and
  `reformToOrig`, and `SlotBeamSchedule`.
- `Papers/arxiv_2510_15810/Reformulation.lean`: Formal proofs of Procedures 1--4
  (`proc1_objective_eq`, `proc2_sensing_iff`, `proc3_activeOr_iff`, `proc4_sensing_iff`) and the
  global equivalence `problem_equiv` between $\mathcal{P}(\boldsymbol{\Omega})$ and
  $\mathcal{P}'(\boldsymbol{\Omega}')$.
- `Papers/arxiv_2510_15810/Complexity.lean`: Combinatorial cardinality formulas
  `arbitrarySensingSlots_worstCase_card` and `fixedSensingSlots_worstCase_card` from the Remark.
- `Papers/arxiv_2510_15810/Errata.lean`: Joint non-vacuity theorem
  `benchmark_reform_feasible_pos` and explicit counterexample witnesses `remark_complexity_undercounts`
  and `proc2_nonunique_z_witness`.
