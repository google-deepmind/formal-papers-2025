# Lean 4 Formalization of `arXiv:2504.12944v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Luke Fairley, Rob Shone, Peter Jacko, and Jefferson Huang, *"A Bi-Objective Markov Decision Process Design approach to redundancy allocation with dynamic maintenance for a parallel system"*, `arXiv:2504.12944v2`.

**Scope**: All mathematical definitions, CTMDP dynamics, finite-horizon continuous-time cost limits, weakly accessible constant-gain Bellman optimality, LP and MILP formulations, structural theorems, propositions, lemmas, corollaries, dynamic programming state/action reductions, algorithms, event-rate scaling invariance results, analytical `6-20` benchmark calculations, locally repaired formulations, formal counterexamples to five minor compiled-source discrepancies, and joint non-vacuity witnesses are formalized in `Papers.arxiv_2504_12944` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental Gurobi/Julia runtime tables and empirical Pareto-front plots from Section 4 are computational solver benchmarks rather than mathematical claims and are outside the formalization scope; minor statement/algorithm discrepancies repaired during formalization are documented under [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *A Bi-Objective Markov Decision Process Design approach to redundancy allocation with dynamic maintenance for a parallel system*
- **Author(s)**: Luke Fairley, Rob Shone, Peter Jacko, Jefferson Huang
- **Copyright**: Copyright © 2025 Luke Fairley, Rob Shone, Peter Jacko, Jefferson Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12944 (`arXiv:2504.12944v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

Root export module: [`Papers/arxiv_2504_12944.lean`](Papers/arxiv_2504_12944/) (re-exports all thirteen modules below, whose declarations live inside `namespace Papers.arxiv_2504_12944`).

| Module | Mathematical Content |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2504_12944/Defs.lean) | Component & system states (`CompState`, `DMPState`), exact cardinalities (`card_compState`, `card_dmpState`), `failStep`/`repairStep`, feasible actions & impulsive post-decision `s ⊕ a`, policies, `DMPParams`, fully active probabilities, knapsack constraints |
| [`Dynamics.lean`](Papers/arxiv_2504_12944/Dynamics.lean) | Repaired continuous-time generator `dmpGenerator` (`isMarkovGenerator_dmpGenerator`), uniformized chain `dmpUniformized` (`isStochasticMatrix_dmpUniformized`), Markov kernel `dmpKernel`, utilization/repair/operational/failure/penalty cost rates |
| [`WeaklyCommunicating.lean`](Papers/arxiv_2504_12944/WeaklyCommunicating.lean) | Theorem 1 (`weaklyCommunicating_and_exists_not_isUnichain`): DMP is weakly communicating for all `N` (`isWeaklyCommunicatingDMP`), and not unichain for `N = 2`, `M = (1, 2)` (`exists_dmp_not_isUnichain`, `not_isUnichainDMP_nonUnichainParams`) |
| [`LPAndIDDMP.lean`](Papers/arxiv_2504_12944/LPAndIDDMP.lean) | `BO-DMP` & `p-DMP` LPs (`IsDMPFeasible`, `pdmp_optimal_isEfficient`), policy frequency embedding (`isCTMCGlobalBalance_dmpGenerator_iff`), rate scaling, nested-design policy lifting (`liftStateActionFreq`), `p-IDDMP` (`BinaryDesign`, `IsIDDMPFeasible`), Appendix A.2 DP prefix reduction (`sMaxKnap`, `aKnap`) |
| [`DOP.lean`](Papers/arxiv_2504_12944/DOP.lean) | Binary & general-integer `BO-DOP`, `ε-δ-DOP`, `ε-δ-DOP-G`, and `F-DOP` formulations (`bodopOpObjBin`/`Int`, `edopObjBin`, `edopGObj`, `fdopObj`), order-isomorphism `exp_fdopObj`, and exact binary–integer equivalence theorems |
| [`FullyActiveDist.lean`](Papers/arxiv_2504_12944/FullyActiveDist.lean) | Product binomial post-decision stationary law `fullyActivePostStatDist`, exact stationary distribution `fullyActiveStatDist` (`isProbWeight_fullyActiveStatDist`), and CTMC global balance proof (`isCTMCGlobalBalance_fullyActiveStatDist`) |
| [`FullyActiveBridge.lean`](Papers/arxiv_2504_12944/FullyActiveBridge.lean) | Bridge equating stationary average cost of `fullyActivePolicy` to `BO-DOP` (`stationaryAverageCost_fullyActive_op`, `_fail`, `bodmpBiObj_fullyActive`), sub-design `p-IDDMP` lift (`isIDDMPFeasible_lift_fullyActive`), and `0`/`F-DOP` extreme-point theorems |
| [`CTMCAndBellman.lean`](Papers/arxiv_2504_12944/CTMCAndBellman.lean) | Unichainness and stationary uniqueness of `fullyActivePolicy` (`isUnichain_dmpUniformized_fullyActive`, `eq_fullyActiveStatDist_of_isCTMCGlobalBalance`), continuous-time finite-horizon cost convergence (`ctmcHorizonCost`, `tendsto_ctmcHorizonCost_div_of_poisson`, `le_liminf_ctmcHorizonCost_div_of_superPoisson`, `tendsto_ctmcHorizonCost_fullyActive_op`, `_fail`), weak accessibility (`isWeaklyAccessibleMDP_dmpUniformizedKernel`), constant-gain Bellman optimality (`exists_constantGain_avgBellmanSol_dmp`, `greedyDSPolicy`), CTMDP–Bellman–LP DS optimality bridge (`exists_dsPolicy_eq_avgBellmanGain_and_pdmpOpt`, `avgBellmanGain_eq_pdmpOpt`), and `witness_ctmc_and_bellman` |
| [`ProbChain.lean`](Papers/arxiv_2504_12944/ProbChain.lean) | Probability Chain MILP linearization `ε-δ-DOP-PC` (`ProbChainSol`, `IsProbChainFeasible`, `probChainObj`), objective & optimality equivalence (`isMinOn_edopObjBin_iff_isMinOn_probChainObj`), canonical attainment at optimality (`eq_canonicalProbChain_of_isMinOn`), `6-20` benchmark verification |
| [`APPFramework.lean`](Papers/arxiv_2504_12944/APPFramework.lean) | General `BOMDPDesignProblem` (`MP`, `SP1`, `SP2(x)`), Proposition 1 (`sp1_weighted_optimal_bound`), Remark 1 (`remark1_sp2_no_improvement_witness`), Sec. 3.2 critical-component reduction (`critical_component_emulated_by_fullyActive`), Appendix B.2 Algorithms 1–4 (`sp1Run`, `sp1Loop_isEfficient`, `sp2PenaltyLoop`, `appAlgorithm`, `appAlgorithm_ne_nil`, `nonNestedDesigns`, `nonDomSolutions`), Sec. 4.4 rate-scaling invariance |
| [`SupermodularityAndBound.lean`](Papers/arxiv_2504_12944/SupermodularityAndBound.lean) | Appendix B.1: single-component convexity & minimizers (Lemma 1 & Corollary 1), lexicographic copy sets `CopyElement` & `gSet` supermodularity (Defs 1–3 & Lemma 2, including `TauCeti.IsSubmodular` equivalence), tighter copy-count upper bound (Proposition 2 & binary `ε-δ-DOP` corollary) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2504_12944/ErrataCounterexamples.lean) | Formal counterexamples and concrete non-vacuity witnesses for all five minor compiled-source discrepancies documented in [Formalization Notes](#formalization-notes) |
| [`IDDMPCompletenessAndWitnesses.lean`](Papers/arxiv_2504_12944/IDDMPCompletenessAndWitnesses.lean) | `p-IDDMP` / `BO-IDDMP` completeness (`piddmp_optimal_isEfficient`, `isIDDMPFeasible_iff_exists_lift`, `iddmpDesignProblem`, `exists_piddmpOptFreq`), `ε-δ-DOP` efficiency (`edopG_isEfficient_of_isMinOn`, `edopBin_isEfficient_of_isMinOn`), knapsack-bound domain completeness (`dopFeasibleFinset_eq_satisfies_of_knapBound`), `edopSolve_probChain_equiv`, non-proportional rate-scaling witness (`exists_nonProportional_scaleComponentRates_changes_opt`), and concrete joint non-vacuity witnesses (`witness_sp1_app_and_knapBound`, etc.) |

---

## Source-to-Lean Correspondence (`arXiv:2504.12944v2`)

- **Section 2.1 — Dynamic Maintenance Problem (`BO-DMP`, `p-DMP`)**:
  - States, cardinalities, impulsive actions, and transition rates: `CompState`, `DMPState`, `card_compState`, `card_dmpState`, `FeasibleAction`, `postDecision`, `dmpGenerator`, `isMarkovGenerator_dmpGenerator`, `dmpUniformized`, `dmpKernel`.
  - Cost rates, finite-horizon continuous-time limits, weakly accessible Bellman optimality, and CTMDP–LP DS equivalence (Eqs. 1–7): `usageCostRate`, `repairCostRate`, `opCostRate`, `failCostRate`, `pCostRate`, `ctmcHorizonCost`, `tendsto_ctmcHorizonCost_div_of_poisson`, `le_liminf_ctmcHorizonCost_div_of_superPoisson`, `tendsto_ctmcHorizonCost_div_of_isUnichain`, `isWeaklyAccessibleMDP_dmpUniformizedKernel`, `exists_constantGain_avgBellmanSol_dmp`, `le_liminf_cesaro_feasible_dmp`, `tendsto_cesaro_feasibleGreedy_dmp`, `exists_constantGain_avgBellmanSol_pDMP`, `le_pdmpObj_of_isFeasibleAvgBellmanSol`, `le_liminf_ctmcHorizonCost_of_isFeasibleAvgBellmanSol`, `greedyDSPolicy`, `tendsto_ctmcHorizonCost_greedy_of_isFeasibleAvgBellmanSol`, `exists_dsPolicy_eq_avgBellmanGain_and_pdmpOpt`, `avgBellmanGain_eq_pdmpOpt`, `witness_ctmc_and_bellman`, `IsDMPFeasible`, `bodmpBiObj`, `pdmpObj`, `pdmp_optimal_isEfficient`, `policyStateActionFreq`, `isCTMCGlobalBalance_dmpGenerator_iff`.
  - Theorem 1 (Section 2.1) & Appendix A.1: `IsWeaklyCommunicatingDMP`, `IsUnichainDMP`, `isTransient_allRepairingState`, `exists_policy_forall_reaches_of_ne_allRepairingState`, `forall_isTransient_iff_eq_allRepairingState`, `isWeaklyCommunicatingDMP`, `nonUnichainClassOne`, `nonUnichainClassTwo`, `not_isUnichain_dmpKernel_nonUnichain`, `exists_dmp_not_isUnichain`, `weaklyCommunicating_and_exists_not_isUnichain`.
- **Section 2.2 & Appendix A.2 — Integrated Problem (`p-IDDMP`) and Knapsack DP Reduction**:
  - Design variables, symmetry breaking, and linking (Eqs. 8–13): `KnapsackConstraint`, `BinaryDesign`, `IsIDDMPFeasible`, `IsIDDMPFeasible.freq_eq_zero_of_eq_false`, `iddmp_link_of_eq_true`, `exists_isIDDMPFeasible`, `isIDDMPFeasible_iff_exists_lift`, `exists_piddmpOptFreq`, `piddmp_optimal_isEfficient`.
  - Prefix DP construction of $\mathcal{S}^{\max}_{\mathrm{knap}}$ and $\mathcal{A}_{\mathrm{knap}}(s)$: `minRequiredDesign`, `dpValidStatePrefix`, `sMaxKnap`, `sMaxKnap_eq`, `dpValidActionPrefix`, `aKnap`, `aKnap_eq`, `iddmp_freq_eq_zero_of_not_mem_aKnap`, `iddmp_balance_of_sMaxKnap`.
- **Section 3.1 & 3.2 — Approximate Pareto Population (`APP`) and Critical-Component Reduction**:
  - Master problem, `SP1`, `SP2(x)`, and Proposition 1: `BOMDPDesignProblem`, `BOMDPDesignProblem.mpFeasible`, `sp1Feasible`, `appSP2Front`, `appPopulation`, `appApproxFront`, `sp1_weighted_optimal_bound`, `sp1_weighted_optimal_bound_finset`, `iddmpHeuristic`, `iddmpDesignProblem`, `iddmpHeuristic_subset_policies`, `mem_iddmpDesignProblem_mpFeasible_iff`, `isIDDMPFeasible_mem_iddmpDesignProblem`, `iddmpDesignProblem_sp1_biObj`.
  - Remark 1 (Section 3.1): `remark1Problem`, `remark1_sp2_no_improvement_witness`.
  - Critical-component heuristic reduction to fully active policies: `isIDDMPFeasible_lift_of_le`, `isIDDMPFeasible_lift_fullyActive`, `critical_component_emulated_by_fullyActive`, `witness_critical_component_emulated`.
- **Section 3.3 — Design-Only Problem (`BO-DOP`), Probability Chains, and `F-DOP`**:
  - Closed-form objectives, unichainness, and stationary lumping bridge (Eqs. 14–15): `fullyActiveProb`, `fullyActiveFailProb`, `fullyActivePostStatDist`, `fullyActiveStatDist`, `isUnichain_dmpUniformized_fullyActive`, `eq_fullyActiveStatDist_of_isCTMCGlobalBalance`, `isCTMCGlobalBalance_fullyActiveStatDist`, `stationaryAverageCost_fullyActive_op`, `stationaryAverageCost_fullyActive_fail`, `tendsto_ctmcHorizonCost_fullyActive_op`, `tendsto_ctmcHorizonCost_fullyActive_fail`, `bodmpBiObj_fullyActive`.
  - Binary/integer equivalence, `ε-δ-DOP`, `F-DOP` (Eqs. 16–18): `bodopOpObjBin`/`Int`, `edopObjBin`, `edopGObj`, `fdopObj`, `exp_fdopObj`, `bodopOpObjBin_eq_bodopOpObjInt`, `edopObjBin_eq_edopGObj`, `edopG_isEfficient_of_isMinOn`, `edopBin_isEfficient_of_isMinOn`, `dopFeasibleFinset_eq_satisfies_of_knapBound`, `isMinOn_bodopOpObjInt_zero`, `isMinOn_fdopObj_iff_bodopFailObjInt`.
  - Probability Chain MILP linearization `ε-δ-DOP-PC` (Eqs. 19–22): `ProbChainSol`, `IsProbChainFeasible`, `probChainObj`, `canonicalProbChainY`, `canonicalProbChainZ`, `canonicalProbChainSol`, `edopObjBin_le_probChainObj_of_isProbChainFeasible`, `isMinOn_edopObjBin_iff_isMinOn_probChainObj`, `edopSolve_probChain_equiv`, `eq_canonicalProbChain_of_probChainObj_eq`, `eq_canonicalProbChain_of_isMinOn`, `witness_probChain_equiv_and_canonical`.
- **Section 4.2–4.4 — `6-20` Benchmark & Event-Rate Scaling Invariance**:
  - Benchmark `6-20` (Section 4.2): `instance6_20Base`, `instance6_20Knapsack`, `instance6_20Repair300`, `instance6_20Repair300_exact_values`, `instance6_20Repair300_mutual_nonDominated`.
  - Event-rate scaling invariance: `scaleRates`, `isDMPFeasible_scaleRates_iff`, `scaleComponentRates`, `expectedSingleRepairCost`, `bodopBiObjInt_scaleComponentRates`, `isDMPFeasible_scaleComponentRates_mul_iff`, `bodmpBiObj_scaleComponentRates_mul`, `isEfficient_bodmpBiObj_scaleComponentRates_mul_iff`, `exists_nonProportional_scaleComponentRates_changes_opt`.
- **Appendix B.1 — Convexity, Supermodularity, and Tighter Copy Bound**:
  - Lemma 1 & Corollary 1 (Appendix B.1): `singleTypeContObj`, `singleTypeOptReal`, `hasDerivAt_singleTypeContObj`, `hasDerivAt_singleTypeContObj_deriv`, `singleTypeContObj_convexOn`, `singleTypeContObj_strictConvexOn`, `singleTypeContObj_strictAntiOn_Iic`, `singleTypeContObj_strictMonoOn_Ici`, `singleTypeContObj_int_min_mem_floor_ceil`, `singleTypeContObj_exists_int_min_floor_ceil`, `singleTypeContObj_nat_lt_succ`.
  - Definitions 1–3 & Lemma 2 (Appendix B.1): `CopyElement`, `copySetOfDesign`, `IsSetFnSupermodular`, `isSetFnSupermodular_iff_isSubmodular_neg`, `fSetWith`, `fSet`, `gSet`, `edopGObj_eq_gSet`, `fSetWith_insert`, `marginalReturn_fSet`, `fSet_antitone`, `fSet_supermodular`, `gSet_supermodular`, `tauCeti_isSubmodular_neg_gSet`.
  - Proposition 2 (Appendix B.1): `noKnapCopyBound`, `tighterCopyBound`, `edopG_optimal_le_tighterCopyBound`, `edopBin_optimal_copyCount_le`, `isMinOn_edopGObj_dopCopyCount_of_isMinOn_edopObjBin`, `witness_edopG_tighterCopyBound_and_singleTypeMin`.
- **Appendix B.2 — Algorithms 1–4 (`SP1`, `SP2`, `APP`, `NonNestedDesigns`, `NonDomSolutions`)**:
  - `sp1Loop`, `sp1Run`, `sp1Loop_head_mem`, `sp1Loop_isEfficient`, `sp1Loop_isEfficient_of_knapBound`, `sp1Run_length_le`, `sp1Loop_pairwise_lfr_gt`, `sp2PenaltyLoop`, `sp2PenaltyLoop_sound`, `nonNestedDesigns`, `exists_mem_nonNestedDesigns_ge`, `nonNestedDesigns_emulates_policy`, `nonDomSolutions`, `nonDomSolutions_ne_nil`, `toFinset_nonDomSolutions`, `mem_nonDomSolutions_iff_isEfficient`, `appAlgorithm`, `appAlgorithm_isEfficient`, `appAlgorithm_ne_nil`, `appPopulationList_isIDDMPFeasible`, `witness_sp1_app_and_knapBound`.

---

## Formalization Notes

During formalization of `arXiv:2504.12944v2` (`main_short.tex`), we identified five minor locally repairable discrepancies in compiled definitions, equations, and algorithms. Every theorem, lemma, proposition, corollary, and reformulation in the paper holds under the sharp repairs below, and each literal compiled discrepancy has a formal counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2504_12944/ErrataCounterexamples.lean) and [`APPFramework.lean`](Papers/arxiv_2504_12944/APPFramework.lean).

### 1. Component State-Space Cardinality Formula (`main_short.tex:230–231`, `arXiv:2504.12944v2`)

- **Compiled source**: Section 2.1 states that for component type $i$ with $M_i$ copies, $s_i = (s_{i1}, s_{i2}) \in \mathbb{N}_0^2$ satisfying $s_{i1} + s_{i2} \le M_i$ can take $M_i(M_i + 1)/2$ values, giving $|\mathcal{S}| = \prod_{i=1}^N M_i(M_i + 1)/2$.
- **Discrepancy**: Counting pairs $(s_{i1}, s_{i2}) \in \mathbb{N}_0^2$ with $s_{i1} + s_{i2} \le M_i$ includes $s_{i1} + s_{i2} = M_i$ as well as $0 \le s_{i1} + s_{i2} < M_i$, giving $\binom{M_i + 2}{2} = (M_i + 1)(M_i + 2)/2$ states (for example, $3$ states when $M_i = 1$: $(0,0)$, $(1,0)$, and $(0,1)$, whereas $1 \cdot 2 / 2 = 1$). Note that $M_i = 0$ would even make the product formula vanish, whereas the state space has size $1$.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2504_12944.erratum_card_compState_ne`: proves `Fintype.card (CompState M) ≠ M * (M + 1) / 2` for every `M : ℕ`.
  - `Papers.arxiv_2504_12944.erratum_card_compState_witness`: witnesses `M = 1`, where `Fintype.card (CompState 1) = 3` and `1 * (1 + 1) / 2 = 1`.
- **Formalized repair (`Defs.lean`)**:
  - `Papers.arxiv_2504_12944.card_compState` proves `Fintype.card (CompState M) = (M + 1) * (M + 2) / 2`, and `Papers.arxiv_2504_12944.card_dmpState` proves `Fintype.card (DMPState M) = ∏ i : Fin N, (M i + 1) * (M i + 2) / 2`.

### 2. Zero-Action Diagonal Transition Rate (`main_short.tex:254`, `arXiv:2504.12944v2`)

- **Compiled source**: Section 2.1 defines the zero-action transition rates $q(\mathbf{s}, \mathbf{s}')$ with off-diagonal failure rate $s_{i0}\alpha_i$, off-diagonal repair-completion rate $s_{i1}\tau_i$, and diagonal entry
  $$q(\mathbf{s}, \mathbf{s}) = -\sum_{i=1}^N \bigl(s_{i1}(\tau_i + \alpha_i) + s_{i0}\alpha_i\bigr).$$
- **Discrepancy**: Including $\alpha_i$ alongside $\tau_i$ in the coefficient of $s_{i1}$ subtracts an unmatched $\sum_i s_{i1}\alpha_i$ term that does not correspond to any outgoing transition from $\mathbf{s}$ (only healthy components fail at rate $s_{i0}\alpha_i$, while repairing components complete repair at rate $s_{i1}\tau_i$). Consequently, whenever any component is under repair ($s_{i1} > 0$), the row sum is strictly negative ($-\sum_i s_{i1}\alpha_i < 0$), violating the continuous-time Markov generator condition $\sum_{\mathbf{s}'} q(\mathbf{s}, \mathbf{s}') = 0$.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2504_12944.paperRawDiagRate` and `Papers.arxiv_2504_12944.paperRawMatrix`: construct the literal rate matrix from line 254.
  - `Papers.arxiv_2504_12944.erratum_paperRawMatrix_rowSum_lt_zero`: proves that whenever `∃ i, 0 < (s i).repairing`, the row sum equals `-∑ i, ((s i).repairing : ℝ) * P.failRate i < 0`.
  - `Papers.arxiv_2504_12944.erratum_paperRawMatrix_not_isMarkovGenerator` and `Papers.arxiv_2504_12944.erratum_paperRawMatrix_witness`: certify that `paperRawMatrix` fails `Matrix.IsMarkovGenerator`, inhabited on `unitDMPParams` (`copies = ![1]`, `failRate = ![1]`, `repairRate = ![1]`).
- **Formalized repair (`Dynamics.lean`)**:
  - `Papers.arxiv_2504_12944.dmpTotalExitRate` uses $\sum_i (s_{i0}\alpha_i + s_{i1}\tau_i)$ and `Papers.arxiv_2504_12944.isMarkovGenerator_dmpGenerator` proves `Matrix.IsMarkovGenerator` for every deterministic stationary policy.

### 3. Balance Equation Inner Action Index (`main_short.tex:287`, Eq. (3), `arXiv:2504.12944v2`)

- **Compiled source**: Equation (3) of `BO-DMP` writes the balance constraint for each target state $\mathbf{s}' \in \mathcal{S}$ as
  $$\sum_{\mathbf{s} \in \mathcal{S}} \sum_{\mathbf{a} \in \mathcal{A}(\mathbf{s}')} q(\mathbf{s}, \mathbf{a}, \mathbf{s}')\,\pi(\mathbf{s}, \mathbf{a}) = 0.$$
- **Discrepancy**: The inner action sum is indexed over $\mathbf{a} \in \mathcal{A}(\mathbf{s}')$ instead of $\mathbf{a} \in \mathcal{A}(\mathbf{s})$. Because $\mathcal{A}(\mathbf{s}) = \{\mathbf{a} \in \mathbb{Z}^N : 0 \le a_i \le s_{i2}\}$ depends on the source state $\mathbf{s}$, an action $\mathbf{a} \in \mathcal{A}(\mathbf{s}')$ need not be feasible at $\mathbf{s}$ (so $q(\mathbf{s}, \mathbf{a}, \mathbf{s}')$ and $\pi(\mathbf{s}, \mathbf{a})$ are ill-typed outside $\mathcal{A}(\mathbf{s})$), and even when extended by zero outside $\mathcal{A}(\mathbf{s})$, genuine stationary distributions violate the literal $\mathcal{A}(\mathbf{s}')$-indexed sum. For instance, at $\mathbf{s}' = ((0,0))$, $\mathcal{A}(\mathbf{s}') = \{0\}$, omitting inflows from damaged states whose stationary policies use non-zero repair actions.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2504_12944.erratum_eq3_action_domain_mismatch` and `Papers.arxiv_2504_12944.erratum_eq3_action_domain_mismatch_witness`: prove that whenever `∃ i, 0 < P.copies i`, there exist `s, s'` with actions in `FeasibleAction s` exceeding `(s' i).damaged` and vice versa.
  - `Papers.arxiv_2504_12944.eq3RawBalanceLHS` and `Papers.arxiv_2504_12944.erratum_eq3_wrong_action_index`: prove on `unitDMPParams` (`copies = ![1]`, `failRate = ![1]`, `repairRate = ![1]`) that the genuine stationary `IsDMPFeasible` frequency `fullyActiveFreq P` gives `eq3RawBalanceLHS P πRaw (allHealthyState P.copies) = -(1 / 2) < 0` (`≠ 0`) for every extension `πRaw` agreeing with `fullyActiveFreq P` on feasible actions.
- **Formalized repair (`LPAndIDDMP.lean`)**:
  - `Papers.arxiv_2504_12944.IsDMPFeasible` indexes the inner sum by `a : FeasibleAction s` (`∑ s, ∑ a : FeasibleAction s, dmpRate P s a s' * π s a = 0`), preserving exact equivalence with `ProbabilityTheory.IsCTMCGlobalBalance` (`isCTMCGlobalBalance_dmpGenerator_iff`).

### 4. Appendix A.1 Five-State Set (`main_short.tex:966`, `arXiv:2504.12944v2`)

- **Compiled source**: In the non-unichain example of Theorem 1 ($N = 2$, $M_1 = 1$, $M_2 = 2$), Appendix A.1 states that starting from `((0,1),(1,0))`, the five-state set
  $$\{((0,1),(1,0)),\, ((0,1),(1,1)),\, ((0,1),(0,1)),\, ((0,1),(0,0)),\, ((0,1),(2,0))\}$$
  is a recurrent communicating class.
- **Discrepancy**: Under the policy $\mu((0,1),(1,1)) = (0,1)$, state $((0,1),(1,1))$ jumps impulsively to post-decision state $((0,1),(2,0))$, and impulsive rate semantics satisfy $q(\mathbf{s}, \mathbf{a}, \mathbf{s} \oplus \mathbf{a}) = 0$. State $((0,1),(2,0))$ has zero probability of being entered from any of the other four states (which form a closed four-state communicating class `nonUnichainClassTwo`), and immediately transitions from $((0,1),(2,0))$ into $((0,1),(1,0))$. Hence the five-state set is closed, yet $((0,1),(2,0))$ is transient and cannot be reached from the other four states, so the five-state set is neither a communicating class nor recurrent.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2504_12944.appA1FiveStateSet`, `Papers.arxiv_2504_12944.isClosedSet_appA1FiveStateSet`, and `Papers.arxiv_2504_12944.erratum_appA1_fiveStateSet_not_communicatingClass`: prove simultaneously that `appA1FiveStateSet` is closed under `dmpKernel nonUnichainParams nonUnichainPolicy`, contains `nonUnichainS2_20` (`((0,1),(2,0))`), `nonUnichainS2_20` is transient (`¬ IsRecurrent`), no other state in `appA1FiveStateSet` communicates with `nonUnichainS2_20`, and `appA1FiveStateSet ≠ communicatingClass s` for every state `s`. Also `not_reaches_nonUnichainS2_10_s2_20` and `appA1FiveStateSet_not_all_communicates`.
- **Formalized repair (`WeaklyCommunicating.lean`)**:
  - Replacing the five-state set with the four-state set `nonUnichainClassTwo` (`{((0,1),(0,0)), ((0,1),(0,1)), ((0,1),(1,0)), ((0,1),(1,1))}`) proves `isClosedSet_nonUnichainClassTwo` and `nonUnichainClassTwo_eq_communicatingClass`, which together with `nonUnichainClassOne` establish Theorem 1 (`weaklyCommunicating_and_exists_not_isUnichain`, `exists_dmp_not_isUnichain`) completely intact.

### 5. Algorithm 1 (`SP1`) `while` Loop Guard (`main_short.tex:1132`, `arXiv:2504.12944v2`)

- **Compiled source**: Algorithm 1 (Appendix B.2) sets $\varepsilon \gets \varepsilon_{\min}$ (with negative $\varepsilon_{\min}, \Delta\varepsilon$, e.g., $\varepsilon_{\min} = 0$, $\Delta\varepsilon = -0.1$ in Section 4.2 line 603) and writes `while` $\varepsilon \le \ln g^f_f$ `do` ... $\varepsilon \gets \ln g^f + \Delta\varepsilon$.
- **Discrepancy**: The inequality direction in the loop guard is reversed relative to the intended sweep described in Section 3.3 (line 525: "until $\varepsilon$ would exceed the minimum value of LFR found by F-DOP"). Because $\ln g^f_f$ is the minimum attainable log failure rate (`fdopObj P (fdopOptDesign P kc) < 0` on nontrivial instances such as `instance6_20Base`), starting with $\varepsilon_{\min} = 0 > \ln g^f_f$ exits immediately in zero iterations, whereas starting at $\varepsilon_{\min} \le \ln g^f_f$ with $\Delta\varepsilon < 0$ produces iterates $\ln g^f + \Delta\varepsilon < \ln g^f_f$ satisfying $\varepsilon \le \ln g^f_f$ forever and never terminating.
- **Counterexample (`ErrataCounterexamples.lean` & `APPFramework.lean`)**:
  - `Papers.arxiv_2504_12944.erratum_alg1_while_guard`: proves both premature zero-iteration exit whenever `lfrOpt < ε₀` and infinite invariant preservation whenever `ε₀ ≤ lfrOpt`, `Δε < 0`, and `∀ k, lfr k ≤ lfrOpt`.
  - `Papers.arxiv_2504_12944.erratum_alg1_while_guard_witness`: instantiates `erratum_alg1_while_guard` on benchmark `instance6_20Base` (`fdopObj instance6_20Base ![4, 5, 4, 5] < 0`).
  - `Papers.arxiv_2504_12944.raw_sp1_guard_invariant` (`APPFramework.lean`): proves `(sp1NextEps P kc δ Δε)^[n] ε ≤ fdopObj P (fdopOptDesign P kc)` for all `n : ℕ` whenever `Δε < 0` and `ε ≤ lfrOpt`.
- **Formalized repair (`APPFramework.lean`)**:
  - `sp1Loop` and `sp1Run` invert the guard to `fdopObj P (fdopOptDesign P kc) < ε` (with `Δε < 0`), proving finite termination bounded by `1 + Nat.ceil ((εInit - fdopOpt) / (-Δε))` (`sp1Run_length_le`), strict decrease of achieved LFRs (`sp1Loop_pairwise_lfr_gt`), and full feasibility (`sp1Run_mem_dopFeasibleFinset`, `appPopulationList_isIDDMPFeasible`).

---

## Verification

Every declaration builds with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2504_12944
```
