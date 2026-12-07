# Formalization of *Wall-crossing phenomenon for the liquid bin model* (`arXiv:2504.00301v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Wall-crossing phenomenon for the liquid bin model*
- **Author(s)**: Sanjay Ramassamy, Benjamin Terlat
- **Copyright**: Copyright © 2026 Sanjay Ramassamy, Benjamin Terlat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00301 (`arXiv:2504.00301v2`); DOI: https://doi.org/10.4171/aihpd/237; Annales de l'Institut Henri Poincaré D
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the compiled LaTeX source `main.tex` (`arXiv:2504.00301v2`, 1,905 lines, plus figures `LBMhorizontal4.pdf`, `DCgraph-Dyckpath.pdf`, `HasseN=3.pdf`, `CouplingLBMcarReflected3.pdf`, and `carModelFinalReflected.pdf`) in Lean 4 (`Papers.arxiv_2504_00301`), exported via [`Papers/arxiv_2504_00301.lean`](Papers/arxiv_2504_00301/).

## Conditional Hypotheses & Scope

Every compiled definition, construction, lemma, proposition, theorem, corollary, figure construction, and explicit example of the paper is proved in full, with two scoped caveats documented below:

1. **Open conjectures, open questions, and cited thesis hypothesis (`Prop` predicates):**
   Open problems and an unformalized PhD-thesis hydrodynamic limit cited in `main.tex` are represented as named `Prop` predicates (with `N = 1` base cases proved unconditionally where applicable):
   - **Hydrodynamic limit of Terlat `[Ter24]` (`main.tex:195`):** `IsTerlatHydrodynamicLimit` in `InfiniteBinModel.lean` formalizes the statement of convergence in probability (sup norm on compact intervals) from Terlat's PhD thesis (*Last passage percolation on complete directed acyclic graphs*, Université Paris-Saclay, 2024).
   - **Conjecture 1.1 (`main.tex:197–199`):** `InfBinHydrodynamicSpeedConjecture` in `InfiniteBinModel.lean`, proved unconditionally for $N = 1$ in `infBinHydrodynamicSpeedConjecture_one`.
   - **Question 1.4 (`main.tex:257–259`):** `IsConnectedParamRegionProblem` and `IsSimplyConnectedParamRegionProblem` in `FrontSpeed.lean` ask whether $P_G \subset P^{2N}$ is connected and simply connected for every $G \in \mathrm{DC}_N$.
   - **Remark 3.14 completeness question (`main.tex:1055–1059`):** `FiniteTimeStationaryOnlyCompleteConjecture` in `StationaryEvolution.lean` states the converse to `exists_forall_ge_shiftedCarTraj_eq_stationaryTraj_of_complete` (finite-time stationarity for all initial configurations implies $G = K_N$).
   - **Conjecture 1.8 (`main.tex:317, 319–322`):** the literal formulation `LiteralCyclicOrderRealizabilityConjecture` using $Z'_G$ is refuted at $N = 5$ in `not_literalCyclicOrderRealizabilityConjecture_five`; the sharp repair `SharpCyclicOrderRealizabilityConjecture` using $Z''_G$ (`sharpPartialCyclicOrder`) is formalized in `PartialCyclicOrders.lean` and proved unconditionally for $N = 1$ in `sharpCyclicOrderRealizabilityConjecture_one`.
2. **Statement discrepancies repaired (see [Formalization Notes](#formalization-notes)):**
   Five literal statement discrepancies in `main.tex` (plus a typographical omission of the $+N$ dimension from $\underline{p} \in (\mathbb{R}_{>0})^N$ in the proof line `main.tex:1866`, where `N - 1 - δ` appears in place of `2N - 1 - δ`, while Theorem 1.5 / Theorem 5.1 / Lemma 5.14 themselves state the true `2N - |E(G₁) Δ E(G₂)|` proved in `coveringDim_frontier_inter_eq`) have explicit counterexample/refutation theorems and sharp formal repairs proved across all downstream results. In `main.tex:304`, $Q^{2N}$ explicitly requires distinct cursor jump times (`HasDistinctJumpPhases`), witnessed sharply on boundaries and interiors by `boundaryThreeParam_mem_frontier_and_simultaneous_jump` and `interiorFourParam_mem_interior_and_simultaneous_jump`. See [Formalization Notes](#formalization-notes) for theorem names and exact `main.tex` references.

## Reused Upstream Foundations

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and theorems:

- **Lebesgue covering dimension:** `coveringDim`, `IsClosed.coveringDim_le`, `Homeomorph.coveringDim_congr`, `Topology.IsEmbedding.coveringDim_le` (`PaperLib.Topology.Dimension.CoveringDimension`, `EuclideanDimension`, `TotallyNormal`).
- **Subadditivity & Markov chains:** `Subadditive`, `Subadditive.lim`, `Subadditive.tendsto_lim` (`PaperLib.Analysis.Subadditive.Basic`); `TauCeti.Probability.markovChainLaw`, `TauCeti.Probability.hasLaw_markovChainLaw_iff`, `TauCeti.Probability.indepFun_domRestrict_infinitePi` (`TauCeti.Probability.Process.MarkovChain`, `Independence.InfinitePi`).
- **Combinatorics & cyclic orders:** `DyckWord` (`Mathlib.Combinatorics.Enumerative.DyckWord`, `TauCeti.Combinatorics.Enumerative.DyckWord`), `Order.Circular.IsPartialCyclicOrder`, `IsTotalCyclicOrder`, `linearToCyclicRel`, `listCyclicRel`, `card_totalCyclicOrder_eq_factorial` (`PaperLib.Order.Circular.Defs`, `BasepointCut`, `WordRotation`), and `Equiv.Perm.upDownPerms` / `Nat.eulerZigzag` (`PaperLib.Combinatorics.AlternatingPerm.Basic`).

## Module Map

| Module | Lines | Mathematical Scope & Key Declarations |
| :--- | :---: | :--- |
| `Parameters.lean` | 526 | Raw parameter set `paramSpace`, `ParamSpace`, `stepDist`, `partialSumDist`, `stepDistCLE`, `cumRate`, `prefixRate`, `initVec` |
| `ParameterSpace.lean` | 547 | `ParamSpace` projections, `canonicalParam`, `scaleLoc`, `truncLast`, `isOpen_paramSpace`, `coveringDim_paramSpace` ($\dim P^{2N} = 2N$) |
| `DCGraph.lean` | 829 | `DirectedEdge N`, Stanley lattice `DCGraph N` (`empty`, `complete`, `line`), `rightEnd`, `dcGraphOrderIsoRightEnd`, `IsConnected`, `zeroComponent` |
| `EdgeAntichain.lean` | 496 | `maximalEdges`, `minimalMissingEdges`, Proposition 5.2 (`sdiff_subset_maximal_minimal_iff_isAntichain`), `src_injective_on_symmDiff_of_isAntichain`, Stanley covering equivalence |
| `DyckStanley.lean` | 760 | `dcGraphEquivDyckWord`, Stanley lattice order transfer, `card_dcGraph` ($C_N$), `card_connectedDCGraph` ($C_{N-1}$), `card_zeroComponents` |
| `PathWeights.lean` | 1,097 | `edgeWeightRaw`, `edgeWeight`, `DirectedPath`, `pathWeightRaw`, `pathWeight`, first-step decompositions, `p_N = 0` truncations |
| `BinConfig.lean` | 386 | `IsFiniteFrontBinConfig`, `IsAdmissibleBinConfig`, `BinConfig`, `binUnit`, `tailSum`, front properties |
| `BinDynamics.lean` | 723 | `binCursor`, `binDyn0`, `nextJumpTimeBin1`, `jumpTimeBin`, `binDyn` ($\Phi$), semigroup `binDyn_binDyn` |
| `StationaryBin.lean` | 916 | `shiftBinRight`, `FirstLiquidEq`, `IsStationaryBinConfig`, `IsStationaryBinEvolution`, Figure 1 ($N = 2$, $T = 9/8$) stationarity witness |
| `CarCoupling.lean` | 1,487 | `CarConfig`, `binToCarEquiv` ($\Sigma$), `carDyn` ($\Psi$), coupling `carDyn_comp_binToCarEquiv` (`Proposition 2.4`), `shiftCarRight`, `carVelocity`, Figure 4 (`fig4BinConfig_carPositions`, `fig4BinConfig_carVelocities`), Figure 5 (`fig5CarConfig1_positions_and_velocities`, `fig5CarConfig2_positions_and_velocities`) |
| `RecurrenceMonotonicity.lean` | 1,032 | `IsCarTrajectory`, `trajInv`, `rightDeriv`, `rampStep`, `IsStationaryTrajectory`, `IsRecurrenceR`, inductive well-posedness |
| `BoundingTrajectories.lean` | 1,268 | Integral inverse identity, `Lemma 3.7` (`IsRecurrenceR.rightDeriv_trajInv_le`), `Proposition 3.8`, `lowerTrajSeq`, `upperTrajSeq`, `exists_isStationaryTrajectory` |
| `CarTrajectories.lean` | 1,326 | `carTraj`, `carDepartTime`, `carPassTime`, `Proposition 3.1` (`carTraj_eq_pos_add_sum`), `shiftedCarTraj`, `Proposition 3.9`, `Proposition 3.10` |
| `ContractionMap.lean` | 1,477 | `stepMap`, Lemma 3.12 (`stepMap_mono_of_stepDist_le`, `norm_stepMap_sub_le`), Lemma 3.13 (`stepMap_rampStepGraph_le`, plus Eq. (38) setup counterexample `stepMap_rampStepGraph_ne_trajInv_example`), `stationaryTraj`, `stationaryInv` |
| `StationaryEvolution.lean` | 1,427 | `canonicalStationaryCarConfigOf`, `carTraj_canonicalStationaryCarConfigOf`, `IsStationaryCarConfigFor`, `isStationaryCarConfigFor_iff_of_isStationaryTrajectory`, exponential convergence (`abs_shiftedCarTraj_sub_stationaryTraj_le`), `canonicalStationaryBinEvol`, finite-time $K_N$ stationarity, `FiniteTimeStationaryOnlyCompleteConjecture` |
| `BinConvergence.lean` | 591 | Liquid bin stationary classification (`isStationaryBinConfig_iff_exists_shift`, `existsUnique_shift_of_isStationaryBinEvolution`) and `exists_exp_decay_binDyn` (`Theorem 1.2`) |
| `BinProjectionConvergence.lean` | 1,173 | `shiftBin`, `projCount` ($M$), `IsNormalizedBinInit`, `exists_shift_isNormalizedBinInit`, `binProj`, `front_binDyn_Ioc_carDepartTime`, `firstLiquid_subset_proj_bins`, Statement A (`abs_carDepartTime_diff_sub_stationaryPeriod_le`), Statement B $k = 0$ counterexample (`literalStatementB_counterexample_at_zero`, `not_literalStatementB`), sharp $k \ge M$ bounds (`abs_binProj_sub_stationary_le`, `abs_binProj_sub_stationary_le_pow`, `abs_firstLiquidInBin_sub_stationary_le_pow`) |
| `LinearSystem.lean` | 1,379 | `IsLinearSystemSol`, `zFormula`, `existsUnique_isLinearSystemSol` (`Theorem 4.5`), `reduxVertices`, `Example 4.8` ($K_N$), `Example 4.9` ($L_N$), `p_N = 0` limits |
| `FrontSpeed.lean` | 1,489 | `stationaryDCGraph`, `chiPos`, `paramRegion`, `zParam`, `Theorem 1.3`, `Proposition 4.11`, `Lemma 4.12`, `Theorem 4.10` (`nonempty_interior_paramRegion`), Question 1.4 |
| `BoundaryWeights.lean` | 1,475 | `edgeZFormula`, `EdgeRelCond`, `tildeEdgeZFormula`, Remark 5.8 counterexamples (`f1Coeff_empty_two_one`, `fEdgeCoeff_complete_three_zero_one_two`), `solveStepRaw` |
| `BoundaryCharac.lean` | 1,162 | `Lemma 5.4`, `Proposition 5.5` (`mem_paramRegion_iff_edgeRelCond`), `Proposition 5.6`, `Corollary 5.9`, `Proposition 5.10` |
| `TwoRuleExample.lean` | 395 | `Example 1.6` ($N = 2$): `normTwoParam`, `normTwoSpeed`, `continuousOn_normTwoSpeed`, `not_differentiableAt_normTwoSpeed_critical` |
| `Adjacency.lean` | 1,469 | `Lemma 5.12` (`frontier_inter_eq_empty_of_not_isAntichain`), `Lemma 5.13`, `Lemma 5.14` (`coveringDim_frontier_inter_eq`), `Theorem 1.5` & `Theorem 5.1` (`boundaryAnalysis`, `covBy_or_covBy_iff_coveringDim_frontier_inter`) |
| `BoundaryExamples.lean` | 1,482 | `Example 5.15`, `Example 5.16`, `Example 5.17` & Figure 3 ($N = 3$ Hasse polynomials `hassePoly*`, sign characterizations, Formalization Note sign-reversal witnesses) |
| `InfiniteBinModel.lean` | 1,487 | `IBMConfig`, `ibmKernel`, `ibmLaw`, `ibmMeanSpeed`, `rescaledIBMMeasure`, `IsTerlatHydrodynamicLimit`, `InfBinHydrodynamicSpeedConjecture`, `infBinHydrodynamicSpeedConjecture_one` |
| `CircularOrders.lean` | 1,478 | `connectedParamSpace` ($Q^{2N}$ requiring `HasDistinctJumpPhases`), `jumpPhase`, `strictJumpCyclicOrder`, `jumpCyclicOrder`, simultaneous-jump sharpness witnesses (`boundaryThreeParam*`, `interiorFourParam*`), `Proposition 1.7` (`circularDCGraph_strictJumpCyclicOrder_eq`, `circularDCGraph_jumpCyclicOrder_eq`), `exists_mem_connectedParamSpace_and_mem_paramRegion`, `surjective_circularDCGraph_strict` |
| `PartialCyclicOrders.lean` | 812 | `literalPartialCyclicOrder` ($Z'_G$), $N = 5$ refutation (`exists_literal_extension_ne_at_five`, `not_literalCyclicOrderRealizabilityConjecture_five`), sharp repair `sharpPartialCyclicOrder` ($Z''_G$), `mem_fiber_iff_extends_sharpPartialCyclicOrder`, `SharpCyclicOrderRealizabilityConjecture`, `sharpCyclicOrderRealizabilityConjecture_iff_connectedParamSpace` |
| `CircularExtensions.lean` | 1,181 | `card_fiber_complete_eq_one` ($1$), `card_fiber_line_eq_eulerZigzag` ($\mathrm{eulerZigzag}(N-1)$), and explicit small-$N$ checks `1 ≤ N ≤ 5` |

## Source Correspondence Index

| Source Item (`main.tex`) | Primary Lean Declaration(s) |
| :--- | :--- |
| Conjecture 1.1 (`main.tex:197–199`) | `InfBinHydrodynamicSpeedConjecture`, `infBinHydrodynamicSpeedConjecture_one` |
| Theorem 1.2 (`main.tex:210–213, 994–1053`) | `existsUnique_shift_of_isStationaryBinEvolution`, `exists_exp_decay_binDyn`, `exists_shift_isNormalizedBinInit`, `abs_carDepartTime_diff_sub_stationaryPeriod_le`, `abs_binProj_sub_stationary_le`, `abs_binProj_sub_stationary_le_pow`, `abs_firstLiquidInBin_sub_stationary_le_pow` |
| Theorem 1.3 (`main.tex:245–252`) | `zParam_eq_zFormula_of_mem_paramRegion`, `inv_zParam_zero_eq_of_mem_paramRegion` |
| Question 1.4 (`main.tex:257–259`) | `IsConnectedParamRegionProblem`, `IsSimplyConnectedParamRegionProblem` |
| Theorem 1.5 / Theorem 5.1 (`main.tex:263–266, 1393–1397`) | `boundaryAnalysis`, `covBy_or_covBy_iff_coveringDim_frontier_inter` |
| Example 1.6 (`main.tex:284–287`) | `inv_zParam_normTwoParam`, `continuousOn_normTwoSpeed`, `not_differentiableAt_normTwoSpeed_critical` |
| Proposition 1.7 (`main.tex:304, 306–309, 315`) | `connectedParamSpace`, `circularDCGraph_strictJumpCyclicOrder_eq`, `circularDCGraph_jumpCyclicOrder_eq`, `exists_mem_connectedParamSpace_and_mem_paramRegion`, `surjective_circularDCGraph`, `surjective_circularDCGraph_strict` |
| Conjecture 1.8 (`main.tex:317, 319–322`) | `not_literalCyclicOrderRealizabilityConjecture_five`, `mem_fiber_iff_extends_sharpPartialCyclicOrder`, `sharpCyclicOrderRealizabilityConjecture_iff_connectedParamSpace`, `card_fiber_complete_eq_one`, `card_fiber_line_eq_eulerZigzag` |
| Figures 4 & 5 (`main.tex:396–408`) and Proposition 2.4 (`main.tex:466–468`) | `fig4BinConfig_carPositions`, `fig4BinConfig_carVelocities`, `fig5CarConfig1_positions_and_velocities`, `fig5CarConfig2_positions_and_velocities`, `carDyn_comp_binToCarEquiv` |
| Proposition 3.1 (`main.tex:519–524`) | `carTraj_eq_pos_add_sum`, `carDepartTime_eq_carPassTime` |
| Stationary configurations (`552–581`, `683–686`) | `canonicalStationaryCarConfigOf`, `carTraj_canonicalStationaryCarConfigOf`, `IsStationaryCarConfigFor`, `isStationaryCarConfigFor_iff_of_isStationaryTrajectory` |
| Lemma 3.7 & Proposition 3.8 (`712–759`) | `IsRecurrenceR.rightDeriv_trajInv_le`, `IsRecurrenceR.le_of_rightDeriv_trajInv_le` |
| Propositions 3.9–3.10 (`779–800`) | `lowerTrajSeq_le_and_shiftedCarTraj_le_upperTrajSeq`, `lowerTrajSeq_le_succ`, `upperTrajSeq_succ_le` |
| Theorem 3.11 & Lemmas 3.12–3.13 (`821–958`) | `abs_shiftedCarTraj_sub_stationaryTraj_le`, `existsUnique_stationaryTraj_and_exp_convergence` |
| Lemma 4.2 & Theorem 4.5 (`1092–1207`) | `w_loc_lt_chiPos_iff_adj`, `existsUnique_isLinearSystemSol`, `zFormula_zero_pos` |
| Examples 4.8–4.9 (`1221–1239`) | `inv_zFormula_zero_complete`, `inv_zFormula_zero_line` |
| Theorem 4.10, Proposition 4.11, Lemma 4.12 (`1245–1316`) | `nonempty_interior_paramRegion`, `continuous_zParam`, `tendsto_zParam_castSucc_of_last_eq_zero` |
| Proposition 5.2, Lemma 5.4, Propositions 5.5–5.6, Corollary 5.9, Proposition 5.10 (`1401–1640`) | `sdiff_subset_maximal_minimal_iff_isAntichain`, `zFormula_eq_zParam_of_edgeRelCond`, `mem_paramRegion_iff_edgeRelCond`, `mem_frontier_paramRegion_iff_edgeRelCond`, `mem_frontier_inter_iff_edgeRelCond` |
| Lemmas 5.12–5.14 (`1704–1868`) | `frontier_inter_eq_empty_of_not_isAntichain`, `frontier_inter_nonempty_of_isAntichain`, `coveringDim_frontier_inter_eq` |
| Examples 5.15–5.17 & Figure 3 (`268–273`, `1874–1896`) | `mem_paramRegion_complete_iff`, `mem_paramRegion_line_iff`, `exDC3_neighbor_sign_iff`, `hassePoly*_signs` |

## Formalization Notes

This section records source statement discrepancies identified during the formalization of Sanjay Ramassamy and Benjamin Terlat, *Wall-crossing phenomenon for the liquid bin model* (`arXiv:2504.00301v2`, `main.tex`, DOI `10.4171/aihpd/237`). Each discrepancy below has an explicit counterexample or refutation theorem proved in Lean 4 on genuine mathematical carriers satisfying all standing and local hypotheses of `arXiv:2504.00301v2`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the corresponding sharp repair proved across all downstream results.

### 1. Partial Cyclic Order $Z'_G$ Fiber Claim and Literal Conjecture 1.8 (`main.tex:317, 319–322`)

- **Source text (Conjecture 1.8, `main.tex:317, 319–322`):**
  For a connected downward closed graph $G \in \mathrm{DC}_N$, `main.tex:317` defines $Z'_G$ by requiring that for every maximal edge $(i, j) \in m(G)$, the tuples $(i, i+1, \ldots, j)$, $(i, i-1, j)$, and $(j, i, j+1)$ are $Z'_G$-chains, and asserts that the circular extensions of $Z'_G$ coincide with the fiber $F_N^{-1}(G)$. Literal Conjecture 1.8 (`main.tex:319–322`) conjectures that every circular extension of $Z'_G$ arises as the cursor-jump cyclic order for some $(\underline{a}, \underline{p}) \in P_G$.
- **Discrepancy:** Requiring $(j, i, j+1)$ only for maximal edges $(i, j) \in m(G)$ omits the wrap-around triple $(b_G(i), i, b_G(i)+1)$ when $(i, b_G(i))$ is non-maximal (i.e., $i > 1$ and $b_G(i-1) = b_G(i)$ with $b_G(i) < N$). Starting at $N = 5$, there exist connected $G \in \mathrm{DC}_5$ and total cyclic orders extending $Z'_G$ outside $F_5^{-1}(G)$.
- **Counterexample & standing-hypothesis check (`Papers/arxiv_2504_00301/PartialCyclicOrders.lean`):**
  - `Papers.arxiv_2504_00301.graphFiveCounter` (`b_G = [3, 3, 5, 5, 5]` in 1-indexed notation, `graphFiveCounter_isConnected`) and `Papers.arxiv_2504_00301.cyclicFiveCounter` (0-indexed cyclic word `[0, 3, 1, 4, 2]`, `isTotalCyclicOrder_cyclicFiveCounter`) jointly satisfy all hypotheses of the fiber claim and Conjecture 1.8.
  - `Papers.arxiv_2504_00301.exists_literal_extension_ne_at_five` proves that `cyclicFiveCounter` extends `literalPartialCyclicOrder graphFiveCounter` ($Z'_{G_5}$), yet `circularDCGraph cyclicFiveCounter _ ≠ graphFiveCounter` (its rightmost neighbor at 0-indexed vertex `1` is `3 ≠ 2`).
  - `Papers.arxiv_2504_00301.not_literalCyclicOrderRealizabilityConjecture_five` refutes the literal `LiteralCyclicOrderRealizabilityConjecture 5`.
- **Sharp repair (`Papers/arxiv_2504_00301/PartialCyclicOrders.lean`):**
  Defining `sharpPartialCyclicOrder G` ($Z''_G$) from `SharpSeed G` (chains $(i, \ldots, b_G(i))$ and wrap-around triples $(b_G(i), i, b_G(i)+1)$ whenever $b_G(i)+1 < N$) — equivalently augmenting `LiteralSeed G` with $(j - 1, i, j)$ for every minimal missing edge $(i, j) \in M(G)$, proved in `sharpPartialCyclicOrder_eq_repairedLiteral` — yields a valid partial cyclic order (`isPartialCyclicOrder_sharpPartialCyclicOrder`) whose circular extensions are *precisely* $F_N^{-1}(G)$ for every $N \ge 1$ and every connected $G \in \mathrm{DC}_N$ (`mem_fiber_iff_extends_sharpPartialCyclicOrder`). The repaired conjecture is formalized as `SharpCyclicOrderRealizabilityConjecture` (`sharpCyclicOrderRealizabilityConjecture_iff_connectedParamSpace`) and verified at $N = 1$ (`sharpCyclicOrderRealizabilityConjecture_one`).

### 2. Literal Statement B Projection Bound at Small $k < M$ (`main.tex:1016, 1040, 1044`)

- **Source text (`main.tex:994–1051`, Statement B at `1016`):**
  Under the normalization conditions `main.tex:996–998` ($y_k(0) = 0$ for $k \ge 0$, $y_{-1}(0) = a_1$, and $y_k(0) - y_{k+1}(0) \ge a_1$ whenever $k \le -1$ and $y_{k+1}(0) \le a_N$), Statement B (`main.tex:1016`) asserts for all $k \ge 0$, $0 \le \ell \le M := \lceil a_N / a_1 \rceil$, and $t \in (0, \min(T_{k+1} - T_k, \widetilde{t}_\infty(a_1))]$ that
  $$|x'_{-\ell}(t + T_k) - \widetilde{x}_{\infty, -\ell}(t)| \le 2\kappa\left(\frac{M q_N}{q_1} + 1\right)\left(1 - \frac{q_1}{q_N}\right)^k,$$
  and proof lines `main.tex:1040, 1044` bound $|\bar{y}_{k-\ell}(t + \ell \widetilde{t}_\infty(a_1)) - \widetilde{y}_\infty(t + \ell \widetilde{t}_\infty(a_1))|$ using exponent $k$ instead of $k - \ell$.
- **Discrepancy:** Because `main.tex:996–998` imposes no upper bound on bins behind the first $a_N$ units of liquid (for example $x_{-2}(0)$ when $y_{-1}(0) = a_1 \le a_N$ and $y_{-2}(0) > a_N$), for $0 \le k < M$ the bin $k - \ell$ can have negative index $\le -2$ and arbitrarily large initial liquid content, violating the stated bound at $k = 0$. Moreover, for $k \ge M$, the contraction argument in `main.tex:1034–1049` bounds shifted car indices $k - \ell$ and $k - \ell + 1$ with exponent $k - \ell \ge k - M$ rather than $k$.
- **Counterexample & standing-hypothesis check (`Papers/arxiv_2504_00301/BinProjectionConvergence.lean`):**
  - Taking $N = 2$, `w = canonicalParam 2` ($\underline{a} = (1, 2)$, $\underline{p} = (1, 1)$, so $\underline{q} = (1, 2)$, $M = 2$, $\widetilde{t}_\infty(a_1) = 3/4$, $\kappa = 8$, $1 - q_1/q_N = 1/2$) and `counterBinConfig` ($x_k(0) = 0$ for $k \ge 0$, $x_{-1}(0) = 1$, $x_{-2}(0) = 999$, $x_k(0) = 1$ for $k \le -3$), `isNormalizedBinInit_counterBinConfig` verifies all normalization hypotheses `main.tex:996–998`.
  - `Papers.arxiv_2504_00301.literalStatementB_counterexample_at_zero` proves at $k = 0$, $\ell = 2$, $t = 1/4$ that `binProj` gives $|999 - 3/2| = 1995/2 > 80 = 2\kappa(\frac{M q_N}{q_1} + 1)(1 - q_1/q_N)^0$.
  - `Papers.arxiv_2504_00301.not_literalStatementB` refutes the universal literal Statement B over all $k \ge 0$.
- **Sharp repair (`Papers/arxiv_2504_00301/BinProjectionConvergence.lean`):**
  For all $k \ge M = \lceil a_N / a_1 \rceil$ (so $k - \ell \ge 0$ for every $0 \le \ell \le M$), `abs_binProj_sub_stationary_le` proves the bound $2\kappa\left(\frac{M q_N}{q_1} + 1\right)\left(1 - \frac{q_1}{q_N}\right)^{k - M}$, and `abs_binProj_sub_stationary_le_pow` provides the parameter-only prefactor $C(w)\left(1 - \frac{q_1}{q_N}\right)^k$ (`projConvergenceConst w hN`, independent of $x_0$) for all $k \ge M$, together with the corresponding `firstLiquidInBin` convergence bounds (`abs_firstLiquidInBin_sub_stationary_le`, `abs_firstLiquidInBin_sub_stationary_le_pow`).

### 3. Unconstrained Equality $t^{(m)}(a_i) = T(G^{(m)})(s^{(m)})(i)$ (`main.tex:896, 916`)

- **Source text (Lemma 3.13 setup, Eq. (38) at `main.tex:896` and its $\tau$-interpolated analogue at `main.tex:916`):**
  In the setup of Lemma 3.13, given an arbitrary strictly increasing vector $s^{(m)} \in (\mathbb{R}_{>0})^N$ and its associated graph $G^{(m)}$, Eq. (38) (`main.tex:896`) and its $\tau$-interpolated analogue (`main.tex:916`) assert $t^{(m)}(a_i) = T(G^{(m)})(s^{(m)})(i)$ for all $i \in \llbracket 1, N \rrbracket$.
- **Discrepancy:** For an arbitrary strictly increasing $s \in (\mathbb{R}_{>0})^N$, $t^{(s)}(a_i) = T(G^{(s)})(s)(i)$ holds if and only if $\sum_{j < i} p_j (s(i) - s(j)) \le a_i$; otherwise $b_{G^{(s)}}(i) = i$ and $t^{(s)}(a_i) < T(G^{(s)})(s)(i)$ (`trajInv_rampStep_loc_eq_stepMap_iff`).
- **Counterexample & standing-hypothesis check (`Papers/arxiv_2504_00301/ContractionMap.lean`):**
  - `Papers.arxiv_2504_00301.stepMap_rampStepGraph_ne_trajInv_example` exhibits `w = canonicalParam 2 : ParamSpace 2` ($a = (1, 2)$, $p = (1, 1)$) and `s = ![1, 10]` satisfying `0 < stepDist s i` for all `i : Fin 2` (so $0 < s(0) < s(1)$), where `trajInv (rampStep w _ s) (w.loc 1) ≠ stepMap w _ (rampStepGraph w _ s _) s 1`.
- **Sharp repair & downstream invariance (`Papers/arxiv_2504_00301/ContractionMap.lean`):**
  `stepMap_rampStepGraph_le` proves $T(G^{(s)})(s)(i) = \min_{G \in \mathrm{DC}_N} T(G)(s)(i)$, which yields continuity of $\tau \mapsto T(G^{(\tau)})(s^{(\tau)})$ on $[0, 1]$ and establishes Lemma 3.13 unconditionally. Moreover, along every `IsRecurrenceR` sequence dominating `lowerSpeedAtPos`, the gap condition $\sum_{j < i} p_j (t_k(a_i) - t_k(a_j)) \le a_i - a_1 < a_i$ holds automatically (`trajInv_loc_eq_stepMap_of_lowerSpeedAtPos_le`), so Theorem 3.11 and Theorem 1.2 hold unconditionally.

### 4. Positivity vs. Nonnegativity of Expansion Coefficients (Remark 5.8, `main.tex:1549–1564`)

- **Source text (Remark 5.8, `main.tex:1558–1563`):**
  In the expansions $z_1^{(G)}(\underline{a}, \underline{p}) = \sum_{l=1}^N f_{1,l}^{(G)}(\underline{p}) d_l$ and $\widetilde{Z}_{i,j}^{(G)}(\underline{a}, \underline{p}) = \sum_{l=i+1}^N f_{i,j,l}^{(G)}(\underline{p}) d_l$, line `main.tex:1563` states that "the coefficients $f_{1,l}^{(G)}(\underline{p})$ and $f_{i,j,l}^{(G)}(\underline{p})$ are positive for all $l$ and $\underline{p}$."
- **Discrepancy:** Off-diagonal coefficients ($l > 1$ for $f_{1,l}^{(G)}$ and $l > i + 1$ for $f_{i,j,l}^{(G)}$) can vanish identically on valid downward closed graphs, both disconnected and connected.
- **Counterexamples & standing-hypothesis check (`Papers/arxiv_2504_00301/BoundaryWeights.lean`):**
  - `Papers.arxiv_2504_00301.f1Coeff_empty_two_one`: for every `w : ParamSpace 2` (e.g., `canonicalParam 2`), `f1Coeff (DCGraph.empty 2) w _ 1 = 0`.
  - `Papers.arxiv_2504_00301.fEdgeCoeff_complete_three_zero_one_two`: for every `w : ParamSpace 3` (e.g., `canonicalParam 3`), on the connected complete graph `DCGraph.complete 3` with edge $(0, 1)$ and $l = 2$, `fEdgeCoeff (DCGraph.complete 3) w _ 2 = 0`.
- **Sharp repair (`Papers/arxiv_2504_00301/BoundaryWeights.lean`):**
  All coefficients are nonnegative (`f1Coeff_nonneg`, `fEdgeCoeff_nonneg`) and strictly positive on the diagonal indices $l = 0$ and $l = i + 1$ (`f1Coeff_zero_pos`, `fEdgeCoeff_succ_src_pos`), which suffices for all monotonicity and upper-triangularity arguments in Section 5.

### 5. Figure 3 Hasse Polynomial Signs (`main.tex:271`) and Example 5.17 Sign Convention (`main.tex:1895`)

- **Source text:**
  - Figure 3 caption (`main.tex:271`) states that each edge polynomial in the $N = 3$ Hasse diagram is "positive (resp. negative) on the region labeled by the graph corresponding to the Dyck path which is on the top (resp. bottom) end of the edge."
  - Example 5.17 (`main.tex:1895`) writes $z_1^{(G')} - F_{(i,j)}^{(G')}$ (for $Z_{i,j}^{(G')}$) and states that $P_G$ consists of parameters where this difference is "positive (resp. non-positive) if and only if the edge from $G$ and $G'$ is ascending (resp. descending) in the Hasse diagram."
- **Discrepancy:** Because $P_G$ includes part of the boundary where maximal-edge strict inequalities hold ($>$) while minimal-missing-edge inequalities are non-strict ($\le$), the Hasse polynomial is strictly positive on the top region $P_{G_{\mathrm{top}}}$ and nonpositive (`≤ 0`, vanishing on the lower-region boundary inside $P_{G_{\mathrm{bot}}}$ and strictly negative on its interior) on the bottom region $P_{G_{\mathrm{bot}}}$. Furthermore, Example 5.17 swaps ascending and descending signs (and writes $F_{(i,j)}^{(G')}$ in place of $Z_{i,j}^{(G')}$).
- **Counterexamples & standing-hypothesis check (`Papers/arxiv_2504_00301/BoundaryExamples.lean`):**
  - `canonicalParam_three_mem_dc3Mid` shows `canonicalParam 3 ∈ paramRegion dc3Mid _` ($w \in P_{L_3}$), and `hassePolyTopMid_canonicalParam_three` shows `hassePolyTopMid (canonicalParam 3) = 0`.
  - `Papers.arxiv_2504_00301.erratum_fig3_not_strictly_neg_on_region` refutes strict negativity of `hassePolyTopMid` on `paramRegion dc3Mid`.
  - `Papers.arxiv_2504_00301.erratum_exDC3_ascending_sign_reversed` refutes positivity of $z_1^{(K_3)} - Z_{1,3}^{(K_3)}$ on `paramRegion dc3Mid` (ascending edge `dc3Mid ⋖ dc3Top`).
  - `Papers.arxiv_2504_00301.erratum_exDC3_descending_sign_reversed` refutes nonpositivity of $z_1^{(L_3)} - Z_{1,3}^{(L_3)}$ on `paramRegion dc3Top` (descending edge `dc3Mid ⋖ dc3Top`), inhabited via `nonempty_interior_paramRegion`.
- **Sharp repair (`Papers/arxiv_2504_00301/BoundaryExamples.lean`):**
  Exact sign characterizations (`> 0` on the top region, `≤ 0` on the bottom region and `< 0` on its interior) are proved for all five Hasse edges in `hassePoly*_signs`, and the corrected neighbor-sign characterization with $Z_{i,j}^{(G')}$ (`> 0` when $G \gtrdot G'$ is descending from $G$ to $G'$, `≤ 0` when $G \lessdot G'$ is ascending from $G$ to $G'$) is proved in `exDC3_neighbor_sign_iff`.
