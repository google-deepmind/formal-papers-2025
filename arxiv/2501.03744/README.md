# Hydrogen Network Expansion Planning considering the Chicken-and-egg Dilemma and Market Uncertainty (`arXiv:2501.03744v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sezen Ece Kayacık, Beste Basciftci, Albert H. Schrotenboer, Iris F. A. Vis, and Evrim Ursavas**, *"Hydrogen Network Expansion Planning considering the Chicken-and-egg Dilemma and Market Uncertainty"*, `arXiv:2501.03744v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.

## Formalization Notes

The notes below record the statement-level domain/indexing discrepancies, minor typographic repairs, and explicit modeling specializations observed relative to the compiled LaTeX source of **Sezen Ece Kayacık, Beste Basciftci, Albert H. Schrotenboer, Iris F. A. Vis, and Evrim Ursavas**, *"Hydrogen Network Expansion Planning considering the Chicken-and-egg Dilemma and Market Uncertainty"*, `arXiv:2501.03744v2` (`main.tex`). The first two items are verified with compiling Lean 4 counterexamples on genuine `HydrogenExpansionProgram` instances satisfying all standing assumptions (`IsWellPosedProgram`, `IsFirstStageFeasible`, and `demandSupport` membership) and repaired in the corresponding theorem statements.

---

### 1. Flow-Conservation Node-Set Domain in Theorem 3, Model (18), and Section 3 Master Problem (19)

- **Compiled source location (`arXiv:2501.03744v2`)**: `main.tex` lines 587–589 (Theorem 3, Model (18), constraints (18d)–(18f)) and lines 610–612 (Section 3, Master Problem (19), constraints (19d)–(19f)).
- **Note**: In the second-stage operational subproblem (3), constraints (3c)–(3e) (`main.tex` lines 412–414), flow conservation sums strictly over bipartite supply-to-demand and port-to-demand arcs:
  $$
  h_{it} = \sum_{j \in \mathcal{N}^D} z_{ijt}, \qquad v_{it} = \sum_{j \in \mathcal{N}^D} z_{ijt}, \qquad \sum_{i \in \mathcal{N}^S \cup \mathcal{N}^I} z_{ijt} = \xi_{jt}.
  $$
  In Theorem 3 (Model (18), constraints (18d)–(18f), lines 587–589) and Master Problem (19) (constraints (19d)–(19f), lines 610–612), however, the summation index sets are printed as the full node set $\mathcal{N} = \mathcal{N}^S \cup \mathcal{N}^I \cup \mathcal{N}^D$:
  $$
  h^k_{it} = \sum_{j \in \mathcal{N}} z^k_{ijt}, \qquad v^k_{it} = \sum_{j \in \mathcal{N}} z^k_{ijt}, \qquad \sum_{i \in \mathcal{N}} z^k_{ijt} = \xi^k_{jt},
  $$
  while the objective functions in lines 585 and 607 charge transportation costs $c^T_{ijt}$ only over $i \in \mathcal{N}^S \cup \mathcal{N}^I$ and $j \in \mathcal{N}^D$. Under the literal $\mathcal{N}$ summation, a demand-to-demand self-loop $z^k_{jjt} = \xi^k_{jt}$ ($j \in \mathcal{N}^D$) satisfies all three conservation equations with $h^k = 0$, $v^k = 0$, and zero transportation cost on $(\mathcal{N}^S \cup \mathcal{N}^I) \times \mathcal{N}^D$, yielding a strictly smaller objective value than the true operational recourse cost $f(\mathbf{x}, \mathbf{y}, \boldsymbol{\xi}^k)$.
- **Compiling Lean counterexample**: `Papers.arxiv_2501_03744.discrete_literal_node_sum_counterexample` (`Papers/arxiv_2501_03744/Reformulations.lean`).
- **Amended formalization**: `Papers.arxiv_2501_03744.IsDiscreteRecourseFeasible`, `Papers.arxiv_2501_03744.discrete_reformulation` (`Papers/arxiv_2501_03744/Reformulations.lean`), and `Papers.arxiv_2501_03744.IsCCGMasterFeasible` / `Papers.arxiv_2501_03744.IsDiscreteCCGMasterFeasible` (`Papers/arxiv_2501_03744/Algorithms.lean`) enforce the bipartite conservation domain $(\mathcal{N}^S \cup \mathcal{N}^I) \times \mathcal{N}^D$ via `IsSubproblemFeasible`, matching constraints (3c)–(3e).

---

### 2. Scenario Superscript $k$ on Recourse Variables in Master Problem Cut (19b) and Multi-Cut (22)

- **Compiled source location (`arXiv:2501.03744v2`)**: `main.tex` lines 606–608 (Section 3, Master Problem (19), constraint (19b)) and lines 637–639 (Section 3.1, multi-cut constraint (22)).
- **Note**: In Master Problem (19), constraint (19b) (lines 606–608) and multi-cut constraint (22) (lines 637–639), the operational variables on the right-hand side are written as $h_{it}$, $v_{it}$, and $z_{ijt}$ without the scenario superscript $k \in \mathcal{S}'$ (whereas the accompanying flow constraints (19c)–(19f) at lines 609–612 and Theorem 3, Model (18), at lines 584–589 write $h^k_{it}$, $v^k_{it}$, and $z^k_{ijt}$). Treating $(h, z, v)$ as distinct unindexed variables decouples the cut from (19c)–(19f), while sharing a single unindexed operational flow tuple $(\mathbf{h}, \mathbf{z}, \mathbf{v})$ across all scenarios $\boldsymbol{\xi}^{k_1} \neq \boldsymbol{\xi}^{k_2}$ in $\mathcal{S}'$ renders the flow-conservation system infeasible.
- **Compiling Lean counterexample**: `Papers.arxiv_2501_03744.master_cut_unindexed_flow_counterexample` (`Papers/arxiv_2501_03744/Reformulations.lean`).
- **Amended formalization**: `Papers.arxiv_2501_03744.IsCCGMasterFeasible` and `Papers.arxiv_2501_03744.IsCCGMultiCutMasterFeasible` (`Papers/arxiv_2501_03744/Algorithms.lean`) index the master recourse variables $(h^k, z^k, v^k)$ by scenario $k \in \mathcal{S}'$.

---

### 3. Minor Typographic Index and Notation Repairs in `main.tex`

- **Dual cumulative-capacity summation limit in (14a) and (24b)** (`main.tex` lines 523 and 690): Both `(DUALSP)` (14a) and Benders cut (24b) print $\sum_{t' \in [1, t']} -y_{it'} \nu_{it}$ with a prime on the upper summation limit instead of $t' \in [1, t]$. The formalization (`dualSubproblemObj` in `OperationalKKT.lean` and `bendersCutRHS` in `BenchmarkModels.lean`) uses `cumCapacity y i t = ∑_{t' ≤ t} y_{it'}`, matching primal constraint (3b) (`main.tex` line 410).
- **Case study support bound notation** (`main.tex` line 906): The case-study prose prints the demand support bounds as $0.75 \times \bar\mu_{j1}$ and $1.25 \times \overline{\xi}_{jt}$ for the period-$t$ baseline mean $\bar\mu_{jt}$ calibrated at `main.tex` line 707 ($0.75 \times \overline{\mu}_{jt}$ and $1.25 \times \overline{\mu}_{jt}$). `heavennProgram` (`CaseStudy.lean`) uses `0.75 * heavennBarMu j t` and `1.25 * heavennBarMu j t`.
- **Additional minor index/notation typos**: The formalization also reads the following unambiguous typographic slips in `main.tex` per context: $\xi_{it}$ for $\xi_{jt}$ in (5b) (line 436); $\beta^l_{jt}$ for $\beta^m_{jt}$ in (12c) (line 506) and $\bar\beta^l_{jt}$ / omitted $r \in \mathcal{A}_{it}$ in (32a)–(32d) (lines 1423–1429); reversed support interval $[\overline{\xi}_{jt}, \underline{\xi}_{jt}]$ for $[\underline{\xi}_{jt}, \overline{\xi}_{jt}]$ in (15g) (line 543); $\mathbf{while}\ 100\times(1-\mathrm{LB}/\mathrm{UB}) < \epsilon$ for $> \epsilon$ in Algorithm 1 (line 650, matching line 672 prose); and $t \in \mathcal{T}$ for $t \in \mathcal{T} \setminus \{1\}$ in Appendix D (34c) (line 1524, matching (2c) at line 399).

---

### 4. Explicit Proved Dual/Big-$M$ Bounds, Capacity-Range Indexing, and Case Study Distances

- **Explicit proved McCormick and Big-$M$ bounds**: Where `main.tex` assumes unspecified valid upper bounds $\bar\beta^m_{jt}$ (lines 501, 1423) and sufficiently large Big-$M$ constants (lines 475, 546, 1384), the formalization constructs and proves explicit valid bounds: `validBetaBound` (continuous box-moment duality, `MonolithicDuality.lean`), `validDiscreteBetaBound` (discrete moment duality via BFS left-inverse operator norms, with `discrete_validBetaBound_sharpness_counterexample` in `Reformulations.lean` proving that the continuous bound `validBetaBound` does not suffice on general discrete supports), `validKKTBigM` (second-stage operational KKT linearization, `OperationalKKT.lean`), `validBoundedMomentBigM`, and `validBoundedCapBigM` (`MomentVariants.lean`).
- **Capacity-range index type `RangeIdx`**: `IsCapacityRangeFeasible`, `boundedCapMoment`, `unboundedCapMoment` (`Model.lean`), and Theorem 5 (`MomentVariants.lean`) parameterize the capacity ranges $\mathcal{A}_{it}$ by a shared finite index type `RangeIdx` across $(i, t)$ with $(i, t, r)$-indexed bounds $(l_{itr}, u_{itr})$. This matches Section 4.2.4 (`main.tex` line 1176, `HeavennCapRange = Fin 3`) and the $t$-independent spillover coefficient $\lambda^c_{ijr}$ (`main.tex` line 485); any $(i, t)$-varying finite family of range sets embeds via inactive empty intervals $l_{itr} > u_{itr}$.
- **HEAVENN inter-node distances (`heavennDistKm`)**: `main.tex` line 904 computes transportation distances via the OSRM API, whose driving-distance matrix is not tabulated in the manuscript. `CaseStudy.lean` (`heavennDistKm`) computes exact planar Euclidean kilometric distances (`111` km/deg latitude, `67` km/deg longitude at $53^\circ\text{N}$) directly from the tabulated geographic coordinates in Tables 4–5 (`main.tex` lines 1453–1512).

## Source & Attribution

- **Title**: *Hydrogen Network Expansion Planning considering the Chicken-and-egg Dilemma and Market Uncertainty*
- **Author(s)**: Sezen Ece Kayacık, Beste Basciftci, Albert H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas
- **Copyright**: Copyright © 2025 Sezen Ece Kayacık, Beste Basciftci, Albert H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03744 (`arXiv:2501.03744v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical optimization models, duality derivations, exact mixed-integer and semi-infinite reformulation theorems, column-and-constraint generation (C&CG) and Benders decomposition guarantees, benchmark evaluation models, and the Northern Netherlands (HEAVENN) hydrogen valley dataset in `arXiv:2501.03744v2` under standard Lean axioms:

- **Two-stage distributionally robust model with endogenous uncertainty (Sections 2.1–2.2)**: tripartite hydrogen network $(\mathcal{N}^S, \mathcal{N}^I, \mathcal{N}^D)$, multi-period facility-opening binaries $\mathbf{x}$ and capacity additions $\mathbf{y}$, operational hydrogen production/import/transport LP subproblem $f(\mathbf{x}, \mathbf{y}, \boldsymbol{\xi})$ with relatively complete recourse, joint convexity and Lipschitz continuity of $f$, and Borel probability measure ambiguity sets $\mathcal{U}(\mathbf{x})$ and $\mathcal{U}(\mathbf{e})$ over box support $\mathcal{S} = [\underline{\boldsymbol{\xi}}, \overline{\boldsymbol{\xi}}]$ with decision-dependent location-based and capacity-based first-moment bands.
- **Strong moment duality and exact reformulations (Sections 2.2–2.3, Appendices A–B, Theorems 1–5)**:
  - **Theorem 1 (`monolithic_reformulation` & `monolithic_reformulation_bounded`)**: unconditional strong semi-infinite moment duality on box-supported ambiguity sets (valid for all $\epsilon_{jt} \ge 0$, including exact-mean $\epsilon_{jt} = 0$, via convex separation and explicit Lipschitz dual bounds `validBetaBound`).
  - **Theorem 2 (`continuous_reformulation`)**: exact binary McCormick linearization of $x_{it}\beta^m_{jt}$ combined with KKT complementary-slackness big-$M$ linearization of the inner operational LP subproblem.
  - **Remark 1 & Theorem 3 (`discrete_reformulation`)**: single-stage MILP reformulation over finite discrete scenario sets $\mathcal{K} \subseteq \mathcal{S}$, proved unconditionally for all $\epsilon_{jt} \ge 0$ using an explicit basic-feasible-solution McCormick dual multiplier bound `validDiscreteBetaBound`.
  - **Appendix A, Theorem 4 (`bounded_moment_reformulation`)**: exact big-$M$ linearization of the capped location-based moment function $\min(\bar\mu_{jt}(1 + \sum_i \lambda^l_{ij} x_{it}), \bar\mu_{jt}(1 + \overline{B}_{jt}))$.
  - **Appendix B, Theorem 5 (`capacity_based_reformulation` & `bounded_capacity_based_reformulation`)**: exact McCormick and bounded-min reformulations under piecewise-constant capacity-regime moment functions $\mu_{jt}(\mathbf{e})$.
- **Accelerated C&CG, Benders decomposition, and benchmark models (Section 3, Section 4.2.2, Appendix D)**:
  - Classical and discrete-support (Remark 2) C&CG master lower bounds, scenario-subset monotonicity, subproblem attainment, candidate upper bounds, and zero-gap global optimality (`isRobustOptimal_of_ccg_zero_gap`, `isDiscreteRobustOptimal_of_ccg_zero_gap`).
  - Algorithm 1 acceleration strategies: dynamic relative gap $\delta\% = \max\{\min\{\delta^i, f^{\%}\frac{\mathrm{UB}-\mathrm{LB}}{\mathrm{UB}}\}, \delta^f\}$ and certified global suboptimality under inexact master solves (`inexact_ccg_suboptimality_bound`); period decomposition $(SP) = \sum_{t \in \mathcal{T}} (SP_t)$ (`ccgSubproblemVal_eq_sum_period`) and multi-cut dominance over single-cut C&CG with a strict separation witness (`exists_multiCut_strictly_tighter_than_singleCut`); and $|\mathcal{N}^D| \times |\mathcal{T}|$ distinct single-spike warm-start scenarios (`card_image_singleSpikeScenario`).
  - Benders row-generation master problem `(BMP)` and cut dominance proving every C&CG master feasible point satisfies the Benders dual cuts (`isBendersMasterFeasible_of_isCCGMasterFeasible`).
  - Out-of-sample simulation evaluation (Section 4.2.2, `exists_isLeast_outOfSampleObj`) and Appendix D decision-dependent deterministic formulation (`exists_isLeast_deterministicObj` and `deterministic_le_robustObjective`).
- **HEAVENN Northern Netherlands case study (Section 4.2 & Appendix C)**: concrete 5-supply (Eemshaven, Delfzijl, Emmen, Groningen, Zuidwending), 1-port (Eemshaven Port), 13-demand (D1–D13), 5-period (2030–2050) instance from Tables 4–5, verifying unconditional ambiguity-set nonemptiness for all feasible expansion plans, existence of optimal robust plans (`exists_isRobustOptimal_heavenn`), strict endogenous demand growth (`heavenn_ddu_strict_demand_increase`), and unconditional instantiations of Theorems 1–5 and algorithmic bounds.

*Scope note on empirical experiments*: Empirical Gurobi solver runtime tables (Section 4.1) and numerical sensitivity bar/line plots (Section 4.2) report computational experiments rather than mathematical theorems and are outside formal theorem scope; all underlying mathematical formulations, parameters, and structural properties are formalized. Discrepancies, minor typographic repairs, and modeling clarifications relative to `arXiv:2501.03744v2` are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.03744v2`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 2.1–2.2 (Equations (2)–(9)) | `Papers/arxiv_2501_03744/Model.lean` | `NetworkNode`, `HydrogenExpansionProgram`, `IsFirstStageFeasible`, `IsSubproblemFeasible`, `recourseValue`, convexity, endogenous moment functions |
| Section 2.1 (Equations (1) and (4)) | `Papers/arxiv_2501_03744/Ambiguity.lean` | Lipschitz & continuity of `recourseValue`, Borel `ambiguitySet`, `worstCaseExpectedCost`, `robustObjective`, `IsRobustOptimal` |
| Section 2.1, Theorem 1 (Equation (6)) | `Papers/arxiv_2501_03744/MonolithicDuality.lean` | `IsMomentDualFeasible`, `validBetaBound`, unconditional strong moment duality, `monolithic_reformulation`, `monolithic_reformulation_bounded` |
| Section 2.3 (Equations (14)–(16)) | `Papers/arxiv_2501_03744/OperationalKKT.lean` | Operational LP duality, `validKKTBigM`, `IsKKTLinearFeasible`, `recourseValue_eq_sSup_kktLinear` |
| Section 2.3, Theorems 2–3 & Remark 1 | `Papers/arxiv_2501_03744/Reformulations.lean` | `IsMcCormickFeasible`, `continuous_reformulation`, `validDiscreteBetaBound`, `discrete_reformulation`, counterexamples |
| Appendices A–B, Theorems 4–5 | `Papers/arxiv_2501_03744/MomentVariants.lean` | `IsBoundedMinFeasible`, `bounded_moment_reformulation`, `IsCapMcCormickFeasible`, `capacity_based_reformulation`, `bounded_capacity_based_reformulation` |
| Sections 3–3.1, Algorithm 1 & Remark 2 | `Papers/arxiv_2501_03744/Algorithms.lean` | Classical, multi-cut & discrete C&CG, `dynamicRelGap`, `inexact_ccg_suboptimality_bound`, `ccgSubproblemVal_eq_sum_period`, `singleSpikeScenario` |
| Sections 3.2, 4.2.2 & Appendix D | `Papers/arxiv_2501_03744/BenchmarkModels.lean` | `IsBendersMasterFeasible`, `isBendersMasterFeasible_of_isCCGMasterFeasible`, `exists_isLeast_outOfSampleObj`, `exists_isLeast_deterministicObj`, `deterministic_le_robustObjective` |
| Section 4.2 & Appendix C (Tables 4–5) | `Papers/arxiv_2501_03744/CaseStudy.lean` | `heavennProgram`, `heavenn_ambiguitySet_nonempty`, `exists_isRobustOptimal_heavenn`, unconditional HEAVENN instantiations of Theorems 1–5 & algorithmic bounds |
