# Formalization of *Green Inventory Management: Leveraging Multiobjective Reverse Logistics* (`arXiv:2509.19639v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: I. B. Wadhawan and M. M. Rizvi, *"Green Inventory Management: Leveraging Multiobjective Reverse Logistics"*, `arXiv:2509.19639v2` (`EPQ_V2_ArXiV.tex`, dated 2026-06-22).

The notes below record statement discrepancies and boundary refinements identified while formalizing `arXiv:2509.19639v2`, together with compiling counterexamples on genuine `InventoryRates` and `EnvironmentalRates` configurations satisfying all standing assumptions of the paper ([`CostCounterexamples.lean`](Papers/arxiv_2509_19639/CostCounterexamples.lean) and [`ParetoCounterexamples.lean`](Papers/arxiv_2509_19639/ParetoCounterexamples.lean)) and the corresponding sharp amended theorems.

---

### 1. Sublevel Boundedness and Strict Secondary Return Loss $r < 1$ in Theorem 4.1

- **Source location (`arXiv:2509.19639v2`)**:
  Section 4.2, standing assumptions and Theorem 4.1 (, `EPQ_V2_ArXiV.tex` lines 336–388).
- **Printed statement**:
  Under $D_p, D_r, S_p, S_r, h_p, h_r > 0$, $0 < p, q, r \le 1$, and $\lambda \ge D_r$, Theorem 4.1 states that *"the feasible set $X$ is nonempty and bounded"*, arguing from asymptotic growth of $C(Q_p, Q_r, m, n, s)$ that *"any minimizing sequence must lie in a bounded region. Thus the feasible region containing optimal solutions is bounded."*
- **Mathematical note**:
  1. **Feasible set vs. objective sublevel sets**: As used in the nonemptiness proof on lines 361–362 (*"for any fixed $Q_r \ge 1$, choosing $Q_p$ sufficiently large guarantees feasibility"*), the feasible set $X$ itself is unbounded for every positive parameter choice. The analytical property addressed by lines 383–387 is boundedness of the **cost sublevel sets** $\{x \in X \mid C(x) \le M\}$ (coercivity of $C$ on $X$) and hence existence of a global minimizer.
  2. **Boundary case $r = 1$**: Under $0 < p, q, r \le 1$, at the boundary $r = 1$ with $s = 1$ and $m = n = 1$, the net loss factor $1 - s r$ vanishes, reducing constraint `\eqref{con1}` to
     \[
       \frac{2 S_r D_r}{h_r Q_r} \le p q Q_p,
     \]
     whose left-hand side decreases to $0$ as $Q_r \to \infty$ for fixed $Q_p$. Along $(Q_p, Q_r, 1, 1, 1)$ with fixed $Q_p$ and $Q_r \to \infty$, the numerator of $C$ stays bounded while the cycle length $T = T_p + Q_r / D_r \to \infty$, so $C(Q_p, Q_r, 1, 1, 1) = O(1 / Q_r) \to 0$. Because $C(x) > 0$ on $X$, every nonempty sublevel set $\{x \in X \mid C(x) \le M\}$ ($M > 0$) is unbounded at $r = 1$, and $C$ attains no global minimum on $X$.
  3. **Source of coercivity and growth order**: In the proof of Theorem 4.1 (lines 368–380), the supply-depot holding cost $\bigl(\frac{T_p Q_p (P - D_p)}{2 P} + \frac{T_r Q_r (\lambda - D_r)}{2 \lambda}\bigr) h_p$ simplifies identically to $\frac{S_p}{n} + \frac{S_r h_p}{m h_r}$ (independent of $Q_p, Q_r$), and after dividing by $T = T_p + T_r$, $C$ grows linearly ($O(Q_p)$ along fixed $Q_r, m, n, s$) rather than as $\Theta(Q_p^2)$. When $r < 1$, constraint `\eqref{con1}` enforces $(1 - r) m Q_r \le n Q_p$, and the repair-depot collection term $\frac{R_1 T_p^2}{2 T} h_r$ yields the uniform linear lower bound $c (n Q_p + m Q_r) \le C(x)$ with $c > 0$. (In the nonemptiness step on line 361, $Q_r$ is likewise chosen above $2 S_r D_r / h_r$ so that $1 - \frac{2 S_r D_r}{h_r Q_r^2} > 0$ and $\lambda > D_r$.)
- **Lean counterexamples ([`CostCounterexamples.lean`](Papers/arxiv_2509_19639/CostCounterexamples.lean))**:
  - `InventoryRates.not_isBounded_feasibleSet`: $\neg\,\mathrm{IsBounded}(X)$ for all `par` satisfying `PosAssumptions`.
  - `example1R1_sublevel_unbounded` and `example1R1_no_isMinOn_inventoryCost`: on `example1R1Rates := { example1Rates with r := 1 }` (satisfying all standing assumptions of lines 341–344), every sublevel set $\{x \in X \mid C(x) \le M\}$ ($M > 0$) is unbounded and no global minimizer of $C$ exists on $X$.
  - `example1_inventoryCost_linear_upper_bound`: affine-linear upper bound on $C(Q_p, 1000, 1, 1, 0)$ for all $Q_p \ge 1400$ in `example1Rates`.
- **Amended statements ([`Feasibility.lean`](Papers/arxiv_2509_19639/Feasibility.lean))**:
  `InventoryRates.feasibleSet_nonempty` proves $X \ne \emptyset$ across $0 < r \le 1$; under $r < 1$, `InventoryRates.costCoercivityCoeff_mul_le_inventoryCost`, `InventoryRates.isBounded_sublevel_feasibleSet`, `InventoryRates.isCompact_sublevel_feasibleSet`, and `InventoryRates.exists_isMinOn_inventoryCost` prove linear coercivity, sublevel boundedness and compactness, and attainment of a global minimum on $X$.

---

### 2. Demand-Rate Slope Condition $b_p \le 2 a_p D_p$ in Proposition 5.1

- **Source location (`arXiv:2509.19639v2`)**:
  Section 5.1, Proposition 5.1 (*Lot Size–Emission Monotonicity*, `EPQ_V2_ArXiV.tex` lines 606–642).
- **Printed statement**:
  *"Assume the emission function $G_p(P) = a_p P^2 - b_p P + c_p$, $a_p > 0$, is convex in $P$. Then for sufficiently large $Q_p$, $G_p(Q_p, n)$ is decreasing in $Q_p$."*
- **Mathematical note**:
  As $Q_p \to \infty$, the endogenous production rate $P(Q_p, n) = D_p / \bigl(1 - \frac{2 S_p D_p}{h_p (n Q_p)^2}\bigr)$ decreases strictly toward $D_p^+$ (`strictAntiOn_prodRateFun`). By the chain rule (line 631),
  \[
    \frac{\partial G_p}{\partial Q_p} = (2 a_p P(Q_p, n) - b_p)\,\frac{\partial P}{\partial Q_p},
    \qquad \frac{\partial P}{\partial Q_p} < 0.
  \]
  Line 635 of the proof notes that $(2 a_p P - b_p)$ *"is positive under standard parameter settings"*, without stating the corresponding parameter condition in the proposition header. Because $\lim_{Q_p \to \infty} P(Q_p, n) = D_p$, $G_p(Q_p, n)$ is eventually decreasing in $Q_p$ if and only if $b_p \le 2 a_p D_p$:
  - When $b_p \le 2 a_p D_p$, $P(Q_p, n) > D_p$ implies $2 a_p P(Q_p, n) - b_p > 0$ across the entire positive-denominator domain, so $G_p(Q_p, n)$ is strictly decreasing in $Q_p$ globally (not merely for large $Q_p$).
  - When $2 a_p D_p < b_p$, $P(Q_p, n) < b_p / (2 a_p)$ for all $Q_p$ above an explicit threshold (`prodGHGMonoThreshold`), so $2 a_p P(Q_p, n) - b_p < 0$ and $G_p(Q_p, n)$ is **strictly increasing** for all sufficiently large $Q_p$.
- **Lean counterexamples ([`Emissions.lean`](Papers/arxiv_2509_19639/Emissions.lean) and [`ParetoCounterexamples.lean`](Papers/arxiv_2509_19639/ParetoCounterexamples.lean))**:
  - `strictMonoOn_prodGHG_of_bp_gt` and `exists_feasible_prodGHG_lt_of_bp_gt` ([`Emissions.lean`](Papers/arxiv_2509_19639/Emissions.lean)): general-parameter converse proving strict increase above `prodGHGMonoThreshold` and along arbitrarily large feasible integer lot sizes whenever $2 a_p D_p < b_p$.
  - `prop2Counter_strictMonoOn_prodGHG`, `prop2Counter_strictMonoOn_ghgCost`, and `prop2Counter_disproves_proposition2` ([`ParetoCounterexamples.lean`](Papers/arxiv_2509_19639/ParetoCounterexamples.lean)): on `prop2CounterRates := { example2Rates with Dp := 10 }` and `example2EnvRates` ($a_p = 0.003 > 0$, $b_p = 0.12$, $2 a_p D_p = 0.06 < b_p$, satisfying `PosAssumptions`, $r < 1$, and `PosGHG`), `prodGHG` and `ghgCost` are strictly increasing for all $Q_p \ge 12$, including feasible integer vectors $(Q_1, 566, 1, 1, 1), (Q_2, 566, 1, 1, 1) \in X$ with $Q_0 \le Q_1 < Q_2$ for every threshold $Q_0$.
- **Amended statement ([`Emissions.lean`](Papers/arxiv_2509_19639/Emissions.lean))**:
  `strictAntiOn_prodGHG_qp` (and `strictAntiOn_remanGHG_qr` on the remanufacturing side) proves strict antitonicity on the full positive-denominator domain under the sharp condition `env.bp ≤ 2 * env.ap * par.Dp` (satisfied by `example2Rates` and `example2EnvRates` via `example2EnvRates_bp_le`).

---

### 3. Existence of Pareto-Optimal Solutions at $r = 1$ in Theorem 6.1

- **Source location (`arXiv:2509.19639v2`)**:
  Section 6.2, Theorem 6.1 (*Existence of Pareto Solutions*, `EPQ_V2_ArXiV.tex` lines 874–888).
- **Printed statement**:
  *"The bi-objective problems (6) and (9) admit at least one Pareto-optimal solution."*
- **Mathematical note**:
  - **Problem (9) (`\eqref{modelmop2}`, inventory cost $C$ and energy cost $E$)**: Because $E(x)$ satisfies a uniform positive linear lower bound $c (n Q_p + m Q_r) \le E(x)$ on $X$ even at $r = 1$ (`exists_pos_energyCost_linear_lower_bound_feasibleSet`), every energy sublevel set is compact and problem (9) admits a Pareto-optimal solution across the full range $0 < r \le 1$.
  - **Problem (6) (`\eqref{modelmop1}`, inventory cost $C$ and GHG cost $G$)**: At $r = 1$, whenever $b_p \le 2 a_p D_p$ and $b_r \le 2 a_r D_r$ (as in Example 6.1), increasing $Q_p$ and $Q_r$ at $m = n = s = 1$ simultaneously drives $C(Q_p, Q_r, 1, 1, 1) \to 0^+$ (as $Q_r \to \infty$ after choosing $Q_p$ large) and strictly decreases $G(Q_p, Q_r, 1, 1, 1)$ toward its strict demand-rate floor. Consequently, **every** feasible vector $x \in X$ is strongly dominated in both objectives $(C, G)$ by a feasible vector $(Q_p, Q_r, 1, 1, 1) \in X$, so both the Pareto set and the weak Pareto set of problem (6) are empty.
- **Lean counterexamples ([`ParetoCounterexamples.lean`](Papers/arxiv_2509_19639/ParetoCounterexamples.lean))**:
  `InventoryRates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one`, `InventoryRates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one`, `example2R1Rates_weakParetoSet_empty`, and `example2R1Rates_paretoSet_empty` on `example2R1Rates := { example2Rates with r := 1 }` and `example2EnvRates`.
- **Amended statements ([`ParetoExistence.lean`](Papers/arxiv_2509_19639/ParetoExistence.lean))**:
  - Problem (6): `InventoryRates.exists_isEfficient_ghgBiObj` proves existence of a Pareto-efficient solution under `PosAssumptions` and $r < 1$.
  - Problem (9): `InventoryRates.exists_isEfficient_energyBiObj` proves existence of a Pareto-efficient solution under `PosAssumptions` and `EnvironmentalRates.PosEnergy` across $0 < r \le 1$.

---

### 4. Section 3 Prose Inequalities $D_p \ge n Q_p$ and $D_r \ge m Q_r$ vs. Formal Feasible Set $X$

- **Source location (`arXiv:2509.19639v2`)**:
  Section 3 (, `EPQ_V2_ArXiV.tex` line 245) vs. `\eqref{eqmathemodel1}` (lines 311–320), Section 4.2 definition of $X$ (lines 336–338), `\eqref{modelmop1}` (lines 698–707), and `\eqref{modelmop2}` (lines 795–804).
- **Mathematical note**:
  Line 245 remarks in prose that *"in the new procurement period $T_p$, the demand fulfils $D_p \ge n Q_p$. Similarly, in the repair cycle $T_r$, $D_r \ge m Q_r$"* (comparing demand rates per unit time against dimensionless cycle batch counts, where $D_p T_p = n Q_p$ and $D_r T_r = m Q_r$). None of the formal optimization problem definitions (`\eqref{eqmathemodel1}`, line 336, `\eqref{modelmop1}`, `\eqref{modelmop2}`) include $D_p \ge n Q_p$ or $D_r \ge m Q_r$ in $X$. Imposing them literally would make Example 4.1 infeasible—positivity of the endogenous rate denominators requires $(n Q_p)^2 > 2 S_p D_p / h_p = 240{,}000 > 250^2 = D_p^2$ and $(m Q_r)^2 > 2 S_r D_r / h_r = 350{,}000 > 250^2 = D_r^2$—and is violated at both reported benchmark solutions ($n Q_p = 911 > 250 = D_p$ and $m Q_r = 3050 > 250 = D_r$ in Example 4.1; $m Q_r = 566 > 422 = D_r$ in Example 6.1). Following line 336 and `\eqref{eqmathemodel1}`, `InventoryRates.feasibleSet` formalizes $X$ without those prose inequalities.
- **Lean witnesses ([`CostCounterexamples.lean`](Papers/arxiv_2509_19639/CostCounterexamples.lean))**:
  `example1_feasibleSet_violates_demand_ge_batch`, `example1OptVec_violates_demand_ge_batch`, and `example2OptVec_violates_remanDemand_ge_batch`.

---

### Minor Typographical Notes

- In `\eqref{eqcost1a}` (`EPQ_V2_ArXiV.tex` line 302), the repair-depot setup cost is printed as $S_n$ for the parameter $S_r$ defined in Section 3 (line 217) and evaluated in Examples 4.1 and 6.1 (`example1_inventoryCost_bounds`, `example2_inventoryCost_bounds`).
- In Example 6.1 (, lines 737 and 764), the transport parameters $(t_c, e_t)$ entering $G_t = \frac{D_p + D_r}{t_c} g_t e_t$ are not listed explicitly in line 737; under `example2EnvRates` ($e_t = 0$, i.e., zero transport offset), $(G_p + G_r) C_{\mathrm{GHG}} \approx 6826.48$ (`example2_ghgCost_bounds`), accounting for the remaining constant transport term $G_t C_{\mathrm{GHG}} \approx 22.74$ in the reported figure $\$6{,}849.22$. Likewise, in Section 6.2 (lines 826 and 870), the specific energy weights $(K_p, K_r, W_p, W_r, C_{\mathrm{ENG}})$ are not listed explicitly in prose; `example2EnergyMinVec_le_energyCost_on_grid` and `example2_energy_tradeoff` prove energy-grid optimality at $(1000, 400, 1, 1, 1)$ ($C \approx 2{,}617.78$, matching `2,618` on line 826) and the strict cost-vs-energy trade-off universally for every `env : EnvironmentalRates` satisfying `env.PosEnergy`.

## Source & Attribution

- **Title**: *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
- **Authors**: I. B. Wadhawan and M. M. Rizvi
- **Copyright**: Copyright © 2026 I. B. Wadhawan and M. M. Rizvi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19639 (`arXiv:2509.19639v2`; `arXiv math.OC (2026)`, staged TeX source `EPQ_V2_ArXiV.tex`, dated 2026-06-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_19639.lean` and `Papers/arxiv_2509_19639/*.lean`) and companion documentation (`README.md`) constitute an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, propositions, theorems, proofs, and numerical benchmarks into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical models, depot-area derivations, analytical propositions and theorems, multiobjective scalarization subproblems, and benchmark evaluations of Wadhawan and Rizvi (`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `megatheorem` axioms and no unproved conjecture or preprint hypotheses:

- **Reverse-Logistics EPQ Model & Appendix Geometry (Sections 3, 4.1, and 7)**: Formalizes the inventory and environmental rate structures (`InventoryRates`, `EnvironmentalRates`) in `namespace Papers.arxiv_2509_19639`, mixed-integer and continuous-relaxation decision sets on `Fin 5 → ℝ`, endogenous production and remanufacturing rates $P(Q_p, n)$ and $\lambda(Q_r, m)$ with positive rate-denominator guards (`PosRateDenoms`), the remanufacturing stock constraint `\eqref{con1}`, depot holding areas, average inventory cost $C(Q_p, Q_r, m, n, s)$ (`\eqref{eqcost1a}`), the exact supply-depot cancellation identity (`supplyDepotArea_mul_hp_eq`), Appendix triangle/rectangle area decompositions (`supplyDepotArea_eq_triangles`, `repairDepotArea_eq_appendix`), repair-depot nonnegativity, and strict cost positivity (`inventoryCost_pos`).
- **Feasibility, Coercivity, Nonconvexity & Single-Objective Benchmarks (Sections 4.2–4.4)**: Proves nonemptiness of the mixed-integer feasible set $X$ (`feasibleSet_nonempty`), explicit linear coercivity $c(n Q_p + m Q_r) \le C(x)$, boundedness and compactness of objective sublevel sets, and attainment of a global minimum on $X$ when $r < 1$ (Theorem 4.1, `exists_isMinOn_inventoryCost`); computes both first and second derivatives of $P(Q_p, n)$ with respect to $Q_p$ (`hasDerivAt_prodRateFun`, `hasDerivAt_deriv_prodRateFun`) and proves general-parameter nonconvexity and nonconcavity of $C$ along feasible integer midpoint triples and convex line segments in the continuous relaxation for every positive parameter configuration (Proposition 4.1); and certifies the numerical cost/rate bounds of Example 4.1 and the Section 4.4 sensitivity experiments.
- **GHG Emissions, Monotonicity & Energy Coercivity (Section 5)**: Formalizes production, remanufacturing, and transportation GHG emissions (`prodGHG`, `remanGHG`, `transportGHG`, `ghgCost`), exact chain-rule derivatives, strict lot-size–emission antitonicity under $b_p \le 2 a_p D_p$ (`strictAntiOn_prodGHG_qp`) together with its sharpness converse under $2 a_p D_p < b_p$ (`strictMonoOn_prodGHG_of_bp_gt`, Proposition 5.1), production and remanufacturing energy consumption (`prodEnergy`, `remanEnergy`, `energyCost`), strict lot-size–energy monotonicity, and compactness and minimizer existence for energy sublevel sets across the full range $0 < r \le 1$ (`exists_isMinOn_energyCost`).
- **Multiobjective Scalarization & Pareto Optimality (Section 6)**: Reusing `PaperLib.Optimization.Multiobjective.LocalCriticality`, formalizes the positive normalized weight simplex $W$ (`fvcWeightSet`), the feasible-value-constraint subproblems $(P_{\hat{x}}^1)$–$(P_{\hat{x}}^4)$ (`\eqref{nchep1}`–`\eqref{nchep4}`), weak and objective-unique Pareto soundness, exact weight-balanced and utopia-shifted Pareto completeness, solvability of all four scalarized MINLP subproblems, existence of Pareto-optimal solutions for both the inventory–GHG problem (`exists_isEfficient_ghgBiObj`, for $r < 1$) and the inventory–energy problem (`exists_isEfficient_energyBiObj`, across $0 < r \le 1$) in Theorem 6.1, feasibility of both the $[1000, 1500] \times [500, 1000]$ GHG grid and the $[1000, 1200] \times [400, 700]$ energy grid in Example 6.1, optimality of $(1000, 400, 1, 1, 1)$ ($C \approx 2{,}617.78$) for `energyCost` over the energy grid, and strict bi-objective cost-vs-GHG and cost-vs-energy trade-offs.

Empirical solver runtimes, local-solver initialization notes, and filtered solver point counts obtained via BONMIN/AMPL/MATLAB (Tables 1–2 and Section 6.3) are software-experiment discussions outside mathematical theorem scope. Four compiled-source statement discrepancies—the strict boundary condition $r < 1$ in Theorem 4.1 and Theorem 6.1 (`\eqref{modelmop1}`), the slope threshold $b_p \le 2 a_p D_p$ in Proposition 5.1, and the omission of the Section 3 prose inequalities $D_p \ge n Q_p$, $D_r \ge m Q_r$ from the formal feasible set $X$—are documented with genuine-carrier counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Item (`arXiv:2509.19639v2`) | Module | Principal Declarations (`namespace Papers.arxiv_2509_19639`) |
|:--- |:--- |:--- |
| Section 3, Section 4.1 (`\eqref{con1}`, `\eqref{eqcost1a}`, `\eqref{eqmathemodel1}`), Section 5 rate parameters | [`Defs.lean`](Papers/arxiv_2509_19639/Defs.lean) | `InventoryRates`, `InventoryRates.PosAssumptions`, `EnvironmentalRates`, `EnvironmentalRates.PosGHG`, `EnvironmentalRates.PosEnergy`, `decisionVec`, `setQuality`, `IsIntegralDecision`, `IsContinuousDecision`, `InventoryRates.prodRate`, `InventoryRates.remanRate`, `InventoryRates.PosRateDenoms`, `InventoryRates.remanStockLHS`, `InventoryRates.supplyDepotArea`, `InventoryRates.repairDepotArea`, `InventoryRates.inventoryCost`, `InventoryRates.feasibleSet`, `InventoryRates.continuousFeasibleSet` |
| Section 3, Section 4.1, Section 7 Appendix | [`DepotArea.lean`](Papers/arxiv_2509_19639/DepotArea.lean) | `InventoryRates.prodRate_gt_Dp`, `InventoryRates.remanRate_gt_Dr`, `InventoryRates.remanStockLHS_eq`, `InventoryRates.supplyDepotArea_mul_hp_eq`, `InventoryRates.supplyDepotArea_eq_triangles`, `InventoryRates.repairDepotArea_eq_appendix`, `InventoryRates.repairDepotArea_nonneg`, `InventoryRates.inventoryCost_pos`, `InventoryRates.continuous_inventoryCost_setQuality`, `example1Rates` |
| Section 4.2, Theorem 4.1 | [`Feasibility.lean`](Papers/arxiv_2509_19639/Feasibility.lean) | `InventoryRates.feasibleSet_nonempty`, `InventoryRates.continuousFeasibleSet_nonempty`, `InventoryRates.costCoercivityCoeff_mul_le_inventoryCost`, `InventoryRates.isBounded_sublevel_continuousFeasibleSet`, `InventoryRates.isBounded_sublevel_feasibleSet`, `InventoryRates.isCompact_sublevel_feasibleSet`, `InventoryRates.exists_isMinOn_inventoryCost` |
| Section 4.2, Proposition 4.1 (Nonconvexity of $C$) | [`Nonconvexity.lean`](Papers/arxiv_2509_19639/Nonconvexity.lean) | `prodRateFun`, `hasDerivAt_prodRateFun`, `hasDerivAt_deriv_prodRateFun`, `strictAntiOn_prodRateFun`, `InventoryRates.exists_feasibleSet_midpoint_convexity_failure`, `InventoryRates.exists_feasibleSet_midpoint_concavity_failure`, `InventoryRates.not_convexOn_inventoryCost_continuous_of_pos`, `InventoryRates.not_concaveOn_inventoryCost_continuous_of_pos`, `InventoryRates.exists_segment_not_convexOn_inventoryCost`, `InventoryRates.exists_segment_not_concaveOn_inventoryCost` |
| Section 4.3 Example 4.1, Section 4.4 | [`Sensitivity.lean`](Papers/arxiv_2509_19639/Sensitivity.lean) | `example1OptVec`, `example1_prodRate_bounds`, `example1_remanRate_bounds`, `example1_inventoryCost_bounds`, `example1_exists_isMinOn_inventoryCost`, `sensLow_inventoryCost_bounds`, `sensHigh_inventoryCost_bounds`, `sensLow_inventoryCost_lt_sensHigh`, `sensRemanLow_inventoryCost_lt_example1` |
| Section 5.1 & Proposition 5.1 (GHG Emissions) | [`Emissions.lean`](Papers/arxiv_2509_19639/Emissions.lean) | `prodGHG`, `remanGHG`, `transportGHG`, `ghgCost`, `hasDerivAt_prodGHG_qp`, `prodGHG_qp_deriv_neg`, `strictAntiOn_prodGHG_qp`, `strictAntiOn_remanGHG_qr`, `ghgCost_gt_floor`, `prodGHGMonoThreshold`, `strictMonoOn_prodGHG_of_bp_gt`, `exists_feasible_prodGHG_lt_of_bp_gt` |
| Section 5.2 (Energy Consumption) & Example 6.1 parameters | [`Energy.lean`](Papers/arxiv_2509_19639/Energy.lean) | `prodEnergy`, `remanEnergy`, `energyCost`, `energyCost_pos`, `strictMonoOn_prodEnergy_qp`, `strictMonoOn_remanEnergy_qr`, `isBounded_energySublevel_feasibleSet`, `isCompact_energySublevel_feasibleSet`, `exists_isMinOn_energyCost`, `ghgBiObj`, `energyBiObj`, `example2Rates`, `example2EnvRates` |
| Section 6 (, `\eqref{nchep1}`–`\eqref{nchep4}`) | [`Scalarization.lean`](Papers/arxiv_2509_19639/Scalarization.lean) | `fvcWeightSet`, `fvcConstraintSet1`, `fvcConstraintSet2`, `ghgFVCSet1`, `ghgFVCSet2`, `energyFVCSet1`, `energyFVCSet2`, `isWeaklyEfficient_of_isMinOn_fvc1`, `isEfficient_of_isMinOn_fvc1_of_obj_eq`, `exists_fvcWeight_balance_and_isMinOn_of_isEfficient`, `exists_fvcWeight_shifted_of_isEfficient`, `exists_isMinOn_ghgFVCSet1`, `exists_isMinOn_ghgFVCSet2`, `exists_isMinOn_energyFVCSet1`, `exists_isMinOn_energyFVCSet2` |
| Section 6 Theorem 6.1 & Example 6.1 | [`ParetoExistence.lean`](Papers/arxiv_2509_19639/ParetoExistence.lean) | `InventoryRates.exists_isEfficient_ghgBiObj`, `InventoryRates.paretoFront_ghgBiObj_nonempty`, `InventoryRates.exists_isEfficient_energyBiObj`, `InventoryRates.paretoFront_energyBiObj_nonempty`, `example2OptVec`, `example2_inventoryCost_bounds`, `example2_ghgGrid_mem_feasibleSet`, `example2_ghg_tradeoff`, `example2_energyGrid_mem_feasibleSet`, `example2EnergyMinVec`, `example2EnergyMinVec_inventoryCost_bounds`, `example2EnergyMinVec_le_energyCost_on_grid`, `example2_energy_tradeoff`, `example2_exists_fvcWeight_utopia_energy` |
| Section 3 & Section 4.2 discrepancy counterexamples | [`CostCounterexamples.lean`](Papers/arxiv_2509_19639/CostCounterexamples.lean) | `example1_feasibleSet_violates_demand_ge_batch`, `example1OptVec_violates_demand_ge_batch`, `example2OptVec_violates_remanDemand_ge_batch`, `InventoryRates.not_isBounded_feasibleSet`, `example1R1Rates`, `example1R1_sublevel_unbounded`, `example1R1_no_isMinOn_inventoryCost`, `example1_inventoryCost_linear_upper_bound` |
| Section 5.1 & Section 6 discrepancy counterexamples | [`ParetoCounterexamples.lean`](Papers/arxiv_2509_19639/ParetoCounterexamples.lean) | `prop2CounterRates`, `prop2Counter_strictMonoOn_prodGHG`, `prop2Counter_strictMonoOn_ghgCost`, `prop2Counter_disproves_proposition2`, `InventoryRates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one`, `InventoryRates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one`, `example2R1Rates`, `example2R1Rates_weakParetoSet_empty`, `example2R1Rates_paretoSet_empty` |
| Umbrella module | [`../arxiv-2509.19639.lean`](Papers/arxiv_2509_19639/) | Re-exports all 11 modules above |
