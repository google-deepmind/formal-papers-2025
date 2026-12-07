# Bilevel Transmission Expansion Planning with Joint Chance-Constrained Dispatch

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuxin Xia, Yihong Zhou, Iacopo Savelli, and Thomas Morstyn,
*Bilevel Transmission Expansion Planning with Joint Chance-Constrained Dispatch*
(`arXiv:2505.11273`, staged source `manuscript.tex`).

## Scope

- Every compiled mathematical definition, lemma, proposition, theorem, corollary, KKT optimality
  system, merchandising surplus identity, and Big-M linearization in `manuscript.tex` (Sections 2–3
  and Appendices A–G) is formalized in `namespace Papers.arxiv_2505_11273` under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 4–5 and Appendices H–J contain numerical Gurobi case studies on a modified Garver
  6-node transmission network (empirical plots, solver timings, and out-of-sample reliability
  tables) and prose conclusions, which carry no formal theorem obligations.
- Two minor sign/quantifier discrepancies in the compiled LaTeX source (eq. `eq:JCC:bilevel`,
  `manuscript.tex:465`, and the Big-M complementarity inequality at `manuscript.tex:1196`) are
  formally disproved on concrete witnesses, paired with adjusted formulations, and documented in
  `## Formalization Notes`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2505_11273.lean` | Public umbrella exporting all five submodules. |
| `Papers/arxiv_2505_11273/WDRJCCDefs.lean` | Core RHS-WDRJCC definitions on an arbitrary real normed space `E` and `EuclideanSpace ℝ (Fin L)`: `safetySet`, `openSafetySet`, `unsafeDist`, `margin`, `rankIdx`, `quantile`, `quantileMargin`, `approxDist`, `reducedIndexSet`, `wdrjccFeasibleSet`, `exactFeasibleSet`, `exactStrenFeasibleSet`, `exactMilpFeasibleSet`, `slaFeasibleSet`, `laFeasibleSet`, `sflaFeasibleSet`, `wcvarFeasibleSet`, and `optimalWcvarWeight`. |
| `Papers/arxiv_2505_11273/ExactWDRJCC.lean` | Analytical distance formula (`eq:dist_anal`), 1-Wasserstein exactness (`constr:wdrjcc` ↔ `eq:exact1`) for both open and closed polyhedral safety sets, Lemma 1 (`lemma:1`), Theorem 1 (`prop:1`), Big-M MILP reformulation equivalence (`eq:exact_MILP`), `\sup`/`\inf` discrepancy disproof and repair (`eq:JCC:bilevel`), and a nontrivial 2D non-vacuity witness. |
| `Papers/arxiv_2505_11273/SLAProperties.lean` | Lemma 2 (`lemma:2`), Theorem 2 (`theorem:1`), Proposition 1 (`prop:2`), Corollaries 1–4 (`cor:1`, `cor:2`, `cor:wcvar`, `cor:5`), constraint-count comparison from Corollary 1, flowchart inclusions (`fig:flowchart`), and strict separation witnesses (`SLA ⊊ Exact` and `SLA ⊊ SFLA` for `κ ≠ 1`). |
| `Papers/arxiv_2505_11273/BilevelTEPDefs.lean` | Multi-period bilevel transmission expansion planning model (`TransmissionNetwork`, `UpperLevelDecision`, `MarketDispatch`, `SLAAuxiliary`, `WCVaRAuxiliary`, `MarketDuals`, `SLADuals`, `WCVaRDuals`), upper- and lower-level objectives and feasible sets, nodal congestion duals, locational marginal prices, and KKT systems (`IsKKTSLA`, `IsKKTLA`, `IsKKTWCVaR`). |
| `Papers/arxiv_2505_11273/BilevelReformulation.lean` | Pre-computed configuration quantile specialization (Section 3.4, Appendix F.1), KKT sufficiency (global lower-level LP optimality for SLA, LA, and W-CVaR), merchandising surplus identities (`eq:ms1`–`eq:ms3`), volumetric-tariff offset Proposition (`manuscript.tex:1242`, Appendix F.3), identical single-level merchandising surplus formulas across SLA, LA, and W-CVaR (Appendices G.1–G.2), revenue adequacy equivalence (`eq:upperl` ↔ `eq:MIQCPSLAg`), Big-M complementarity disproof and repair (`manuscript.tex:1196`, Appendix F.3), exact Big-M bilinear product linearizations (`linearization:o`–`linearization:tau`, `eq:SLAterm`, `eq:SLAXiterm`, `eq:LAterm_updated`, `eq:WCVARterm`) via `Optimization.IsGloverProd`, and a joint bilevel TEP non-vacuity witness. |

## Statement Correspondence

| Paper Item | Location (`manuscript.tex`) | Lean Declaration (`Papers.arxiv_2505_11273.*`) |
|---|---|---|
| Analytical distance (`eq:dist_anal`) | lines 550–556 | `unsafeDist_eq_inf'_max`, `unsafeDist_eq_max_inf'` |
| 1-Wasserstein DRJCC exactness (`constr:wdrjcc` ↔ `eq:exact1`) | lines 522, 559–573 | `wdrjccFeasibleSet_eq_exactFeasibleSet`, `openWdrjcc_eq_exactFeasibleSet` |
| Theorem 1 (`prop:1`, strengthened exact formulation) | lines 588–604, 913–951 | `theorem1_exactFeasibleSet_eq_exactStrenFeasibleSet` |
| Lemma 1 (`lemma:1`, exact order-statistic witness) | lines 830–833 | `lemma1_exact_orderStatistic` |
| Exact Big-M MILP reformulation (`eq:exact_MILP`) | lines 836–848 | `exactMilpFeasibleSet_subset_exactFeasibleSet`, `exactFeasibleSet_eq_exactMilpFeasibleSet` |
| Lemma 2 (`lemma:2`, LA order-statistic witness) | lines 887–889 | `lemma2_la_orderStatistic` |
| Theorem 2 (`theorem:1`, SLA inner approximation) | lines 1001–1009 | `theorem2_slaFeasibleSet_subset_exactFeasibleSet` |
| Proposition 1 (`prop:2`, `X_LA(κ) = X_SLA(κ)`) | lines 1011–1041 | `prop1_laFeasibleSet_eq_slaFeasibleSet` |
| Corollary 1 (`cor:1`, `X_LA(κ) = X_SLA(κ) ⊆ X_SFLA(κ)`) | lines 1045–1053 | `cor1_la_eq_sla_subset_sfla`, `sla_extra_constraints_count_ge` |
| Corollary 2 (`cor:2`, `κ = 1` equivalence) | lines 1056–1064 | `cor2_la_eq_sla_eq_sfla_of_kappa_one` |
| Corollary 3 (`cor:wcvar`, SLA = W-CVaR at `w^*`) | lines 1068–1076 | `cor3_slaFeasibleSet_one_eq_wcvarFeasibleSet` |
| Corollary 4 (`cor:5`, SLA exactness conditions) | lines 1080–1088 | `cor4_slaFeasibleSet_one_eq_exact`, `cor4_slaFeasibleSet_one_eq_exact_of_all_safe`, `cor4_slaFeasibleSet_one_eq_exact_of_eps_le_inv` |
| Bilevel SLA specialization & configuration quantiles | lines 635–639, 1097–1125 | `configQuantile_eq_windErrorFlow_quantile`, `isLowerLevelSLAFeasible_iff_flowMargins` |
| KKT optimality of lower-level SLA / LA / W-CVaR LPs | lines 1126–1185, 1375–1510 | `isKKTSLA_optimal`, `isKKTLA_optimal`, `isKKTWCVaR_optimal` |
| Merchandising surplus identities (`eq:ms1`–`eq:ms3`) | lines 1199–1238 | `lmp_mul_dem_eq`, `lmp_mul_gen_eq`, `lmp_mul_pwSch_eq` |
| Proposition (merchandising surplus & `VC` offset) | lines 1242–1244, 1405, 1495 | `merchandisingSurplus_add_volumetricRevenue_eq_gross`, `merchandisingSurplus_le_gross_of_nonneg`, `merchandisingSurplus_sla_eq`, `merchandisingSurplus_la_eq`, `merchandisingSurplus_wcvar_eq` |
| Single-level revenue adequacy (`eq:upperl` ↔ `eq:MIQCPSLAg`) | lines 364–366, 1343–1349 | `revenueAdequacy_iff_singleLevel` |
| Exact Big-M bilinear linearizations (`linearization:o`–`linearization:tau`, `eq:SLAterm`, `eq:SLAXiterm`, `eq:LAterm_updated`, `eq:WCVARterm`) | lines 1246–1310, 1407–1410, 1497–1503 | `congestionDualSLA_eq_linearized`, `congestionDualLA_eq_linearized`, `congestionDualWCVaR_eq_linearized`, `netFlow_eq_linearized`, `busVolumetricTariff_eq_linearized`, `volumetricRevenueR_eq_linearized`, `volumetricRevenueP_eq_linearized` (via `Optimization.IsGloverProd`) |

## Formalization Notes

Source: Yuxin Xia, Yihong Zhou, Iacopo Savelli, and Thomas Morstyn,
*Bilevel Transmission Expansion Planning with Joint Chance-Constrained Dispatch*
(`arXiv:2505.11273`, `manuscript.tex`).

The following two minor typographical discrepancies in the compiled source text are repairable
without affecting any downstream theorem or proof in the paper:

### 1. Supremum vs. Infimum in the Bilevel Joint Chance Constraint (`eq:JCC:bilevel`)

- **Location**: `manuscript.tex:465–468` (`eq:JCC:bilevel`, `arXiv:2505.11273`).
- **Source text**: Equation `eq:JCC:bilevel` writes
  $\sup_{\mathbb{P} \in \mathcal{F}_N^e(\theta)} \mathbb{P}\{\text{\eqref{eq:ll:jcc1}, \eqref{eq:ll:jcc2}}, \forall l \in \mathcal{L}\} \ge 1 - \epsilon$
  (where `eq:ll:jcc1` and `eq:ll:jcc2` are the upper and lower line flow thermal limits).
- **Note**: Requiring the *supremum* of the joint safety probability over the Wasserstein
  ball to be at least $1 - \epsilon$ is strictly weaker than the distributionally robust joint
  chance constraint in eq. `constr:wdrjcc` (`manuscript.tex:522`),
  $\sup_{\mathbb{P} \in \mathcal{F}_N(\theta)} \mathbb{P}[\xi \notin \mathcal{S}(x)] \le \epsilon$,
  which requires the *infimum* of the safety probability over $\mathcal{F}_N(\theta)$ to be at
  least $1 - \epsilon$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2505_11273.erratum_sup_jcc_not_equiv_wdrjcc`
    (`Papers/arxiv_2505_11273/ExactWDRJCC.lean`) exhibits a concrete 1D instance ($N = 2$,
    $P = 1$, $\epsilon = 1/4$, $\theta = 1$, $\xi_1 = \xi_2 = 0$, $\mathcal{S}(0) = [1/2, \infty)$)
    where $\delta_{1/2} \in \mathcal{F}_N(\theta)$ has safety probability $1 \ge 1 - \epsilon$,
    yet $x = 0$ violates the WDRJCC because the empirical measure $\delta_0 \in \mathcal{F}_N(\theta)$
    has violation probability $1 > \epsilon$.
  - Repair: `Papers.arxiv_2505_11273.inf_safety_iff_mem_wdrjccFeasibleSet` proves that replacing
    $\sup$ by $\inf$ (i.e., requiring $1 - \epsilon \le \mathbb{P}(\mathcal{S}(x))$ for all
    $\mathbb{P} \in \mathcal{F}_N(\theta)$) is equivalent to eq. `constr:wdrjcc`.

### 2. Reversed Inequality Sign in the Big-M Complementarity Linearization

- **Location**: `manuscript.tex:1196` (Appendix F.3, `arXiv:2505.11273`).
- **Source text**: For linearizing $0 \le a \perp b \ge 0$ with binary variable $u \in \{0, 1\}$ and
  large $M > 0$, the text writes "$a \ge 0$, $b \ge 0$, $a \le M * u$ and $b \ge M * (1 - u)$".
- **Note**: With $b \ge M(1 - u)$ instead of $b \le M(1 - u)$, setting $u = 1$ allows
  strictly positive $a > 0$ and $b > 0$ simultaneously (violating $a b = 0$), and setting $u = 0$
  forces $b \ge M$ rather than bounding $b$ above.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2505_11273.erratum_complementarity_bigM_sign_disproof`
    (`Papers/arxiv_2505_11273/BilevelReformulation.lean`) proves that $(a, b, u, M) = (1, 1, 1, 2)$
    satisfies the literal inequalities while $a b = 1 \ne 0$.
  - Repair: `Papers.arxiv_2505_11273.complementarity_bigM_repair_iff` proves via
    `Optimization.exists_isBinary_satisfiesComplBigM_iff` that replacing $b \ge M(1 - u)$ with
    $b \le M(1 - u)$ is exact for $0 \le a, b \le M$.

## Source & Attribution

- **Title**: *Bilevel Transmission Expansion Planning with Joint Chance-Constrained Dispatch*
- **Author(s)**: Yuxin Xia, Yihong Zhou, Iacopo Savelli, Thomas Morstyn
- **Copyright**: Copyright © 2025 Yuxin Xia, Yihong Zhou, Iacopo Savelli, Thomas Morstyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11273 (`arXiv:2505.11273v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
