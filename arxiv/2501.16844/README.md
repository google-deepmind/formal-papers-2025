# Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the analytical opportunity-cost bidding
framework and DC Optimal Power Flow (DC OPF) market-clearing theory from:

> Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
> *"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach"*,
> `arXiv:2501.16844` (2025), https://arxiv.org/abs/2501.16844.

## Formalization Notes

Source formalized: Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
*"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach"*,
`arXiv:2501.16844` (2025), https://arxiv.org/abs/2501.16844.

All core results of the paper — the continuous and piecewise-linear opportunity-cost derivations,
convexity of the approximated opportunity-cost curve, exactness of the linear epigraph constraints
in the DC Optimal Power Flow (DC OPF) market-clearing model, Locational Marginal Price (LMP)
optimality, and nonnegative operational profit of market-bidding Renewable Electrolyzer Plants
(REPs) — hold in full generality. Two minor boundary-convention / index-notation points in the
piecewise-linear presentation are noted below for clarity.

### 1. Closed-Interval Indicator Sum at Interior Breakpoints (`2_Methodology.tex`, Eq. (8))

- **Source location**: `2_Methodology.tex`, Section III.C, Eq. (8)
  (line 180; repeated in `5_appendix.tex`, line 11), in `arXiv:2501.16844`:
  $$h(p^{\mathrm{h}}) = \sum_{i \in \mathcal{I}} (A_i p^{\mathrm{h}} + B_i)\,\mathbf{1}_{(p^{\mathrm{h}} \in [\underline{P}_i, \overline{P}_i])},$$
  where Appendix A (`5_appendix.tex`, line 14) specifies contiguous closed intervals sharing
  interior knots $\underline{P}_i < \overline{P}_i = \underline{P}_{i+1} < \dots < \overline{P}_I$.
- **Note**: At any interior knot $x = \overline{P}_i = \underline{P}_{i+1}$ where
  $A_i x + B_i = A_{i+1} x + B_{i+1} \neq 0$, both closed intervals $[\underline{P}_i, \overline{P}_i]$
  and $[\underline{P}_{i+1}, \overline{P}_{i+1}]$ contain $x$, so the literal sum of closed-interval
  indicator functions evaluates to $2(A_i x + B_i)$ rather than $A_i x + B_i$ (and similarly in
  Eqs. (9)–(10)).
- **Lean witness**: `Papers.arxiv_2501_16844.closedIntervalIndicatorSum_double_counts_knot` in
  `Papers/arxiv_2501_16844/PiecewiseLinear.lean` exhibits a continuous 2-piece concave curve $C$
  with knots $0 < 1 < 2$, slopes $A_0 = 2 > A_1 = 1 \ge 0$, and intercepts $B_0 = 0, B_1 = 1$
  satisfying all standing assumptions of Section III.C ($C.\mathrm{eval}(1) = 2$), for which the
  literal closed-interval indicator sum at $x = 1$ evaluates to $4$.
- **Resolution in Lean**: `Papers.arxiv_2501_16844.ConcavePwlCurve.eval` defines the concave
  piecewise-linear curve canonically as the pointwise minimum $\min_{i} (A_i x + B_i)$ (matching
  Appendix A's piecewise case definition in Eq. (A1) without indicator summation), and
  `Papers.arxiv_2501_16844.ConcavePwlCurve.eval_eq_piece_of_mem` proves that it agrees with
  $A_i x + B_i$ on the entire closed interval $[\underline{P}_i, \overline{P}_i]$ including both
  endpoints. Likewise, `Papers.arxiv_2501_16844.ConcavePwlCurve.marginalOpportunityCost_eq_oppSlope_of_mem_Ioo`
  states the piecewise-constant derivative $\lambda^{\mathrm{h}} A_i$ on the open segment interiors
  $(P^{\mathrm{RES}} - \overline{P}_i, P^{\mathrm{RES}} - \underline{P}_i)$ where a kinked
  piecewise-linear function is differentiable.

### 2. Minor Index Typographical Notes in Appendix A (`5_appendix.tex`)

- **Source location**: `5_appendix.tex`, lines 15, 55, and 87 in `arXiv:2501.16844`.
- **Observation**: Line 15 writes $\underline{P}_0 = 0$ while indexing pieces by
  $\mathcal{I} = \{1, 2, \dots, I\}$ (so the leftmost knot is $\underline{P}_1 = 0$); line 55
  writes $A_j(P^{\mathrm{RES}} - x) + B_j$ as an intermediate step before immediately using the
  intended active index $i$ of $P^{\mathrm{RES}} - x$ on line 69; and line 87 writes
  $\mathcal{I} = \{0, 1, \dots, I + 1\}$ whereas line 29 defines the expanded piece set as
  $\mathcal{I} = \{1, \dots, I, I + 1\}$. None of these affect the derived closed-form formulas
  $\alpha_i = \lambda^{\mathrm{h}} A_i$ and
  $\beta_i = \lambda^{\mathrm{h}}((A_j - A_i) P^{\mathrm{RES}} + (B_j - B_i))$, which are verified
  algebraically in `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_eq_opportunityCost` and
  `Papers.arxiv_2501_16844.ConcavePwlCurve.oppEnvelope_eq_piece_of_mem` (using 0-based `Fin n` for the
  $I$ electrolyzer segments and `Fin (n + 1)` for the $I + 1$ extended revenue/cost segments).

## Source & Attribution

- **Title**: Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach
- **Authors**: Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald
  (Technical University of Denmark; University of Wisconsin–Madison)
- **Copyright**: Copyright © 2025 Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and
  Line Roald, retained under the source license (with IEEE submission notice in
  `arxiv_statement.tex`: *"This work has been submitted to the IEEE for possible publication.
  Copyright may be transferred without notice, after which this version may no longer be
  accessible."*)
- **Source**: https://arxiv.org/abs/2501.16844 (`arXiv:2501.16844v3`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/, full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided on an "as-is" and "as-available"
  basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2501_16844/`,
  `Papers/arxiv_2501_16844.lean`, and `README.md` constitute an AI-generated formal
  mathematical adaptation and translation of the analytical definitions, derivations, and
  optimization formulations in `arXiv:2501.16844` into Lean 4. No endorsement by, or affiliation
  with, the original authors or their institutions is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2501_16844` compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or megatheorems.

- **Formalized in full (Sections III.B–D, Appendix A, and structural results of Section IV.C–F)**:
  1. Continuous hydrogen revenue curve with capacity saturation (`hydrogenRevenue`), internal
     plant power balance (`IsPowerBalanced`, `electrolyzerDispatch`), day-ahead export/import bid
     domain (`bidLowerBound`, `bidDomain`), opportunity-cost curve (`opportunityCost`),
     shifted-reflection convexity (`convexOn_opportunityCost`, `convexOn_opportunityCost_bidDomain`),
     chain-rule marginal opportunity cost (`marginalOpportunityCost`, `hasDerivAt_opportunityCost`),
     and operational-profit baseline and nonnegativity guarantees (`operationalProfit`,
     `operationalProfit_eq_base_add_surplus`, `operationalProfit_nonneg_of_optimal`).
  2. Breakpoint-continuous concave piecewise-linear hydrogen production curves (`ConcavePwlCurve`),
     the `(I + 1)`-piece extended revenue curve (`extSlope`, `extIntercept`, `extEval`) with zero
     excess-power slope (`A_{I+1} = 0`, `B_{I+1} = A_I \overline{P}_I + B_I`), closed-form
     opportunity-cost slopes `\alpha_i = \lambda^{\mathrm{h}} A_i` and intercepts
     `\beta_i = \lambda^{\mathrm{h}}((A_j - A_i) P^{\mathrm{RES}} + (B_j - B_i))` (`oppSlope`,
     `oppIntercept`), exactness of the convex max-envelope (`oppEnvelope_eq_opportunityCost`,
     `oppEnvelope_eq_piece_of_mem`), interior piecewise-constant derivatives
     (`marginalOpportunityCost_eq_oppSlope_of_mem_Ioo`), and the three renewable availability
     regimes (`P^{\mathrm{RES}} = \bar{P}^{\mathrm{h}}`, `P^{\mathrm{RES}} > \bar{P}^{\mathrm{h}}`,
     `P^{\mathrm{RES}} < \bar{P}^{\mathrm{h}}`).
  3. Standard DC Optimal Power Flow market clearing (`DcOpfNetwork`, `DcOpfSchedule`,
     `DcOpfNetwork.IsFeasible`, `DcOpfNetwork.IsOptimal`), system-wide power conservation
     (`sum_gen_eq_sum_demand`), exact epigraph binding at optimality (`isOptimal_cost_eq_epigraph`),
     embedding of a market-bidding REP bus (`DcOpfNetwork.IsRepBus`,
     `isOptimal_rep_cost_eq_opportunityCost`), DC OPF linear programming duality and Locational
     Marginal Prices (`DcOpfDual`, `weak_duality`, `isOptimal_of_isKKT`,
     `exists_isKKT_of_isOptimal`), individual generator and REP profit maximization and
     nonnegative operational profit at cleared LMPs (`rep_profit_max_of_isKKT`,
     `rep_operationalProfit_nonneg_of_isKKT`), system generation cost excluding the REP
     (`systemGenerationCost`), nodal / zonal / copper-plate transmission relaxation monotonicity
     (`isFeasible_of_relaxedLimits`, `optCost_le_of_relaxedLimits`,
     `copperPlate_feasible_of_nodal`), and a concrete 3-bus market-bidding REP witness
     (`threeBusRepWitness`).
- **Outside formalization scope (empirical numerical case study in Section IV)**:
  The 8,760-hour numerical simulations on the IEEE RTS-GMLC dataset solved via `PowerModels.jl`
  and reported in Figures 4–7 and Tables I–III of Section IV are empirical benchmark computations
  rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III.B & IV.E.2 (`2_Methodology.tex`, `3_Results.tex`) | `Papers/arxiv_2501_16844/OpportunityCost.lean` | `hydrogenRevenue`, `IsPowerBalanced`, `electrolyzerDispatch`, `bidDomain`, `opportunityCost`, `convexOn_opportunityCost_bidDomain`, `marginalOpportunityCost`, `hasDerivAt_opportunityCost`, `operationalProfit_nonneg_of_optimal` |
| Section III.C & Appendix A (`2_Methodology.tex`, `5_appendix.tex`) | `Papers/arxiv_2501_16844/PiecewiseLinear.lean` | `ConcavePwlCurve`, `ConcavePwlCurve.eval_eq_piece_of_mem`, `ConcavePwlCurve.mul_extEval_eq_hydrogenRevenue`, `ConcavePwlCurve.oppSlope`, `ConcavePwlCurve.oppIntercept`, `ConcavePwlCurve.oppEnvelope_eq_opportunityCost`, `ConcavePwlCurve.oppEnvelope_eq_piece_of_mem`, `ConcavePwlCurve.convexOn_oppEnvelope`, `closedIntervalIndicatorSum_double_counts_knot` |
| Section III.D & IV.D–E (`2_Methodology.tex`, `3_Results.tex`) | `Papers/arxiv_2501_16844/DcOpf.lean` | `DcOpfNetwork`, `DcOpfSchedule`, `DcOpfDual`, `DcOpfNetwork.isOptimal_cost_eq_epigraph`, `DcOpfNetwork.weak_duality`, `DcOpfNetwork.exists_isKKT_of_isOptimal`, `DcOpfNetwork.rep_profit_max_of_isKKT`, `DcOpfNetwork.rep_operationalProfit_nonneg_of_isKKT` |
| Section IV.B–F (`3_Results.tex`) | `Papers/arxiv_2501_16844/NetworkModels.lean` | `adjustedNetDemand_mem_Icc`, `DcOpfNetwork.optCost_le_of_relaxedLimits`, `DcOpfNetwork.copperPlate_feasible_of_nodal`, `DcOpfNetwork.optCopperPlate_le_nodal`, `DcOpfNetwork.fixedDispatchNetwork`, `DcOpfNetwork.marketBidding_le_fixedDispatchNetwork`, `DcOpfNetwork.fixedLoadNetwork`, `DcOpfNetwork.powerBalance_fixedLoadNetwork_iff`, `DcOpfNetwork.rep_profit_ge_fixedConsumption_of_isKKT`, `threeBusRepWitness` |
| Umbrella export | `Papers/arxiv_2501_16844.lean` | Re-exports all four modules above |
