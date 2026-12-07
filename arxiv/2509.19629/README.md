# A Multiobjective Optimization Framework for Irrigation Water Allocation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah, and Micah Nehring**, *"A Multiobjective Optimization Framework for Irrigation Water Allocation"* (`arXiv:2509.19629v3`, manuscript source `MOPWA.tex` with revision header `Second Revision 12/02/2025`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`s and zero imported megatheorems).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah, and Micah Nehring, *"A Multiobjective Optimization
Framework for Irrigation Water Allocation"* (`arXiv:2509.19629v3`; staged source
`MOPWA.tex`, carrying header comment `% Second Revision 12/02/2025`,
corresponding to `arXiv:2509.19629v3` if numbered sequentially). Each item cites the exact compiled
location in `MOPWA.tex`, explains the discrepancy respectfully, references a compiling Lean 4
counterexample on a calibrated 10-crop, 12-month Muhuri Irrigation Project basin satisfying all
standing model assumptions, and points to the repaired formal statement.

---

### 1. Table 3 Surplus Release (`200 GL/month`) Solves Model 2 and Weak Efficiency, Not Strict Model 3 Pareto Efficiency

- **Source location**: `MOPWA.tex` (`arXiv:2509.19629v3`, `Second Revision 12/02/2025`),
  Section 6, Table 3 (`\label{table:ex1c}`, lines 489–505) and accompanying text
  (lines 507–510, 517):
  *"Optimal crop and environmental flow allocation for Model 3 \eqref{eqmathemodel3}"* with
  $X_c = 1000\text{ ha}$ for all 10 crops and $\mathrm{Env.Flow}_m = 200\text{ GL}$ for all 12
  months ($\mathrm{EFD}_m = 0$, profit $\$0.2742 \times 10^9$).
- **Note**: In the Muhuri Irrigation Project calibration (Case Study 6.1,
  lines 387–394), surface water conveyance costs $C_w = 26{,}000\text{ AUD/GL}$, groundwater
  pumping costs $C_p = 100{,}000\text{ AUD/GL}$ ($C_w < C_p$), and the monthly environmental flow
  target is $\mathrm{Tar.Env.Flow}_m = 100\text{ GL}$. By the affine water-balance identity for
  $f_1$ (`IrrigationBasin.netBenefit_eq_affine`), releasing an extra $100\text{ GL/month}$ above
  the $100\text{ GL/month}$ target across 12 months leaves $\mathrm{EFD} = f_2 = 0$ unchanged while
  increasing total groundwater pumping by $1{,}200\text{ GL}$ and strictly reducing net agricultural
  benefit $f_1$ by $(C_p - C_w) \times 1{,}200 = 74{,}000 \times 1{,}200 = 88{,}800{,}000\text{ AUD}$,
  while simultaneously relaxing the pumping constraint $\sum_m P_m \le T_{\mathrm{pump}}$ when
  lowering $\mathrm{Env.Flow}_m$ from $200$ to $100\text{ GL}$. Consequently, whenever Table 3 is
  feasible, the target-capped allocation $(X_c = 1000,\, \mathrm{Env.Flow}_m = 100)$ is also
  feasible (both with and without `\eqref{tarcon}` and under the box bounds $X_c \le 5000$,
  $\mathrm{Env.Flow}_m \le 300$), achieves the same zero deficit $f_2 = 0$, and yields strictly
  higher profit ($f_1 + 8.88 \times 10^7\text{ AUD}$). Thus Table 3 is an optimal boundary solution
  of **Model 2** (`\eqref{eqmathemodel2}`, minimizing $f_2$ alone, consistent with the bullet
  *"Minimum environmental shortage"* on line 517) and is **weakly** Pareto efficient for Model 3
  (because $f_2 = 0$ cannot be strictly decreased), but is **not** strictly Pareto efficient for
  Model 3 (`\eqref{eqmathemodel3}`).
- **Lean counterexamples**:
  - Universal across all calibrated MIP basins:
    `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.table3_not_efficient` and
    `Papers.arxiv_2509_19629.IsMuhuriCalibratedBasin.table3_not_boxEfficient`
    (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`).
  - Concrete 10-crop, 12-month benchmark basin matching all three reported scenario profits:
    `Papers.arxiv_2509_19629.muhuriBenchmark_table3_not_isModel3Efficient`
    (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`).
- **Amended statements**:
  - No strictly Pareto-efficient Model 3 solution exceeds $\max(\mathrm{Tar.Env.Flow}_m, 0)$ when
    $C_w < C_p$: `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_le_max_target_of_isModel3Efficient`
    and `Papers.arxiv_2509_19629.IrrigationBasin.envFlow_le_max_target_of_isBoxModel3Efficient`
    (`Papers/arxiv_2509_19629/TradeoffTheory.lean`).
  - Table 3 is both a global Model 2 minimizer and weakly Pareto efficient for Model 3, while
    Table 2 (`\label{table:ex1b}`, $E_m = 100\text{ GL}$) is the unique strictly Pareto-efficient
    zero-EFD endpoint on `muhuriBenchmarkBasin`:
    `Papers.arxiv_2509_19629.isBoxModel1TargetOpt_muhuriBenchmark_table2`
    (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`).

---

### 2. Sign and Utopia-Shift Omission in Printed Subproblems `(P_w^1)` and `(P_w^2)` (`\eqref{nchep1}`–`\eqref{nchep2}`)

- **Source location**: `MOPWA.tex` (`arXiv:2509.19629v3`, `Second Revision 12/02/2025`),
  Section 7, Equations `\eqref{nchep1}` and `\eqref{nchep2}` (lines 537–554), and
  Appendix Subsection 10.2, Algorithm 1 Step 2 (`\min f_1`, line 782).
- **Note**: Model 3 (`\eqref{eqmathemodel3}`, line 349) minimizes the bi-objective vector
  $(-f_1, f_2)$ because $f_1$ (`\eqref{revobj}`) is net agricultural benefit (to be maximized, order
  $10^8\text{–}10^9\text{ AUD}$) while $f_2$ (`\eqref{envobj}`) is environmental flow deficiency
  (to be minimized, $0\text{–}1200\text{ GL}$). However, Equations `\eqref{nchep1}`–`\eqref{nchep2}`
  write:
  - $(P_w^1)$: $\min w_1 f_1$ subject to $w_2 f_2 \le w_1 f_1$, which *minimizes* rather than
    maximizes net benefit;
  - $(P_w^2)$: $\min w_2 f_2$ subject to $w_1 f_1 \le w_2 f_2$, whose feasible region is empty for
    balanced weights (e.g. $w = (1/2, 1/2)$) whenever positive net benefit exceeds $1{,}200\text{ AUD}$.
  Moreover, merely substituting $-f_1$ without the Burachik–Kaya–Rizvi utopia reference shift $z^*$
  yields $w_2 f_2 \le w_1 (-f_1) < 0$ in $(P_w^1)$, leaving sector 0 empty for every $w \in W$
  whenever $f_1 > 0$ and $f_2 \ge 0$. Applying the cited Burachik–Kaya–Rizvi weighted-constraint
  formulation to $(-f_1, f_2)$ with a strict utopia bound $z^* = (-u_1, u_2)$ ($u_1 > \max f_1$,
  $u_2 < 0$) yields positive shifted objectives $w_1(u_1 - f_1)$ and $w_2(f_2 - u_2)$ and recovers
  the entire Pareto frontier reported in Figure 1(c).
- **Lean counterexamples**:
  - Structural infeasibility lemmas:
    `Papers.arxiv_2509_19629.IrrigationBasin.printedSubproblem2_sector_empty_of_lt` and
    `Papers.arxiv_2509_19629.IrrigationBasin.unshifted_neg_sector1_empty_of_pos`
    (`Papers/arxiv_2509_19629/Scalarization.lean`).
  - Concrete calibrated 10-crop, 12-month MIP witness:
    `Papers.arxiv_2509_19629.muhuriBenchmark_printed_subproblems_discrepancy`
    (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`), proving that on `muhuriBenchmarkBasin`
    ($f_1 \ge 267{,}540{,}000\text{ AUD} > 1{,}200\text{ GL}$ everywhere on `boxFeasibleSet 5000 300`),
    printed $(P_w^2)$ is empty at $w = (1/2, 1/2)$, printed $(P_w^1)$ selects the minimum-profit
    Pareto-dominated point `muhuriAntiIdealAlloc`, and unshifted $(-f_1, f_2)$ has empty sector 0
    for all $w \in W$.
- **Amended statements**:
  - Utopia-shifted weighted-constraint subproblems `IrrigationBasin.IsRepairedSubproblemOpt` with
    Weierstrass attainment (`IrrigationBasin.exists_isRepairedSubproblemOpt_of_isCompact`) and
    complete Pareto-frontier recovery
    (`IrrigationBasin.exists_weightSimplex_repairedSubproblemOpt_of_isEfficient` in
    `Papers/arxiv_2509_19629/Scalarization.lean`, instantiated across all $\delta \in [0, 1200]$ in
    `Papers.arxiv_2509_19629.muhuriParetoAlloc_exists_repairedOpt`).

---

### 3. Algorithm 1 Step 4(b) Weak-vs-Strict Efficiency on Tied Pairs and Dominated-Point Wording Slip

- **Source location**: `MOPWA.tex` (`arXiv:2509.19629v3`, `Second Revision 12/02/2025`),
  Section 7 (line 566: *"comparing their solutions, discarding any non-dominated points"*) and
  Appendix Subsection 10.2 (`\label{mopalg}`, Algorithm 1 Step 4(b)(i)–(ii) and Step 5,
  lines 789–799).
- **Note**:
  1. In Section 7 (line 566), *"discarding any non-dominated points"* is an editorial inversion of
     Algorithm 1 Step 4(b)(ii) (line 793: *"any dominated point is discarded by comparing these 2
     solutions"*); discarding non-dominated points eliminates Pareto-optimal solutions while
     keeping dominated ones.
  2. In Algorithm 1 Step 4(b)(i) (line 791), when the two subproblem solutions coincide
     ($\bar{x}_1 = \bar{x}_2$), $(P_w^k)$ guarantees **weak** Pareto efficiency rather than strict
     Pareto efficiency when an objective has a flat boundary segment (such as $f_2(E) = 0$ for
     $E_m \ge 100\text{ GL}$, which also accounts for the 11 non-Pareto points reported in Table 4, line 581). Applying a global Pareto filter across the grid output ensures
     pairwise non-domination in the strict product order.
- **Lean counterexample**:
  `Papers.arxiv_2509_19629.muhuriBenchmark_algOne_filtering_discrepancy`
  (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`), exhibiting an explicit weight
  $w = (1/136400001,\, 136400000/136400001) \in W$ on `muhuriBenchmarkBasin` where the surplus-flow
  allocation `muhuriWeakFilterAlloc` ($E_m = 150\text{ GL}$, $f_2 = 0$, $f_1 = 1.3636 \times 10^9$)
  simultaneously solves both $(P_w^0)$ and $(P_w^1)$ (so $(\bar{x}_1, \bar{x}_2) =
  (\text{pWeak}, \text{pWeak})$ triggers Step 4(b)(i) while failing `IsModel3EfficientOn`), whereas
  pairing $(P_w^0)$'s `pWeak` with $(P_w^1)$'s co-minimizer `muhuriTable2Alloc` ($E_m = 100\text{ GL}$,
  $f_2 = 0$, $f_1 = 1.4080 \times 10^9$) is properly filtered to `[muhuriTable2Alloc]` by discarding
  dominated points (`algOnePairCandidates`) rather than non-dominated points.
- **Amended statements**:
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel3WeaklyEfficientOn_of_pairFilter`,
  `Papers.arxiv_2509_19629.IrrigationBasin.isModel3WeaklyEfficientOn_of_mem_algOneGridCandidates`, and
  `Papers.arxiv_2509_19629.IrrigationBasin.not_lt_of_mem_algOneParetoFilter`
  (`Papers/arxiv_2509_19629/Scalarization.lean`).

## Source & Attribution

- **Title**: *A Multiobjective Optimization Framework for Irrigation Water Allocation*
- **Authors**: Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah, and Micah Nehring
- **Copyright**: Copyright © 2026 Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah, and Micah Nehring (retained under the source license; no separate copyright line is printed in `MOPWA.tex`, while `SOURCE_LICENSE.txt` records publication year 2026)
- **Source**: https://arxiv.org/abs/2509.19629 (`arXiv:2509.19629v3`; staged manuscript `MOPWA.tex` carries revision comment `% Second Revision 12/02/2025`, corresponding to `arXiv:2509.19629v3` if numbered sequentially from initial submission; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2509_19629/` (together with `Papers/arxiv_2509_19629.lean`, and `README.md`) constitute an AI-generated mathematical formalization adapted from the arXiv preprint `arXiv:2509.19629v3`, translating its optimization models, scalarization formulations, and Muhuri Irrigation Project case-study analyses into machine-checked Lean 4 definitions, theorems, and proofs. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical models, analytical trade-off properties, scalarization subproblems, algorithmic Pareto filtering guarantees, and case-study boundary relationships presented in `MOPWA.tex`:

1. **Reference-Shifted Weighted-Constraint Scalarization (`PaperLib.Optimization.Multiobjective.ShiftedWeightedConstraint`)**:
   Develops the general finite-criterion Burachik–Kaya–Rizvi reference-shifted weighted-constraint scalarization (`P_w^k`) over arbitrary topological decision spaces: cone-sector feasible sets `weightedConstraintSector`, shifted scalar objectives `shiftedWeightedObj`, `IsShiftedWeightedConstraintOpt`, finite sector covering, closedness/compactness permanence and Weierstrass attainment, exact equivalence with weighted Chebyshev minimization, bi-objective (`Fin 2`) and general cross-sector Pareto filtering, and non-convex Pareto completeness via normalized reciprocal weights.
2. **Irrigation Water-Balance Models & LP Strong Duality (`Papers/arxiv_2509_19629/Model.lean`)**:
   Formalizes the crop-and-month basin structure `IrrigationBasin C M`, surface water allocation $\mathrm{Allocation}_m = \mathrm{Inflow}_m - \mathrm{Env.Flow}_m$, net crop water demand, groundwater pumping $P_m$, net agricultural benefit $f_1$ with its exact affine representation in `(X, E)`, environmental flow deficiency $f_2$ with convexity, continuity, nonnegativity, and theoretical annual maximum $\sum_m \max(\mathrm{Tar.Env.Flow}_m, 0)$, polyhedral feasible sets (`rawFeasibleSet`, `feasibleSet`, `targetConstrainedSet` for `\eqref{tarcon}`, and `boxFeasibleSet`) with convexity and compactness proofs, Models 1–3 (`\label{eqmathemodel1}`–`\label{eqmathemodel3}`), and an exact inequality-form linear-programming equivalence and strong duality theorem for Model 1.
3. **Boundary Optima & Parametric Trade-Off Frontier (`Papers/arxiv_2509_19629/TradeoffTheory.lean`)**:
   Proves that whenever groundwater pumping is strictly costlier than surface conveyance ($C_w < C_p$):
   - Every Model 1 optimum allocates zero environmental flow ($\mathrm{Env.Flow}_m = 0$) and attains the theoretical maximum EFD;
   - Every target-constrained Model 1 optimum meets $\mathrm{Env.Flow}_m = \mathrm{Tar.Env.Flow}_m$ with equality when targets are nonnegative, with exact profit drop $(C_p - C_w)\sum_m \mathrm{Tar.Env.Flow}_m$ whenever the target-shifted crop plan remains pumping-feasible;
   - Model 2 global minima coincide with `targetConstrainedSet` (`EFD = 0`) whenever nonempty;
   - No Model 3 Pareto-efficient allocation releases excess water above $\max(\mathrm{Tar.Env.Flow}_m, 0)$, both boundary single-objective optima lie on the Model 3 Pareto frontier, profit strictly increases with EFD along the Pareto frontier ($f_1(p_1) < f_1(p_2) \iff f_2(p_1) < f_2(p_2)$), and the parametric EFD-budget trade-off curve `tradeoffProfit S δ` is attained, monotone, and globally concave (`ConcaveOn ℝ`).
4. **Weighted-Constraint Subproblems & Algorithm 1 (`Papers/arxiv_2509_19629/Scalarization.lean`)**:
   Formalizes both the literal printed subproblems `\eqref{nchep1}`–`\eqref{nchep2}` and the utopia-shifted Burachik–Kaya–Rizvi subproblems `(P_w^0)` and `(P_w^1)` for `biObjective = (-f₁, f₂)`, establishing Weierstrass attainment, global weak Pareto efficiency of Algorithm 1 Step 4(b) grid survivors, global non-domination after `algOneParetoFilter`, and complete recovery of every Model 3 Pareto-efficient solution across the feasible EFD spectrum.
5. **Muhuri Irrigation Project Case Studies (`Papers/arxiv_2509_19629/MuhuriCaseStudy.lean`)**:
   Formalizes the 10-crop (`Fin 10`), 12-month (`Fin 12`) Muhuri Irrigation Project calibration (`IsMuhuriCalibratedBasin`: `23,076` ha total area, `50` GL pumping cap, `1,000` ha minimum crop area, `100,000` AUD/GL pumping cost, `26,000` AUD/GL surface cost, `100` GL/month target flow) and Tables 1–3 (`\label{table:ex1a}`–`\label{table:ex1c}`), proving universal profit-gap and optimality-transfer laws across all calibrated basins alongside a concrete 10-crop, 12-month realization `muhuriBenchmarkBasin` that matches all three reported profits (`1.4968 × 10^9`, `1.4080 × 10^9`, and `0.2742 × 10^9` AUD) and exhibits an analytical Pareto frontier `muhuriParetoAlloc δ` spanning the entire `[0, 1200]` GL EFD range.

### Scope Boundaries

- **Cited exogenous input tables**: `MOPWA.tex` adopts crop prices $P_c$, variable costs $\mathrm{Vcost}_c$, crop coefficients $K_{cm}$, evapotranspiration $ET_m$, rainfall $R_m$, and monthly inflows $\mathrm{Inflow}_m$ by reference to Ullah and Nehring (2021) without printing those parameter tables in the manuscript. We therefore prove all structural MIP results universally over every basin satisfying `IsMuhuriCalibratedBasin`, and construct an explicit hydrologically calibrated `10 × 12` basin `muhuriBenchmarkBasin` on which Tables 1–3 are feasible, Tables 1–2 are strictly uniquely optimal, and all three reported objective values hold exactly.
- **Empirical MATLAB solver benchmarks**: Sections 6–7 and Table 4 report empirical wall-clock times (`~10–17` s) and finite-population counts from MATLAB's `fmincon`, `gamultiobj`, and `paretosearch` heuristics (and Figures 1(a)–(c)). Those hardware-dependent heuristic runtime benchmarks are not mathematical theorems; instead, we formalize the exact mathematical optimality, LP duality, Pareto frontier coverage, and Algorithm 1 filtering properties that underpin the deterministic single-objective and `(P_w^k)` scalarization methods.
- **Statement discrepancies**: Three mathematical discrepancies in `MOPWA.tex` (Table 3's surplus `200` GL/month release in Model 3, unshifted `+f₁` in `\eqref{nchep1}`–`\eqref{nchep2}`, and Algorithm 1 Step 4(b) weak-vs-strict filtering and line 566 wording) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Manuscript Section (`MOPWA.tex`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Sections 1–4 | `Papers/arxiv_2509_19629/MuhuriCaseStudy.lean` | `1,200` GL theoretical maximum annual EFD (`IsMuhuriCalibratedBasin.theoreticalMaxEFD_eq`) and `< 3%` coverage bound (`35 / 1200 < 3 / 100`, `ullahNehring_efd_ratio_lt`) |
| Section 5 (`\label{Moo}`, `\label{eqmathemodel1}`–`\label{eqmathemodel3}`) | `Papers/arxiv_2509_19629/Model.lean` | `IrrigationBasin`, water balance, `netBenefit` (`f₁`), `envFlowDeficit` (`f₂`), polyhedral feasible sets, Models 1–3, LP strong duality (`exists_isModel1Opt_and_dual_of_nonempty`) |
| Sections 5–6 | `Papers/arxiv_2509_19629/TradeoffTheory.lean` | Boundary flow laws (`E = 0`, `E = Tar.Env.Flow`), exact profit gap, Model 2 = zero-EFD characterization, Pareto frontier monotonicity, concavity of `tradeoffProfit` |
| Section 6 (`\label{ex1}`, Tables 1–3 `\label{table:ex1a}`–`\label{table:ex1c}`) | `Papers/arxiv_2509_19629/MuhuriCaseStudy.lean` | `IsMuhuriCalibratedBasin`, `muhuriTable1Alloc`–`muhuriTable3Alloc`, universal `88.8M` AUD profit drop, `muhuriBenchmarkBasin` unique optima, Table 3 Model 2 vs Model 3 analysis |
| Section 7 & Appendix | `PaperLib/Optimization/Multiobjective/ShiftedWeightedConstraint.lean`, `Papers/arxiv_2509_19629/Scalarization.lean`, `Papers/arxiv_2509_19629/MuhuriCaseStudy.lean` | General `(P_w^k)` sector theory, utopia-shifted subproblems, Algorithm 1 pairwise/global filtering, `[0, 1200]` GL full Pareto frontier `muhuriParetoAlloc` and `(P_w^k)` completeness |

## Verification

Build and audit from the repository root:

```bash
lake build --no-ansi -q PaperLib.Optimization.Multiobjective.ShiftedWeightedConstraint 'Papers.arxiv_2509_19629'
lake exe runLinter --no-build PaperLib.Optimization.Multiobjective.ShiftedWeightedConstraint 'Papers.arxiv_2509_19629'
lake exe axioms --module 'Papers.arxiv_2509_19629'
```
