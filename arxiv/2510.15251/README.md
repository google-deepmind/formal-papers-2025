# Iterative Problem-Driven Scenario Reduction Framework for Stochastic Optimization with Conditional Value-at-Risk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Iterative Problem-Driven Scenario Reduction Framework for Stochastic Optimization with Conditional Value-at-Risk* (`arXiv:2510.15251`).

## Formalization Notes

All notes below refer to the compiled source `pscc2026.tex` (`arXiv:2510.15251`, lines 336–1469; compiled under `IEEEtran4PSCC.cls`, which keeps equation and table counters continuous through the appendix). For each item, both the literal printed expression and the amended formulation are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Iterative Objective `Eq. (4)` (`\eqref{eq:Iter_obj}`)

- **Source location**: Section II.D.2, `pscc2026.tex`, lines 649–673 (`\eqref{eq:Iter_obj}`).
- **Note**:
  1. In the intermediate expression (lines 649–663), both cluster sums already carry an outer factor $\gamma_i$, yet a second factor of $\gamma_i$ is printed inside each $\frac{1}{1-\alpha}$ tail sum:
     $$\sum_{k=1}^{K}\sum_{i \in C_k} \gamma_i \Bigl(f(z^\ast_{\bm{\zeta}^\kappa}, \zeta_k) + \lambda\bigl(v_{\bm{\zeta}}^{\alpha,\kappa} + \tfrac{1}{1-\alpha}\gamma_i [f(z^\ast_{\bm{\zeta}^\kappa}, \zeta_k) - v_{\bm{\zeta}}^{\alpha,\kappa}]_+\bigr)\Bigr) - \cdots$$
     This squares the scenario probability weight inside both CVaR tail integrals.
  2. In the final expression `Eq. (4)` (lines 664–673), outer parentheses around $[f(z^\ast_{\bm{\zeta}}, \xi_i) - v^{\alpha,\kappa}_{\bm{\xi}}]_+ - [f(z^\ast_{\bm{\zeta}}, \zeta_k) - v^{\alpha,\kappa}_{\bm{\zeta}}]_+$ are omitted, so $\frac{\lambda}{1-\alpha}$ multiplies only the first positive-part term and leaves $-[f(z^\ast_{\bm{\zeta}}, \zeta_k) - v^{\alpha,\kappa}_{\bm{\zeta}}]_+$ unscaled.
- **Lean counterexamples** (`Papers/arxiv_2510_15251/IPDSR.lean`):
  - `printedIterObjMid_ne_abs_sub`: positive-weight `N = 3, K = 2` example ($\gamma = (1/4, 1/2, 1/4)$, $\alpha = 1/2$, $\lambda = 1$) proving `printedIterObjMid ≠ |sbsoCVaRReduced - sbsoCVaR|`.
  - `printedIterObjFinal_ne_abs_sub`: positive-weight `N = 3, K = 2` example ($\gamma = (3/5, 1/5, 1/5)$, $\alpha = 1/2$, $\lambda = 1$) proving `printedIterObjFinal ≠ |sbsoCVaRReduced - sbsoCVaR|`.
- **Formalized statement**: `ipdsrIterObj` and `ipdsrIterObj_eq_abs_sub` (`Papers/arxiv_2510_15251/IPDSR.lean`) omit the extra inner $\gamma_i$ factor and include the grouping parentheses around both positive-part terms, proving exact equality with `|sbsoCVaRReduced - sbsoCVaR|`.

---

### 2. IPDSR MIP VaR Constraints `Eqs. (5e)–(5g)` (`\eqref{eq:mip}`)

- **Source location**: Section II.D.2, `pscc2026.tex`, lines 733–735 and line 743 (`\eqref{eq:varleftright}`, `\eqref{eq:varprob1}`, `\eqref{eq:varprob2}`).
- **Note**:
  1. Line 743 describes $h_j$ as indicating $\mathbf{1}_{j \le K^{\alpha}_{\bm{\zeta}}}$, whereas `(5e)` (line 733) prints $h_i = u_i(1 - \sum_{p=1}^i n_p)$, which equals $u_i \cdot \mathbf{1}_{i < j^\ast}$ (evaluating to $0$ at the VaR representative $j^\ast$ itself).
  2. With $h_i = u_i \cdot \mathbf{1}_{i < j^\ast}$, constraint `(5f)` (line 734) imposes only the non-strict inequality $\sum_{j=1}^N h_j \sum_{i=1}^N v_{ij}\gamma_i \le \alpha$. Whenever cumulative cluster probability equals $\alpha$ before $j^\ast$, non-strictness allows selecting a strictly later representative above the true VaR index.
  3. Constraint `(5g)` (line 735) multiplies the added cluster weight by $(u_k - h_k)$ rather than $n_k$. Because $h_k = 0$ for every $k \ge j^\ast$, every selected representative $k > j^\ast$ has $u_k - h_k = 1$, forcing $(\text{pre-VaR mass}) + \omega_k \ge \alpha$ for *every* cluster $k \ge j^\ast$ instead of just $k = j^\ast$. This renders valid instances infeasible whenever a post-VaR cluster is too light relative to $\alpha$.
- **Lean counterexamples** (`Papers/arxiv_2510_15251/IPDSR.lean`):
  - `printedIPDSRMIPFeasible_infeasible_witness`: on `N = K = 3`, $\gamma = (1/2, 7/20, 3/20)$, $\alpha = 4/5$, `PrintedIPDSRMIPFeasible` is empty, whereas `RepairedIPDSRMIPFeasible` is inhabited.
  - `printedIPDSRMIPFeasible_rejects_k_lt_n_partition`: on `N = 4, K = 3`, $\gamma = (1/2, 1/8, 1/4, 1/8)$, $\alpha = 3/4$, `PrintedIPDSRMIPFeasible` rejects the valid partition $(\{0\}, \{1, 2\}, \{3\})$ for all $(n, h, v_{\zeta})$.
  - `printedIPDSRMIPFeasible_tie_ambiguity`: on `N = 4, K = 3`, $\gamma = (1/4, 1/4, 1/4, 1/4)$, $\alpha = 1/2$, $F = (1, 2, 10, 20)$, non-strict `(5f)` permits a feasible point with $v_\zeta = 10 \ne 2 = \mathrm{VaR}$, whereas `RepairedIPDSRMIPFeasible` uniquely forces $v_\zeta = 2$.
- **Formalized statement**: `RepairedIPDSRMIPFeasible` (`Papers/arxiv_2510_15251/IPDSR.lean`) retains `(5e)` ($h_i = u_i \cdot \mathbf{1}_{i < j^\ast}$), tightens `(5f)` to strict $< \alpha$, and replaces $(u_k - h_k)$ by $n_k$ in `(5g)`. `repairedIPDSRMIPFeasible_iff_partition`, `repairedIPDSRMIPFeasible_of_partition`, and `ipdsrMipObj_eq_abs_sub_of_repaired` establish an exact 1-to-1 bijection with sorted $K$-partitions and their unique VaR indices.

---

### 3. VPP State-of-Charge Recurrence `Eq. (10c)` (`\eqref{SoC0_N}`)

- **Source location**: Section III, `pscc2026.tex`, line 900 (`\eqref{SoC0_N}`).
- **Note**: Constraint `(10c)` prints the step index $t$ rather than the step duration $\Delta t$:
  $$SoC_{i,t+1} = SoC_{i,t} + t(P_{i,t}^{\mathrm{E,c}}\eta^{\mathrm{c}} - P_{i,t}^{\mathrm{E,d}}/\eta^{\mathrm{d}})/E,$$
  whereas `(10d)` (`\eqref{ES_ch_dis}`, line 901) sums $(P_{i,t}^{\mathrm{E,c}}\eta^{\mathrm{c}} - P_{i,t}^{\mathrm{E,d}}/\eta^{\mathrm{d}})\Delta t = 0$. Under 1-based indexing $t \in \{1, \dots, T\}$ and Section IV.A units ($\Delta t = 1/4\text{ h}$), the factor $t$ is dimensionally mismatched and prevents the terminal condition $SoC_{i,T} = SoC_{i,0}$ from following from `(10d)` whenever charge and discharge occur in different steps.
- **Lean counterexample** (`Papers/arxiv_2510_15251/VPPOffering.lean`):
  - `printedVPPSoCDynamics_discrepancy`: exhibits a feasible Section IV.A schedule (`T = 96`, `VPPRecourseFeasible`) with active charging at $t = 2$ and discharging at $t = 3$ whose state-of-charge trajectory under `PrintedVPPSoCDynamics` exceeds `socMax = 1` at step `3` (`77/40 > 1`) and fails to return to `socInit = 1/2` at step `96` (`1/40 ≠ 1/2`).
- **Formalized statement**: `VPPRecourseFeasible` uses `p.dt` ($\Delta t$) in `soc_succ`, under which `soc_telescope`, `vppRecourseFeasible_soc_last_eq_init`, and `soc_last_eq_zero_iff_energy_balance` establish exact equivalence between cyclic SoC return and `(10d)`.

---

### 4. Appendix Tail Indicators `Eqs. (13)` and `(15)`

- **Source location**: Appendix A-A, `pscc2026.tex`, lines 1289 and 1324–1334.
- **Note**:
  1. In `Eq. (13)` (line 1289), $G(z, \zeta_k)$ prints the indicator subscript $\mathbf{1}_{i > N^{\alpha}_{\bm{\zeta}}}$ instead of $\mathbf{1}_{k > K^{\alpha}_{\bm{\zeta}}}$.
  2. Preceding `Eq. (15)`, lines 1324–1325 define $g_i = \mathbf{1}_{i > N^{\alpha}_{\bm{\xi}}}$ and $h_k = \mathbf{1}_{k > K^{\alpha}_{\bm{\zeta}}}$ (right-tail indicators). However, `Eq. (15)` writes
     $$(h_k + (1 + \tfrac{\lambda}{1-\alpha})(1 - h_k))|f(z,\xi_i)-f(z,\zeta_k)| + \tfrac{\lambda}{1-\alpha}(1 - h_k)|f(z,\xi_{N^\alpha_\xi})-f(z,\zeta_{K^\alpha_\zeta})| + \tfrac{\lambda}{1-\alpha}|h_k - g_i||f(z,\xi_i)-f(z,\xi_{N^\alpha_\xi})|,$$
     which matches Table III (`\label{tab:cases}`, lines 1314–1317) only when $g_i = \mathbf{1}_{i \le N^{\alpha}_{\bm{\xi}}}$ and $h_k = \mathbf{1}_{k \le K^{\alpha}_{\bm{\zeta}}}$ (non-tail indicators). Using the right-tail definitions flips regimes $(i \le N^\alpha_\xi, k \le K^\alpha_\zeta)$ and $(i > N^\alpha_\xi, k > K^\alpha_\zeta)$ and strictly underestimates $|G(z, \xi_i) - G(z, \zeta_k)|$.
- **Lean counterexample** (`Papers/arxiv_2510_15251/AppendixPDSR.lean`):
  - `not_printedTailBound_valid`: on `N = 4, K = 2`, uniform $\gamma = 1/4$, $\alpha = 1/2$, $\lambda = 1$, monotone costs `![0, 1, 2, 5]`, partition $(\{0,1\}, \{2,3\})$, and representatives `(0, 2)`, evaluates `(i, k) = (3, 1)` to show `printedTailBound = 3 < 7 = |G_ξ(3) - G_ζ(1)|`.
- **Formalized statement**: `repairedTailBound` uses the non-tail indicators $i \le j^\ast$ and $k \le k^\ast$, matching `tailRegimeCoeffs` (`repairedTailBound_eq_tailRegime`) and yielding the unconditional bound `abs_tailAdjustedCost_sub_le_repairedTailBound`.

---

### 5. Problem-Driven Distance Bound `Eq. (17)` (`\eqref{eq:lemma}`) and `Eqs. (18)–(19)`

- **Source location**: Appendix A-A, `pscc2026.tex`, lines 1343–1362.
- **Note**:
  1. `Eq. (17)` (`\eqref{eq:lemma}`, line 1343) assumes $|f(z, \xi_i) - f(z, \zeta_k)| \le h(\Vert z \Vert) d(\xi_i, \zeta_k)$ under only relatively complete recourse and boundedness of $Z$ (line 1355), citing prior work. Without additional structural hypotheses on $f$ (as a counterexample, scenario-dependent additive cost offsets satisfy $d(\xi_i, \zeta_k) = 0$ identically), the inequality does not follow.
  2. Passing from `Eq. (18)` to `Eq. (19)` further uses nondecreasing monotonicity of $h$ on $[0, \infty)$ (to replace $h(\Vert z^\ast_{\bm{\zeta}} \Vert)$ and $h(\Vert z^\ast_{\bm{\xi}} \Vert)$ by $h(M)$), and applying the sorted tail decomposition `(13)–(15)` simultaneously at $z^\ast_{\bm{\zeta}}$ and $z^\ast_{\bm{\xi}}$ requires either comonotonicity (a shared scenario sort order) or separate orderings $(\sigma_\zeta, \tau_\zeta)$ and $(\sigma_\xi, \tau_\xi)$.
- **Lean counterexample** (`Papers/arxiv_2510_15251/AppendixPDSR.lean`):
  - `not_pddBound_linear_shift`: for $f(z, i) = z + i$ on $Z = [0, 1]$, every scenario achieves its minimum at $z^\ast_i = 0$ so $d(\xi_i, \zeta_k) = 0$ for all $i, k$, whereas $|f(z, 0) - f(z, 1)| = 1$ for all $z \in Z$, giving a counterexample to `∃ h, ∀ z ∈ Z, ∀ i j, |f z i - f z j| ≤ h ‖z‖ * pdd f zStar i j`.
- **Amended theorems** (`Papers/arxiv_2510_15251/AppendixPDSR.lean`):
  - Unconditional cost-level OG bounds requiring no `Eq. (17)` hypothesis: `optimalityGap_le_pdsrCost` (shared ordering) and `optimalityGap_le_pdsrCost_two_order` (general independent orderings).
  - Conditional PDD OG bounds making `hLin`, `MonotoneOn h (Ici 0)`, boundedness, and sort orderings explicit: `optimalityGap_le_pdsrPdd` and `optimalityGap_le_two_order_pdd` (together with non-vacuous quadratic witness `exists_pdd_bound_fin4_witness`).

---

### 6. PDSR MIP VaR Constraints `Eqs. (20g), (20k)–(20n)` and Algorithm Label

- **Source location**: Appendix A-B, `pscc2026.tex`, lines 1379, 1383–1387 (`\eqref{eq:constr_selection2}`, `\eqref{var_g}`–`\eqref{eq:constr_h_alpha_upper}`), and Appendix A-C, line 1418.
- **Note**:
  1. Constraint `(20g)` (line 1379) requires $h_j \le u_j$, $m_j \le g_j$, and $n_j \le h_j$ without any cumulative prefix definition constraining $g_i$ to equal $\mathbf{1}_{i \le j^\ast}$ or $h_j$ to equal $u_j \mathbf{1}_{j \le k^\ast}$.
  2. Pairing $m_j \le g_j$ with $\sum_{i=1}^N g_i \gamma_i \le \alpha$ in `(20k)` (line 1383) forces the VaR scenario $j^\ast$ itself to be included inside the $\le \alpha$ mass sum, making the MIP infeasible whenever $\gamma_{j^\ast} > \alpha$.
  3. Absent prefix monotonicity, non-monotone binary vectors $g$ satisfy `(20k)–(20l)`; meanwhile, `(20m)` uses non-strict $\le \alpha$ and `(20n)` multiplies cluster weight by $(u_k - h_k)$ (which vanishes at $k = k^\ast$ whenever $n_k \le h_k$), permitting invalid VaR cluster selection.
  4. In Appendix A-C prose (line 1418), the text refers to `Algorithm 1` when introducing `\label{algo:PDSR}` (lines 1433–1460), which compiles as **Algorithm 2** following IPDSR (`\label{algo:IPDSR}`, line 801). (Line 1403 also cites `(8)` when referring back to the unnumbered VaR crossing condition in Section II.D.2.)
- **Lean counterexamples** (`Papers/arxiv_2510_15251/AppendixPDSRMIP.lean`):
  - `printedPDSRMIPFeasible_infeasible_witness`: on `N = 3, K = 2`, $\gamma = 1/3$, $\alpha = 1/4$, `PrintedPDSRMIPFeasible` is empty because $m_{j_0} \le g_{j_0}$ forces $\sum g_i \gamma_i \ge 1/3 > 1/4$, whereas `RepairedPDSRMIPFeasible` is inhabited.
  - `printedPDSRMIPFeasible_wrong_var_witness`: on `N = 3, K = 2`, $\gamma = 1/3$, $\alpha = 3/4$, `PrintedPDSRMIPFeasible` admits a feasible point with non-monotone $g = (1, 0, 1)$, cluster weights $(2/3, 1/3)$, and $n = (1, 0, 0)$ selecting cluster `0` despite $\omega_0 = 2/3 < 3/4$ (`¬ IsVaRIndex (reducedWeight γ C) (3/4) 0`, whereas `IsVaRIndex ... 1`).
- **Formalized statement**: `RepairedPDSRMIPFeasible` defines $g_i = \sum_{p \ge i} m_p$ and $h_j = u_j \sum_{p \ge j} n_p$, enforces strict pre-VaR mass `< \alpha`, and weights the VaR atom by $m_k$ and $n_k$. `repairedPDSRMIPFeasible_iff_partition`, `pdsrMip_soundness`, and `IsPDSRSolution.optimalityGap_le` establish exact partition correspondence and optimality-gap soundness.

## Source & Attribution

- **Title**: *An Iterative Problem-Driven Scenario Reduction Framework for Stochastic Optimization with Conditional Value-at-Risk*
- **Author(s)**: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R. Almassalkhi, Feng Liu
- **Copyright**: Copyright © 2025 Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R. Almassalkhi, Feng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15251 (`arXiv:2510.15251v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `pscc2026.tex` (`arXiv:2510.15251`, lines 336–1469; staged directly from the arXiv e-print source archive, where `figs/*.png` are absent).
- **Formalization boundary**: All mathematical formulations, optimization models, approximation inequalities, mixed-integer feasibility equivalences, algorithmic specifications, and the Section IV.A parameter setup and witnesses across Sections II.A–II.G, Section III, Section IV.A, and Appendix A-A–A-C are formalized inside `namespace Papers.arxiv_2510_15251`. Empirical numerical experiments executed in Python/Gurobi 12.0, runtime benchmarks, Tables I–II (`clustering eval tab`, `tab: SRcompare`), and plot figures (Figs. 1–4, whose `figs/*.png` files are absent from the source archive) in Sections IV.B–IV.D are outside the formal mathematical scope.
- **Statement discrepancies**: Six compiled-source statement discrepancies are documented in `## Formalization Notes`; for each item, both the literal printed formulation (paired with a compiling Lean counterexample) and the amended formulation (paired with complete proofs) are formalized.

## Module Architecture & Source Mapping

| Module | Compiled Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_15251.lean`](Papers/arxiv_2510_15251/) | Full formalizable scope (`arXiv:2510.15251`) | Umbrella module re-exporting all five submodules |
| [`SBSOCVaR.lean`](Papers/arxiv_2510_15251/SBSOCVaR.lean) | Sections II.A, II.B, II.D.2 (`N^\alpha_\xi`), II.G | `sbsoCVaR`, `sbsoRUObj`, `sbsoCVaR_eq_sInf_rockafellarUryasev`, `IsVaRIndex`, `existsUnique_isVaRIndex`, `eq_finVaR_of_isVaRIndex`, `sbsoCVaR_sorted_eq_indicator`, `sbsoCVaRReduced`, `optimalityGap`, `isMinOn_optimalityGap_iff`, `orderedValidationWD`, `orderedValidationWD_uniformWeights_eq_wassersteinEDist`, `relOptimalityGap`, `sbsoCVaRRemove`, `scenarioEffectiveness`, `exists_sbsocvar_fin3_witness` |
| [`VPPOffering.lean`](Papers/arxiv_2510_15251/VPPOffering.lean) | Sections III, IV.A | `VirtualPowerPlant`, `IsWellPosedVPP`, `VPPScenario`, `VPPRecourse`, `VPPRecourseFeasible`, `VPPFeasible`, `vppRecourseFeasible_complementarity`, `soc_telescope`, `soc_last_eq_zero_iff_energy_balance`, `vppScenarioCost`, `vppScenarioCost_eq_base_add_imbalancePenalty`, `vppObjective`, `vppObjective_eq_expectation_add_finCVaR`, `vppObjective_eq_sInf_rockafellarUryasev`, `sectionIVVPP`, `isWellPosedVPP_sectionIV`, `sectionIV_feasible_and_cvar_witness`, `PrintedVPPSoCDynamics`, `printedVPPSoCDynamics_discrepancy` |
| [`IPDSR.lean`](Papers/arxiv_2510_15251/IPDSR.lean) | Sections II.D.2, II.E, II.F (Algorithm 1), III | `vppObjective_eq_sbsoCVaR`, `ipdsrIterObj`, `ipdsrIterObj_eq_abs_sub`, `printedIterObjMid_ne_abs_sub`, `printedIterObjFinal_ne_abs_sub`, `ipdsrMipObj`, `RepairedIPDSRMIPFeasible`, `repairedIPDSRMIPFeasible_iff_partition`, `repairedIPDSRMIPFeasible_of_partition`, `ipdsrMipObj_eq_abs_sub_of_repaired`, `printedIPDSRMIPFeasible_infeasible_witness`, `printedIPDSRMIPFeasible_rejects_k_lt_n_partition`, `printedIPDSRMIPFeasible_tie_ambiguity`, `aggWeight`, `aggCost`, `sbsoCVaR_agg_le`, `abs_sbsoCVaR_sub_sbsoCVaR_agg_le`, `remapCluster`, `isScenarioPartition_remapCluster`, `IPDSRIterate`, `IPDSRStep`, `IsIPDSRTrajectory`, `ipdsr_best_minimizes_optimalityGap`, `exists_ipdsr_fin4_witness` |
| [`AppendixPDSR.lean`](Papers/arxiv_2510_15251/AppendixPDSR.lean) | Section II.C, Appendix A-A (Table III, Eqs. (11a)–(19)) | `tailAdjustedCost`, `tailRegimeCoeffs`, `tailAdjustedCost_sub_eq_tailRegime`, `abs_tailAdjustedCost_sub_le_tailRegime`, `repairedTailBound`, `abs_tailAdjustedCost_sub_le_repairedTailBound`, `not_printedTailBound_valid`, `pdd`, `pdd_nonneg`, `not_pddBound_linear_shift`, `pdsrCostBound`, `pdsrPddBound`, `optimalityGap_le_pdsrCost`, `optimalityGap_le_pdsrCost_two_order`, `abs_sbsoCVaR_sub_sbsoCVaRReduced_le_pdd`, `optimalityGap_le_pdsrPdd`, `optimalityGap_le_two_order_pdd`, `exists_pdd_bound_fin4_witness` |
| [`AppendixPDSRMIP.lean`](Papers/arxiv_2510_15251/AppendixPDSRMIP.lean) | Appendix A-B (Eqs. (20a)–(20o)), A-C (Algorithm 2) | `pdsrMipObj`, `RepairedPDSRMIPFeasible`, `pdsrPddBound_le_pdsrMipObj_of_feasible`, `exists_repairedPDSRMIPFeasible_of_partition`, `repairedPDSRMIPFeasible_iff_partition`, `pdsrMip_optimal_bound`, `pdsrMip_soundness`, `printedPDSRMIPFeasible_infeasible_witness`, `printedPDSRMIPFeasible_wrong_var_witness`, `pdsrMatrix`, `pdsrSymPDDMatrix`, `pdsrSymPDDMatrix_eq_pdd`, `IsPDSRSolution`, `IsPDSRSolution.optimalityGap_le`, `IsPDSRSolution.optimalityGap_le_pdd_of_partition`, `exists_isPDSRSolution_fin4_witness` |

## Key Formalized Results

1. **SBSO-CVaR, VaR Crossing Index, and Ex-Post Indices (`SBSOCVaR.lean`)**:
   - Proves equivalence between `sbsoCVaR` and the Rockafellar–Uryasev variational infimum (`sbsoCVaR_eq_sInf_rockafellarUryasev`), characterizes the unique VaR crossing index `IsVaRIndex` (`existsUnique_isVaRIndex`, `eq_finVaR_of_isVaRIndex`), and identifies `orderedValidationWD` under uniform weights with the exact 1-Wasserstein distance `TauCeti.wassersteinEDist 1` (`orderedValidationWD_uniformWeights_eq_wassersteinEDist`).
   - Provides a concrete non-degenerate 3-scenario witness (`exists_sbsocvar_fin3_witness`) with strictly positive optimality gap and nonzero Wasserstein validation distance.
2. **VPP Risk-Averse Offering Formulation (`VPPOffering.lean`)**:
   - Formalizes the two-stage VPP offering problem over discrete horizon $T$, proving storage/balancing complementarity (`vppRecourseFeasible_complementarity`), exact SoC telescoping (`soc_telescope`), economic cost decomposition (`vppScenarioCost_eq_base_add_imbalancePenalty`), and the Rockafellar–Uryasev equivalence (`vppObjective_eq_sInf_rockafellarUryasev`).
   - Instantiates the Section IV.A `T = 96` configuration (`sectionIVVPP`, `isWellPosedVPP_sectionIV`) with an explicit feasible two-scenario witness (`sectionIV_feasible_and_cvar_witness`) exhibiting active charging, discharging, upward/downward balancing, and strict $\mathrm{VaR} < \mathbb{E}[C] < \mathrm{CVaR}$ separation.
3. **IPDSR MIP, Objective Aggregation, and Algorithm 1 (`IPDSR.lean`)**:
   - Bridges `vppObjective` directly to `sbsoCVaR` (`vppObjective_eq_sbsoCVaR`), proves a 1-to-1 bijection between `RepairedIPDSRMIPFeasible` points and sorted $K$-partitions (`repairedIPDSRMIPFeasible_iff_partition`), proves convexity and two-sided approximation bounds for cluster aggregation (`sbsoCVaR_agg_le`, `abs_sbsoCVaR_sub_sbsoCVaR_agg_le`), and shows that Algorithm 1's selected iterate minimizes the original-problem optimality gap over visited candidates (`ipdsr_best_minimizes_optimalityGap`), inhabited by `exists_ipdsr_fin4_witness`.
4. **PDSR Bounds, MIP Equivalence, and Algorithm 2 (`AppendixPDSR.lean`, `AppendixPDSRMIP.lean`)**:
   - Formalizes Table III regime decompositions (`tailAdjustedCost_sub_eq_tailRegime`), unconditional cost-level bounds (`optimalityGap_le_pdsrCost`, `optimalityGap_le_pdsrCost_two_order`), conditional problem-driven distance bounds (`optimalityGap_le_pdsrPdd`, `optimalityGap_le_two_order_pdd`), the exact repaired PDSR MIP partition bijection (`repairedPDSRMIPFeasible_iff_partition`), global MIP optimality over sorted $K$-partitions (`pdsrMip_optimal_bound`), end-to-end soundness (`pdsrMip_soundness`), and the Algorithm 2 bounds `IsPDSRSolution.optimalityGap_le` and `IsPDSRSolution.optimalityGap_le_pdd_of_partition` alongside the globally MIP-optimal `Fin 4` witness `exists_isPDSRSolution_fin4_witness`.

## Verification

Build and check axioms for the umbrella module via:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2510_15251'
```
