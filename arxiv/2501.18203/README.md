# Formalization of `arXiv:2501.18203v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yajing Chen, Yanrong Li, Xiao-Lin Wang, and Zhi-Sheng Ye, *Joint Bundle Design and Pricing for Extended Warranty Providers Servicing Multi-Tier Products* (`arXiv:2501.18203v2`, `IISE-Trans.tex`).

## Scope

This formalization covers all compiled mathematical definitions, reformulations, propositions (Propositions 1–4), Algorithm 1 (ITS / BCD), computational complexity counts (Table 2), Appendix A subproblem MISOCP reformulations (`JDPEW'`, `JDPEW''`), and Appendix B benchmark models (`BM-1`–`BM-3`, with profit domination hierarchy) from `IISE-Trans.tex`. Empirical numerical studies (Section 5, Appendix D, and the heuristic Genetic Algorithm in Appendix D.4) are computational experiments outside the theorem scope.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2501_18203/Model.lean) | `JDPEWParams`, `HasValidDomain`, `HasTightConicDomain`, aggregated quantities (`VHat`, `PHat`, `CHat`, `RHat`), choice probabilities, feasibility predicates (`IsDesignFeasible`, `IsPricingFeasible`, `IsJDPEWFeasible`, `IsJDPEWOptimal`), objective rewritings (Eqs. (1)–(14)), and multi-tier non-vacuity witness (`sampleParams`) |
| [`MISOCP.lean`](Papers/arxiv_2501_18203/MISOCP.lean) | `JDPEW-1`, `JDPEW-2`, and `JDPEW-MISOCP` formulations using canonical `Optimization.IsBinary`, `Optimization.IsSos1`, `Optimization.IsBilinearMcCormick`, `Optimization.IsBilinearMcCormickNonneg`, and `ProperCone.rotatedSecondOrderCone`; Proposition 2 equivalences (`prop2_misocp_optimal_implies_jdpew_optimal`, `prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg`, `isJDPEWOptimal_iff_exists_misocp_optimal_of_RHat_nonneg`); Table 2 variable and constraint count identities |
| [`ITS.lean`](Papers/arxiv_2501_18203/ITS.lean) | Step 1 (EW Design) and Step 2 (EW Pricing) subproblems, finiteness and existence of optima, Algorithm 1 (`IsITSTrajectory`, `itsIterate`), Proposition 3 (`prop3_its_objective_eventually_const`, `prop3_its_objective_tendsto`, `itsIterate_stabilizes_within_card`), Proposition 4 (`prop4_part_a`, `prop4_part_b_of_obj_eq`, `prop4_its_block_optimality`), Appendix A Step 1 and Step 2 MISOCP equivalences (`step1_optimal_iff_exists_step1MISOCP_optimal_of_RHat_nonneg`, `step2_optimal_iff_exists_step2MISOCP_optimal_of_RHat_nonneg`, `step1_optimal_iff_exists_step1MISOCP_optimal`, `step2_optimal_iff_exists_step2MISOCP_optimal`), and Appendix B benchmarks `BM-1`–`BM-3` with profit ordering (`bm1_opt_le_bm2_opt`, `bm1_opt_le_bm3_opt`, `bm2_opt_le_jdpew_opt`, `bm3_opt_le_jdpew_opt`) |
| [`Hardness.lean`](Papers/arxiv_2501_18203/Hardness.lean) | Appendix C two-group assortment problem `CAP`, exact derivative and unique-maximum analysis of `capReducedF`, optimal alignment `x_{i1}^* = x_{i2}^* = y_i^*` (`cap_optimal_eq_y`), polynomial-time Karp reduction from `Computability.posPartitionLanguage` (`polyTimeManyOneReducible_posPartition_cap`), and unconditional NP-hardness of `CAP` (`prop1_capLanguage_isNPHard`) |
| [`JDPEWHardness.lean`](Papers/arxiv_2501_18203/JDPEWHardness.lean) | Rational decision carrier `JDPEWDecisionInstance` and `jdpewLanguage`, prefix-free encoding `encodeJDPEW`, polynomial-time Karp reduction from `Computability.setCoverLanguage` (`polyTimeManyOneReducible_setCover_jdpew`), and unconditional NP-hardness of `JDPEW` itself (`prop1_jdpewLanguage_isNPHard`, Proposition 1) |
| [`Errata.lean`](Papers/arxiv_2501_18203/Errata.lean) | Compiling genuine-carrier counterexamples for every source discrepancy documented under `## Formalization Notes` below |

## Main Theorem Correspondence

- **Proposition 1 (Section 3.2, `IISE-Trans.tex:367–369`; Appendix C, `1202–1301`)**:
  - `Papers.arxiv_2501_18203.prop1_jdpewLanguage_isNPHard` (`JDPEWHardness.lean`) — direct unconditional NP-hardness of `JDPEW` (retaining uniform $\theta$, subsystem coverage, discount monotonicity, and `HasValidDomain`) via `SetCover`.
  - `Papers.arxiv_2501_18203.prop1_capLanguage_isNPHard` (`Hardness.lean`) — unconditional NP-hardness of the Appendix C two-group assortment model `CAP` via `Partition` (with repaired $\theta_i$ and target $K$; see Formalization Notes 1–4).
- **Proposition 2 (Section 4.1, `IISE-Trans.tex:477–479`)**:
  - `Papers.arxiv_2501_18203.prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg` and `isJDPEWOptimal_iff_exists_misocp_optimal_of_RHat_nonneg` (`MISOCP.lean`) — sharp optimality equivalence under `HasValidDomain` and $\forall j,\, \hat{R}_j \ge 0$.
  - `Papers.arxiv_2501_18203.prop2_misocp_optimal_implies_jdpew_optimal` (`MISOCP.lean`) — optimality equivalence plus strict rotated-cone tightness $t_j w_j = 1$ under `HasTightConicDomain` (see Formalization Note 5).
- **Proposition 3 (Section 4.2, `IISE-Trans.tex:520–522`)**:
  - `Papers.arxiv_2501_18203.prop3_its_objective_eventually_const`, `prop3_its_objective_tendsto`, and `itsIterate_stabilizes_within_card` (`ITS.lean`) — finite-step stabilization and convergence of Algorithm 1 objective values.
- **Proposition 4 (Section 4.2, `IISE-Trans.tex:523–529`)**:
  - `Papers.arxiv_2501_18203.prop4_part_a`, `prop4_part_b_of_obj_eq`, and `prop4_its_block_optimality` (`ITS.lean`) — block-coordinate optimality over pricing-feasible and design-feasible solutions after finitely many iterations (see Formalization Note 6).
- **Appendix A (`IISE-Trans.tex:967–1080`)**:
  - `Papers.arxiv_2501_18203.step1_optimal_iff_exists_step1MISOCP_optimal_of_RHat_nonneg` and `step2_optimal_iff_exists_step2MISOCP_optimal_of_RHat_nonneg` (`ITS.lean`) — sharp Step 1 (`JDPEW'`) and Step 2 (`JDPEW''`) MISOCP equivalences under `HasValidDomain` and $\forall j,\, \hat{R}_j \ge 0$.
  - `Papers.arxiv_2501_18203.step1_optimal_iff_exists_step1MISOCP_optimal` and `step2_optimal_iff_exists_step2MISOCP_optimal` (`ITS.lean`) — Step 1 and Step 2 MISOCP equivalences plus strict rotated-cone tightness $t_j w_j = 1$ under `HasTightConicDomain`.
- **Appendix B (`IISE-Trans.tex:1086–1196`)**:
  - `Papers.arxiv_2501_18203.bm1_opt_le_bm2_opt`, `bm1_opt_le_bm3_opt`, `bm2_opt_le_jdpew_opt`, and `bm3_opt_le_jdpew_opt` (`ITS.lean`).
- **Table 2 (Section 4.3, `IISE-Trans.tex:563–616`)**:
  - `Papers.arxiv_2501_18203.varCount_decompositions`, `linearConstraintCount_decompositions`, and `table2b_misocp_linear_count_discrepancy` (`MISOCP.lean`; see Formalization Note 7).

## Formalization Notes

During formalization of `IISE-Trans.tex` (`arXiv:2501.18203v2`), the following minor repairable discrepancies in compiled formulas or hypotheses were identified, verified by compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and sharply repaired:

1. **Appendix C, Proof of Proposition 1 (`IISE-Trans.tex:1231`) — Advertising cost coefficient $\theta_i$**:
   - In the displayed parameter-specification equation of Appendix C (`IISE-Trans.tex:1231`), the compiled source prints $\theta_i = \frac{(C+1)^2}{2} c_i$, whereas the subsequent reduced objective $F(z)$ (`IISE-Trans.tex:1266`) and its derivative (`IISE-Trans.tex:1282`) use the reciprocal coefficient $\theta_i = \frac{2}{(C+1)^2} c_i$. With the printed $\theta_i$, every nonempty assortment ($z > 0$) has strictly negative objective whenever $C \ge 1$.
   - *Counterexamples*: `Papers.arxiv_2501_18203.erratum_inverted_theta_neg` (`Hardness.lean`) and `Papers.arxiv_2501_18203.erratum_invertedThetaCAP_not_mem` (`Errata.lean`, showing `[5, 5, 2, 2]` with $C = 7$ maps to a `CAP` no-instance under $\theta_i = 32 c_i$).
   - *Repair*: Setting $\theta_i = \frac{2}{(C+1)^2} c_i$ in `partitionToCAP` (`Hardness.lean`) restores the exact equivalence (`partitionToCAP_mem_iff`) and yields `prop1_capLanguage_isNPHard`.

2. **Appendix C, Proof of Proposition 1 (`IISE-Trans.tex:1264, 1286`) — Target profit threshold $K$**:
   - The compiled source defines $K = (2C^2 - 2C)/(C+1)^2$ and writes $F(C) = (2C^2 - 2C)/(C+1)^2$, whereas evaluating $F(z) = \frac{2z}{1+z} - \frac{2z}{(C+1)^2}$ at $z = C$ gives $F(C) = \frac{2C^2}{(C+1)^2} > \frac{2C^2 - 2C}{(C+1)^2}$ for all $C > 0$, causing the printed threshold to admit false positives from `Partition` no-instances.
   - *Counterexamples*: `Papers.arxiv_2501_18203.erratum_paper_target_ne_capReducedF`, `Papers.arxiv_2501_18203.erratum_paper_target_false_positive_433` (`Hardness.lean`), and `Papers.arxiv_2501_18203.erratum_printedTargetCAP_false_positive` (`Errata.lean`, showing `[4, 3, 3]` with $C = 5$ is a `Partition` no-instance achieving $F(4) = 62/45 > 10/9$).
   - *Repair*: Setting $K = 2C^2/(C+1)^2 = F(C)$ (`capReducedF_at_C`, `capReducedF_eq_at_C_iff`, `partitionToCAP_mem_iff`) restores the exact many-one equivalence.

3. **Appendix C, Proof of Proposition 1 (`IISE-Trans.tex:1284`) — Sign of $F'(z)$ on $(C, \infty)$**:
   - Line 1284 states that $F'(z) = \frac{2}{(1+z)^2} - \frac{2}{(C+1)^2}$ is strictly positive on $[0, C)$ and $(C, \infty)$; for $z > C \ge 0$, $F'(z)$ is strictly negative (which is what makes $z = C$ the unique global maximizer on $[0, \infty)$).
   - *Counterexample & repair*: `Papers.arxiv_2501_18203.erratum_capReducedF_deriv_neg_at_6` (`Errata.lean`) proves $F'(6) < 0$ at $C = 5$; the general signs on $[0, C)$ and $(C, \infty)$ are proved in `capReducedF_deriv_pos` and `capReducedF_deriv_neg` (`Hardness.lean`).

4. **Appendix C, Proof of Proposition 1 (`IISE-Trans.tex:1203–1232`) — Connecting `CAP` and `JDPEW`**:
   - The Appendix C proof simplifies `JDPEW` to `CAP` with contract-dependent advertising costs $\theta_i$ and omits the subsystem-coverage constraints $\sum_{i \in \mathcal{N}} \mathbb{I}_{ik} x_{ij} \ge 1$ (Eq. (5)), without explicitly embedding heterogeneous-$\theta_i$ `CAP` into uniform-$\theta$ `JDPEW`.
   - *Resolution*: Alongside the repaired `Partition` → `CAP` proof (`prop1_capLanguage_isNPHard` in `Hardness.lean`), we prove a direct polynomial-time Karp reduction from `SetCover` to the full `JDPEW` formulation retaining uniform $\theta$, subsystem coverage, discount monotonicity, and `HasValidDomain` (`prop1_jdpewLanguage_isNPHard` in `JDPEWHardness.lean`).

5. **Section 4.1, Proposition 2 (`IISE-Trans.tex:449–479`) and Appendix A (`IISE-Trans.tex:967–1080`) — Domain conditions for MISOCP equivalence**:
   - Relaxing $t_j w_j = 1$ (Eq. (16)) to the rotated cone constraint $w_j t_j \ge 1$ (Eq. (25)) in `JDPEW-MISOCP` (and likewise in the Appendix A Step 1/2 MISOCPs `JDPEW'` and `JDPEW''`) preserves equivalence only when $\hat{R}_j \ge 0$ (and $\lambda_j > 0$, $\hat{R}_j > 0$ for strict tightness $t_j w_j = 1$ at optimality). When $\hat{R}_j < 0$, inflating $t_j$ up to $t_j^U$ with $t_j w_j > 1$ strictly reduces the MISOCP objective and breaks optimality for `JDPEW`. Similarly, the McCormick upper bound $t_j \le t_j^U = 1/u_{0j}$ requires nonnegative preference weights $u_{ij}(p_{ij}) \ge 0$; otherwise $1/w_j > t_j^U$ can render the MISOCP infeasible even when `JDPEW` is feasible with $w_j > 0$ and $\hat{R}_j > 0$.
   - *Counterexamples*: `Papers.arxiv_2501_18203.erratum_prop2_fails_without_RHat_nonneg` and `Papers.arxiv_2501_18203.erratum_misocp_infeasible_of_neg_prefWeight` (`Errata.lean`).
   - *Repair*: Exact optimality equivalence holds sharply under `HasValidDomain` and $\forall j,\, \hat{R}_j \ge 0$ (`prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg`, `isJDPEWOptimal_iff_exists_misocp_optimal_of_RHat_nonneg`, `step1_optimal_iff_exists_step1MISOCP_optimal_of_RHat_nonneg`, `step2_optimal_iff_exists_step2MISOCP_optimal_of_RHat_nonneg`), and strict rotated-cone tightness holds under `HasTightConicDomain` (`prop2_misocp_optimal_implies_jdpew_optimal`, `step1_optimal_iff_exists_step1MISOCP_optimal`, `step2_optimal_iff_exists_step2MISOCP_optimal`).

6. **Section 4.2, Proposition 4 (`IISE-Trans.tex:523–529`) — Feasibility hypotheses in Parts (a) and (b)**:
   - Proposition 4 quantifies over all $\mathbf{P}' \in \mathbb{R}_+^{n \times m}, \mathbf{Z}' \in \{0,1\}^{n \times l}$ in part (a) and all $\mathbf{X}' \in \{0,1\}^{n \times m}, \mathbf{y}' \in \{0,1\}^n$ in part (b) without explicitly stating the pricing-feasibility and design-feasibility constraints. Without those constraints, setting $\mathbf{y}' = \mathbf{0}$ in (b) removes positive advertising cost $\sum_i \theta y_i$, and increasing $\mathbf{P}'$ outside Eq. (8) strictly increases profit in (a), even at a stabilized block-optimal ITS iterate.
   - *Counterexamples*: `Papers.arxiv_2501_18203.erratum_prop4_part_a_requires_feasibility`, `Papers.arxiv_2501_18203.erratum_prop4_part_b_requires_feasibility`, and `Papers.arxiv_2501_18203.erratum_prop4_stabilized_its_requires_feasibility` (`Errata.lean`).
   - *Repair*: Restricting $(\mathbf{Z}', \mathbf{P}')$ to `IsPricingFeasible` and $(\mathbf{X}', \mathbf{y}')$ to `IsDesignFeasible` yields `prop4_its_block_optimality` (`ITS.lean`), with part (a) holding for every $\alpha \ge 1$ (`prop4_part_a`) and part (b) holding at objective stabilization (`prop4_part_b_of_obj_eq`).

7. **Section 4.3, Table 2(b) (`IISE-Trans.tex:610`) — Linear constraint count for `JDPEW-MISOCP`**:
   - Table 2(b) reports $n^2 + 7mnl + 6mn + 2m + wm$ linear constraints for `JDPEW-MISOCP`. Summing the structural linear constraint families (Eq. (4): $mn$, Eq. (5): $wm$, Eq. (6): $n$, Eq. (7): $n^2$, Eq. (8): $mn$, McCormick upper/linking bounds on $s_{ijh}$ in Eqs. (19) and (21)–(22) excluding $s_{ijh} \ge 0$: $3mnl$, Eq. (24): $m$, Eqs. (27)–(30): $4mn$, Eqs. (31)–(34): $4mnl$) gives $n^2 + 7mnl + 6mn + n + m + wm$ (or $n^2 + 8mnl + 6mn + n + m + wm$ if $s_{ijh} \ge 0$ is counted explicitly), differing from the printed formula by $n - m$.
   - *Verification*: Proved in `Papers.arxiv_2501_18203.linearConstraintCount_decompositions` and `Papers.arxiv_2501_18203.table2b_misocp_linear_count_discrepancy` (`MISOCP.lean`).

## Source & Attribution

- **Title**: *Joint Bundle Design and Pricing for Extended Warranty Providers Servicing Multi-Tier Products*
- **Author(s)**: Yajing Chen, Yanrong Li, Xiao-Lin Wang, Zhi-Sheng Ye
- **Copyright**: Copyright © 2025 Yajing Chen, Yanrong Li, Xiao-Lin Wang, Zhi-Sheng Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18203v2 (`arXiv:2501.18203v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
