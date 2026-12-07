# MOSS: Multi-Objective Optimization for Stable Rule Sets (`arXiv:2506.08030v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimization formulations, and algorithms in
Brian Liu and Rahul Mazumder, *MOSS: Multi-Objective Optimization for Stable Rule Sets*
(`arXiv:2506.08030v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All references below are to the compiled source file
`KDD2025/MOSS_arxiv.tex` of `arXiv:2506.08030v2`.
Routine index or typesetting slips (such as $y \in \mathbb{R}^m$ for $y \in \mathbb{R}^n$ at line
189, $\min_{w_1, \ldots, w_n}$ for $\min_{w_1, \ldots, w_m}$ at lines 190 and 647, $i \in [n]$ for
$i \in [m]$ at line 291, $\nabla H_2(z^i)$ for $\nabla H_2(z^j)$ at line 366, and "rows" /
$\sum_{i=2}^m$ for columns / $\sum_{i=1}^m$ at lines 639–641) are handled directly in the
formalization without separate entries below.

### 1. Normalization factor in Empirical Stability (Section 2.1, Eq. (2), line 149)

- **Compiled source (`arXiv:2506.08030v2`, line 149)**: Defines empirical stability as the average
  pairwise Dice–Sørensen coefficient across $T$ rule sets, written
  $$\text{Empirical Stability} = \frac{T(T-1)}{2} \sum_{i \neq j} \mathrm{DSC}(R_i, R_j).$$
- **Note**: The factor $\frac{T(T-1)}{2}$ multiplies the ordered-pair sum rather than
  dividing by the number of ordered pairs $T(T-1)$ (or dividing the unordered-pair sum
  $\sum_{i < j}$ by $\frac{T(T-1)}{2}$). Consequently, the printed expression can exceed $1$ even on
  identical nonempty rule sets, contrary to the stated interpretation as an average proportion in
  $[0, 1]$.
- **Lean counterexample**: `Papers.arxiv_2506_08030.empiricalStabilityLiteral_counterexample`
  (`Papers/arxiv_2506_08030/StabilityAndKnapsack.lean`), for $T = 2$ and identical nonempty rule
  sets $R_0 = R_1 = \{0\}$, where `empiricalStability R = 1` whereas
  `empiricalStabilityLiteral R = 2 > 1`.
- **Formalized statement**: `empiricalStability` divides the ordered-pair sum by $T(T-1)$
  (equivalently, divides the unordered-pair sum $\sum_{i < j}$ by $\frac{T(T-1)}{2}$, proved in
  `empiricalStability_eq_unordered_avg`), lies in $[0, 1]$ (`empiricalStability_nonneg`,
  `empiricalStability_le_one`), and equals $1$ on any constant family of nonempty rule sets
  (`empiricalStability_const`).

### 2. Sign and active-support restriction in the proof of Proposition 1 (Appendix A.1, line 649)

- **Compiled source (`arXiv:2506.08030v2`, line 649)**: States that the minimizer of the
  ridge-regularized least-squares problem is
  $$w^* = \left(\frac{\mathbb{I}}{\gamma} - M^\top M\right)^{-1} M^\top y.$$
- **Note**: The normal-equation matrix for $\frac{1}{2}\|y - M_\kappa w_\kappa\|_2^2 +
  \frac{1}{2\gamma}\|w_\kappa\|_2^2$ is $\frac{1}{\gamma} I_{|\kappa|} + M_\kappa^\top M_\kappa$
  (with a plus sign and restricted to the active columns $M_\kappa$, as written in Section 3.2.2,
  line 391). With a minus sign, $\frac{1}{\gamma} I - M^\top M$ can be singular (e.g., at
  $\gamma = 1$, $M = [1]$) or invert to a non-minimizing vector (e.g., at $\gamma = 1/2$, $M = [1]$,
  $y = [1]$).
- **Lean counterexample**: `Papers.arxiv_2506_08030.appendixA1_minus_sign_counterexample`
  (`Papers/arxiv_2506_08030/BinaryReformulation.lean`), on $n = m = 1$, $M = [[1]]$, $y = [1]$,
  $z = [1]$, showing singularity at $\gamma = 1$ and strictly suboptimal objective $1 > 1/3$ for the
  literal minus-sign formula at $\gamma = 1/2$.
- **Amended proof and statement**: Proposition 1 itself holds verbatim and is proved in
  `proposition1_binary_reformulation` and `proposition1_sInf_eq` using the positive-definite
  capacitance matrix $\frac{1}{\gamma} I_{|\kappa|} + M_\kappa^\top M_\kappa$ and the Woodbury
  identity (`gramMatrix_inv_woodbury`).

### 3. Initial lower bound in Algorithm 1 (Section 3.2, lines 341–352, and Appendix A.3, Corollary 1)

- **Compiled source (`arXiv:2506.08030v2`, lines 341–345, 674–675)**: Algorithm 1 initializes
  $\nu^0 \leftarrow H_2(z^0)$ from an arbitrary warm start $z^0$ and immediately tests
  `while H_2(z^t) > \nu`. Corollary 1 states that Algorithm 1 terminates finitely and returns an
  optimal solution $z^*$ to Problem (8).
- **Note**: Because $\nu^0 = H_2(z^0)$, the loop guard $H_2(z^0) > \nu^0$ is immediately
  false at $t = 0$. The loop therefore executes zero iterations and returns the warm start $z^0$
  unchanged, which fails to solve Problem (8) whenever $z^0$ is feasible but non-optimal.
- **Lean counterexample**: `Papers.arxiv_2506_08030.algorithm1_literal_init_counterexample`
  (`Papers/arxiv_2506_08030/CuttingPlaneAndPareto.lean`), on $n = 1, m = 2, k = 1, \gamma = 1$,
  $\pi = (1/2, 1/2)$, $\varepsilon = 1/2$, $M = [0, 1]$, $y = [1]$, warm start $z^0 = (1, 0)$:
  the literal loop condition is false at $t = 0$, while $z^1 = (0, 1)$ is feasible with strictly
  lower loss $1/4 < 1/2 = H_2(z^0)$.
- **Formalized statement**: Initializing $\nu^0$ to any valid lower bound
  $\nu^0 \le \min_{z \in \mathcal{F}} H_2(z)$ (in particular $\nu^0 = 0$, which is always valid
  since $0 \le H_2(z)$ by `inSampleLoss_nonneg`) guarantees finite termination and global
  optimality in `corollary1_cuttingPlane_convergence` and
  `corollary1_cuttingPlane_convergence_empty_init` (with constructive existence in
  `exists_cuttingPlaneRun_zero_init`).

### 4. Rolling-window $\varepsilon$-range completeness (Section 3.3.1, lines 403–406)

- **Compiled source (`arXiv:2506.08030v2`, lines 403–406)**: Claims that sorting $\Pi$ in descending
  order, forming the sequence $\mathbb{E}$ of rolling-window sums of $k$ consecutive entries, and
  solving Problem (8) for every $\varepsilon \in \mathbb{E}$ computes the entire Pareto frontier
  between $H_1(z)$ and $H_2(z)$ in full granularity.
- **Note**: Non-contiguous subsets of size $\le k$ can attain stability values $H_1(z)$
  strictly between consecutive rolling-window sums and can be strictly Pareto efficient while never
  being returned as optimal solutions of Problem (8) for any $\varepsilon \in \mathbb{E}$.
- **Lean counterexample**: `Papers.arxiv_2506_08030.rollingWindow_misses_pareto_point`
  (`Papers/arxiv_2506_08030/CuttingPlaneAndPareto.lean`), on $n = 2, m = 4, k = 2, \gamma = 1$,
  $\pi = (1, 9/10, 1/2, 1/10) \in [0, 1]^4$, $y = (1, 1)$, columns
  $M_0 = (0, 0)$, $M_1 = (1, 0)$, $M_2 = (0, 2)$, $M_3 = (0, 0)$: the subset $\{0, 2\}$ is strictly
  Pareto efficient (`Multiobjective.IsEfficient`) with $(H_1, H_2) = (3/2, 3/5)$, yet no optimal
  solution of Problem (8) at any rolling-window threshold $\varepsilon \in \{19/10, 7/5, 3/5\}$
  achieves that objective pair.
- **Formalized statement**: `pareto_complete_over_achievable_eps` proves that sweeping $\varepsilon$
  over the finite set `achievableStabilityLevels π k` of all stability values
  $\{H_1(z) \mid z \in \mathcal{F}_0(k)\}$ recovers every Pareto-efficient point of Problem (5).

### 5. Solution/cut recording index in Algorithm 2 (Section 3.3.2, Algorithm 2, lines 423–436)

- **Compiled source (`arXiv:2506.08030v2`, lines 423–436)**: Algorithm 2 initializes
  $z_0 = \emptyset$, $c_0 = \emptyset$, computes $(z_{t+1}, c_{t+1})$ inside the loop (line 429),
  and then updates $Z \leftarrow Z \cup z_t$ and $C \leftarrow C \cup c_t$ (lines 431–433).
- **Note**: Appending the previous $(z_t, c_t)$ instead of the newly computed
  $(z_{t+1}, c_{t+1})$ drops the final stage's solution and cuts and omits the current stage's cuts
  when advancing to the next threshold.
- **Lean counterexample**: `Papers.arxiv_2506_08030.epm_literal_index_counterexample`
  (`Papers/arxiv_2506_08030/CuttingPlaneAndPareto.lean`), illustrating on a single-threshold
  instance that `epmLiteralStep` leaves $Z = \emptyset$ and $C = \emptyset$, whereas
  `epmRepairedStep` records the computed solution and cuts.
- **Formalized statement**: `epm_sequence_correctness` formalizes the repaired multi-stage EPM loop
  accumulating each stage's computed cuts and recording every stage's optimal weakly Pareto
  efficient solution.

### 6. Effective penalty nonnegativity in Coordinate Descent (Section 3.5, lines 483–487, and Appendix B, lines 692–705)

- **Compiled source (`arXiv:2506.08030v2`, lines 483–487, 692–705)**: For arbitrary nonnegative
  hyperparameters $\lambda_1, \lambda_2 \ge 0$, states that each coordinate subproblem (Eq. (B.1))
  is solved by comparing $w_k = 0$ against $w_k^* = (M_k^\top r)/(M_k^\top M_k + 1/\gamma)$ and that
  cyclic coordinate descent converges to a local minimum of Problem (10).
- **Note**: When $\lambda_1 - \pi_k \lambda_2 < 0$, the penalty
  $\mathbf{1}(w_k \neq 0)(\lambda_1 - \pi_k \lambda_2)$ fails to be lower semicontinuous at
  $w_k = 0$. If $M_k^\top r = 0$, the smooth minimizer is $w_k^* = 0$ (violating $w_k \neq 0$), the
  infimum of the 1D subproblem is not attained, and Problem (10) itself can fail to possess any
  local minimum on $\mathbb{R}^m$.
- **Lean counterexample**: `Papers.arxiv_2506_08030.cd_negative_penalty_no_local_min` and
  `cd_negative_penalty_subproblem_no_min` (`Papers/arxiv_2506_08030/CoordinateDescent.lean`), on
  $n = m = 1$, $M = [[1]]$, $y = [0]$, $\gamma = 1$, $\pi = [1] \in [0, 1]$, $\lambda_1 = 0 \ge 0$,
  $\lambda_2 = 1 \ge 0$, where $L(w) = w_0^2 - \mathbf{1}(w_0 \neq 0)$ has no local minimum at any
  point $w \in \mathbb{R}^1$ and the 1D subproblem at $w = 0$ has no global minimizer.
- **Amended statements**: Assuming $\forall i, 0 \le \lambda_1 - \pi_i \lambda_2$ (nonnegative
  effective $\ell_0$ penalties), `cdCoordUpdateVal_isMinOn` proves exact optimality of the two-case
  closed-form update, `cdIterates_obj_converges` proves monotone convergence of objective values
  with bounded iterates (`cdIterates_norm_sq_le`), and `isLocalMin_of_isCoordMinimizer` proves that
  every coordinatewise minimizer (including any fixed point of cyclic coordinate descent) is a
  local minimum (`IsLocalMin`) of Problem (10).

## Source & Attribution

- **Title**: *MOSS: Multi-Objective Optimization for Stable Rule Sets*
- **Author(s)**: Brian Liu, Rahul Mazumder
- **Copyright**: `\copyrightyear{2025}` (Copyright © 2025 Brian Liu, Rahul Mazumder)
- **Source**: https://arxiv.org/abs/2506.08030 (`arXiv:2506.08030v2`); arXiv math.OC (2025); DOI `10.1145/3711896.3737055` (KDD '25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, optimization reformulations, propositions,
corollaries, and algorithmic correctness results in the compiled preprint
`KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`):

- Stability metrics (Dice–Sørensen, empirical stability, Jaccard, Ochiai, POG) and their
  ordering/algebraic relationships (Section 2.1, Appendix F).
- Stability selection reinterpreted as a binary knapsack problem, top-`k` optimality, maximum
  feasible threshold `ε_max`, and rolling-window sequences (Sections 2.3 and 3.3.1).
- Regularized in-sample loss `H₂(z)`, Proposition 1 (binary integer reformulation via the
  Woodbury identity), MIP–BIP equivalence, and `|κ| × |κ|` evaluation (Sections 2.4, 3.1.2, 3.2.2,
  Appendix A.1).
- Proposition 2 (convexity of `H₂` on `[0, 1]^m` and the nonnegative orthant via matrix-inverse
  convexity), exact Fréchet gradient `∇ H₂(z)`, supporting cutting-plane inequalities, and
  Woodbury gradient evaluation (Section 3.2, Appendix A.2).
- The bi-objective integer program, `ε`-constraint Pareto efficiency and frontier recovery,
  finite convergence and global optimality of Algorithm 1 (Corollary 1), multi-stage Efficient
  Pareto Method (Algorithm 2), and Rashomon set duality (Sections 3.1.1, 3.2, 3.3, 5, Appendix A.3).
- Coordinate-descent Lagrangian reformulation, exact closed-form one-dimensional updates,
  monotone objective convergence, and local optimality of coordinatewise minimizers (Section 3.5,
  Appendix B).

Empirical benchmark evaluations, timing tables, real-world case studies, and sensitivity tables
(Section 4 and Appendices C, D, E, and G) are empirical rather than mathematical theorems and are
outside the scope of this formalization. Six statement/algorithm discrepancies identified in the
preprint (together with compiling Lean counterexamples and amended theorems) are documented in
`## Formalization Notes`. All results are proved unconditionally under standard Lean axioms.

## Section-to-Module Map

| Source section (`KDD2025/MOSS_arxiv.tex`, `arXiv:2506.08030v2`) | Lean module (`namespace Papers.arxiv_2506_08030`) | Key declarations |
|:--- |:--- |:--- |
| Core definitions (Secs. 2–3, 5, Apps. B, F) | `Papers/arxiv_2506_08030/Defs.lean` | `diceSorensen`, `empiricalStability`, `inSampleStability`, `sparsityFeasibleSet`, `mossFeasibleSet`, `gramMatrix`, `inSampleLoss`, `inSampleLossGrad`, `cuttingPlaneVal`, `cdLagrangian`, `rashomonSet` |
| Sec. 2.1, App. F, Sec. 2.3 (Eq. (3)), Sec. 3.3.1 | `Papers/arxiv_2506_08030/StabilityAndKnapsack.lean` | `diceSorensen_eq_two_mul_jaccard_div`, `diceSorensen_le_ochiaiSimilarity`, `empiricalStability_eq_unordered_avg`, `topKVec_isMaxOn_inSampleStability`, `mossFeasibleSet_nonempty_iff_le_epsMax`, `rollingWindowEps_antitone`, `empiricalStabilityLiteral_counterexample` |
| Sec. 3.1.2 (Prop. 1, Eqs. (7)–(8)), Sec. 3.2.2, App. A.1 | `Papers/arxiv_2506_08030/BinaryReformulation.lean` | `gramMatrix_posDef`, `gramMatrix_inv_woodbury`, `proposition1_binary_reformulation`, `proposition1_sInf_eq`, `moss_mip_iff_bip`, `inSampleLoss_woodbury_eval`, `appendixA1_minus_sign_counterexample` |
| Sec. 3.2 (Prop. 2), Sec. 3.2.2, App. A.2 | `Papers/arxiv_2506_08030/ConvexityAndGradient.lean` | `matrixFractional_convexOn_posDef`, `inSampleLoss_convexOn_nonnegOrthant`, `proposition2_inSampleLoss_convexOn_unitCube`, `hasGradientAt_inSampleLoss`, `cuttingPlaneVal_le_inSampleLoss`, `inSampleLossGrad_woodbury_eval` |
| Sec. 3.1.1, Sec. 3.2 (Alg. 1, Prob. (9)), Sec. 3.3 (Alg. 2), Sec. 5 (Eq. (11)), App. A.3 (Cor. 1) | `Papers/arxiv_2506_08030/CuttingPlaneAndPareto.lean` | `isWeaklyEfficient_of_isMinOn_mossFeasibleSet`, `isMinOn_mossFeasibleSet_of_isEfficient`, `pareto_complete_over_achievable_eps`, `corollary1_cuttingPlane_convergence`, `corollary1_cuttingPlane_convergence_empty_init`, `epm_sequence_correctness`, `algorithm1_literal_init_counterexample`, `rollingWindow_misses_pareto_point`, `epm_literal_index_counterexample` |
| Sec. 3.5 (Eq. (10)), App. B (Eq. (B.1)) | `Papers/arxiv_2506_08030/CoordinateDescent.lean` | `cdLagrangian_eq_expanded`, `cdCoordUpdateVal_isMinOn`, `cdLagrangian_cdSweep_le`, `cdIterates_obj_converges`, `isLocalMin_of_isCoordMinimizer`, `cd_negative_penalty_no_local_min` |
| Joint intended-domain witness | `Papers/arxiv_2506_08030/Examples.lean` | `moss_intended_domain_joint_witness` |
| Umbrella export | `Papers/arxiv_2506_08030.lean` | Re-exports all seven modules |
