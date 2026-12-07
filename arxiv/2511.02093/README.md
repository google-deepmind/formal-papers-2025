# Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and Inventory Control Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sravani Boddepalli and Prathamesh Kothavale, *"Comparative Analysis of
Discrete and Continuous Action Spaces in Reservoir Management and Inventory Control Problems"*
(`arXiv:2511.02093v1`).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies identified in the compiled
source `ExactSDP-JAIR9.tex` of Sravani Boddepalli and Prathamesh Kothavale, *"Comparative Analysis
of Discrete and Continuous Action Spaces in Reservoir Management and Inventory Control Problems"*
(`arXiv:2511.02093v1`), together with their Lean counterexamples and amended formulations in
`namespace Papers.arxiv_2511_02093`.

---

### 1. Symbolic Negation Display (`Section 3.1`, lines 449–453)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 3.1, lines 449–453.
- **Note**: After stating in prose that unary operations on a case statement apply the unary
  operation to each branch value $f_i$ (`c \cdot f = \{ \phi_i : c \cdot f_i \}`), the displayed
  equation for unary negation writes `-f = \{ \neg\phi_i : f_i \}`, negating the partition guards
  $\phi_i$ rather than the branch values $f_i$. Negating guards leaves the constant total case
  statement `[true : 1]` unmatched everywhere, and on a mutually exclusive three-branch partition of
  $\mathbb{R}$ (`x < 0`, `x = 0`, `x > 0`) produces overlapping guards `¬(x < 0)` and `¬(x > 0)` at
  $x = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_02093.paperLiteralNeg_const_counterexample` (`CaseCalculus.lean`)
  - `Papers.arxiv_2511_02093.not_isMutuallyExclusive_paperLiteralNeg_tripartition`
    (`CaseCalculus.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.caseNeg` negates branch values
  `\{ \phi_i : -f_i \}`, satisfying `evalCaseOpt_caseNeg`, `caseNeg_eq_caseScale_neg_one`, and
  `isMutuallyExclusive_caseNeg`.

---

### 2. Single-Branch Root Consistency Guard in Univariate Continuous Maximization (`Section 3.1`, lines 771–780; `Section 3.2`, Algorithm 3 `\label{alg:contMax}`, lines 1009–1020)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 3.1 lines 771–780 and
  Section 3.2, Algorithm 3 (`ContMax`), lines 1009–1020.
- **Note**: When an unconstrained stationary root $\mathit{Root}$ of $\partial f_i / \partial y = 0$
  exists, Algorithm 3 sets $\mathit{Cons} := (\mathit{LB} \le \mathit{Root}) \wedge (\mathit{Root} \le \mathit{UB})$
  and returns the single guarded branch
  `Ind ∧ Cons : casemax(f_i{y/LB}, f_i{y/UB}, f_i{y/Root})`. At states $s$ where the feasible
  action interval $[\mathit{LB}(s), \mathit{UB}(s)]$ is nonempty ($\mathit{LB}(s) \le \mathit{UB}(s)$)
  but the unconstrained root $\mathit{Root}(s)$ falls strictly outside $[\mathit{LB}(s), \mathit{UB}(s)]$,
  $\mathit{Cons}(s)$ evaluates to `false` and discards the valid boundary candidates $\mathit{LB}(s)$
  and $\mathit{UB}(s)$ as well, returning $-\infty$ (`⊥`) instead of the boundary maximum. In the
  paper's Nonlinear Mars Rover domain (`Section 5.1`) at $x = 11$, the reward-bearing step interval
  is $y \in [-10, -9]$ with true supremum $4 - (11 - 10)^2 = 3$ at $y = -10$, while the
  unconstrained stationary point $\mathit{Root}(11) = -11 < -10$ does not satisfy $\mathit{Cons}(11)$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_02093.algContMaxLiteral_marsRover_counterexample` (`CaseCalculus.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.contMaxBranch` (and
  `Papers.arxiv_2511_02093.symbolicContMaxQuad` in `SymbolicVI.lean`) guards the endpoint
  candidates $\mathit{LB}$ and $\mathit{UB}$ by $\mathit{Ind} \wedge (\mathit{LB} \le \mathit{UB})$
  and guards each interior stationary candidate $r$ individually by
  $\mathit{Ind} \wedge (\mathit{LB} \le r \le \mathit{UB})$, with exactness proved in
  `evalCaseEReal_contMaxBranch_eq_iSup_of_deriv`, `evalCaseEReal_contMaxAffine_eq_iSup`,
  `evalCaseEReal_contMaxQuadratic_eq_iSup`, and `evalCaseEReal_symbolicContMaxQuad`.

---

### 3. Unprimed Boolean Subscript in Algorithm 2 Marginalization (`Section 3.2`, Algorithm 2 `\label{alg:regress}`, line 858)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 3.2, Algorithm 2
  (`Regress`), line 12 (`ExactSDP-JAIR9.tex` line 858).
- **Note**: Line 12 of Algorithm 2 writes the $b'_i = 0$ summand of discrete marginalization
  as `[Q ⊗ P(b'_i | \vec{b}, \vec{b}, \vec{x}, \vec{x}', a, \vec{y})]|_{b'_i=0}` with repeated
  unprimed `\vec{b}, \vec{b}`, whereas Step 3 in the accompanying text (lines 975–976) writes
  `\vec{b}, \vec{x}, \vec{b}', \vec{x}'`. Substituting unprimed $\vec{b}$ in place of $\vec{b}'$
  before setting $b'_i = 0$ evaluates $P(b'_i = 1 \mid \dots)$ rather than $1 - P(b'_i = 1 \mid \dots)$
  whenever the current state has $b_i = 1$, so the two Bernoulli weights fail to sum to $1$.
- **Lean counterexample**:
  - `Papers.arxiv_2511_02093.literalBoolSum_counterexample` (`SymbolicVI.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.sumOutBoolCoord` and
  `Papers.arxiv_2511_02093.regressCase` weight $b'_i = \mathrm{true}$ by $p_i$ and
  $b'_i = \mathrm{false}$ by $1 - p_i$ (matching lines 975–976), with exact analytical Bellman
  equivalence proved in `evalCaseEReal_regressCase`.

---

### 4. Parent-Implication Direction in Inconsistent-Node Criterion (`Section 4.1`, Equation `\eqref{inconsist}`, lines 1270–1276)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 4.1, Definition
  *(Inconsistent node)*, Equation `\eqref{inconsist}`, lines 1270–1276.
- **Note**: While the prose states that a child decision node $F_i^{var}$ is inconsistent if
  it violates any constraint of an ancestor decision node $F_k^{var}$ along a path, Equation
  `\eqref{inconsist}` writes $\phi_i \Rightarrow \phi_k = \mathit{true} \longleftrightarrow F_i^{var} = \text{inconsistent}$.
  In a valid refinement such as root test $x \ge 0$ (`\phi_k`) with high-branch child test $x \ge 1$
  (`\phi_i`), the implication $(x \ge 1) \Rightarrow (x \ge 0)$ holds universally, yet every path in
  the diagram is satisfiable (`x = 2`, `x = 1/2`, `x = -1`) and removing the child node alters the
  represented piecewise function (`eval(2) = 1 ≠ 0 = eval(1/2)`).
- **Lean counterexamples**:
  - `Papers.arxiv_2511_02093.inconsistEqCounterexample_implication` (`XADD.lean`)
  - `Papers.arxiv_2511_02093.inconsistEqCounterexample_consistent` (`XADD.lean`)
  - `Papers.arxiv_2511_02093.eval_inconsistEqCounterexample_differs` (`XADD.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.XADD.HasNoInconsistentNodes` and
  `Papers.arxiv_2511_02093.XADD.pruneInconsistent` test satisfiability (`XPath.IsConsistent`) of
  each branch extension under the accumulated ancestor path constraints, preserving exact evaluation
  semantics (`XADD.eval_pruneInconsistent`).

---

### 5. Boundary Inequalities and Walkthrough Coefficients in Inventory Control (`Section 1`, Equation `\eqref{rew_inv}`, lines 113–132; `Section 3.2`, lines 947–955 and 1072–1105)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 1 Equation
  `\eqref{rew_inv}` (lines 113–118 and 127–132) and Section 3.2 single-item walkthrough (Figure
  `\ref{fig:piecewise_function_recent}` lines 947–955, and lines 1072, 1075, 1088, 1089, 1105).
- **Note**:
  1. Equation `\eqref{rew_inv}` writes weak inequalities on both the infeasible-barrier and
     zero-penalty branches (`x_i \le 0 : -\infty` alongside `x_i \ge 0 : 0`, and
     `\sum_j x_j \ge C : -\infty` alongside `\sum_j x_j \le C : 0`), and Figure
     `\ref{fig:piecewise_function_recent}` similarly overlaps at $x + a = 150$ ($x' = 0$) and
     $x + a = 650$ ($x' = 500$). As confirmed by the closed-form value function in Equation
     `\eqref{eq:vfun_inv}` (lines 158, 163) and line 889 (`x < 0 \vee x > 500 : -\infty`), the
     feasible stock region is the closed interval $[0, C]$; excluding $x' = 0$ strictly would make
     the stage-1 optimal value $V^1(\mathrm{true}, 100) = 90$ (attained at $a = 50$, $x' = 0$)
     unattainable.
  2. In the Section 3.2 symbolic substitution walkthrough (lines 1072–1105), intermediate boundary
     substitutions display rounded floating-point constants `135.00075`, `84.980494`, and
     `-14.99925` in place of the exact rational constants `135`, `85`, and `-15` that lead to the
     exact horizon-2 value function of Equation `\eqref{eq:vfun_inv}`.
- **Lean counterexamples and identities**:
  - `Papers.arxiv_2511_02093.caic_barrier_weak_guards_overlap` (`InventoryControl.lean`)
  - `Papers.arxiv_2511_02093.caic_strict_post_stock_guard_unattained` (`InventoryControl.lean`)
  - `Papers.arxiv_2511_02093.caic_partition_bound_subst_identities` (`InventoryControl.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.caicReward` and
  `Papers.arxiv_2511_02093.multiCAICReward` enforce strict infeasible penalties outside $[0, C]$
  (`x < 0 ∨ C < x`), yielding exact horizon-1 and horizon-2 Bellman value functions
  `caicHMDP_valueIter_one_eq` and `caicHMDP_valueIter_two_eq` matching Equation
  `\eqref{eq:vfun_inv}`.

---

### 6. Prose Reorder Formula for Scarf's `(S, s)` Policy (`Section 1`, line 173 vs. lines 177–185)

- **Source location (`arXiv:2511.02093v1`)**: `ExactSDP-JAIR9.tex`, Section 1, line 173 versus
  lines 177–185.
- **Note**: Line 173 describes Scarf's `(S, s)` reorder rule in prose as ordering
  `S - s - x` units when inventory $x$ falls below $s$, whereas Scarf's order-up-to-level-$S$ rule
  and the displayed optimal policy $\pi^{*,2}(x)$ on lines 181 and 183 order $S - x$ units
  (`300 - x` under high demand with $S = s = 300$, and `200 - x` under low demand with
  $S = s = 200$). When $S = s$ and $0 < x < S$, the prose expression $S - s - x = -x$ is strictly
  negative (infeasible under $a \ge 0$). In addition, line 179 writes $-\infty$ as a sentinel policy
  label outside $[0, 500]$, where every real order quantity $a \in \mathbb{R}$ already yields
  extended-real value $-\infty$ (`⊥`).
- **Lean counterexample**:
  - `Papers.arxiv_2511_02093.scarf_prose_formula_neg_of_pos` (`InventoryControl.lean`)
- **Formalized statement**: `Papers.arxiv_2511_02093.scarfOrder` and
  `Papers.arxiv_2511_02093.caicOrder2` implement the order-up-to-$S$ rule `if x < s then S - x else 0`
  matching lines 181 and 183, proved Bellman-greedy and horizon-2 optimal in
  `caicStagePolicy2_isStageGreedy` and `caicOptimalSeq2_policyReturn_eq`.

## Source & Attribution

- **Title**: *Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and Inventory Control Problems*
- **Author(s)**: Sravani Boddepalli, Prathamesh Kothavale
- **Copyright**: Copyright © 2025 Sravani Boddepalli, Prathamesh Kothavale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02093 (`arXiv:2511.02093v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, symbolic algorithms, closed-form value functions, optimality proofs, and
discretization error bounds are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional open-conjecture
hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2511_02093` and are
exported via `Papers/arxiv_2511_02093.lean`.

- **Analytical and symbolic core (Sections 2–4)**: Factored hybrid-state / hybrid-action MDPs over
  $\{0,1\}^n \times \mathbb{R}^m$ with dependent continuous action parameters, Dirac continuous
  transition measures (`MeasureTheory.Measure.dirac`), extended-real (`EReal`) Bellman operators for
  state-action barrier constraints (`-\infty = \bot`), symbolic case calculus, Dirac $\delta$
  integration, univariate and multivariate continuous action maximization over piecewise affine and
  piecewise quadratic objectives, symbolic dynamic programming regression and value iteration, and
  Extended Algebraic Decision Diagrams (`XADD`) over `MvPolynomial (Fin n) ℝ` (reduction, ordering,
  inconsistency/redundancy pruning, non-canonicity vs. boolean ADD canonicity, binary `Apply`,
  reordering, boolean marginalization, and univariate quadratic root-splitting linearization).
- **Domains and comparative discretization analysis (Sections 1 and 5)**: Single-item and multi-item
  Continuous/Discrete Action Inventory Control (CAIC/DAIC) with exact horizon-1 and horizon-2
  closed-form piecewise-linear value functions, optimality of Scarf's $(S, s)$ policy, and
  exponential $d^K$ discrete action-grid scaling; Nonlinear Continuous-Action Mars Rover with exact
  horizon-1 and horizon-2 piecewise quadratic value functions (support radii $\pm 12$ and $\pm 22$)
  and strict suboptimality of coarse boundary slices; and Two-Reservoir Water Management with exact
  horizon-1 closed-form drain policy, non-myopic horizon-2 interleaving of `no_drain` and `drain` at
  high-downstream / low-upstream levels, and uniform $O(1/N)$ action-grid convergence.
- **Empirical experiments out of mathematical scope**: Empirical wall-clock runtime curves, plotted
  diagram node-count benchmarks, and external LP/MILP/SAT solver implementation details in Sections
  4.1 and 5.2 are outside the scope of mathematical formalization. Statement and formula
  discrepancies in `arXiv:2511.02093v1` (with Lean counterexamples and amended forms) are recorded
  in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2511.02093v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 & Section 5 discretization theory | [`HybridMDP.lean`](Papers/arxiv_2511_02093/HybridMDP.lean) | `HybridState`, `ActionChoice`, `FactoredHMDP`, `IsStochasticHMDP`, `jointBoolProb`, `contTransMeasure`, `bellmanQ`, `bellmanQ_coe_eq_sum_integral`, `bellmanBackup`, `valueIter`, `valueIter_eq_of_succ_eq`, `policyReturn_le_valueIter`, `policyReturn_eq_valueIter_of_isStageGreedy`, `discValueIter_le_valueIter`, `discValueIter_mono_slices`, `compactRealValueIter_sub_discRealValueIter_bounds` |
| Section 3.1 & Section 3.2 Algorithm 3 | [`CaseCalculus.lean`](Papers/arxiv_2511_02093/CaseCalculus.lean) | `CaseBranch`, `CaseStmt`, `IsMutuallyExclusive`, `IsExhaustive`, `evalCaseEReal`, `caseScale`, `caseNeg`, `caseAdd`, `caseSub`, `caseMul`, `casemaxEReal`, `pruneBranches`, `caseRestrict`, `caseSubst`, `diracSubst`, `integral_dirac_evalCase`, `diracCondSubst`, `iSup_evalCaseEReal_casemaxERealList`, `contMaxBranch`, `evalCaseEReal_contMaxAffine_eq_iSup`, `evalCaseEReal_contMaxQuadratic_eq_iSup` |
| Section 3.2 | [`SymbolicVI.lean`](Papers/arxiv_2511_02093/SymbolicVI.lean) | `SymbolicHMDP`, `SymbolicHMDP.toFactoredHMDP`, `primeValue`, `integrateContCoord`, `sumOutBoolCoord`, `regressCase`, `evalCaseEReal_regressCase`, `symbolicVIDiscrete`, `evalCaseEReal_symbolicVIDiscrete`, `policyReturn_symbolicGreedyPolicySeq_eq_valueIter`, `symbolicVIDiscrete_early_convergence`, `symbolicContMaxQuad`, `peelActionParam` |
| Section 4.1 | [`XADD.lean`](Papers/arxiv_2511_02093/XADD.lean) | `XTest`, `XADD`, `XADD.eval`, `XADD.existsUnique_leafPath_holds`, `XADD.mkNode`, `XADD.reduce`, `XADD.IsReduced`, `XADD.IsOrdered`, `XADD.pruneInconsistent`, `XADD.pruneRedundant`, `xadd_non_canonicity_counterexample`, `add_canonical_of_ordered_reduced` |
| Section 4.2 | [`XADDOps.lean`](Papers/arxiv_2511_02093/XADDOps.lean) | `XBinOp`, `XADD.computeResult?`, `XExtVal.computeResult?`, `XADD.apply`, `XADD.isReduced_apply`, `XADD.isOrdered_apply`, `XADD.reorder`, `XADD.marginalizeBool`, `XADD.reduceLinearize`, `XADD.isReduced_reduceLinearize`, `XADD.isLinear_reduceLinearize` |
| Sections 1, 3.2 & 5.2 (CAIC/DAIC) | [`InventoryControl.lean`](Papers/arxiv_2511_02093/InventoryControl.lean) | `caicHMDP`, `caicVal1`, `caicHMDP_valueIter_one_eq`, `caicVal2`, `scarfOrder`, `caicOrder2`, `caicHMDP_valueIter_two_eq`, `caicStagePolicy2_isStageGreedy`, `caicOptimalSeq2_policyReturn_eq`, `continuousOn_toReal_caicVal2`, `multiCAICHMDP`, `card_productOrderGrid`, `daic_valueIter_le_caic`, `daic_strict_gap_single_item` |
| Sections 5.1–5.2 (Nonlinear Mars Rover & Two-Reservoir Management) | [`BenchmarkDomains.lean`](Papers/arxiv_2511_02093/BenchmarkDomains.lean) | `marsRoverHMDP`, `roverVal1Real`, `marsRover_valueIterFrom_one_eq`, `roverVal1Real_pos_iff`, `roverVal2Real`, `marsRover_valueIterFrom_two_eq`, `roverVal2Real_pos_iff`, `marsRover_twoSlice_lt_continuous`, `reservoirHMDP`, `drainFeasible_iff`, `noDrainFeasible_iff`, `reservoirHMDP_valueIter_one_eq`, `reservoirHMDP_valueIter_two_highLow`, `reservoirHMDP_discValueIter_one_approx` |
