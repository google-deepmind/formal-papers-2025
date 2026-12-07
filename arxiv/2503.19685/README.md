# `arxiv-2503.19685` — On Solving the Maximum Flow Problem with Conflict Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Mixed Integer Linear Programming (MILP)
model, combinatorial equivalence and duality properties, illustrative seven-vertex network
optimality, and benchmark density and bound-gap framework from Roberto Montemanni and Derek H.
Smith, *"On Solving the Maximum Flow Problem with Conflict Constraints"* (`arXiv:2503.19685v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Roberto Montemanni and Derek H. Smith, *"On Solving the Maximum Flow Problem with Conflict
Constraints"*, `arXiv:2503.19685v1` (`IEEE-conference-template-062824_Derek.tex`).

The notes below record two typographical discrepancies in compiled formulas of `arXiv:2503.19685v1`,
together with their Lean counterexamples on canonical network carriers satisfying all standing
assumptions of the paper and the corresponding amended statements.

---

### 1. Sink-Node Symbol in Equation `(2)`

1. **Compiled source location (`arXiv:2503.19685v1`)**:
   Section III ("A Mixed Integer Linear Programming Model"), Equation `(2)`
   (`IEEE-conference-template-062824_Derek.tex`, lines 127–131):
   $$\sum_{(j,i) \in A} f_{ji} - \sum_{(i,j) \in A} f_{ij} = \begin{cases} -z & \text{if } i = s \\ +z & \text{if } i = r \\ 0 & \text{otherwise} \end{cases} \qquad i \in V.$$

2. **Mathematical explanation**:
   Throughout Section II (`\label{desc}`, lines 64–69), Figure 1 (`\label{figu}`, lines 79–118), and
   Section III (lines 124 and 137), the network is $G = (V, A)$ with source node $s \in V$ and sink
   node $t \in V$, and $z \in \mathbb{Z}^+_0$ represents the total flow routed from $s$ to $t$. No
   symbol $r$ is introduced in the problem data.
   - If $r \notin V$ so that the condition $i = r$ never holds for any $i \in V$, summing the
     left-hand side $\sum_{(j,i) \in A} f_{ji} - \sum_{(i,j) \in A} f_{ij}$ over all $i \in V$
     telescopes to $0$, forcing $-z = 0$ (hence $z = 0$) for every feasible assignment, even on
     networks admitting strictly positive conflict-free $s$–$t$ flow.
   - If $r \in V$ is any vertex distinct from the sink $t$ (with $s \neq t$), any feasible
     conflict-free $s$–$t$ flow of positive value $z > 0$ has net inflow $+z \neq 0$ at $t$,
     violating the printed constraint at $i = t$, while maximizing $z$ under the printed balance
     equation optimizes $s$–$r$ flow rather than $s$–$t$ flow.

3. **Compiling Lean counterexamples**:
   - In `Papers/arxiv_2503_19685/MILP.lean`:
     - `Papers.arxiv_2503_19685.z_eq_zero_of_missing_sink_branch` and
       `Papers.arxiv_2503_19685.not_exists_missing_sink_branch_eq_maxConflictFlowVal` prove that
       when the $+z$ sink branch is absent on $V$, every balanced assignment forces $z = 0$, which
       cannot match `maxConflictFlowVal` whenever `0 < maxConflictFlowVal G u δ s t`.
     - `Papers.arxiv_2503_19685.ConflictFlow.excessAt_sink_ne_flowBalanceRHS_of_ne` proves that
       for `s ≠ t` and `r ≠ t`, no positive-value feasible $s$–$t$ conflict-free flow satisfies
       `flowBalanceRHS s r cf.val` at `t`.
     - `Papers.arxiv_2503_19685.erratum_sink_discrepancy_summary` instantiates a concrete
       three-vertex loopless network (`erratumDigraph`, `erratumCap`, `erratumConflict`, $s = 0$,
       $t = 2$) with strictly positive integer capacities on every arc and a symmetric, irreflexive
       conflict relation, where the true MFPC optimum is $5$ while the missing-sink equation forces
       $z = 0$ and the misdirected choice $r = 1$ yields MILP maximum at most $2 \neq 5$.
   - In `Papers/arxiv_2503_19685/Figure1.lean`:
     - `Papers.arxiv_2503_19685.fig1_missing_sink_erratum`,
       `Papers.arxiv_2503_19685.fig1_misdirected_sink_erratum`, and
       `Papers.arxiv_2503_19685.fig1_standing_assumptions_and_erratum_summary` verify the same
       phenomenon directly on the paper's seven-vertex, twelve-arc Figure 1 instance (`maxConflictFlowVal = 5`).

4. **Formalized statement**:
   Replacing $i = r$ by $i = t$ in `Papers.arxiv_2503_19685.flowBalanceRHS` and
   `Papers.arxiv_2503_19685.MILPSolution` restores nodal flow conservation from $s$ to $t$ and
   yields exact equivalence between the MILP formulation and the combinatorial MFPC problem
   (`Papers.arxiv_2503_19685.strictIndicatorMILPEquivConflictFlow` and
   `Papers.arxiv_2503_19685.maxMILPVal_eq_maxConflictFlowVal`).

---

### 2. Omitted Division Slashes in Benchmark Density Formulas

1. **Compiled source location (`arXiv:2503.19685v1`)**:
   Section IV-A ("Benchmark Instances"), first and second bullet items after the
   node-count bullet (`IEEE-conference-template-062824_Derek.tex`, lines 153–155):
   - Line 153: *"$p$. the arc density, with $p = mn(n-1)$, where $m$ denotes the number of arcs of
     the graph. Parameter $p$ takes value from the set $\{0.3, 0.4, 0.5, 0.6\}$;"*
   - Lines 154–155: *"$d$, the conflict density, $d = 2wm(m-1)$, with $w$ denoting the number of
     conflicting arc pairs. Parameter $d$ takes value from the set $\{0.3, 0.4, 0.5, 0.6\}$;"*

2. **Mathematical explanation**:
   In the benchmark suite of Şuvak et al. (2020) and Carrabs et al. (2025) cited on lines 148 and
   159, a loopless $n$-vertex directed graph has at most $n(n - 1)$ arcs and $m$ arcs admit at most
   $\binom{m}{2} = m(m - 1)/2$ unordered conflicting arc pairs, so the arc density and conflict
   density are the ratios $p = \frac{m}{n(n-1)}$ and $d = \frac{2w}{m(m-1)}$. In lines 153–154 of
   `arXiv:2503.19685v1`, the division slashes are omitted, printing the products $m n (n - 1)$ and
   $2 w m (m - 1)$. Because $n, m, w \in \mathbb{N}$, both products take integer values for every
   graph and can never belong to $\{0.3, 0.4, 0.5, 0.6\}$.

3. **Compiling Lean counterexamples**:
   In `Papers/arxiv_2503_19685/Benchmarks.lean`:
   - `Papers.arxiv_2503_19685.printedArcDensity_notMem_benchmarkDensities` and
     `Papers.arxiv_2503_19685.printedConflictDensity_notMem_benchmarkDensities` prove that for
     all $n, m, w \in \mathbb{N}$, `printedArcDensity n m ∉ benchmarkDensities` and
     `printedConflictDensity m w ∉ benchmarkDensities`.
   - `Papers.arxiv_2503_19685.suvakWitness_errata_counterexample` constructs an explicit 40-node,
     468-arc, 54,639-conflict loopless MFPC instance (`suvakWitnessDigraph`, `suvakWitnessCap`,
     `suvakWitnessConflictGraph`, `suvakWitnessFlow`) satisfying every standing MFPC and
     Section IV-A benchmark requirement ($n = 40 \in \{40, 50, 60, 70, 80\}$, capacities
     $10 \in [10, 15]$ for setting $I = 1$, symmetric irreflexive conflicts, distinct terminals
     $0 \neq 39$, strictly positive maximum conflict-free flow $\ge 10 > 0$, repaired arc density
     $468 / (40 \cdot 39) = 3/10 \in \{0.3, 0.4, 0.5, 0.6\}$, and repaired conflict density
     $(2 \cdot 54639) / (468 \cdot 467) = 1/2 \in \{0.3, 0.4, 0.5, 0.6\}$), while proving that both
     literal printed expressions lie outside `benchmarkDensities`.

4. **Amended statements**:
   `Papers.arxiv_2503_19685.arcDensity` ($m / (n(n - 1))$) and
   `Papers.arxiv_2503_19685.conflictDensity` ($2w / (m(m - 1))$) formalize the standard density
   ratios on `Digraph` and `SimpleGraph`, with `[0, 1]` bounds (`arcDensity_nonneg`,
   `arcDensity_le_one`, `conflictDensity_nonneg`, `conflictDensity_le_one`), extremal characterizations
   (`arcDensity_bot`, `arcDensity_eq_one_of_complete_loopless`, `conflictDensity_bot`,
   `conflictDensity_top`), and binomial-coefficient equivalence (`conflictDensity_eq_div_choose_two`).

## Source & Attribution

- **Title**: *On Solving the Maximum Flow Problem with Conflict Constraints*
- **Author(s)**: Roberto Montemanni, Derek H. Smith
- **Copyright**: Copyright © 2025 Roberto Montemanni, Derek H. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19685 (`arXiv:2503.19685v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers the full mathematical content of Sections I–IV of
  `arXiv:2503.19685v1`, including the combinatorial Maximum Flow Problem with Conflict Constraints
  (MFPC) on finite directed networks, weak cut duality and empty-conflict Ford–Fulkerson
  specialization, conflict-graph independent-set and active-arc subnetwork reductions, the
  Mixed Integer Linear Programming formulation `(1)`–`(6)` and its exact equivalence with MFPC,
  the seven-vertex, twelve-arc network and optimal conflict-free flow of Figure 1, the 160-instance
  benchmark parameter space and graph/conflict density invariants of Section IV-A, the relative
  percentage bound-gap formulas of Section IV-B, and formal repairs with counterexamples for two
  typographical discrepancies in the preprint.
- **Empirical solver timings**: Section IV-B and Table 1 report experimental wall-clock runtimes
  and heuristic/exact bound logs obtained by running Google OR-Tools CP-SAT 9.12 on external
  160-instance benchmark data files of Şuvak et al. (2020) and Carrabs et al. (2025) (not included
  in the arXiv source). Those empirical solver timings are experimental measurements rather than
  deductive mathematical statements; all mathematical formulas, parameter grids, density ratios,
  and bound-gap characterizations from Section IV are formalized in `Benchmarks.lean`.

## Mathematical Overview

Given a finite directed graph $G = (V, A)$ with source $s \in V$, sink $t \in V$, positive integer
arc capacities $u_{ij} \in \mathbb{N}^+$, and arc conflict neighborhoods $\delta(i, j) \subseteq A$,
the Maximum Flow Problem with Conflict Constraints (MFPC) seeks a feasible integer $s$–$t$ flow $f$
of maximum value such that no two conflicting arcs $(i, j) \in A$ and $(k, l) \in \delta(i, j)$
simultaneously carry strictly positive flow.

In Section III, MFPC is formulated as a Mixed Integer Linear Program introducing integer flow
variables $f_{ij} \ge 0$, binary arc-activation indicators $x_{ij} \in \{0, 1\}$, and total flow
variable $z \ge 0$, maximizing $z$ subject to nodal flow conservation at every $i \in V$,
capacity-activation coupling $f_{ij} \le u_{ij} x_{ij}$, and pairwise conflict exclusion
$x_{ij} + x_{kl} \le 1$ for $(k, l) \in \delta(i, j)$. Every MILP-feasible solution projects to a
feasible conflict-free flow of equal value, and every feasible conflict-free flow lifts via its
strict support indicator $x_{ij} = \mathbf{1}_{f_{ij} > 0}$ to a MILP-feasible solution, establishing
equality between the optimal MILP objective and the optimal MFPC value (`maxMILPVal_eq_maxConflictFlowVal`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.19685v1`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2503_19685.lean` | Re-exports all four paper modules (`Papers.arxiv_2503_19685`). |
| Sections I & II | `Papers/arxiv_2503_19685/Defs.lean` | `Arc`, `arcFlow`, `capAssignment`, `excessAt_eq_sum_incoming_sub_outgoing`, `IsConflictFree`, `ConflictFlow`, `ConflictFlow.exists_isOptimal`, `maxConflictFlowVal`, weak min-cut bound, empty-conflict Ford–Fulkerson specialization, `conflictSimpleGraph` independent-set characterization, and active-arc subnetwork reduction (`maskedCap`). |
| Section II, Figure 1 | `Papers/arxiv_2503_19685/Figure1.lean` | 7-node, 12-arc network `fig1Digraph`, capacities `fig1Cap`, green/blue/red conflict cliques `fig1Conflict` (`7` conflict pairs), feasible routing `fig1OptFlow` of value `5`, universal upper bound `fig1_val_le_five` (`maxConflictFlowVal_fig1 = 5`), classical conflict-free-empty max-flow/min-cut `9` (`5 < 9`), and MILP witness `fig1OptMILP` (`maxMILPVal_fig1 = 5`). |
| Section III (`\label{model}`, Eqs. `(1)`–`(6)`) | `Papers/arxiv_2503_19685/MILP.lean` | `flowBalanceRHS`, `flow_balance_iff_arc_sums`, `MILPSolution`, `MILPSolution.IsStrictIndicator`, `strictIndicatorMILPEquivConflictFlow`, `MILPSolution.fixedIndicatorFlowEquiv`, `maxMILPVal_eq_maxConflictFlowVal`, raw constraint robustness (`IsRawMILPFeasible`, `IsRawMILPOptimal`), and Equation `(2)` sink-label discrepancy analysis. |
| Section IV | `Papers/arxiv_2503_19685/Benchmarks.lean` | Parameter sets (`benchmarkNodeCounts`, `benchmarkDensities`, `benchmarkCapSettings`, `benchmarkCapInterval`, `card_benchmarkParameterGrid = 160`), `arcDensity` and `conflictDensity` on `Digraph` and `SimpleGraph`, 40-node benchmark witness `suvakWitness_errata_counterexample`, and percentage gap formulas `lowerBoundGap`, `upperBoundGap`, `closed_instance_gap_iff`. |

## Mathematical Foundations Reused

All paper-specific declarations reside inside `namespace Papers.arxiv_2503_19685` and build
directly on `Mathlib` and `TauCeti` network-flow and graph-theory structures:
- Directed graphs and integer network flows (`Digraph`, `TauCeti.Assignment`, `TauCeti.excessAt`,
  `TauCeti.arrowSum`, `TauCeti.Flow`, `TauCeti.Flow.wellFounded_val_lt_int`,
  `TauCeti.Flow.exists_val_eq_arrowSum`).
- Undirected conflict graphs, cliques, independent sets, and edge cardinalities (`SimpleGraph`,
  `SimpleGraph.IsIndepSet`, `SimpleGraph.IsNClique`, `SimpleGraph.edgeFinset`).
