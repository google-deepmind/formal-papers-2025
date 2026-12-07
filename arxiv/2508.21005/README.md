# Formalization of `arXiv:2508.21005v2` (Tyagi & Murugesan)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Satyam Tyagi and Ganesh Murugesan,
*"Measuring Ransomware Lateral Movement Susceptibility via Privilege-Weighted Adjacency Matrix
Exponentiation"*, `arXiv:2508.21005v2` (`cs.DM`, `cs.CR`, `math.CO`), verifying every compiled
mathematical definition, construction, metric, bound, lifted model property, worked figure
calculation (Figures 1–14), and counterexample-backed repair in `namespace Papers.arxiv_2508_21005`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external megatheorems or conjecture axioms.

## Source & Attribution

- **Title**: *Measuring Ransomware Lateral Movement Susceptibility via Privilege-Weighted Adjacency Matrix Exponentiation*
- **Author(s)**: Satyam Tyagi, Ganesh Murugesan
- **Copyright**: Copyright © 2025 Satyam Tyagi, Ganesh Murugesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21005 (`arXiv:2508.21005v2`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

- `Digraph V`, `Digraph.Hom` (`Mathlib.Combinatorics.Digraph.Basic`)
- `Digraph.IsLoopless`, `Digraph.IsAcyclic`, `Digraph.Hom.isAcyclic_of_codomain`,
  `Digraph.IsAcyclic.isPath_arrowWalk` (`PaperLib.Combinatorics.Digraph.{Basic,Acyclic}`)
- `Digraph.adjMatrix`, `Digraph.directedCycleTwo`
  (`PaperLib.Combinatorics.Digraph.ExpanderMixing`)
- `TauCeti.ArrowWalk`, `TauCeti.ArrowWalk.IsPath` (`TauCeti.Combinatorics.Digraph.ArrowWalk`,
  `TauCeti.Combinatorics.Network.Walk`)
- `Relation.ReachesExact`, `Relation.ReachesWithin`,
  `Relation.reachesWithin_card_sub_one_iff_reflTransGen`
  (`PaperLib.Computability.Complexity.MiddleStep`)
- `unitInterval` (`Mathlib.Topology.UnitInterval`) and `Matrix` (`Mathlib.Data.Matrix.Basic`)

## Module Structure

- [`Papers.arxiv_2508_21005`](Papers/arxiv_2508_21005/): root export importing all five modules.
- [`BooleanReachability`](Papers/arxiv_2508_21005/BooleanReachability.lean): Boolean matrix union/product (`boolId`,
  `boolMatOr`, `boolMatMul`), powers `boolPow`, cumulative bounded reachability `boolReach`,
  iterative frontier closure `boolReachRec` with `boolReachRec_eq_boolReach` and stabilization,
  walk and simple-path equivalences on `D.adjMatrix Bool`, full transitive closure at `|V| - 1`,
  running 4-node DAG `exampleDigraph` (Figures 1–3), and the counterexample to the Section 3.2
  claim on `boolPow`.
- [`ProbabilisticModel`](Papers/arxiv_2508_21005/ProbabilisticModel.lean): scalar and finset noisy-OR (`probUnion`,
  `probUnionFinset`), pivot-potential matrix `pivotPotential` (`W ≤ A`), probabilistic matrix
  composition `probMatMul` and union `probMatUnion`, conservative max lower bound `probMatMulMax`,
  supremum stopping norm `supNormDiff` and convergence theorem `exists_supNormDiff_probReach_lt`,
  `lms` and `bre` metrics with bounds and monotonicity, boundedness, monotone convergence to
  `probReachLimit`, stopping-test characterization (`probReach_stopping_iff`,
  `probReach_stopping_iff_lt_one`), acyclic truncation and stopping-test stabilization, and
  algebraic-path super-distributivity and closure inequalities.
- [`BoundsAndLifting`](Papers/arxiv_2508_21005/BoundsAndLifting.lean): binary reachability refinement (`(P_K)_{ij} > 0 →
  (R_K)_{ij} = true`, `0 ≤ (P_K)_{ij} ≤ (R_K)_{ij}`), unweighted Boolean-limit recovery
  (`probPower_adjMatrix_real`, `probReach_adjMatrix_real`,
  `probReachLimit_adjMatrix_real_eq_one_iff`, `liftedNodeReach_unit_rates`), Proposition 1
  single-path lower bound generalized to arbitrary directed walks of length `L ≤ K`
  (`walkWeight_le_probReach`, `finWalk_weight_le_probReach`, `arrowWalk_prod_le_probReach`,
  `finWalk_prod_le_probReach`), and service-class node splitting (`LiftedState`, `liftedDigraph`,
  `liftedWeight`, `collapseMatrix`, `liftedNodeReach`) with persistence of boundedness,
  monotonicity, digraph/rate monotonicity, convergence, diagonal unit mass, acyclic limit and
  truncation by `|V| - 1`, acyclic stopping-test stabilization
  (`isAcyclic_liftedNodeReach_stabilizes_of_eq`), binary refinement, single-walk lower bounds
  (`liftedNodeReach_ge_finWalk_prod`), and `LMS_K` / `BRE_K` monotonicity.
- [`RunningExamples`](Papers/arxiv_2508_21005/RunningExamples.lean): exact rational matrices and 2-decimal rounding bounds
  for the base and lifted 4-vertex DAG examples (Figures 4–14), strict 3-hop growth vs.
  stabilization at `K = 3`, strict monotonicity of `lms` and `bre`, utility asymmetry (Section 7.1),
  and the Epic Cache vs. RDP service-class contrast (Section 7.2).
- [`ErrataAndNonCollapse`](Papers/arxiv_2508_21005/ErrataAndNonCollapse.lean): joint non-vacuity witness
  `standing_hypotheses_jointly_inhabited`, counterexamples for the compiled statement
  discrepancies (Sections 3.2, 6.3, 6.4), and both undercounting and overcounting non-collapse
  witnesses (Section 6.7).

## Scope & Formalization Notes

- **Proposition 1 generalization**: Section 6.6 states Proposition 1 for simple paths of length
  `1 ≤ L ≤ K`; `walkWeight_le_probReach`, `finWalk_weight_le_probReach`,
  `arrowWalk_prod_le_probReach`, `finWalk_prod_le_probReach`, and
  `liftedNodeReach_ge_finWalk_prod` prove the bound without requiring injectivity or `1 ≤ L`,
  strictly generalizing the compiled statement to arbitrary directed walks of length `L ≤ K`.
- **Statement discrepancies and repairs**: Five compiled statements and remarks in
  `arXiv:2508.21005v2` require explicit hypotheses or repairs (Boolean power `A^[k]` vs.
  cumulative closure `R_K`, stopping test and `n - 1` truncation on cyclic graphs, the
  algebraic-path fixed-point equality `P = P ⊕ (P ⊗ W)`, and the non-collapse
  undercounting/overcounting distinction in Section 6.7). Each has a concrete counterexample and
  repaired theorem documented in [Formalization Notes](#formalization-notes).
- **Exact rationals vs. rounded display figures**: The paper prints intermediate entries rounded to
  two decimal places (e.g., `0.67`, `0.75`, `0.85`, `LMS_2 ≈ 0.35`, `BRE_2 ≈ 51.06%`).
  `RunningExamples.lean` proves both the exact rational values and explicit rounding-error bounds
  matching every figure entry.
- **Qualitative prose sections**: Sections 1, 2, 6.8 (dense $O(n^3)$ cost note), and 8
  (conclusion/future work) are motivational or engineering context and contain no separate
  mathematical claims beyond the formalized definitions and bounds.

## Formalization Notes

Statement discrepancies observed between the compiled text of Satyam Tyagi and Ganesh Murugesan,
*Measuring Ransomware Lateral Movement Susceptibility via Privilege-Weighted Adjacency Matrix
Exponentiation*, `arXiv:2508.21005v2` (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex`),
and their machine-checked repairs in `Papers.arxiv_2508_21005` (proved under standard Lean axioms
with no `sorry`s):

1. **Boolean matrix power vs. cumulative simple-path reachability (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex:176-179`, Section 3.2)**
   - **Compiled claim (`Claim (standard)`)**: States that for any $i, j$ and $k \ge 1$, $A^{[k]}_{ij} = 1$
     iff there exists a simple path from $i$ to $j$ of length *at most* $k$.
   - **Discrepancy**: Boolean matrix powers $A^{[k]}$ record directed *walks* of *exact* length $k$,
     not simple paths of length $\le k$. On the running 4-vertex DAG (`fig:step1-A`, formalized as
     `Papers.arxiv_2508_21005.exampleDigraph`), the edge $0 \to 1$ is a simple path of length
     $1 \le 2$, yet $(A^{[2]})_{01} = 0$.
   - **Counterexample & repair**: Formalized and refuted in
     `Papers.arxiv_2508_21005.claim_standard_counterexample` and
     `Papers.arxiv_2508_21005.erratum_boolPow_not_iff_le_simplePath`. The exact-length walk
     equivalence for $A^{[k]}$ is proved in
     `Papers.arxiv_2508_21005.boolPow_adjMatrix_eq_true_iff_exists_arrowWalk`, and the simple-path
     equivalence of length $\le K$ holds for the cumulative Boolean closure $R_K$
     (`Papers.arxiv_2508_21005.boolReach_adjMatrix_eq_true_iff_exists_isPath`).

2. **Stopping test $P_{K+1} = P_K$ on cyclic graphs (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex:622-627`, Section 6.3)**
   - **Compiled statement**: States that equality $P_{K+1} = P_K$ signifies stabilization where
     $W_{K+1}$ adds no further mass, noting $(W_{K+1})_{ij} = 0$ wherever $(P_K)_{ij} < 1$.
   - **Discrepancy**: On directed graphs containing cycles, $P_{k+1} = P_k$ can hold even though
     $W_{k+1}$ has positive mass on diagonal entries (where $(P_k)_{ii} = 1$), and subsequent steps
     can propagate that diagonal mass off the diagonal. On the 2-cycle `Digraph.directedCycleTwo`
     with uniform off-diagonal weight $1/2$, $P_2 = P_1$, yet $(W_2)_{00} = 1/4$ and
     $(P_3)_{01} = 9/16 > 1/2 = (P_1)_{01}$.
   - **Counterexample & repair**: Formalized and refuted in
     `Papers.arxiv_2508_21005.erratum_stopping_test_false` and
     `Papers.arxiv_2508_21005.halfWeightTwo_probPower_two_diag_ne_zero`. The entrywise
     off-diagonal characterization is proved in
     `Papers.arxiv_2508_21005.probReach_stopping_imp_power_zero`,
     `Papers.arxiv_2508_21005.probReach_stopping_iff`, and
     `Papers.arxiv_2508_21005.probReach_stopping_iff_lt_one`; exact stabilization from
     $W_{k+1} = 0$ in `Papers.arxiv_2508_21005.probReach_stabilizes_of_power_eq_zero`; and full
     sufficiency of $P_{k+1} = P_k$ on acyclic digraphs with sub-unit weights ($W_{ij} < 1$) in
     `Papers.arxiv_2508_21005.isAcyclic_probReach_stabilizes_of_eq` and (under service-class
     lifting) `Papers.arxiv_2508_21005.isAcyclic_liftedNodeReach_stabilizes_of_eq`.

3. **Truncation bound $K = n - 1$ on general graphs (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex:635-642`, Section 6.3)**
   - **Compiled statement**: Truncates the iterative matrix recurrence at $K = n - 1$ by appealing to
     an informal edge-sharing cycle-exclusion policy.
   - **Discrepancy**: The algebraic matrix recurrence $W_{t+1} = W_t \otimes W$,
     $P_{k+1} = P_k \oplus W_{k+1}$ aggregates over all walks of length $t+1$ rather than excising
     cycles. On the 2-cycle `Digraph.directedCycleTwo` ($n = 2$), $(P_3)_{01} = 9/16 > 1/2 = (P_1)_{01}$,
     so the sequence does not stabilize at $K = n - 1 = 1$.
   - **Counterexample & repair**: Refuted for general loopless digraphs in
     `Papers.arxiv_2508_21005.erratum_cycle_truncation_false`, and proved unconditionally on
     acyclic digraphs (`D.IsAcyclic`) in `Papers.arxiv_2508_21005.isAcyclic_probPower_eq_zero`,
     `Papers.arxiv_2508_21005.isAcyclic_probReach_eq_card_sub_one`,
     `Papers.arxiv_2508_21005.isAcyclic_probReachLimit_eq`, and (under service-class lifting)
     `Papers.arxiv_2508_21005.isAcyclic_liftedNodeReach_eq_card_sub_one` and
     `Papers.arxiv_2508_21005.isAcyclic_liftedNodeReachLimit_eq`.

4. **Algebraic-path fixed-point equation $P = P \oplus (P \otimes W)$ (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex:659`, Section 6.4)**
   - **Compiled statement**: Claims that at stabilization the limit matrix $P$ satisfies
     $P = P \oplus (P \otimes W)$.
   - **Discrepancy**: Because $P_\infty$ has $1$ on the diagonal (from $I$) while $\oplus$ is
     non-idempotent, $P_\infty \otimes W$ contains $I \otimes W = W$, and combining $P_\infty$
     with $P_\infty \otimes W$ via $\oplus$ strictly increases off-diagonal entries in $(0, 1)$.
     On the 2-vertex DAG `oneEdgeDagTwo` ($0 \to 1$ with weight $1/2$), $P_k = P_\infty = P_1$ for
     all $k \ge 1$ with $(P_\infty)_{01} = 1/2$, whereas
     $(P_\infty \oplus (P_\infty \otimes W))_{01} = 3/4 \neq 1/2$.
   - **Counterexample & repair**: Refuted in
     `Papers.arxiv_2508_21005.erratum_fixed_point_eq_false` and
     `Papers.arxiv_2508_21005.oneEdgeWeightTwo_fixed_point_rhs_offDiag`. The sharp closure
     inequalities $P_k \otimes W \le P_{k+1}$, $P_k \le P_k \oplus (P_k \otimes W)$,
     $P_{k+1} \le P_k \oplus (P_k \otimes W)$, and $P_\infty \otimes W \le P_\infty$ are proved in
     `Papers.arxiv_2508_21005.probMatMul_probReach_le_probReach_succ`,
     `Papers.arxiv_2508_21005.probReach_le_probReach_union_mul`,
     `Papers.arxiv_2508_21005.probReach_succ_le_probReach_union_mul`, and
     `Papers.arxiv_2508_21005.probMatMul_probReachLimit_le`.

5. **Intermediate collapse in service-class lifting (`Tyagi_Murugesan_ICRAGT2025_IJDM.tex:1142`, Section 6.7)**
   - **Compiled remark**: States that collapsing lifted transitions back to nodes at intermediate
     steps "would lose that memory and undercount reach."
   - **Formalization note**: Premature node collapse (`collapsedOneHop`) does break equivalence
     with `liftedNodeReach` and strictly undercounts on the paper's 4-vertex lifted example
     (`Papers.arxiv_2508_21005.noncollapse_undercount_example`:
     $1200775 / 1562500 < 1266841 / 1562500$), yet it does not always undercount: on the 3-vertex
     directed path `chainDigraphThree`, intermediate collapse strictly *overcounts* 2-hop reach
     (`Papers.arxiv_2508_21005.noncollapse_overcount_example`: $7 / 16 < 9 / 16$), as witnessed by
     `Papers.arxiv_2508_21005.claim_intermediate_collapse_always_undercounts_false`.
