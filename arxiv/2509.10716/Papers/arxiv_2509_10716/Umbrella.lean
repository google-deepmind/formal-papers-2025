module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10716.BackgroundAndMCBF
public import Papers.arxiv_2509_10716.SortingAndCombinatorialCBF
public import Papers.arxiv_2509_10716.CombinatorialSafety
public import Papers.arxiv_2509_10716.CombinatorialCBFQP
public import Papers.arxiv_2509_10716.SurveillanceAndErrata
public import Papers.arxiv_2509_10716.NestedLogicSafety
public import Papers.arxiv_2509_10716.MultiAgentPatrolling

/-!
# Combinatorial Control Barrier Functions: Nested Boolean and $p$-choose-$r$ Compositions

- **Title**: Combinatorial Control Barrier Functions: Nested Boolean and $p$-choose-$r$
  Compositions of Safety Constraints
- **Authors**: Pio Ong, Haejoon Lee, Tamas G. Molnar, Dimitra Panagou, and Aaron D. Ames
- **Source**: `arXiv:2509.10716v2` (`eess.SY` / `math.OC`), IEEE Control Systems Letters,
  DOI `10.1109/LCSYS.2025.3640191`
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0)

## Scope and Axiom Footprint

This module and its seven submodules formalize all deductive mathematical definitions,
constructions, remarks, examples, propositions, and theorems of `arXiv:2509.10716v2` inside
`namespace Papers.«arxiv-2509.10716»` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Numerical ODE integration plots from Figures 1–3 are not deductive claims, while all
analytical safe-set characterizations, combinatorial counts, Clarke/Dini chain rules, CBF-QP
continuity guarantees, and forward invariance theorems across Sections II–V are formalized and
proved. See `README.md#formalization-notes` for the minor index direction typo $j \ge r$
versus $j \le r$ in Eq. (17) (Theorem 1), which is accompanied by both a full-hypothesis
counterexample for $j > r$ and the sharp repaired proof for $j \le r$.

## Section-to-Module Mapping

1. **`Papers.«arxiv-2509.10716».BackgroundAndMCBF`** (*Section II: Background — Control Barrier
   Functions and Matrix CBFs, Eqs. (1)–(10), Definitions 1–3*):
   - Control-affine systems
     $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})\mathbf{u}$ (Eq. (1)),
     extended class-$\mathcal{K}$ functions (`ODE.IsExtendedClassKOn`, `ODE.IsExtendedClassK`),
     $0$-superlevel safe sets (`ODE.superlevelSafeSet`, Eq. (2)), Lie derivatives (`ODE.lieDeriv`,
     `barrierDeriv`), and scalar CBFs (**Definition 1**, Eq. (3)).
   - Pointwise CBF-QP feasible set and squared-norm objective
     $\|\mathbf{u} - \mathbf{k}_{\rm d}(\mathbf{x})\|^2$ (Eq. (4)), conjunctive (AND) and
     disjunctive (OR) safe sets via $\min_k h_k$ and $\max_k h_k$ (Eqs. (5)–(6)).
   - Matrix Lie derivatives, PSD safe sets $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x})
     \succeq 0\}$ (Eq. (7)), **Definition 2 (Matrix CBF)** via continuous functional calculus
     `cfc α (H x)` (Eq. (8)), and exact reduction of diagonal MCBFs to simultaneous scalar CBF
     conditions.
   - Non-negative-definite safe sets $\mathcal{C} = \{\mathbf{x} \mid \mathbf{H}(\mathbf{x})
     \not\prec 0\} = \{\mathbf{x} \mid \lambda_p(\mathbf{H}(\mathbf{x})) \ge 0\}$ (Eq. (9)),
     **Definition 3 (Indefinite-MCBF)**
     $\dot{\mathbf{H}}(\mathbf{x}, \mathbf{u}) \succ -\alpha(\lambda_p(\mathbf{H}(\mathbf{x})))
     \mathbf{I} - c_\perp(\lambda_p(\mathbf{H}(\mathbf{x}))\mathbf{I} - \mathbf{H}(\mathbf{x}))$
     (Eq. (10)), and exact diagonal reduction to $p$ coupled scalar inequalities.

2. **`Papers.«arxiv-2509.10716».SortingAndCombinatorialCBF`** (*Section III, Part 1: Sorting
   Functions, Example 1, and Definition 4, Eqs. (11)–(16)*):
   - Order-statistic operators $\max^r \{h_k\}_{k=1}^p$ (`maxR`) and $\min^r \{h_k\}_{k=1}^p$
     (`minR`), duality $\max^r \{h_k\}_{k=1}^p = \min^{p-r+1} \{h_k\}_{k=1}^p$ (Eq. (11)),
     exact $p$-choose-$r$ cardinality equivalence `mem_safeSet_maxR_iff`, and OR/AND recovery
     ($r = 1$, $r = p$).
   - **Example 1** (Planar corner, rectangle, and cross safe sets, Eqs. (12)–(14), Fig. 2(a)–(c)):
     exact geometric characterizations and strict inclusion witnesses.
   - Pivot shift $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|$ (`pivotShift`),
     **Definition 4 (Combinatorial CBF)** (Eq. (15)), barrier condition
     `SatisfiesCombinatorialBarrierCondOn` (Eq. (16)), and standard AND reduction when $r = p$.

3. **`Papers.«arxiv-2509.10716».CombinatorialSafety`** (*Section III, Part 2: Theorem 1 Clarke
   Subgradient Chain Rule, Eq. (17), and Forward Invariance*):
   - Active Clarke subgradient convex hull bridged to
     `VariationalAnalysis.clarkeGradSubdiff_kthLargest_eq_convexHull`, trajectory right-Dini and
     classical derivative chain rules (`dini_maxR_comp_sandwich`,
     `deriv_maxR_comp_mem_convexHull_barrierDeriv`), order-statistic differential inequality
     (`orderStatistic_dini_and_deriv_ge_neg_alpha`,
     `ae_differentiableAt_and_deriv_maxR_ge_neg_alpha` for all $j \le r$ via Rademacher's
     theorem), extended class-$\mathcal{K}$ Dini comparison lemma, and **Theorem 1** closed-loop
     forward invariance (`combinatorialSafety_isForwardInvariantOn`).

4. **`Papers.«arxiv-2509.10716».CombinatorialCBFQP`** (*Section III, Part 3: Combinatorial CBF-QP
   Eq. (18), Slater Neighborhood, and Controller Continuity*):
   - Closedness and convexity of `combinatorialQPFeasibleSet`, unique minimum-norm projection
     `combinatorialCBFQP` and `combinatorialCBFQP_spec` (Eq. (18)), openness of the Slater
     neighborhood `combinatorialSlaterSet`, proof of **continuity**
     `continuousOn_combinatorialCBFQP`, and full **Theorem 1** control-invariance package
     `combinatorialSafety_slater_and_cbfQP`.

5. **`Papers.«arxiv-2509.10716».SurveillanceAndErrata`** (*Section III, Part 4: Eq. (17)
   Counterexample, Remark 1, and Example 2 Multi-Agent Surveillance*):
   - Full-hypothesis counterexample `counterexample_thm1_eq17_j_gt_r` refuting Eq. (17) for $j > r$
     at every $t \ge 0$ (`README.md#formalization-notes`).
   - **Remark 1** and **Example 2** (Multi-Agent Circular Surveillance, p. 3, Fig. 1) in general
     spatial dimension $d$ on $\mathbb{R}^{p \cdot d}$ (`surveillanceAgentBarrier`,
     `surveillance_maxR_nonneg_iff`, `isCombinatorialCBF_surveillance`,
     `example2_threeRobot_twoChoose_surveillance_2d`, `_3d`).

6. **`Papers.«arxiv-2509.10716».NestedLogicSafety`** (*Section IV: Nested Logic for Safety
   Constraints, Eqs. (19)–(21), Example 3, Theorem 2, and Remark 2*):
   - Two-level nested CBFs (Eq. (19)), **Example 3** L-shaped region (Eq. (20), Fig. 2(d)) bridged
     to `twoLevelNestedCBF`, $M$-level nested specifications (`NestedLogicTree`, `NestedLevelStep`,
     `NestedLevelTower`, Eq. (21)), right Dini and convex-hull derivative chain rules, **Theorem 2**
     forward invariance and continuous CBF-QP synthesis (`nestedLogicSafety_isForwardInvariantOn`,
     `nestedLogicSafety_slater_and_cbfQP`, `NestedLevelTower.slater_and_cbfQP_topCBF`), and
     **Remark 2** eigenvalue-sorted MCBF composition (`mcbfFirstLevelAnd`, `mcbfFirstLevelOr`).

7. **`Papers.«arxiv-2509.10716».MultiAgentPatrolling`** (*Section V: Multi-Agent Patrolling with
   $N = 11$ Agents and Two Separated L-Shaped Regions, Eqs. (22)–(24), Fig. 3*):
   - Sinusoidal desired trajectory and controller (Eqs. (22)–(23)), tracking-error ODE,
     combinatorial count reduction $5448$ vs. $132$, 3-level patrolling CBF (`patrollingCBF`,
     `patrollingLogicTree`, Eq. (24)) bridged via `patrollingLogicTree_evalFn_eq_patrollingCBF`,
     end-to-end closed-loop safety maintaining $\ge 4$ agents in each L-shape and $\le 3$ outside
     both (`patrolling_endToEnd_safety`), and a concrete separated L-shape non-vacuity witness
     (`patrolling_separated_LShapes_nonvacuous`).
-/

namespace Papers.arxiv_2509_10716

end Papers.arxiv_2509_10716
