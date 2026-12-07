# Uppaal Coshy: Automatic Synthesis of Compact Shields for Hybrid Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations and shield-coarsening algorithms in
`arXiv:2508.16345v1`.

## Formalization Notes

The notes below record two statement/pseudocode discrepancies identified while formalizing
Asger Horn Brorholt, Andreas Holck Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen,
Marius Mikučionis, Christian Schilling, and Andrzej Wąsowski, *"Uppaal Coshy: Automatic Synthesis
of Compact Shields for Hybrid Systems"* (`arXiv:2508.16345v1`). Each item includes the compiled
source location, a mathematical explanation, a Lean counterexample on genuine carriers satisfying
all standing assumptions of the paper, and the amended statement proved in Lean with standard
axioms.

### 1. Initial-Cell Membership Guard in the Most Permissive Shield Formula

- **Source location**: `arXiv:2508.16345v1`, Section 2.3 (`master.tex`, lines 263–267),
  in connection with Section 2.1 (`master.tex`, lines 189–199) and Theorem 1
  (`master.tex`, lines 271–273).
- **Note**: Section 2.1 defines runs and outcomes of a strategy without restricting the
  initial state $s_0 \in S$ (`master.tex:189, 193`), defines a run to be safe with respect to
  $\varphi \subseteq S$ when $s_i \in \varphi$ for all $i \ge 0$ (`master.tex:198`), and defines a
  shield as a nondeterministic strategy all of whose outcomes are safe (`master.tex:199`). In
  Section 2.3, the displayed formula (`master.tex:266`)
  $$\nu_\varphi(C) = \{ a \in A \mid \forall C' \in \mathcal{P}_\gamma^\omega.\ C \xrightarrow{a} C' \implies C' \in \mathcal{C}_\varphi \}$$
  omits the condition $C \in \mathcal{C}_\varphi$ (cf. Appendix A, `master.tex:710, 712`, which
  notes that unsafe cells allow no safe actions). Whenever an unsafe cell
  $C_0 \notin \mathcal{C}_\varphi^0$ admits an action $a \in A$ whose one-step successors all lie
  in a nonempty safe set $\mathcal{C}_\varphi$, the literal formula assigns $a \in \nu_\varphi(C_0)$,
  allowing an infinite outcome starting at $s_0 \in (C_0 \cap S) \setminus \varphi$ that violates
  $s_i \in \varphi$ at $i = 0$.
- **Lean counterexample**: `Papers.arxiv_2508_16345.exists_counterexample_rawPermissiveStrategy_not_isShield`
  (on `Papers.arxiv_2508_16345.rawShieldCounterexampleEMDP` in
  `Papers/arxiv_2508_16345/ShieldSynthesis.lean`), a 1-dimensional continuous EMDP on $S = [0, 2]$
  with $A = \mathrm{Unit}$, $T(s, ())(s') = 2 \cdot \mathbf{1}_{[1, 3/2]}(s')$, safety set
  $\varphi = [1, 2] \subseteq S$, $\omega = 0$, $\gamma = 1$, and nonempty
  $\mathcal{C}_\varphi = \{[1, 2)\}$, proving both `¬ IsCellShield` and `¬ M.IsShield` for
  `rawPermissiveStrategy`.
- **Formalized statement**:
  - For outcomes starting inside $\mathcal{C}_\varphi$, `rawPermissiveStrategy` already preserves
    $\mathcal{C}_\varphi$ for all $i \ge 0$
    (`Papers.arxiv_2508_16345.isSafe_safeCells_of_isCellOutcome_rawPermissiveStrategy`), and
    Theorem 1 (`Papers.arxiv_2508_16345.safety_transfer`) holds as stated for every cell shield
    $\nu$.
  - Gating by $C \in \mathcal{C}_\varphi$ in `Papers.arxiv_2508_16345.mostPermissiveShield`
    agrees with `rawPermissiveStrategy` on $\mathcal{C}_\varphi$, is nonempty on every
    $C \in \mathcal{C}_\varphi$, satisfies `IsCellShield` and `EMDP.IsShield` unconditionally
    (`isCellShield_mostPermissiveShield`, `isShield_inducedStrategy_mostPermissiveShield`), and is
    the pointwise-greatest deadlock-free cell shield
    (`subset_mostPermissiveShield_of_isCellShield_of_isNonBlocking`).

### 2. Candidate Origin, Repair Assignment, and Dimension Exhaustion in Algorithm 1 (`CAAP`)

- **Source location**: `arXiv:2508.16345v1`, Appendix C (Algorithm 1, `master.tex`, lines 769–860;
  specifically lines 804, 823–824, and 860), in connection with Definition 3 (`master.tex`,
  lines 755–758).
- **Note**:
  1. Line 12 of Algorithm 1 (`master.tex:804`) defines the candidate region as
     $R' \gets (p^{\max}, p^{\max} + \Delta'_p)$ rather than
     $R' \gets (p^{\min}, p^{\min} + \Delta'_p)$ (cf. `master.tex:763, 840`), which shifts $R'$ to
     be disjoint from $(p^{\min}, p^{\max})$ whenever $\Delta'_p \ge 0$
     (`Papers.arxiv_2508_16345.disjoint_typoCandidate_of_nonneg`).
  2. Line 20 of Algorithm 1 (`master.tex:824`) updates $\Delta'_p \gets \Delta''_p$ upon a
     successful `Repair` without updating $\Delta_p \gets \Delta''_p$, whereas line 10
     (`master.tex:802`) recomputes $\Delta'_{p_d} \gets \Delta_{p_d} + 1$ from $\Delta_p$ and
     line 25 (`master.tex:840`) forms the output region from $\Delta_p$.
  3. Even with both pseudocode assignments corrected (`caapInnerNoReset`), marking a dimension $d$
     permanently exhausted (`master.tex:814, 827`) when $\Delta_p + e_d$ violates Expansion Rule 3
     (with unsuccessful 1D repair) and subsequently expanding in another dimension $d' \neq d$ can
     resolve the Rule 3 cut, so that at loop exit $\Delta_p + e_d$ satisfies all three rules of
     Definition 2. Thus $\Delta_p$ need not satisfy the single-step maximality condition of
     Definition 3 claimed on `master.tex:860` (*"When all dimensions have been exhausted,
     $\Delta_p$ adheres to Definition 3"*).
- **Lean counterexample**:
  `Papers.arxiv_2508_16345.exists_counterexample_caapInnerNoReset_not_isMaximalExpansionVec`
  (on the 4-leaf 2D decision tree `noResetCounterexampleTree` in
  `Papers/arxiv_2508_16345/CaapAlgorithm.lean`), where testing dimension $0$ before dimension $1$
  from $R_{01} = ((0, 1), (1, 2))$ permanently exhausts dimension $0$ on Rule 3 against
  $R_{\mathrm{right}} = ((1, 0), (2, 3))$, then expands dimension $1$ to $\Delta_p = (1, 2)$, at
  which point incrementing dimension $0$ to $\Delta'_p = (2, 2)$ satisfies all three expansion
  rules.
- **Formalized statement**: Resetting the set of exhausted dimensions whenever $\Delta_p$ strictly
  increases (`Papers.arxiv_2508_16345.caapExpandRegion` in
  `Papers/arxiv_2508_16345/CaapAlgorithm.lean`) preserves termination on every finite bounds table
  and guarantees that the returned expansion vector satisfies `IsMaximalExpansionVec`
  (Definition 3), proved in `Papers.arxiv_2508_16345.caapExpandRegion_isMaximalExpansionVec`.

### 3. Explicit Grid-Domain Hypotheses and Algorithmic Conventions

- **Grid positivity and offset lower bound** (`master.tex`, lines 241–245): For half-open cells
  $\prod_i [\omega_i + p_i \gamma_i, \omega_i + (p_i + 1)\gamma_i)$ with $p \in \mathbb{N}^k$ to
  be nonempty and partition $S$, the paper tacitly requires $\gamma_i > 0$ and $\omega_i \le s_i$
  for all $s \in S$. The formalization states these conditions explicitly as `(hγ : ∀ i, 0 < γ i)`
  and `(hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i)` in `finite_gridCells`, `safety_transfer`, and
  downstream theorems.
- **Zero-based `BoundsTable` indexing** (`maxparts_new.tex`, lines 35, 48, 113): `BoundsTable` and
  `IndexRegion` index grid coordinates in `Fin k → ℤ` using 0-based indices (`0 ≤ pMin` and
  `pMax ≤ size` for `InGrid`), matching the 0-based region notation in `maxparts_new.tex:113`;
  `exampleMatrixBounds_stateAt_zero_two` maps 0-based `![0, 2]` (1-based `(1, 3)` in
  `maxparts_new.tex:35, 48`) to `(0, 3)`.
- **Deterministic tie-breaking and residual Rule 3 checks in `CAAP`** (`master.tex`, lines 766–767,
  801, 818; `maxparts_new.tex`, line 111): `chooseLowestRegion` selects the lexicographically
  minimal region in `P_rem` (`master.tex:766`), `caapExpandRegionLoop` deterministically picks the
  least non-exhausted index in `Fin k` in place of uniform random selection (`master.tex:767, 801`),
  and `caapCoarsenLoop` checks Expansion Rule 3 against the active residual partition `P_rem`
  (since covered regions in `P_fixed` are already disjoint by Rule 2 and partially trimmed regions
  are represented by their residual sub-regions in `P_rem`, preserving `IsValidResidualState` and
  the region-count bound `caapCoarsen_length_le`).

## Source & Attribution

- **Title**: *Uppaal Coshy: Automatic Synthesis of Compact Shields for Hybrid Systems*
- **Author(s)**: Asger Horn Brorholt, Andreas Holck Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian Schilling, Andrzej Wąsowski
- **Copyright**: Copyright © 2025 Asger Horn Brorholt, Andreas Holck Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian Schilling, Andrzej Wąsowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16345 (`arXiv:2508.16345v1`); DOI: https://doi.org/10.1007/978-3-032-09524-4_7; RP 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, algorithms, diagrams, and theorems in Sections 2–4 and
Appendices A–E of `arXiv:2508.16345v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_16345` with zero custom
axioms or imported megatheorems:

- **Euclidean Markov decision processes and partition-based shield synthesis (Section 2 & Appendix A)**:
  compact Euclidean state spaces `EuclideanSpace ℝ (Fin k)` with Lebesgue-normalized transition
  densities, infinite runs, memoryless stochastic and nondeterministic strategies, shielded
  stochastic policy safety, rectangular half-open grids, finiteness of overlapping grid cells,
  finite-step Tarski fixed-point computation of safe cells, safety transfer from the abstract cell
  transition system to the continuous EMDP (Theorem 1), and subdivision monotonicity.
- **Practical synthesis approximations and state-space extensions (Section 3, Appendix B & Appendix D)**:
  systematic $n^k$ cell sampling with open-upper-bound $\varepsilon$-offsets, exactness of
  single-sample and multi-sample checks on cell-uniform (error-location) invariants, reachability
  underapproximation from numerically sound simulations, unbounded state-space handling via the
  absorbing out-of-bounds cell $C_{\mathrm{out}}$ across safety modes, coordinate-projection shield
  lifting and an explicit unsoundness counterexample when omitting a safety-relevant coordinate,
  the state-space transformation commutative diagram (`Graphics/commutative_diagram_cells.tex`), and
  the bouncing-ball mechanical-energy homeomorphism $(p, v) \mapsto (g p + \frac{1}{2} v^2, v)$
  with Lebesgue Jacobian change of variables and pushforward EMDP shield pullback.
- **Axis-aligned decision trees, expansion geometry, and CAAP coarsening (Section 4, Appendix C & Appendix E)**:
  axis-aligned binary decision trees, bounds tables, discrete/continuous hyperrectangular regions,
  an exact geometric characterization of when $R \setminus R'$ is empty or rectangular
  (Expansion Rule 3), maximal expansion vectors (existence, non-uniqueness, and non-convexity),
  1D aggressive repair, full termination and invariant proofs for the repaired `CAAP` algorithm
  (disjointness, exact coverage, non-increase of region count, and pointwise shield equivalence),
  tree reconstruction with partition refinement, and an end-to-end 2D continuous EMDP witness
  demonstrating strict region-count reduction while preserving the shield guarantee.

Empirical Uppaal runtime benchmarks and statistical confidence intervals in Section 5 and concrete
Uppaal query-string tool syntax in Appendix A are empirical software evaluation artifacts outside
the scope of formal theorem proving. Two statement/pseudocode discrepancies in Section 2.3 and
Appendix C, together with explicit grid-domain hypotheses and algorithmic conventions, are
documented in `## Formalization Notes`.

## Module Overview

| Paper section | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 2, Appendix A | `Papers/arxiv_2508_16345/ShieldSynthesis.lean` | `EMDP`, runs, stochastic & nondeterministic strategies, rectangular grids, `finite_gridCells`, `safeCells`, finite-step Tarski stabilization, `safety_transfer` (Theorem 1), `mostPermissiveShield`, 1D counterexample & 2D EMDP witness |
| Section 3, Appendix B, Appendix D | `Papers/arxiv_2508_16345/SamplingAndExtensions.lean` | Systematic $n^k$ sampling (`ncard_cellSamples_eq_pow`), cell-uniform exactness, `simCellReachable` underapproximation, dummy cell $C_{\mathrm{out}}$ (`OutOfBoundsMode`), variable omission soundness & counterexample, `StateSpaceTransform` commutative square, mechanical-energy pushforward `EMDP.mapBouncingBallEnergy` |
| Section 4, Appendix E | `Papers/arxiv_2508_16345/DecisionTreeRegions.lean` | `AxisDecisionTree`, `leafBoxes`, `BoundsTable`, `IndexRegion`, `cells_sdiff_empty_or_rectangular_iff`, `sdiffResidual`, `IsLegalExpansion` (Definition 2) with benchmark checks, `regionsToDecisionTree` equivalence & refinement |
| Appendix C, Section 4 | `Papers/arxiv_2508_16345/CaapAlgorithm.lean` | `IsMaximalExpansionVec` (Definition 3), existence/non-uniqueness/non-convexity, `repairAlongDim`, Algorithm 1 counterexample & repaired `caapExpandRegion` / `caapCoarsen` / `caapCompactTree`, end-to-end `isShield_caapCompactTree_of_gridShield` & 2D strict-reduction witness |
