# Explicit MPC for the Constrained Zonotope Case with Low-Rank Matrix Updates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan S. Mihai, Florin Stoican, Martin Monnigmann, and Bogdan D.
Ciubotaru, *Explicit MPC for the constrained zonotope case with low-rank matrix updates*
(`arXiv:2511.02433v2`).

## Source & Attribution

- **Title**: Explicit MPC for the constrained zonotope case with low-rank matrix updates
- **Authors**: Stefan S. Mihai, Florin Stoican, Martin Monnigmann, Bogdan D. Ciubotaru
- **Copyright**: Copyright © 2025 Stefan S. Mihai, Florin Stoican, Martin Monnigmann, Bogdan D. Ciubotaru (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2511.02433 (`arXiv:2511.02433v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2511_02433/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2511.02433v2`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, corollaries, remarks, algorithms, and core
examples in `arXiv:2511.02433v2` (Sections 2–6) are formalized inside
`namespace Papers.arxiv_2511_02433` on canonical shared carriers (`Matrix.halfspacePolyhedron`,
`Convex.unitBox`, `Convex.CenteredZonotope`, `Convex.ConstrainedZonotope`, `controlTrajectory`,
`Optimization.qpObj`, `Matrix.pinv`, `Equiv.Perm.permMatrix`) and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero
open-conjecture hypotheses:

- **Section 2 (Context and framework)**: Half-space polyhedra $P(A, b)$, bounded polytopes
  (Definition 2.1), polyhedral faces $F(\mathbb{A})$, unit hypercubes and hypercube inequality
  matrices $Y = [I_{\bar{D}} \; -I_{\bar{D}}]^\top$, unconstrained and constrained zonotopes
  $\langle c, G, F, \theta \rangle$ (Definition 2.2), closure of constrained zonotopes under affine
  transformations, Minkowski addition, and set intersection, generator/constraint count growth, and
  the two-dimensional three-generator constrained zonotope example (Example 2.3, Figs. 1a–1b).
- **Section 3 (Constrained zonotope formulation)**: Discrete-time LTI state-space rollout matrices
  $\tilde{A}_{[0:N-1]}$, $\tilde{A}_N$, $\tilde{B}_{[0:N-1]}$, $\tilde{B}_N$, condensed MPC
  quadratic cost $\tilde{Q} \succ 0$ and $\tilde{H}$, Kronecker-stacked stage constraint zonotopes,
  and Lemma 3.1 proving the equivalence between the condensed MPC multi-parametric quadratic program
  and the lifted generator-space formulation in $\xi \in \mathbb{R}^{\bar{D}}$ (in `v2`, Example 3.2
  adds a scalar 1-step geometric illustration of this lifting).
- **Section 4.1 (The critical region and the associated affine law)**: Second-order KKT optimality
  for the rank-deficient lifted Hessian $G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}}$,
  equivalence between the null-space condition $\ker F_{\mathcal{D}} \cap \ker Y_{\mathbb{A}} \cap
  \ker G_{\mathcal{D}} = \{0\}$ and positive definiteness of the reduced Hessian
  $Z_{(\mathbb{A})}^\top G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}} Z_{(\mathbb{A})}$,
  null-space elimination, end-to-end global optimality and strict uniqueness of the affine control
  and generator laws on $\mathrm{CR}_{(\mathbb{A})}$ and $\mathrm{CR}_{(\mathbb{A})}^{\circ}$
  (Proposition 4.1), and the full-rank KKT reduction when $\bar{D} = \bar{n}_c + n_{\mathbb{A}}$
  (Corollary 4.2).
- **Section 4.2 (Iterative updates)**: Iterative null-space intersection update
  $Z_{(\bar{\mathbb{A}})} = Z_{(\mathbb{A})} \mathrm{null}(Y_i Z_{(\mathbb{A})})$ (Lemma 4.3),
  sparse hyperplane kernel basis matrix $V \in \mathbb{R}^{n \times (n-1)}$ (Lemma 4.4), end-to-end
  rank-two permuted Woodbury inverse update for $K_{(\bar{\mathbb{A}})}^{-1}$ (Proposition 4.5,
  Fig. 3), its $2 \times 2$ capacitance matrix invertibility test (Remark 4.7; Remark 4.6 in `v2`
  notes the contrast with online polyhedral KKT updates), Greville's permuted column-append
  Moore–Penrose pseudoinverse update for $T_{(\bar{\mathbb{A}})}^+$ (Remark 4.8, extracted to
  `PaperLib/LinearAlgebra/Matrix/PermutedGrevilleUpdate.lean`), and the reduced polyhedral
  active-set quick check (Proposition 4.9).
- **Section 5 (Explicit MPC algorithm)**: Logical active-set XOR operator $\veebar$, pairwise
  mutual exclusivity of opposite hypercube facet constraints, unconstrained generator index set
  $\mathbb{S}_{(\mathbb{A})}$, candidate child generation and finiteness bound $3^{\bar{D}}$ for
  Algorithm 1, and end-to-end soundness of the recursive critical-region update step in Algorithm 2.
- **Section 6 (Numerical simulation)**: The four-state two-input benchmark LTI system, weighting
  matrices $Q = S = I_4$ and $R = 0.1 I_2$, positive definiteness of the condensed MPC Hessian,
  state and input constraint zonotopes, nonemptiness of the benchmark feasible domain, and a joint
  non-vacuity theorem verifying all hypotheses of Proposition 4.1 on a concrete rank-deficient
  lifted system with nontrivial null space (the expanded `v2` empirical MATLAB runtime, thread
  scaling, region-count, and solver-profiling benchmarks in Section 6 and the appendices are
  experimental benchmarks rather than formal theorems).

## Section-to-Module Mapping

| Paper section | Module | Main declarations |
| :--- | :--- | :--- |
| Section 2 (Defs. 2.1–2.2, Eqs. (1)–(8), Example 2.3) | `Papers/arxiv_2511_02433/PolyhedraAndZonotopes.lean` | `Papers.arxiv_2511_02433.IsHalfspacePolytope`, `Papers.arxiv_2511_02433.halfspaceFace`, `Papers.arxiv_2511_02433.hypercubeMatrix`, `Papers.arxiv_2511_02433.czAffineMap`, `Papers.arxiv_2511_02433.toSet_czAffineMap`, `Papers.arxiv_2511_02433.constrainedZonotope_minkowskiSum`, `Papers.arxiv_2511_02433.constrainedZonotope_inter`, `Papers.arxiv_2511_02433.toSet_czAffinePreimageInter`, `Papers.arxiv_2511_02433.example4CZ_ssubset_example4Zono` |
| Section 3 (Eqs. (9)–(26), Lemma 3.1) | `Papers/arxiv_2511_02433/ConstrainedZonotope.lean` | `Papers.arxiv_2511_02433.mpcRollout_stage`, `Papers.arxiv_2511_02433.mpcRollout_terminal`, `Papers.arxiv_2511_02433.mpcCondensedQ_posDef`, `Papers.arxiv_2511_02433.isMinOn_mpcCost_iff_isMinOn_mpqpObj`, `Papers.arxiv_2511_02433.mem_centeredZonotope_kron`, `Papers.arxiv_2511_02433.czTheta2D`, `Papers.arxiv_2511_02433.mem_czMpcFeasibleSet_iff`, `Papers.arxiv_2511_02433.mpqpObj_subst_czGenerator`, `Papers.arxiv_2511_02433.isMinOn_mpqpObj_iff_exists_czGenerator`, `Papers.arxiv_2511_02433.isMinOn_mpqpObj_iff_exists_isQPPrimalOpt` |
| Section 4.1 (Proposition 4.1, Corollary 4.2, Eqs. (28)–(50)) | `Papers/arxiv_2511_02433/CriticalRegion.lean` | `Papers.arxiv_2511_02433.czMatrixT`, `Papers.arxiv_2511_02433.czMatrixK`, `Papers.arxiv_2511_02433.czMatrixS`, `Papers.arxiv_2511_02433.czVecs`, `Papers.arxiv_2511_02433.czOptInputLaw`, `Papers.arxiv_2511_02433.czCriticalRegion`, `Papers.arxiv_2511_02433.secondOrderCond_iff_ker_inter_eq_bot`, `Papers.arxiv_2511_02433.posDef_reducedHessian_iff`, `Papers.arxiv_2511_02433.isMinOn_mpqpObj_of_mem_czCriticalRegion`, `Papers.arxiv_2511_02433.eq_czOptGenLaw_of_mem_czCriticalRegionStrict`, `Papers.arxiv_2511_02433.czFullKKTEq_iff_reduced`, `Papers.arxiv_2511_02433.isMinOn_mpqpObj_of_mem_czCriticalRegionReduced` |
| Section 4.2 (Lemmas 4.3–4.4, Proposition 4.5, Remarks 4.7–4.8, Eqs. (61)–(66)) | `Papers/arxiv_2511_02433/MatrixUpdates.lean`, `PaperLib/LinearAlgebra/Matrix/PermutedGrevilleUpdate.lean` | `Papers.arxiv_2511_02433.range_mul_eq_ker_inter_of_range_eq_ker`, `Papers.arxiv_2511_02433.sparseKernelMatrix`, `Papers.arxiv_2511_02433.dotProduct_eq_zero_iff_exists_sparseKernelMatrix`, `Papers.arxiv_2511_02433.linearIndependent_cols_sparseKernelMatrix`, `Papers.arxiv_2511_02433.kktSquareMatrix_appendRow_eq`, `Papers.arxiv_2511_02433.isUnit_kktSquareMatrix_appendRow_iff`, `Papers.arxiv_2511_02433.inv_kktSquareMatrix_appendRow`, `Matrix.pinv_fromCols_replicateCol_mul_permMatrix`, `Matrix.permMatrix_cycleLastTo_eq_sum`, `Papers.arxiv_2511_02433.pinv_czMatrixT_insert_fin` |
| Section 4.2 (Proposition 4.9, Eqs. (67)–(68)) | `Papers/arxiv_2511_02433/QuickCheck.lean` | `Papers.arxiv_2511_02433.czReducedActiveSet`, `Papers.arxiv_2511_02433.czQuickCheckCond`, `Papers.arxiv_2511_02433.convex_czCriticalRegionStrict`, `Papers.arxiv_2511_02433.czReducedActiveSet_nonempty_of_strictCriticalRegion`, `Papers.arxiv_2511_02433.czQuickCheckCond_nonvacuous`, `Papers.arxiv_2511_02433.czQuickCheck_erratum_counterexample` |
| Section 5 (Algorithms 1–2, Eqs. (69)–(70)) | `Papers/arxiv_2511_02433/Algorithm.lean` | `Papers.arxiv_2511_02433.czBitXor`, `Papers.arxiv_2511_02433.czHyperPairDisjoint`, `Papers.arxiv_2511_02433.czUnconstrainedCoords`, `Papers.arxiv_2511_02433.mem_czCandidateChildren_spec`, `Papers.arxiv_2511_02433.mem_czCandidateChildren_iff`, `Papers.arxiv_2511_02433.ncard_validIndicators_le`, `Papers.arxiv_2511_02433.czGrevilleStepFromPinvTol`, `Papers.arxiv_2511_02433.czMatrixSpectrum`, `Papers.arxiv_2511_02433.czMinEigenvalueMod`, `Papers.arxiv_2511_02433.czRecursiveStep`, `Papers.arxiv_2511_02433.czRecursiveStep_sound_tol`, `Papers.arxiv_2511_02433.czRecursiveStep_sound` |
| Section 6 (Eq. (71), benchmark & joint non-vacuity) | `Papers/arxiv_2511_02433/ConstrainedZonotope.lean`, `Papers/arxiv_2511_02433/Algorithm.lean` | `Papers.arxiv_2511_02433.simMatrixA`, `Papers.arxiv_2511_02433.simMatrixB`, `Papers.arxiv_2511_02433.simCondensedQ_posDef`, `Papers.arxiv_2511_02433.zero_mem_simBenchmark_czMpcFeasibleSet`, `Papers.arxiv_2511_02433.czProposition6_nonvacuous` |

## Formalization Notes

Three minor, repairable formula and hypothesis discrepancies in `arXiv:2511.02433v2` were identified
during formalization; each is accompanied by a compiling counterexample under standard Lean axioms,
a repaired or genuine theorem statement, and all downstream proofs:

1. **Sign of $\tilde{A}_{[0:N]}$ in $\theta_{2,\mathcal{D}}$ (Lemma 3.1, Equations (18b) and (19),
   `arXiv:2511.02433v2`)**:
   Equation (18b) writes the lifted equality constraint as
   $F_{\mathcal{D}} \xi - \theta_{1,\mathcal{D}} - \theta_{2,\mathcal{D}} x_0 = \mathbf{0}$,
   while Equation (19) prints $\theta_{2,\mathcal{D}} = [\tilde{A}_{[0:N]}^\top \; \mathbf{0}^\top]^\top$.
   In the proof of Lemma 3.1, eliminating the state trajectory places $-\tilde{A}_{[0:N]} x_0$
   on the right-hand side, so matching $F_{\mathcal{D}} \xi = \theta_{1,\mathcal{D}} + \theta_{2,\mathcal{D}} x_0$
   requires $-\tilde{A}_{[0:N]}$ in the top block.
   - Counterexample: `Papers.arxiv_2511_02433.czTheta2DPrinted_sign_erratum_counterexample`
     (1-step scalar system with $A_d = B_d = Q = S = R = [1]$, $\mathcal{X} = [0, 2]$,
     $\mathcal{U} = [-1, 1]$, $\mathcal{T} = [-2, 2]$, $x_0 = 2 \in \mathcal{X}$, $u_0 = -1 \in \mathcal{U}$,
     which is MPC-feasible whereas `czTheta2DPrinted` yields no admissible $\xi$).
   - Repair & downstream proofs: `Papers.arxiv_2511_02433.czTheta2D`,
     `Papers.arxiv_2511_02433.mem_czMpcFeasibleSet_iff`, and
     `Papers.arxiv_2511_02433.isMinOn_mpqpObj_iff_exists_czGenerator`.

2. **Placement of $c_{\mathcal{D}}$ in the dual offset $s_{(\mathbb{A})}$ (Proposition 4.1,
   Equation (44), `arXiv:2511.02433v2`)**:
   Equation (44) prints $s_{(\mathbb{A})} = -T_{(\mathbb{A})}^+ G_{\mathcal{D}}^\top \tilde{Q}
   G_{\mathcal{D}} K_{(\mathbb{A})}^{-1} \kappa_{1,(\mathbb{A})} c_{\mathcal{D}}$, multiplying
   $c_{\mathcal{D}}$ on the right. From KKT stationarity (Equation (46a)), the constant
   dual offset must add $c_{\mathcal{D}}$ inside the parentheses:
   $s_{(\mathbb{A})} = -T_{(\mathbb{A})}^+ G_{\mathcal{D}}^\top \tilde{Q}
   (G_{\mathcal{D}} K_{(\mathbb{A})}^{-1} \kappa_{1,(\mathbb{A})} + c_{\mathcal{D}})$.
   - Counterexample: `Papers.arxiv_2511_02433.czVecsPrintedScalar_erratum_counterexample`
     (scalar case $Nm = 1$ with $\tilde{Q} = G_{\mathcal{D}} = F_{\mathcal{D}} = [1]$,
     $\tilde{H} = \theta_{2,\mathcal{D}} = [0]$, $c_{\mathcal{D}} = [2]$, $\theta_{1,\mathcal{D}} = [1]$,
     $\mathbb{A} = \emptyset$, $x_0 = 0$, where stationarity uniquely gives $\lambda^\star = -3$,
     agreeing with `czVecs` and differing from `czVecsPrintedScalar` ($-2$)).
   - Repair & downstream proofs: `Papers.arxiv_2511_02433.czVecs`,
     `Papers.arxiv_2511_02433.czDualLaw_eq_of_stationarity`, and
     `Papers.arxiv_2511_02433.isMinOn_mpqpObj_of_mem_czCriticalRegion`.

3. **Unqualified reduced active-set quick check (Proposition 4.9, Equations (67)–(68),
   `arXiv:2511.02433v2`)**:
   Proposition 4.9 states that for $\bar{\mathbb{A}} = \mathbb{A} \cup \{i\}$ with
   $\mathrm{CR}_{(\mathbb{A})} \neq \emptyset$, failure of
   $\exists j,\; \bar{\mathbb{A}}_{\mathrm{red}} = \mathbb{A}_{\mathrm{red}} \cup \{j\}$ implies
   $\mathrm{CR}_{(\bar{\mathbb{A}})} = \emptyset$. As noted in the surrounding text
   (*"not all faces of $\xi$ map to faces of $u$"*), activating a lifted generator bound whose
   projected input stays in the strict interior of $P(A, b + F x_0)$ can leave both
   $\mathbb{A}_{\mathrm{red}}$ and $\bar{\mathbb{A}}_{\mathrm{red}}$ empty while both critical
   regions are nonempty.
   - Counterexample: `Papers.arxiv_2511_02433.czQuickCheck_erratum_counterexample`
     (3-generator, 1-equality-constraint lifted constrained-zonotope mpQP with
     $G_{\mathcal{D}} = [1/2, 1/2, 0]$, $F_{\mathcal{D}} = [1, -1, 1]$,
     $\theta_{1,\mathcal{D}} = 0$, $\theta_{2,\mathcal{D}} = 0$, $\tilde{Q} = [1]$,
     $\tilde{H} = [-1]$, $c_{\mathcal{D}} = 0$, projecting identically onto the polyhedron
     $[-1, 1]$, with $\mathbb{A} = \{\mathrm{Sum.inl}\; 2\}$ and
     $\bar{\mathbb{A}} = \mathbb{A} \cup \{\mathrm{Sum.inr}\; 0\}$, where both
     $\mathrm{CR}_{(\mathbb{A})}$ and $\mathrm{CR}_{(\bar{\mathbb{A}})}$ are nonempty while
     $\mathbb{A}_{\mathrm{red}} = \bar{\mathbb{A}}_{\mathrm{red}} = \emptyset$).
   - Genuine KKT facet necessity & non-vacuity witness:
     `Papers.arxiv_2511_02433.czReducedActiveSet_nonempty_of_strictCriticalRegion` proves from
     strict convexity ($\tilde{Q} \succ 0$), exact polyhedral projection, null-space basis, and
     LICQ that whenever $\bar{\mathbb{A}} \neq \emptyset$ and
     $\mathrm{CR}_{(\bar{\mathbb{A}})}^{\circ} \neq \emptyset$, the reduced polyhedral active set
     $\bar{\mathbb{A}}_{\mathrm{red}}$ on $\mathrm{CR}_{(\bar{\mathbb{A}})}^{\circ}$ is nonempty;
     `Papers.arxiv_2511_02433.czQuickCheckCond_nonvacuous` exhibits a concrete full-dimensional
     adjacent parent-to-child transition satisfying all Proposition 4.1 hypotheses and
     `czQuickCheckCond`.

4. **Tolerance guards and capacitance factor notation in Algorithm 2 & Remark 4.8 (`main.tex:941–944, 1049–1050`)**:
   - **Algorithm 2, Step 10 (`main.tex:1050`)**: The text in Step 9 writes *"Determine matrices $U, V$ as in (63)"* (where Equation (63) defines $U$ and $W$) and Step 10 tests $\min_{\lambda \in \Lambda(I_2 + V K_{(\mathbb{A})}^{-1} U)} |\lambda| > \varepsilon$; `czRecursiveStep` faithfully uses `Wmat` ($W$ from Equation (63)) and checks `ε < czMinEigenvalueMod cap` via `czMatrixSpectrum`. In `czRecursiveStep_sound_tol`, the standing hypothesis `0 ≤ ε` guarantees nonsingularity of `cap` whenever `ε < czMinEigenvalueMod cap`.
   - **Remark 4.8 & Algorithm 2, Step 8 (`main.tex:941–944, 1048`)**: `czGrevilleStepFromPinvTol` implements the tolerance-thresholded Greville update branching on $\sqrt{c^\top c} > \varepsilon$, and `czRecursiveStep` uses `czGrevilleStepFromPinvTol` directly (`czGrevilleStepFromPinv` is the exact `ε = 0` specialization, `czGrevilleStepFromPinvTol_zero`). Whenever $0 < \sqrt{c^\top c} \le \varepsilon$, the regularized branch yields a numerical approximation rather than the exact Moore–Penrose pseudoinverse; accordingly, `czRecursiveStep_sound_tol` establishes exact `TpinvAbar = (czMatrixT FD YAbar).pinv` under `c = 0 ∨ ε < √(cᵀ c)`, while `czRecursiveStep_sound` proves all invariants unconditionally at `ε = 0`.
