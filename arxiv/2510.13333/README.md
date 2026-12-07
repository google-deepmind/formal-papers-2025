# An Augmented Lagrangian Method on GPU for Security-Constrained AC Optimal Power Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, complementarity equivalences, MPCC
stationarity and degeneracy theory, Algorithm NCL augmented Lagrangian subproblem analysis and
limit theorems, and interior-point Newton Schur condensation and Signed Cholesky structure in
Sections II–IV and Section V-B of `arXiv:2510.13333v1`.

## Source & Attribution

- **Title**: An Augmented Lagrangian Method on GPU for Security-Constrained AC Optimal Power Flow
- **Author(s)**: François Pacaud, Armin Nurkanović, Anton Pozharskiy, Alexis Montoison, and Sungho Shin
- **Copyright**: Copyright © 2025 François Pacaud, Armin Nurkanović, Anton Pozharskiy, Alexis Montoison, and Sungho Shin (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2510.13333](https://arxiv.org/abs/2510.13333) (`arXiv:2510.13333v1`, submitted 2025-10-15; staged LaTeX source `arxiv.tex`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties under Section 5 of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_13333.lean` and `Papers/arxiv_2510_13333/*.lean`) and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated, formalized, and mechanically verified in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

- **Formalized mathematical content (Sections II–IV and Section V-B)**:
  - **Core carriers (`Defs.lean`)**: complementarity relations $0 \le a \perp b \ge 0$
    (`SCOPF.Complements`, `SCOPF.VecComplements`), concrete polar AC transmission network and
    base/contingency state and control structures (`SCOPF.ACNetwork`, `SCOPF.BaseState`,
    `SCOPF.BaseControl`, `SCOPF.ContState`, `SCOPF.ContControl`, `SCOPF.CoordProblem`),
    partitioned Euclidean MPCC carrier and relaxed NLP index types (`MPCC.VarSpace`,
    `MPCC.VerticalMPCC`, `RelaxedEqIdx`, `RelaxedIneqIdx`), and the 9-component interior-point
    Newton direction and residual carriers (`NCL.NewtonStep9`, `NCL.BarrierResiduals`).
  - **Polar AC power flow & `Optimization.ACPowerFlow` bridge (`PowerFlow.lean`)**: polar AC
    nodal active and reactive power-balance equations (`Real.cos`, `Real.sin`), assembly into
    `CoordProblem` (`ACNetwork.toCoordProblem`), and exact complex-admittance bridge to
    `PaperLib.Optimization.ACPowerFlow.Basic` (`Optimization.ACPowerFlow.ACNetwork`,
    `nodalOutActivePower_polarComplexVoltage`, `nodalOutReactivePower_polarComplexVoltage`,
    `isPolarBaseFeasible_iff_isPowerBalance`).
  - **Section II, Section III-A slack lifting, & Section V-B (`Recourse.lean`)**: exact scalar and
    vector equivalences between the nonsmooth AGC droop clipping law Eq. `(1)` and its
    complementarity system Eq. `(2)` (with closed-form multiplier uniqueness when
    $\underline{p}_g < \overline{p}_g$ and non-uniqueness sharpness at
    $\underline{p}_g = \overline{p}_g$); PV/PQ voltage control switching Eq. `(3)` and its exact
    three-regime trichotomy (`exists_isPVPQComplementarity_iff`); single-contingency screening
    Eq. `(5)` (`exists_recourse_isFeasible_iff`), structurally infeasible and conflicting
    contingencies (`IsStructurallyInfeasible`, `AreConflictingContingencies`), and exact
    slack-variable vertical MPCC lifting of Eq. `(4)` to Eq. `(6)` (`CoordProblem.toVerticalMPCC`,
    `exists_isFeasible_toVerticalMPCC_iff`, `isMin_toVerticalMPCC_iff`,
    `isLocalMinOn_toVerticalMPCC_iff`).
  - **Section III-A foundations & MFCQ degeneracy (`MPCCBasic.lean`)**: vertical MPCC Eq. `(6)`
    on `EuclideanSpace ℝ (ι₀ ⊕ (ιₚ ⊕ ιₚ))`, MPCC and NLP Lagrangians Eqs. `(7)` and `(9)`
    (`fderiv_mpccLagrangian`, `nlpLagrangian_eq_toNLP_lagrangian`), equivalent NLP Eq. `(8)`
    (`toNLP_feasibleSet_eq`) and general MPEC (`toMPEC`), empty interior and empty relative
    (intrinsic) interior of $\Omega$ (`interior_feasibleSet_eq_empty`,
    `intrinsicInterior_feasibleSet_eq_empty`), universal failure of MFCQ (`not_hasMFCQ_toNLP`) at
    every feasible point, and unbounded NLP KKT multiplier rays and norms
    (`isKKTPoint_toNLP_shift_ray`, `exists_isKKTPoint_toNLP_norm_gt`).
  - **Section III-B–C stationarity, MPCC-LICQ & relaxations (`MPCC.lean`)**: biactive index
    partition Eq. `(10)`, strong stationarity Eq. `(11)` and its exact equivalence with KKT
    stationarity of the Scheel–Scholtes relaxed NLP (`relaxedNLP`), first-order necessity and
    multiplier uniqueness under MPCC-LICQ (`isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ`,
    `unique_multipliers_of_hasMPCCLICQ`), Scholtes relaxation intersection and sequential limit
    recovery (`iInter_scholtesFeasibleSet_eq`, `isFeasible_of_tendsto_scholtesFeasibleSet`), and
    $\ell_1$-exact penalty strong stationarity under MPCC-LICQ
    (`isStronglyStationary_of_isLocalMinOn_l1Penalty_hasMPCCLICQ`).
  - **Section IV-A & V-B subproblem, classical AL & feasibility fallback (`NCLSubproblem.lean`)**:
    NCL augmented Lagrangian subproblem Eq. `(12)`, unconditional subproblem feasibility
    (`exists_isSubproblemFeasible`), exact global and local optimality equivalence with the
    classical Powell–Hestenes–Rockafellar augmented Lagrangian
    (`isMinOn_nclSubproblem_iff_classicalAugLag`, `isLocalMinOn_nclSubproblem_iff_classicalAugLag`),
    and feasibility problem Eq. `(13)` (`feasibilityNLP`) with exact infeasibility detection and
    global-minimizer fallback as $\rho_n \to +\infty$ (`isMin_feasibility_of_tendsto_nclMin_atTop`).
  - **Section IV-B KKT, ALM limit & barrier complementarity (`NCL.lean`)**: subproblem and
    feasibility KKT systems (`isSubproblemKKT_iff_isKKTPoint_subproblemNLP`,
    `isFeasibilityKKT_of_tendsto_subproblemKKT_atTop`) with zero-residual recovery of both NLP
    Eq. `(8)` KKT stationarity and strong stationarity, ALM/NCL limit strong stationarity under
    MPCC-LICQ and bounded $\nu_0$ (including bounded subsequence,
    `isStronglyStationary_of_tendsto_subproblemKKT_bounded_subseq_hasMPCCLICQ`), and central-path
    barrier complementarity Eq. `(15)` limit as $\mu \to 0$.
  - **Section IV-B Newton system & Signed Cholesky (`NewtonSystem.lean`)**: full 9-block
    linearized primal-dual barrier-KKT system (`IsFullLinearizedNewton`) and exact Schur
    condensation to the $2 \times 2$ symmetric indefinite Newton matrix Eq. `(16)` (`newtonMatrix`)
    with vector step recovery (`isFullLinearizedNewton_iff_newtonMatrix`), strict positive
    definiteness of $C$, biactive row vanishing and rank drop of $B$, singularity of the
    unregularized ($C = 0$) saddle system, interior-point nonsingularity and unique solvability
    under positive definite $A$ (plus a junk-free biactive boundary-limit theorem), pivoting-free
    Signed Cholesky factorizations $L J_{\mathrm{sign}} L^\top$
    (`exists_signedCholesky_stabilizedSaddleMatrix`, `exists_signedCholesky_newtonMatrix`), and
    ambient indefiniteness vs. $\ker B$ vanishing and reduced-Hessian positive definiteness under
    strict complementarity (`reducedHessian_posDef_of_strictComplementarity`).
  - **Intended-domain witnesses (`Witnesses.lean`, `AsymptoticWitnesses.lean`)**: concrete
    2-bus, 2-generator, 2-contingency polar `ACNetwork` witness with active droop clipping and PV/PQ
    switching lifted end-to-end to `CoordProblem` and `MPCC.VerticalMPCC`; structurally infeasible
    and conflicting polar `ACNetwork` witnesses; a 3-complementarity-pair strongly stationary MPCC
    witness satisfying `HasMPCCLICQ` with nonempty $\mathcal{I}_{+0}, \mathcal{I}_{0+}, \mathcal{I}_{00}$;
    strictly interior + junk-free biactive limit Signed Cholesky witnesses; a `Fin 2 × Fin 2 × Fin 2`
    infeasible NCL feasibility-fallback sequence witness (`exists_infeasible_ncl_feasibility_limit_witness`);
    a `Fin 1 × Fin 3 × Fin 1` biactive KKT-sequence strong-stationarity witness under `HasMPCCLICQ`
    (`exists_biactive_subproblemKKT_seq_strongStationarity_witness`); a `Fin 2 × Fin 2` barrier
    limit sequence witness (`exists_barrierComplementarity_limit_seq_witness`); and a `Fin 1 × Fin 2`
    strict-complementarity reduced-Hessian positive-definiteness witness
    (`exists_reducedHessian_posDef_strictComplementarity_witness`).
- **Outside formalization scope**: Empirical Julia / ExaModels / MadNLP / MadNCL / Artelys Knitro /
  NVIDIA cuDSS / HSL MA57 numerical experiments and timing tables on MATPOWER power networks in
  Section V (Tables I–III and Figures 1–2), narrative commentary in Sections I and VI, and full
  outer-loop iterate-generation dynamics in background convergence literature surveyed without
  proof in Sections III-C and IV-A (Scholtes 2001, Ralph–Wright 2004, Izmailov–Solodov–Uskov 2012,
  Chiche–Gilbert 2016; the first-order MPCC-LICQ necessity, $\ell_1$-penalty stationarity, and
  ALM/NCL KKT-limit strong-stationarity theorems themselves are proved in `MPCC.lean` and
  `NCL.lean`).

## Section-to-Module Map

| Paper Section | Content | Lean Module |
| :--- | :--- | :--- |
| §II–IV | Core carriers (`ACNetwork`, `CoordProblem`, `VerticalMPCC`, `NewtonStep9`) | `Papers/arxiv_2510_13333/Defs.lean` |
| §II-B | Polar AC power-flow equations, `toCoordProblem`, `Optimization.ACPowerFlow` bridge | `Papers/arxiv_2510_13333/PowerFlow.lean` |
| §II-A–II-B, §III-A, §V-B | Eqs. `(1)`–`(6)`: droop, PV/PQ switching, screening, slack lifting to MPCC, infeasibility | `Papers/arxiv_2510_13333/Recourse.lean` |
| §III-A | Eqs. `(6)`–`(9)`: vertical MPCC, Lagrangians, empty relative interior, MFCQ failure | `Papers/arxiv_2510_13333/MPCCBasic.lean` |
| §III-B–III-C | Eqs. `(10)`–`(11)`: strong stationarity, MPCC-LICQ, Scholtes & $\ell_1$ penalty | `Papers/arxiv_2510_13333/MPCC.lean` |
| §IV-A, §V-B | Eqs. `(12)`–`(13)`: NCL subproblem, classical AL equivalence, feasibility fallback | `Papers/arxiv_2510_13333/NCLSubproblem.lean` |
| §IV-A–IV-B | Eqs. `(12)`–`(15)`: subproblem/feasibility KKT, ALM/NCL limit & central-path barrier | `Papers/arxiv_2510_13333/NCL.lean` |
| §IV-B | Eq. `(16)`: 9-block-to-2-block Schur condensation, biactive rank drop, regularization, Signed Cholesky | `Papers/arxiv_2510_13333/NewtonSystem.lean` |
| §II–V | Concrete polar AC network, biactive MPCC-LICQ, and Signed Cholesky witnesses | `Papers/arxiv_2510_13333/Witnesses.lean` |
| §III–V | Joint-hypothesis asymptotic NCL, barrier-limit, and strict-complementarity reduced-Hessian witnesses | `Papers/arxiv_2510_13333/AsymptoticWitnesses.lean` |
| Umbrella | Public re-export of all modules | `Papers/arxiv_2510_13333.lean` |

## Formalization Notes

The notes below document three Case-1 repairable discrepancies between compiled equations in
`arxiv.tex` (`arXiv:2510.13333v1`, submitted 2025-10-15) and their
surrounding mathematical statements. Note that `arxiv.tex` uses numbered `multline` environments for
the MPCC and NLP Lagrangians on lines 528–530 (compiled Eq. `(7)`) and lines 547–549 (compiled
Eq. `(9)`), so `\label{eq:mpccnlp}` compiles as Eq. `(8)`, `\label{eq:strongstationarity}` as
Eq. `(11)`, `\label{eq:nclsubpb}` as Eq. `(12)`, `\label{eq:feaspb}` as Eq. `(13)`,
`\label{eq:kktncl}` as Eq. `(14)`, and `\label{eq:newtonsystem}` as Eq. `(16)`. For each item, the
formalization provides both a public counterexample theorem on genuine non-degenerate carriers
satisfying all standing hypotheses (proved under standard Lean axioms) and a sharp repaired
formulation with all downstream theorems proved:

1. **Strong stationarity Eq. `(11)` omits orthant complementarity on $w_0 \ge 0$ and the $\mathbb{R}^{n - 2p}$ multiplier factor** (`arxiv.tex:583–596`, `arXiv:2510.13333v1`, Section III-B):
   - **Printed statement**: Strong stationarity at $w \in \Omega$ is stated as the existence of
     multipliers $(\lambda, \xi, \mu) \in \mathbb{R}^m \times \mathbb{R}^{2p}$ satisfying
     $\nabla_w \mathcal{L}^{\mathrm{MPCC}}(w, \lambda, \xi, \mu) = 0$, $c(w) = 0$, $w_0 \ge 0$, and
     the complementarity conditions on $\mathcal{I}_{+0}(w)$, $\mathcal{I}_{0+}(w)$, and
     $\mathcal{I}_{00}(w)$, followed on lines 595–596 by the claim that Eq. `(11)` coincides with
     the KKT conditions of the Scheel–Scholtes relaxed nonlinear program.
   - **Discrepancy**: Line 584 omits the factor $\mathbb{R}^{n - 2p}$ for $\xi$ (compare line 526,
     which writes $(\lambda, \xi, \mu_1, \mu_2) \in \mathbb{R}^m \times \mathbb{R}^{n - 2p} \times \mathbb{R}^p \times \mathbb{R}^p$),
     and Eq. `(11)` omits the orthant complementarity condition $0 \le \xi \perp w_0 \ge 0$. Without
     $0 \le \xi \perp w_0 \ge 0$, the sign and support of $\xi$ are unconstrained, so
     $\nabla \phi(w) + \nabla c(w)^\top \lambda - \xi - \mu_1 - \mu_2 = 0$ can hold at feasible
     points that are not KKT points of the relaxed NLP.
   - **Lean counterexample & repair**:
     `Papers.arxiv_2510_13333.MPCC.VerticalMPCC.exists_printedStrongStationarity_not_kkt_relaxedNLP`
     exhibits a smooth vertical MPCC on non-degenerate dimensions `ι₀ = Fin 2`, `ιₚ = Fin 1`,
     `ιEq = Fin 1` (`min w₀ 0` subject to `w₀ 1 + w₁ 0 - 2 = 0`, `w₀ ≥ 0`, `0 ≤ w₁ ⊥ w₂ ≥ 0`)
     at `w = ((1, 1), 1, 0)` satisfying `HasMPCCLICQ` and the printed Eq. `(11)` with `ξ = (1, 0)`
     that is not a KKT point of `relaxedNLP`. The repaired predicate
     `Papers.arxiv_2510_13333.MPCC.VerticalMPCC.IsStronglyStationary` includes
     `SCOPF.VecComplements xi (vecW0 w)` (`0 ≤ ξ ⊥ w₀ ≥ 0`), and
     `Papers.arxiv_2510_13333.MPCC.VerticalMPCC.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP`
     (together with `isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ`,
     `unique_multipliers_of_hasMPCCLICQ`, and
     `isStronglyStationary_of_isLocalMinOn_l1Penalty_hasMPCCLICQ`) establishes exact equivalence
     and all downstream consequences.

2. **NCL subproblem KKT system Eq. `(14)` omits inequality multipliers in the $w$-stationarity row and writes $\nu$ for $\nu_0$** (`arxiv.tex:697–709`, `arXiv:2510.13333v1`, Section IV-B):
   - **Printed statement**: The first three rows of Eq. `(14)` read
     $\nabla \phi(w) + \nabla c(w)^\top \lambda = 0$,
     $\lambda^{(n)} + \rho^{(n)} r - \lambda = 0$, and
     $\nu_0^{(n)} + \rho^{(n)} t - \nu = 0$.
   - **Discrepancy**: In subproblem Eq. `(12)`, $w$ is subject to the
     inequality constraints $w_0 \ge 0$, $w_1 \ge 0$, $w_2 \ge 0$, and $W_1 W_2 e \le t$ with
     multipliers $\xi, \nu_1, \nu_2, \nu_0 \ge 0$ (whose second-order terms appear in block $A$ on
     lines 741–745). Omitting the inequality multiplier terms $-\xi$, $-\nu_1 + W_2 \nu_0$, and
     $-\nu_2 + W_1 \nu_0$ from line 701 produces a condition that can fail at a global
     minimizer of Eq. `(12)` even under LICQ. Line 703 also writes $\nu$ (which denotes
     $(\nu_0, \nu_1, \nu_2)$ in Eq. `(9)`, lines 547–549, the Lagrangian of Eq. `(8)`, and line
     711) in place of $\nu_0$.
   - **Lean counterexample & repair**:
     `Papers.arxiv_2510_13333.NCL.exists_nclSubproblem_globalMin_not_printed_kkt` exhibits a smooth
     vertical MPCC on `ι₀ = Fin 2`, `ιₚ = Fin 1`, `ιEq = Fin 1` (`min w₀ 0` subject to
     `w₀ 1 - 1 = 0`, `w₀ ≥ 0`, `0 ≤ w₁ ⊥ w₂ ≥ 0`) with $\rho = 1, \lambda^{(n)} = 0, \nu_0^{(n)} = 0$
     where at a global minimizer `(w, r, t) = (((0, 1), 0, 0), 0, 0)`, `(subproblemNLP P 0 0 1).HasLICQ`
     holds yet `∇φ(w) + ∇c(w)ᵀ λ ≠ 0` for all $\lambda \in \mathbb{R}^1$. The repaired predicate
     `Papers.arxiv_2510_13333.NCL.IsSubproblemKKT` includes all inequality multiplier terms and
     $\nu_0$, and `Papers.arxiv_2510_13333.NCL.isSubproblemKKT_iff_isKKTPoint_subproblemNLP`,
     `isSubproblemKKT_zero_res_implies_isStronglyStationary`, and
     `isStronglyStationary_of_tendsto_subproblemKKT_bounded_subseq_hasMPCCLICQ` prove exact KKT
     equivalence and limit strong stationarity.

3. **Sign reversal in the step-recovery formulas for $\Delta r$ and $\Delta t$** (`arxiv.tex:765–766`, `arXiv:2510.13333v1`, Section IV-B):
   - **Printed statement**: Following line 760 (which defines $(\Delta w, \Delta y)$ as descent
     directions $z_{\mathrm{new}} = z - \Delta z$, matching line 764
     $\Delta \nu_i = W_i^{-1}(W_i V_i e - \mu e - V_i \Delta w_i)$), lines 765–766 write
     $\Delta r = {\rho^{(n)}}^{-1}(\lambda + \rho^{(n)} r - \lambda^{(n)} - \Delta \lambda)$ and
     $\Delta t = {\rho^{(n)}}^{-1}(\nu_0 + \rho^{(n)} t - \nu_0^{(n)} - \Delta \nu_0)$.
   - **Discrepancy**: Linearizing $F_r(r, \lambda) = \lambda^{(n)} + \rho^{(n)} r - \lambda = 0$ and
     $F_t(t, \nu_0) = \nu_0^{(n)} + \rho^{(n)} t - \nu_0 = 0$ gives
     $\Delta r = {\rho^{(n)}}^{-1}(\lambda^{(n)} + \rho^{(n)} r - \lambda + \Delta \lambda)$ under
     descent updates $z_{\mathrm{new}} = z - \Delta z$ ($DF(z)\Delta z = F(z)$), and
     $\Delta r = {\rho^{(n)}}^{-1}(\lambda - \lambda^{(n)} - \rho^{(n)} r + \Delta \lambda)$ under
     increment updates $z_{\mathrm{new}} = z + \Delta z$ ($DF(z)\Delta z = -F(z)$). Under both
     conventions, any iterate already satisfying $\lambda^{(n)} + \rho^{(n)} r - \lambda = 0$ with
     $\Delta \lambda = 0$ requires $\Delta r = 0$, whereas lines 765–766 give
     $\lambda + \rho^{(n)} r - \lambda^{(n)} = 2 \rho^{(n)} r \ne 0$ when $r \ne 0$.
   - **Lean counterexample & repair**:
     `Papers.arxiv_2510_13333.NCL.exists_counterexample_printed_deltaR_sign` verifies at
     $\rho = 1, \lambda^{(n)} = 0, r = 1, \lambda = 1, \Delta \lambda = 0$ that both descent and
     increment linearizations require $\Delta r = 0$ while the printed formula gives $\Delta r = 2 \ne 0$
     and violates stationarity under both $r - \Delta r$ and $r + \Delta r$. The repaired maps
     `Papers.arxiv_2510_13333.NCL.recoverDr` and `Papers.arxiv_2510_13333.NCL.recoverDt`
     satisfy the exact 9-block-to-2-block Schur condensation equivalence
     `Papers.arxiv_2510_13333.NCL.isFullLinearizedNewton_iff_newtonMatrix`.
