# Weak Reinforcement Limit Analysis for 2D Masonry Structures (`arXiv:2509.02559v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
of:

> Aguinaldo Fraddosio, Celeste Lasorella, Mario Daniele Piccioni, and Elio Sacco,
> *Limit Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak
> Reinforcement Concept*,
> `arXiv:2509.02559v1` (`paper_05.tex`).

## Source & Attribution

- **Title**: *Limit Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak Reinforcement Concept*
- **Author(s)**: Aguinaldo Fraddosio, Celeste Lasorella, Mario Daniele Piccioni, Elio Sacco
- **Copyright**: Copyright © 2025 Aguinaldo Fraddosio, Celeste Lasorella, Mario Daniele Piccioni, Elio Sacco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02559 (`arXiv:2509.02559v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Formalized in full (Sections 2–6)**:
  - Polygonal rigid-block masonry geometry, Gauss–Green area centroids
    (`Papers.arxiv_2509_02559.areaCentroid`), rectilinear interfaces, extremity reinforcements,
    compatibility matrix $\mathbf{B}$, reinforcement matrix $\mathbf{C}$, Coulomb flow matrix
    $\mathbf{N}$, and dilatancy matrix $\widetilde{\mathbf{N}}$, plus geometric duality identities
    relating $\mathbf{C}$ and $\mathbf{B}$.
  - Mixed complementarity problem (`IsMCPSolution`, `IsUnilateralMCPSolution`), virtual work
    identity (`virtual_work_identity`), non-associative load-multiplier identity, and the
    Drucker–Radenkovic associative upper bound (`nonassoc_mcp_le_assoc_kinematic`).
  - Static limit analysis formulations `SLA1` and repaired `SLA2`
    (`exactReinfAdmissibilityOffset`), sequential iterative LP forms, `SLA1` load/material
    optimality bounds, exact `SLA1`–`SLA2` load equivalence
    (`exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible`), and the infinite-yield
    rigid-reinforcement limit (`IsRigidReinfKinematicallyCompatible`,
    `rigidReinf_mcp_iff_large_yield`).
  - Kinematic limit analysis (`KLA`), strong LP duality between associative `KLA` and `SLA2`
    (`kla_assoc_sla2_strong_duality_of_feasible`, `sInf_klaObjective_eq_sSup_sla2_of_feasible`), and
    forward/converse non-associative fixed-point theorems
    (`klaIter_fixed_point_isUnilateralMCPSolution`, `isKLAIterOptimal_of_isUnilateralMCPSolution`).
  - Total potential energy (`TPE`) minimization under prescribed interface distortions and support
    settlements: associative equilibrium attainment below collapse
    (`tpe_assoc_attains_mcp_of_safe_load`), unboundedness above collapse
    (`tpe_assoc_unbounded_above_collapse`), and non-associative fixed-point equivalence.
  - Settlement adaptability preservation (`addReinforcement_preserves_settlement_kinematics`),
    collapse-load invariance under compatible interface distortions and support settlements
    (`kla_assoc_support_settlement_invariance_of_compatible`,
    `kla_assoc_settlement_invariance_of_compatible`), and weak reinforcement monotonicity and strict
    capacity increase (`addReinforcement_assocKLA_strict_increase_of_pos_opening`).
- **Concrete benchmarks (Section 7 scope note)**:
  - Section 7 (`paper_05.tex:660–883`) consists of numerical LP-solver case studies for a
    seven-block trilithon (`figures/trilite.jpg`) and a 23-block masonry arch
    (`figures/arch.jpg`). Both figures are present in `.source/figures/`, though the Section 7.2
    arch specification omits the friction coefficient $\mu$, unit live-load scale, and exact
    impost-vs-voussoir angular partition, and Section 7.1 exhibits minor internal numerical
    discrepancies (see `## Formalization Notes` below). Accordingly, the floating-point solver
    tables are not reproduced numerically.
  - Instead, [`TwoBlockWall.lean`](Papers/arxiv_2509_02559/TwoBlockWall.lean),
    [`ErrataWitnesses.lean`](Papers/arxiv_2509_02559/ErrataWitnesses.lean),
    [`PortalAssembly.lean`](Papers/arxiv_2509_02559/PortalAssembly.lean),
    [`InclinedVoussoir.lean`](Papers/arxiv_2509_02559/InclinedVoussoir.lean),
    [`TwoBlockExamples.lean`](Papers/arxiv_2509_02559/TwoBlockExamples.lean), and
    [`PortalExamples.lean`](Papers/arxiv_2509_02559/PortalExamples.lean)
    verify all theorems on concrete nondegenerate polygonal assemblies: the parametric two-block wall
    (`twoBlockWall`), a 3-block 2-interface portal frame (`portalFrame`), and a `3-4-5` inclined
    quadrilateral voussoir pair (`inclinedVoussoirPair`), establishing closed-form capacities,
    rocking-to-sliding mechanism switches, optimal `SLA1` reinforcement force selection, `TPE`
    distortion/support-settlement adaptation and collapse sharpness, rigid-versus-weak reinforcement
    contrast, and settlement-invariance witnesses.

## Module Structure

| Source section | Module | Main contents |
| :--- | :--- | :--- |
| Supporting LP duality | [`PolyhedralLP.lean`](Papers/arxiv_2509_02559/PolyhedralLP.lean) | Mixed free-plus-nonnegative LP strong duality, attainment, complementary slackness, and Farkas recession unboundedness |
| Section 2 | [`Defs.lean`](Papers/arxiv_2509_02559/Defs.lean) | `areaCentroid`, `MasonryBlock`, `MasonryInterface`, `Reinforcement`, `MasonryAssembly` |
| Section 3 | [`Matrices.lean`](Papers/arxiv_2509_02559/Matrices.lean) | `compatMatrix`, `reinfMatrix`, `flowMatrix`, `dilatancyMatrix`, `flowDiffMatrix`, `reinfWrench`, and geometric duality identities |
| Sections 2–6 witness | [`TwoBlockWall.lean`](Papers/arxiv_2509_02559/TwoBlockWall.lean) | Parametric two-block wall `twoBlockWall` and closed-form operator evaluations |
| Sections 3.2, 4, 4.1 | [`LimitAnalysis.lean`](Papers/arxiv_2509_02559/LimitAnalysis.lean) | `IsMCPSolution`, `virtual_work_identity`, `nonassoc_mcp_le_assoc_kinematic`, `SLA1`, `exactReinfAdmissibilityOffset`, `IsSLA2Feasible`, `SLA1`–`SLA2` equivalence, and infinite-yield limit |
| Section 4.1 witnesses | [`ErrataWitnesses.lean`](Papers/arxiv_2509_02559/ErrataWitnesses.lean) | `twoBlockWall` witnesses for unilateral `SLA1` lower bound, `SLA2` admissibility offset, and infinite-yield limit |
| Sections 2–4, 7.1 | [`PortalAssembly.lean`](Papers/arxiv_2509_02559/PortalAssembly.lean) | Parametric 3-block 2-interface `portalFrame` with closed-form static and MCP characterizations |
| Sections 2–4 | [`InclinedVoussoir.lean`](Papers/arxiv_2509_02559/InclinedVoussoir.lean) | Non-axis-aligned `3-4-5` inclined quadrilateral `inclinedVoussoirPair` and combined sliding-rocking MCP witness |
| Section 4.2 | [`KinematicLA.lean`](Papers/arxiv_2509_02559/KinematicLA.lean) | `IsSLA2Optimal`, `IsKLAIterOptimal`, `IsAssociativeKLAOptimal`, `KLA`–`SLA2` strong duality, and non-associative `KLA` fixed-point theorems |
| Sections 5, 6 | [`TPEAndWeakReinf.lean`](Papers/arxiv_2509_02559/TPEAndWeakReinf.lean) | Iterative `TPE` fixed-point theorems, attainment and collapse sharpness, settlement invariance, weak reinforcement monotonicity and strict strengthening |
| Sections 4, 6 | [`TwoBlockExamples.lean`](Papers/arxiv_2509_02559/TwoBlockExamples.lean) | Closed-form capacities, rocking-to-sliding switch, symmetric `SLA1` force optimization, duality/monotonicity, and rigid-vs-weak contrast on `twoBlockWall` |
| Sections 5–7 | [`PortalExamples.lean`](Papers/arxiv_2509_02559/PortalExamples.lean) | Rocking-to-sliding switch, `TPE` distortion/support-settlement sharpness, settlement invariance, and non-associative MCP/KLA/TPE/SLA1 correspondence on `portalFrame` |

## Formalization Notes

Two Section 4.1 formulations in `paper_05.tex` (`arXiv:2509.02559v1`) admit concrete counterexamples
on nondegenerate masonry assemblies satisfying all standing assumptions, together with sharp repairs
and full downstream proofs, and two benign clarifications/scope notes apply to Sections 4.2–7:

1. **Unilateral tension lower bound in `SLA1`** (`paper_05.tex:375–380` Eq. (16),
   `paper_05.tex:426` Eq. (19c), and `paper_05.tex:476–485` Eq. (21), `arXiv:2509.02559v1`): While
   the surrounding prose states that reinforcements act only in tension ($\mathbf{0} \le \mathbf{R}$,
   `paper_05.tex:485`), `paper_05.tex:379` states that Coulomb admissibility
   $\mathbf{N}^{\mathrm{T}}\mathbf{X} \le \mathbf{0}$ and $\mathbf{R} - \mathbf{1}R_y \le \mathbf{0}$
   already imply non-compression, and Eqs. (16), (19c), and (21c) display only the upper bound
   $\mathbf{R} - \mathbf{1}R_y \le \mathbf{0}$. Under the `SLA1` objective
   $\lambda - \frac{\alpha}{N_R R_y}\sum_{i=1}^{N_R} R_i$ with $\alpha > 0$, negative forces
   $R_i < 0$ can strictly improve the objective when the joint carries normal compression.
   - **Witness**: `Papers.arxiv_2509_02559.twoBlockWall_unilateralSLA1_right_max` in
     [`ErrataWitnesses.lean`](Papers/arxiv_2509_02559/ErrataWitnesses.lean) proves that on
     `twoBlockWall 2 _ 2 0 10` with reinforcement `(0, .right)`, dead weight `-2`, unit horizontal
     live load `+1`, and `α = 1 / 10`, every unilaterally admissible solution
     (`Papers.arxiv_2509_02559.IsUnilateralSLA1Feasible`, enforcing `0 ≤ R`) satisfies
     `sla1Objective ≤ 2` (attained at `λ = 2`, `R = 0`), whereas literal
     `Papers.arxiv_2509_02559.IsSLA1Feasible` (without `0 ≤ R`) admits `λ = 2`, `R = -1` with
     objective `2 + 1 / 100 > 2`.
   - **Repair**: `Papers.arxiv_2509_02559.IsUnilateralStaticallyAdmissible`,
     `Papers.arxiv_2509_02559.IsUnilateralSLA1Feasible`, and
     `Papers.arxiv_2509_02559.IsUnilateralSLA1Optimal` include `∀ r, 0 ≤ R r`, establishing
     `Papers.arxiv_2509_02559.unilateralSLA1_load_bound_of_optimal` and
     `Papers.arxiv_2509_02559.unilateralSLA1_reinfSum_min_of_optimal`.

2. **Interface admissibility offset $\widehat{\mathbf{R}}$ in `SLA2`**
   (`paper_05.tex:498–544`, Eqs. (23)–(27), `arXiv:2509.02559v1`): When absorbing reinforcement
   forces $\mathbf{R}$ into the total interface resultant traction
   $\mathbf{X}^{\mathrm{tot}} = \mathbf{X} + \mathbf{W}(\mathbf{R})$, a unit tensile force at
   extremity $p \in \{\pm 1\}$ of interface $i$ yields
   $\mathbf{N}_i^{\mathrm{T}} [0, 1, p\rho_i]^{\mathrm{T}} = [1, \mu, \mu, \rho_i(1 + p), \rho_i(1 - p)]^{\mathrm{T}}$
   (`Papers.arxiv_2509_02559.localFlowMatAt_transpose_contactBasisVec`), shifting all five Coulomb
   rows rather than only the two moment–normal rows (components `3` and `4`). Eqs. (23)–(26) set
   the first three components of $\widehat{\mathbf{R}}_i$ to $0$, forbidding net tensile resultant
   normal force $N_i^{\mathrm{tot}} \in (0, R_y]$ and omitting the reinforcement-induced frictional
   clamping shift $\mu R_y$.
   - **Witness**: `Papers.arxiv_2509_02559.twoBlockWall_paperSLA2_strictly_below_sla1` in
     [`ErrataWitnesses.lean`](Papers/arxiv_2509_02559/ErrataWitnesses.lean) proves that on
     `twoBlockWall 2 _ 1 0 10` with reinforcement `(0, .left)`, dead weight `-2`, and unit
     horizontal live load `+1`, both `Papers.arxiv_2509_02559.IsUnilateralSLA1Feasible` and
     repaired `Papers.arxiv_2509_02559.IsSLA2Feasible` attain optimal collapse multiplier `λ = 12`,
     whereas every solution of literal `Papers.arxiv_2509_02559.IsPaperSLA2Feasible` satisfies
     `λ ≤ 2`.
   - **Repair**: `Papers.arxiv_2509_02559.exactReinfAdmissibilityOffset` defines
     $\widehat{\mathbf{R}}_{\mathrm{exact}} = \mathbf{N}^{\mathrm{T}}\mathbf{W}(\mathbf{1}R_y)$
     (verified coordinatewise by `Papers.arxiv_2509_02559.exactReinfAdmissibilityOffset_apply`),
     and `Papers.arxiv_2509_02559.IsSLA2Feasible` restores exact load-multiplier equivalence with
     `Papers.arxiv_2509_02559.IsUnilateralSLA1Feasible`
     (`Papers.arxiv_2509_02559.exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible`) and
     strong LP duality against associative `KLA`
     (`Papers.arxiv_2509_02559.kla_assoc_sla2_strong_duality_of_feasible`) whenever
     `0 ≤ M.frictionCoeff` and `0 ≤ M.reinforcementYield`.

3. **Explicit support constraints and nonnegativity hypotheses in `KLA` and `TPE`**
   (`paper_05.tex:308` Eq. (10), `paper_05.tex:569–605` Eqs. (29)–(31), and
   `paper_05.tex:616–626` Eqs. (32)–(33)): Eqs. (31) and (33) omit the support constraint
   $\mathbf{D}\mathbf{U} - \mathbf{u} = \mathbf{0}$ (Eq. (10)) from their displayed constraint lists
   even though Eq. (29) includes $\mathbf{u}^{\mathrm{T}}\mathbf{V}$ and Eq. (31) assumes
   $\mathbf{D}\mathbf{U} = \mathbf{0}$. `Papers.arxiv_2509_02559.IsKLAIterFeasible` and
   `Papers.arxiv_2509_02559.IsTPEIterFeasible` include `M.constraintMat *ᵥ U - u = 0` explicitly,
   and downstream MCP recovery and monotonicity theorems state the physical standing hypotheses
   `0 ≤ M.frictionCoeff`, `0 ≤ M.dilatancyCoeff`, `0 ≤ M.reinforcementYield`, and vanishing
   interface distortions on reinforced joints explicitly.

4. **Section 7 numerical case studies** (`paper_05.tex:660–883`): In Section 7.1, the horizontal
   live loads drawn in `figures/trilite.jpg` (`0.08, 0.16, 0.24` on the pier blocks and `0.8` on the
   lintel) differ by density/area scaling factors from `paper_05.tex:669` ($\omega = (y+0.4)/8$
   times block mass), and `paper_05.tex:681` states $\alpha = 0.1 \approx \lambda_0 / 25$
   ($\lambda_0 \approx 2.5$) whereas `paper_05.tex:687` and `figures/trilite_kin.jpg` report
   $\lambda_0 = 3.85$. In Section 7.2 (`figures/arch.jpg`), the friction coefficient $\mu$, unit
   live-load scale, and impost-vs-voussoir angular discretization are not stated in prose, and
   Table 3 lists `R_7 = 69.993` vs. `R_4 = 69.933`. Closed-form rational analyses in
   `TwoBlockExamples.lean`, `PortalExamples.lean`, and `InclinedVoussoir.lean` verify all
   qualitative Section 7 phenomena under standard Lean axioms.

## Verification

```bash
lake build
python3 .lake/packages/PaperLib/scripts/pre_commit.py
```
