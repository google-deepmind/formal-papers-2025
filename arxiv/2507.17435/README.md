# Formalization of `arXiv:2507.17435v3`: *Unified Toolbox for Multipartite Entanglement Certification*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Unified Toolbox for Multipartite Entanglement Certification"*
by Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, and Sébastien Designolle
(`LHPD25_v3.tex`, `arXiv:2507.17435v3`, published in *Phys. Rev. A*
**114**, L050401, 2026).

## Source & Attribution

- **Title**: *Unified Toolbox for Multipartite Entanglement Certification*
- **Author(s)**: Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, Sébastien Designolle
- **Copyright**: Copyright © 2026 Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, Sébastien Designolle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17435 (`arXiv:2507.17435v3`); DOI: https://doi.org/10.1103/tfsh-lwdj; Phys. Rev. A 114, L050401 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, optimization formulation, algorithm step and invariant, proposition,
theorem, corollary, observation, explicit cross-polytope $\varepsilon$-net construction,
bound-entangled Horodecki family analysis, and exact analytical noise-channel threshold in
`LHPD25_v3.tex` is formalized in Lean 4 with zero `sorry`. Empirical solver timings, iteration and
active-set plots, and floating-point benchmark runs (`Fig. 2`, `Fig. 3`, `Fig. 4`, `Fig. 7`–`Fig. 12`,
`Table I`, and the empirical error-bar intervals in `Table II`) are computational experiments
outside theorem scope; however, all underlying definitions, algorithms, theoretical bounds, and
exact analytical thresholds from those sections and Table II are formalized. Mathematical
discrepancies discovered in the compiled `v3` manuscript are documented with compiling
counterexamples and proved repairs in [Formalization Notes](#formalization-notes).

## Module Map

### `PaperLib` Prerequisites (reusable, paper-independent)

| Module | Summary |
| --- | --- |
| `PaperLib/Geometry/Convex/EdgewiseSubdivision/Basic.lean` | Combinatorial color-scheme bijection (`n^d`), cumulative grid vertex count ($\binom{n + d}{d}$), consecutive difference vectors, and affine independence of Edelsbrunner–Grayson edgewise simplex subdivisions (`Affine.Simplex.edgewiseSubsimplex`). |
| `PaperLib/Geometry/Convex/EdgewiseSubdivision/Volume.lean` | Covering of `s.closedSimplex`, pairwise disjointness of algebraic/intrinsic/topological interiors, equal `d`-dimensional Euclidean Hausdorff measure (`n⁻ᵈ μHE[d](s)`), equal Lebesgue volume (`n⁻ᵈ volume s`), and concrete `(d, n) = (2, 2)` and `n = 1` witnesses. |

### `Papers/arxiv_2507_17435` Modules

| Module | Source Coverage (`LHPD25_v3.tex`) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2507_17435.lean` | Root export | Re-exports all 10 modules below. |
| `Papers/arxiv_2507_17435/Defs.lean` | Lines 171–177, 209–211, 343–348; App. B (lines 1146–1156) | `pureProjector`, `IsPartitionProductVec`, `IsKSeparablePure`, `kSeparablePureStates`, `kSeparableStates`, `convex_kSeparableStates`, `isCompact_kSeparableStates`, `extremePoints_kSeparableStates_subset_pure`, `maximallyMixedState`, `IsKSeparable`, `IsKEntangled`, `IsMultipartiteEntangled`, `IsGME`. |
| `Papers/arxiv_2507_17435/DistanceAndWitness.lean` | Lines 136–138, 178–190 (Eq. (1)), 241–254, 301–307 | `stateDistSq`, `strictConvexOn_stateDistSq`, `sepDistSq`, `existsUnique_closest_kSeparableState`, `closestSeparableState`, `re_trace_closestSeparableState_sub_mul_le_zero`, `IsEntanglementWitness`, `CertifiesKEntanglement`, `projectionWitness`, `certifiesKEntanglement_projectionWitness`, `isKEntangled_iff_exists_certifiesKEntanglement`. |
| `Papers/arxiv_2507_17435/FrankWolfeCriterion.lean` | Lines 193–229 (Alg. 1, Eq. (2)), 237–265 (Prop. 1, Cor. 2, Eqs. (3)–(4)) | `IsSeparableLMO`, `isSeparableLMO_iff_isLinearMinOracle`, `exists_piKronecker_isSeparableLMO`, `fwDualGapPair`, `fwDualGap`, `fwDualGap_eq_frankWolfeGap`, `dualGapEfficiency`, `vanillaFWStep`, `IsVanillaFWSeq` (`stateDistSq_sub_sepDistSq_le`), `isKEntangled_iff_exists_forall_norm_sub_lt`, `isKEntangled_of_dualGapEfficiency_lt_one`, `isKEntangled_iff_exists_iterate_fwDualGapPair_lt`, `exists_isKEntangled_stateDistSq_le_fwDualGapPair_fin_two`. |
| `Papers/arxiv_2507_17435/CorrectiveFrankWolfe.lean` | App. A (lines 1042–1142, Alg. 2) | `IsActiveCombination`, `IsStrictActiveCombination`, `IsAffineCombination`, `IsLocalFWVertex`, `IsAwayVertex`, `localPairwiseGap`, `localPairwiseStep`, `isMinOn_affineSpan_iff_linear_system`, `mem_convexHull_iff_nonneg_of_affineIndependent`, `existsUnique_affineMinimizer`, `mnpStepSize`, `mnpWeights`, `mnpActiveSet`, `isStrictActiveCombination_mnp`, `LazifiedBPCGStep`, `IsLazifiedBPCGSeq`, `exists_isLazifiedBPCGSeq`, `IsLazifiedBPCGSeq.isKEntangled_of_gap_step`. |
| `Papers/arxiv_2507_17435/RobustWitnessAndSeparableBall.lean` | Lines 309–360 (Eq. (6), Prop. 3, Eq. (7), Prop. 4), App. D (lines 1515–1538), App. E (lines 1542–1574, Fig. 6) | `IsSeparablePureNet`, `norm_sub_minOn_convexHull_bounds`, `IsCenteredSeparableShrink`, `robustWitness`, `re_trace_robustWitness_mul_nonneg`, `certifiesKEntanglement_robustWitness_closestSeparableState`, `exists_radius_certifiesKEntanglement_robustWitness`, `exists_errata_robustWitness_maximization_counterexample`, `exists_errata_robustWitness_bad_anchor_counterexample`, `whiteNoiseState`, `whiteNoiseThreshold`, `isLeast_whiteNoiseThreshold`, `IsSeparableBallRadius`, `whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius`, `isSeparableBallRadius_nQubit`, `whiteNoiseThreshold_twoQubitPhiPlus_eq`. |
| `Papers/arxiv_2507_17435/SphereEpsilonNet.lean` | App. C.1–C.3 (lines 1212–1309, Defs. 5–7, Prop. 10, Prop. 11, Thm. 12, Fig. 5), Aubrun–Szarek Lemma 9.2 | `IsSphereNet`, `homotheticDist`, `IsInnerApprox`, `IsExtEpsilonNet`, `one_div_one_add_le_homotheticDist`, `exists_errata_sphereNet_homotheticDist_lt_sqrt`, `isInnerApprox_of_isSphereNet`, `isSphereNet_of_homotheticDist_smul`, `exists_finset_isSphereNet_card_lt`, `exists_edgewiseSubdivision`, `edgewiseProjectedNet_smul_closedBall_subset`, `norm_pureProjector_sub_le`, `norm_piKronecker_sub_le`, `exists_finset_isSeparablePureNet`. |
| `Papers/arxiv_2507_17435/HorodeckiState.lean` | Lines 370–381; App. F1 (Horodecki state definition, lines 1641–1673) | `partialTransposeB`, `IsPPT`, `isPPT_of_mem_kSeparableStates`, `horodeckiState`, `isDensityMatrix_horodeckiState`, `isPPT_horodeckiState`, `isKEntangled_horodeckiState`, `horodeckiState_zero_mem_kSeparableStates`, `horodeckiState_one_mem_kSeparableStates`, `whiteNoiseThreshold_horodeckiState_pos`. |
| `Papers/arxiv_2507_17435/NoiseChannels.lean` | Lines 384–413; App. F2 (lines 1679–1757, Table II) | `applyFirstChannel`, `applySecondChannel`, `applySecondQubitChannel`, `bellFidelity`, `depolarizingChannel`, `balancedLocalDepolarizing`, `isLeast_balancedLocalDepolarizing_twoQubitPhiPlus`, `maxEntangledState`, `isKEntangled_whiteNoiseState_maxEntangledState_inv_succ`, `d_div_add_one_le_whiteNoiseThreshold_maxEntangledState`, `bitFlipChannel`, `phaseFlipChannel`, `ampDampingChannel`, `phaseDampingChannel` (and exact Bell thresholds `1/2`, `1/2`, `1`, `1`). |
| `Papers/arxiv_2507_17435/CrossPolytopeFacets.lean` | App. C.3 support (`TauCeti.l1Ball` wrapper) | `signVal`, `crossVertex`, `l1Norm`, `unitCrossPolytope`, `crossFacet`, `affineIndependent_crossFacet_vertices`, `crossFacet_eq_convexHull_vertices`, `frontier_unitCrossPolytope_eq_iUnion_crossFacet`, `unitCrossPolytope_eq_convexHull_crossVertices`. |
| `Papers/arxiv_2507_17435/CrossPolytopeNet.lean` | App. C.3 (Prop. 13, Example 14, Eqs. (C5)–(C7), lines 1311–1343) | `IsRegularSimplex`, `diam_edgewiseSubsimplex_closedSimplex_le`, `diam_edgewiseSubsimplex_closedSimplex_eq_div`, `diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two`, `exists_errata_propRegular_diam_gt`, `crossPolytopeNet`, `ncard_crossPolytopeNet_le`, `ncard_crossPolytopeNet_lt`, `repaired_homotheticDist_crossPolytopeNet_ge`, `isSphereNet_crossPolytopeNet_repaired`, `exists_errata_crossPolytopeNet_homotheticDist_lt`, `exists_crossPolytopeNet_isSphereNet_ncard_le`, `tendsto_crossPolytopeNet_card_div_implicit`, `tendsto_crossPolytopeNet_leading_const_of_le_five`, `explicitSeparablePureNet`, `isSeparablePureNet_explicitSeparablePureNet`. |

## Source Correspondence Summary

- **Section I & Appendix B (`k`-separability, GME, witnesses, `Fig. 1`)**:
  `Defs.lean` and `DistanceAndWitness.lean` define the general subsystem-partition notion of
  $k$-separability, full separability ($k = n$), genuine multipartite entanglement ($k = 2$), the
  convex-hull optimization objective Eq. (1), existence/uniqueness of the closest
  separable state, and witness certification equivalence.
- **Section II (`Alg. 1`, `Prop. 1`, `Cor. 2`, `Eq. (6)`, `Prop. 3`, `Prop. 4`)**:
  `FrankWolfeCriterion.lean` formalizes the product-state LMO reduction Eq. (2),
  vanilla Frank–Wolfe convergence, Proposition 1 (`isKEntangled_iff_exists_forall_norm_sub_lt`), and
  the corrected Corollary 2 criteria. `CorrectiveFrankWolfe.lean` formalizes Appendix A's
  Algorithm 2 (Lazified BPCG with QC-MNP ratio test). `RobustWitnessAndSeparableBall.lean`
  formalizes discretization bounds (`Eq. (6)`), Proposition 3 (`robustWitness` + Appendix D
  repair/anchor guarantees), the white-noise threshold $p_{\mathrm{sep}} = \min\{p \in [0, 1] : \rho(p) \in \mathcal{S}_k\}$,
  and Proposition 4 (`whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius` +
  Appendix E / `Fig. 6` geometric reconstruction) together with the explicit $n$-qubit Gurvits–Barnum
  separable ball (`isSeparableBallRadius_nQubit`).
- **Appendix C**:
  `SphereEpsilonNet.lean` covers Definitions 5–7, Observation 8, Observation 9 (counterexample and
  sharp forward/converse repairs), Proposition 10 (`< (1 + 2/ε)^d`), Proposition 11 (via
  `PaperLib.Geometry.Convex.EdgewiseSubdivision.{Basic,Volume}`), Theorem 12 (`Fig. 5`
  setup, generalized via Jung's theorem without circumcenter-in-simplex or $n \ge 2$), and
  Aubrun–Szarek Lemma 9.2 lifting to $k$-separable pure states. `CrossPolytopeNet.lean` proves
  Proposition 13 (sharp diameter theorem + `d = 6, n = 3` counterexample), the explicit
  cross-polytope construction (`Eqs. (C5)–(C7)` with exact facet count, `d = 8, n = 3` Eq. (C5)
  counterexample and repair, and asymptotic dominance over Proposition 10), and an explicit finite
  `k`-separable pure-state $\varepsilon$-net (`explicitSeparablePureNet`).
- **Section III & Appendix F (Horodecki states and quantum noise channels, `Table II`)**:
  `HorodeckiState.lean` proves the Peres PPT criterion and full analytical certification of
  Horodecki's $3 \times 3$ bound-entangled family $\rho^H(a)$ and its white-noise mixture
  $\rho^H(a, p)$. `NoiseChannels.lean` verifies all channels (`depolarizingChannel`,
  `balancedLocalDepolarizing`, `bitFlipChannel`, `phaseFlipChannel`, `ampDampingChannel`,
  `phaseDampingChannel`) as completely positive trace-preserving maps, formalizes all exact
  Bell-state separability thresholds and Bell fidelities in Table II, and refutes Appendix F2's
  `1/(d + 1)` threshold typo for `maxEntangledState d`.

## Verification Commands

Run scoped build, linter, module-system, and axiom checks against this formalization:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_17435
lake exe axioms --module Papers.arxiv_2507_17435
```

## Formalization Notes

This section records mathematical claims or proof steps in the compiled source manuscript
`LHPD25_v3.tex` (`arXiv:2507.17435v3`, *Unified Toolbox for
Multipartite Entanglement Certification*, Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, and
Sébastien Designolle) that fail under the manuscript's stated hypotheses, together with compiling
Lean 4 counterexamples and proved repairs in `Papers/arxiv_2507_17435/`.

---

### 1. Unquantified iterate equivalence in Corollary 2 (`LHPD25_v3.tex:256-258`)

- **Compiled statement**: *"A quantum state $\rho$ is entangled if and only if the inequality
  $f(\rho, \sigma_t) > g_t$ holds."*
- **Mathematical discrepancy**: At an arbitrary fixed feasible iterate $\sigma_t \in \mathcal{S}_k$
  with exact LMO minimizer $\psi_t \in \mathcal{S}_k^{\mathrm{pure}}$, the strict inequality
  $f(\rho, \sigma_t) > g_t$ is sufficient for $\rho$ to be $k$-entangled, but not necessary: an
  entangled state can satisfy $f(\rho, \sigma_t) \le g_t$ at an initial or non-optimal iterate
  $\sigma_t$.
- **Lean 4 counterexample**: `Papers.arxiv_2507_17435.exists_isKEntangled_stateDistSq_le_fwDualGapPair_fin_two`
  in `Papers/arxiv_2507_17435/FrankWolfeCriterion.lean` constructs the two-qubit state
  $\rho = \tfrac{1}{2}|\Phi^+\rangle\langle\Phi^+| + \tfrac{1}{2}\frac{I}{4}$
  (`IsKEntangled _ 2 ρ`), the separable state $\sigma = |01\rangle\langle 01| \in \mathcal{S}_2$, and an
  exact LMO minimizer $\psi = |00\rangle\langle 00|$ satisfying `stateDistSq ρ σ ≤ fwDualGapPair ρ σ ψ`.
- **Proved repair**:
  - Single-iterate sufficiency: `isKEntangled_of_fwDualGapPair_lt_stateDistSq` and
    `isKEntangled_of_dualGapEfficiency_lt_one`.
  - Exact existential characterization over $\mathcal{S}_k$:
    `isKEntangled_iff_exists_fwDualGap_lt_stateDistSq`.
  - Trajectory characterization along every exact-line-search Frank–Wolfe sequence:
    `isKEntangled_iff_exists_iterate_fwDualGapPair_lt` and
    `isKEntangled_iff_exists_iterate_dualGapEfficiency_lt_one`.

---

### 2. Sign/direction inversion and unconstrained anchor in Proposition 3 & Appendix D (`LHPD25_v3.tex:321-329`, `1515-1538`)

- **Compiled statements**:
  1. Appendix D (`LHPD25_v3.tex:1517-1533`) uses a maximization LMO inequality
     $\operatorname{Tr}(\Lambda|\phi_i\rangle\langle\phi_i|) \le \operatorname{Tr}(\Lambda|\phi\rangle\langle\phi|) = \beta$ over
     $\mathrm{conv}(\mathcal{S}_k^\varepsilon)$ and derives
     $\operatorname{Tr}(\Lambda\tau) \le \operatorname{Tr}(\Lambda|\phi^*\rangle\langle\phi^*|) - (1-\eta)\|\Lambda\|$, which gives
     an upper bound on $\operatorname{Tr}(\Lambda\tau)$ rather than the lower bound needed for
     $\operatorname{Tr}(\mathcal{W}\tau) \ge 0$ in Eq. (D4) (`LHPD25_v3.tex:1537`). (Eqs. (D2)–(D3)
     (`LHPD25_v3.tex:1525-1530`) also omit the centering shift $(1-\eta)I/d$, which is reconciled
     via $\operatorname{Tr}(\Lambda) = 0$.)
  2. Proposition 3 (`LHPD25_v3.tex:322`) asks only that $\sigma$ be *"a separable state"* (unlike
     line 306, which assumes $\sigma$ is closest to $\rho$), without an anchor proximity hypothesis
     guaranteeing $\operatorname{Tr}(\mathcal{W}\rho) < 0$.
- **Lean 4 counterexamples** (`Papers/arxiv_2507_17435/RobustWitnessAndSeparableBall.lean`):
  1. `exists_errata_robustWitness_maximization_counterexample`: takes
     $\rho = |\Phi^+\rangle\langle\Phi^+|$, $\sigma = I/4$, $\eta = 1$, and
     $\phi = |01\rangle\langle 01|$ maximizing $\mathrm{Re}\,\operatorname{Tr}((\sigma - \rho)\phi')$ over two-qubit
     pure product states, and exhibits $\tau = |00\rangle\langle 00| \in \mathcal{S}_2$ with
     $\mathrm{Re}\,\operatorname{Tr}(\mathcal{W}\tau) < 0$.
  2. `exists_errata_robustWitness_bad_anchor_counterexample`: under the corrected minimization LMO
     and exact $\eta = 1$, takes $\rho = \tfrac{1}{2}|\Phi^+\rangle\langle\Phi^+| + \tfrac{1}{2}\frac{I}{4}$,
     anchor $\sigma = |01\rangle\langle 01| \in \mathcal{S}_2$, and minimizer $\phi = |00\rangle\langle 00|$,
     giving $\mathrm{Re}\,\operatorname{Tr}(\mathcal{W}\rho) > 0$ so `¬ CertifiesKEntanglement _ 2 𝒲 ρ`.
- **Proved repair**:
  - With minimization $\beta = \min_{\phi' \in S} \mathrm{Re}\,\operatorname{Tr}((\sigma-\rho)\phi')$ on a
    centered shrinking subset `IsCenteredSeparableShrink α k η S` and tracelessness of $\sigma-\rho$
    (`re_trace_sub_mul_centeredShrink`), nonnegativity on $\mathcal{S}_k$ holds unconditionally
    (`re_trace_robustWitness_mul_nonneg`).
  - Entanglement certification holds for `σ = closestSeparableState α k ρ` whenever
    `1 - ‖σ - ρ‖ < η` (`certifiesKEntanglement_robustWitness_closestSeparableState`) and for any
    anchor $\sigma \in \mathcal{S}_k$ within an explicit neighborhood of the closest separable state
    (`certifiesKEntanglement_robustWitness_of_near_closest`,
    `exists_radius_certifiesKEntanglement_robustWitness`).

---

### 3. Sphere $\varepsilon$-net homothetic distance bound in Appendix C.1 (Observation 9, `LHPD25_v3.tex:1240-1242`)

- **Compiled statement**: *"An $\varepsilon$-net of $S$ has homothetic distance
  $\eta \geq \sqrt{1 - \frac{\varepsilon^2}{2}}$ with respect to $B$."*
- **Mathematical discrepancy**: An $\varepsilon$-net $X \subset S^{d-1}$ guarantees
  $\eta \ge 1 - \varepsilon^2 / 2$ (for $\varepsilon < \sqrt{2}$), not $\sqrt{1 - \varepsilon^2 / 2}$.
  Equivalently, $\eta B \subset \mathrm{conv}(X)$ implies $X$ is a $\sqrt{2(1 - \eta^2)}$-net (and a
  $\sqrt{2(1 - \eta)}$-net), whereas the reverse implication loses a square root in the worst case.
- **Lean 4 counterexample**: `Papers.arxiv_2507_17435.exists_errata_sphereNet_homotheticDist_lt_sqrt`
  in `Papers/arxiv_2507_17435/SphereEpsilonNet.lean` proves that the $2$-dimensional cross-polytope
  vertex set $X = \{(\pm 1, 0), (0, \pm 1)\} \subset \mathbb{R}^2$ is a `(4 / 5)`-net of $S^1$ with
  `homotheticDist (closedBall 0 1) X ≤ 1 / √2 < √(1 - (4/5)² / 2)`.
- **Proved repair**: `one_sub_sq_div_two_smul_closedBall_subset` and `isInnerApprox_of_isSphereNet`
  prove the sharp forward bound `1 - ε² / 2 ≤ homotheticDist (closedBall 0 1) X` for every
  closed-hull sphere $\varepsilon$-net ($\varepsilon < \sqrt{2}$), while
  `isSphereNet_of_homotheticDist_smul` establishes both converse directions.

---

### 4. Subsimplex diameter bound in Appendix C.3 Proposition 13 (`LHPD25_v3.tex:1311-1315`)

- **Compiled statement**: *"Consider a regular $(d-1)$-simplex with edge length $s$. For $d\leq 3$
  or $n=1$, the diameters of its subsimplices are all $\frac{s}{n}$; in the other cases, they are
  at most $\frac{s\sqrt{2}}{n}$."*
- **Mathematical discrepancy**: By edgewise coordinate differences, consecutive-sum displacements on
  a regular $(d-1)$-simplex can aggregate up to $\min(n, \lfloor d / 2 \rfloor)$ disjoint edge
  differences, yielding worst-case diameter $(s / n)\sqrt{\min(n, \lfloor d / 2 \rfloor)}$. Thus
  $s\sqrt{2}/n$ holds whenever $d \le 5$ or $n \le 2$, but fails for $d \ge 6$ and $n \ge 3$.
- **Lean 4 counterexample**: `Papers.arxiv_2507_17435.exists_errata_propRegular_diam_gt` in
  `Papers/arxiv_2507_17435/CrossPolytopeNet.lean` constructs a regular $5$-simplex (`d = 6`) of edge
  length $s = \sqrt{2}$ and an explicit `n = 3` edgewise subsimplex whose diameter exceeds
  $s\sqrt{2}/3$.
- **Proved repair**:
  - Universal sharp bound: `diam_edgewiseSubsimplex_closedSimplex_le` proves diameter
    $\le (s/n)\sqrt{\min(n, \lfloor d/2 \rfloor)}$.
  - Exact case $2 \le d \le 3$ or $n = 1$: `diam_edgewiseSubsimplex_closedSimplex_eq_div` proves
    diameter $= s/n$.
  - Corrected $s\sqrt{2}/n$ regime: `diam_edgewiseSubsimplex_closedSimplex_le_sqrt_two` proves
    diameter $\le s\sqrt{2}/n$ for $d \le 5$ or $n \le 2$.

---

### 5. Cross-polytope facet vertex count & homothetic bound in Appendix C.3 Example (`LHPD25_v3.tex:1329` & Eq. (C5), `LHPD25_v3.tex:1332`)

- **Compiled statements**:
  1. `LHPD25_v3.tex:1329`: *"Each facet gives rise to $\binom{n+d}{d}$ vertices of $X_n$ (the $(n+1)$-th
     $(d-1)$-simplex number), so that the total cardinality of $X_n$ is lower than
     $2^d\binom{n+d}{d}$."*
  2. `LHPD25_v3.tex:1332` (Eq. (C5)): *"$\eta_n \geq \frac{n}{\sqrt{n^2 + 2(d-1)}}$"* (followed by
     Eq. (C6) at `LHPD25_v3.tex:1336` with the same $2(d-1)$ factor).
- **Mathematical discrepancies**:
  1. The edgewise $n$-subdivision of a $(d-1)$-simplex facet has $\binom{n+d-1}{d-1}$ grid vertices
     (the $(n+1)$-st $(d-1)$-simplex number, strictly smaller than $\binom{n+d}{d}$); hence the
     total cardinality bound $|X_n| < 2^d \binom{n+d}{d}$ holds strictly with room to spare, while
     the per-facet count is $\binom{n+d-1}{d-1}$.
  2. Eq. (C5) inherits Proposition 13's factor $2$. Because every point of $X_n$ lies in the radial
     projection of an $n$-grid facet point and thus has at most $n$ nonzero coordinates, Cauchy–Schwarz
     against $\frac{1}{\sqrt{d}}(1,\dots,1)$ gives the universal upper bound
     $\eta_n \le \sqrt{n/d}$. At $d = 8, n = 3$, this gives
     $\eta_3 \le \sqrt{3/8} < 3 / \sqrt{3^2 + 2(8-1)} = 3/\sqrt{23}$.
- **Lean 4 counterexamples** (`Papers/arxiv_2507_17435/CrossPolytopeNet.lean`):
  - Exact per-facet count vs. upper bound: `ncard_crossFacetSimplex_vertices` proves
    `(n + (d - 1)).choose (d - 1)` vertices per facet and `ncard_crossPolytopeNet_lt` proves the
    strict inequality `< 2^d * (n + d).choose d`.
  - Refutation of Eq. (C5) at $d = 8, n = 3$:
    `exists_errata_crossPolytopeNet_homotheticDist_lt` (derived via the general upper bound
    `homotheticDist_crossPolytopeNet_le_sqrt_div`).
- **Proved repair**:
  - Repaired universal bounds for all $d \ge 2, n \ge 1$:
    `repaired_homotheticDist_crossPolytopeNet_ge` replaces $2(d-1)$ by $(d-1)\min(n, \lfloor d/2 \rfloor)$,
    and `isSphereNet_crossPolytopeNet_repaired` gives the matching repaired Eq. (C6) radius.
  - Paper's verbatim Eqs. (C5)–(C6) hold for $d \le 5$ or $n \le 2$
    (`homotheticDist_crossPolytopeNet_ge_of_le_five_or_le_two`,
    `isSphereNet_crossPolytopeNet_of_le_five_or_le_two`).
  - Polynomial scaling $O(\varepsilon^{-(d-1)})$ beating $(1 + 2/\varepsilon)^d$ still holds in all
    dimensions $d \ge 2$ (`exists_crossPolytopeNet_isSphereNet_ncard_le`,
    `tendsto_crossPolytopeNet_card_div_implicit`), with Eq. (C7)'s exact leading constant proved for
    $2 \le d \le 5$ (`tendsto_crossPolytopeNet_leading_const_of_le_five`).

---

### 6. Maximally entangled state white-noise threshold in Appendix F2 (`LHPD25_v3.tex:1696`)

- **Compiled statement**: *"We have known the robustness threshold $p = 1/(d+1)$ for the local
  dimension $d$."* (Referring to $\rho_{\Phi_d^+}(p) = (1-p)|\Phi_d^+\rangle\langle\Phi_d^+| + p\frac{I}{d^2}$.)
- **Mathematical discrepancy**: The fraction $1/(d+1)$ is the *visibility* $1 - p$ rather than the
  white-noise probability $p$; the isotropic separability threshold is $p = d/(d+1)$ (which matches
  the paper's own two-qubit value $2/3$ at $d = 2$ in Table II). At $p = 1/(d+1)$ for any $d \ge 2$,
  the state has maximally-entangled overlap $\frac{d^3 + 1}{d^2(d+1)} > \frac{1}{d}$ and is therefore
  entangled.
- **Lean 4 counterexample**: `Papers.arxiv_2507_17435.isKEntangled_whiteNoiseState_maxEntangledState_inv_succ`
  and `re_trace_maxEntangledState_mul_whiteNoiseState_inv_succ` in
  `Papers/arxiv_2507_17435/NoiseChannels.lean` prove `IsKEntangled (fun _ : Fin 2 ↦ Fin d) 2` at
  $p = 1/(d+1)$ for every $d \ge 2$.
- **Proved repair**: `isKEntangled_whiteNoiseState_maxEntangledState_of_lt` and
  `d_div_add_one_le_whiteNoiseThreshold_maxEntangledState` prove entanglement for all
  $0 \le p < d/(d+1)$ and the lower bound $d/(d+1) \le \mathrm{whiteNoiseThreshold}(|\Phi_d^+\rangle\langle\Phi_d^+|)$,
  matching the exact two-qubit threshold $2/3$ (`whiteNoiseThreshold_twoQubitPhiPlus_eq`).
