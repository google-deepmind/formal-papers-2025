# Formalization of `arXiv:2507.20386`: The Augmented Mixing Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, algorithm, stopping criteria,
counterexamples, and combinatorial SDP relaxations from:

> Daniel Brosch, Jan Schwiddessen, and Angelika Wiegele, *The Augmented Mixing Method: Computing
> High-Accuracy Primal-Dual Solutions to Large-Scale SDPs via Column Updates*,
> `arXiv:2507.20386` (published in *Optimization Methods and Software*, DOI
> `10.1080/10556788.2026.2683647`).

## Formalization Notes

Notes comparing `main.tex` (`arXiv:2507.20386`, DOI
`10.1080/10556788.2026.2683647`) against the Lean 4 formalization under `Papers.arxiv_2507_20386`.

### 1. Constant term in the displayed augmented Lagrangian evaluation (`main.tex:584`)

- **Source location**: Section 4.5, Eq. (18) (`main.tex:583–584`).
- **Printed formula**: For the two-block $1\times 1$ SDP (`counterExampleMultiSdp`) with
  $v_1 = 0$ and $y = (2, -2)^\top$, `main.tex` line 584 prints:
  $$\mathcal{L}(0, v_2, y; \mu) = 1 + \frac{\mu}{2}(2 - v_2^2)^2 + \frac{\mu}{2}(1 - v_2^2)^2.$$
- **Actual value**: Substituting $v_1 = 0$ and $y = (2, -2)^\top$ into the defining equation on
  `main.tex:577` gives
  $$\mathcal{L}(0, v_2, (2, -2)^\top; \mu) = 2(2 - v_2^2) - 2(1 - v_2^2) + \frac{\mu}{2}(2 - v_2^2)^2 + \frac{\mu}{2}(1 - v_2^2)^2 = 2 + \frac{\mu}{2}(2 - v_2^2)^2 + \frac{\mu}{2}(1 - v_2^2)^2.$$
  Notice that at $v_2 = \sqrt{1.5}$, this equals $2 + \frac{\mu}{2}(0.5)^2 + \frac{\mu}{2}(0.5)^2$,
  matching the evaluation in `main.tex:582` at $v_1 = 0$. The qualitative conclusions of Section 4.5
  (global minimality in $v_2$ at $\sqrt{3/2}$, strict local maximality in $v_1$ at $0$, and
  $(+1, -1)^\top$ dual drift) are unaffected.
- **Lean verification** (`Papers/arxiv_2507_20386/StallingCounterexample.lean`):
  - `counterExampleMultiSdp_slater_and_linearIndep` and
    `counterExampleMultiSdp_kkt_and_unique_optimal` verify all standing assumptions of the paper
    (linear independence and primal-dual Slater strict feasibility).
  - `augLag_counterExample_zero_v2` proves the exact formula with constant term `2`.
  - `counterExample_line584_discrepancy` proves that the LHS differs from
    `1 + (μ / 2) * (2 - v₂ ^ 2) ^ 2 + (μ / 2) * (1 - v₂ ^ 2) ^ 2` for every `v₂, μ : ℝ`.

### 2. Independent $\ell_2$ RHS normalization in mixed equality/inequality scaling (`main.tex:450-467`)

- **Source location**: Section 4.1 (`main.tex:450–467`).
- **Observation**: The scaling rules normalize each matrix by its Frobenius norm and then normalize
  $\bar{a}$ and $\bar{b}$ separately to unit $\ell_2$-norm ($\tilde{a} = \bar{a}/\|\bar{a}\|_2$,
  $\tilde{b} = \bar{b}/\|\bar{b}\|_2$). When both equality and inequality constraints are present
  ($m_a > 0, m_b > 0$) and $\|\bar{a}\|_2 \ne \|\bar{b}\|_2$, a single uniform matrix rescaling
  $X \mapsto \delta X'$ cannot preserve both constraint systems simultaneously, and optimal
  solutions of the scaled problem need not scale back to optimal solutions of the original problem.
- **Lean formalization** (`Papers/arxiv_2507_20386/DualPenaltyAndScaling.lean`):
  - `MixedSdp.scaleWith_isKktTriple_iff`, `MixedSdp.scaleSdp_isKktTriple_iff`,
    `MixedSdp.scaleSdp_isKktTriple_iff_pureEq`, and `MixedSdp.scaleSdp_isKktTriple_iff_pureIneq`
    establish exact primal/dual/KKT equivalence whenever a common positive RHS scale factor $\delta$
    is used (including when $\|\bar{a}\|_2 = \|\bar{b}\|_2$ or one constraint block is absent).
  - `scaleSdp_ratio_shift_counterexample` constructs a strictly Slater-feasible, linearly
    independent `MixedSdp 2 1 1` instance with $\|\bar{a}\|_2 = 2 \ne 1 = \|\bar{b}\|_2$ where
    no scalar multiple $\delta \cdot X'$ of any optimal solution $X'$ to `scaleSdp P` is primal
    feasible and optimal for `P`.

## Source & Attribution

- **Title**: *The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to Large-Scale SDPs via Column Updates*
- **Author(s)**: Daniel Brosch, Jan Schwiddessen, Angelika Wiegele
- **Copyright**: Copyright © 2026 Daniel Brosch, Jan Schwiddessen, Angelika Wiegele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20386 (`arXiv:2507.20386v2`); DOI: https://doi.org/10.1080/10556788.2026.2683647; Published (math.OC, DOI 10.1080/10556788.2026.2683647)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: All formulations are stated on canonical `Mathlib`, `TauCeti`, and
  `PaperLib` types (`Matrix.SymmFrobenius`, `ProperCone.psdCone`, `ProperCone.nonnegOrthant`,
  `Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge`, `SimpleGraph.lovaszTheta`,
  `SimpleGraph.schrijverTheta`, `FacilityLayout.betweennessIndicator`,
  `SimpleGraph.edgeCutCount`, and `SimpleGraph.lapMatrix`).
- **Mathematical scope**: The formalization covers every mathematical model, equivalence,
  analytical identity, dual/penalty update rule, scaling invariance theorem, KKT stopping
  criterion, multi-block reduction, Section 4.5 counterexample, and Section 5 combinatorial and
  random SDP formulation/soundness result in `main.tex` (`arXiv:2507.20386`). In Section 5.5
  (`main.tex:969`), `edgeExpansion_sdp_soundness` assumes `3 ≤ n`, matching the explicit source
  hypothesis $|V| = n \ge 3$.
- **Non-formalized empirical and software material**: As noted by the authors (Section 4.5,
  `main.tex:563`), the Augmented Mixing Method does not admit general global convergence guarantees
  (illustrated by the stalling and slow-convergence counterexamples formalized in Section 4.5).
  Empirical solver benchmarks, runtime/accuracy tables, performance profile plots (Section 5,
  Tables 2–9, Figures 1–6), and Julia software/floating-point implementation details
  (Sections 4.6–4.7 beyond `AugMixingParams`, and Section 5.7) are computational/software
  experiments rather than mathematical theorems and are not formalized.
- **Discrepancies**: See `## Formalization Notes` for a printed-constant discrepancy in
  `main.tex:584` (`counterExample_line584_discrepancy`) and a note on Section 4.1 RHS
  normalization (`scaleSdp_ratio_shift_counterexample`).

## Module Overview & Source Correspondence

All nine standalone modules reside under [`Papers/arxiv_2507_20386/`](Papers/arxiv_2507_20386/)
inside `namespace Papers.arxiv_2507_20386`:

1. [`MixedSDP.lean`](Papers/arxiv_2507_20386/MixedSDP.lean) — **Sections 1, 2.1, 3.1**: mixed linear SDPs `(SDP)` and
   `(DSDP)` (`MixedSdp`), weak duality, exact zero-gap KKT characterization, Slater strong duality
   (`slater_strong_duality_kkt`), equality Burer–Monteiro equivalence (`bm_eq_sdp_equiv`), and
   Barvinok–Pataki rank equivalence (`barvinokPatakiRank`, `bm_mixedSdp_equiv_of_triangle_ge`).
2. [`AugmentedLagrangian.lean`](Papers/arxiv_2507_20386/AugmentedLagrangian.lean) — **Section 3.2**: slack-variable
   augmented Lagrangian (`augLagWithSlack`), Rockafellar slack elimination (`augLag`,
   `augLag_eq_iInf`), active-set expansion (`activeIneqFinset`), exact Frobenius gradient
   (`augLagGrad`), `ContDiff ℝ 1` smoothness, and KKT stationarity.
3. [`DualPenaltyAndScaling.lean`](Papers/arxiv_2507_20386/DualPenaltyAndScaling.lean) — **Sections 3.4, 4.1, 4.2, 4.7**:
   equality and projected inequality dual updates (`dualEqUpdate`, `dualIneqUpdate`), active set
   $\mathcal{I}$, `penaltyRatio`, collinear geometric contraction, `penaltyUpdate`, data scaling
   (`MixedSdp.scaleWith`, `MixedSdp.scaleSdp`, `scaleSdp_ratio_shift_counterexample`), column
   sweep orders (`cyclicOrder`, `shuffledOrder`, `doubleSweepOrder`), and `AugMixingParams`.
4. [`StoppingAndMultiBlock.lean`](Papers/arxiv_2507_20386/StoppingAndMultiBlock.lean) — **Sections 4.3, 4.4**: projected
   dual slack `dualSlackProj`, relative KKT errors (`pinf`, `gap`, `dinf`, `compl`,
   `complApprox`), `zero_error_iff_kkt`, multi-block SDPs (`MultiBlockSdp`, `blockDiagSymm`,
   `MultiBlockSdp.toMixedSdp`), and multi-block Barvinok–Pataki / initial penalty formulas.
5. [`ColumnUpdates.lean`](Papers/arxiv_2507_20386/ColumnUpdates.lean) — **Sections 2.2, 3.3, 3.5**: mixing method closed-form
   unit-sphere column update (`mixingColUpdate`), single-column subproblems (`augLagCol`,
   `augLagColGrad`, `meetsSubproblemStop`), incremental rank-2 constraint evaluations (`eqColMat`,
   `ineqColMat`, `eqOp_bmFactor_replaceCol_incr`), and Algorithm 1 outer step (`augMixingOuterStep`).
6. [`StallingCounterexample.lean`](Papers/arxiv_2507_20386/StallingCounterexample.lean) — **Section 4.5 (Eq. (18), `main.tex:565-589`)**:
   two-block $1\times 1$ SDP (`counterExampleMultiSdp`, `counterExampleMixedSdp`), Slater/KKT
   uniqueness, strict local maximum at $v_1 = 0$, global minimum at $v_2 = \sqrt{3/2}$,
   `counterExample_line584_discrepancy`, and unbounded $(+1, -1)^\top$ dual drift under arbitrary
   positive penalty schedules (`counterExample_stalling_for_any_penalty_schedule`).
7. [`SingleBlockStalling.lean`](Papers/arxiv_2507_20386/SingleBlockStalling.lean) — **Section 4.5 (`main.tex:586-588`)**:
   single $2\times 2$ block reformulation (`counterExampleSingleBlock3Eq`) with explicit
   $2 X_{01} = 0$ constraint, Slater/KKT uniqueness, and local-extremum / dual-drift analysis.
8. [`SlowConvergenceCounterexample.lean`](Papers/arxiv_2507_20386/SlowConvergenceCounterexample.lean) — **Section 4.5 (`main.tex:590-605`)**:
   $3\times 3 + 1\times 1$ slow-convergence SDP (`slowConvergenceMultiSdp`), strict primal and dual
   optimal uniqueness (`slowConvergence_kkt_and_unique_optimal`), shrinking dual steps, and
   penalty growth (`slowConvergence_nearOpt_small_dual_step`).
9. [`CombinatorialSDPs.lean`](Papers/arxiv_2507_20386/CombinatorialSDPs.lean) — **Section 5**: Max-Cut QUBO and
   triangle-strengthened SDP (`maxCutSize_le_metSdpOptVal`), Lovász $\vartheta$ and Schrijver
   $\vartheta'$ (`indepNum_le_thetaPrimeSdpOptVal_le_lovaszTheta`), SRFLP Anjos et al. relaxation
   (`srflpSdpOptVal_le_facObj`), edge expansion SDP/DNN relaxations (`edgeExpansion_sdp_soundness`,
   with $|V| = n \ge 3$ per Section 5.5, `main.tex:969`), and random SDP one-block and multi-block
   Slater feasibility (`randSdp_multiBlock_strong_duality`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers
lake exe axioms --module Papers.arxiv_2507_20386.CombinatorialSDPs
```
