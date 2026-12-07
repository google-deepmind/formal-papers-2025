# Combined Perturbation Bounds for Eigenstructure of Hermitian Matrices and Singular Structure of General Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between
`combinedbounds-arXiv.tex`
(`arXiv:2509.10688v1`, submitted `2025-09-12`) and the verified Lean 4 theorems, together with
compiling Lean counterexamples on genuine block-SVD decompositions satisfying every standing
hypothesis of the paper.

### 1. Remark 3.4: Non-strict threshold for positive singular-value gaps

- **Source location**: `combinedbounds-arXiv.tex`, Section 3,
  Remark 3.4 (lines 1079–1084 of `arXiv:2509.10688v1`).
- **Note**: Remark 3.4 states that
  `‖ΔB‖_2 ≤ min { ρ_j(0) / 2, σ_{j,min}(0) }`
  is a sufficient condition for `\hat{ρ}_{j,min} > 0` (citing Remark 2.2, which
  uses the strict inequality `2 ‖ΔA‖_2 < δ_j(0)` on line 572). When equality holds in either
  branch of the minimum, the perturbed singular values can collide or hit `0` at `t = 1`, giving
  `\hat{ρ}_{j,min} = 0`.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_10688.remark34_counterexample`
    ([SingularWitness.lean:431](Papers/arxiv_2509_10688/SingularWitness.lean#L431)) verifies both branches on genuine
    `3 × 2` full-column-rank two-block (`r = ![1, 1]`) perturbations with constant unitary frames
    `W(t) = I_3`, `V(t) = I_2` satisfying all hypotheses of Theorem 3.1 (`ΔB ≠ 0`,
    real-analyticity, unitarity, horizontal gauges):
    1. *Gap-collision branch*: `B = diag(3, 1; 0)`, `ΔB = diag(-1, 1; 0)`, `S_0(t) = [3 - t]`,
       `S_1(t) = [1 + t]`, where
       `opNorm ΔB = rhoBlock S 0 0 / 2 = 1 < 3 = sigmaBlockMin S 0 0`, yet
       `rhoBlock S 0 1 = 0` and `rhoHatBlockMin S 0 = 0`.
    2. *Null-singular-value branch*: `B = diag(1, 5; 0)`, `ΔB = diag(-1, 0; 0)`,
       `S_0(t) = [1 - t]`, `S_1(t) = [5]`, where
       `opNorm ΔB = sigmaBlockMin S 0 0 = 1 < 2 = rhoBlock S 0 0 / 2`, yet
       `sigmaBlockMin S 0 1 = 0` and `rhoHatBlockMin S 0 = 0`.
- **Formalized statement**: Replacing `≤` with strict `<` restores positivity and the full gap lower
  bound (`rhoHatBlockMin_ge_min_of_opNorm_lt_min` and `rhoHatBlockMin_pos_of_opNorm_lt_min` in
  [SingularLocalBounds.lean:298-337](Papers/arxiv_2509_10688/SingularLocalBounds.lean#L298-L337)): under
  `opNorm ΔB < min (rhoBlock S j 0 / 2) (sigmaBlockMin S j 0)`, we have
  `0 < min (rhoBlock S j 0 - 2 * opNorm ΔB) (sigmaBlockMin S j 0 - opNorm ΔB) ≤ rhoHatBlockMin S j`.

### 2. Proof of Theorem 3.2: Square-case gap equality `\hat{ρ}_{1,min} = ρ_{1,min}`

- **Source location**: `combinedbounds-arXiv.tex`, Section 3,
  closing sentence of the proof of Theorem 3.2 (line 1209 of `arXiv:2509.10688v1`).
- **Note**: Theorem 3.2 states two local inequalities: `(3.20)` under
  `‖ΔB‖_2 < \hat{ρ}_{1,min}`, and for `m = n` `(3.21)` under
  `‖ΔB‖_2 < ρ_{1,min}`. The theorem statements themselves are true; however, the closing line of
  the proof asserts that when `m = n`, `\hat{ρ}_{1,min} = ρ_{1,min}` and `(3.20)` reduces to
  `(3.21)`. In fact, `\hat{ρ}_{1,min} = \min_{0 ≤ t ≤ 1} \min { ρ_1(t), σ_{1,min}(t) }` is
  defined solely from the block singular-value spectra and can be strictly smaller than `ρ_{1,min}`
  even when `m = n` (and `(3.21)` holds under the weaker assumption `‖ΔB‖_2 < ρ_{1,min}`, without
  requiring `‖ΔB‖_2 < \hat{ρ}_{1,min}`).
- **Lean counterexample**: `Papers.arxiv_2509_10688.theorem32_square_gap_eq_counterexample`
  ([SingularWitness.lean:500](Papers/arxiv_2509_10688/SingularWitness.lean#L500)): for the `2 × 2` square two-block
  (`m = n = 2`, `r = ![1, 1]`) perturbation `B = diag(1, 5)`, `ΔB = diag(1/4, 0)` with
  `W(t) = V(t) = I_2`, `S_0(t) = [1 + t / 4]`, `S_1(t) = [5]`, every hypothesis of Theorem 3.1,
  Theorem 3.2 (`opNorm ΔB = 1/4 < rhoHatBlockMin S 0 = 1`), and Remark 3.5
  (`opNorm ΔB < rhoBlock S 0 0 / 3 = 4/3`) is satisfied, yet
  `rhoHatBlockMin S 0 = 1 < 15 / 4 = rhoBlockMin S 0` (`rhoHatBlockMin S 0 ≠ rhoBlockMin S 0`).
- **Amended proof**: `svd_single_block_combined_bound_square` and
  `svd_single_block_combined_bound_square_colSlice`
  ([SingularLocalBounds.lean:980-1060](Papers/arxiv_2509_10688/SingularLocalBounds.lean#L980-L1060)) prove `(3.21)`
  directly under `opNorm ΔB < rhoBlockMin S j₀` from the vanishing of the empty `m × (m - n)` null
  slice `tallNullSlice` in `svd_single_block_deriv_lower_bound_aux`, without assuming
  `\hat{ρ}_{1,min} = ρ_{1,min}`.

## Source & Attribution

- **Title**: *Combined perturbation bounds for eigenstructure of Hermitian matrices and singular structure of general matrices*
- **Author(s)**: Xiao Shan Chen, Hongguo Xu
- **Copyright**: Copyright © 2025 Xiao Shan Chen, Hongguo Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10688v1 (`arXiv:2509.10688v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, analytic decomposition theorems, lemmas,
theorems, corollaries, and remarks in
`combinedbounds-arXiv.tex`
(`arXiv:2509.10688v1`, 2025-09-12), isolated in `namespace Papers.arxiv_2509_10688`.

Every definition and theorem compiles in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms. Intended-domain joint satisfiability
is certified by explicit non-degenerate witnesses:
- `exists_hermitian_3x3_block_witness` (`3 × 3` two-block Hermitian pencil with rotated eigenspaces and `0 < ‖ΔA‖_2 < δ_0(0)/3 < δ_{0,min}`), and
- `exists_svd_3x2_block_witness` (`3 × 2` two-block rectangular pencil with rotated left and right singular subspaces and `0 < ‖ΔB‖_2 < min(ρ_0(0)/3, σ_{0,min}(0)/2) < \hat{ρ}_{0,min}`).

Two mathematical statement/proof discrepancies identified during formalization (the non-strict `≤`
gap-positivity condition in Remark 3.4 and the prose identity `\hat{ρ}_{1,min} = ρ_{1,min}` for
`m = n` in the proof of Theorem 3.2) are documented with compiling Lean counterexamples and sharp
repaired proofs in `## Formalization Notes`. Additionally, in equation `(3.28)` (line 1195) and the
display of Remark 3.6 (lines 1247 and 1250), `combinedbounds-arXiv.tex` prints the typographical
slip `\|\widetilde{W}_1 - \widetilde{W}_1\|_F^2` (which evaluates to `0`);
`exists_mem_Icc_svd_single_block_mvt` and `exists_mem_Icc_svd_single_block_mvt_square` prove the
sharp inequality with `\|W_{j_0}(1) - W_{j_0}(0)\|_F^2`.

## Upstream Foundations Reused

- **Mathlib**: `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `Matrix.Norms.Frobenius`,
  `Matrix.Norms.L2Operator`, continuous functional calculus `cfc`, `AnalyticOnNhd`, and
  `intervalIntegral`.
- **TauCeti**: `TauCeti.Analysis.Matrix.{HoffmanWielandt,SingularValues,Eigenvalues.Basic,L2OpNorm,Spectrum,EuclideanLin,OrthogonalRows}`,
  `TauCeti.Analysis.InnerProductSpace.{Projection.FrobeniusSine,Orthonormal.Overlap}`, and
  `TauCeti.Analysis.ODE.DysonSeries`.
- **PaperLib**: `PaperLib.Analysis.Matrix.OperatorNormFrobenius`,
  `PaperLib.Analysis.ODE.{AnalyticSystem,UnitaryPropagator}`, and
  `PaperLib.Optimization.RobustControl.Rellich.Global`.

## Module Architecture

| Module | Mathematical Role | Source Sections |
|:--- |:--- |:--- |
| [Papers/arxiv-2509.10688.lean](Papers/arxiv_2509_10688/) | Public umbrella re-exporting all 11 leaf modules | Sections 1–3 |
| [Foundations.lean](Papers/arxiv_2509_10688/Foundations.lean) | `frobNorm`, `opNorm`, `eigDown`, `singDown`, `tallDiagPad`, Hoffman–Wielandt/Mirsky, `sinThetaFrob`, `sinThetaOp` | Sec. 1 (Eq. (1.1)), Sec. 2 (Eq. (2.19)), Sec. 3 (Lemma 3.1) |
| [BlockCalculus.lean](Papers/arxiv_2509_10688/BlockCalculus.lean) | `blockEquiv`, `colSlice`, `blockDiagMat`, `tallSlice`, `tallNullSlice`, `tallBlockDiagPad`, `singValSet`, `matrixDeriv`, integral Jensen | Sec. 2 (Eq. (2.17)), Sec. 3 (Eqs. (3.2)–(3.3)) |
| [AnalyticRellich.lean](Papers/arxiv_2509_10688/AnalyticRellich.lean) | `IsEntrywiseAnalytic`, skew-Hermitian unitary ODEs, single-block gauge, Kato transport, global Rellich theorem | Sec. 2 (Lemma 2.1, Eq. (2.1)) |
| [AnalyticDecomp.lean](Papers/arxiv_2509_10688/AnalyticDecomp.lean) | Multi-block unitary gauge, horizontal Hermitian block decomposition, global real-analytic rectangular SVD, horizontal block SVD | Sec. 2 (Lemmas 2.1–2.2), Sec. 3 (Eq. (3.2), Lemma 3.2) |
| [HermitianBounds.lean](Papers/arxiv_2509_10688/HermitianBounds.lean) | `specGap`, `deltaBlock`, `deltaBlockMin`, `deltaGlobalMin`, multi-block & global combined bounds, `k=1` and `k=n` cases, Weyl homotopy | Sec. 2 (Theorem 2.1, Remarks 2.1–2.3) |
| [HermitianAngles.lean](Papers/arxiv_2509_10688/HermitianAngles.lean) | Li–Sun & Davis–Kahan bounds, `deltaCrossBlock`, multi-block `sinThetaOp` bound, local single-block bounds, MVT bound, `3 × 3` witness | Sec. 1 (Eqs. (1.2)–(1.3)), Sec. 2 (Remark 2.4, Theorem 2.2, Corollary 2.1, Remarks 2.5–2.6) |
| [SingularGaps.lean](Papers/arxiv_2509_10688/SingularGaps.lean) | `singGap`, `rhoBlock`, `sigmaBlockMin`, `rhoHatBlock`, `rhoBlockMin`, `rhoHatBlockMin`, `sigmaGlobalMin`, continuity/attainment, Sylvester bounds | Sec. 3 (Eqs. (3.9)–(3.17)) |
| [SingularBounds.lean](Papers/arxiv_2509_10688/SingularBounds.lean) | Global rectangular & square SVD combined bounds, global factor bounds, `1 × 1` phase alignment `P`, `k = 1` reductions | Sec. 3 (Theorem 3.1, Remarks 3.1–3.3) |
| [SingularLocalBounds.lean](Papers/arxiv_2509_10688/SingularLocalBounds.lean) | Mirsky homotopy gap lower bounds, repaired strict Remark 3.4, Remark 3.5 locality criteria, local single-block SVD bounds | Sec. 3 (Remark 3.4, Theorem 3.2, Remark 3.5) |
| [SingularAngles.lean](Papers/arxiv_2509_10688/SingularAngles.lean) | Single-block `sinThetaFrob` corollaries, `min(ρ/3, σ/2)` & `ρ/3` combined corollaries, Remark 3.6 MVT bounds | Sec. 3 (Corollary 3.1, Remarks 3.5–3.6) |
| [SingularWitness.lean](Papers/arxiv_2509_10688/SingularWitness.lean) | Full rank-one `P`-aligned global/blockwise bounds, Remark 3.4 & Theorem 3.2 counterexamples, `3 × 2` witness | Sec. 3 (Remark 3.2, Remark 3.4, Theorem 3.2 L1209) |

## Source Correspondence

- **Section 1**:
  - Eq. `(1.1)` (Hoffman–Wielandt): `frobNorm_eigDown_sub_le` (`Foundations.lean`)
  - Canonical angle definition & Eq. `(1.2)` (Davis–Kahan): `sinThetaMat`, `sinThetaFrob`, `sinThetaOp` (`Foundations.lean`), `davis_kahan_sinThetaFrob_le` (`HermitianAngles.lean`)
  - Eq. `(1.3)` (Li–Sun): `li_sun_combined_bound` (`HermitianAngles.lean`)
- **Section 2**:
  - Lemma 2.1: `exists_unitary_analytic_ode_right`, `exists_unitary_analytic_gauge_single` (`AnalyticRellich.lean`), `exists_unitary_analytic_block_gauge`, `exists_unitary_analytic_block_gauge_assembled` (`AnalyticDecomp.lean`)
  - Generalized analytic spectral decomposition, Eq. `(2.1)`: `exists_rellich_unitary_spectral`, `exists_rellich_unitary_spectral_affine` (`AnalyticRellich.lean`)
  - Lemma 2.2: `exists_hermitian_analytic_block_gauge_zero`, `exists_hermitian_analytic_block_decomp_of_analytic`, `exists_hermitian_analytic_block_decomp` (`AnalyticDecomp.lean`)
  - Theorem 2.1, Eq. `(2.7)`: `hermitian_multi_block_combined_bound` (`HermitianBounds.lean`)
  - Remark 2.1: `unitary_path_const_of_single_block_gauge`, `hermitian_single_full_block_hoffman_wielandt` (`HermitianBounds.lean`)
  - Remark 2.2: `deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin`, `deltaBlockMin_pos_of_two_mul_opNorm_lt` (`HermitianBounds.lean`)
  - Remark 2.3: `hermitian_global_gap_combined_bound`, `hermitian_rank_one_blocks_combined_bound` (`HermitianBounds.lean`)
  - Remark 2.4, Eqs. `(2.18)–(2.19)`: `sinThetaFrob_and_frame_dist_colSlice`, `hermitian_multi_block_sinThetaOp_bound` (`HermitianAngles.lean`)
  - Theorem 2.2, Eq. `(2.20)`: `hermitian_single_block_combined_bound` (`HermitianAngles.lean`)
  - Corollary 2.1, Eqs. `(2.26)–(2.27)`: `hermitian_single_block_sinTheta_combined_bound`, `hermitian_single_block_sinTheta_le` (`HermitianAngles.lean`)
  - Remark 2.5 (`‖ΔA‖_2 < δ_1(0)/3`): `opNorm_lt_deltaBlockMin_of_lt_div_three`, `hermitian_single_block_combined_bound_of_lt_div_three` (`HermitianAngles.lean`)
  - Remark 2.6 (`t_0 ∈ [0, 1]` MVT bound): `exists_hermitian_single_block_mvt_bound` (`HermitianAngles.lean`)
- **Section 3**:
  - Lemma 3.1, Eq. `(3.1)` (Mirsky): `frobNorm_singDown_sub_le` (`Foundations.lean`)
  - Analytic rectangular SVD, Eq. `(3.2)`, and Lemma 3.2, Eq. `(3.4)`: `exists_analytic_svd`, `exists_analytic_svd_affine`, `exists_svd_analytic_block_gauge_zero`, `exists_svd_analytic_block_decomp_of_analytic`, `exists_svd_analytic_block_decomp` (`AnalyticDecomp.lean`)
  - Theorem 3.1, Eqs. `(3.5)–(3.6)`: `svd_combined_bound`, `svd_combined_bound_square`, `svd_combined_bound_square_colSlice` (`SingularBounds.lean`)
  - Remark 3.1: `frobNorm_singDown_sub_sq_le_of_svd_combined` (`SingularBounds.lean`)
  - Remark 3.2: `exists_diag_unitary_phase_align`, `svd_combined_bound_global`, `svd_combined_bound_global_square`, `svd_single_block_const_square`, `svd_single_block_null_bound` (`SingularBounds.lean`), `svd_rank_one_blocks_combined_bound`, `svd_rank_one_blocks_combined_bound_square` (`SingularWitness.lean`)
  - Remark 3.4 (repaired strict `<`): `rhoHatBlockMin_ge_min_of_opNorm_lt_min`, `rhoHatBlockMin_pos_of_opNorm_lt_min` (`SingularLocalBounds.lean`), two-branch counterexample `remark34_counterexample` (`SingularWitness.lean`)
  - Theorem 3.2, Eqs. `(3.20)–(3.21)`: `svd_single_block_combined_bound`, `svd_single_block_combined_bound_square`, `svd_single_block_combined_bound_square_colSlice` (`SingularLocalBounds.lean`), prose counterexample `theorem32_square_gap_eq_counterexample` (`SingularWitness.lean`)
  - Corollary 3.1: `svd_single_block_sinTheta_bound`, `svd_single_block_sinTheta_bound_square` (`SingularAngles.lean`)
  - Remark 3.5: `opNorm_lt_rhoHatBlockMin_of_lt_min`, `opNorm_lt_rhoBlockMin_of_lt_div_three` (`SingularLocalBounds.lean`), `svd_single_block_combined_bound_of_lt_min`, `svd_single_block_combined_bound_square_of_lt_div_three` (`SingularAngles.lean`)
  - Remark 3.6: `exists_mem_Icc_svd_single_block_mvt`, `exists_mem_Icc_svd_single_block_mvt_square` (`SingularAngles.lean`)
