# Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO with Multiple Eavesdroppers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.14100v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Trace Normalization of the Null-Space AN Matrix $\mathbf{V}$ (Section II-A)

- **Source location**: `arXiv:2503.14100v1`, `journal.tex`, Section II-A,
  line 236 and Eq. (6) (lines 242–244).
- **Statement in source**: Line 236 states that the AN precoding matrix
  $\mathbf{V} \in \mathbb{C}^{N_{\mathrm{b}} \times N_{\mathrm{b}}}$ satisfies
  $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = N_{\mathrm{b}}$, and subsequently Eq. (6)
  defines
  $$\mathbf{V} = \mathbf{I}_{N_{\mathrm{b}}} - \mathbf{H}_{\mathrm{b}} \bigl(\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}\bigr)^{-1} \mathbf{H}_{\mathrm{b}}^{\mathrm{H}}.$$
- **Note**: Whenever the LUE channel matrix $\mathbf{H}_{\mathrm{b}} \in \mathbb{C}^{N_{\mathrm{b}} \times K}$ has full column rank (so $\mathbf{H}_{\mathrm{b}}^{\mathrm{H}}\mathbf{H}_{\mathrm{b}}$ is invertible), the matrix $\mathbf{V}$ in Eq. (6) is the orthogonal projection onto the orthogonal complement of $\operatorname{col}(\mathbf{H}_{\mathrm{b}})$. Consequently, $\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{V}$ and its trace is
  $$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = \mathrm{tr}(\mathbf{V}) = N_{\mathrm{b}} - K,$$
  which differs from $N_{\mathrm{b}}$ for every $K \ge 1$.
- **Formalized proof and concrete counterexample**:
  - General identity and inequality: `trace_conjTranspose_mul_nullSpaceANMatrix` and
    `trace_conjTranspose_mul_nullSpaceANMatrix_ne` in `Papers.arxiv_2503_14100.SystemModel`.
  - Concrete 3-antenna UPA counterexample ($N_{\mathrm{b}} = 3$, $K = 1$,
    $\mathbf{H}_{\mathrm{b}} = [1, 0, 0]^{\mathrm{T}}$):
    `trace_conjTranspose_mul_nullSpaceANMatrix_witnessHb3` in
    `Papers.arxiv_2503_14100.PerformanceAnalysis`, which proves
    $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = 2 \ne 3 = N_{\mathrm{b}}$.
- **Amended power-budget statement and downstream impact**: With the paper's power factors
  $\epsilon_{\mathrm{s}} = \epsilon P_{\mathrm{b}} / K$,
  $\epsilon_{\mathrm{a}} = (1 - \epsilon) P_{\mathrm{b}} / N_{\mathrm{b}}$, and
  $\|\mathbf{W}\|_{\mathrm{F}}^2 \le K$, the actual average transmit power of
  $\mathbf{x} = \sqrt{\epsilon_{\mathrm{s}}}\mathbf{W}\mathbf{s} + \sqrt{\epsilon_{\mathrm{a}}}\mathbf{V}\mathbf{z}_{\mathrm{a}}$
  satisfies
  $$\epsilon_{\mathrm{s}}\|\mathbf{W}\|_{\mathrm{F}}^2 + \epsilon_{\mathrm{a}}\|\mathbf{V}\|_{\mathrm{F}}^2 \le \epsilon P_{\mathrm{b}} + (1 - \epsilon) P_{\mathrm{b}} \frac{N_{\mathrm{b}} - K}{N_{\mathrm{b}}} \le P_{\mathrm{b}},$$
  proved in `signalPowerFactor_mul_frobeniusNormSq_add_anPowerFactor_mul_nullSpaceANMatrix_le`
  (`Papers.arxiv_2503_14100.SystemModel`). In particular, the total transmit-power budget $P_{\mathrm{b}}$ is still satisfied (with a factor $(N_{\mathrm{b}} - K)/N_{\mathrm{b}}$ on the AN term, which approaches $1$ in the XL-MIMO regime $N_{\mathrm{b}} \gg K$), and all downstream spectral efficiency, SCA, and GSS derivations in Sections II–IV remain valid as written since they use $\mathbf{V}$ directly via Eq. (6) and $\epsilon_{\mathrm{a}} = (1 - \epsilon) P_{\mathrm{b}} / N_{\mathrm{b}}$.

## Source & Attribution

- **Title**: *Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO with Multiple Eavesdroppers*
- **Author(s)**: Xiangjun Ma, Ali Arshad Nasir, Daniel Benevides da Costa
- **Copyright**: Copyright © 2025 Xiangjun Ma, Ali Arshad Nasir, Daniel Benevides da Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14100 (`arXiv:2503.14100v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers the compiled mathematical definitions, optimization problems, analytical
bounds, derivative formulas, stationary-point approximations, unimodality and golden section search
convergence results, algorithmic building blocks, and theoretical performance comparisons of
`arXiv:2503.14100v1` (`journal.tex`) under standard Lean axioms,
importing the reusable golden section search theory from
`PaperLib.Optimization.GoldenSectionSearch.Basic` and using zero custom axioms or megatheorems.

- **Carrier interoperability**: Channel inner products, squared vector norms, Frobenius norms,
  Kronecker array-response factorizations, and convexity/concavity statements are bridged directly
  to canonical Mathlib types (`EuclideanSpace ℂ (Fin Nb)`, `Matrix.Norms.Frobenius`,
  `Matrix.kronecker`, `Convex`, `ConvexOn`, `ConcaveOn`).
- **Figures and simulations**: The arXiv source package does not include the `Figure1.eps` graphic,
  so only the UPA dimensions, centered indices, and spherical-wave/far-field coordinate expressions
  explicitly stated in `journal.tex` are formalized. Numerical Monte Carlo simulations and CVX
  solver curves reported in Figures 2–3 of Section IV are represented by their underlying
  analytical theorems (urban microcell path-loss monotonicity, end-to-end far-field LoS zero-secrecy
  collapse versus near-field Fresnel distance discrimination, strict secrecy-rate enhancement from
  null-space artificial noise injection, single-user versus multi-user interference comparison, and
  the $\mathrm{S}_2 \ge \mathrm{S}_1$ performance upper bound).
- **Formalization notes**: One Section II-A trace discrepancy between `journal.tex` line 236 and Eq. (6)
  is documented with a formalized counterexample and repaired power-budget theorem in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I & II-A, Eqs. (1)–(4c) (Notations, UPA geometry, NF/FF array responses & multipath channels) | `Papers.arxiv_2503_14100.ChannelModel` | `posPart`, `channelInner`, `channelInner_eq_inner`, `vecNormSq_eq_norm_sq`, `frobeniusNormSq_eq_norm_sq`, `UPADims`, `centeredIndex`, `phaseX`, `phaseZ`, `arrayResponseX`, `arrayResponseZ`, `arrayResponsePair_eq_kronecker`, `losChannelRow`, `multipathChannelRow`, `losChannelFarFieldVec_collinear` |
| Section II-A & II-B, Eqs. (5a)–(8) (Precoding, null-space AN $\mathbf{V}$, spectral efficiency $R_{u,k}$, Problem $\mathcal{P}_0$) | `Papers.arxiv_2503_14100.SystemModel` | `signalPowerFactor`, `anPowerFactor`, `precodedSignal`, `receivedSignal`, `nullSpaceANMatrix`, `trace_conjTranspose_mul_nullSpaceANMatrix`, `signalPowerFactor_mul_frobeniusNormSq_add_anPowerFactor_mul_nullSpaceANMatrix_le`, `spectralEfficiencyRaw`, `spectralEfficiency`, `lueRate`, `eveRate`, `secrecyRate`, `minSecrecyRate`, `IsFeasibleP0`, `IsOptimalP0`, `isCompact_isFeasibleBeamfocusing`, `continuous_minSecrecyRate` |
| Section III-A, Lemma 1, Eqs. (10a)–(10b) (Two-sided log-SINR SCA bounds $f_1^{(t)}, f_2^{(t)}$) | `Papers.arxiv_2503_14100.SCABounds` | `logSINR`, `scaLowerBoundF1`, `scaUpperBoundF2`, `scaLowerBoundF1_self`, `scaUpperBoundF2_self`, `scaLowerBoundF1_le_logSINR`, `logSINR_le_scaUpperBoundF2`, `concaveOn_scaLowerBoundF1`, `convexOn_scaUpperBoundF2`, `convex_isFeasibleBeamfocusing` |
| Section III-A, Eqs. (9), (11)–(14) (Problems $\mathcal{P}_1$, $\mathcal{P}_2$, $\mathcal{P}_3$, maximizer existence & SCA ascent) | `Papers.arxiv_2503_14100.BeamfocusingOptimization` | `IsOptimalP1`, `exists_isOptimalP1`, `beamfocusingSurrogateF1`, `beamfocusingSurrogateF2`, `concaveOn_minScaSurrogate`, `IsOptimalP2`, `exists_isOptimalP2`, `IsFeasibleP3`, `IsOptimalP3`, `isOptimalP3_iff_isOptimalP2`, `convex_isFeasibleP3`, `exists_isOptimalP3`, `IsOptimalP3.minSecrecyRate_mono` |
| Section III-B & Algorithm 1, Eqs. (15)–(17) (Problem $\mathcal{P}_4$, derivative, roots, unimodality, GSS, MMSE init & two-stage ascent) | `Papers.arxiv_2503_14100.PowerAllocation` | `IsOptimalP4`, `lueRateParam`, `eveRateParam`, `secrecyRateDiffParam`, `hasDerivAt_secrecyRateDiff`, `concaveOn_lueRateParam`, `approxRootPlus`, `approxRootMinus`, `exactStationaryQuad`, `exists_isStrictlyUnimodalOn_secrecyRateParam`, `gssPowerAllocIter`, `gssPowerAllocIter_converges_of_unimodal`, `gssPowerAllocIter_width_lt_of_log_lt`, `isUnit_channelCov_add_noise`, `initialBeamfocusingMatrix`, `twoStage_step_minSecrecyRate_mono` |
| Remark 1, Eq. (18) & Section IV, Eq. (19) (Problem $\mathcal{P}_5$, upper bound $\mathrm{S}_2 \ge \mathrm{S}_1$, path loss, analytical comparisons & witnesses) | `Papers.arxiv_2503_14100.PerformanceAnalysis` | `minLueRate`, `IsOptimalP5`, `IsOptimalP5.eps_one_optimal`, `minSecrecyRate_le_of_isOptimalP5_isOptimalP0`, `urbanMicrocellLSFCdB`, `secrecyRate_eq_zero_of_same_dir_farField_los`, `phaseZ_ne_of_dist_ne`, `exists_secrecyRateDiffParam_gt_one_of_deriv_neg`, `lueRateParam_lt_zero_interferer`, `trace_conjTranspose_mul_nullSpaceANMatrix_witnessHb3`, `witness_upa3_full_nonvacuity`, `witness_multiuser_nonvacuity` |
