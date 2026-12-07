# Formalization of *On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Shibshankar Dey, Sanjay Mehrotra, and Anirudh Subramanyam,
> *On Solving Chance-Constrained Models with Gaussian Mixture Distribution*,
> `arXiv:2511.16960v1` (`math.OC`, 2025).

Compiled from `INFORMS-IJOC-Template.tex`.

## Scope

- **Mathematical scope**: All mathematical definitions, constructions, remarks, propositions, lemmas, theorems, and corollaries in Sections 1–3 and Appendices A–B are formalized faithfully under `namespace Papers.arxiv_2511_16960` and `PaperLib.Probability.GaussianTail.NormalCdfCurvature`, including Case-1 counterexamples and sharp repairs documented in [Formalization Notes](#formalization-notes) and a non-degenerate `n = 2, K = 2` joint non-vacuity witness for Theorem 2.
- **Computational / empirical sections**: Section 4 (*Numerical Experiments*) and Appendices C–D contain synthetic portfolio/supply-chain solver benchmarks, Gurobi runtime/MIP-gap tables, and plots rather than additional mathematical theorems.

## Module Map

### Supporting Reusable Infrastructure (`PaperLib`)

- [NormalCdfCurvature.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianTail/NormalCdfCurvature.lean): second derivative `normalCdfSecondDeriv`, strict convexity on `(-∞, 0]` and strict concavity on `[0, ∞)` of the standard normal CDF, curvature monotonicity (`Proposition 4` core), interval second-order Taylor secant/tangent bounds, and Gaussian tail inversion at `√(2 log(1/(2τ)))`.

### Paper Modules (`Papers.arxiv_2511_16960`)

- [Papers/arxiv_2511_16960.lean](Papers/arxiv_2511_16960/): public umbrella module re-exporting all 11 submodules below.
- [Defs.lean](Papers/arxiv_2511_16960/Defs.lean): `PolyhedralDomain`, `GmmChanceConstrainedProblem`, `gmmMeasure`, `chanceProb_eq_gmmProb`, standing Assumptions 1–4 (`AssumptionPosDef`, `AssumptionNonemptyInterior`, `AssumptionZeroInfeasible`, `AssumptionLICQ`), `IsUniformlyCompactNear`, `IsTauFeasible`, `IsTauOptimal`, Section 1 Remarks (random RHS, general affine uncertainty, rank-deficient covariance spectral reduction), and Proposition 1 (`prop:reformulation0`).
- [PwlApprox.lean](Papers/arxiv_2511_16960/PwlApprox.lean): `ValidBreakpoints`, outer tangent/secant parameters, and `\bar{\Phi}` (`barPhi`) properties (including Remark L603).
- [PwlInnerApprox.lean](Papers/arxiv_2511_16960/PwlInnerApprox.lean): inner secant/tangent parameters (repaired L803 indexing) and `\underline{\Phi}` (`underPhi`) properties.
- [PwlOuterModel.lean](Papers/arxiv_2511_16960/PwlOuterModel.lean): `SourceOuterH` counterexample (`prop2_source_sign_typo_counterexample`), repaired Proposition 2 (`OuterReformH`, `outerReformH_iff`), PWL-O model (`PwlOuterFeasible`, `pwlOuterFeasibleSet`, `pwlOuterOptVal`), and relaxation containment.
- [PwlInnerModel.lean](Papers/arxiv_2511_16960/PwlInnerModel.lean): Section 3.2 and Proposition 3 counterexamples (`prop3_source_zPos_typo_counterexample`, `prop3_source_omitted_hL_counterexample`, `prop3_source_tail_nonneg_counterexample`), repaired Proposition 3 (`InnerReformG`, `innerReformG_iff`), PWL-I model (`PwlInnerFeasible`, `pwlInnerFeasibleSet`, `pwlInnerOptVal`), restriction containment, and Remark L858–860 infeasibility witness (`exists_feasible_pwlInner_infeasible_witness`).
- [BreakpointError.lean](Papers/arxiv_2511_16960/BreakpointError.lean): Proposition 4 (`curvature_piecewise_monotone`), repaired Lemmas 1 & 5 (`barPhi_sub_cdf_le_global`, `cdf_sub_underPhi_le_global`), and omitted-tail counterexamples (`lemma1_omitted_tail_counterexample`, `lemma5_omitted_tail_counterexample`).
- [BreakpointComplexity.lean](Papers/arxiv_2511_16960/BreakpointComplexity.lean): adaptive step functions, Algorithms 1a–1b (`adaptiveOuterBreakpoints`, `adaptiveInnerBreakpoints`), Theorem 1 (`theorem1_outer_breakpoint_complexity`), Theorem 3 (`theorem3_inner_breakpoint_complexity`), and Algorithm 1b radicand-sign verification (`alg1b_source_radicand_neg_at_neg_one`).
- [ProbabilityRegularity.lean](Papers/arxiv_2511_16960/ProbabilityRegularity.lean): Lemma 2 (`continuousOn_gmmProb_feasibleSet`, `isCompact_feasibleSet`, `isUniformlyCompactNear_of_assumptions`), explicit gradient formula (`hasGradientAt_compProb_of_ne_zero`, `hasGradientAt_gmmProb_of_b_ne_zero`), repaired Lemma 3 (`contDiff_gmmProb_of_b_ne_zero`, `exists_open_nhd_X_contDiffOn_gmmProb`), and `b = 0` discontinuity counterexample (`lemma3_b_zero_discontinuous_at_zero_counterexample`).
- [ValueContinuity.lean](Papers/arxiv_2511_16960/ValueContinuity.lean): `chanceNonlinearProgram`, KKT/MFCQ bridge (`hasMFCQ_and_kkt_at_optimal`), attainment (`exists_isMinOn_feasibleSet`), and Lemma 4 (`optVal_abs_sub_le_of_mem_Icc`, `continuousAt_optVal`).
- [Optimality.lean](Papers/arxiv_2511_16960/Optimality.lean): uniform score lower bound (`exists_score_lowerBound_on_feasibleSet_of_ge`), clamped inclusions `P(θ + τ) ⊆ PWL-I(θ) ⊆ P(θ) ⊆ PWL-O(θ) ⊆ P(θ - τ)`, compactness/attainment of PWL-O and PWL-I, Theorem 2 (`theorem2_convergence_and_complexity`), and `τ̂`-optimality corollary (`corollary_tau_optimal_approx`).
- [OptimalityWitness.lean](Papers/arxiv_2511_16960/OptimalityWitness.lean): non-degenerate `n = 2, K = 2` joint non-vacuity witness (`nonvacuousWitnessProblem`, `nonvacuousWitnessDomain`, `theorem2_joint_hypotheses_nonvacuous`).

## Source & Attribution

- **Title**: *On Solving Chance-Constrained Models with Gaussian Mixture Distribution*
- **Authors / Creators**: Shibshankar Dey, Sanjay Mehrotra, Anirudh Subramanyam
- **Identifier / Source**: `arXiv:2511.16960v1` (<https://arxiv.org/abs/2511.16960>)
- **Copyright**: Copyright © 2025 Shibshankar Dey, Sanjay Mehrotra, Anirudh Subramanyam.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties (CC BY 4.0 Section 5)**: The original work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation and Non-Endorsement Notice**: This directory and its supporting `PaperLib` module constitute an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint. Modifications consist of translating mathematical definitions, statements, and proofs into Lean 4 and repairing localized preprint inaccuracies documented in [Formalization Notes](#formalization-notes) and file headers. No endorsement by the original authors is implied.

## Formalization Notes

This note records genuine mathematical discrepancies observed while formalizing `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`). Every item below admits a compiling counterexample and a sharp repair proved under standard Lean axioms in `Papers.arxiv_2511_16960`.

1. **Right-tail saturation remark for $\bar{\Phi}$ (`INFORMS-IJOC-Template.tex:603`)**:
   - *Source claim*: The remark immediately after the definition of $\bar{\Phi}(z; \check{z})$ states that $\bar{\Phi}(z; \check{z}) = 1$ for all $z \ge \check{z}_R$.
   - *Discrepancy*: At $z = \check{z}_R$, the rightmost tangent line through $(\check{z}_R, \Phi(\check{z}_R))$ has value $\Phi(\check{z}_R) < 1$, so $\bar{\Phi}(\check{z}_R; \check{z}) = \Phi(\check{z}_R) < 1$ (`Papers.arxiv_2511_16960.barPhi_at_zPos_last_lt_one`).
   - *Repair*: $\bar{\Phi}(z; \check{z}) = 1$ holds once $z \ge \check{z}_R + (1 - \Phi(\check{z}_R)) / \phi(\check{z}_R)$ (`Papers.arxiv_2511_16960.barPhi_eq_one_of_ge`).

2. **Proposition 2 sign typo and domain indexing (`INFORMS-IJOC-Template.tex:618–643`, `\label{prop:phi_pwl_outer_reformulation}` / `\label{eq:reform-outer-sub}`)**:
   - *Source claim*: Line 638 writes $-\underline{z} t_1 \le y_1$ (corresponding to `-t_0 zLo ≤ y_0` in zero-based indexing); line 628 omits the $[\underline{z}, \bar{z}]$ restriction inside $\mathcal{H}(\check{z})$ (writing $z, \zeta \in \mathbb{R}$ despite line 619 stating $(z, \zeta) \in [\underline{z}, \bar{z}] \times \mathbb{R}$); and line 625 writes $\bm{\alpha} \in \mathbb{R}_+^L$ (dimension $L$) while lines 634, 639, and 649 index $\alpha_0, \dots, \alpha_L$ ($L+1$ components).
   - *Discrepancy*: With $-\underline{z} t_0 \le y_0$ and $\underline{z} < \check{z}_{-L} < 0$, the active left-tail constraint forces $-\underline{z} \le y_0 \le \check{z}_{-L} < 0 < -\underline{z}$, rendering the entire left tail $[\underline{z}, \check{z}_{-L})$ infeasible in `SourceOuterH` (`Papers.arxiv_2511_16960.prop2_source_sign_typo_counterexample`).
   - *Repair*: Replacing $-\underline{z} t_0 \le y_0$ by $\underline{z} t_0 \le y_0$ and indexing $\alpha \in \mathbb{R}_+^{L+1}$ over $[\underline{z}, \bar{z}]$ in `OuterReformH` restores exact equivalence for all $z \in [\underline{z}, \bar{z}]$ (`Papers.arxiv_2511_16960.outerReformH_iff` and `Papers.arxiv_2511_16960.exists_barPhi_ge_iff_nonempty_outerReformH`).

3. **Section 3.2 tangent-index typo and Proposition 3 MIP formulation (`INFORMS-IJOC-Template.tex:803`, `811–856`, `\label{prop:phi_pwl_inner_reformulation}` / `\label{eq:reform-inner-sub}` / `\label{eq:ccp_pwl-inner}`)**:
   - *Source claim*:
     (a) Line 803 defines the negative-half-line tangent parameters using positive breakpoints: $h_i := \phi(\check{z}_i)$ and $h_i^0 := \Phi(\check{z}_i) - h_i \check{z}_i$.
     (b) Line 828 sums over $i \in [L-1]_0$, omitting $h_L$; line 829 imposes $h_L y_1 + h_L^0 t_1 \ge 0$; line 830 writes $-\underline{z} t_1 \le y_1$; line 820 declares $\mathbf{y} \in \mathbb{R}^3$ while referencing $y_4$; and in `\label{eq:ccp_pwl-inner}`, line 843 writes $\hat{\Phi}(z_k)$ instead of $\underline{\Phi}(z_k)$ while line 852 omits $\mathfrak{z}_k$ in $(\bm{\alpha}_k, \mathbf{t}_k, \mathbf{y}_k, z_k, \zeta_k) \in \mathcal{G}(\check{z})$.
   - *Discrepancies*:
     - Evaluating $\phi(\check{z}_1) z + (\Phi(\check{z}_1) - \phi(\check{z}_1)\check{z}_1)$ at $z = -1$ with $\check{z}_1 = 2$ strictly exceeds $\Phi(-1)$, violating $\underline{\Phi}(z) \le \Phi(z)$ (`Papers.arxiv_2511_16960.prop3_source_zPos_typo_counterexample`).
     - Omitting $h_L$ from the $t_2$ branch excludes valid interior points such as $(z, \zeta) = (-3/2, \Phi(-2))$ (`Papers.arxiv_2511_16960.prop3_source_omitted_hL_counterexample`).
     - Imposing $h_L y_1 + h_L^0 t_1 \ge 0$ (`L829`) excludes valid tail points such as $(z, \zeta) = (-10, 0)$ where $\underline{\Phi}(-10) = 0$ while $h_L(-10) + h_L^0 < 0$ (`Papers.arxiv_2511_16960.prop3_source_tail_nonneg_counterexample` derives the contradiction directly from `htail_nn`, i.e., $h_L y_0 + h_L^0 t_0 \ge 0$, without using $-\underline{z} t_0 \le y_0$).
   - *Repair*: Evaluating $h_i$ at $\check{z}_{-i}$ (`innerSlopeLeft`, `innerInterceptLeft`), splitting the left tail into flat $0$ ($t_0$) and linear $h_L$ ($t_1$), including all $L+1$ tangents under $t_2$, fixing the $\underline{z} t_0 \le y_0$ sign, and typing $y \in \mathbb{R}^5$ (`InnerReformG`) yields exactness (`Papers.arxiv_2511_16960.innerReformG_iff`).

4. **Algorithm 1b sign typos and Theorem 1 step-count off-by-one (`INFORMS-IJOC-Template.tex:738–768` [subtable `734–769`], `1608`, `1629`)**:
   - *Source claim*: Algorithm 1b computes $\Delta z_{-i} := \sqrt{2\tau / (\phi(\check{z}_{-i}) \check{z}_{-i})}$ with sign-inverted updates around $-1$, and Theorem 1's proof omits $+1$ for the final truncated step down to $0$ (Part 1) and up to $\check{z}_R$ (Part 2).
   - *Discrepancy*: At $\check{z}_{-1} = -1$, $\phi(-1) \cdot (-1) < 0$ (`Papers.arxiv_2511_16960.alg1b_source_radicand_neg_at_neg_one`).
   - *Repair*: Using $|\check{z}_{-i}|$ in the denominator, mirroring Algorithm 1a's positive steps onto $(-\infty, 0]$, and tracking the truncated endpoint steps (`adaptiveOuterBreakpoints_error_and_count`, `adaptiveInnerBreakpoints_error_and_count`) preserves the $9\sqrt{\log(1/\tau)/\tau}$ complexity bound (`Papers.arxiv_2511_16960.theorem1_outer_breakpoint_complexity`, `Papers.arxiv_2511_16960.theorem3_inner_breakpoint_complexity`).

5. **Lemmas 1 and 5 omitted tail assumptions (`INFORMS-IJOC-Template.tex:669–676` [proof `1438–1556`], `1666–1673` [proof `1675–1677`])**:
   - *Source claim*: Lemmas 1 and 5 state global approximation errors $\bar{\Phi}(z) - \Phi(z) \le \tau$ and $\Phi(z) - \underline{\Phi}(z) \le \tau$ assuming only step-size inequalities on $[0, \check{z}_R]$ and $[\check{z}_{-L}, 0]$, without assuming $1 - \Phi(\check{z}_R) \le \tau$ or $\Phi(\check{z}_{-L}) \le \tau$.
   - *Discrepancy*: For $\check{z}_1 = 0.1$, $\check{z}_{-1} = -0.1$, and $\tau = 0.01$ (`1 / 100`), all interior step bounds hold while both half-line tail errors exceed $\tau$ (`Papers.arxiv_2511_16960.lemma1_omitted_tail_counterexample`, `Papers.arxiv_2511_16960.lemma5_omitted_tail_counterexample`).
   - *Repair*: Including $1 - \Phi(\check{z}_R) \le \tau$ and $\Phi(\check{z}_{-L}) \le \tau$ restores the global bounds (`Papers.arxiv_2511_16960.barPhi_sub_cdf_le_global`, `Papers.arxiv_2511_16960.cdf_sub_underPhi_le_global`), and Theorems 1 & 3 supply both tail bounds via $\check{z}_R = -\check{z}_{-L} = \sqrt{2\log(1/(2\tau))}$.

6. **Lemma 3 global $C^1$ regularity when $b = 0$ (`INFORMS-IJOC-Template.tex:967–976`, proof `978–1053`, global $C^1$ claim at `984`)**:
   - *Source claim*: Lemma 3 states that under Assumption 3 (`AssumptionZeroInfeasible`), $G(x)$ (hence $p(x)$) is continuously differentiable on all of $\mathbb{R}^n$ for any $b \in \mathbb{R}$.
   - *Discrepancy*: Whenever $b = 0$, $G(0) = 1$, whereas along any ray $t v$ ($t > 0, v \neq 0$) $G(tv) = \Phi(-\langle \mu, v \rangle / \sqrt{v^\top \Sigma v}) < 1$ is constant; thus $G$ and $p$ are neither continuous nor differentiable at $0$ even when `X` is compact and all of Assumptions 1–4 hold simultaneously (`Papers.arxiv_2511_16960.lemma3_b_zero_discontinuous_at_zero_counterexample`).
   - *Repair*: `gmmProb` is globally $C^1$ on $\mathbb{R}^n$ whenever $b \neq 0$ (`Papers.arxiv_2511_16960.contDiff_gmmProb_of_b_ne_zero`), $C^1$ on $\mathbb{R}^n \setminus \{0\}$ for all $b \in \mathbb{R}$ (`Papers.arxiv_2511_16960.contDiffOn_compProb_compl_zero`), and $C^1$ on an open neighborhood of $X$ (hence of $P(\theta)$) when $b = 0$ under Assumption 3 (`Papers.arxiv_2511_16960.exists_open_nhd_X_contDiffOn_gmmProb`).

7. **Theorem 2 implicit $\tau \le \rho$ and score domain bounds (`INFORMS-IJOC-Template.tex:1086–1094`, proof `1096–1102`)**:
   - *Source claim*: Theorem 2 chooses $\tau \in (0, \min\{\hat{\tau}, 1/8\}]$ and sets $\underline{z}, \bar{z}$ implicitly without recording $\tau \le \rho$ (from Assumption 2) or specifying how $[ \underline{z}, \bar{z} ]$ covers component scores on $P(\theta)$ and $P(\theta + \tau)$.
   - *Repair*: Enforcing $\tau \le \rho$ ensures $P(\theta + \tau) \neq \emptyset$ so PWL-I is feasible (`theorem2_convergence_and_complexity`); deriving a uniform lower score bound `zLo` on $P(\theta') \setminus \{0\}$ ($\theta' \ge \theta$) from Assumptions 1 and 3 and compactness of $X$ (`Papers.arxiv_2511_16960.exists_score_lowerBound_on_feasibleSet_of_ge`) and clamping upper scores at a finite $z_{\mathrm{hi}}$ with $\bar{\Phi}(z_{\mathrm{hi}}) = 1$ (`Papers.arxiv_2511_16960.feasibleSet_subset_pwlOuterFeasibleSet_of_barPhi_eq_one`, `Papers.arxiv_2511_16960.feasibleSet_add_subset_pwlInnerFeasibleSet`) completes the proof without any bounded-score axiom.
