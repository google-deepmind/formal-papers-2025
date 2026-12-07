# Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junhui Zhang and Patrick Jaillet, *Multi-Timescale Primal Dual Hybrid
Gradient with Application to Distributed Optimization* (`arXiv:2506.15387v2`, compiled from
`main_v2.tex`).

## Formalization Notes

This section records mathematical discrepancies found in `arXiv:2506.15387v2`
(`main_v2.tex`) during formalization in Lean 4, together with
formal real-carrier counterexamples and the repaired statements proved in `Papers/arxiv_2506_15387/`.

### 1. `Theorem 3.2` (`main_v2.tex` lines 611–620): Leading Primal Coefficient, $\tau_s$ Moment Typo, and RHS Sign Condition

- **Leading primal coefficient (`main_v2.tex` line 616)**: The displayed duality-gap upper bound
  reads
  $$G(Z^N; Z) \le \frac{2}{N(N+1)} \left\{ \frac{5(\overline{r^2}/\overline{r})^2}{2C} D(X, X^{init}) + \sum_{k=0}^N \theta_k \delta_k(X) + \sum_{s=1}^S \tau_s D(y_s, y_s^{init}) \right\},$$
  omitting the strong-convexity modulus $\mu$ and the third-moment ratio
  $\overline{r^3}/\overline{r}$ in the leading coefficient on $D(X, X^{init})$ (contrast with
  the proof on line 639 and `Corollary 3.4` on line 697, which both give
  $\frac{\mu(\overline{r^3}/\overline{r} + 5(\overline{r^2}/\overline{r})^2)}{2C} D(X, X^{init})$).
  - *Counterexample*: `Papers.arxiv_2506_15387.thm_acc_convergence_literal_counterexample`
    ([`AcceleratedPDHG.lean`](Papers/arxiv_2506_15387/AcceleratedPDHG.lean)): on $\mathcal{X} = [0, 1] \subset \mathbb{R}$
    with $F(x) = 50 x^2$ ($\mu = 100$, $M = 50$), $C = 1$, $K = 0$, $R_s^* = 0$, $S = 1$,
    $r_1 = 1$, $N = 1$, $x^{init} = 1$, and $Z = (0, 0)$, the exact AMT-PDHG iterates give
    $G(Z^1; Z) = 49/18 \approx 2.722$, strictly exceeding the literal right-hand side $5/4 = 1.25$.
- **Dual step-size moment ($\overline{r^2}$ vs. $\overline{r}$, `main_v2.tex` lines 614, 678, 698)**:
  Line 614 prints $\tau_s = (\widetilde{\kappa}_s^2 / \rho_s) \cdot (4 r_s \overline{r^2} C / \mu)$,
  whereas the proof on line 678 and `Corollaries 3.4`–`3.5` (lines 698, 744) use $\overline{r}$ in
  place of $\overline{r^2}$. Since $\overline{r} \le \overline{r^2}$, our general theorem
  `Papers.arxiv_2506_15387.mtpdhg_acc_dualityGap_bound_of_tau_ge` proves the bound for every
  $\tau_s \ge (\widetilde{\kappa}_s^2 / \rho_s) \cdot (4 r_s \overline{r} C / \mu)$, covering both
  the line-678 / Corollary-3.4 choice and the line-614 `accTau` choice.
- **Dividing by $\sum_{k=0}^N \theta_k \ge N(N+1)/2$ (`main_v2.tex` line 681)**: Replacing
  $(\sum_{k=0}^N \theta_k)^{-1}$ by $2 / (N(N+1))$ preserves the upper bound only when the
  bracketed right-hand side is nonnegative (automatic whenever $\delta_k \ge 0$, as in
  `Corollaries 3.4`–`3.5`, or whenever $G(Z^N; Z) \ge 0$).
  - *Counterexample*: `Papers.arxiv_2506_15387.thm_acc_convergence_neg_delta_counterexample`
    ([`NonVacuity.lean`](Papers/arxiv_2506_15387/NonVacuity.lean)) exhibits a 1D strongly convex instance with negative
    $\delta_k(X)$ where the divided $2 / (N(N+1))$ bound fails ($-4950 < -1000$).
  - *Unconditional & repaired theorems*:
    `Papers.arxiv_2506_15387.sum_accTheta_mul_realDualityGap_le_of_tau_ge`
    ([`AcceleratedPDHG.lean`](Papers/arxiv_2506_15387/AcceleratedPDHG.lean)) and
    `Papers.arxiv_2506_15387.sum_accTheta_mul_erealDualityGap_le_of_tau_ge`
    ([`NonVacuity.lean`](Papers/arxiv_2506_15387/NonVacuity.lean)) prove the un-divided weighted-sum bound unconditionally
    with zero sign assumption on $\delta_k$;
    `Papers.arxiv_2506_15387.mtpdhg_acc_dualityGap_bound` and
    `Papers.arxiv_2506_15387.mtpdhg_acc_erealDualityGap_bound` prove the divided $2/(N(N+1))$
    bound under the sharp nonnegativity hypothesis on the bracketed right-hand side.

### 2. Omitted $\|K_s\|$ Weight in $\rho_s$ in `Corollary 4.2(2)` and `Corollary 4.4(2)` (`main_v2.tex` lines 1184, 1186, 1328–1329)

- **Compiled statement**: In the orthogonal $\{(a_s, K_s)\}_{s \in [S]}$-similar regime of
  `Corollary 4.2(2)` (`main_v2.tex` lines 1184, 1186) and
  `Corollary 4.4(2)` (`main_v2.tex` lines 1328–1329), the dual sampling
  probabilities are stated as
  $$\rho_s = \frac{\lambda_s}{\sum_{s'=1}^S \lambda_{s'}}, \qquad \lambda_s = \sqrt{2 D_s^y},$$
  omitting the operator-norm weight $\|K_s\|$ required by `Corollary 3.3` (`main_v2.tex` line 549)
  and `Corollary 3.5` (`main_v2.tex` line 742), namely
  $$\rho_s = \frac{\|K_s\|\sqrt{D_s^y}}{\sum_{s'=1}^S \|K_{s'}\|\sqrt{D_{s'}^y}} = \frac{\|K_s\|\lambda_s}{\sum_{s'=1}^S \|K_{s'}\|\lambda_{s'}}.$$
- **Counterexample**: Formalized on a genuine 3-agent (`V = Fin 3`), 2-block (`S = Fin 2`)
  orthogonal distributed optimization instance in
  `Papers.arxiv_2506_15387.cor_main1_block_literal_rho_counterexample`
  ([`DistributedAlgorithm.lean`](Papers/arxiv_2506_15387/DistributedAlgorithm.lean)): using an orthonormal basis
  $\{u_0, u_1\}$ of $(1, 1, 1)^{\perp} \subset \mathbb{R}^3$, orthogonal operators
  $K_0 = \langle u_0, \cdot \rangle$ ($\|K_0\| = \sigma_{\min}^+(K_0) = 1$) and
  $K_1 = 100 \langle u_1, \cdot \rangle$ ($\|K_1\| = \sigma_{\min}^+(K_1) = 100$), and linear
  objectives with $\xi = 1$, $a_0 = 1$, $a_1 = 199$, the literal formula disagrees with
  `Corollary 3.3`/`3.5`'s required $\rho_s^*$ and strictly violates the dual rate sum identity for
  both `(2a)` ($\sum_s \|K_s\|^2 D_s^y / \rho_s^{lit} = 40004 > 20402 = A^2 / 2$) and `(2b)`.
  (In `Corollary 4.4(2)`, `main_v2.tex` line 1326 also specifies $a_s > 0$ for all $s$, which is
  needed in both `(2a)` and `(2b)` so that $D_s^y > 0$ and $\rho_s > 0$.)
- **Repaired theorems**: `Papers.arxiv_2506_15387.distributed_general_convex_convergence_block`
  ([`DistributedAlgorithm.lean`](Papers/arxiv_2506_15387/DistributedAlgorithm.lean)) and
  `Papers.arxiv_2506_15387.distributed_strongly_convex_convergence_block`
  ([`DistributedConvergence.lean`](Papers/arxiv_2506_15387/DistributedConvergence.lean)) prove both parts with
  $\rho_s = \|K_s\|\sqrt{D_s^y} / \sum_{s'} \|K_{s'}\|\sqrt{D_{s'}^y}$.

### 3. Nonnegativity of $R(KX)$ in `Lemma 4.2` (`main_v2.tex` lines 943–949)

- **Compiled statement**: `Lemma 4.2` states $F(X) \le F(\widehat{X}) + \sup_{Y' \in \mathrm{dom}(R^*)} G(X, Y; \widehat{X}, Y')$
  under the Section 4.1.2 standing assumptions (`main_v2.tex` lines 803–804) that each $R_s$ is
  proper, convex, lower-semicontinuous, and $R_s(0) = 0$. The proof (line 953) obtains
  $F(X) + R(KX) \le F(\widehat{X}) + \sup_{Y' \in \mathrm{dom}(R^*)} G(X, Y; \widehat{X}, Y')$
  and drops $R(KX)$, which requires $R(KX) \ge 0$ (satisfied by all norm and indicator penalties
  used in Section 4, but not implied by $R_s(0) = 0$ alone).
- **Counterexample**: Formalized in
  `Papers.arxiv_2506_15387.lm_eps_subopt_neg_penalty_counterexample`
  ([`PenaltyAndSimilarity.lean`](Papers/arxiv_2506_15387/PenaltyAndSimilarity.lean)): on $\mathbb{R}$ with $F = 0$,
  $K = \mathrm{id}$, $R(u) = u$, $X = -1$, $\widehat{X} = 0$, and $Y = 1 \in \mathrm{dom}(R^*) = \{1\}$,
  $F(\widehat{X}) + \sup_{Y' \in \mathrm{dom}(R^*)} G(X, Y; \widehat{X}, Y') = -1 < 0 = F(X)$.
- **Exact and repaired theorems**:
  `Papers.arxiv_2506_15387.add_blockSumEReal_le_add_iSup_realDualityGap` proves the unconditional
  inequality $F(X) + R(KX) \le F(\widehat{X}) + \sup G$, and
  `Papers.arxiv_2506_15387.le_add_iSup_realDualityGap_ereal` /
  `Papers.arxiv_2506_15387.le_add_iSup_realDualityGap_of_nonneg`
  ([`PenaltyAndSimilarity.lean`](Papers/arxiv_2506_15387/PenaltyAndSimilarity.lean)) prove $F(X) \le F(\widehat{X}) + \sup G$
  under $R(KX) \ge 0$.

## Source & Attribution

- **Title**: *Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization*
- **Author(s)**: Junhui Zhang, Patrick Jaillet
- **Copyright**: Copyright © 2026 Junhui Zhang, Patrick Jaillet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15387 (`arXiv:2506.15387v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries in
`arXiv:2506.15387v2` (Sections 2–4 and Appendices A–B) are formalized in Lean 4 inside
`namespace Papers.arxiv_2506_15387`.

- **Numerical experiments**: Section 5 (`main_v2.tex` lines 1383–1676)
  presents empirical linear-programming and distributed regularized hinge-loss SVM experiments
  (`w8a` dataset, `Figures 1–7`) with no formal mathematical statements and is outside the scope
  of this formalization.
- **Mathematical repairs**: Three source discrepancies in `arXiv:2506.15387v2` (`Theorem 3.2`,
  `Corollary 4.2(2)` / `Corollary 4.4(2)`, and `Lemma 4.2`) are documented with formal
  real-carrier counterexamples and proved in exact/repaired form; see
  [Formalization Notes](#formalization-notes) above.

## Module Map

| Module | Source Sections & Results | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2506_15387.lean` | Root umbrella module | Re-exports all 11 modules below |
| [`NormedDuality.lean`](Papers/arxiv_2506_15387/NormedDuality.lean) | Section 2.1: seminorm duality, adjoint operator norms, Bregman divergences | `bregmanDivergence`, `innerDualNorm`, `dualAdjointOpNorm`, `IsDistanceGeneratingFun`, `IsBregmanQuadBounded`, `halfNormSq`, `piSumPotential` |
| [`SaddlePoint.lean`](Papers/arxiv_2506_15387/SaddlePoint.lean) | Section 2.2: block saddle-point problem `(\mathcal{P}_{pd})`, Fenchel conjugates, duality gap `G` | `IsSubgradOracleOn`, `IsSubgradBregmanBounded`, `HasExactPrimalMirrorStep`, `blockDiagOp`, `blockSaddleObj`, `realDualityGap`, `mul_realDualityGap_ergodic_le_sum` |
| [`GradientSliding.lean`](Papers/arxiv_2506_15387/GradientSliding.lean) | Section 3.1 & Appendix A (`Algorithm 3`, `Lemma A.1–A.2`, `Corollary A.1`, `Corollary 3.1`) | `IsGradientSlidingSeq`, `gradientSliding_bound`, `gradientSliding_bound_nonstronglyConvex`, `gradientSliding_bound_stronglyConvex`, `SatisfiesPrimalApproxProp` |
| [`ConsensusAndSimilarity.lean`](Papers/arxiv_2506_15387/ConsensusAndSimilarity.lean) | Section 4.1–4.2 & Appendix B (`Assumption 4.1`, `Lemma 4.1`, decentralized/hierarchical `K`) | `liftedConvexSet`, `liftedObj`, `consensusProj`, `HasConsensusKernel`, `IsEpsDeltaSolution`, `decentralizedBlockOp`, `IsHierarchicalTree`, `hierBlockOp`, `exists_isHierarchicalTree_binary` |
| [`MultiTimescalePDHG.lean`](Papers/arxiv_2506_15387/MultiTimescalePDHG.lean) | Section 3.1–3.2 (`Algorithm 1`, `Theorem 3.1`, `Corollary 3.2`, `Corollary 3.3`) | `multiTimescaleExtrap`, `IsMultiTimescalePDHGSeq`, `ergodicOutput`, `mtpdhg_dualityGap_bound`, `mtpdhg_gradientSliding_bound`, `mtpdhg_opt_rate_bound` |
| [`PenaltyAndSimilarity.lean`](Papers/arxiv_2506_15387/PenaltyAndSimilarity.lean) | Section 4.3–4.6 (`Lemma 4.2`, `Lemma 4.3`, `Definition 4.1`, `Corollary 4.1`, `Lemma 4.4`) | `minNonzeroSingularVal`, `le_add_iSup_realDualityGap_ereal`, `lm_eps_subopt_neg_penalty_counterexample`, `isEpsDeltaSolution_of_orthogonal_penalty`, `IsBlockFunctionSimilar`, `IsGlobalFunctionSimilar`, `isEpsDeltaSolution_of_general_penalty`, `good_init_norm_sub_le` |
| [`AcceleratedPDHG.lean`](Papers/arxiv_2506_15387/AcceleratedPDHG.lean) | Section 3.3 (`Theorem 3.2`, unconditional weighted-sum & repaired form, plus literal counterexample) | `weightedRateMoment`, `accTheta`, `accEta`, `accTau`, `sum_accTheta_mul_realDualityGap_le_of_tau_ge`, `mtpdhg_acc_dualityGap_bound`, `thm_acc_convergence_literal_counterexample` |
| [`AcceleratedPDHGCorollaries.lean`](Papers/arxiv_2506_15387/AcceleratedPDHGCorollaries.lean) | Section 3.3 (`Corollary 3.4`, `Corollary 3.5`) | `mtpdhg_acc_gradientSliding_bound`, `mtpdhg_acc_gradientSliding_erealDualityGap_bound`, `mtpdhg_acc_sup_dualityGap_bound` |
| [`DistributedAlgorithm.lean`](Papers/arxiv_2506_15387/DistributedAlgorithm.lean) | Section 4.3.2–4.5 (Eq. (26), `Algorithm 2`, `Corollary 4.2`, real-carrier counterexample) | `hierBlockOp_norm_sq_eq_variance`, `localPrimalSubproblemObj`, `distributed_isMultiTimescalePDHGSeq`, `distributed_general_convex_convergence_global`, `distributed_general_convex_convergence_block`, `cor_main1_block_literal_rho_counterexample` |
| [`DistributedConvergence.lean`](Papers/arxiv_2506_15387/DistributedConvergence.lean) | Section 4.6 (`Corollary 4.3`, `Corollary 4.4`) | `good_init_gradientSliding`, `good_init_gradientSliding_global`, `distributed_strongly_convex_convergence_global`, `distributed_strongly_convex_convergence_block` |
| [`NonVacuity.lean`](Papers/arxiv_2506_15387/NonVacuity.lean) | Full-domain `EReal` bounds, `Theorem 3.2` negative-$\delta$ sharpness, Algorithm 1 existence, non-degenerate joint-hypothesis witnesses | `mtpdhg_erealDualityGap_bound`, `mtpdhg_gradientSliding_erealDualityGap_bound`, `sum_accTheta_mul_erealDualityGap_le_of_tau_ge`, `mtpdhg_acc_erealDualityGap_bound`, `thm_acc_convergence_neg_delta_counterexample`, `exists_mtpdhg_gs_seq`, `nonvacuity_distributed_*` |
