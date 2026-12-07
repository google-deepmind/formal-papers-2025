# Fastest Mixing Reversible Markov Chain on Friendship Graph (`arXiv:2501.02117v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Saber Jafarizadeh's paper on the multi-objective fastest mixing reversible Markov chain (FMRMC) problem on friendship graphs $\mathcal{F}_m$ (`arXiv:2501.02117v1`), proving all sound definitions, spectral reductions, $m = 1$ frontiers, sharp repaired $m = 2$ and equal-blade-sum $m \ge 3$ optimality theorems, and concrete standard-Lean-axiom counterexamples negating the unguarded general-$\pi$ claims for $m \ge 3$ (Theorem 1, Lemma 1, Eqs. (12)–(13) and (15)–(16), Remark 2) and the unguarded Regime III branch (Section 4.2.2) and unscaled friend-weight bounds for $m = 2$ (see `## Formalization Notes` below).

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source (`ArXiv_Format.tex`, `arXiv:2501.02117v1`) of Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on friendship graph: Trade-off between transition probabilities among friends and convergence rate"* (*Systems & Control Letters* 130 (2019) 13–22). Every mathematical discrepancy below is backed by a verified Lean 4 counterexample theorem proved under strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2501_02117`, alongside the standing-hypothesis non-vacuity witness on genuine friendship graphs for every $m \ge 1$, `Papers.arxiv_2501_02117.standing_hypotheses_nonvacuous`.

---

### 1. General-$\pi$ $m \ge 3$ Optimality, High-Friend-Weight, and Singleton-Pareto-Frontier Claims

- **Location**: Eq. (12) (`ArXiv_Format.tex:1741`), Eq. (13) (`ArXiv_Format.tex:1771`), Eq. (15) (`ArXiv_Format.tex:1844`), Eq. (16) (`ArXiv_Format.tex:1875`), Lemma 1 (`ArXiv_Format.tex:1891`), Theorem 1 (`ArXiv_Format.tex:1940`), Remark 2 (`ArXiv_Format.tex:1966`), Section 5 (`ArXiv_Format.tex:15684`), and Appendix B (`ArXiv_Format.tex:15805`) in `arXiv:2501.02117v1`.
- **Note**: For $m \ge 3$, Section 3 claims that for *every* positive equilibrium distribution $\pi > 0$:
  1. The optimal weights and SLEM for friend weights within Eq. (11) / Eq. (14) are given by Eqs. (12)–(13) ($\Pi \le 2\pi_0$) and Eqs. (15)–(16) ($\Pi \ge 2\pi_0$);
  2. Exceeding those friend-weight limits strictly increases the optimal SLEM (Lemma 1);
  3. Problem (10) admits a unique minimum point at $q_F = 0$, collapsing the Pareto frontier to a singleton (Theorem 1, Remark 2, Section 5).
  All three claims fail as literally stated when blades have unequal equilibrium sums $\pi_{2i-1} + \pi_{2i}$. In the proof (`ArXiv_Format.tex:7158–7161` and `7918–7938`), the KKT sign equations $\left|\frac{\mu_i + s - 1}{\mu_i - s - 1}\right| = K$ and $(\mu_i + s - 1) = \pm(\mu_j + s - 1)$ admit two distinct sign groups ($\mu_1 \ne \mu_2 = \mu_3$) even for $m \ge 3$ (and `ArXiv_Format.tex:7918` also drops a factor of $1/2$ in the negative branch $s = 1 - (\mu_i + \mu_j)/2$). Furthermore, when $\pi_{2i-1} \ne \pi_{2i}$ inside a heavy blade, even at $q_F = 0$ (spanning star), unbalanced spoke ratios strictly beat the paper's balanced formulas.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2501_02117.erratum_m3_interior_suboptimal` ($\Pi \le 2\pi_0$, $\pi = (16, 12, 12, 1, 1, 1, 1)$, $q_F = (3, 0, 0)$ within limit gives $\mathrm{SLEM} = 3/8 < 7/15$).
  - `Papers.arxiv_2501_02117.erratum_m3_high_q_given_interior` ($q_F = (6, 0, 0)$ strictly above limit $28/5$ gives $\mathrm{SLEM} = 2/5 < 7/15$).
  - `Papers.arxiv_2501_02117.erratum_m3_not_isMinimumPoint_interior` (no minimum point exists for $\pi = (16, 12, 12, 1, 1, 1, 1)$).
  - `Papers.arxiv_2501_02117.erratum_m3_non_interior_suboptimal` ($\Pi > 2\pi_0$, $\pi = (16, 32, 32, 1, 1, 1, 1)$, $q_F = (12, 0, 0)$ within limit gives $\mathrm{SLEM} = 2/5 < 13/17$).
  - `Papers.arxiv_2501_02117.erratum_m3_high_q_given_non_interior` ($q_F = (25, 0, 0)$ strictly above limit $416/17$ gives $\mathrm{SLEM} = 61/80 < 13/17$).
  - `Papers.arxiv_2501_02117.erratum_m3_theorem1209_counterexample` ($\pi = (16, 32, 32, 1, 1, 1, 1)$: exhibits two distinct Pareto-optimal feasible points $q_0$ with objective $(13/17, 0, 0, 0)$ and $q_*$ with objective $(2/5, 1/5, 0, 0)$, giving a counterexample to both the existence of a minimum point and the singleton-frontier claim of Theorem 1).
  - `Papers.arxiv_2501_02117.erratum_m3_unbalanced_qf_zero_interior` ($\pi = (80, 72, 8, 4, 4, 4, 4)$, $q_F = 0$, unbalanced spokes achieve $\mathrm{SLEM} \le 9/25 < 3/8$).
  - `Papers.arxiv_2501_02117.erratum_m3_unbalanced_qf_zero_non_interior` ($\pi = (30, 3, 57, 3, 3, 3, 3)$, $q_F = 0$, unbalanced spokes achieve $\mathrm{SLEM} \le 1/2 < 7/12$).
- **Adjusted formulation Formalized**: Adding the equal-blade-sum hypothesis `Papers.arxiv_2501_02117.HasEqualBladeSums` ($\pi_{2i-1} + \pi_{2i} = \pi_{2j-1} + \pi_{2j}$ for all $i, j$) restores **all** $m \ge 3$ optimality, high-friend-weight, and singleton-Pareto-frontier theorems verbatim over all feasible (even unbalanced) weights (`Papers.arxiv_2501_02117.starThreePlusWeights_optimal_within_limit`, `Papers.arxiv_2501_02117.starThreePlus_high_q_given`, `Papers.arxiv_2501_02117.isMinimumPoint_starThreePlusWeights_zero`, `Papers.arxiv_2501_02117.image_paretoOptimal_starThreePlus`).
- **Additional Note on Odd-$m$ Rank-1 Dual SDP (`ArXiv_Format.tex:7179–7590`)**: Even under `HasEqualBladeSums` with $\Pi < 2\pi_0$ and strictly interior friend weights $0 < q_{F,i} < L_i(\pi)$, the paper's rank-1 dual SDP ansatz `StarDualVar` has no zero-gap dual feasible solution for odd $m \ge 3$ (`Papers.arxiv_2501_02117.erratum_m3_rank1_dual_infeasible` on $\pi = (6, 1, 1, 1, 1, 1, 1)$). Our repaired proofs therefore use direct Rayleigh-quotient compression and PSD kernel arguments instead of the rank-1 dual ansatz.
- **Prose Note in Section 5 (`ArXiv_Format.tex:15700`)**: The concluding sentence swaps "upper limit / smaller" into "lower limit ... higher than this limit", inverting the main text at `ArXiv_Format.tex:1979–1981`.

---

### 2. Boundary Strictness and Hub Transition Equality in Remark 3

- **Location**: Remark 3 (`ArXiv_Format.tex:1987–2010`) in `arXiv:2501.02117v1`.
- **Note**: (a) Writes strict inequalities $\Pi \le 2\pi_0 \implies \mathrm{SLEM} < 1/2$ and $\Pi \ge 2\pi_0 \implies \mathrm{SLEM} > 1/2$, whereas at the boundary $\Pi = 2\pi_0$ both formulas yield exact equality $\mathrm{SLEM} = 1/2$; (b) asserts without qualification that the hub outgoing transition probabilities $P_{0,i}$ are not all equal, whereas they are all equal whenever all leaf weights $\pi_1, \dots, \pi_{2m}$ are equal.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.erratum_remark_201902032012_boundary_and_uniform` ($\pi = (3, 1, 1, 1, 1, 1, 1)$); sharp equal-blade-sum statement in `Papers.arxiv_2501_02117.remark_201902032012_equalBladeSums`.

---

### 3. Two-Blade ($m = 2$) Omitted Regime III and Unscaled Friend-Weight Bounds

### 3.1 Omitted Regime III in Section 4.2.2 ($\pi_0^2 < S_1 S_2$)
- **Location**: Eq. (21) (`ArXiv_Format.tex:2209`), Eq. (22) (`ArXiv_Format.tex:2234`), Eqs. (21)–(23) (`ArXiv_Format.tex:2177–2324`), and Section 4.2.2 (`ArXiv_Format.tex:9278–9925`) in `arXiv:2501.02117v1`.
- **Note**: The case $\pi_0^2 < (\pi_1 + \pi_2)(\pi_3 + \pi_4)$ ($\pi_0^2 < S_1 S_2$, negation of Eq. (17)) sets $b_1 = b_2 = 0$ without checking either $|\lambda_-| \le s_{\mathrm{II}}$ or primal feasibility $\mu_i \le 1$. The exact validity condition is $2\pi_0^2 + \pi_0(S_1 + S_2) \le 4 S_1 S_2$. On the omitted Regime III ($\pi_0^2 < S_1 S_2$ and $4 S_1 S_2 < 2\pi_0^2 + \pi_0(S_1 + S_2)$):
  - Eq. (21) can violate $\mu_1 \le 1$ (rendering the prescribed transition matrix infeasible and Eq. (23b) empty);
  - Even when $0 < \mu_1, \mu_2 < 1$ and both literal and $B_i$-scaled friend-weight bounds hold, $|\lambda_-| > s_{\mathrm{II}}$ and **no** feasible weight matrix on $\mathcal{F}_2$ can attain Eq. (22).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2501_02117.erratum_m2_regimeIII_counterexample` ($\pi = \frac{1}{24}(5, 1, 1, 8, 9)$, $q_F = (\frac{1}{480}, \frac{1}{12})$: paper weights have $\mathrm{SLEM} = 40/77 > 37/77 = s_{\mathrm{II}}$, and every feasible $q$ satisfies $37/77 < \mathrm{SLEM}(q)$).
  - `Papers.arxiv_2501_02117.erratum_m2_regimeII_mu_gt_one` ($\pi = \frac{1}{422}(20, 1, 1, 200, 200)$ satisfies $\pi_0^2 < S_1 S_2$ yet $\mu_1 = 410/281 > 1$).
- **Adjusted formulation Formalized**: `Papers.arxiv_2501_02117.twoBladeRegimeII_optimal` and `Papers.arxiv_2501_02117.slem_twoBladeRegimeII_eq_iff` under $2\pi_0^2 + \pi_0(S_1 + S_2) \le 4 S_1 S_2$.

### 3.2 Missing $B_i$ Scaling Factor and Upper Friend-Eigenvalue Bounds in Eqs. (20), (23), and Section 4.2
- **Location**: Eq. (20) (`ArXiv_Format.tex:2117`), Eq. (23) (`ArXiv_Format.tex:2273`), and the corresponding Regime I friend-weight inequalities in Section 4.2 (`ArXiv_Format.tex:8790`) in `arXiv:2501.02117v1`.
- **Note**: In both Regime I and Regime II, the stated friend-weight intervals omit the harmonic-mean factor $B_i = \frac{\pi_{2i-1}\pi_{2i}}{\pi_{2i-1} + \pi_{2i}}$ on the lower bounds (contradicting the $B_i$-scaled derivation in Section 4.2.2 at `ArXiv_Format.tex:9536` and Examples 1–2, which evaluate the $B_i$-scaled thresholds) and omit the upper friend-eigenvalue bound $B_i(1 - \mu_i + s)$ needed to ensure $\overline{s}_i \ge -s$. (Line 2322 also cites Eq. (20b) instead of Eq. (23c), line 2363 writes $q_{2j+1,2j}$ for $q_{2j-1,2j}$, and line 8679 has a typo in the intermediate quadratic.)
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2501_02117.erratum_m2_regimeI_upper_literal` ($\pi = (\frac{1}{3}, \frac{2}{9}, \frac{2}{9}, \frac{1}{9}, \frac{1}{9})$, $q_F = (\frac{3}{25}, \frac{1}{45})$ satisfies literal Eq. (20) and `ArXiv_Format.tex:8790` yet gives $\mathrm{SLEM} = 89/175 > \sqrt{8/35}$).
  - `Papers.arxiv_2501_02117.erratum_m2_regimeI_lower_literal` ($\pi = (12, 6, 6, 4, 4)$, $q_F = (\frac{1}{10}, \frac{1}{2})$ satisfies literal Eq. (20) yet gives $\mathrm{SLEM} = 7/15 > 1/\sqrt{5}$).
  - `Papers.arxiv_2501_02117.erratum_m2_regimeII_upper_literal` ($\pi = \frac{1}{40}(2, 18, 18, 1, 1)$, $q_F = (\frac{41}{100}, \frac{1}{100})$ satisfies Regime II and literal Eqs. (23a)–(23d) yet gives $\mathrm{SLEM} = 3502/4095 > 71/91$).
  - `Papers.arxiv_2501_02117.erratum_m2_regimeII_lower_literal` ($\pi = (4, 8, 8, 2, 2)$, $q_F = (\frac{1}{4}, 0)$ satisfies Regime II and literal Eqs. (23a)–(23d) yet gives $\mathrm{SLEM} = 89/112 > 5/7$, and every feasible $q'$ with $q'_{1,2} = 1/4$ satisfies $5/7 < \mathrm{SLEM}(q')$).
- **Adjusted formulation Formalized**: `Papers.arxiv_2501_02117.twoBladeRegimeILowerBound`, `twoBladeRegimeIUpperBound`, `Papers.arxiv_2501_02117.slem_twoBladeRegimeI_eq_iff`, `twoBladeRegimeIILowerBound`, `twoBladeRegimeIIUpperBound`, and `Papers.arxiv_2501_02117.slem_twoBladeRegimeII_eq_iff`.

### 3.3 Example 1 Rounding and $q_{1,2}$ Upper-Bound Qualification
- **Location**: Example 1 (`ArXiv_Format.tex:2384`, `ArXiv_Format.tex:2427`, and `ArXiv_Format.tex:2524–2525`) in `arXiv:2501.02117v1`.
- **Note**: Line 2427 rounds the denominator $4\sqrt{3} \approx 6.92820323$ to `6.9282`, and lines 2524–2525 remark that the optimal SLEM is independent of $q_{1,2}$ without stating the upper limit on $q_{1,2}$ (for example, $q_{1,2} = 1/2$ forces $\mathrm{SLEM} \ge 1/2 > s_{\mathrm{Ex1}}(1/20)$).
- **Formal Witness & Exact Formula**: `Papers.arxiv_2501_02117.erratum_m2_ex1_rounding_and_q12` and exact radical formula `Papers.arxiv_2501_02117.ex1Slem`.

---

### 4. Section 4.1 Interlacing, Star SDP, and KKT Discrepancies

1. **Unweighted friend basis (Eq. (32), `ArXiv_Format.tex:4629`)**: The unweighted column vectors $(e_{2i-1} - e_{2i})/\sqrt{2}$ are neither eigenvectors of $P$ nor of $\widehat{P}$ when $\pi_{2i-1} \ne \pi_{2i}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.erratum1a_unweighted_not_eigenvector` ($m = 2$, $\pi = (6, 1, 2, 1, 1)$).
   - **Formalization**: Weighted orthonormal basis `Papers.arxiv_2501_02117.orthBasisMat` (`orthBasisMat_conj_symmTransition`).
2. **Tight interlacing (`ArXiv_Format.tex:4828`)**: The condition $|\overline{s}_i| \le \mu(\boldsymbol{P}_0)$ implies equality of SLEMs (`Papers.arxiv_2501_02117.slem_eq_starSlem_of_abs_friend_le`), not `Matrix.TightlyInterlaces` (which requires all $m$ friend eigenvalues to lie outside the interior of the star spectrum).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.erratum1b_not_tightlyInterlaces` ($m = 2$, $\pi = (10, 1, 1, 1, 1)$).
3. **Unnormalized stationary projector and omitted $\mu_i \ge 0$ in Eq. (38) (`ArXiv_Format.tex:5513`)**: Writing unnormalized $\boldsymbol{v}_0 \boldsymbol{v}_0^T$ instead of $\widetilde{\boldsymbol{J}} = \boldsymbol{v}_0 \boldsymbol{v}_0^T / \|\boldsymbol{v}_0\|^2$ forces $\sum_i (\pi_{2i-1} + \pi_{2i}) / \pi_0 \le s$ for every $m$ (e.g., $s \ge 4$ on $m = 2, \pi = (1, 1, 1, 1, 1)$), and omitting $\mu_i \ge 0$ admits negative $\mu_i$ (e.g., on $m = 2, \pi = (4, 1, 1, 1, 1)$).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.sum_div_hub_le_of_unnormalizedStarSdpLowerMat_posSemidef`, `Papers.arxiv_2501_02117.four_le_of_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes`, `Papers.arxiv_2501_02117.not_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes_le_one`, `Papers.arxiv_2501_02117.exists_isStarSdpFeasible_neg_mu`.
   - **Formalization**: `Papers.arxiv_2501_02117.isStarSdpFeasible_iff_isStarReducedFeasible`.
4. **Spurious $\vartheta_i$ factor in the reduced dual-trace KKT equation (`ArXiv_Format.tex:6352`)**: Dividing by $\vartheta_i \mu_i$ instead of $\mu_i$ fails whenever $\vartheta_i \ne 1$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.erratum_eq201810252968_counterexample` ($m = 2$, $\pi = (4, 1, 1, 1, 1)$) and `Papers.arxiv_2501_02117.dual_trace_kkt_reduced`.
5. **Dual non-vanishing Remark and Eigenvalue Theorem (Theorem 2, `ArXiv_Format.tex:6414–6471`)**: Dual feasibility implies $\boldsymbol{Z}_1 \ne 0 \lor \boldsymbol{Z}_3 \ne 0$ (not each individually), and the KKT equations yield eigenvalues $s$ and $-s$ of $\widehat{\boldsymbol{P}}_0$ (not $1 - s$ and $s + 1$).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2501_02117.exists_isStarDualFeasible_c_eq_zero`, `Papers.arxiv_2501_02117.exists_isStarDualFeasible_dualZ1_eq_zero`, `Papers.arxiv_2501_02117.erratum_eigenvalue_theorem_counterexample`, `Papers.arxiv_2501_02117.dualZ1_ne_zero_or_c_ne_zero`, `Papers.arxiv_2501_02117.symmTransition_star_mulVec_dualZ1`, and `Papers.arxiv_2501_02117.symmTransition_star_mulVec_dualZ2`.
6. **Appendix A wording (`ArXiv_Format.tex:15736`)**: Refers to the column eigenvector $\boldsymbol{V}$ of $\boldsymbol{P}_S$ as a "row vector" while writing the right-eigenvector product $\boldsymbol{P}_S \boldsymbol{V} = \lambda \boldsymbol{V}$ (formalized accurately as `Papers.arxiv_2501_02117.starTransition_eigenvector_lift`).

---

**Downstream results not formalized** (depend on the unguarded statements of Theorem 1, Lemma 1, Eqs. (12)–(13) and (15)–(16), Remark 2, and Section 4.2.2 over Regime III): the unguarded general-$\pi$ ($m \ge 3$, without `HasEqualBladeSums`) claims of Eqs. (12)–(13), Eqs. (15)–(16), Lemma 1, Theorem 1, Remark 2, Appendix B, the matching summary in Section 5, and the unguarded Regime III claim applying Eqs. (21)–(22) when $\pi_0^2 < S_1 S_2$ and $4 S_1 S_2 < 2\pi_0^2 + \pi_0(S_1 + S_2)$.

## Source & Attribution

- **Title**: *Fastest mixing reversible Markov chain on friendship graph: Trade-off between transition probabilities among friends and convergence rate*
- **Author(s)**: Saber Jafarizadeh
- **Copyright**: Copyright © 2025 Saber Jafarizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02117 (`arXiv:2501.02117v1`); DOI: https://doi.org/10.1016/j.sysconle.2019.07.001; Systems & Control Letters 130 (2019) 13-22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live strictly in `namespace Papers.arxiv_2501_02117` and are re-exported by `Papers/arxiv_2501_02117.lean`:

- **`Defs.lean`** — Friendship graph $\mathcal{F}_m$ (instantiating `PaperLib.Combinatorics.Ramsey.FriendshipGraph`), detailed balance, symmetric Laplacian $L(q)$, transition matrix $P = I - D^{-1}L(q)$, Problem (3)–(4) / (10) feasibility equivalence, and multi-objective Pareto wrappers (`PaperLib.Optimization.Multiobjective.Basic`).
- **`SpectralSlem.lean`** — Symmetrized and deflated transition matrices, Eq. (2) SLEM spectral identities, SDP and Rayleigh quotient characterizations (`slem_le_iff_posSemidef`, `slem_le_iff_rayleigh`), mixing rate/time monotonicity, and Problem (3)–(10) Pareto-frontier equivalence.
- **`OneBlade.lean`** & **`OneBladeSymmAndExamples.lean`** — Sections 3.2 and 4.3 ($m = 1$): exact Pareto frontiers for $\pi_3^2 \ge \pi_1\pi_2$, $\pi_3^2 < \pi_1\pi_2$, symmetric leaves $\pi_1 = \pi_2$, and the full three-regime frontier of Example 3 ($\pi = (1, 2, 1)$).
- **`StarReduction.lean`** — Section 4.1 and Appendix A: star graph equilibria, lifting matrix $\Lambda$, exact intertwining $\Lambda P_S = P \Lambda$, and balanced friendship weights.
- **`StarInterlacing.lean`** — Section 4.1 and Appendix C: weighted orthonormal block diagonalization (`orthBasisMat`), Cauchy/Haemers interlacing (`PaperLib.Analysis.Matrix.Interlacing`), exact SLEM reduction Eq. (36), and counterexamples to Eq. (32) and tight interlacing.
- **`StarCompression.lean`** — General star compression for arbitrary (possibly unbalanced) friendship weight matrices, Rayleigh lifted test-vector bounds, and friend–star spoke-asymmetry coupling.
- **`StarSdp.lean`**, **`StarSdpKkt.lean`**, **`StarSdpErrata.lean`** — Section 4.1 repaired primal/dual star SDP, weak duality, complementary slackness / KKT equivalence, corrected Remark and Eigenvalue Theorem (Theorem 2), and Section 4.1 formalization notes counterexamples.
- **`TwoBladesDefs.lean`**, **`TwoBladesRegimes.lean`**, **`TwoBladesExamples.lean`**, **`TwoBladesErrata.lean`** — Sections 3.1 and 4.2 ($m = 2$): exact $2 \times 2$ star quadratic forms, global lower bounds over arbitrary feasible weights, sharp repaired Regimes I–II, Remark 4, Examples 1–2 (exact radical curves matching Figs. 1(a)–1(b) and full Pareto-frontier images), and seven formal $m = 2$ disproofs.
- **`ThreeOrMoreBladesDefs.lean`**, **`ThreeOrMoreBlades.lean`**, **`ThreeOrMoreBladesErrata.lean`**, **`ThreeOrMoreBladesErrata2.lean`** — Section 3, Section 5, and Appendix B ($m \ge 3$): sharp `HasEqualBladeSums` optimality, high-friend-weight theorem, and singleton Pareto frontier, plus general-$\pi$ disproofs, unbalanced spanning-star counterexamples, odd-$m$ rank-1 dual SDP infeasibility, and `standing_hypotheses_nonvacuous`.

## Scope

Empirical plots (Figs. 1–2 in the source preprint) are captured through their exact analytical Pareto-frontier equations (`ex1Slem`, `ex2Slem`, `ex3MidSlem`), with all declarations proved under standard Lean axioms.
