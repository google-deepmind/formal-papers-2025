# Fast Distributed Nash Equilibrium Seeking in Monotone Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
Tatiana Tatarenko and Angelia Nedić, *"Fast Distributed Nash Equilibrium Seeking in Monotone Games"*
(`arXiv:2507.11703`, compiled from `automatica.tex`).

## Formalization Notes

The notes below record statement and proof-step discrepancies observed while formalizing Tatiana
Tatarenko and Angelia Nedić, *"Fast Distributed Nash Equilibrium Seeking in Monotone Games"*
(`arXiv:2507.11703`, source `automatica.tex`). Every item below cites the source location,
provides a Lean counterexample constructed on the paper's actual game and matrix objects,
and explains the amended formulation verified under standard Lean axioms.

---

### 1. Strict Spectral Contraction Under Connected Mixing (Assumption 4, Equation (3), Theorem 2)

- **Source location**: `automatica.tex`, lines 380–395 (Assumption 4, Equation (3))
  and lines 880–900 (Theorem 2).
- **Note**: The paper states that connectedness of the communication graph together with a
  nonnegative symmetric row-stochastic mixing matrix $W$ satisfying $w_{ij} > 0 \iff \{i,j\} \in \mathcal{A}$
  implies a second largest singular value $\sigma \in (0, 1)$ satisfying
  $\|Wx - \mathbf{1}\bar{x}\| \le \sigma \|x - \mathbf{1}\bar{x}\|$. Without an additional
  aperiodicity/self-loop assumption (such as a positive diagonal entry), a bipartite graph can have
  eigenvalue $-1$ and thus $\sigma = 1$: on $K_2$ with the swap matrix
  $W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $W$ satisfies all requirements of
  `IsConnectedMixingMatrix` (including $W_{ij} > 0 \iff G.\mathrm{Adj}\ i\ j$), yet $W(1,-1)^\top = -(1,-1)^\top$
  gives contraction factor $\sigma = 1$. In Theorem 2, $\sigma = 1$ forces
  $g_1 = 0$, $\alpha = 0$, $\epsilon(\alpha) = 0$, and period-2 oscillation of the iterates.
  Conversely, for $n = 1$ or the complete consensus matrix $W = \frac{1}{n}\mathbf{1}\mathbf{1}^\top$,
  the sharp contraction constant is $\sigma = 0$ rather than strictly positive.
- **Counterexamples in Lean**:
  - `erratum1_connected_mixing_no_strict_contraction` in `GameSetup.lean`
  - `erratum1_th_main_str_false` in `RestrictedStronglyMonotone.lean`
- **Formalized statement**: Require `IsSpectralContraction W σ` with `σ < 1` (`0 ≤ σ` allowing
  `σ = 0`). The positive spectral theorem `exists_isSpectralContraction_lt_one_of_pos_diag` in
  `GameSetup.lean` proves that adding `∃ i, 0 < W i i` guarantees `∃ σ, 0 ≤ σ ∧ σ < 1 ∧ IsSpectralContraction W σ`.

---

### 2. Full Pseudo-Gradient Lipschitz Constant (Equation (2))

- **Source location**: `automatica.tex`, lines 371–375 (Equation (2)).
- **Note**: The text states that the pseudo-gradient $F(x) = [\nabla_1 J_1(x), \dots, \nabla_n J_n(x)]^\top$
  has Euclidean Lipschitz constant $L = \max_{i \in [n]} \sqrt{L_i^2 + L_{-i}^2}$ (`lipConst`).
  In general, $L$ bounds each coordinate $\nabla_i J_i$ and hence the block-diagonal augmented
  operator $\mathbf{F}(\mathbf{x})$ (`norm_augPseudoGradient_sub_le`), whereas stacking $n$
  coordinates gives an additional factor up to $\sqrt{n}$: for the two-player convex bounded
  monotone quadratic game on $[-1, 1]^2$ with $J_0(x) = x_0^2/2 + x_0 x_1$,
  $J_1(x) = x_1^2/2 + x_0 x_1$, and $L_i = L_{-i} = 1$, we have $L = \sqrt{2}$, while
  $\|F(1,1) - F(0,0)\| = \|(2,2)\| = 2\sqrt{2} > 2 = L\|(1,1) - (0,0)\|$.
- **Counterexample in Lean**: `erratum2_mapLip_false` in `GameSetup.lean`.
- **Formalized statement**: Use `pseudoGradLipConst L_own L_other`
  ($\sqrt{\sum_i (L_i^2 + L_{-i}^2)} \le \sqrt{n} L$) for the full pseudo-gradient $F$
  (`norm_pseudoGradient_sub_le`, `norm_pseudoGradient_sub_le_univ`,
  `pseudoGradLipConst_le_sqrt_mul_lipConst` in `GameSetup.lean`), while keeping `lipConst` for
  $\mathbf{F}$ in Algorithm 1 and all convergence theorems. Note also that the `n` vs. `√n` factor
  between `μ ≤ √n * L` and `n * L` is respected in `cor_results_str_mon`.

---

### 3. Global vs. Action-Set Lipschitz Continuity for Mixed Iterates (Assumption 3, Lemma 1, Proposition 1, Theorem 2)

- **Source location**: `automatica.tex`, lines 357–369 (Assumption 3), lines 527–532
  (Lemma 1), lines 556–571 (Proposition 1), and lines 880–900 (Theorem 2).
- **Note**: Assumption 3 assumes Lipschitz continuity of
  $\nabla_i J_i(x_i, x_{-i})$ only for $x_i, y_i \in \Omega_i$ (formalized as `IsLipschitzGame Ω`).
  However, Algorithm 1 computes $\hat{\mathbf{x}}^k = W\mathbf{x}^k$ and evaluates
  $\mathbf{F}(\hat{\mathbf{x}}^k)$ whose diagonal entries $\hat{x}_{(i)i}^k = \sum_j w_{ij} x_{(j)i}^k$
  depend on off-diagonal estimates $x_{(j)i}^k \in \mathbb{R}$ that are not constrained to $\Omega_i$.
  Consequently, Lemma 1 only yields Lipschitz continuity on $\Omega_a$
  (`norm_augPseudoGradient_sub_le`), and both Proposition 1 and Theorem 2
  can fail already at $k = 1$ when $\Omega_i = [0, 1]$ and $J_i(x) = x_i^2/2 + 500\max(-x_i, 0)^2$
  (a globally $C^1$, convex, $1$-strongly monotone game satisfying `IsLipschitzGame Ω` with
  $L_{\mathrm{own}} = 1, L_{\mathrm{other}} = 0$).
- **Counterexamples in Lean**:
  - `erratum3_prop_3points_false` in `Algorithm.lean`
  - `erratum3_th_main_str_false` in `RestrictedStronglyMonotone.lean`
- **Formalized statement**: Require global coordinatewise Lipschitz continuity
  `IsGlobalLipschitzGame J L_own L_other` (`IsLipschitzGame (fun _ ↦ Set.univ)`) in
  `norm_augPseudoGradient_sub_le_univ`, `prop_3points`, `lem_3point_mon`, `th_main`,
  `cor_results_mon`, `lem_3point_str_mon`, `th_main_str`, and `cor_results_str_mon` (matching the
  global domain requirement already noted for restricted strong monotonicity in Equation (4)).

---

### 4. Averaging Weight Exponent in Corollary 1

- **Source location**: `automatica.tex`, lines 807–810 (Corollary 1) and line 811.
- **Note**: Corollary 1 sets $\alpha_k = A/(k+1)^{1/2 + \varepsilon/2}$ and
  $\lambda_k = (k/(k+1))^{1/2 + \varepsilon}$ ($\varepsilon \in (0, 1/2)$), matching Theorem 1 with
  $a = 1/2 + \varepsilon/2$ and $b = \varepsilon/2$ ($a + b = 1/2 + \varepsilon$), yet specifies the
  averaging weights $\theta_t = (t+1)^{-\varepsilon}$ rather than $\theta_t = (t+1)^{-\varepsilon/2}$.
  For $\varepsilon \in (1/3, 1/2)$ (e.g., $\varepsilon = 2/5$), the weight sum
  $\sum_{t \ge 1} \theta_t \alpha_t = \sum_{t \ge 1} A(t+1)^{-(1/2 + 3\varepsilon/2)}$ converges,
  so $\bar{x}^k$ assigns positive asymptotic weight to early iterates and the gap function can remain
  bounded below by a strictly positive constant $c_0 > 0$ for all $k \ge 1$.
  (In addition, the discussion on line 811 writes $O(t^{-(1/4 - \varepsilon)})$ for the approximate
  Nash rate following Remark 2, whereas taking the square root of the gap bound
  $O((k+1)^{-(1/2 - \varepsilon)})$ gives the sharper bound $O((k+1)^{-(1/4 - \varepsilon/2)})$.)
- **Counterexample in Lean**: `erratum4_cor_results_mon_false` in `MonotoneConvergence.lean`
  (explicit 2-player game on $[0,1]^2$ with $J_i(x) = x_i^2/2 + x_i$, $\varepsilon = 2/5$,
  $X_0 = \mathbf{1}\mathbf{1}^\top$).
- **Formalized statement**: With the matching weight $\theta_t = (t+1)^{-\varepsilon/2}$,
  `cor_results_mon` and `cor_results_mon_eps_nash` in `MonotoneConvergence.lean` establish Nash
  equilibrium existence, cluster-point Nash convergence, the $O((k+1)^{-(1/2 - \varepsilon)})$ gap
  rate, and the $O((k+1)^{-(1/4 - \varepsilon/2)})$-approximate Nash equilibrium rate.

---

### 5. Telescoping Equality Step in Appendix A (Theorem 1, Appendix A)

- **Source location**: `automatica.tex`, lines 776–782 (Theorem 1) and lines 1007–1014
  (Appendix A).
- **Discrepancy (proof step)**: Appendix A claims that for
  $\alpha_t = A/(t+1)^a$, $\lambda_t = (t/(t+1))^{a+b}$, and $\theta_t = 1/(t+1)^b$, the exact
  telescoping identity $\theta_{t+1}\alpha_{t+1}\lambda_{t+1} = \theta_t\alpha_t$ holds for all
  $t \ge 0$. In fact,
  $$\theta_{t+1}\alpha_{t+1}\lambda_{t+1} = \frac{A}{(t+2)^{a+b}}\left(\frac{t+1}{t+2}\right)^{a+b} < \frac{A}{(t+1)^{a+b}} = \theta_t\alpha_t$$
  strictly for all $a, b, A > 0$ and all $t \ge 0$ (since $((t+1)/(t+2))^{2(a+b)} < 1$).
- **Counterexample in Lean**: `erratum5_app1_tele_false` in `MonotoneConvergence.lean`.
- **Resolution preserving Theorem 1**: Theorem 1 (`th_main`) itself remains true as stated. The
  formalization avoids exact telescoping via `prop_3points_with_mismatch` (`Algorithm.lean`) and
  `lem_3point_mon_with_mismatch` (`MonotoneConvergence.lean`), absorbing the discrepancy
  $\delta_t = \theta_t\alpha_t - \theta_{t+1}\alpha_{t+1}\lambda_{t+1} = O((t+1)^{-(a+b+1)})$ into
  a quadratic slack $O((t+1)^{-(2a+2)})$ in `th_main_of_eight_mul_sq_le_one` and `th_main`.

## Source & Attribution

- **Title**: *Fast Distributed Nash Equilibrium Seeking in Monotone Games*
- **Author(s)**: Tatiana Tatarenko, Angelia Nedić
- **Copyright**: Copyright © 2025 Tatiana Tatarenko, Angelia Nedić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11703 (`arXiv:2507.11703v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from the `arXiv:2507.11703` source (`automatica.tex`, submitted 2025-07-15, updated 2025-07-18).
- **Formalized coverage**: All formalizable definitions, assumptions, lemmas, propositions, theorems,
  and corollaries in Sections 2–4 and Appendices A–B are proved unconditionally in Lean with standard
  axioms under `Papers.arxiv_2507_11703`.
- **Omitted section**: Section 5 (*Simulations*) presents empirical numerical experiments on randomly
  generated quadratic games and contains no formal mathematical theorems; Section 5 is outside the
  formalization.
- **Discrepancies and repairs**: Five statement or proof-step discrepancies found during
  formalization (mixing-matrix strict spectral contraction, full pseudo-gradient Lipschitz constant,
  global vs. action-set Lipschitz requirement, averaging exponent in Corollary 1, and Appendix A's
  telescoping equality) are documented with formal counterexamples and amended theorems in
  `## Formalization Notes`. In addition, following the remark after Theorem 2 in Section 4.2, the
  restricted strongly monotone results (`lem_3point_str_mon`, `th_main_str`, `cor_results_str_mon`)
  take an equilibrium `xStar` directly without requiring bounded action sets (`IsBoundedGame Ω`),
  while compactness-based Nash equilibrium existence and uniqueness are provided separately in
  `GameSetup.lean`.

## Module Map

| Module | Source Sections & Items | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2507_11703` | Top-level export | Re-exports all four submodules |
| [`GameSetup.lean`](Papers/arxiv_2507_11703/GameSetup.lean) | Sec. 2 (Assumptions 1–4, Definitions 1–2, Equations (1)–(6), Remark 2) | `jointSet`, `partialDeriv`, `pseudoGradient`, `IsNashEquilibrium`, `IsConvexGame`, `IsBoundedGame`, `IsLipschitzGame`, `IsGlobalLipschitzGame`, `lipConst`, `pseudoGradLipConst`, `IsConnectedMixingMatrix`, `IsSpectralContraction`, `exists_isSpectralContraction_lt_one_of_pos_diag`, `gapFunction`, `gapFunction_eq_zero_iff_isNashEquilibrium`, `isEpsNashEquilibrium_of_gapFunction_lt`, `erratum1_connected_mixing_no_strict_contraction`, `erratum2_mapLip_false`, `joint_intended_domain_witness` |
| [`Algorithm.lean`](Papers/arxiv_2507_11703/Algorithm.lean) | Sec. 3–4 (Equations (10)–(13), Algorithm 1, Lemmas 1–2, Proposition 1) | `diagVec`, `augActionSet`, `consensusLift`, `augPseudoGradient`, `admSeq`, `admHat`, `admSeq_diag_eq`, `admSeq_offdiag_eq`, `admHat_row_eq`, `norm_augPseudoGradient_sub_le`, `norm_augPseudoGradient_sub_le_univ`, `three_point_projection_le`, `consensusMat`, `disagreementMat`, `norm_sub_consensusLift_sq_eq`, `norm_mul_sub_consensusLift_sq_le`, `prop_3points`, `prop_3points_with_mismatch`, `erratum3_prop_3points_false` |
| [`MonotoneConvergence.lean`](Papers/arxiv_2507_11703/MonotoneConvergence.lean) | Sec. 4.1, App. A (Lemma 3, weighted average, Theorem 1, Corollary 1, Appendix A) | `lem_3point_mon`, `lem_3point_mon_with_mismatch`, `admAvg`, `th_main_of_eight_mul_sq_le_one`, `th_main`, `th_main_cluster_point_nash`, `cor_results_mon`, `cor_results_mon_eps_nash`, `erratum4_cor_results_mon_false`, `erratum5_app1_tele_false` |
| [`RestrictedStronglyMonotone.lean`](Papers/arxiv_2507_11703/RestrictedStronglyMonotone.lean) | Sec. 4.2, App. B (Lemma 4, Theorem 2, Corollary 2, Appendix B) | `lem_3point_str_mon`, `rsmG1`–`rsmG4`, `rsmAlpha`, `rsmEta`, `rsmEps`, `rsmLam`, `th_main_str`, `cor_results_str_mon`, `erratum1_th_main_str_false`, `erratum3_th_main_str_false` |
