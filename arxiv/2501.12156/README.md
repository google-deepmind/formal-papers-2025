# Characterization of Invariance, Periodic Solutions and Optimization of Dynamic Financial Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time dynamic financial network theory in `arXiv:2501.12156v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records boundary conventions and minor statement discrepancies observed between the compiled preprint `arXiv:2501.12156v1` (`cascading_TCONES_arxiv.tex`) and the Lean 4 formalization in `Papers/arxiv_2501_12156/`. Where a source claim fails literally at a boundary case or switching threshold under the standing assumptions, we pair a compiling counterexample with the natural amended formulation.

### 1. Positivity Characterization Requires Positive Thresholds or Uniformity over $\underline{V}$

- **Source location**: Section III, Lemma 1.
- **Note**: The necessity direction claims that if $V(t) \ge 0$ for all $t \ge 0$ whenever $V(0) \ge \mathbb{0}_n$, then $Dp - \beta \ge 0$. Under the standing definition $\phi(x)_i = 1$ for $x_i < 0$ and $\phi(x)_i = 0$ for $x_i \ge 0$, if the threshold vector satisfies $\underline{V} \le 0$ (e.g., $\underline{V} = \mathbb{0}_n$), then every $V(0) \ge \mathbb{0}_n$ satisfies $\phi(V(0) - \underline{V}) = \mathbb{0}_n$ and never incurs the failure penalty $\beta$, so $V(t) \ge 0$ holds for all $V(0) \ge 0$ even when $Dp - \beta \not\ge 0$.
- **Lean formalization & counterexample**:
  - `Papers.arxiv_2501_12156.lemma1_positivity_iff` formalizes the equivalence under $\underline{V} > 0$, and `Papers.arxiv_2501_12156.lemma1_positivity_uniform_iff` formalizes the equivalence when positivity is quantified over all threshold vectors $\underline{V}$.
  - `Papers.arxiv_2501_12156.erratum_lemma1_counterexample` constructs explicit $2 \times 2$ parameters with nonsingular cross-holding matrix $C = \frac{1}{2}\begin{bmatrix}0 & 1\\ 1 & 0\end{bmatrix}$, strictly positive $D > 0$, $p > 0$, $\beta > 0$, $\underline{V} = 0$, and $Dp - \beta < 0$ such that every trajectory starting from $V(0) \ge 0$ stays nonnegative for all $t \in \mathbb{N}$.

### 2. Boundary of Orthants $\mathcal{X}^k$ vs. the Failure Threshold $\phi(x)_i = \mathbf{1}_{x_i < 0}$

- **Source location**: Notation, Section III (Lemma 3), and Section IV (Theorems 1 and 3).
- **Note**:
  1. In Notation, $\mathcal{X}^k := \{x \in \mathbb{R}^n \mid J^{[k]} x \ge 0\}$ is closed, while $\phi(x)_i = 1$ iff $x_i < 0$ and $\phi(x)_i = 0$ iff $x_i \ge 0$. Consequently, the switching regime $\{x \mid \phi(x) = \phi^{[0]}\}$ equals $\mathcal{X}^0 = \{x \mid x \ge 0\}$, whereas the all-failing switching regime $\{x \mid \phi(x) = \phi^{[2^n-1]}\}$ is the open orthant $\mathrm{int}(\mathcal{X}^{2^n-1}) = \{x \mid x < 0\}$.
  2. In Theorem 3, the proof sets $x(0) \in \mathcal{X}^{2^n-1}$ (closed, $x(0) \le 0$) and asserts $\phi(x(0)) = \mathbb{1}_n$. At the boundary $x(0) = 0 \in \mathcal{X}^{2^n-1}$, $\phi(0) = 0 \ne \mathbb{1}_n$; thus $x(1) = (C - I_n)\underline{V} + Dp$, which need not stay nonpositive when $0 < r < \beta$.
  3. Similarly, in Theorem 1, $J^{[k]}(C^t(V(0) - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}) \ge 0$ characterizes the affine mode-$k$ trajectory remaining in $\mathcal{X}^k$, while the switched dynamics coincides with mode $k$ iff the trajectory stays in the switching regime $\{x \mid \phi(x) = \phi^{[k]}\}$.
- **Lean formalization & counterexample**:
  - `Papers.arxiv_2501_12156.switchOrthant` separates the exact switching regime from `closedOrthant` and `openOrthant`; Theorems 1 and 3 are proved in both exact switching and mode-$k$ formulations (`theorem1_region_of_attraction_closedOrthant`, `theorem1_region_of_attraction_switchOrthant`, `theorem3_orthant_neg_invariant_of_lt_beta`, `theorem3_orthant_neg_strict_entry_iff`, and `theorem3_orthant_neg_switchOrthant_invariant_iff`, which gives the exact necessary and sufficient condition for `switchOrthant n (2^n - 1)` invariance: $((C - I_n)\underline{V} + Dp)_i \le \beta_i$, strict on zero rows of $C$).
  - `Papers.arxiv_2501_12156.erratum_theorem3_boundary_counterexample` exhibits a valid $2 \times 2$ cross-holding system ($C = \frac{1}{2}\begin{bmatrix}0 & 1\\ 1 & 0\end{bmatrix}$ nonsingular, $D > 0$, $p > 0$, $\beta > 0$) satisfying $(C - I_2)\underline{V} + Dp = \frac{1}{4}\mathbb{1}_2 < \beta$ where the closed negative orthant $\mathcal{X}^3$ fails to be forward-invariant under `shiftedStep` at $x_0 = 0$.

### 3. Theorem 4 Hypothesis ($n \ge 2$ and Strict Nonnegativity vs. Zero Cross-Holdings) and Proof Index Typo

- **Source location**: Section IV, Theorem 4.
- **Clarification**: For $n \le 1$, no intermediate index $k \notin \{0, 2^n - 1\}$ with $k < 2^n$ exists, so the claim holds vacuously for $n \le 1$. Inside the proof of Theorem 4, the preprint writes $k \ne 2^{n-1}$ (for $2^n - 1$) and indexes row $h$ rather than row $i$; the mathematical argument uses row $i$ with $J^{[k]}_{ii} = -1$ and $C_{ij} > 0$, formalized directly in `Papers.arxiv_2501_12156.theorem4_intermediate_orthant_not_invariant`.

### 4. Exact Rational Values in Example 2

- **Source location**: Section V, Example 2.
- **Clarification**: Example 2 reports 4-decimal rounded floats ($\alpha = 0.1220$, $\gamma = 1.0976$, $\delta = 0.5556$, and $x(0) = [0.6754, -1.3678, -0.6754, 1.3678]^\top$). The exact rational fixed points and period-8 cycle are $\alpha = 5/41$, $\gamma = 45/41$, $\delta = 5/9$, and $(595/881, 1845/881, 1205/881, 405/881)$, formalized in `PeriodicSolutions.lean`. (In addition, Example 2 prints $\underline{x}$ in place of $\underline{V}$.)

### 5. Column Dimension in Eq. (17)

- **Source location**: Section VI, Eq. (17).
- **Clarification**: In Eq. (17), the display prints $\mathbb{1}_n^\top D \le \mathbb{1}_n^\top$ for $D \in \mathbb{R}^{n \times m}$, whereas the accompanying prose states "the columns of matrix $D$ sum to at most $1$". Each of the $m$ column sums satisfies $(\mathbb{1}_n^\top D)_j = \sum_{i=1}^n D_{ij} \le 1$ (so the right-hand side is $\mathbb{1}_m^\top$ when $m \ne n$). The column-sum constraint $\mathbb{1}_n^\top D \le \mathbb{1}_m^\top$ is formalized for arbitrary $n, m \in \mathbb{N}$ in `Papers.arxiv_2501_12156.HasColSumsAtMostOne`.

### 6. Non-Critical Convergence Proof Details in Section V

- **Source location**: Section V, Theorem 8 (unlabelled theorem on non-critical convergence).
- **Clarification**: In the proof of non-critical convergence, the source writes $\|x - \bar{x}\| \le \rho$, which must be strict ($\|x - \bar{x}\|_1 < \rho$ or $< (1 - q)\rho$ in the $\ell_1$ contraction norm where $\|C x\|_1 \le q \|x\|_1$ with $q = \max_j \sum_i C_{ij} < 1$) to exclude sign-flipped boundary points at $|x_k| = \rho$ and to contract $w = (I - C^T)^{-1}(x(t_0 + T) - x(t_0))$ within $\|w\|_1 < \rho$. The formalization `Papers.arxiv_2501_12156.theorem8_nonCritical_converges_to_equilibrium_or_periodic` carries out this exact $\ell_1$-contraction and pigeonhole/compactness argument unconditionally.

### 7. Unused Nonsingularity Condition in `IsCrossHoldingMatrix`

- **Source location**: Section II (Problem Formulation).
- **Clarification**: Section II describes $C$ as nonnegative and nonsingular with $C_{ii} = 0$ and $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$. Because invertibility of $I_n - C$ and all results in Sections III–VI depend only on $C_{ij} \ge 0$, $C_{ii} = 0$, and $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$, `Papers.arxiv_2501_12156.IsCrossHoldingMatrix` omits the unused condition $\det(C) \ne 0$ (strictly strengthening all downstream theorems), while all network witnesses (`erratum_lemma1_counterexample`, `erratum_theorem3_boundary_counterexample`, and `nonvacuity_financial_network_witness`) explicitly verify `C.det ≠ 0`.

### 8. Uncertain Cross-Holding Bounds and Asymptotic Hypercube Formulations

- **Source location**: Subsection IV-A, Eq. (11) and Theorem 6.
- **Clarification**:
  1. Eq. (11) writes $0 < c_{ij}^- \le c_{ij}(t) \le c_{ij}^+$; `IsAdmissibleMatrixSeq` assumes only $0 \le C^-_{ij}$, which strictly generalizes the inclusion and allows $C^-$ to be a cross-holding matrix ($C^-_{ii} = 0$).
  2. The prose before Theorem 6 swaps the labels $C^+$ and $C^-$, and item 3 calls $\mathcal{P}^+$ the "largest robust invariant set" for $x(t+1) = C^+ x(t) + r$; the formalization uses the intended lower/upper matrices and `healthyInvariantSet Cplus r`.
  3. Theorem 6 item 2 is formalized in both the $\varepsilon$-$T$ neighborhood form (`theorem6_asymptotic_hypercube`) and the literal componentwise $\liminf$/$\limsup$ form (`theorem6_asymptotic_hypercube_liminf_limsup`).

### 9. Kronecker Dimension in Lifted System Eq. (12)

- **Source location**: Section V, Eq. (12).
- **Clarification**: Eq. (12) writes $\mathbb{1}_n \otimes (Dp + (C - I)\underline{V})$ in place of $\mathbb{1}_h \otimes r$; `IsLiftedPeriodicSolution` formalizes the exact $h$-block cyclic system $Z_i = C Z_{(i-1)\bmod h} + r - B\phi(Z_{(i-1)\bmod h})$.

## Source & Attribution

- **Title**: *Characterization of Invariance, Periodic Solutions and Optimization of Dynamic Financial Networks*
- **Author(s)**: Leonardo Stella, Dario Bauso, Franco Blanchini, Patrizio Colaneri
- **Copyright**: Copyright © 2025 Leonardo Stella, Dario Bauso, Franco Blanchini, Patrizio Colaneri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12156 (`arXiv:2501.12156v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, numbered lemmas, numbered and unnumbered theorems, examples, and optimization formulations in the compiled source of `arXiv:2501.12156v1` (`cascading_TCONES_arxiv.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside strictly inside `namespace Papers.arxiv_2501_12156`.

- **Notation & Problem Formulation (`Defs.lean`)**: Componentwise failure indicator $\phi(x)$, $2^n$ binary characteristic vectors $\phi^{[k]}$, diagonal sign matrices $J^{[k]}$, closed/open/switching orthants $\mathcal{X}^k$, Metzler and cross-holding matrices ($C_{ij} \ge 0$, $C_{ii} = 0$, $\mathbb{1}_n^\top C < \mathbb{1}_n^\top$), equity dynamics $V(t + 1) = C V(t) + D p - B \phi(V(t) - \underline{V})$, shifted dynamics $x(t + 1) = C x(t) + r - B \phi(x(t))$, order-preservation (`shiftedTraj_mono`, `equityTraj_mono`), $\ell_1$ Schur contraction and Schur stability (`IsCrossHoldingMatrix.isSchurStable`), and positivity of $(I_n - C)^{-1}$.
- **Preliminary Results (`Defs.lean`)**: Necessary and sufficient positivity condition $D p - \beta \ge 0$ (`lemma1_positivity_iff`, `lemma1_positivity_uniform_iff`, and boundary counterexample `erratum_lemma1_counterexample`), local asymptotic stability of interior orthant equilibria (`lemma2_locally_asymptotically_stable`, `lemma2_locally_asymptotically_stable_of_isEquilibriumX`), uniqueness in each orthant (`lemma3_unique_in_orthant`), and characterizations of positive and negative equilibria (`lemma3_item1_exists_nonneg_equilibrium_iff` through `lemma3_item4_unique_neg_equilibrium`).
- **Region of Attraction and Invariance (`Invariance.lean`)**: Mode-$k$ affine dynamics (`modeTrajV`, `modeTrajX`), orthant regions of attraction (`theorem1_region_of_attraction_closedOrthant`, `theorem1_region_of_attraction_switchOrthant`, `theorem1_region_of_attraction_zero_iff`), invariance of $\mathcal{X}^0$ (`theorem2_orthant_zero_invariant_iff`) and $\mathcal{X}^{2^n - 1}$ (`theorem3_orthant_neg_invariant_of_lt_beta`, `theorem3_orthant_neg_strict_entry_iff`, `theorem3_orthant_neg_switchOrthant_invariant_iff`, and boundary counterexample `erratum_theorem3_boundary_counterexample`), non-invariance of intermediate orthants (`theorem4_intermediate_orthant_not_invariant`), and finite-horizon determination (`theorem5_finite_determination_zero`, `theorem5_finite_determination_neg`, `exists_horizon_finite_determination_zero`, `exists_horizon_finite_determination_neg`).
- **Planar Example & Uncertain Cross-Holdings (`UncertainInvariance.lean`)**: Planar four-quadrant example (`ex1C`, `ex1_orthantEquilibriumV_*`, `ex1_quadrant_*_invariant`, `ex1_quadrant_two_rect_invariant`, `ex1_quadrant_four_rect_invariant`) and the time-varying uncertain system $x(t + 1) = C(t) x(t) + r$ with bounds $C^- \le C(t) \le C^+$ (`theorem6_robust_invariant_eq`, `theorem6_traj_sandwich`, `theorem6_asymptotic_hypercube`, `theorem6_asymptotic_hypercube_liminf_limsup`, `theorem6_last_hope_set`).
- **Periodic Solutions (`PeriodicSolutions.lean`)**: $h$-step lifted periodic equation (`liftedC`, `liftedB`, `IsLiftedPeriodicSolution`), nonexistence of minimal period-2 orbits (`theorem7_no_period_two`, `isPeriodicTraj_two_iff_isEquilibriumX`), the 4-node counterexample with 8 equilibria and an exact rational period-8 cycle (`ex2_all_eight_equilibria`, `ex2_traj_periodic_eight`), non-critical and separated trajectories, and convergence of non-critical trajectories to equilibria or periodic orbits (`theorem8_nonCritical_converges_to_equilibrium_or_periodic`).
- **Minimal Cash Injection & Asset Allocation (`CashInjection.lean`)**: Maximal positive invariant region $\mathcal{M}^+$ (`maximalPositiveInvariantRegion`, maximality and $\mathcal{M}^+ = \mathcal{X}^0 \leftrightarrow r \ge 0$), minimal cash injection problem and closed-form solution for lower-bounded regions, 10-dimensional sample pair (`sampleX0`, `sampleV`), step-by-step asset allocation constraints (`HasColSumsAtMostOne`, `Matrix.IsEntrywiseNonneg`, `SatisfiesEquilibriumConstraint`, `IsFeasibleAssetMatrix`), iterative update (`alg1Step`, `alg1Traj`), the $10$-organization uniform cross-holding benchmark (`uniformCrossHoldingMatrix`, `ex3SampleD_isFeasibleAssetMatrix`), and joint standing-hypothesis witness (`nonvacuity_financial_network_witness`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2501_12156.Defs` | Notation, problem formulation, monotonicity, $\ell_1$ contraction, Lemmas 1–3 |
| `Papers.arxiv_2501_12156.Invariance` | Section IV: Regions of attraction, orthant invariance, finite determination (Theorems 1–5) |
| `Papers.arxiv_2501_12156.UncertainInvariance` | Section IV Example 1 and Subsection IV-A: Uncertain cross-holding case (Theorem 6) |
| `Papers.arxiv_2501_12156.PeriodicSolutions` | Section V: Lifted system, no period-2 orbits, period-8 counterexample, non-critical convergence (Theorems 7–8) |
| `Papers.arxiv_2501_12156.CashInjection` | Section VI: Maximal positive invariant region, cash injection, asset allocation, Algorithm 1, Example 3 |
| `## Formalization Notes` | Statement notes and boundary-convention clarifications relative to `arXiv:2501.12156v1` |
