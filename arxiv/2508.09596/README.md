# Random Greedy Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Renjie Ding and Dongling Wang, *"Random Greedy Fast Block Kaczmarz Method
for Solving Large-Scale Nonlinear Systems"* (`arXiv:2508.09596v1`, compiled from
`AML25.tex`, dated 2025-08-13).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`AML25.tex` of Renjie Ding and Dongling Wang, *"Random Greedy Fast
Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems"* (`arXiv:2508.09596v1`, dated
2025-08-13). Each discrepancy below is accompanied by a formally verified counterexample on a
genuine carrier satisfying all standing hypotheses of Assumption 2.1 (proved under standard Lean
axioms in `Papers.arxiv_2508_09596.Counterexamples`) together with a sharp amended statement
proved in `Papers.arxiv_2508_09596.Defs` and `Papers.arxiv_2508_09596.Convergence`.

### 1. Missing Exponent `2` in the Denominator of the Update Formula

* **Location**: `AML25.tex`, Eq. (7) (Line 125), Algorithm 1 (Line 142), and the statement of
  Lemma 2.1 (Line 190).
* **Compiled statement**: The update formula is printed as
  $$x_{k+1} = x_k - \gamma \frac{\omega_k^T F_{\mathcal{I}_k}(x_k)}{\|F'_{\mathcal{I}_k}(x_k)^T \omega_k\|} F'_{\mathcal{I}_k}(x_k)^T \omega_k,$$
  with the unsquared norm $\|F'_{\mathcal{I}_k}(x_k)^T \omega_k\|$ in the denominator.
* **Note**: Minimizing the weighted linear residual objective in Eq. (6) (Line 118) and the proof
  of Lemma 2.1 (Lines 203–212) both require the squared Euclidean norm
  $\|F'_{\mathcal{I}_k}(x_k)^T \omega_k\|_2^2$ in the denominator. With the unsquared norm, the step
  is not scale-invariant and can increase the error even for a linear system.
* **Formal counterexample**: `Papers.arxiv_2508_09596.counterexample_unsquared_update_step`
  exhibits the linear map $F(x) = 4x$ on $\mathbb{R}^1$ ($D = \mathbb{R}^1$, $\eta = 0$,
  $\varepsilon = 4$, $x_* = 0$, $\gamma = 1$, $x_0 = 1$, $\omega_0 = F(x_0)$), which satisfies all
  of Assumption 2.1, yet the unsquared update produces $\|x_1 - x_*\|_2^2 = 225 > 1 = \|x_0 - x_*\|_2^2$
  and violates Lemma 2.1 Eq. (9).
* **Formalization**: `Papers.arxiv_2508_09596.rgfbkStep` and
  `Papers.arxiv_2508_09596.rgfbkResidualStep` use the squared norm
  $\|F'_I(x)^T \omega\|_2^2$. At $\gamma = 1$, this update uniquely solves the minimum-norm
  problem for Eq. (6)
  (`Papers.arxiv_2508_09596.weightedLinearResidual_rgfbkStep_one` and
  `Papers.arxiv_2508_09596.norm_rgfbkStep_one_sub_le_of_weightedLinearResidual_zero`).

### 2. Factor `1 + η²` Instead of `(1 + η)²` in Proposition 2.1 Eq. (3.2) and Theorem 2.1 (Eq. (10))

* **Location**: `AML25.tex`, Proposition 2.1, Eq. (3.2) (Line 185), propagating into
  Theorem 2.1, Eq. (10) (Lines 232, 249–252) and the post-Theorem 2.1 remark (Lines 259–262).
* **Compiled statement**: Under the local tangential cone condition with constant $\eta < 1/2$,
  Proposition 2.1 Eq. (3.2) asserts
  $$\|F_I(x_1) - F_I(x_2)\|_2^2 \ge \frac{1}{1 + \eta^2} \|F'_I(x_1)(x_1 - x_2)\|_2^2.$$
* **Note**: Combining Eq. (3.1) ($\|u - v\|_2 \le \eta \|u\|_2$) with the triangle
  inequality gives $\|v\|_2 \le (1 + \eta) \|u\|_2$, and squaring yields the denominator
  $(1 + \eta)^2 = 1 + 2\eta + \eta^2$, which is strictly larger than $1 + \eta^2$ whenever
  $\eta > 0$.
* **Formal counterexample**: `Papers.arxiv_2508_09596.counterexample_prop_2_1_literal_denom`
  constructs the smooth nonlinear map $F(x) = x + \frac{1}{4}\arctan(x)$ on $\mathbb{R}^1$
  ($D = \mathbb{R}^1$, $\eta = 1/4 < 1/2$, $\varepsilon = 1$, $F(0) = 0$), which satisfies all of
  Assumption 2.1, yet at $x_1 = 0$, $x_2 = 10$, $I = \{0\}$,
  $$\|F_I(x_1) - F_I(x_2)\|_2^2 < \frac{441}{4} < \frac{2500}{17} = \frac{1}{1 + (1/4)^2} \|F'_I(x_1)(x_1 - x_2)\|_2^2.$$
* **Formalization**: `Papers.arxiv_2508_09596.tangentialCone_subvector_diff_sq_ge` establishes
  the sharp lower bound with factor $\frac{1}{(1 + \eta)^2}$, which propagates cleanly through all
  versions of Theorem 2.1 and the optimal relaxation remark in
  `Papers.arxiv_2508_09596.Convergence`.

### 3. Reversed Cauchy–Schwarz Step for General Weights in Lemma 2.1

* **Location**: `AML25.tex`, Lemma 2.1, Eq. (8) (Lines 192 and 211–212).
* **Compiled statement**: For an arbitrary weight vector $\omega_k$, Line 192 asserts
  $$\|x_{k+1} - x_*\|_2^2 \le \|x_k - x_*\|_2^2 - [2\gamma(1 - \eta) - \gamma^2] \frac{|\omega_k^T F_{\mathcal{I}_k}(x_k)| \cdot \|F_{\mathcal{I}_k}(x_k)\|_2}{\sigma_{\max}^2(F'_{\mathcal{I}_k}(x_k)) \cdot \|\omega_k\|_2}.$$
* **Note**: Between Lines 211 and 212 of the proof, the negative term
  $(\gamma^2 - 2\gamma) |\omega_k^T F_I(x_k)|^2$ (for $\gamma \in (0, 2)$) is bounded above by
  replacing $|\omega_k^T F_I(x_k)|^2$ with
  $|\omega_k^T F_I(x_k)| \cdot \|\omega_k\|_2 \cdot \|F_I(x_k)\|_2$. Because $\gamma^2 - 2\gamma < 0$,
  the Cauchy–Schwarz inequality $|\omega_k^T F_I(x_k)| \le \|\omega_k\|_2 \|F_I(x_k)\|_2$ runs in
  the opposite direction unless $\omega_k$ is collinear with $F_I(x_k)$.
* **Formal counterexample**: `Papers.arxiv_2508_09596.counterexample_lemma_2_1_general_weight`
  takes $F = \mathrm{id} : \mathbb{R}^2 \to \mathbb{R}^2$ ($D = \mathbb{R}^2$, $\eta = 0$,
  $\varepsilon = 1$, $x_* = 0$), $\gamma = 1$, $I = \{0, 1\}$, $x_0 = (1, 0)$, and
  $\omega_0 = (1, 1)$: the actual squared error is $1/2$, whereas the right-hand side of Line 192
  evaluates to $1 - 1/\sqrt{2} < 1/2$.
* **Formalization**:
  - For arbitrary weights $\omega_k$, the exact pre-degradation inequalities from Lines 202–211 are
    proved in `Papers.arxiv_2508_09596.norm_rgfbkStep_sub_sq_eq`,
    `Papers.arxiv_2508_09596.lemma_2_1_general_weight_exact`, and
    `Papers.arxiv_2508_09596.lemma_2_1_general_weight_sigmaMax`.
  - When $\omega_k$ is aligned with $F_I(x_k)$ ($|\omega_k^T F_I(x_k)| = \|\omega_k\|_2 \|F_I(x_k)\|_2$),
    Line 192 holds (`Papers.arxiv_2508_09596.lemma_2_1_aligned_weight`). In particular, the
    residual-weight specialization $\omega_k = F_I(x_k)$ (Line 196, Eq. (9)) holds unconditionally
    (`Papers.arxiv_2508_09596.lemma_2_1_residual_weight`), and this is the sole case used in
    Theorem 2.1.

### 4. Block Column-Rank Hypothesis and Subsampling Factor in Theorem 2.1 (Eq. (10))

* **Location**: `AML25.tex`, Theorem 2.1, Eq. (10) (Lines 228–235 and proof Lines 250–252).
* **Compiled statement**: Assuming only Assumption 2.1 (full column rank of the full Jacobian
  $F'(x)$) and $1 \le \beta \le \alpha \le m$, Theorem 2.1 asserts
  $$\mathbb{E}[\|x_{k+1} - x_*\|_2^2] \le \left(1 - \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta^2) \kappa_{\alpha, \beta}^2(F'(x_k))}\right) \mathbb{E}[\|x_k - x_*\|_2^2].$$
* **Note**: Line 250 of the proof invokes
  $\|F'_I(x_k)(x_k - x_*)\|_2^2 \ge \sigma_{\min}^2(F'_I(x_k)) \|x_k - x_*\|_2^2$ for every
  realized block $I \in \mathcal{I}^{\alpha, \beta}$. Since $\sigma_{\min}(F'_I(x_k))$ denotes the
  smallest *nonzero* singular value (`AML25.tex` Line 96), that lower bound holds only when
  $x_k - x_* \in (\ker F'_I(x_k))^\perp$ (for example, when $F'_I(x_k)$ has full column rank $n$).
  Whenever $\beta < n$, the block $F'_I(x_k) \in \mathbb{R}^{\beta \times n}$ has nontrivial
  kernel and the claimed rate fails even at $\eta = 0$ (where $1 + \eta^2 = (1 + \eta)^2 = 1$).
* **Formal counterexample**: `Papers.arxiv_2508_09596.counterexample_theorem_2_1_literal_subsampling`
  takes $F = \mathrm{id} : \mathbb{R}^2 \to \mathbb{R}^2$ ($D = \mathbb{R}^2$, $\eta = 0$,
  $\varepsilon = 1$, $x_* = 0$), $\alpha = \beta = 1$, $\gamma = 1 \in (0, 2)$, and
  $x_0 = (1, 1)$. Every $1 \times 2$ row block of $I_2$ has $\sigma_{\max} = \sigma_{\min} = 1$,
  so $\kappa_{1, 1}(F'(x_0)) = 1$ and the claimed right-hand side is $0$, whereas
  $\mathbb{E}[\|x_1 - x_*\|_2^2] = 1 > 0$.
* **Adjusted formulations** (both proved in `Papers.arxiv_2508_09596.Convergence`):
  1. **Full-column-rank / row-space block regime**: When $x_k - x_* \in (\ker F'_I(x_k))^\perp$
     (in particular when every realized block $F'_I(x_k)$ has full column rank $n$), the
     $\kappa_{\alpha, \beta}^2(F'(x_k))$ rate holds with the repaired denominator $(1 + \eta)^2$:
     `Papers.arxiv_2508_09596.theorem_2_1_conditional_block_orthKer`,
     `Papers.arxiv_2508_09596.theorem_2_1_conditional_block_fullRank`,
     `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_block_fullRank`, and
     `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_block_fullRank_exists`.
  2. **General subsampling regime ($1 \le \beta \le \alpha \le m$) under Assumption 2.1 alone**:
     Using the greedy block energy dominance bound
     $\frac{1}{\binom{m}{\alpha}} \sum_{J \in \Omega^\alpha} \|F_{\mathcal{I}_k(J)}(x_k)\|_2^2 \ge \frac{\beta}{m} \|F(x_k)\|_2^2$
     (`Papers.arxiv_2508_09596.expectation_norm_subvector_greedyBlock_sq_ge`), linear
     convergence in expectation holds for all $1 \le \beta \le \alpha \le m$ without any block
     column-rank hypothesis, with rate
     $1 - \frac{\beta}{m} \cdot \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa(F'(x_k))^2}$:
     `Papers.arxiv_2508_09596.theorem_2_1_random_greedy_subsampling`,
     `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_of_standingAssumptions`, and
     `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation`.

### 5. Non-Injectivity of the Greedy Block Map `J ↦ I_k(J)`

* **Location**: `AML25.tex`, Section 2 (Lines 108–112) and proof of Theorem 2.1 (Line 248).
* **Compiled statement**: Lines 108–112 assert that $\mathbb{P}(\mathcal{I}_k = \mathcal{I}_k(J_k)) = 1/\binom{m}{\alpha}$
  and that each realization $\mathcal{I}_k(J_k) \in \mathcal{I}^{\alpha, \beta}$ corresponds to a
  unique index set, and Line 248 sums over $\mathcal{I}_k \in \mathcal{I}^{\alpha, \beta}$ with
  weight $1/\binom{m}{\alpha}$.
* **Note**: Whenever $1 \le \beta < \alpha < m$, distinct $\alpha$-subsets
  $J_1 \ne J_2 \in \Omega^\alpha$ can share the same top-$\beta$ residual subset
  $\mathcal{I}_k(J_1) = \mathcal{I}_k(J_2)$, so $|\mathcal{I}^{\alpha, \beta}| < \binom{m}{\alpha}$
  and a sum over distinct elements of $\mathcal{I}^{\alpha, \beta}$ with weight
  $1/\binom{m}{\alpha}$ undercounts repeated realizations.
* **Formal counterexample**: `Papers.arxiv_2508_09596.counterexample_greedyBlock_not_injective`
  verifies for $m = 3$, $\alpha = 2$, $\beta = 1$, and $r = (3, 2, 1)$ that
  $J_1 = \{0, 1\} \ne \{0, 2\} = J_2$ in $\Omega^2$ both map to $\{0\}$, giving
  $|\mathcal{I}^{2, 1}| = 2 < 3 = \binom{3}{2}$.
* **Formalization**: `Papers.arxiv_2508_09596.expectedStepErrorSq` and
  `Papers.arxiv_2508_09596.expectedIterErrorSq` compute the expectation directly over the uniform
  control-set draw $J \in \Omega^\alpha$ with weight $1/\binom{m}{\alpha}$, preserving exact
  probabilities with multiplicities.

### 6. Explicit Parameter-Range and Rate-Parameterization Guardrails

* **Relaxation parameter range in Lemma 2.1**: In `AML25.tex`, Lemma 2.1 does not state an explicit
  range for $\gamma$ (whereas Algorithm 1 specifies $\gamma \in (0, 2)$ and Theorem 2.1 specifies
  $\gamma \in (0, 2(1 - \eta))$). The formalizations `lemma_2_1_general_weight_exact`,
  `lemma_2_1_general_weight_sigmaMax`, `lemma_2_1_aligned_weight`, and `lemma_2_1_residual_weight`
  explicitly require `0 ≤ γ` (and `0 ≤ 2 * γ * (1 - η) - γ ^ 2` for the contraction bounds in
  `lemma_2_1_aligned_weight` and `lemma_2_1_residual_weight`, i.e., $\gamma \in [0, 2(1 - \eta)]$).
* **No invariant-ball containment or extra $\bar{\kappa}$ hypothesis required for Theorem 2.1**:
  Under `LocalTangentialCone` (`AML25.tex` Assumption 2.1(i)), the kernel and rank of every block
  Jacobian $F'_I(x)$—and hence of the full Jacobian $F'(x)$—are globally constant on $\mathbb{R}^n$
  (`ker_blockJacobian_eq_of_localTangentialCone`, `rank_blockJacobian_eq_of_localTangentialCone`).
  Together with $x_* \in D$ (`AML25.tex` Line 229), this propagates full column rank of $F'(x)$
  to all of $\mathbb{R}^n$ (`rank_jacobianMatrix_eq_n_of_standingAssumptions`) without requiring
  `Metric.closedBall x_star ‖x₀ - x_star‖ ⊆ D`. Moreover, since $F \in C^1$, Weyl's singular-value
  perturbation inequality and compactness of the invariant closed ball
  `Metric.closedBall x_star ‖x₀ - x_star‖` (invariant under every step by
  `rgfbkResidualStep_mem_closedBall`) yield a uniform condition-number upper bound $\bar{\kappa} \ge 1$
  on the ball automatically. Consequently, `theorem_2_1_converges_in_expectation` (under
  `StandingAssumptions` + $x_* \in D$ alone) and
  `theorem_2_1_converges_in_expectation_block_fullRank_exists` (for $C^1$ maps with full column
  rank on realized blocks over the closed ball) require **neither** ball containment in $D$ **nor**
  an explicit $\bar{\kappa}$ hypothesis. The explicit-rate variants
  `theorem_2_1_converges_in_expectation_of_standingAssumptions` and
  `theorem_2_1_converges_in_expectation_block_fullRank` accept $\bar{\kappa} \ge 1$ bounded only on
  the invariant closed ball `Metric.closedBall x_star ‖x₀ - x_star‖` solely to state the
  closed-form geometric rate $\rho$ explicitly in terms of $\bar{\kappa}$.

### Minor Notational Typos Handled Silently

* `AML25.tex` Line 165 (Assumption 2.1(i)): prints $\eta_i \in [0, \eta)$ with
  $\eta = \max_{1 \le i \le m} \eta_i < 1/2$; the formalization uses the non-contradictory closed
  upper bound $0 \le \eta_i \le \eta < 1/2$ (`LocalTangentialCone`).
* `AML25.tex` Lines 232–234 and 252–262: prints $\kappa_{\alpha, \beta}(F(x_k))$ where the
  Jacobian argument $\kappa_{\alpha, \beta}(F'(x_k))$ is intended (matching Eq. (5) and
  Line 251).
* `AML25.tex` Line 250: prints $\sigma_{\max}^2(F'_{\mathcal{I}_k}(x_k))$ in the numerator where
  $\sigma_{\min}^2(F'_{\mathcal{I}_k}(x_k))$ is intended (as reflected in Line 251).

## Source & Attribution

- **Title**: *Random Greedy Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems*
- **Author(s)**: Renjie Ding, Dongling Wang
- **Copyright**: Copyright © 2025 Renjie Ding, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09596 (`arXiv:2508.09596v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main convergence theorems, counterexamples to formalization notes,
non-vacuity witnesses, and numerical-example problem definitions in `Papers/arxiv_2508_09596/` are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms and no `sorry`.

The formalization covers every compiled mathematical definition, assumption, proposition, lemma,
theorem, remark, and benchmark problem statement in `AML25.tex`. Five mathematical discrepancies in
the compiled preprint are formally refuted on genuine carriers satisfying all standing hypotheses
of Assumption 2.1 and paired with sharp amended theorems (see [Formalization Notes](#formalization-notes)). Empirical
iteration-count and CPU-time benchmark plots/tables in Section 3 (Figures 1–4, Table 1) and the
prose summary in Section 4 (Concluding remarks) are observational numerical experiments rather than
mathematical theorems; the underlying nonlinear systems (Example 3.1: discrete Chandrasekhar
H-equation; Example 3.2: Broyden Tridiagonal Function) and stopping criterion are formalized in
`Examples.lean`.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2508_09596` across the four standalone modules in
`Papers/arxiv_2508_09596/`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_09596/Defs.lean` | Subvectors, row submatrices, singular values $\sigma_{\max}/\sigma_{\min}$, spectral condition number $\kappa(A)$, uniform sample space $\Omega^\alpha$, greedy block selector $\mathcal{I}_k(J_k)$, stochastic greedy condition number $\kappa_{\alpha,\beta}(A)$, combinatorial random-greedy residual dominance, weighted linear residual objective, RGFBK update step, minimum-norm optimality at $\gamma = 1$, and sketched Newton equivalence. |
| `Papers/arxiv_2508_09596/Convergence.lean` | Assumption 2.1 (`LocalTangentialCone`, `RowBoundedFullRankJacobian`, `StandingAssumptions`), Proposition 2.1 (Eq. 3.1 and sharp Eq. 3.2), Lemma 2.1 (exact expansion, general-weight, aligned-weight, and residual-weight bounds), closed-ball invariance, global kernel/rank constancy (`ker_blockJacobian_eq_of_localTangentialCone`, `rank_jacobianMatrix_eq_n_of_standingAssumptions`), Theorem 2.1 (unconditional `theorem_2_1_converges_in_expectation`, explicit-rate `theorem_2_1_converges_in_expectation_of_standingAssumptions`, and full-column-rank block regimes `theorem_2_1_converges_in_expectation_block_fullRank` / `_exists`), multi-step geometric decay, convergence in expectation to $0$, and optimal relaxation parameter $\gamma = 1 - \eta$. |
| `Papers/arxiv_2508_09596/Counterexamples.lean` | Formal counterexamples under standard Lean axioms for all five compiled source discrepancies in `AML25.tex`, each verified against all standing hypotheses of Assumption 2.1. |
| `Papers/arxiv_2508_09596/Examples.lean` | Genuine nonlinear overdetermined ($3 \times 2$) non-vacuity witnesses instantiating both convergence regimes of Theorem 2.1, plus the Section 3 stopping criterion, discrete Chandrasekhar H-equation (Eq. (12)), and Broyden Tridiagonal Function. |

## Paper-to-Lean Correspondence

| Compiled Source Item (`AML25.tex`) | Lean Declaration(s) in `Papers.arxiv_2508_09596` | Notes |
|:--- |:--- |:--- |
| Section 1 Notation & Eq. (5) (Lines 96–101) | `subvector`, `rowSubmatrix`, `sigmaMax`, `sigmaMin`, `matrixCondNum`, `stochasticGreedyCondNum` | Uses canonical `EuclideanSpace`, `Matrix.spectralNorm`, and `Matrix.singularValue`. |
| Section 2 Random greedy rule (Lines 108–112) | `sampleSpace`, `greedyBlock`, `greedyRealizations`, `expectation_norm_subvector_greedyBlock_sq_ge` | Uniform expectation over $\Omega^\alpha$; see `## Formalization Notes` §5 (`counterexample_greedyBlock_not_injective`). |
| Eq. (6), Eq. (7), Algorithm 1 (Lines 118–147) | `weightedLinearResidual`, `rgfbkStep`, `rgfbkResidualStep`, `weightedLinearResidual_rgfbkStep_one`, `norm_rgfbkStep_one_sub_le_of_weightedLinearResidual_zero` | Uses squared norm $\|F'_I(x)^T \omega\|_2^2$; see `## Formalization Notes` §1 (`counterexample_unsquared_update_step`). |
| Sketched Newton remark (Lines 150–155) | `sketchVector`, `rgfbkResidualStep_eq_sketched_step` | Exact equivalence at residual weights. |
| Assumption 2.1 (Lines 161–173) | `LocalTangentialCone`, `RowBoundedFullRankJacobian`, `StandingAssumptions` | Faithful componentwise tangential cone + $C^1$ row-bounded full-column-rank Jacobian on closed $D$. |
| Proposition 2.1 Eqs. (3.1)–(3.2) (Lines 176–187) | `tangentialCone_subvector_sq_le`, `tangentialCone_subvector_diff_sq_ge` | Sharp factor $1/(1+\eta)^2$ in Eq. (3.2); see `## Formalization Notes` §2 (`counterexample_prop_2_1_literal_denom`). |
| Lemma 2.1 (Lines 189–225) | `norm_rgfbkStep_sub_sq_eq`, `lemma_2_1_general_weight_exact`, `lemma_2_1_general_weight_sigmaMax`, `lemma_2_1_aligned_weight`, `lemma_2_1_residual_weight` | Residual-weight Eq. (9) holds unconditionally; general-weight Line 192 repaired; see `## Formalization Notes` §3 (`counterexample_lemma_2_1_general_weight`). |
| Theorem 2.1 and Eq. (10) (Lines 228–256) | `theorem_2_1_conditional_block_orthKer`, `theorem_2_1_conditional_block_fullRank`, `theorem_2_1_random_greedy_subsampling`, `theorem_2_1_converges_in_expectation`, `theorem_2_1_converges_in_expectation_of_standingAssumptions`, `theorem_2_1_converges_in_expectation_block_fullRank`, `theorem_2_1_converges_in_expectation_block_fullRank_exists` | Both unconditional `StandingAssumptions` convergence (no extra ball or $\bar{\kappa}$ hypotheses) and full-column-rank block rate proved; see `## Formalization Notes` §4 (`counterexample_theorem_2_1_literal_subsampling`) and non-vacuity witnesses `nonvacuity_theorem_2_1_converges_in_expectation`, `nonvacuity_theorem_2_1_standingAssumptions`, `nonvacuity_theorem_2_1_block_fullRank`. |
| Optimal relaxation remark (Lines 259–263) | `convergenceRateDrop`, `convergenceRateFactor`, `one_sub_eta_mem_Ioo`, `convergenceRateDrop_eq_at_one_sub_eta`, `convergenceRateDrop_le_at_one_sub_eta`, `convergenceRateFactor_ge_at_one_sub_eta` | Proves $\gamma = 1 - \eta$ optimizes the convergence factor over $\gamma \in \mathbb{R}$. |
| Section 3 Stopping criterion & Examples 3.1–3.2 (Lines 286–379) | `stoppingTolerance`, `chandrasekharNode`, `chandrasekharResidual`, `broydenTridiagonal`, `broydenTridiagonal_contDiff` | Exact discrete problem definitions and structural properties. |

## Verification

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2508_09596.Defs \
  Papers.arxiv_2508_09596.Convergence \
  Papers.arxiv_2508_09596.Counterexamples \
  Papers.arxiv_2508_09596.Examples
lake exe module-system \
  Papers.arxiv_2508_09596.Defs \
  Papers.arxiv_2508_09596.Convergence \
  Papers.arxiv_2508_09596.Counterexamples \
  Papers.arxiv_2508_09596.Examples
lake exe axioms \
  --module Papers.arxiv_2508_09596.Defs \
  --module Papers.arxiv_2508_09596.Convergence \
  --module Papers.arxiv_2508_09596.Counterexamples \
  --module Papers.arxiv_2508_09596.Examples
```
