# Enhancing Unsupervised Feature Selection via Double Sparsity Constrained Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the model, proximal alternating minimization algorithm, exact penalty
reformulation, convergence analysis, and evaluation metrics from:

> Xianchao Xiu, Anning Yang, Chenyi Huang, Xinrong Li, and Wanquan Liu,
> *Enhancing Unsupervised Feature Selection via Double Sparsity Constrained Optimization*,
> `arXiv:2501.00726v1` (`math.OC` / `cs.LG`, 2025).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source of
`arXiv:2501.00726v1` (`PR.tex`) together with their formal
counterexamples and verified repairs in `Papers.arxiv_2501_00726` under standard Lean axioms.

### 1. Missing Penalty Weights $\mu_1, \mu_2$ in Descent Inequalities (`\eqref{fxyz-x}`, `\eqref{fxyz-xyz}`)

- **Source location**: `PR.tex:1431–1434`, `1439–1440` (Appendix proof of Theorem 1(a)).
- **Note**: Subproblems `\eqref{sub-y}` (`PR.tex:285`) and `\eqref{sub-z}` (`PR.tex:292`)
  minimize $\|X^{k+1} - Y\|_{\mathrm{F}}^2 + \tau_2 \|Y - Y^k\|_{\mathrm{F}}^2$ and
  $\|X^{k+1} - Z\|_{\mathrm{F}}^2 + \tau_3 \|Z - Z^k\|_{\mathrm{F}}^2$, whereas the penalty
  objective $f(X, Y, Z)$ (`\eqref{fxyz}`, `PR.tex:433`) scales those terms by $\mu_1$ and $\mu_2$.
  Consequently, the unscaled descent inequalities
  $$f(X^{k+1}, Y^{k+1}, Z^k) \le f(X^{k+1}, Y^k, Z^k) - \tau_2 \|Y^{k+1} - Y^k\|_{\mathrm{F}}^2$$
  and
  $$f(X^{k+1}, Y^{k+1}, Z^{k+1}) + \tau_1 \|X^{k+1}-X^k\|_{\mathrm{F}}^2 + \tau_2 \|Y^{k+1}-Y^k\|_{\mathrm{F}}^2 + \tau_3 \|Z^{k+1}-Z^k\|_{\mathrm{F}}^2 \le f(X^k, Y^k, Z^k)$$
  can fail when $0 < \mu_1 < 1$ or $0 < \mu_2 < 1$.
- **Counterexample**: [`erratum1_missing_penalty_scaling_counterexample`](Papers/arxiv_2501_00726/Errata.lean) constructs an
  Algorithm 1 sequence with $(d, m) = (2, 1)$, $A = 0$, $s = 1$, $r = 2$, $\mu_1 = 1/4$,
  $\mu_2 = \tau_1 = \tau_2 = \tau_3 = 1$, $X^k = Z^k = (1, 0)^\top$, $Y^0 = (0, 0)^\top$, and
  $Y^1 = (1/2, 0)^\top$, giving $f(X^1, Y^1, Z^0) + \tau_2 \|Y^1 - Y^0\|_{\mathrm{F}}^2 = 5/16 > 1/4 = f(X^1, Y^0, Z^0)$
  and $f(X^1, Y^1, Z^1) + \sum \tau_i \|\Delta_i\|_{\mathrm{F}}^2 = 5/16 > 1/4 = f(X^0, Y^0, Z^0)$.
- **Formalization**: [`IsDscofsAmaSeq.update_Y_descent`](Papers/arxiv_2501_00726/Descent.lean),
  [`IsDscofsAmaSeq.update_Z_descent`](Papers/arxiv_2501_00726/Descent.lean), and [`IsDscofsAmaSeq.sweep_descent`](Papers/arxiv_2501_00726/Descent.lean)
  prove the scaled inequalities with coefficients $\mu_1 \tau_2$ and $\mu_2 \tau_3$ for $\mu_1, \mu_2 \ge 0$.

### 2. Missing Cross-Terms and Weights in Appendix Step 1 Subgradient Inclusions

- **Source location**: `PR.tex:1515`, `1520–1521`, `1539–1546` (Appendix Step 1 proof of
  Theorem 1(d)).
- **Note**:
  1. First-order optimality of `\eqref{sub-x}` at $X^{k+1}$ evaluates the gradient of $f$ at
     $(X^{k+1}, Y^k, Z^k)$ rather than $(X^{k+1}, Y^{k+1}, Z^{k+1})$. Re-centering the $X$-block
     gradient at $(X^{k+1}, Y^{k+1}, Z^{k+1})$ introduces the coupling term
     $2\mu_1(Y^{k+1} - Y^k) + 2\mu_2(Z^{k+1} - Z^k)$, which is omitted in `PR.tex:1515, 1539`.
  2. In `PR.tex:1520–1521`, the normal cones $\mathrm{N}_{\mathcal{S}}$ and $\mathrm{N}_{\mathcal{R}}$
     are evaluated at $X^{k+1}$ rather than $Y^{k+1}$ and $Z^{k+1}$ (as written in
     `PR.tex:1532–1533`), and the $Y$- and $Z$-proximal terms omit the factors $\mu_1, \mu_2$,
     requiring a combined Lipschitz constant depending on $\mu_1, \mu_2$ in place of
     $2\max\{\tau_1, \tau_2, \tau_3\}$ (`PR.tex:1544`).
- **Counterexample**: [`erratum2_missing_cross_terms_inclusion_counterexample`](Papers/arxiv_2501_00726/Errata.lean) constructs
  an Algorithm 1 sequence with $(d, m) = (2, 1)$, $A = 0$, $s = r = 2$,
  $\mu_1 = \mu_2 = \tau_1 = \tau_2 = \tau_3 = 1$, $X^0 = (1, 0)^\top$, $Y^0 = Z^0 = (0, 1)^\top$,
  $X^1 = (1/\sqrt{5}, 2/\sqrt{5})^\top$, and $Y^1 = Z^1 = \tfrac{1}{2}(X^1 + Y^0)$, showing
  $-(\nabla_X f(X^1, Y^1, Z^1) + 2\tau_1(X^1 - X^0)) \notin \mathrm{N}_{\mathcal{M}}(X^1)$
  because its inner product against the tangent vector $(-2/\sqrt{5}, 1/\sqrt{5})^\top$ equals
  $-2/\sqrt{5} \neq 0$.
- **Formalization**: [`IsDscofsAmaSeq.mem_limitingNormalCone_X_step`](Papers/arxiv_2501_00726/Convergence.lean),
  [`IsDscofsAmaSeq.mem_limitingNormalCone_Y_step`](Papers/arxiv_2501_00726/Convergence.lean),
  [`IsDscofsAmaSeq.mem_limitingNormalCone_Z_step`](Papers/arxiv_2501_00726/Convergence.lean), and
  [`IsDscofsAmaSeq.composite_H2`](Papers/arxiv_2501_00726/Convergence.lean) prove the exact inclusions with
  $2\mu_1(Y^{k+1}-Y^k) + 2\mu_2(Z^{k+1}-Z^k)$, $\mu_1\tau_2$, $\mu_2\tau_3$, and bound
  constant $2(|\tau_1| + \mu_1 + \mu_2 + \mu_1|\tau_2| + \mu_2|\tau_3|) + 1$.

### 3. "Strictly Nonincreasing" Wording in Theorem 1(a) and Remark 2

- **Source location**: `PR.tex:485`, `495`, `1443` (Theorem 1(a), Remark 2, and Appendix).
- **Note**: The sequence $\{f(X^k, Y^k, Z^k)\}$ is described as "strictly nonincreasing"; if
  interpreted as strictly decreasing ($f(X^{k+1}, Y^{k+1}, Z^{k+1}) < f(X^k, Y^k, Z^k)$ for all $k$),
  the statement fails whenever the sequence initializes at or reaches a stationary point.
- **Counterexample**: [`erratum3_not_strictly_decreasing_counterexample`](Papers/arxiv_2501_00726/Errata.lean) exhibits the
  constant Algorithm 1 sequence $X^k = Y^k = Z^k = I_1$ with $A = 0$ and all parameters equal to
  $1$, where $f(X^k, Y^k, Z^k) = 0$ for every $k$.
- **Formalization**: [`IsDscofsAmaSeq.antitone_penaltyObj`](Papers/arxiv_2501_00726/Descent.lean) proves monotonicity
  ($f(X^{k+1}, Y^{k+1}, Z^{k+1}) \le f(X^k, Y^k, Z^k)$), and
  [`IsDscofsAmaSeq.strict_descent_of_ne`](Papers/arxiv_2501_00726/Descent.lean) proves strict decrease whenever
  $(X^{k+1}, Y^{k+1}, Z^{k+1}) \neq (X^k, Y^k, Z^k)$ and $\mu_1, \mu_2, \tau_1, \tau_2, \tau_3 > 0$.

### 4. Unconditioned Coercivity Claim Off $\mathcal{M}$ in Theorem 1(b)

- **Source location**: `PR.tex:1453` (Appendix proof of Theorem 1(b)).
- **Note**: The proof invokes global coercivity of $f(X, Y, Z)$ without appealing to the
  Stiefel constraint $X \in \mathcal{M}$. On the ambient Euclidean space $\mathbb{R}^{d \times m} \times
  \mathbb{R}^{d \times m} \times \mathbb{R}^{d \times m}$, $f(X, Y, Z)$ is not coercive.
- **Counterexample**: [`erratum4_not_globally_coercive_counterexample`](Papers/arxiv_2501_00726/Errata.lean) exhibits the
  centered nonzero data matrix $A = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix}$
  ($\sum_{j=1}^2 A_{:j} = 0$, $A \neq 0$) and the ray $X_k = Y_k = Z_k = k (1, 0)^\top$ with
  $\mu_1 = \mu_2 = 1$, where $\|(X_k, Y_k, Z_k)\| = k \to \infty$ while
  $f(X_k, Y_k, Z_k) = -2 k^2 \to -\infty$.
- **Formalization**: [`IsDscofsAmaSeq.isBounded`](Papers/arxiv_2501_00726/Descent.lean) proves sequence boundedness by
  combining $\|X^k\|_{\mathrm{F}}^2 = m$ on $\mathcal{M}$, the uniform lower bound
  $f(X^k, Y^k, Z^k) \ge -m\|A\|_{\mathrm{F}}^2$, and objective monotonicity bounding
  $\|X^k - Y^k\|_{\mathrm{F}}$ and $\|X^k - Z^k\|_{\mathrm{F}}$.

### 5. Missing $X^* \in \mathcal{M}$ Qualification in Exact-Penalty Stationarity Transfer

- **Source location**: `PR.tex:1555–1562` (Appendix proof of Theorem 1(d), citing
  Xiao–Liu–Yuan 2022 Theorem 3.1).
- **Note**: The proof claims unconditionally that any stationary point $X^*$ of
  `\eqref{penc-x}` with $\beta \ge \max\{2(\lambda_0 + \lambda_1), 2m\lambda_2\}$ is also a
  stationary point of `\eqref{sub-x}` (including $(X^*)^\top X^* = I_m$), without assuming
  $X^* \in \mathcal{M}$ or a proximity/second-order qualification. Without such a qualification,
  stationary points of $h(X) = l(X) + g(X)$ in the interior of $\mathcal{B}_\rho$ need not lie on
  the Stiefel manifold $\mathcal{M}$.
- **Counterexample**: [`erratum5_exactPenalty_stationary_not_stiefel_counterexample`](Papers/arxiv_2501_00726/Errata.lean)
  exhibits centered nonzero data $A = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix}$, feasible
  iterates $X^k = (1, 0)^\top \in \mathcal{M}$, $Y^k = (-1, 0)^\top \in \mathcal{S}$, $Z^k = 0 \in \mathcal{R}$
  ($s = r = 1$), $\mu_1 = \mu_2 = \tau_1 = 1$, and $\rho = 2 > \sqrt{1}$: for **every**
  $\beta \in \mathbb{R}$, the interior point $X^* = 0 \in \mathcal{B}_\rho$ satisfies $\nabla l(0) = 0$,
  $\nabla h(0) = 0$, $D(0) = 0$, and first-order stationarity on $\mathcal{B}_\rho$, yet
  $0 \notin \mathcal{M}$.
- **Formalization**: [`stiefel_stationarity_iff_exactPenalty_stationarity`](Papers/arxiv_2501_00726/ExactPenalty.lean)
  proves the exact $\leftrightarrow$ KKT equivalence under the explicit feasibility hypothesis
  $X^* \in \mathcal{M}$ (with $\sqrt{m} < \rho$), [`stiefel_stationarity_of_exactPenalty_isLocalMinOn`](Papers/arxiv_2501_00726/ExactPenalty.lean)
  treats local minimizers on $\mathcal{M}$, and
  [`stiefel_stationarity_of_exactPenalty_isMinOn`](Papers/arxiv_2501_00726/ExactPenalty.lean) transfers **global**
  minimizers on $\mathcal{B}_\rho$ to $X^* \in \mathcal{M}$ and `\eqref{KKTX}` without
  pre-assuming $X^* \in \mathcal{M}$.

### 6. Threshold Tie-Breaking in Hard-Thresholding Formulas `\eqref{yk}` and `\eqref{zk}`

- **Source location**: `PR.tex:391–398`, `411–418`.
- **Note**: Equations `\eqref{yk}` and `\eqref{zk}` set entries/rows to zero only when strictly below
  the $s$-th (respectively $r$-th) largest magnitude $t^{k+1}_s$ (respectively $t^{k+1}_r$), keeping all
  entries/rows with $|W^{k+1}_{ij}| \ge t^{k+1}_s$ (respectively $\|V^{k+1}_{i:}\|_2 \ge t^{k+1}_r$). When
  multiple entries or rows tie at a positive threshold, retaining all of them can exceed the budget
  $s$ (or $r$), violating feasibility in `\eqref{sub-y}` / `\eqref{sub-z}`.
- **Counterexample and formalization**: [`not_mem_entrySparseSet_of_ge_threshold_tie`](Papers/arxiv_2501_00726/Subproblems.lean)
  exhibits a $2 \times 2$ matrix with $s = 1$ and $t = 1$ whose $\ge$-thresholded output has $\ell_0$-norm
  $2 > 1$. The formalization's operators [`entryHardThreshold`](Papers/arxiv_2501_00726/Subproblems.lean) and
  [`rowHardThreshold`](Papers/arxiv_2501_00726/Subproblems.lean) retain an arbitrary top-$s$ (respectively top-$r$) index
  support via `Matrix.exists_isTopMagnitudeSupport`, ensuring feasibility and global optimality
  ([`entryHardThreshold_proxCenterY_isMinOn`](Papers/arxiv_2501_00726/Subproblems.lean),
  [`rowHardThreshold_proxCenterZ_isMinOn`](Papers/arxiv_2501_00726/Subproblems.lean)).

## Source & Attribution

- **Title**: *Enhancing Unsupervised Feature Selection via Double Sparsity Constrained Optimization*
- **Author(s)**: Xianchao Xiu, Anning Yang, Chenyi Huang, Xinrong Li, Wanquan Liu
- **Copyright**: Copyright © 2025 Xianchao Xiu, Anning Yang, Chenyi Huang, Xinrong Li, Wanquan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00726 (`arXiv:2501.00726v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2501_00726` are formalized and proved unconditionally
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). This includes:

- Matrix sparsity functionals ($\ell_0$, $\ell_{2,0}$, $\ell_{2,p}$, $\ell_{2,1}$, Frobenius identities),
  constraint sets ($\mathcal{M}$, $\mathcal{S}$, $\mathcal{R}$), PCA reconstruction identity and
  minimizer equivalence (`isMinOn_pca_reconstruction_iff_isMinOn_pcaObj`), the DSCOFS penalty
  objective $f(X, Y, Z)$, exact partial Fréchet derivatives, stopping criterion, and evaluation
  metrics (ACC, NMI, FSR, and entropy nonnegativity `labelEntropy_nonneg`) from Sections 2, 3.1,
  and 4.
- Algorithm 1 (`IsDscofsAmaSeq`), existence under $m \le d$ and $\tau_2, \tau_3 \ge 0$, completing-the-square
  and closed-form global optimality for the entrywise and row-wise hard-thresholding updates,
  tie-free threshold exactness (`entryHardThreshold_eq_of_ge_threshold_card_eq`,
  `rowHardThreshold_eq_of_ge_threshold_card_eq`), threshold tie-breaking counterexample, and
  Remark 1 update-order invariance.
- The smooth exact penalty reformulation on the Stiefel manifold (Algorithm 2 `penCfStep`, ball
  projection `projFrobBall`, thin-SVD estimates, global minimizer equivalence on $\mathcal{B}_\rho$,
  exact first-order KKT equivalence on $\mathcal{M}$ and local/global minimizer stationarity
  implications following Xiao–Liu–Yuan 2022 Theorems 3.1 and 3.2, and Section 3.3 bounds
  $\lambda_0, \lambda_1, \lambda_2$).
- Theorem 1(a)–(d), Appendix Steps 1–2, and Remark 2: sharp blockwise and full-sweep descent,
  iterated-sequence boundedness, vanishing step differences, subgradient relative-error bound,
  semialgebraicity and the nonsmooth Kurdyka–Łojasiewicz property of
  $f + \delta_{\mathcal{M} \times \mathcal{S} \times \mathcal{R}}$, accumulation-point KKT
  stationarity, finite length, full-sequence convergence to a KKT stationary point, end-to-end
  Algorithm 2 + hard-thresholding bridge (`isDscofsAmaSeq_of_exactPenalty_hardThreshold`), and
  unconditional non-degenerate intended-domain witnesses (`nonempty_intended_domain_dscofs_witness`,
  `nonempty_intended_domain_exactPenalty_witness`).
- Explicit counterexamples and verified repairs for statement discrepancies identified in
  `arXiv:2501.00726v1` (see `## Formalization Notes`).

Empirical benchmark experiments in Section 4 (synthetic and real-world datasets, K-means /
Kuhn–Munkres clustering protocols, heatmaps, accuracy/runtime figures, and Friedman/Nemenyi tests)
are empirical evaluations rather than mathematical theorems and are not part of the formalization.

## Module Map

Root import: `Papers.arxiv_2501_00726` ([`Papers/arxiv_2501_00726.lean`](Papers/arxiv_2501_00726/))

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2501_00726/Defs.lean) | Matrix norms (`l0Norm`, `l20Norm`, `l2pNorm`, `l21Norm`), Frobenius identities, constraint sets (`stiefelSet`, `entrySparseSet`, `rowSparseSet`), PCA reconstruction and minimizer equivalence, `dscofsPenaltyObj`, `frobeniusDual`, `gradX`/`gradY`/`gradZ`, Fréchet derivatives, stopping and evaluation metrics (`labelEntropy_nonneg`). |
| [`Subproblems.lean`](Papers/arxiv_2501_00726/Subproblems.lean) | Proximal subproblem objectives and centers (`proxCenterY`, `proxCenterZ`), closed-form hard-thresholding (`entryHardThreshold`, `rowHardThreshold`), tie-free exactness (`entryHardThreshold_eq_of_ge_threshold_card_eq`, `rowHardThreshold_eq_of_ge_threshold_card_eq`), Algorithm 1 (`IsDscofsAmaSeq`), existence, Remark 1 order invariance, and threshold tie-breaking counterexample. |
| [`ExactPenalty.lean`](Papers/arxiv_2501_00726/ExactPenalty.lean) | Smooth Stiefel subproblem `stiefelSubObj`, symmetric multiplier `symmMultiplier`, exact penalty `exactPenaltyObj`, approximate gradient `approxPenaltyGrad`, ball projection `projFrobBall` and Algorithm 2 step `penCfStep`, thin-SVD estimates, global minimizer equivalence, and exact first-order KKT equivalence on $\mathcal{M}$. |
| [`Descent.lean`](Papers/arxiv_2501_00726/Descent.lean) | Section 3.3 bounds (`lambda0`, `lambda1`, `lambda2`), Algorithm 2 to Algorithm 1 minimizer bridge, composite objective `dscofsCompositeObj`, and Theorem 1(a)–(c) (sharp descent, boundedness, summable squared steps, vanishing steps). |
| [`Convergence.lean`](Papers/arxiv_2501_00726/Convergence.lean) | Full product Fréchet derivative `gradTripleDual`, decoupled KKT characterization, Appendix Step 1 relative-error bound `composite_H2`, Step 2 semialgebraic KL proof `isSubdiffKLFun_dscofsCompositeObj`, Theorem 1(d) / Remark 2 convergence (`global_convergence`, `omegaLimit_kkt`), end-to-end exact-penalty/AMA bridge (`isDscofsAmaSeq_of_exactPenalty_hardThreshold`), and non-degenerate intended-domain witnesses. |
| [`Errata.lean`](Papers/arxiv_2501_00726/Errata.lean) | Compiling counterexamples on genuine matrix carriers for the statement discrepancies documented in `## Formalization Notes`. |
