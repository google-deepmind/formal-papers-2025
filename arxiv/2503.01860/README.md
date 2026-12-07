# Nonsmooth Optimisation and Neural Networks (`arXiv:2503.01860`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the nonsmooth uniform-approximation optimization results for single-layer
neural networks from Vinesha Peiris and Nadezda Sukhorukova, *"Nonsmooth Optimisation and neural
networks"* (`arXiv:2503.01860`, 2025).

## Formalization Notes

The notes below record minor mathematical boundary conditions and formalization notes encountered while
formalizing Vinesha Peiris and Nadezda Sukhorukova, *"Nonsmooth Optimisation and neural networks"*
(`arXiv:2503.01860`, 2025). All formal counterexamples below are proved in
`Papers/arxiv_2503_01860/Errata.lean` inside `namespace Papers.arxiv_2503_01860` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Exact Interpolation Boundary ($\Delta(\mathbf{W}) = 0$) in `Theorem 5.1`

- **Source location**: `main.tex`, Section 5.2, lines 274 and 305–311
  (`Theorem 5.1`).
- **Note**: The negative maximal-deviation set is defined with a strict inequality
  $\mathbb{N}(\mathbf{W}) = \{j \in \mathcal{R}(\mathbf{W}) : \delta(\mathbf{W}, \mathbf{T}_j) < 0\}$.
  When $\Delta(\mathbf{W}) = 0$ (exact interpolation $\delta(\mathbf{W}, \mathbf{T}_j) = 0$ for all
  $j$), $\mathbf{W}$ is a global minimizer of $\Delta(\mathbf{W}) \ge 0$ and is therefore
  inf-stationary in the sense of Demyanov–Rubinov, yet $\mathbb{N}(\mathbf{W}) = \emptyset$, so the
  convex hull over $\mathbb{N}(\mathbf{W})$ is empty and cannot intersect the convex hull over
  $\mathbb{P}(\mathbf{W})$.
- **Resolution & Counterexample**: Using the symmetric signed active sets
  $\mathcal{R}(\mathbf{W}) = \{j : \delta(\mathbf{W}, \mathbf{T}_j) = \Delta(\mathbf{W})\}$ and
  $\mathcal{Q}(\mathbf{W}) = \{j : -\delta(\mathbf{W}, \mathbf{T}_j) = \Delta(\mathbf{W})\}$ (which
  both equal $\{1, \dots, N\}$ when $\Delta(\mathbf{W}) = 0$ and coincide with
  $\mathbb{P}(\mathbf{W}), \mathbb{N}(\mathbf{W})$ whenever $\Delta(\mathbf{W}) > 0$) restores the
  equivalence for all $N \ge 1$. For the strict-sign sets $\mathbb{P}(\mathbf{W}),
  \mathbb{N}(\mathbf{W})$, `thm_smooth_of_pos_maxDeviation` in `SmoothActivation.lean` assumes
  $0 < \Delta(\mathbf{W})$, while `counterexample_thm_smooth_zero_deviation` in `Errata.lean`
  exhibits the $d = 0, N = 1, \sigma = \mathrm{id}, T_0 = 0, f_0 = 0, W = 0$ exact-interpolation
  witness where $\Delta(0) = 0$ and $0$ is inf-stationary while $\mathbb{N}(0) = \emptyset$.

### 2. Scaled-Gradient Hulls and Non-Monotone Derivatives in `Theorem 5.1`

- **Source location**: `main.tex`, Section 5.2, lines 303–326
  (`Theorem 5.1`).
- **Note**: First, the literal statement of `Theorem 5.1` (lines 308–310) asks for the convex
  hulls of the scaled gradients $\{\sigma'(z_i)\mathbf{E}_i\}$ and $\{\sigma'(z_j)\mathbf{E}_j\}$
  to intersect, whereas the proof (lines 314–315) extracts
  $\sum_{i=1}^{N_2} \alpha_i = \sum_{j=N_2+1}^{N_1} \alpha_j = K > 0$ from the zeroth coordinate
  of $\mathbf{E}_j = (1, \mathbf{T}_j)^T$. In the stationarity equation, each $\mathbf{E}_j$ is
  multiplied by $\alpha_j \sigma'(\langle \mathbf{w}, \mathbf{T}_j \rangle + w_0)$, so the
  zeroth coordinate gives
  $\sum_{i \in \mathcal{R}(\mathbf{W})} \alpha_i \sigma'(z_i) = \sum_{j \in \mathcal{Q}(\mathbf{W})} \alpha_j \sigma'(z_j)$.
  Consequently, even when $\sigma$ is smooth and strictly increasing ($\sigma'(z) > 0$
  everywhere), if $\sigma'$ takes distinct values on active points, the convex hulls of the scaled
  gradients $\{\sigma'(z_i)\mathbf{E}_i : i \in \mathcal{R}(\mathbf{W})\}$ and
  $\{\sigma'(z_j)\mathbf{E}_j : j \in \mathcal{Q}(\mathbf{W})\}$ can be disjoint at an
  inf-stationary point; absorbing $\sigma'(z_j)$ into $\alpha_j$ yields the unscaled augmented
  feature hulls instead. Second, line 303 states `Theorem 5.1` *"regardless of their
  monotonicity"*, but when $\sigma'$ takes both positive and negative signs (or vanishes) on
  active points, even the unscaled augmented feature hull characterization fails.
- **Resolution & Counterexample**: Under positive derivative on active points
  ($\sigma'(z_j) > 0$), `thm_smooth` in `SmoothActivation.lean` proves the exact equivalence with
  non-disjointness of the unscaled convex hulls of $\{\mathbf{E}_i : i \in \mathcal{R}(\mathbf{W})\}$
  and $\{\mathbf{E}_j : j \in \mathcal{Q}(\mathbf{W})\}$, `thm_smooth_grad_sufficient` proves the
  unconditional sufficiency direction for the scaled-gradient hulls, and
  `thm_smooth_grad_iff_of_const_deriv` proves the scaled-gradient-hull equivalence when $\sigma'$
  takes a positive constant value on active points. Two explicit counterexamples in `Errata.lean`
  verify both failures: `counterexample_thm_smooth_strictMono_scaled_grad` constructs the strictly
  increasing polynomial $\sigma(z) = z^3 + z$ ($\sigma'(z) = 3z^2 + 1 > 0$) on $d = 1, N = 3$ at
  $\mathbf{W} = (0, 1)$ with $0 < \Delta(\mathbf{W}) = 1$, where $\mathbf{W}$ is inf-stationary
  yet the scaled-gradient hulls are disjoint; and `counterexample_thm_smooth_nonmonotone`
  constructs the non-monotone polynomial $\sigma(z) = z(z - 2)^2(\tfrac{1}{4} - z)$ on
  $d = 1, N = 3, T = (0, 1, 2), f = (-1, -\tfrac{7}{4}, 1)$ at $\mathbf{W} = (0, 1)$, where
  $0 < \Delta(\mathbf{W}) = 1$ and $\mathbf{W}$ is a local minimizer yet the scaled-gradient hulls
  are disjoint.

### 3. Positivity of the Leakage Parameter ($\alpha > 0$) in `Theorem 5.2`

- **Source location**: `main.tex`, Section 5.3, lines 380–385
  (`Theorem 5.2`).
- **Note**: For Leaky ReLU $\sigma_\alpha(x) = \max\{\alpha x, x\}$, the statement of
  `Theorem 5.2` does not explicitly restate $\alpha > 0$ (introduced in Section 4, line 204, where
  $\alpha \in [0.01, 0.03]$). At $\alpha = 0$ (standard ReLU), the subdifferential at a kink
  contains $0 \cdot \mathbf{E}_j = \mathbf{0}$, whereas away from the kink on the positive branch it
  is $\{\mathbf{E}_j\}$. Consequently, two functions $f_1 \neq f_2$ at distinct weights
  $\mathbf{W}_1 \neq \mathbf{W}_2$ can share identical signed maximal-deviation sets while one
  weight vector is inf-stationary and the other is not.
- **Resolution & Counterexample**: `thm_leakyReLU` in `LeakyReLU.lean` proves the full
  equivalence for any $\alpha > 0$ and $N > 0$ using the symmetric active sets
  $\mathcal{R}(\mathbf{W}), \mathcal{Q}(\mathbf{W})$ (including $\Delta = 0$),
  `thm_leakyReLU_of_pos_maxDeviation` proves the strict-sign $\mathbb{P}, \mathbb{N}$ variant
  under $0 < \Delta(\mathbf{W}_1), \Delta(\mathbf{W}_2)$, and `thm_leakyReLU_same_weights` proves
  it for all $\alpha \in \mathbb{R}$ when $\mathbf{W}_1 = \mathbf{W}_2$.
  `counterexample_thm_leakyReLU_distinct_weights` in `Errata.lean` verifies the $\alpha = 0$
  boundary instance on $d = 0, N = 1, T_0 = 0$ with $(f_1, W_1) = (0, 1)$ and $(f_2, W_2) = (-1, -1)$.

### 4. Exact vs. Finite-Tolerance ($\varepsilon > 0$) Stopping in `Corollary 5.1`

- **Source location**: `main.tex`, Section 5.3, lines 387–391
  (`Corollary 5.1`).
- **Note**: `Corollary 5.1` states that step-by-step bisection terminates at an
  inf-stationary point at each step, while the immediately following paragraph (line 391) and
  Section 6.2 (line 408) clarify that bisection with stopping tolerance $\varepsilon > 0$
  terminates at an $\varepsilon$-optimal point rather than an exact minimizer. An
  $\varepsilon$-optimal iterate with $\Delta(\mathbf{W}) < \varepsilon$ need not be strictly
  inf-stationary.
- **Resolution & Counterexample**: `LeakyReLU.lean` formalizes both the finite-tolerance
  convergence guarantee (`bisection_terminates_within_eps`) and the exact-minimizer inf-stationarity
  and residual transfer theorems (`cor_stepbystep_exact`, `cor_stepbystep_residual_transfer`).
  `counterexample_cor_stepbystep_eps_not_stationary` in `Errata.lean` shows that for every
  $\varepsilon > 0$, on $d = 0, N = 1, \alpha = \tfrac{1}{2}, T_0 = 0, f_0 = 0$, the point
  $W = \varepsilon / 2$ satisfies $\Delta(W) = \varepsilon / 2 < \varepsilon$ without being
  inf-stationary.

### 5. Inverse Range Domain for Bounded Activations in the Appendix Bisection LP

- **Source location**: `main.tex`, Section 4, line 205, and Appendix, lines 455–458.
- **Note**: The Appendix rewrites
  $\bar{y}^i - L_k \le \sigma(\langle \mathbf{w}, \bar{\mathbf{x}}^i \rangle + w_0) \le \bar{y}^i + L_k$
  as $\sigma^{-1}(\bar{y}^i - L_k) \le \langle \mathbf{w}, \bar{\mathbf{x}}^i \rangle + w_0 \le \sigma^{-1}(\bar{y}^i + L_k)$
  by strict monotonicity of $\sigma$. However, bounded strictly increasing activations such as
  sigmoidal functions (Section 4, line 205, taking values in $(0, 1)$) are injective onto their
  range rather than surjective onto $\mathbb{R}$, so $\sigma^{-1}(\bar{y}^i \pm L_k)$ has no real
  preimage whenever $\bar{y}^i \pm L_k \notin \mathrm{range}(\sigma)$.
- **Resolution & Counterexample**: `LeakyReLU.lean` establishes
  `bisectionFeasible_iff_inv_bounds_of_strictMono` (for any strictly increasing $\sigma$ whenever
  all shifted targets lie in $\mathrm{range}(\sigma)$), `bisectionFeasible_iff_inv_bounds` (for
  order isomorphisms $\mathbb{R} \simeqo \mathbb{R}$ such as `leakyReluOrderIso`), and the
  unconditional `bisectionFeasible_iff_linear_bounds_of_strictMono_continuous` for every continuous
  strictly increasing $\sigma : \mathbb{R} \to \mathbb{R}$ (covering bounded sigmoids at all
  levels $L \ge 0$ via range compatibility plus active inverse bounds on $\mathrm{range}(\sigma)$).
  `counterexample_bisection_bounded_sigmoid_out_of_range` in `Errata.lean` exhibits this on the
  logistic sigmoid $\sigma(x) = (1 + e^{-x})^{-1}$ with targets $(0, 1)$ and feasible level
  $L = \tfrac{1}{2}$.

## Source & Attribution

- **Title**: *Nonsmooth Optimisation and neural networks*
- **Author(s)**: Vinesha Peiris, Nadezda Sukhorukova
- **Copyright**: Copyright © 2025 Vinesha Peiris, Nadezda Sukhorukova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01860 (`arXiv:2503.01860v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are formally proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2503_01860`, building on the general Demyanov–Rubinov
quasidifferential calculus formalized in `PaperLib.Optimization.Quasidifferential.Basic` and
`PaperLib.Optimization.Quasidifferential.Minimax`:

1. **Problem Formulation, Deviation Function, and Quasiconvexity (`Papers/arxiv_2503_01860/Defs.lean`)**:
   - Multi-piece uniform approximation objective `multiPieceUniformError` (Eq. (2)) and
     single-piece (`n = 1, a = 1`) signed deviation `deviation` $\delta(\mathbf{W}, \mathbf{T}_j)$
     and maximal absolute deviation `maxDeviation` $\Delta(\mathbf{W})$ (`Definition 5.1`,
     Eq. (6)).
   - Active maximal-deviation index sets `activeMaxSet`, `posActiveStrictSet`
     ($\mathbb{P}(\mathbf{W})$), `negActiveStrictSet` ($\mathbb{N}(\mathbf{W})$), `posActiveSet`
     ($\mathcal{R}(\mathbf{W})$), and `negActiveSet` ($\mathcal{Q}(\mathbf{W})$).
   - Positive homogeneity (`leakyRelu_smul_of_nonneg`) and strict monotonicity (`strictMono_leakyRelu`)
     of Leaky ReLU $\sigma_\alpha(x) = \max\{\alpha x, x\}$ for $\alpha > 0$, and quasiconvexity
     (`quasiconvexOn_maxDeviation_of_strictMono`) of $\mathbf{W} \mapsto \Delta(\mathbf{W})$ on
     $\mathbb{R}^{d+1}$ for any strictly increasing activation function $\sigma$.

2. **Smooth Activation Functions (`Papers/arxiv_2503_01860/SmoothActivation.lean`)**:
   - Quasidifferential representation of $\Delta(\mathbf{W})$ for `ContDiff ℝ 1` activations via the
     parametric compact-maximum envelope theorem (`hasQuasidifferentialAt_maxDeviation_of_contDiff`).
   - Equivalence of Demyanov–Rubinov inf-stationarity $-\overline{\partial}\Delta(\mathbf{W}) \subseteq
     \underline{\partial}\Delta(\mathbf{W})$ with the zero-in-convex-hull condition (Eq. (8),
     Eq. (9)) and nonnegative active multiplier condition (Eq. (11)).
   - `thm_smooth` (`Theorem 5.1`): characterization of Demyanov–Rubinov
     inf-stationarity via intersection of the convex hulls of active positive-branch and
     negative-branch augmented feature vectors when $\sigma'$ is positive on active points (with
     explicit boundary hypotheses documented in `## Formalization Notes`), together with
     `thm_smooth_grad_sufficient`, `thm_smooth_grad_iff_of_const_deriv`, and local minimality
     necessity (`thm_smooth_necessary_of_localMin`).

3. **Leaky ReLU Activation and Step-by-Step Bisection (`Papers/arxiv_2503_01860/LeakyReLU.lean`)**:
   - Exact quasidifferential calculation for single-piece Leaky ReLU approximation (Eq. (15),
     Eq. (16), Eq. (17)) via the finite pointwise maximum rule
     (`hasQuasidifferentialAt_maxDeviation_leakyRelu` and
     `hasQuasidifferentialAt_maxDeviation_leakyRelu_of_pos`).
   - `thm_leakyReLU` (`Theorem 5.2`): invariance of Demyanov–Rubinov
     inf-stationarity across distinct target functions $f_1, f_2$ with identical signed maximal
     deviation sets when $\alpha > 0$ (as well as `thm_leakyReLU_of_pos_maxDeviation` for
     strict-sign active sets under $\Delta > 0$ and `thm_leakyReLU_same_weights` for arbitrary
     $\alpha \in \mathbb{R}$ when $\mathbf{W}_1 = \mathbf{W}_2$).
   - Appendix bisection algorithm (`bisectionFeasible_iff_inv_bounds_of_strictMono`,
     `bisectionFeasible_iff_linear_bounds_of_strictMono_continuous`,
     `bisectionFeasible_iff_inv_bounds`, `bisectionBracket_width`,
     `bisection_terminates_within_eps`) proving equivalence with $\sigma^{-1}$ linear bounds
     (including bounded continuous strictly increasing activations such as sigmoids), geometric
     halving $(u_0 - l_0) / 2^k$, and finite $\varepsilon$-termination, together with
     `cor_stepbystep_exact`, `cor_stepbystep_residual_transfer`,
     `cor_stepbystep_residual_transfer_of_pos`, and `cor_stepbystep_zero_residual` (`Corollary 5.1`).

4. **Counterexamples and Discrepancy Analysis (`Papers/arxiv_2503_01860/Errata.lean`)**:
   - Explicit counterexamples on `EuclideanSpace ℝ (Fin d)` for the boundary cases cataloged in
     `## Formalization Notes`.
