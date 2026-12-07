# Neural Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe Controllers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damola Ajeyemi, Saber Jafarpour, and Emiliano Dall'Anese, *Neural Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified during the formalization of Damola Ajeyemi, Saber Jafarpour, and Emiliano Dall'Anese, *Neural Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe Controllers*, `arXiv:2504.08249v1` (`main.tex`), together with compiling Lean 4 counterexamples under standard Lean axioms satisfying all standing hypotheses of the paper and the repaired formal statements.

---

### 1. Mixed-Monotone Embedding System Equations (Section 3.1, Eq. (7), lines 243–246)

#### Source Statement (`arXiv:2504.08249v1`)

In `main.tex` (Section 3.1, lines 243–246), given inclusion functions $\tilde{\mathsf{F}} = \left[\begin{smallmatrix} \tilde{\underline{\mathsf{F}}} \\ \tilde{\overline{\mathsf{F}}} \end{smallmatrix}\right]$ for $\tilde{f}$ and $\mathsf{G} = \left[\begin{smallmatrix} \underline{\mathsf{G}} \\ \overline{\mathsf{G}} \end{smallmatrix}\right]$ for $g$, and a localized affine enclosure $C_{[\underline{x},\overline{x}]} x + \underline{d}_{[\underline{x},\overline{x}]} \le \mathcal{N}(x) \le C_{[\underline{x},\overline{x}]} x + \overline{d}_{[\underline{x},\overline{x}]}$ (Eq. (6)) on $[\underline{x}, \overline{x}]$, the embedding system in Eq. (7) is stated as:

$$\dot{\overline{x}}_i = \tilde{\underline{\mathsf{F}}}(\underline{x}, \overline{x}_{[i:\underline{x}]}) + [\overline{\mathsf{G}}(\underline{x}, \overline{x})]^+ (C_{[\underline{x},\overline{x}]} x + \underline{d}_{[\underline{x},\overline{x}]}) + [\overline{\mathsf{G}}(\underline{x}, \overline{x})]^- (C_{[\underline{x},\overline{x}]} x + \overline{d}_{[\underline{x},\overline{x}]})$$

$$\dot{\overline{x}}_i = \tilde{\overline{\mathsf{F}}}(\underline{x}_{[i:\overline{x}]}, \overline{x}) + [\overline{\mathsf{G}}(\underline{x}, \overline{x})]^- (C_{[\underline{x},\overline{x}]} x + \underline{d}_{[\underline{x},\overline{x}]}) + [\overline{\mathsf{G}}(\underline{x}, \overline{x})]^+ (C_{[\underline{x},\overline{x}]} x + \overline{d}_{[\underline{x},\overline{x}]}),$$

with the hyper-rectangular reachable-set over-approximation $\mathcal{R}_{\mathrm{nn}}(t, \mathcal{X}_0) \subseteq [\underline{x}(t), \overline{x}(t)]$ stated immediately below in Eq. (8) (lines 253–255).

#### Note

1. **Typographical omissions**: The left-hand side of the first differential equation is printed as $\dot{\overline{x}}_i$ rather than $\dot{\underline{x}}_i$, and both right-hand sides omit the $i$-th component subscript.
2. **Missing lower matrix bound $\underline{\mathsf{G}}$, un-evaluated state $x$, and incomplete interval product**: Even when the first left-hand side is read as $\dot{\underline{x}}_i$ and evaluated componentwise, the control-input terms use only the upper matrix bound $\overline{\mathsf{G}}(\underline{x}, \overline{x})$ rather than both $\underline{\mathsf{G}}(\underline{x}, \overline{x})$ and $\overline{\mathsf{G}}(\underline{x}, \overline{x})$, leave the state variable $x \in [\underline{x}, \overline{x}]$ un-evaluated inside $C_{[\underline{x},\overline{x}]} x + \underline{d}_{[\underline{x},\overline{x}]}$ and $C_{[\underline{x},\overline{x}]} x + \overline{d}_{[\underline{x},\overline{x}]}$, and split only $\overline{\mathsf{G}}$ into $[\cdot]^+, [\cdot]^-$ rather than forming the four-corner interval matrix-vector product of $[\underline{\mathsf{G}}(\underline{x}, \overline{x}), \overline{\mathsf{G}}(\underline{x}, \overline{x})]$ with the affine interval enclosure $[\underline{u}(\underline{x}, \overline{x}), \overline{u}(\underline{x}, \overline{x})]$, where
   $$\underline{u}(\underline{x}, \overline{x}) = [C_{[\underline{x},\overline{x}]}]^+ \underline{x} + [C_{[\underline{x},\overline{x}]}]^- \overline{x} + \underline{d}_{[\underline{x},\overline{x}]}, \qquad \overline{u}(\underline{x}, \overline{x}) = [C_{[\underline{x},\overline{x}]}]^+ \overline{x} + [C_{[\underline{x},\overline{x}]}]^- \underline{x} + \overline{d}_{[\underline{x},\overline{x}]}.$$
   When $g(x)$ varies across $[\underline{x}, \overline{x}]$ and takes negative entries, replacing $g(x)$ by $\overline{\mathsf{G}}(\underline{x}, \overline{x})$ fails to enclose $g(x)\mathcal{N}(x)$ from below and above, so $[\underline{x}(t), \overline{x}(t)]$ fails to contain $\mathcal{R}_{\mathrm{nn}}(t, \mathcal{X}_0)$.

#### Lean Counterexample (`Papers/arxiv_2504_08249/EmbeddingCounterexample.lean`)

Consider the 1D control-affine system ($n = m = N = 1, L = 0$) with $f(x) = -\frac{5}{2}x$, $g(x) = -(1 + x^2)$, nominal controller $\kappa(x) = 0$ (`embCounterexSys`, `embCounterexKappa`, so $\tilde{f}(x) = -\frac{5}{2}x$ renders $0$ globally exponentially and asymptotically stable), and CBF $h_1(x) = x + 1$ with $\alpha_1(s) = s$ (`embCounterexH`, `embCounterexAlpha`), together with the 0-hidden-layer FNN $\mathcal{N}(x) = -1$ (`counterexNN`, exact affine enclosure $C = 0$, $\underline{d} = \overline{d} = -1$ in `counterexAffine`) starting from $\mathcal{X}_0 = [1, 2]$. All standing assumptions hold (`embCounterexSys_isC1`, `embCounterex_isNominalStabilizing`, `embCounterex_isCBF`, `embCounterex_assumption1`, `embCounterex_assumption2`), and the exact safety filter $v(x) = \min\!\left(0, \frac{1 - \frac{3}{2}x}{1 + x^2}\right)$ is globally continuous (`embCounterex_cbfFilter_eq`, `embCounterex_cbfFilter_continuous`). Using the global inclusion map $\tilde{\underline{\mathsf{F}}}(u, v) = -\frac{5}{2}v$, $\tilde{\overline{\mathsf{F}}}(u, v) = -\frac{5}{2}u$ (`counterexFInc`) and exact matrix inclusion $\underline{\mathsf{G}}(u, v) = -(1 + v^2)$, $\overline{\mathsf{G}}(u, v) = -(1 + u^2)$ (`counterexGInc`) on $[Y_{\mathrm{lo}}, Y_{\mathrm{hi}}] = [0, 3]$:

- On $[0, 3]$, $\overline{\mathsf{G}}(u, v) = -(1 + u^2) < 0$, so $[\overline{\mathsf{G}}(u, v)]^+ = 0$ and $[\overline{\mathsf{G}}(u, v)]^- = -(1 + u^2)$. The source formula (`paperEq7RhsLo`, `paperEq7RhsHi`) reduces to $\dot{\underline{x}} = -\frac{5}{2}\underline{x} + 1 + \underline{x}^2$, $\dot{\overline{x}} = -\frac{5}{2}\overline{x} + 1 + \underline{x}^2$, whose exact solution from $(\underline{x}(0), \overline{x}(0)) = (1, 2)$ stays in $[0, 3]$ for all $t \ge 0$ (`counterex_mem_Y`) with $\underline{x}(t) = \frac{2 + e^{3t/2}}{1 + 2 e^{3t/2}}$ and $\overline{x}(t) = \underline{x}(t) + e^{-5t/2}$ (`embCounterexX_hasDerivAt`).
- Meanwhile, the closed-loop FNN dynamics $\dot{x}_{\mathrm{nn}} = -\frac{5}{2} x_{\mathrm{nn}} + 1 + x_{\mathrm{nn}}^2$ starting from $x_0 = 2 \in [1, 2]$ have exact equilibrium trajectory $x_{\mathrm{nn}}(t) \equiv 2$ staying in $[0, 3]$ (`counterexFlow_hasDerivAt`, `counterex_mem_Y`).
- At $t = 1$, $\overline{x}(1) = \frac{2 + e^{3/2}}{1 + 2 e^{3/2}} + e^{-5/2} < 2 = x_{\mathrm{nn}}(1)$, so $x_{\mathrm{nn}}(1) \in \mathcal{R}_{\mathrm{nn}}(1, [1, 2])$ violates $x_{\mathrm{nn}}(1) \in [\underline{x}(1), \overline{x}(1)]$ (`counterexFlow_not_mem_paperEq7_Icc`, `nnReachSet_not_subset_paperEq7_Icc`).

#### Amended Statement (`Papers/arxiv_2504_08249/MixedMonotoneEmbedding.lean`)

Using the four-corner interval matrix-vector product `intervalMatVecLo` / `intervalMatVecHi` applied to $[\underline{\mathsf{G}}(\underline{x}, \overline{x}), \overline{\mathsf{G}}(\underline{x}, \overline{x})]$ and the interval box $[\underline{u}(\underline{x}, \overline{x}), \overline{u}(\underline{x}, \overline{x})]$ (`AffineEnclosure.toInclusionMap`), the repaired embedding vector fields `repairedEmbeddingLo` and `repairedEmbeddingHi` satisfy the mixed-monotone face-enclosure property (`repairedEmbedding_isMixedMonotone`) and guarantee $\mathcal{R}_{\mathrm{nn}}(t, [\underline{x}_0, \overline{x}_0]) \subseteq [\underline{x}(t), \overline{x}(t)]$ (`nnReachSet_subset_repairedEmbedding`). When $g(x) \equiv G_0$ is state-independent, the tighter decomposition `constMatrixEmbeddingLo` / `constMatrixEmbeddingHi` splitting $[G_0 C_{[\underline{x},\overline{x}]}]^\pm$ and $[G_0]^\pm$ likewise guarantees the reachable-set enclosure (`constMatrixEmbedding_isMixedMonotone`, `nnReachSet_subset_constMatrixEmbedding`).

---

### 2. Closeness of Solutions and Minkowski-Sum Reachable-Set Bound (Section 3.2, Theorem 1 Eqs. (9)–(10) and Theorem 2 Eq. (11), lines 269–323)

#### Source Statement (`arXiv:2504.08249v1`)

In `main.tex` (Section 3.2, lines 269–323), given a curve $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] \supseteq \mathcal{R}_{\mathrm{nn}}(t, \mathcal{X}_0)$ and a compact set $\mathcal{C} \subseteq \mathbb{R}^n$ containing the trajectories $x(t)$ (of the filtered system) and $x_{\mathrm{nn}}(t)$ (of the FNN-controlled system) with $x(0) = x_{\mathrm{nn}}(0)$, Theorem 1 states in Eq. (9) that for all $t \ge 0$,

$$\|x(t) - x_{\mathrm{nn}}(t)\| \le \ell M_{\mathcal{C}} \exp\left(\int_0^t c(\tau)\,d\tau\right) \int_0^t \exp\left(-\int_0^\tau c(s)\,ds\right) d\tau$$

where $\ell = \sup_{x \in \mathcal{C}} \|g(x)\|_i$ and $t \mapsto c(t)$ satisfies Eq. (10):

$$\mathrm{osLip}\left(\tilde{f}(x) + C_{[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)]} x\right) \le c(t), \qquad \text{for every } x \in \mathcal{C},\; t \ge 0.$$

Theorem 2 (Eq. (11)) then concludes that $\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0) \subseteq [\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] \oplus \mathcal{B}_{\|\cdot\|}(r_t, 0)$ with radius $r_t$ equal to the right-hand side of Eq. (9).

#### Note

In the proof of Theorem 1 (lines 284–292), the comparison estimate for $\dot{z} = \tilde{f}(z) + g(z)\mathcal{N}(z) + g(z) u$ is applied using the one-sided Lipschitz constant of $\tilde{f}(x) + C_{[\underline{x}_{\mathrm{nn}}(t),\overline{x}_{\mathrm{nn}}(t)]} x$ instead of the closed-loop vector field $\tilde{f}(x) + g(x)\mathcal{N}(x)$ across $\mathcal{C}$. Three distinct discrepancies arise:

1. **Omission of $g(x)$**: The affine control term enters the dynamics as $g(x) C_{[\underline{x}_{\mathrm{nn}}(t),\overline{x}_{\mathrm{nn}}(t)]} x$, not $C_{[\underline{x}_{\mathrm{nn}}(t),\overline{x}_{\mathrm{nn}}(t)]} x$.
2. **State dependence of the CROWN residual**: Writing $\mathcal{N}(x) = C_{[\dots]} x + d(t, x)$ with $d(t, x) \in [\underline{d}_{[\dots]}, \overline{d}_{[\dots]}]$, the residual $d(t, x)$ depends on $x$ rather than $t$ alone (treated as $d(t)$ in lines 287–291), so $d(t, x) - d(t, y)$ does not cancel in the incremental difference.
3. **Domain mismatch between $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)]$ and $\mathcal{C}$**: The localized CROWN enclosure holds only for $z \in [\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)]$, whereas the filtered trajectory $x(t)$ ranges over the ambient compact set $\mathcal{C}$. Even when $g(x) \equiv 1$ and $\mathcal{N}(z) = C_t z + d_t$ is exact affine on $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)]$, the slope of $\mathcal{N}$ outside $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)]$ on $\mathcal{C}$ can cause $x(t)$ and $x_{\mathrm{nn}}(t)$ to diverge faster than permitted by $c(t)$.

#### Lean Counterexample (`Papers/arxiv_2504_08249/ClosenessCounterexample.lean`)

Consider the 1D system ($n = m = N = L = 1$) with $f(x) = -2x$, $g(x) = 1$ (`counterexSys`), nominal controller $\kappa(x) = 0$ (`counterexKappa`, so $\tilde{f}(x) = -2x$ renders $0$ globally exponentially stable), CBF $h_1(x) = x + 1$ with $\alpha_1(s) = s$ (`counterexH`, `counterexAlpha`), and convex performance constraint $\ell_1(\theta, x) = 1 - \theta \le 0$ (`counterexEll`). Let $\mathcal{N}(x)$ be the 1-hidden-layer, 3-neuron ReLU FNN (`counterexReLUNN`, satisfying `HasSlopeBoundedActivations` in `counterexReLUNN_hasSlopeBoundedActivations`) defined by
$$\mathcal{N}(x) = -10\,\mathrm{ReLU}(x + 1) + 20\,\mathrm{ReLU}\!\left(x - \tfrac{1}{10}\right) - 10\,\mathrm{ReLU}\!\left(x - \tfrac{2}{10}\right) + 11,$$
so that $\mathcal{N}(x) = -10x + 1$ on $[-1, \frac{1}{10}]$, $\mathcal{N}(x) = 10x - 1$ on $[\frac{1}{10}, \frac{2}{10}]$, and $\mathcal{N}(x) = 1$ for $x \ge \frac{2}{10}$. All standing assumptions of the paper—including Assumptions 1, 2, and 3—hold (`counterexSys_isC1`, `counterex_isNominalStabilizing`, `counterex_isCBF`, `counterex_assumption1`, `counterex_assumption2`, `counterex_assumption3`), with exact continuous safety filter $v(x) = \max(1, x - 1)$ (`counterex_cbfFilter_eq`, `counterex_cbfFilter_continuous`), which equals $1$ for all $x \le 2$ (`counterex_cbfFilter_eq_one`). Starting from $\mathcal{X}_0 = \{0\} = [0, 0]$:

- The filtered trajectory is $x(t) = \frac{1}{2}(1 - e^{-2t}) \in [0, \frac{1}{2}]$ for all $t \ge 0$ (`counterexX_hasDerivAt`).
- The FNN-controlled trajectory is $x_{\mathrm{nn}}(t) = \frac{1}{12}(1 - e^{-12 t}) \in [0, \frac{1}{10}]$ for all $t \ge 0$ (`counterexXNN_hasDerivAt`).
- On the compact set $\mathcal{C} = [0, \frac{1}{2}]$ containing both trajectories for all $t \ge 0$, $\ell = \sup_{x \in \mathcal{C}} |g(x)| = 1$ (`counterex_inputMatrixNormSup_eq_one`) and $|\mathcal{N}(z) - v(z)| \le 1$ for all $z \in \mathcal{C}$, so $M_{\mathcal{C}} = 1$ (`counterexReLUNN_sub_cbfFilter_norm_le_one`).
- On $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] = [0, \frac{1}{10}]$ (or $[x_{\mathrm{nn}}(t), x_{\mathrm{nn}}(t)]$), $\mathcal{N}(z) = -10z + 1$ is exact affine with slope $C = -10$. Even with $g(x) \equiv 1$, $\tilde{f}(z) + C z = -12z$ has $\mathrm{osLip}(-12\,\mathrm{id}) = -12 \le c(t) := -12$ (`counterex_source_osLip_le`).
- At $t = 1$, the source radius in Eq. (9) is $r_1 = \frac{1 - e^{-12}}{12} < \frac{1}{12}$, whereas
  $$|x(1) - x_{\mathrm{nn}}(1)| = \frac{1}{2}(1 - e^{-2}) - \frac{1}{12}(1 - e^{-12}) > \frac{7}{24} > \frac{1}{12} > r_1$$
  (`counterex_not_closeness_bound`), and $x(1) \in \mathcal{R}_{\mathrm{fs}}(1, \{0\})$ lies outside both $[x_{\mathrm{nn}}(1), x_{\mathrm{nn}}(1)] \oplus \mathcal{B}(r_1, 0)$ (`counterex_not_minkowskiSum_point`) and $[0, \frac{1}{10}] \oplus \mathcal{B}(r_1, 0)$ (`counterex_not_minkowskiSum_box`).

#### Amended Statements (`TrajectoryCloseness.lean`, `ReachableSetEnclosure.lean`)

1. **Closed-loop one-sided Lipschitz form (`closeness_of_solutions_osLip`, `closeness_of_solutions_nonneg`)**: Replacing Eq. (10) by the one-sided Lipschitz bound $\mathrm{osLip}_{\mathcal{C}}(\tilde{f} + g\mathcal{N}) \le c(t)$ of the closed-loop FNN vector field on $\mathcal{C}$ (with respect to the state norm $\|\cdot\|$) yields the closeness bound in Eq. (9) with $\ell = \sup_{z \in \mathcal{C}} \|g(z)\|_i$ (`inputMatrixNormSup`) and the Minkowski-sum reachable-set enclosure $\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0) \subseteq [\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] \oplus \mathcal{B}_{\|\cdot\|}(r_t, 0)$ (`filteredReachSet_subset_minkowskiSum_normBall`, `filteredReachSet_subset_minkowskiSum_nonneg`, `filteredReachSet_subset_Icc_linf`, `filteredReachSet_subset_Icc_linf_nonneg`).
2. **CROWN affine-plus-residual form (`closeness_of_solutions_crown`)**: When $\mathcal{N}(z)$ is approximated across the ambient compact set $\mathcal{C}$ by $C_t z + d_t^0$ with $\|\mathcal{N}(z) - (C_t z + d_t^0)\|_{\mathcal{U}} \le \delta(t)$ for all $z \in \mathcal{C}$ and $\mathrm{osLip}_{\mathcal{C}}(z \mapsto \tilde{f}(z) + g(z)(C_t z + d_t^0)) \le c(t)$, the closeness bound holds with $\ell M_{\mathcal{C}}$ replaced by $\ell(M_{\mathcal{C}} + 2\delta(\tau))$ inside the integral.

---

### 3. Parametric Safety-Filter Sensitivity Regularity (Section 2.2, Assumption 2, lines 179–186)

#### Source Statement (`arXiv:2504.08249v1`)

In `main.tex` (Section 2.2, lines 179–186), Assumption 2 states that for every fixed $x \in \mathbb{R}^n$, each operational/performance constraint $\ell_i(\theta, x)$ is convex and continuously differentiable in $\theta$, the safety-filter problem (3) is feasible, and both the Mangasarian–Fromovitz constraint qualification (MFCQ) and the constant-rank constraint qualification (CRCQ) hold. The paper then states that Assumption 2 ensures $x \mapsto v(x)$ is locally Lipschitz (citing Liu 1995, Theorem 3.6), which in turn ensures existence and uniqueness of solutions to Eq. (2).

#### Note

Assumption 2 as stated constrains each slice $\theta \mapsto \ell_i(\theta, x)$ pointwise at fixed $x \in \mathbb{R}^n$, without stating continuity or Lipschitz regularity of $\ell_i(\theta, x)$ or $\nabla_\theta \ell_i(\theta, x)$ with respect to the state parameter $x$. In parametric convex programming (Liu 1995, Theorem 3.6), local Lipschitz continuity of the optimal solution map $x \mapsto v(x)$ requires joint $(\theta, x)$ local Lipschitz regularity of the constraint functions and their $\theta$-gradients (for instance, joint $C^2$ regularity of $(\theta, x) \mapsto \ell_i(\theta, x)$), together with locally Lipschitz $f, g, \kappa, h_i, \nabla h_i, \alpha_i$. Without $x$-regularity of $\ell_i$, the optimal control $v(x)$ need not even be continuous in $x$.

#### Formalized Statements (`ParametricConvexSensitivity.lean`, `FilterConvexBridge.lean`, `FilterSensitivity.lean`, `FilterConvexWitness.lean`)

We retain the faithful pointwise predicate `SatisfiesAssumption2` and establish local Lipschitz continuity of `cbfFilter` and `filteredField`—as well as local ODE existence and uniqueness for Eq. (2)—for general convex $C^{1,1}$ constraints without assuming linearity/affinity in $\theta$:

- `ParametricConvexSensitivity.lean` proves `exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`, extending Janin–Liu local Lipschitz stability to finite families of convex $C^{1,1}$ inequality constraints under MFCQ and CRCQ.
- `FilterConvexBridge.lean` (`cbfFilter_locallyLipschitzOn_of_convex`) and `FilterSensitivity.lean` (`locallyLipschitzOn_cbfFilter_on`, `locallyLipschitzOn_cbfFilter`, `locallyLipschitzOn_filteredField`, `exists_local_filteredODESol`, `eqOn_filteredODESol`) prove local Lipschitzness and ODE well-posedness under Assumption 2 and joint $(\theta, x)$ local Lipschitzness of $\ell_j$ and $\nabla_\theta \ell_j$, with smooth $C^2$ corollaries (`locallyLipschitzOn_cbfFilter_of_contDiff2`, `locallyLipschitzOn_filteredField_of_contDiff2`, `locallyLipschitz_filteredField_of_contDiff2`, `exists_local_filteredODESol_of_contDiff2`, `eqOn_filteredODESol_of_contDiff2`) and $\theta$-affine QP specializations (`*_of_affine*`, `*_of_contDiff`).
- `FilterConvexWitness.lean` (`exists_planar_nonlinear_convex_locallyLipschitz_cbfFilter_witness`) exhibits a non-degenerate planar ($n = m = 2, N = L = 1$) system with a strictly non-affine $C^2$ convex constraint $\ell_1(\theta, x) \le 0$ satisfying all hypotheses and conclusions.

## Source & Attribution

- **Title**: *Neural Network-assisted Interval Reachability for Systems with Control Barrier Function-Based Safe Controllers*
- **Author(s)**: Damola Ajeyemi, Saber Jafarpour, Emiliano Dall'Anese
- **Copyright**: Copyright © 2025 Damola Ajeyemi, Saber Jafarpour, Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08249 (`arXiv:2504.08249v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations in this directory are formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms, inside `namespace Papers.arxiv_2504_08249`.

### Formalized Mathematical Content

1. **Mathematical Preliminaries (`Preliminaries.lean`)**:
   - Minkowski sums (`minkowskiSum`), induced matrix norms (`inducedMatrixNorm`), norm balls (`normBall`), and $P$-weighted $\ell_2$ norms (`weightedL2Norm`, with subadditivity and positive-definiteness bridges to `Matrix.weightedNorm` and `Matrix.WeightedEuclidean`).
   - Class $\mathcal{K}$ functions on $[0, a)$ (`IsClassKIco`) and $[0, \infty)$ (`ODE.IsClassK`), and extended class $\mathcal{K}$ and $\mathcal{K}_\infty$ comparison functions (`IsExtendedClassK`, `IsExtendedClassKInf`).
   - Minimal one-sided Lipschitz constants $\mathrm{osLip}_C(F)$ (`osLipOn`) via directional upper tangent slopes (`NormedSpace.normTangentPos`), together with Lipschitz-perturbation, Jacobian logarithmic-norm, and inner-product characterizations.
   - Vector concatenation (`vecConcat`), coordinate substitution $z_{[i:w]}$ (`coordReplace`), entrywise matrix sign parts $[A]^+, [A]^-$ (`posPartMatrix`, `negPartMatrix`), and the $\ell_\infty$ box-ball Minkowski sum identity $[a, b] \oplus \mathcal{B}_\infty(r, 0) = [a - r, b + r]$ (`Icc_minkowskiSum_closedBall_zero_eq`).

2. **Control-Affine Systems, CBF Safety Filters, and Parametric Sensitivity (`ControlBarrierFilter.lean`, `FilterRegularity.lean`, `ParametricConvexSensitivity.lean`, `FilterConvexBridge.lean`, `FilterSensitivity.lean`, `FilterConvexWitness.lean`)**:
   - Control-affine systems $\dot{x} = f(x) + g(x) u$ (`ControlAffineSystem`, Eq. (1)), $C^1$ regularity (`ControlAffineSystem.IsC1`), nominal closed-loop dynamics $\tilde{f}(x) = f(x) + g(x)\kappa(x)$, and global asymptotic stability of the origin (`IsNominalStabilizing`).
   - Control Barrier Functions (`IsControlBarrierFunction`, Definition 1), composite safe sets $\mathcal{S} = \bigcap_{i=1}^N \mathcal{S}_i$ (`cbfSafeSet`), and existence and uniqueness of the minimum-norm safety-filter minimizer $v(x)$ (`cbfFeasibleSet`, `existsUnique_cbfFilter_minimizer`, `cbfFilter`, `filteredField`, Eqs. (2)–(3)).
   - Boundary regularity and constraint qualifications (`SatisfiesAssumption1`, `SatisfiesMFCQAt`, `SatisfiesCRCQAt`, `SatisfiesAssumption2`), Nagumo-style forward invariance of $\mathcal{S}$ (`isForwardInvariant_cbfSafeSet`), undesirable equilibria (`IsUndesirableEquilibrium`), and reachable sets $\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0)$ (`filteredReachSet`).
   - Local Lipschitz continuity of `cbfFilter` and `filteredField` under Assumption 2 (MFCQ and CRCQ) for general convex $C^{1,1}$ constraints (`exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`, `cbfFilter_locallyLipschitzOn_of_convex`, `locallyLipschitzOn_cbfFilter`, `locallyLipschitzOn_filteredField`, `locallyLipschitzOn_cbfFilter_of_contDiff2`, `locallyLipschitzOn_filteredField_of_contDiff2`) and $\theta$-affine QP constraints (`locallyLipschitzOn_cbfFilter_of_affine`, `locallyLipschitzOn_filteredField_of_affine`), local ODE existence and uniqueness for Eq. (2) (`exists_local_filteredODESol`, `eqOn_filteredODESol`, `exists_local_filteredODESol_of_contDiff2`, `eqOn_filteredODESol_of_contDiff2`), and a non-affine convex planar witness (`exists_planar_nonlinear_convex_locallyLipschitz_cbfFilter_witness`).

3. **Feedforward Neural Networks and Mixed-Monotone Interval Reachability (`NeuralNetworkInclusion.lean`, `MixedMonotoneEmbedding.lean`, `EmbeddingCounterexample.lean`)**:
   - $H$-layer feedforward neural networks $\mathcal{N}(x)$ (`FeedforwardNN`, `FeedforwardNN.eval`, Eq. (4)) with diagonal activations whose secant slopes lie in $[0, 1]$ (`IsSlopeBoundedActivation`, verified for ReLU, leaky ReLU, and logistic sigmoid), global Lipschitz continuity (`FeedforwardNN.exists_lipschitzWith`), FNN-controlled closed-loop dynamics $\dot{x}_{\mathrm{nn}} = \tilde{f}(x_{\mathrm{nn}}) + g(x_{\mathrm{nn}})\mathcal{N}(x_{\mathrm{nn}})$ (`nnControlledField`, Eq. (5)), and localized interval and CROWN affine enclosures (`InclusionMap`, `MatrixInclusionMap`, `AffineEnclosure`, Eq. (6)).
   - General mixed-monotone face-enclosure comparison theory (`IsMixedMonotoneEmbeddingOn`, `mixedMonotone_order_preserving`, `mixedMonotone_trajectory_enclosure`), four-corner interval matrix-vector products (`intervalMatVecLo`/`Hi`), repaired embedding systems (`repairedEmbeddingLo`/`Hi`, `nnReachSet_subset_repairedEmbedding`, and `constMatrixEmbeddingLo`/`Hi`, `nnReachSet_subset_constMatrixEmbedding`, Eqs. (7)–(8)), and a 1D counterexample satisfying Assumptions 1 and 2 that refutes the upper-matrix-only formula in Eq. (7) (`counterexFlow_not_mem_paperEq7_Icc`, `nnReachSet_not_subset_paperEq7_Icc`).

4. **Trajectory Closeness and Minkowski-Sum Reachable-Set Enclosures (`TrajectoryCloseness.lean`, `ReachableSetEnclosure.lean`, `ClosenessCounterexample.lean`)**:
   - Uniform FNN approximation error on compact sets (`SatisfiesAssumption3`, Assumption 3), induced input-matrix norm supremum $\ell = \sup_{z \in \mathcal{C}} \|g(z)\|_i$ (`inputMatrixNormSup`), and normed one-sided Lipschitz constants (`normedOsLipOn`).
   - Repaired trajectory closeness theorems (Theorem 1, Eqs. (9)–(10)) on both $[0, T]$ (`closeness_of_solutions_osLip`, `closeness_of_solutions_crown`) and $[0, \infty)$ (`closeness_of_solutions_nonneg`, `closeness_of_solutions_nonneg_of_assumption3`).
   - Repaired Minkowski-sum reachable-set over-approximations $\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0) \subseteq [\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] \oplus \mathcal{B}_{\|\cdot\|}(r_t, 0)$ (Theorem 2, Eq. (11)) on $[0, T]$ and $[0, \infty)$ (`filteredReachSet_subset_minkowskiSum_normBall`, `filteredReachSet_subset_minkowskiSum_nonneg`), $\ell_\infty$ hyper-rectangular specializations (`filteredReachSet_subset_Icc_linf`, `filteredReachSet_subset_Icc_linf_nonneg`), end-to-end repaired embedding enclosures, and a scalar ReLU FNN counterexample satisfying Assumptions 1–3 that refutes Eqs. (9)–(11) as printed (`counterex_not_closeness_bound`, `counterex_not_minkowskiSum_point`, `counterex_not_minkowskiSum_box`).

5. **Section 4 Analytical Benchmark Systems (`SingleIntegratorScenario.lean`, `SingleIntegratorStability.lean`, `DoubleIntegratorScenario.lean`)**:
   - **Scenario 1**: Planar single integrator $\dot{x} = u$ with $\kappa(x) = (-x_1, -5x_2)$, circular obstacle $h_1(x) = (x_1 - 2)^2 + x_2^2 - 1$, and scaled barrier $h_2(x) = (\|x - [5, 1]^\top\|_2^2 + 1) h_1(x)$: nominal stabilization (`scen1_isNominalStabilizing`), closed-form safety filter (`scen1_cbfFilter_eq_closedForm`), exact undesirable equilibria $\{(3, 0), (\frac{5}{2}, \pm \frac{\sqrt{3}}{2})\}$ for both $h_1$ and $h_2$ (`scen1_undesirableEquilibrium_iff`, `scen1H2_undesirableEquilibrium_iff`), closed-loop Jacobian $J_{h_1, \alpha}$ at $(3, 0)$ with eigenvalues $(-1, -2)$ (`scen1_fderiv_eqRight`) and nonlinear local exponential and asymptotic stability (`scen1EqRight_isExpStableOn`, `scen1EqRight_isAsympStableOn`), and closed-loop Jacobians at $(\frac{5}{2}, \pm \frac{\sqrt{3}}{2})$ with eigenvalues $(3, -1)$ and determinant $-3 < 0$ certifying hyperbolic saddle points (`scen1EqUpper_saddle`, `scen1EqLower_saddle`).
   - **Scenario 2**: Planar double integrator $\dot{x}_1 = x_2$, $\dot{x}_2 = u$ with $\kappa(x) = -x_1 - 2x_2$, circular obstacle $h_1(x) = (x_1 - 2)^2 + x_2^2 - 1$, and half-plane barrier $h_2(x) = x_2 + 2$: quadratic Lyapunov stabilization via $V(x) = 3x_1^2 + 2x_1x_2 + x_2^2$ (`scen2_isNominalStabilizing`), CBF and Assumption 1 verification (`scen2H0_isCBF`, `scen2H1_isCBF`, `scen2_assumption1`), exact two-barrier QP feasibility (`scen2_feasibleSet_iff`, `scen2_feasibleSet_nonempty_iff`), and joint feasibility, MFCQ, CRCQ, and forward invariance (`scen2_feasible_on_upper_safe`, `scen2_isForwardInvariantOn`).

## Formalization Notes & Numerical Simulation Note

- **Statement discrepancies**: Mathematical statement discrepancies and clarified regularity hypotheses in `main.tex` (`arXiv:2504.08249v1`)—in Section 2.2 Assumption 2, Eq. (7), Theorem 1 Eqs. (9)–(10), and Theorem 2 Eq. (11)—are documented in `## Formalization Notes` together with compiling Lean counterexamples under all standing assumptions and amended/generalized theorems.
- **Numerical simulations**: Offline PyTorch FNN training on grid samples, numerical CROWN weight computation via `auto_LiRPA`, and discrete-time Euler trajectory plots (`Figures 1–3` in Section 4) are empirical numerical illustrations rather than mathematical theorems; all analytical dynamical systems, barrier certificates, equilibria, closed-loop Jacobians, and stability claims in Section 4 are formalized above.

## Module & Source Correspondence

| Source Reference (`arXiv:2504.08249v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Minkowski sum, induced norms, balls, weighted $\ell_2$, class $\mathcal{K}/\mathcal{K}_\infty$, $\mathrm{osLip}_C$, concatenation, $z_{[i:w]}$, $[A]^\pm$, $\ell_\infty$ sum) | `Preliminaries.lean` | `minkowskiSum`, `inducedMatrixNorm`, `normBall`, `weightedL2Norm`, `IsClassKIco`, `IsExtendedClassK`, `IsExtendedClassKInf`, `osLipOn`, `vecConcat`, `coordReplace`, `posPartMatrix`, `negPartMatrix`, `Icc_minkowskiSum_closedBall_zero_eq` |
| Section 2.2, Eq. (1) (Control-affine system & nominal stabilization) | `ControlBarrierFilter.lean` | `ControlAffineSystem`, `ControlAffineSystem.IsC1`, `ControlAffineSystem.field`, `ControlAffineSystem.nominalField`, `IsNominalStabilizing` |
| Section 2.2, Definition 1 & Eqs. (2)–(3) (CBFs, safe set, safety filter QP) | `ControlBarrierFilter.lean` | `IsControlBarrierFunction`, `cbfSafeSet`, `cbfFeasibleSet`, `existsUnique_cbfFilter_minimizer`, `cbfFilter`, `filteredField` |
| Section 2.2, Assumptions 1–2 (Forward invariance, undesirable equilibria, $\mathcal{R}_{\mathrm{fs}}$) | `FilterRegularity.lean` | `SatisfiesAssumption1`, `SatisfiesMFCQAt`, `SatisfiesCRCQAt`, `SatisfiesAssumption2`, `isForwardInvariant_cbfSafeSet`, `IsUndesirableEquilibrium`, `filteredReachSet` |
| Section 2.2 (Janin–Liu parametric convex $C^{1,1}$ projection stability under MFCQ & CRCQ) | `ParametricConvexSensitivity.lean` | `exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank` |
| Section 2.2 (Bridge from convex projection stability to `cbfFilter`) | `FilterConvexBridge.lean` | `cbfFilter_locallyLipschitzOn_of_convex` |
| Section 2.2 (Parametric convex/$C^{1,1}$ & affine QP Lipschitz regularity and local ODE existence/uniqueness for Eq. (2)) | `FilterSensitivity.lean` | `locallyLipschitzOn_cbfFilter`, `locallyLipschitzOn_filteredField`, `locallyLipschitzOn_cbfFilter_of_contDiff2`, `locallyLipschitz_filteredField_of_contDiff2`, `exists_local_filteredODESol`, `eqOn_filteredODESol`, `IsAffineInTheta`, `locallyLipschitzOn_cbfFilter_of_affine`, `exists_local_filteredODESol_of_affine` |
| Section 2.2 (Non-affine convex $C^2$ safety-filter benchmark witness) | `FilterConvexWitness.lean` | `exists_planar_nonlinear_convex_locallyLipschitz_cbfFilter_witness` |
| Section 3.1, Eqs. (4)–(6) (FNN controllers, slope-bounded activations, affine enclosures) | `NeuralNetworkInclusion.lean` | `FeedforwardNN`, `IsSlopeBoundedActivation`, `relu_isSlopeBoundedActivation`, `leakyRelu_isSlopeBoundedActivation`, `sigmoid_isSlopeBoundedActivation`, `nnControlledField`, `nnReachSet`, `InclusionMap`, `MatrixInclusionMap`, `AffineEnclosure` |
| Section 3.1, Eqs. (7)–(8) (Mixed-monotone comparison & repaired embeddings) | `MixedMonotoneEmbedding.lean` | `IsMixedMonotoneEmbeddingOn`, `mixedMonotone_trajectory_enclosure`, `intervalMatVecLo`/`Hi`, `repairedEmbeddingLo`/`Hi`, `nnReachSet_subset_repairedEmbedding`, `constMatrixEmbeddingLo`/`Hi`, `nnReachSet_subset_constMatrixEmbedding` |
| Section 3.1, Eq. (7) (1D counterexample) | `EmbeddingCounterexample.lean` | `embCounterexSys`, `embCounterex_assumption1`, `embCounterex_assumption2`, `embCounterex_cbfFilter_eq`, `paperEq7RhsLo`/`Hi`, `counterexFlow_not_mem_paperEq7_Icc`, `nnReachSet_not_subset_paperEq7_Icc` |
| Section 3.2, Assumption 3 (Uniform FNN approximation on compact sets) | `TrajectoryCloseness.lean` | `SatisfiesAssumption3`, `SatisfiesAssumption3.exists_bound`, `satisfiesAssumption3_of_continuous` |
| Section 3.2, Amended Theorem 1, Eqs. (9)–(10) (Trajectory closeness bounds) | `TrajectoryCloseness.lean` | `inputMatrixNormSup`, `closenessGain`, `closeness_of_solutions_osLip`, `closeness_of_solutions_crown`, `closeness_of_solutions_nonneg` |
| Section 3.2, Amended Theorem 2, Eq. (11) (Minkowski-sum & $\ell_\infty$ reachability enclosures) | `ReachableSetEnclosure.lean` | `filteredReachSet_subset_minkowskiSum_normBall`, `filteredReachSet_subset_minkowskiSum_nonneg`, `filteredReachSet_subset_Icc_linf`, `filteredReachSet_subset_Icc_linf_nonneg`, `filteredReachSet_subset_minkowskiSum_repairedEmbedding` |
| Section 3.2, Eqs. (9)–(11) (1D ReLU FNN counterexample) | `ClosenessCounterexample.lean` | `counterexSys`, `counterexReLUNN`, `counterex_assumption1`, `counterex_assumption2`, `counterex_assumption3`, `counterex_not_closeness_bound`, `counterex_not_minkowskiSum_point`, `counterex_not_minkowskiSum_box` |
| Section 4 (Scenario 1: single integrator, circular & scaled CBFs, equilibria) | `SingleIntegratorScenario.lean` | `scen1Sys`, `scen1Kappa`, `scen1H1`, `scen1H2`, `scen1_cbfFilter_eq_closedForm`, `scen1_undesirableEquilibrium_iff`, `scen1H2_undesirableEquilibrium_iff`, `scen1H2_isForwardInvariantOn` |
| Section 4 (Scenario 1: closed-loop Jacobians $J_{h_1,\alpha}$, local stability & saddle equilibria) | `SingleIntegratorStability.lean` | `scen1_fderiv_eqRight`, `scen1EqRight_isExpStableOn`, `scen1EqRight_isAsympStableOn`, `scen1_fderiv_eqUpper`, `scen1_fderiv_eqLower`, `scen1EqUpper_saddle`, `scen1EqLower_saddle` |
| Section 4 (Scenario 2: double integrator with circular & half-plane barriers) | `DoubleIntegratorScenario.lean` | `scen2Sys`, `scen2Kappa`, `scen2H`, `scen2_isNominalStabilizing`, `scen2_assumption1`, `scen2_feasibleSet_iff`, `scen2_feasible_on_upper_safe`, `scen2_isForwardInvariantOn` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
