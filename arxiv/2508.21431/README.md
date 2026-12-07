# Formalization of `arXiv:2508.21431v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, supporting lemmas, linear-convergence
theorems, accelerated gossip analysis, and Section 4 synthetic minimax problem from
`CDC25_arXiv.tex` (lines 1–744 up to `\end{document}`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra axioms.

## Formalization Notes

All citations below refer to the compiled source `CDC25_arXiv.tex`
(lines 1–744 up to `\end{document}`) of `arXiv:2508.21431v1` (*An Optimistic Gradient Tracking
Method for Distributed Minimax Optimization*, Yan Huang, Jinming Xu, Jiming Chen, and Karl
Henrik Johansson, 2025-08-29). Every item below is accompanied by a compiling rational
counterexample on genuine canonical carriers in [`Errata.lean`](Papers/arxiv_2508_21431/Errata.lean) satisfying the
stated assumptions of `arXiv:2508.21431v1`, together with an amended statement proved under
standard Lean axioms.

---

### 1. Dual Proximal Regularization Sign in the Surrogate Objective (`Prob_surrogate`, line 180)

- **Source statement** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 177–186): Equation (3)
  defines the minimax surrogate to be minimized in $x_i$ and maximized
  in $y_i$ with the dual regularization term $+\frac{1}{2\gamma}\|y_i - y_{i,k}\|^2$.
- **Note**: Because the surrogate is maximized with respect to $y_i$, adding
  $+\frac{1}{2\gamma}\|y_i - y_{i,k}\|^2$ makes the objective strictly convex and unbounded
  above in $y_i$ whenever $\gamma < 1/L$, so no maximizer (and no saddle point) exists;
  its first-order stationarity equation in $y_i$ also carries $-\gamma$ instead of the $+\gamma$
  ascent sign used in Algorithm 1 (line 222).
- **Counterexample** (`Papers.arxiv_2508_21431.erratum_surrogate_not_concave`): For
  $f(x, y) = \frac{1}{2}x^2 - \frac{1}{2}y^2$ ($\mu = L = 1$) and $\gamma = \frac{1}{2}$ at
  zero base point, the source surrogate reduces to $\frac{3}{2}x^2 + \frac{1}{2}y^2$, which is
  not concave in $y$, is unbounded above in $y$, and admits no saddle point on $\mathbb{R} \times
  \mathbb{R}$.
- **Repair** (`Defs.lean`: `surrogateObj`, `isStronglyConvexConcave_surrogateObj`,
  `isSaddlePointOn_surrogateObj_iff`): Replacing $+\frac{1}{2\gamma}\|y_i - y_{i,k}\|^2$ by
  $-\frac{1}{2\gamma}\|y_i - y_{i,k}\|^2$ yields a $(\mu + 1/\gamma)$-strongly convex–strongly
  concave surrogate whose unique saddle point is characterized by the implicit proximal updates
  $x' = x_k - \gamma(\nabla_x f(x', y') + p_k - \nabla_x f(x_k, y_k))$ and
  $y' = y_k + \gamma(\nabla_y f(x', y') + q_k - \nabla_y f(x_k, y_k))$.

---

### 2. Joint Saddle-Gradient Smoothness Factor (`Ass_smoothness`, lines 158–166)

- **Source usage** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 157–166 and Appendix A lines
  515, 554, 589, 684): Assumption 2 states separately for $z \in \{x, y\}$ that
  $\|\nabla_z f_i(x, y) - \nabla_z f_i(x', y')\|^2 \le L^2(\|x - x'\|^2 + \|y - y'\|^2)$,
  while Appendix A applies $\|\nabla f_i(z) - \nabla f_i(z')\|^2 \le L^2\|z - z'\|^2$ to the
  concatenated saddle gradient $\nabla f_i(z) = (\nabla_x f_i(x, y), -\nabla_y f_i(x, y))$.
- **Note**: Summing the two separate component bounds yields
  $\|\nabla f_i(z) - \nabla f_i(z')\|^2 \le 2L^2\|z - z'\|^2$, and the factor $L^2$ alone does
  not follow from Assumptions 1 and 2.
- **Counterexample** (`Papers.arxiv_2508_21431.erratum_smoothness_joint_factor`): The
  quadratic $f(x, y) = \frac{3}{10}x^2 + \frac{4}{5}xy - \frac{1}{10}y^2$ satisfies
  Assumption 1 with $\mu = \frac{1}{5}$ and Assumption 2 with $L = 1$, yet at $z = (2, 1)$ and
  $z' = (0, 0)$ satisfies $\|\nabla f(z) - \nabla f(z')\|^2 = \frac{149}{25} > 5 =
  1^2\|z - z'\|^2$.
- **Repair** (`Defs.lean`: `norm_saddleGrad_sub_sq_le`, `norm_stackedGrad_sub_sq_le`): Every
  smoothness step uses the sharp factor $2L^2$ (Lipschitz constant $\sqrt{2}L$) derived directly
  from `HasJointLipschitzGrad`.

---

### 3. Iterate-Gap Bound and $\|W - I\|_2^2$ Estimate (`Lem_z_iter_gap`, lines 490–522)

- **Source statement** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 490–501, proof lines
  511–521): Lemma 1 bounds $\|\mathbf{z}_{k+1} - \mathbf{z}_k\|^2$ with coefficient
  $4 + 8\gamma^2 L^2$ on $\|\mathbf{z}_k - \mathbf{1}\bar{z}_k\|^2$ and $4\gamma^2 L^2$ on
  $\|\mathbf{z}_k - \mathbf{z}_{k-1}\|^2$, citing $\|W - \mathbf{I}\|^2 \le 2$ on line 520
  (and writing $\bar{r}_k = \frac{\mathbf{1}^\top}{n}\nabla F_{k+1}$ instead of $\nabla F_k$ on
  line 521).
- **Note**: Under Assumption 3, $W - \mathbf{J}$ may have eigenvalues arbitrarily close
  to $-1$, so on disagreement vectors $\|(W - \mathbf{I})v\|^2$ can approach $4\|v\|^2$ rather
  than $2\|v\|^2$; combined with Young's inequality, the literal inequality in Lemma 1 fails.
- **Counterexamples** (`Papers.arxiv_2508_21431.erratum_lem_z_iter_gap_opnorm_gt_two` and
  `erratum_lem_z_iter_gap`): For $W = \bigl(\begin{smallmatrix} 0.01 & 0.99 \\ 0.99 & 0.01
  \end{smallmatrix}\bigr)$ (`Matrix.nearBipartiteGossipFin2`, symmetric doubly stochastic with
  $\rho_W = 0.98^2 < 1$), $\|W - I\|_2^2 = 1.98^2 = 3.9204 > 2$. With $\mu = L = 1$,
  $\gamma = \frac{1}{10}$, $f_0(x, y) = \frac{1}{2}(x - \frac{7}{2})^2 - \frac{1}{2}y^2$,
  $f_1(x, y) = \frac{1}{2}(x + \frac{7}{2})^2 - \frac{1}{2}y^2$, and
  $z_0 = [(1, 0), (-1, 0)]$ at $k = 0$, the left-hand side is $\frac{7921}{800} = 9.90125$,
  strictly exceeding the source right-hand side $\frac{229}{25} = 9.16$.
- **Repair** (`Contraction.lean`: `lem_z_iter_gap`): Using
  $\|(W - \mathbf{I})(\mathbf{z}_k - \mathbf{1}\bar{z}_k)\| \le (1 + \sqrt{\rho_W})
  \|\mathbf{z}_k - \mathbf{1}\bar{z}_k\| \le 2\|\mathbf{z}_k - \mathbf{1}\bar{z}_k\|$,
  orthogonal splitting of $W\mathbf{r}_k$, and the $2L^2$ joint smoothness bound gives
  $\|\mathbf{z}_{k+1} - \mathbf{z}_k\|^2 \le 8\gamma^2 L^2\|\mathbf{z}_k - \mathbf{z}_{k-1}\|^2
  + (8 + 16\gamma^2 L^2)\|\mathbf{z}_k - \mathbf{1}\bar{z}_k\|^2
  + 4\gamma^2\rho_W\|\mathbf{r}_k - \mathbf{1}\bar{r}_k\|^2
  + 8n\gamma^2\|\nabla f(\bar{z}_k)\|^2$.

---

### 4. Consensus-Error Contraction Coefficient (`Lem_cons`, lines 526–555)

- **Source statement** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 526–537): Lemma 2 places
  coefficient $\frac{2\gamma^2(1 + \rho_W)\rho_W L^2}{1 - \rho_W}$ on
  $\|\mathbf{z}_k - \mathbf{z}_{k-1}\|^2$, inherited from using $L^2$ instead of $2L^2$ for
  the joint saddle gradient difference $\|\nabla F_k - \nabla F_{k-1}\|^2$.
- **Counterexample** (`Papers.arxiv_2508_21431.erratum_lem_cons`): On $n = 2$ with symmetric
  PSD doubly stochastic $W = \bigl(\begin{smallmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{smallmatrix}
  \bigr)$ ($\rho_W = \frac{1}{4}$), $\mu = \frac{1}{100}$, $L = 1$, $\gamma = \frac{1}{100} \le
  \frac{1}{4L}$, heterogeneous strongly convex–strongly concave quadratics $f_0, f_1$, and
  exact Algorithm 1 initialization from $z_0 = [(-1/50, 1/50), (1/50, -1/50)]$, at $k = 1$ the
  consensus error $\|\mathbf{z}_2 - \mathbf{1}\bar{z}_2\|^2 \approx 0.00132389$ strictly exceeds
  the source right-hand side $\approx 0.00125761$.
- **Repair** (`Contraction.lean`: `lem_cons`): Replacing the last coefficient with
  $\frac{4\gamma^2(1 + \rho_W)\rho_W L^2}{1 - \rho_W}$ yields a consensus-error recursion valid
  for every $\gamma > 0$ and every balanced consensus matrix with $\rho_W < 1$.

---

### 5. Gradient-Tracking Contraction Coefficients (`Lem_track`, lines 560–594)

- **Source statement** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 560–575): Under
  Assumptions 2 and 3 and $\gamma \le \min\{\frac{1}{4L}, \frac{1 - \rho_W}{8L\sqrt{\rho_W}}\}$,
  Lemma 3 bounds $\|\mathbf{r}_{k+1} - \mathbf{1}\bar{r}_{k+1}\|^2$ using constants derived
  from the un-amended Lemma 1 and the $L^2$ joint-smoothness factor.
- **Counterexample** (`Papers.arxiv_2508_21431.erratum_lem_track`): Under the exact stated
  hypotheses (Assumptions 2 and 3 with $L = 1$, $W = \text{nearBipartiteGossipFin2}$,
  $\gamma = 10^{-5} \le \min\{\frac{1}{4}, \frac{1 - \rho_W}{8\sqrt{\rho_W}}\}$), for
  $f_0(x, y) = \frac{7}{20}(x + y)^2 - 91x - 91y$, $f_1(x, y) = \frac{7}{20}(x + y)^2 + 91x +
  91y$, and $z_0 = [(1, 1), (-1, -1)]$ at $k = 0$, the tracking error
  $\|\mathbf{r}_1 - \mathbf{1}\bar{r}_1\|^2 \approx 32778.78$ strictly exceeds the source
  right-hand side $\approx 32667.82$.
- **Repair** (`Contraction.lean`: `lem_track`): Under the same step-size bound
  $\gamma \le \frac{1}{4L}$ and $\gamma L \sqrt{\rho_W} \le \frac{1 - \rho_W}{8}$, substituting
  the repaired `lem_z_iter_gap` with the $2L^2$ factor yields the sharp tracking bound with
  coefficients $\frac{3 + \rho_W}{4}$, $\frac{32\gamma^2 L^4\rho_W}{1 - \rho_W}$,
  $\frac{36 L^2\rho_W}{1 - \rho_W}$, and $\frac{32 n\gamma^2 L^2\rho_W}{1 - \rho_W}$.

---

### 6. Optimality-Gap Recursion: Reversed Jensen Step and Saddle-Point Inequality (`Lem_opt`, lines 599–738)

- **Source statement and proof** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 599–616,
  proof lines 633–676):
  1. In lines 637 and 649, the negative average-gradient squared norm
     $-\gamma^2\|\frac{\mathbf{1}^\top}{n}\nabla F_k\|^2$ is replaced by the smaller quantity
     $-\frac{\gamma^2}{n}\|\nabla F_k\|^2$, reversing the direction of Jensen's inequality and
     producing the negative term $-\frac{\gamma^2}{4n}\|\nabla F(\mathbf{1}\bar{z}_k)\|^2$
     in Lemma 4 (line 613), which fails to vanish at the global saddle point $z^*$ when local
     gradients $\nabla f_i(z^*)$ are heterogeneous.
  2. In lines 666–676, the proof bounds the saddle-gradient inner product using convex
     minimization inequalities including $f(\bar{z}_{k+1}) - f(z^*) \ge
     \frac{\mu}{2}\|\bar{z}_{k+1} - z^*\|^2$, which does not hold for minimax functions that
     are concave in $y$; for general strongly convex–strongly concave saddle functions, the
     consensus-to-optimality cross-term scales as $\frac{\gamma L^2}{\mu n} = \frac{\gamma\kappa L}{n}$
     rather than $\frac{\gamma L}{n}$.
- **Counterexamples** (`Papers.arxiv_2508_21431.erratum_lem_opt` and
  `erratum_lem_opt_saddle_lower_bound`):
  - For symmetric PSD doubly stochastic $W = \bigl(\begin{smallmatrix} 3/5 & 2/5 \\ 2/5 & 3/5
    \end{smallmatrix}\bigr)$ ($\rho_W = \frac{1}{25} > 0$), $\mu = L = 1$, $\gamma = \frac{1}{8}
    \le \min\{\frac{1}{8L}, \frac{1 - \rho_W}{8L\rho_W}\} = \min\{\frac{1}{8}, 3\}$,
    $f_0(x, y) = \frac{1}{2}x^2 - \frac{1}{2}y^2 + x$,
    $f_1(x, y) = \frac{1}{2}x^2 - \frac{1}{2}y^2 - x$ (unique saddle point $z^* = (0, 0)$), and
    $z_0 = 0$, at $k = 0$ the optimality gap is $\|\Xi_1\|^2 = 0$, while the source right-hand
    side is $\frac{3}{4096} - \frac{1}{256} = -\frac{13}{4096} < 0$.
  - On $f(x, y) = \frac{1}{2}x^2 - \frac{1}{2}y^2$ ($\mu = 1$, $z^* = (0, 0)$), evaluating at
    $(0, 1)$ gives $f(0, 1) - f(0, 0) = -\frac{1}{2} < \frac{1}{2} =
    \frac{\mu}{2}\|(0, 1) - z^*\|^2$.
- **Repair** (`Contraction.lean`: `lem_opt_pre`, `lem_opt`): Using the exact negative average
  gradient term $-\gamma^2\|\bar{g}_k\|^2$ together with $\mu$-strong monotonicity of the
  saddle gradient operator (`isStronglyMonotone_saddleGrad`) and Young's inequality yields
  the repaired optimality-gap recursion with negative term $-\frac{\gamma^2}{4}\|\nabla f(\bar{z}_k)\|^2$
  (or $-\frac{\gamma^2}{8}\|\nabla f(\bar{z}_k)\|^2$ after substitution) and consensus
  coefficient $\propto \frac{\gamma L^2}{\mu n}$.

---

### 7. Un-Repaired DOGT Lyapunov Weights, Step-Size Condition, and Iteration Complexity (`Thm_DOGT` & Remark 1 `Eq_iter_complexity_DOGT`, lines 341–415)

- **Source statement** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 329–352, 401–405, and
  Remark 1 lines 409–415): Theorem 1 asserts
  $\Psi_k \le \bigl(1 - \min\{\frac{3\gamma\mu}{4}, \frac{1 - \rho_W}{8}\}\bigr)^k \Psi_0$
  for $\gamma \le \min\{\frac{1}{64L}, \frac{(1 - \rho_W)^2}{144L\sqrt{\rho_W}}\}$ with
  $\mu$-independent Lyapunov weights $c_1 = \frac{72\gamma L}{n(1 - \rho_W)}$ and
  $c_2 = \frac{4608\gamma^3 L}{n(1 - \rho_W)^3}$, inheriting the $\frac{\gamma L}{n}$ consensus
  coefficient from Lemma 4; Remark 1 (Equation (20), lines 409–415) then
  concludes the iteration complexity
  $K = \mathcal{O}\bigl((\kappa(1 + \frac{\sqrt{\rho_W}}{(1 - \rho_W)^2}) + \frac{1}{1 - \rho_W})\log(\epsilon^{-1})\bigr)$
  directly from that step-size bound.
- **Counterexample** (`Papers.arxiv_2508_21431.erratum_thm_dogt`): For symmetric PSD
  $W = \bigl(\begin{smallmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{smallmatrix}\bigr)$
  ($\rho_W = \frac{1}{4}$), $\mu = 10^{-4}$, $L = 1$, $b = \frac{4}{5}$,
  $\gamma = \frac{1}{128} = \min\{\frac{1}{64L}, \frac{(1 - \rho_W)^2}{144L\sqrt{\rho_W}}\}$,
  $f_0(x, y) = \frac{\mu}{2}x^2 - \frac{\mu}{2}y^2 + bxy - 100by$,
  $f_1(x, y) = \frac{\mu}{2}x^2 - \frac{\mu}{2}y^2 - bxy + 100by$ (unique global saddle point
  $z^* = (0, 0)$), and $z_0 = [(100, -1), (100, 1)]$, the source Lyapunov functional strictly
  increases at the first step: $\Psi_0 \approx 10000.7500 < 10000.7988 \approx \Psi_1$.
- **Repair** (`Contraction.lean`: `dogtLyapunov`, `IsValidDOGTStepsize`, `thm_dogt`,
  `dogtMaxStepsize`, `rem_iter_complexity_dogt`, `rem_iter_complexity_dogt_explicit`): Setting
  $c_0 = \frac{1}{128n}$, $c_1 = \frac{16\gamma L^2/\mu + 1}{n(1 - \rho_W)}$, and
  $c_2 = \frac{32\gamma^2\rho_W(20\gamma L^2/\mu + 2)}{n(1 - \rho_W)^3}$ and adjoining the
  condition-number coupling bound
  $(\gamma L)^3 \kappa \rho_W \le \frac{(1 - \rho_W)^4}{2^{19}}$ recovers exact linear decay
  $\Psi_k \le \bigl(1 - \min\{\frac{3\gamma\mu}{4}, \frac{1 - \rho_W}{8}\}\bigr)^k \Psi_0$
  for all $k \ge 0$. Under the resulting maximal valid step size `dogtMaxStepsize`, the
  repaired Remark 1 iteration complexity (`rem_iter_complexity_dogt_explicit`) adds the
  corresponding $\kappa^{4/3}\rho_W^{1/3}/(1 - \rho_W)^{4/3}$ term:
  $K = \mathcal{O}\bigl((\kappa + \frac{\kappa\sqrt{\rho_W}}{(1 - \rho_W)^2} +
  \frac{\kappa^{4/3}\rho_W^{1/3}}{(1 - \rho_W)^{4/3}} + \frac{1}{1 - \rho_W})\log(\Psi_0/\epsilon)\bigr)$.

---

### 8. Accelerated Consensus Protocol Hypotheses and Contraction Estimate (`Eq_weight_matrix_M` & `Thm_acc_DOGT`, lines 290–298, 422–437)

- **Source statement and proof** (`arXiv:2508.21431v1`, `CDC25_arXiv.tex`, lines 290–298 and
  422–437): Theorem 2 assumes Assumptions 1–3 on an undirected graph, runs
  $T = \lceil \ln(2)/\sqrt{1 - \sqrt{\rho_W}}\rceil$ steps of the stationary Liu–Morse
  recurrence $M_{t+1} = (1 + \eta)WM_t - \eta M_{t-1}$ with
  $\eta = (1 - \sqrt{1 - \rho_W})/(1 + \sqrt{1 - \rho_W})$, and asserts in lines 433–435 that
  $\rho_M := \|M_T - \mathbf{J}\|^2 \le 2(1 - \sqrt{1 - \sqrt{\rho_W}})^{2T}$ and
  $1 - \rho_M \ge \frac{1}{2}$, yielding $\mathcal{O}(\kappa\log(\epsilon^{-1}))$ outer
  iterations and $\mathcal{O}(\kappa\log(\epsilon^{-1})/\sqrt{1 - \sqrt{\rho_W}})$
  communication rounds.
- **Discrepancies**:
  1. **Positive semidefiniteness for Liu–Morse**: For symmetric doubly stochastic $W$ on an
     undirected graph, negative eigenvalues can be amplified above $1$ by the stationary
     Liu–Morse recursion (`erratum_acc_nonpsd`: on `Matrix.nearBipartiteGossipFin2`,
     $\rho_W = 0.98^2 < 1$ yet $\|M_1 - \mathbf{J}\|_2^2 > 1$).
  2. **Literal bound in lines 433 and 435 on symmetric PSD matrices**: Even for symmetric PSD
     doubly stochastic matrices, the Liu–Morse polynomial carries a linear factor
     $((1 - \sqrt{\eta})T + 2)(\sqrt{\eta})^T$ (second-kind Chebyshev growth), so both the
     claimed bound $2(1 - \sqrt{1 - \sqrt{\rho_W}})^{2T}$ and $1 - \rho_M \ge \frac{1}{2}$ at
     $T = \lceil \ln(2)/\sqrt{1 - \sqrt{\rho_W}}\rceil$ fail:
     - `erratum_acc_psd_bound_fail`: for $W_1 = \bigl(\begin{smallmatrix} 9/10 & 1/10 \\
       1/10 & 9/10 \end{smallmatrix}\bigr)$ (symmetric PSD, $\rho_W = \frac{16}{25}$,
       $\eta = \frac{1}{4}$, $T = 2$), $\rho_M = \frac{1}{4} = 0.25 >
       2(1 - \sqrt{1/5})^4 \approx 0.1867$.
     - `erratum_acc_psd_half_fail`: for $W_2 = \bigl(\begin{smallmatrix} 196/197 & 1/197 \\
       1/197 & 196/197 \end{smallmatrix}\bigr)$ (symmetric PSD, $\rho_W = (195/197)^2$,
       $\eta = \frac{169}{225}$, $T = 7$), $\rho_M \approx 0.50413 > \frac{1}{2}$ (so
       $1 - \rho_M < \frac{1}{2}$, and $\rho_M > 2(1 - \sqrt{2/197})^{14} \approx 0.4522$).
  3. **Outer/communication rate scaling**: Because amended Theorem 1 has the coupling constraint
     $(\gamma L)^3 \kappa \rho_M \le (1 - \rho_M)^4 / 2^{19}$, keeping $\rho_M \le \frac{1}{2}$
     (constant $T = \Theta(1/\sqrt{1 - \sqrt{\rho_W}})$) gives $\mathcal{O}(\kappa^{4/3}\log(\epsilon^{-1}))$
     outer iterations, whereas taking $T = \Theta(\log(\kappa)/\sqrt{1 - \sqrt{\rho_W}})$ drives
     $\rho_M \le \frac{1}{16\kappa}$ and recovers the optimal $\mathcal{O}(\kappa\log(\epsilon^{-1}))$
     outer rate with $\mathcal{O}(\kappa\log(\kappa)\log(\epsilon^{-1})/\sqrt{1 - \sqrt{\rho_W}})$
     total communication rounds.
- **Repair** (`Accelerated.lean` and `PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol`):
  Both regimes (constant-$T$ giving $\mathcal{O}(\kappa^{4/3}\log(\epsilon^{-1}))$ outer /
  $\mathcal{O}(\kappa^{4/3}\log(\epsilon^{-1})/\sqrt{1 - \sqrt{\rho_W}})$ communication, and
  $\mathcal{O}(\log\kappa)$-$T$ giving $\mathcal{O}(\kappa\log(\epsilon^{-1}))$ outer /
  $\mathcal{O}(\kappa\log(\kappa)\log(\epsilon^{-1})/\sqrt{1 - \sqrt{\rho_W}})$ communication)
  are proved under standard Lean axioms for both the Liu–Morse protocol on symmetric PSD
  balanced consensus matrices (`thm_acc_dogt_liuMorse_constT`,
  `thm_acc_dogt_liuMorse_logKappa`) and the first-kind Chebyshev gossip protocol on arbitrary
  symmetric balanced consensus matrices (`thm_acc_dogt_chebyshev_constT`,
  `thm_acc_dogt_chebyshev_logKappa`).

---

### Minor Typographical Notes (`arXiv:2508.21431v1`)

- Algorithm 1 line 239 writes $\theta_{i,k+1} \gets \sum_{j \in \mathcal{N}_i} w_{i,j}\theta_{i,k+1}$
  instead of $\theta_{j,k+1}$; the compact matrix form (6) (lines 257–264) and
  ADOGT equation (8) (line 292) carry the intended neighbor index $j$.
- Lemma 3 (line 563) and Lemma 4 (line 602) omit `\min` before the braces in the step-size
  inequalities; the intended minimum is explicit in Theorem 1 (line 344).

## Source & Attribution

- **Title**: *An Optimistic Gradient Tracking Method for Distributed Minimax Optimization*
- **Author(s)**: Yan Huang, Jinming Xu, Jiming Chen, Karl Henrik Johansson
- **Copyright**: Copyright © 2025 Yan Huang, Jinming Xu, Jiming Chen, Karl Henrik Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21431 (`arXiv:2508.21431v1`, dated 2025-08-29); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, algorithm recursions, supporting lemmas, main
convergence theorems, complexity bounds, and the analytical Section 4 quadratic minimax
construction from `CDC25_arXiv.tex` (`arXiv:2508.21431v1`) are formalized in Lean 4 under
standard Lean axioms. All paper-specific declarations live strictly inside
`namespace Papers.arxiv_2508_21431` over canonical shared carriers (`StrongConvexOn`,
`StrongConcaveOn`, `IsSaddlePointOn`, `doublyStochastic`, `WithLp 2 (E₁ × E₂)`, `PiLp 2`,
`Matrix.completeConsensus`, `Matrix.IsBalancedConsensus`, `Matrix.kronIdMap`,
`Matrix.liuMorseMatrix`, `Matrix.chebyshevGossipMatrix`, and
`GameTheory.IsStronglyMonotoneOperatorOn`), generalized from `ℝ^p × ℝ^d` over `[n]` to
arbitrary real inner product spaces `E₁ × E₂` over arbitrary finite nonempty index types `ι`
and balanced consensus matrices `W` (`existsUnique_saddlePoint` assumes `[CompleteSpace E₁]`
and `[CompleteSpace E₂]`, which hold automatically for finite-dimensional Euclidean spaces
`ℝ^p × ℝ^d`).

**Documented repairs and analytical instantiations (detailed in `## Formalization Notes`)**:
- **Surrogate & Lemmas 1–4**: `Prob_surrogate` repairs the dual regularization sign to
  `-(1 / (2 * γ)) * ‖y - y_k‖^2`; `Lem_z_iter_gap`, `Lem_cons`, `Lem_track`, and `Lem_opt`
  incorporate the sharp `2 * L^2` joint smoothness factor, `‖W - I‖_2^2 ≤ (1 + √ρ_W)^2 ≤ 4`,
  the exact average-gradient negative term `-(γ^2 / 4) * ‖∇f(z̄_k)‖^2`, and the minimax
  `κ = L / μ` consensus-to-optimality coefficient `4 * γ * L^2 / (μ * n)`.
- **Theorem 1 (`Thm_DOGT`) & Remark 1 (`Eq_iter_complexity_DOGT`)**: `thm_dogt` uses
  condition-number-dependent Lyapunov weights `c₀, c₁, c₂` and adjoins the coupling bound
  `(γ * L)^3 * (L / μ) * ρ_W ≤ (1 - ρ_W)^4 / 524288` to `IsValidDOGTStepsize`, together
  with direct iterate-residual contraction (`norm_dogtZ_sub_constVec_sq_le`); correspondingly,
  `rem_iter_complexity_dogt_explicit` includes an explicit
  `κ^(4/3) * ρ_W^(1/3) / (1 - ρ_W)^(4/3)` term in the iteration complexity.
- **Theorem 2 (`Thm_acc_DOGT`)**: `Accelerated.lean` makes the matrix spectral hypotheses
  explicit (`W.PosSemidef` for the stationary Liu–Morse protocol; `W.IsSymm` for the first-kind
  Chebyshev gossip protocol, reflecting the undirected graph topology) and proves both regimes:
  constant inner steps `T = Θ(1 / √(1 - √ρ_W))` giving `O(κ^(4/3) log(1/ε))` outer iterations and
  `O(κ^(4/3) log(1/ε) / √(1 - √ρ_W))` communication rounds, and `O(log κ)` inner steps
  `T = Θ(log(κ) / √(1 - √ρ_W))` recovering the `O(κ log(1/ε))` outer iteration rate with
  `O(κ log(κ) log(1/ε) / √(1 - √ρ_W))` total communication rounds, plus direct iterate
  convergence (`norm_adogtZ_sub_constVec_sq_le_dogtLyapunov`).
- **Section 4 (`SyntheticExample.lean`)**: `synthExample_nonvacuous` and `synthExample_adogt`
  instantiate the Section 4 bilinear-quadratic minimax problem on `EuclideanSpace ℝ (Fin 2)` over a
  `16`-node lazy undirected ring graph (`μ = 1/10`, `L = 11/10`, distinct shifts summing to `0`,
  unique saddle point `0`) with the theoretically certified step size `γ = dogtMaxStepsize W μ L`
  and certified inner gossip round counts `T` for both DOGT and ADOGT (Fig. 1 in `CDC25_arXiv.tex`
  consists solely of empirical trajectory plots whose `.eps` files are absent from the source
  archive).

For each of the eight documented discrepancies in `arXiv:2508.21431v1`,
`Papers.arxiv_2508_21431.Errata` provides a compiling rational counterexample satisfying
the source's standing assumptions.

## Section-to-Module Mapping

| Compiled source (`CDC25_arXiv.tex`, `arXiv:2508.21431v1`) | Lean module | Main declarations (`Papers.arxiv_2508_21431`) |
|:--- |:--- |:--- |
| §1–§2.1: Problem (1)–(2) (`Prob_minimax`, `Prob_minimax_constained`) | [`Defs.lean`](Papers/arxiv_2508_21431/Defs.lean) | `avgObj`, `decentralizedObj`, `IsConsensus`, `isSaddlePointOn_decentralizedObj_iff` |
| §2.1: Assumptions 1–3 (`Ass_conv_conc`, `Ass_smoothness`, `Ass_graph`) | [`Defs.lean`](Papers/arxiv_2508_21431/Defs.lean) | `IsStronglyConvexConcave`, `HasJointLipschitzGrad`, `HasConsensusGap`, `spectralGapSq`, `isStronglyMonotone_saddleGrad`, `existsUnique_saddlePoint` |
| §2.2: Surrogate (3) (`Prob_surrogate`, repaired) | [`Defs.lean`](Papers/arxiv_2508_21431/Defs.lean) | `surrogateObj`, `isStronglyConvexConcave_surrogateObj`, `isSaddlePointOn_surrogateObj_iff` |
| §2.2 & §3: Algorithm 1 (`Alg_DOST`, `Eq_DOGT`), averages, `Eq_update_z_ave` | [`Defs.lean`](Papers/arxiv_2508_21431/Defs.lean) | `dogtState`, `dogtZ`, `dogtR`, `dogtX`, `dogtY`, `dogtP`, `dogtQ`, `nodeAvg_dogtR`, `nodeAvg_dogtZ_succ`, `xiGap`, `xiGap_succ` |
| Appendix A: Lemmas 1–4 (`Lem_z_iter_gap`, `Lem_cons`, `Lem_track`, `Lem_opt`, repaired) | [`Contraction.lean`](Papers/arxiv_2508_21431/Contraction.lean) | `lem_z_iter_gap`, `lem_cons`, `lem_track`, `lem_opt_pre`, `lem_opt` |
| §3.1: Theorem 1 (`Thm_DOGT`, repaired) & Remark 1 (`Eq_iter_complexity_DOGT`, repaired) | [`Contraction.lean`](Papers/arxiv_2508_21431/Contraction.lean) | `dogtLyapunov`, `dogtContractionRate`, `IsValidDOGTStepsize`, `thm_dogt_step`, `thm_dogt`, `thm_dogt_of_hasConsensusGap`, `norm_dogtZ_sub_constVec_sq_le`, `rem_iter_complexity_dogt`, `rem_iter_complexity_dogt_explicit` |
| §2.2 & §3.2: ADOGT (`Eq_acc_consensus`, `Eq_weight_matrix_M`) & Theorem 2 (`Thm_acc_DOGT`, repaired) | [`Accelerated.lean`](Papers/arxiv_2508_21431/Accelerated.lean) | `accConsensusIter`, `accConsensusIter_eq_kronIdMap_liuMorseMatrix`, `adogtLiuMorseMatrix`, `adogtChebyshevMatrix`, `adogtZ_eq_dogtZ`, `norm_adogtZ_sub_constVec_sq_le_dogtLyapunov`, `thm_acc_dogt_liuMorse_constT`, `thm_acc_dogt_liuMorse_logKappa`, `thm_acc_dogt_chebyshev_constT`, `thm_acc_dogt_chebyshev_logKappa` |
| §4: Synthetic quadratic minimax problem on 16-node ring graph (analytical instance) | [`SyntheticExample.lean`](Papers/arxiv_2508_21431/SyntheticExample.lean) | `synthObj`, `ringGossipMatrix`, `hasConsensusGap_ringGossipMatrix`, `posSemidef_ringGossipMatrix`, `synthExample_nonvacuous`, `synthExample_adogt` |
| Documented statement discrepancies (counterexamples) | [`Errata.lean`](Papers/arxiv_2508_21431/Errata.lean) | `erratum_surrogate_not_concave`, `erratum_smoothness_joint_factor`, `erratum_lem_z_iter_gap`, `erratum_lem_cons`, `erratum_lem_track`, `erratum_lem_opt`, `erratum_thm_dogt`, `erratum_acc_nonpsd`, `erratum_acc_psd_bound_fail`, `erratum_acc_psd_half_fail` |

## Shared Library Foundations

General matrix consensus and polynomial accelerated-gossip spectral bounds used by the
formalization are developed as reusable, paper-independent library modules:

- `PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic`: projector and PSD complements for
  `Matrix.completeConsensus`, balanced consensus weights `Matrix.IsBalancedConsensus`,
  orthogonal Kronecker splitting on `PiLp 2`, and sharp `‖W - 1‖` contraction bounds.
- `PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevPoly`: scalar Liu–Morse second-kind
  and rescaled first-kind Chebyshev gossip polynomials in `namespace Polynomial` and explicit
  uniform contraction bounds.
- `PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol`: symmetric consensus
  polynomial calculus, `Matrix.liuMorseMatrix` (PSD weights), and `Matrix.chebyshevGossipMatrix`
  (general symmetric weights) spectral contraction bounds.
