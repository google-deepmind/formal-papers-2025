# The Log-Sobolev Inequality and Correlation Functions for the Renormalization of 1D Ising Model (`arXiv:2510.01950v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms of Kaiyuan Cui and Fuzhou
Gong, *The log-Sobolev inequality and correlation functions for the renormalization of 1D Ising
model* (`arXiv:2510.01950v1`).

**Scope Summary.** Every declaration in `Papers/arxiv_2510_01950/` is formalized inside
`namespace Papers.arxiv_2510_01950` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- All model constructions, Dirichlet heat/colored-noise kernel identities, short-time diagonal
  asymptotics, Gershgorin eigenvalue and trace bounds (Section 2), SPDE mild existence/uniqueness,
  Lie–Trotter splitting moment estimates, almost-sure $C^\infty$ spatial regularity, weak derivative
  SPDE, and second/fourth spatial-derivative moment bounds (Section 3) are formalized in full, with
  local statement discrepancies repaired and accompanied by counterexamples in `## Formalization Notes`.
- In Section 4, smooth cylindrical observables, colored Cameron–Martin reproducing identities,
  perturbed-SPDE pullback (Definition 4.1, Definition 4.2, Lemma 4.3), variational integration by
  parts in the $\varepsilon = 1$ regime (Theorem 4.4), and Galerkin–Volterra backward propagator
  estimates (Lemma 4.5) are proved in full. Five claims in Sections 4.1–5.2—Theorem 4.6,
  Theorem 4.7, Corollary 4.8, Theorem 4.9, and Theorem 5.2—do not hold as stated under the paper's
  standing assumptions and are formally disproved under standard Lean axioms (see
  `## Formalization Notes`).
- Both renormalization-limit theorems in Section 5—invariance of the renormalized partition
  function $\mathcal{Z}(T) = 1$ (Theorem 5.1) and vanishing two-point lattice correlations
  $\lim_{T\to+\infty}\mathrm{Cov}(\hat{Y}(l,T), \hat{Y}(k,T)) = 0$ (Corollary 5.3)—hold and are
  proved directly under standard Lean axioms without relying on any refuted intermediate bound.

## Formalization Notes

This document records statement discrepancies encountered while formalizing Kaiyuan Cui and Fuzhou
Gong, *The log-Sobolev inequality and correlation functions for the renormalization of 1D Ising
model* (`arXiv:2510.01950v1`,
`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex`).
All Lean counterexamples, amended statements, and formal refutations listed below are proved under
standard Lean axioms inside `namespace Papers.arxiv_2510_01950`.

Joint satisfiability of the standing model hypotheses (including `IsNormalCylindricalBrownian`,
`IsModelRegime`, `c2Const ε γ K ≤ 0`, `1 - γ - ε + 4 * K < 0`, `IsCompactlySupportedSmooth01 u`,
and `0 < cHat ρ x`) is verified in `Papers.arxiv_2510_01950.exists_joint_standing_hypotheses`
(`Papers/arxiv_2510_01950/LogSobolevDisproofs.lean`).

---

### 1. Locally Amended Statement Discrepancies

### 1.1 Five-branch piecewise formula for $U'_{\varepsilon,\delta}$ (`tex:234–241`)

- **Source text**: Section 2.1 (`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex:234`) writes $U'_{\varepsilon,\delta}(r)$ as a five-branch piecewise formula with transition intervals $(-1-\delta,-1+\delta)$ and $(1-\delta,1+\delta)$ around the core $[-1+\delta,1-\delta]$, under the general standing assumption $\delta > 0$.
- **Note**: When $\delta > 1$, the intervals $(-1-\delta,-1+\delta)$ and $(1-\delta,1+\delta)$ overlap ($1 - \delta < -1 + \delta$), so both mollified transition terms are simultaneously active near $0$ rather than vanishing on $[-1+\delta,1-\delta]$.
- **Lean formalization**:
  - Unconditional derivative formula for all $\delta > 0$: `Papers.arxiv_2510_01950.deriv_uPotential_eq` and `Papers.arxiv_2510_01950.deriv_uPotential_mem_Icc` (`Model.lean`).
  - Five-branch piecewise identity for $0 < \delta \le 1$: `Papers.arxiv_2510_01950.deriv_uPotential_piecewise_of_delta_le_one` (`Model.lean`).
  - Counterexample at $\delta = 2$: `Papers.arxiv_2510_01950.not_deriv_uPotential_piecewise_at_two` (`Model.lean`).

### 1.2 Dirichlet reflection parity of $\rho_M$ on $[-M,M]$ (unlabelled definition preceding SPDE (2.2), `tex:256–271`)

- **Source text**: Section 2.1 (`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex:256`) introduces the unlabelled kernel definition
  $$\rho_M(x,y) := \frac{1}{\sqrt{8M\pi\rho}} \sum_{n=-\infty}^{+\infty} \left[e^{-\frac{(4Mn+y-x)^2}{16M^2\rho}} - e^{-\frac{(4Mn+y+x)^2}{16M^2\rho}}\right]$$
  to enforce the Dirichlet boundary conditions $Y(-M,t) = Y(M,t) = 0$ in SPDE (2.2) (`tex:268`) before rescaling $[-M,M]$ to $[0,1]$ via $x = (y+M)/(2M)$ (`tex:295`).
- **Note**: Reflecting across $x = \pm M$ shifts the lattice by $2M$ with alternating signs rather than subtracting $(4Mn+y+x)^2$ centered at $x = 0$; the formula at `tex:256` vanishes at $x = 0$ rather than $x = \pm M$ (for instance $\rho_M(-M, M/2) < 0$ at $M = 1$, $\rho = 1/64$). On the rescaled interval $[0,1]$, $\tilde{\rho}(x,y)$ (Eq. (2.4), `tex:281–282`) already has the intended Dirichlet reflection form.
- **Lean formalization**:
  - Counterexample showing $\rho_1(-1, 1/2) < 0$ and $\rho_1(-1, 1/2) \ne 0$ (i.e. $\rho_M(-M, M/2) \ne 0$ at $M = 1$, $\rho = 1/64$): `Papers.arxiv_2510_01950.not_rhoM_neg_self_eq_zero` (`SPDESolution.lean`).
  - Repaired kernel on $[-M,M]$ compatible with rescaling to $\tilde{\rho}$ on $[0,1]$: `Papers.arxiv_2510_01950.rhoMRepaired`, `Papers.arxiv_2510_01950.rhoMRepaired_neg_left`, `Papers.arxiv_2510_01950.rhoMRepaired_pos_left`, and `Papers.arxiv_2510_01950.sqrt_two_mul_rhoMRepaired` (`SPDESolution.lean`).

### 1.3 Universal quantifier, exponent factor, and missing absolute values in Lemma 2.2 (`tex:397–417`)

- **Source text**: Lemma 2.2 (`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex:397`, Eq. (2.12) at `tex:403`) states that *"for any $i = 1, \cdots, n$"* (`tex:402`, `tex:411`), the smallest eigenvalue $\hat{c}(\rho)$ of $\hat{\mathcal{K}}$ satisfies a lower bound obtained from Eq. (2.11) (`tex:383`), writing $\sum_{k\neq 0}\bigl[e^{-\frac{k^2}{8\rho}} - e^{-\frac{(k+x_i)^2}{8\rho}}\bigr]$ on the diagonal (`tex:405`, `tex:414`) and $-\frac{1}{\sqrt{8\pi\rho}}\sum_{j\neq i}\sum_{k=-\infty}^{+\infty}\bigl[e^{-\frac{(2k+x_j-x_i)^2}{8\rho}} - e^{-\frac{(2k+x_j+x_i)^2}{8\rho}}\bigr]$ off the diagonal (`tex:406`, `tex:415`).
- **Note**: Three discrepancies appear in Lemma 2.2: (i) Gershgorin's lower bound on the smallest eigenvalue holds with $\min_{1\le i\le n}$, not for every $i = 1,\dots,n$ ($\forall i$); (ii) in the diagonal series at `tex:405` and `tex:414`, the lattice factor $2$ from Eq. (2.11) (`tex:383`) is dropped in the exponents ($k^2/(8\rho)$ and $(k+x_i)^2/(8\rho)$ in place of $(2k)^2/(8\rho)$ and $(2k+2x_i)^2/(8\rho)$), inflating the leading diagonal term; and (iii) the absolute value $|\cdot|$ around each off-diagonal kernel $|\mathcal{K}(x_i,x_j)|$ (`tex:413`) is dropped at `tex:406` and `tex:415`. (The unrelated identity at `tex:430` is $(Q_\rho^{1/2} e_k)(x) = e^{-k^2\pi^2\rho} e_k(x)$.)
- **Lean formalization**:
  - Counterexamples to the $\forall i$ quantifier and to the literal right-hand side of Eq. (2.12): `Papers.arxiv_2510_01950.not_lem_lowerbound_forall_i` (`KernelBounds.lean`), `Papers.arxiv_2510_01950.not_lem_lowerbound_literal`, and `Papers.arxiv_2510_01950.not_lem_lowerbound_literal_forall` (`GershgorinMatrixBounds.lean`).
  - Repaired Gershgorin lower and Rayleigh quotient bounds with $\min_i$ and exact prefactors: `Papers.arxiv_2510_01950.gershgorin_le_cHat` (`KernelBounds.lean`), `Papers.arxiv_2510_01950.gershgorin_cHat_ge_sub_cHatBound`, `Papers.arxiv_2510_01950.tendsto_sqrt_mul_cHat`, and `Papers.arxiv_2510_01950.kHatMatrix_rayleigh_uplower` (`GershgorinMatrixBounds.lean`).

### 1.4 Factor of $1/2$ in the Hilbert–Schmidt norm square of $Q_{\partial\rho}^{1/2}$ (Lemma 2.3, `tex:458–468`)

- **Source text**: Section 2.2 defines $\Vert Q_{\partial\rho}^{1/2}\Vert_2^2 := \sum_{k=1}^{\infty} \Vert Q_{\partial\rho}^{1/2} e_k\Vert_{L^2}^2$ (`tex:458`) with $(Q_{\partial\rho}^{1/2} e_k)(x) = \sqrt{2}\,k\pi e^{-k^2\pi^2\rho}\cos(k\pi x)$ (Eq. (2.15), `tex:448`), so $\Vert Q_{\partial\rho}^{1/2} e_k\Vert_{L^2(0,1)}^2 = k^2\pi^2 e^{-2k^2\pi^2\rho}$. Equation (2.16) (`tex:466`) inserts an extra factor of $\frac{1}{2}$ in front of this series: $\Vert Q_{\partial\rho}^{1/2}\Vert_2^2 = \frac{1}{2}\sum_{k=1}^{\infty} k^2\pi^2 e^{-2k^2\pi^2\rho} \le \frac{1}{48\rho^2}$.
- **Note**: While the intermediate equality with $\frac{1}{2}$ does not hold (the true norm square has coefficient $1$), the paper's stated upper bound $\Vert Q_{\partial\rho}^{1/2}\Vert_2^2 \le \frac{1}{48\rho^2}$ still holds for all $\rho > 0$ for the true unhalved series $\sum_{k=1}^\infty k^2\pi^2 e^{-2k^2\pi^2\rho}$, via a sharper estimate than $e^x \ge x^2$ (splitting at $2\pi^2\rho = 1$ with unimodal integral comparison and the Gaussian integral).
- **Lean formalization**:
  - Disproof of the halved identity: `Papers.arxiv_2510_01950.not_qPartialHalfNormSq_half_eq` (`TraceAndGronwallBounds.lean`).
  - Exact mode norm, series identity, and verified bound $\Vert Q_{\partial\rho}^{1/2}\Vert_2^2 \le \frac{1}{48\rho^2}$: `Papers.arxiv_2510_01950.qPartialHalfVec_L2_normSq`, `Papers.arxiv_2510_01950.tsum_qPartialHalfVec_L2_normSq`, and `Papers.arxiv_2510_01950.qPartialHalfNormSq_le` (`TraceAndGronwallBounds.lean`).

### 1.5 Dissipativity sign condition $C_2 \le 0$ in Theorem 3.4 (`tex:644–692`)

- **Source text**: Theorem 3.4 (`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex:644`) states the linear-in-$t$ spatial-derivative moment bounds
  $$E\bigl[\Vert \partial_x X(t)\Vert_{L^2}^2\bigr] \le \Vert \partial_x u\Vert_{L^2}^2 + \Vert Q_{\partial\rho}^{1/2}\Vert_2^2\, t, \qquad E\bigl[\Vert \partial_x X(t)\Vert_{L^2}^4\bigr] \le R_1(t)$$
  without listing a sign condition on $C_2 = 2(1 - \gamma - \varepsilon + 2K)$, whereas the proof at `tex:690–692` explicitly drops $C_2 \Vert v(s)\Vert_{L^2}^2 \le 0$ ($C_2 \le 0$, satisfied throughout the paper's dissipative and renormalization regimes).
- **Note**: When $C_2 > 0$ (for example $\varepsilon = 1$, $\gamma = 0$, so $b(X) = X$), the first Dirichlet mode grows exponentially at rate $2K + 1 - \pi^2 K/(4M^2) > 0$ for large $M$, violating the linear-in-$t$ upper bound for large $t$.
- **Lean formalization**:
  - Counterexample when $C_2 \le 0$ is omitted: `Papers.arxiv_2510_01950.not_thm_diffestima_without_c2_nonpos` (`SPDEDerivMoments.lean`).
  - Repaired second- and fourth-moment theorems under `c2Const ε γ K ≤ 0`: `Papers.arxiv_2510_01950.integral_deriv_spdePointwise_sq_le`, `Papers.arxiv_2510_01950.integral_deriv_spdePointwise_pow_four_le`, and `Papers.arxiv_2510_01950.integral_deriv_spdePointwise_sq_and_pow_four_le` (`SPDEDerivMoments.lean`).

### 1.6 Cameron–Martin regularity of $b'(X)h$ in Theorem 4.4 (`tex:851–896`)

- **Source text**: Theorem 4.4 (`The_log-Sobolev_inequality_and_correlation_functions_for_the_renormalization_of_1D_Ising_model.tex:851`) takes a single Dirichlet mode $h_m(x,t) = \sin(m\pi x)\tilde{h}_m(t) \in \mathcal{PH}$ and defines $k(x,t) = \dot{h}(x,t) - \frac{K}{4M^2}\Delta h(x,t) - 2K h(x,t) - b'(X(x,t))h(x,t)$, forming the $\mathcal{H}_\rho$-Wiener integral $\int_0^T \langle k(\cdot,t), dW^\rho(t)\rangle_{\mathcal{H}_\rho}$ via Girsanov's theorem.
- **Note**: Membership in the colored-noise Cameron–Martin space $\mathcal{H}_\rho = Q_\rho^{1/2}(L^2(0,1))$ requires Dirichlet sine coefficients decaying like $O(e^{-j^2\pi^2\rho})$, hence real-analytic spatial profiles. When $0 < \varepsilon < 1$, $U_{\varepsilon,\delta}$ is constructed from the compactly supported smooth mollifier $J_\delta$, so $b'(X(\cdot,t)) h(\cdot,t)$ is non-analytic on $(0,1)$ whenever $X(\cdot,t)$ crosses $1 - \delta$ and therefore does not belong to $\mathcal{H}_\rho$. When $\varepsilon = 1$, $U_{1,\delta} \equiv 0$, so $b'(r) = 1 - \gamma$ is constant, $k(\cdot,t)$ remains in the single mode $e_m \in \mathcal{H}_\rho$, and Theorem 4.4 holds in full.
- **Lean formalization**:
  - Explicit witness with $0 < \varepsilon < 1$ where $x \mapsto b'_{\varepsilon,\delta,\gamma}(u(x)) e_1(x) \notin \mathcal{H}_\rho$: `Papers.arxiv_2510_01950.not_inCameronMartinSpace_drift_deriv_mul_mode` (`CylindricalAndPullback.lean`).
  - Complete variational integration-by-parts theorem in the $\varepsilon = 1$ regime: `Papers.arxiv_2510_01950.integration_by_parts_spde_one` (`VariationalIBP.lean`).

### 1.7 Mode separation, stopping-time exponent sign, and adaptedness in Lemma 4.5 (`tex:939–1072`)

- **Source text**: Section 4.1 (Eq. (4.5), `tex:943–944`) defines $A_{ij}(t) := \langle b'(X(t)) e_{l_j}, e_{l_i}\rangle_{L^2} - \frac{(l_i\pi)^2}{4M^2}K\tilde{\delta}_{ij} + 2K\tilde{\delta}_{ij}$ (already incorporating the factor $2$ from $e_l(x) = \sqrt{2}\sin(l\pi x)$, as expanded at `tex:997`), and Lemma 4.5 (`tex:963–978`) states an adapted expression (Eq. (4.8)) for $(\mathcal{A}^\star)^{-1}$ (`tex:966`) together with the backward propagator bound (Eq. (4.9)) up to $T \wedge \tau_N$ (`tex:974–977`) claiming *"there are $l_1 \le l_2 \cdots \le l_n$"*.
- **Note**: Three statement/proof discrepancies occur in Lemma 4.5: (i) `tex:974` writes non-strict $l_1 \le l_2 \cdots \le l_n$, whereas the Riemann–Lebesgue off-diagonal smallness in the proof (`tex:1028–1034`) requires strictly separated modes $|l_i - l_j| \ge \frac{8N(n+1)\hat{J}}{|1-\gamma-\varepsilon|\varepsilon\delta}$ depending on the stopping-time threshold $\|\partial_x X\|_{L^2} \le N$; (ii) the stopping-time propagator inequality in the proof of Lemma 4.5 (`tex:1062–1065`) omits the minus sign in the exponential on the derivative line `tex:1062` ($e^{(1-\gamma-\varepsilon+4K)s}$ vs. $e^{-(1-\gamma-\varepsilon+4K)s}$ in `tex:1063–1065`); and (iii) Eq. (4.8) (`tex:966`, `tex:989`) explicitly projects onto $\mathcal{F}_s$ via $E[\cdot \mid \mathcal{F}_s]$ while Theorem 4.6 (`tex:1086`) applies $(\mathcal{A}^\star)^{-1}$ outside $E[\vec{D}^F(s) \mid \mathcal{F}_s]$.
- **Lean formalization**:
  - Orthonormal Galerkin drift matrix `Papers.arxiv_2510_01950.galerkinDriftMatrix`, Volterra operator `Papers.arxiv_2510_01950.volterraOp` and inverse `Papers.arxiv_2510_01950.volterraInvOp`, adapted conditional-expectation duality `Papers.arxiv_2510_01950.volterraInvOp_condExp_duality`, and backward propagator bound for suitably separated modes `Papers.arxiv_2510_01950.exists_modes_backward_propagator_norm_sq_le` (`GalerkinVolterraBounds.lean`).

---

### 2. Formally Refuted Claims

The five results below do not hold as stated under all standing and local hypotheses of the paper and cannot be repaired by a local constant or hypothesis adjustment. Each is formally disproved under standard Lean axioms, with no unproved downstream dependents. Importantly, **neither** of the paper's two renormalization-limit conclusions in Section 5—partition function invariance (Theorem 5.1) and vanishing lattice two-point correlations as $T \to +\infty$ (Corollary 5.3)—requires these refuted bounds; both are proved directly under standard Lean axioms in `PartitionAndCovarianceDisproof.lean` and `LatticeCorrelationAsymptotics.lean`.

### 2.1 Theorem 4.6 — Finite $n$-mode martingale representation (`tex:1074–1089`)

- **Claimed statement**: Every smooth cylindrical observable $F(X) = f(X(x_1,T),\dots,X(x_n,T))$ of the solution to SPDE (2.6) admits a martingale representation driven solely by $n$ scalar coordinate Brownian motions $B^{l_1},\dots,B^{l_n}$ (`tex:1080–1088`):
  $$F(X) = E[F] + \sum_{i=1}^n \int_0^T H^F(x_{l_i}, s)\,dB^{l_i}(s), \qquad \vec{H}^F(s) = \mathbf{Q}^{-1}(\mathcal{A}^\star)^{-1} E[\vec{D}^F(s) \mid \mathcal{F}_s],$$
  where $\mathbf{Q}^{-1}$ and $\vec{D}^F(s)$ are defined in the proof of Theorem 4.6 (`tex:1119–1126`).
- **Why it fails**: In the proof (`tex:1098–1118`), starting from the infinite-mode Itô/Clark–Ocone representation $F(X) = E[F(X)] + \sum_{k=1}^\infty \int_0^T \varphi_k(s)\,dB^k(s)$ and testing against $n$ modes $e_{l_1},\dots,e_{l_n}$ only identifies those $n$ coordinates; all infinitely many remaining modes $k \notin \{l_1,\dots,l_n\}$ have nonzero projections on $\delta_{x_i}$ whenever $\sin(k\pi x_i) \ne 0$. Already at $n = 1$, $x_1 = 1/2$, $\varepsilon = 1$, $u_0 = 0$, and $f(z) = z_1$, $X(1/2,1) = \sum_{k \text{ odd}} \sqrt{2}(-1)^{(k-1)/2} X_k(1)$ depends on infinitely many independent Gaussian modes $B^1, B^3, B^5, \dots$ with strictly positive variances, so it is not equal almost surely to $E[F(X)]$ plus any stochastic integral supported on a single mode $B^{l_1}$ (testing against the odd mode $m = 2(l_1 + 1)$ in 0-based indexing yields a nonzero covariance on the left-hand side and zero on the right-hand side).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_01950.not_thm_finiteresp_clark_ocone` (`LogSobolevDisproofs.lean`).

### 2.2 Theorem 4.7 — Log-Sobolev inequality (`tex:1160–1167`)

- **Claimed statement**: Under the standing dissipative assumptions ($1 - \gamma - \varepsilon + 4K < 0$), for every cylindrical observable $F(X) = f(X(x_1,T),\dots,X(x_n,T))$,
  $$\mathrm{Ent}(F^2(X)) \le 2\,\frac{e^{(1-\gamma-\varepsilon+4K)T} - 1}{1-\gamma-\varepsilon+4K}\,\frac{n^2}{\hat{c}}\, E\Bigl[\sum_{i,j=1}^n \mathcal{K}(x_i,x_j)\nabla_i f(X)\nabla_j f(X)\Bigr].$$
- **Why it fails**: In addition to relying on the truncated $n$-mode representation of Theorem 4.6, the spatial diffusion operator $\frac{K}{4M^2}\Delta$ is omitted from the tangent-process damping rate, and the $\mathcal{H}_\rho$-norm weight $e^{2k^2\pi^2\rho}$ is dropped on the right-hand side. For $n = 1$, $x_1 = 1/2$, $\varepsilon = 1$, $\delta = 1/2$, $\gamma = 6$, $K = 1$, $T = 1$, $u_0 = 0$, and $f(z) = z_1$, we have $\hat{c} = \mathcal{K}(1/2,1/2)$, so $\mathcal{K}(x_1,x_1)/\hat{c} = 1$, making the right-hand side bounded above by $1$ uniformly in $(\rho,M)$. Meanwhile, choosing $\rho = (4N^2\pi^2)^{-1}$ and $M = 2N\pi$ makes the variance $\mathrm{Var}(X(1/2,1)) = \sum_{k\text{ odd}} 2\sigma_k^2(1) \asymp N \to +\infty$ as $N \to \infty$, while for $Z \sim \mathcal{N}(0,v)$ one has $\mathrm{Ent}(Z^2) = v\,\mathrm{Ent}_{\mathcal{N}(0,1)}(z^2) \to +\infty$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_01950.not_thm_logso_inequality` (`LogSobolevDisproofs.lean`).

### 2.3 Corollary 4.8 — Poincaré inequality (`tex:1234–1239`)

- **Claimed statement**: Under the same hypotheses,
  $$\mathrm{Var}(F(X)) \le \frac{e^{(1-\gamma-\varepsilon+4K)T} - 1}{1-\gamma-\varepsilon+4K}\,\frac{n^2}{\hat{c}}\, E\Bigl[\sum_{i,j=1}^n \mathcal{K}(x_i,x_j)\nabla_i f(X)\nabla_j f(X)\Bigr].$$
- **Why it fails**: By the same family of parameters ($n = 1$, $x_1 = 1/2$, $\varepsilon = 1$, $\delta = 1/2$, $\gamma = 6$, $K = 1$, $T = 1$, $u_0 = 0$, $f(z) = z_1$, $\rho = (4N^2\pi^2)^{-1}$, $M = 2N\pi$), the right-hand side is bounded by $\frac{1}{2}$ independently of $N$, while $\mathrm{Var}(X(1/2,1)) \ge 2 N c_1 > \frac{1}{2}$ for large $N$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_01950.not_cor_poinc_inequality` (`LogSobolevDisproofs.lean`).

### 2.4 Theorem 4.9 — Renormalized log-Sobolev inequality (`tex:1247–1266`)

- **Claimed statement**: Under the renormalization relation `(4.18)` ($K(T) = T^{-\kappa}$, $\varepsilon(T) = 1/T$, $\delta(T) = 1/T$, $\gamma = n^2\gamma^*$, $\rho(T) = 1/T$ with $\kappa > 0$, $\gamma^* > 1$, $T \ge 1$), $\mathrm{Ent}(F^2(\hat{X})) \le C(T)\sum_{j=1}^n E[|\nabla_j f(\hat{X})|^2]$, where the explicit constant $C(T)$ (`tex:1254–1257`) satisfies $\lim_{T\to+\infty} C(T) = \frac{2}{\gamma^* - 1}$.
- **Why it fails**: Theorem 4.9 fails both in the small-$T$ regime and in the asymptotic large-$T$, large-$M$, positive-$C(T)$ regime:
  1. **Small-$T$ sign failure**: For $T \ge 1$, the denominator of $C(T)$ (`Papers.arxiv_2510_01950.cRenormConst`) contains $1 - \sqrt{8\pi}\max_i \hat{C}_{x_i}/T$; at $n = 1$, $\kappa = 1$, $\gamma^* = 5$, $M = 2$, $T = 2$, $x_1 = 1/2$, and $u_0 = 0$, all standing and dissipative assumptions hold (including $\hat{c} = \mathcal{K}_{1/2}(1/2,1/2) > 0$), yet $\sqrt{8\pi}\hat{C}_{1/2} = 16 + 2\pi^2/3 > 22$, so $C(2) < 0$ (`Papers.arxiv_2510_01950.cRenormConst_neg_at_two`), whereas $\mathrm{Ent}(\hat{X}(1/2,2)^2) \ge 0$ for $f(z) = z_1$.
  2. **Large-$T$, large-$M$, positive-$C(T)$ failure**: Even restricted to arbitrarily large $T \ge T_0$, arbitrarily large $M \ge M_0$, $T > \sqrt{8\pi}\max_i \hat{C}_{x_i}$, and $C(T) > 0$, choosing $n = 1$, $x_1 = 1/2$, $\kappa = 1$, $T = 64 N^2$, $M = T$, $\gamma^* = T^{10}$, $u_0 = 0$, and $f(z) = z_1$ gives $0 < C(T) \le 12/T^{10}$, whereas comparing $\hat{X}(1/2,T)$ with the corresponding $\varepsilon = 1$ Ornstein–Uhlenbeck process via 20th-moment and Agmon estimates shows $\mathrm{Ent}(\hat{X}(1/2,T)^2) \gtrsim N / T^{10} \gg C(T)$ as $N \to \infty$.
  (The asymptotic limit $\lim_{T\to+\infty} C(T) = \frac{2}{\gamma^* - 1}$ of the formula `C(T)` itself is valid and proved in `Papers.arxiv_2510_01950.tendsto_cRenormConst`; Theorem 5.1 only adopts the parameter scaling `(4.18)` and is proved directly via Theorems 3.2 and 3.4.)
- **Lean 4 counterexamples and formalization**: `Papers.arxiv_2510_01950.not_thm_4_8_renormalized_lsi` (`LogSobolevDisproofs.lean`) and `Papers.arxiv_2510_01950.not_thm_4_8_renormalized_lsi_large_T` (`RenormalizedLSILargeTDisproof.lean`).

### 2.5 Theorem 5.2 — Two-point correlation upper bound (`tex:1445–1451`)

- **Claimed statement**: For distinct $x_1,x_2 \in (0,1)$ (with $n = 2$, so $n^4 = 2^4$),
  $$\bigl|\mathrm{Cov}(X(x_1,T), X(x_2,T))\bigr|^2 \le \left(\frac{e^{(1-\gamma-\varepsilon+4K)T} - 1}{1-\gamma-\varepsilon+4K}\right)^2\,\frac{n^4}{\hat{c}^2}\,\mathcal{K}(x_1,x_1)\mathcal{K}(x_2,x_2).$$
- **Why it fails**: Derived from the refuted two-point Poincaré inequality (Corollary 4.8 at $n = 2$), the right-hand side remains $O(1)$ whenever $|x_1 - x_2| \asymp \sqrt{\rho}$, whereas the actual Gaussian two-point covariance in the linear regime grows like $\rho^{-1/2}$ as $\rho \downarrow 0$ with $M$ large. Concretely, setting $\varepsilon = 1$, $\delta = 1/2$, $\gamma = 20$, $K = 1$, $T = 1$, $u_0 = 0$, $s = 10^{-6}$, $\rho = s^2 = 10^{-12}$, $M = \rho^{-1} = 10^{12}$, $x_1 = \frac{1}{2} - \frac{s}{2}$, and $x_2 = \frac{1}{2} + \frac{s}{2}$, the $2\times 2$ matrix $\hat{\mathcal{K}}$ satisfies $\hat{c} > 0$ and the right-hand side is strictly less than $2000$, whereas the exact Gaussian covariance satisfies $\mathrm{Cov}(X(x_1,1), X(x_2,1)) \ge 1990$ and hence $\bigl|\mathrm{Cov}(X(x_1,1), X(x_2,1))\bigr|^2 \ge 1990^2 > 2000$. (Corollary 5.3 is true and proved directly in `Papers.arxiv_2510_01950.tendsto_cov_spdeLatticeRenorm_zero`.)
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_01950.not_thm_6_3_covariance_bound` (`PartitionAndCovarianceDisproof.lean`).

## Source & Attribution

- **Title**: *The log-Sobolev inequality and correlation functions for the renormalization of 1D Ising model*
- **Author(s)**: Kaiyuan Cui, Fuzhou Gong
- **Copyright**: Copyright © 2025 Kaiyuan Cui, Fuzhou Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01950 (`arXiv:2510.01950` / `arXiv:2510.01950v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module & Source Correspondence (`arXiv:2510.01950v1`)

| Module | Paper Section & Results | Key Declarations (`namespace Papers.arxiv_2510_01950`) |
|:--- |:--- |:--- |
| `Model.lean` | §2.1–2.2 (Eqs. (2.3), (2.4), (2.5)) | `StateSpace`, `sineBasis`, `dirichletEig`, `uPotential`, `drift`, `deriv_uPotential_eq`, `deriv_uPotential_piecewise_of_delta_le_one`, `not_deriv_uPotential_piecewise_at_two`, `rhoM`, `rhoTilde`, `kKernel`, `qHalfOp`, `qOp`, `InCameronMartinSpace`, `kHatMatrix`, `cHat`, `IsModelRegime` |
| `KernelIdentities.lean` | §2.2 Lemma 2.1 (Eqs. (2.7), (2.11), (2.13)) | `rhoTilde_eq_theta_diff`, `rhoTilde_eq_tsum_sine`, `qHalfOp_eq_integral_rhoTilde`, `kKernel_eq_tsum_sine`, `kKernel_eq_rhoTilde_two_mul`, `kKernel_eq_theta_sum` |
| `KernelAsymptotics.lean` | §2.2 Lemma 2.1 (Eq. (2.8)) & Appendix B | `abs_rhoTilde_le`, `abs_kKernel_le`, `tendsto_sqrt_mul_rhoTilde_self`, `tendsto_sqrt_mul_kKernel_self` |
| `KernelBounds.lean` | §2.2 Lemma 2.2 | `cHat_le_diag`, `gershgorin_le_cHat`, `not_lem_lowerbound_forall_i`, `abs_kKernel_le_sharp` |
| `GershgorinMatrixBounds.lean` | §2.2 Lemma 2.2 (Eq. (2.12)), §4.2 (diagonal/Rayleigh bounds) | `cSelfConst`, `abs_sqrt_mul_kKernel_self_sub_one_le`, `cHatBound`, `cHatBoundMax`, `gershgorin_cHat_ge_sub_cHatBound`, `tendsto_sqrt_mul_cHat`, `kHatMatrix_rayleigh_uplower`, `not_lem_lowerbound_literal`, `not_lem_lowerbound_literal_forall` |
| `TraceAndGronwallBounds.lean` | §2.2 Lemma 2.3 (Eq. (2.16)), §3 Lemma 3.1 | `trQ_le`, `trQ_le_rpow_three_fourths`, `trQ_ge_of_mem_Ioo`, `qPartialHalfVec_L2_normSq`, `tsum_qPartialHalfVec_L2_normSq`, `qPartialHalfNormSq_le`, `not_qPartialHalfNormSq_half_eq`, `gronwall_le_add_integral_exp` |
| `SPDESolution.lean` | §2.1 (SPDEs (2.2), (2.6)) | `not_rhoM_neg_self_eq_zero`, `rhoMRepaired`, `spdeSemigroup`, `spdeDriftOp`, `wRho`, `spdeStocConv`, `spdeMildSol`, `existsUnique_isMildSemilinearSolution_spde`, `repr_spdeMildSol_one`, `hasLaw_repr_spdeMildSol_one` |
| `SPDEMomentBounds.lean` | §3 Theorem 3.2 | `spdeLieTrotter`, `tendsto_spdeLieTrotter`, `memLp_and_integral_norm_sq_spdeMildSol_le_c2`, `integral_norm_sq_spdeMildSol_le`, `norm_spdeMildSol_sub_linear_sq_le` |
| `SPDESpatialRegularity.lean` | §3 Spectral & Sobolev regularity | `IsCompactlySupportedSmooth01`, `toStateSpaceOfCont`, `IsSmoothDirichletState`, `sineSeriesEval`, `contDiff_and_iterate_deriv_sineSeriesEval`, `integral_deriv_sineSeriesEval_sq` |
| `SPDEWeakDeriv.lean` | §3 Theorem 3.3 (Eq. (3.1)) | `isSmoothDirichletState_spdeMildSol`, `spdePointwise`, `wPartialRho`, `spdePointwise_deriv_weak_spde`, `ae_spdePointwise_deriv_weak_spde` |
| `SPDEDerivMoments.lean` | §3 Theorem 3.4 | `r1Bound`, `integral_deriv_spdePointwise_sq_and_pow_four_le`, `integral_deriv_spdePointwise_sq_le`, `integral_deriv_spdePointwise_pow_four_le`, `not_thm_diffestima_without_c2_nonpos` |
| `CylindricalAndPullback.lean` | §4 Def. 4.1 (Eq. (4.2)), Def. 4.2, Lemma 4.3 | `cylFun`, `cylPartialDeriv`, `hasDerivAt_cylFunAtTime`, `kKernelState`, `cameronMartinInner_reproducing`, `integral_cameronMartinNormSq_cylGrad`, `tangentMode`, `pullback_formula_perturbation`, `not_inCameronMartinSpace_drift_deriv_mul_mode` |
| `VariationalIBP.lean` | §4.1 Theorem 4.4 ($\varepsilon = 1$) | `integration_by_parts_spde_one` |
| `GalerkinVolterraBounds.lean` | §4.1 Lemma 4.5 (Eqs. (4.8), (4.9)) | `galerkinDriftMatrix`, `isSymm_galerkinDriftMatrix`, `volterraOp`, `volterraInvOp`, `volterraInvOp_condExp_duality`, `exists_modes_backward_propagator_norm_sq_le` |
| `LogSobolevDisproofs.lean` | §4.1–4.2 Thm. 4.6, Thm. 4.7, Cor. 4.8, Thm. 4.9 | `exists_joint_standing_hypotheses`, `cRenormConst`, `tendsto_cRenormConst`, `hasLaw_spdePointwise_one_zero`, `covariance_spdePointwise_one_zero`, `not_thm_finiteresp_clark_ocone`, `not_thm_logso_inequality`, `not_cor_poinc_inequality`, `not_thm_4_8_renormalized_lsi` |
| `RenormalizedLSILargeTDisproof.lean` | §4.2 Thm. 4.9 (large-$T$/large-$M$/positive-$C(T)$ regime) | `not_thm_4_8_renormalized_lsi_large_T` |
| `PartitionAndCovarianceDisproof.lean` | §5.1 Theorem 5.1, §5.2 Theorem 5.2 | `isingHamiltonian`, `isingHamiltonian_eq_discreteGrad`, `continuumAction`, `renormPartitionFun`, `exists_renorm_free_energy_eq_one_of_dissipative`, `exists_renorm_partition_invariant`, `not_thm_6_3_covariance_bound` |
| `LatticeCorrelationAsymptotics.lean` | §5.2 Corollary 5.3 & Remark 5.4 | `spdeLatticeRenorm`, `tendsto_cov_spdeLatticeRenorm_zero` |
