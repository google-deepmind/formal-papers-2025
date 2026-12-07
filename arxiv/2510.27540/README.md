# Linear Convergence and Error Bounds for Optimization Without Strong Convexity (`arXiv:2510.27540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records mathematical statement discrepancies identified while formalizing Kira van Treek, Javier F. Peña, Juan C. Vera, and Luis F. Zuluaga, *Linear Convergence and Error Bounds for Optimization Without Strong Convexity*, `arXiv:2510.27540v1` (2025-10-31; compiled source `LC_EB_PLQ_arXiv.tex`), together with compiling counterexamples and amended statements under standard Lean axioms.

---

### 1. Reciprocal Smoothness Modulus in Example 2

- **Source location**: Section 1, Example 2, `LC_EB_PLQ_arXiv.tex` lines 221–227 (`arXiv:2510.27540v1`).
- **Source statement**: For a convex differentiable function $f$, Example 2 asserts that co-coercivity $(x - y)^\top (\nabla f(x) - \nabla f(y)) \ge \frac{\lambda}{2}\|\nabla f(x) - \nabla f(y)\|^2$ is equivalent to $f$ being $\frac{\lambda}{2}$-smooth, and that $\alpha$-averagedness of $F_{GD}(x) = x - \lambda\nabla f(x)$ is equivalent to $f$ being $\frac{\lambda}{2\alpha}$-smooth.
- **Note**: By the Baillon–Haddad theorem, co-coercivity with constant $c > 0$ corresponds to $L$-smoothness with the *reciprocal* constant $L = 1/c$. Thus nonexpansiveness of $F_{GD}$ corresponds to $\frac{2}{\lambda}$-smoothness (not $\frac{\lambda}{2}$), and $\alpha$-averagedness of $F_{GD}$ corresponds to $\frac{2\alpha}{\lambda}$-smoothness (not $\frac{\lambda}{2\alpha}$).
- **Counterexample (`ErrataExamples.lean`)**: For $f_1(x) = \|x\|^2$ on $\mathbb{R}^1$ (`errataGradFun`) and $\lambda = 4$, $\nabla f_1(x) = 2x$ is $(\lambda/2)$-Lipschitz with $\lambda/2 = 2$ (`lipschitzWith_gradient_errataGradFun`), yet $F_{GD}(x) = -7x$ is neither nonexpansive (`not_isNonexpansive_gdOp_errataGradFun`) nor $(1/2)$-averaged (`not_isAveragedOp_gdOp_errataGradFun`).
- **Amended formalization (`Equivalence.lean`)**: `isNonexpansive_gdOp_iff_lipschitzWith` and `isAveragedOp_gdOp_iff_lipschitzWith` prove the exact characterizations with constants $2/\lambda$ and $2\alpha/\lambda$.

---

### 2. Nonsmooth Reverse Inclusion in Section 4.1.1 (Douglas–Rachford Fixed-Point Display) and Lemma 2(2)

- **Source location**: Section 4.1.1 (Douglas–Rachford fixed-point display, lines 651–654) and Section 4.1.4 (Lemma 2(2), line 771) of `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`).
- **Source statement**: Both displays assert equality
  $$\mathcal{F}_{F_{DR}} = \mathcal{F}_{F_{PR}} = \{y \in \mathbb{R}^n : 0 \in \partial f(\mathrm{prox}_{\gamma f}(y)) + \partial g(\mathrm{prox}_{\gamma f}(y))\}.$$
- **Note**: The forward inclusion $\subseteq$ always holds, and the primal-image identity $\mathrm{prox}_{\gamma f}(\mathcal{F}_{F_{DR}}) = \{x : 0 \in \partial f(x) + \partial g(x)\}$ always holds, but the reverse inclusion at fixed-point level requires $\partial f$ to be single-valued (or a consistent selection $\gamma^{-1}(y - x) \in \partial f(x) \cap (-\partial g(x))$). For general nonsmooth $f \in \Gamma_0$, multiple subgradients at $x = \mathrm{prox}_{\gamma f}(y)$ can give $0 \in \partial f(x) + \partial g(x)$ without $y - x \in -\gamma \partial g(x)$.
- **Counterexample (`ProximalSplitting.lean`)**: `exists_not_mem_fixSet_drOp_of_zero_mem_subdifferential_sum` proves for $f(x) = \|x\|$ and $g(x) = 0$ on $\mathbb{R}^1$ ($\gamma = 1$, $\alpha = 1/2$) that $y = 1$ satisfies $\mathrm{prox}_f(1) = 0$ and $0 \in \partial f(0) + \partial g(0) = [-1, 1]$, yet $F_{DR}(1) = 0 \ne 1$, so $y \notin \mathcal{F}_{F_{DR}}$.
- **Amended formalization (`ProximalSplitting.lean`)**: Exact membership characterization (`mem_fixSet_drOp_iff`), general inclusion (`fixSet_drOp_subset_zero_mem_subdifferential_sum`), equality when $\partial f$ is everywhere a subsingleton (`fixSet_drOp_eq_zero_mem_subdifferential_sum`), and primal-image equality (`proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum`, `proxOp_image_fixSet_drOp_eq_isMinOn_add`).

---

### 3. ADMM Primal Projection Scaling and Inclusion in Section 4.1.3 and Lemma 2(3)

- **Source location**: Section 4.1.3 (display at lines 740–749) and Section 4.1.4 (Lemma 2(3), lines 772–785) of `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`).
- **Source statement**: The ADMM fixed-point characterizations write $\mathrm{prox}_{\gamma \tilde{f}}(w)$ (and an unbound variable $y$ inside the set specification at line 773) as the primal variable corresponding to $w \in \mathcal{F}_{F_{ADMM}}$, as well as the set equality $\mathcal{F}_{F_{ADMM}} = \{w : 0 \in \partial\tilde{f}(\dots) + \partial\tilde{g}(\dots)\}$.
- **Note**:
  1. By the primal ADMM–DR reduction in Section 4.1.3 (line 731) with $\rho = \gamma^{-1}$, $w \in \mathcal{F}_{F_{ADMM}}$ iff $\gamma^{-1} w \in \mathcal{F}_{F_{DR}^{\tilde{f},\tilde{g},\gamma^{-1},1/2}}$, so the corresponding primal consensus value is $\mathrm{prox}_{\gamma^{-1}\tilde{f}}(\gamma^{-1} w)$ rather than $\mathrm{prox}_{\gamma\tilde{f}}(w)$.
  2. As in Note 2, the fixed-point subdifferential sum equality holds only forward ($\subseteq$) in general, or as equality when $\partial\tilde{f}$ is a singleton or after applying $\mathrm{prox}_{\gamma^{-1}\tilde{f}}(\gamma^{-1} \cdot)$.
- **Counterexample (`PLQErrataExamples.lean`)**: `not_isMinOn_proxOp_admmPrimalTildeF_unscaled` constructs $f(x) = x_0^2$, $g(y) = -2y_0$, $A = -1$, $B = 1$, $c = 0$, and $\gamma = 2$ on $\mathbb{R}^1$: here $w = 4 \in \mathcal{F}_{F_{ADMM}}$, yet the unscaled evaluation $\mathrm{prox}_{2\tilde{f}}(4) = 4/5$ is not constrained-optimal, whereas $\mathrm{prox}_{2^{-1}\tilde{f}}(2^{-1}\cdot 4) = 1$ yields the unique constrained minimizer $(1, 1)$.
- **Amended formalization (`ProximalSplitting.lean`)**: `mem_fixSet_admmOp_iff`, `fixSet_admmOp_subset_zero_mem_subdifferential_sum`, `fixSet_admmOp_eq_zero_mem_subdifferential_sum`, `scaled_proxOp_image_fixSet_admmOp_eq_zero_mem_subdifferential_sum`, and `admm_opt_eq_of_fixSet_admmOp`.

---

### 4. Strong Convexity Without Smoothness in Proposition 5(ii)

- **Source location**: Section 4.2, Proposition 5(ii), `LC_EB_PLQ_arXiv.tex` lines 819–826 (`arXiv:2510.27540v1`).
- **Source statement**: Proposition 5(ii) states that for $F \in \{F_{GD}, F_{GP}, F_{PG}\}$, if $f$ is differentiable and *either* $\mu$-strongly convex ($\mu > 0$) *or* $L$-smooth ($L > 0$), then $F$ satisfies the local error-bound condition and converges linearly; its proof (line 825) asserts that $\mu$-strong convexity with $0 < \lambda < 2/\mu$ makes $F_{GD}$ $\frac{\lambda\mu}{2}$-averaged.
- **Note**: Strong convexity gives co-coercivity in the *reverse* direction ($\langle \nabla f(x) - \nabla f(y), x - y\rangle \ge \mu\|x - y\|^2$), which does not bound $\|\nabla f(x) - \nabla f(y)\| / \|x - y\|$ above. Without global $L$-Lipschitz smoothness of $\nabla f$, $F_{GD}$ need not be nonexpansive or averaged for any $\lambda > 0$.
- **Counterexample (`ErrataExamples.lean`)**: `errataQuarticFun` defines $f_2(x) = \frac{1}{2}x_0^2 + x_0^4$ on $\mathbb{R}^1$ and proves $f_2$ is $1$-strongly convex (`strongConvexOn_errataQuarticFun`), $\nabla f_2$ is not globally Lipschitz (`not_exists_lipschitzWith_gradient_errataQuarticFun`), and for $\lambda = 1 \in (0, 2/\mu)$, $F_{GD}(x) = -4x_0^3$ is neither nonexpansive (`not_isNonexpansive_gdOp_errataQuarticFun`) nor $(1/2)$-averaged (`not_isAveragedOp_gdOp_errataQuarticFun`).
- **Amended formalization (`Equivalence.lean`, `PLQOptimization.lean`)**: `linconv_gdOp_of_isPLQ`, `linconv_gpOp_of_isPLQ`, and `linconv_pgOp_of_isPLQ` prove Proposition 5(ii) under the global $L$-smoothness hypothesis $0 < \lambda < 2/L$.

---

### 5. Quadratic Optimization Optimal-Solution Existence and Singular PSD Rates (Section 4.4)

- **Source location**: Section 4.4 (quadratic optimization model at line 967), Theorem 7 (lines 1005–1023), Remark 1 (lines 1025–1034), and Lemma 4(ii) (lines 1043–1045) of `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`).
- **Source statement**: Section 4.4 assumes $Q \succeq 0$ nonzero and states at line 967 and Theorem 7 (line 1006) that feasibility ($X = \{x : Ax \le b\} \ne \emptyset$) implies existence of a solution, and further states Lemma 4(ii) ($G_J^{-1}(0) \subseteq P_J$) and the $\kappa^+(Q)$-only bounds
  $$K_{F_{DR}} \le \frac{1}{2\alpha}\frac{1+\gamma_0}{(1-\gamma_0)\gamma_0}(\kappa^+(Q) - \gamma_0), \qquad K_{F_{DR}} \le \frac{3}{\alpha}\kappa^+(Q) \quad (\gamma_0 = \tfrac{1}{2})$$
  (and corresponding $\rho_{F_{DR}}$ / ADMM bounds) without requiring $Q \succ 0$.
- **Discrepancies**:
  1. **Feasibility without boundedness**: When $Q \succeq 0$ is singular ($Q \ne 0$), a nonempty feasible polyhedron $X$ need not admit a minimizer of $\frac{1}{2}x^\top Q x + c^\top x$, in which case $\mathcal{F}_{F_{DR}} = \emptyset$ and the DR iterates diverge.
  2. **Failure of Lemma 4(ii) and $\kappa^+(Q)$-only bounds for singular PSD $Q$**: Even when $Q \succeq 0$ ($Q \ne 0$), the QP has a unique minimizer, and $\mathcal{F}_{F_{DR}}$ is a singleton, Lemma 4(i) yields only $\ker(M_J) \subseteq \ker(Q) \cap \ker(A_J)$, not $\ker(M_J) = \{0\}$; in particular, at $J = \emptyset$ ($\ker(A_\emptyset) = \mathbb{R}^n$), $w_0 + \ker(M_\emptyset) = w_0 + \ker(Q)$ need not be contained in $P_\emptyset = X$ (contrary to line 1079, where the proof overlooks the boundary of $P_\emptyset = X$ for translations in $\ker(Q)$). Thus $G_\emptyset^{-1}(0) \subseteq P_\emptyset$ in Lemma 4(ii) fails, and the error-bound constant depends on the constraint conditioning of $X$ rather than $\kappa^+(Q)$ alone.
- **Counterexamples (`ErrataExamples.lean`)**:
  1. *Unbounded feasible PSD QP* (Section 3 of `ErrataExamples.lean`): $Q = \mathrm{diag}(1, 0)$, $c = (0, -1)^\top$, $X = \mathbb{R}_+^2$, $\gamma = 1/2$, $\alpha = 1/2$ satisfies $X \ne \emptyset$ and $\gamma\lambda_{\max}(Q) = 1/2 < 1$, yet `errataQPObj_unboundedBelow`, `not_exists_isMinOn_errataQPObj`, `fixSet_errataQPDrOp_eq_empty`, and `not_tendsto_iterate_errataQPDrOp_zero` prove no optimal solution exists, $\mathcal{F}_{F_{DR}} = \emptyset$, and $F_{DR}^k(0)$ diverges.
  2. *Singular PSD QP with unique minimizer violating Lemma 4(ii) and Theorem 7 / Remark 1 bounds* (Section 4 of `ErrataExamples.lean`): $Q = \mathrm{diag}(0, 1)$ ($\kappa^+(Q) = 1$), $A = \begin{pmatrix} 1 & 10 \\ -1 & 0 \end{pmatrix}$, $b = 0$, $c = 0$, $\gamma = 1/2$ ($\gamma_0 = 1/2$) has unique minimizer $0 \in X$ (`eq_zero_of_mem_errata2FeasibleSet_isMinOn`) and $\mathcal{F}_{F_{DR}} = \{0\}$ (`fixSet_errata2DrOp_eq_singleton_zero`), yet `not_subset_errata2GEmpty_preimage_zero` proves $G_\emptyset^{-1}(0) \not\subseteq P_\emptyset$, `not_hasLocalErrorBound_errata2DrOp` refutes both $3/(2\alpha)$ and $3/\alpha$ for every $\alpha \in (0, 1)$ and $R > 0$, and `not_hasLinearConvergenceOn_errata2AdmmDrOp` refutes both $\rho = 17/18$ and $\rho = 71/72$ for ADMM for every $R > 0$.
- **Amended formalization (`QuadraticSpectra.lean`, `QuadraticProgramming.lean`)**:
  - `lem_subGzP_QP_part1` proves Lemma 4(i) for arbitrary PSD $Q$.
  - `thm_QP_psd_of_exists_isMinOn` proves qualitative local error bounds and linear convergence for any PSD $Q$ whenever an optimal solution exists.
  - `lem_subGzP_QP_part2_of_posDef`, `exists_isMinOn_qpObj_of_posDef`, `fixSet_qpDrOp_eq_singleton_of_posDef`, `hoffmanConst_qpPieceAffineOp_le_of_posDef`, `thm_QP_drOp`, `thm_QP_admm`, and `thm_QP_remark` prove Lemma 4(ii), optimal-solution existence, and all quantitative $\kappa^+(Q)$-only bounds of Theorem 7 and Remark 1 under `Q.PosDef`.

---

### 6. Dual Update Scaling and Dual DR Correspondence in Algorithm 2

- **Source location**: Section 4.1.3 (lines 680–681), Algorithm 2 (lines 683–695), and lines 709–712 of `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`).
- **Source statement**: Line 680 describes Algorithm 2 as the *scaled dual variable* ADMM algorithm (`boyd2011distributed`, Sec. 3.1.1), while lines 689–691 write
  $$\begin{aligned}
  x_{k+1} &:= \arg\min_{x \in \mathbb{R}^{n_1}} \left(f(x) + w_k^\top (Ax + By_k - c) + \tfrac{\rho}{2}\|Ax + By_k - c\|^2\right), \\
  y_{k+1} &:= \arg\min_{y \in \mathbb{R}^{n_2}} \left(g(y) + w_k^\top (Ax_{k+1} + By - c) + \tfrac{\rho}{2}\|Ax_{k+1} + By - c\|^2\right), \\
  w_{k+1} &:= w_k + Ax_{k+1} + By_{k+1} - c,
  \end{aligned}$$
  and lines 709–712 state that Algorithm 2 with parameter $\rho$ is equivalent to Douglas–Rachford on the Fenchel dual problem $\hat{f} + \hat{g}$ (Section 4.1.3) with $\alpha = \frac{1}{2}$ and $\gamma = 1/\rho$.
- **Discrepancies**:
  1. Algorithm 2 mixes the *unscaled* augmented Lagrangian subproblems (lines 689–690, carrying $w_k^\top (Ax + By - c)$ rather than $\rho u_k^\top (Ax + By - c)$) with the *scaled* dual update (line 691, omitting the factor $\rho$). For $\rho \ne 1$, the verbatim dual update breaks the $y$-optimality invariant $-B^\top w_{k+1} \in \partial g(y_{k+1})$ and fails to match the dual Douglas–Rachford iteration.
  2. Under the unscaled augmented Lagrangian subproblems (lines 689–690) paired with the unscaled dual update $w_{k+1} = w_k + \rho(Ax_{k+1} + By_{k+1} - c)$, the auxiliary dual variable $v_k := w_k - \rho B y_k$ evolves by one step of Douglas–Rachford on $(\hat{g}, \hat{f})$ with step size $\rho$ and $\alpha = \frac{1}{2}$, i.e., $v_{k+1} = F_{DR}^{\hat{g}, \hat{f}, \rho, 1/2}(v_k)$ (not step size $1/\rho$ and not operator order $(\hat{f}, \hat{g})$). From the $F_{ADMM}$ operator definition in Section 4.1.3 onward, the paper defines $F_{ADMM} := F_{DR}^{\hat{f}, \hat{g}, \gamma, 1/2}$ with $\gamma = 1/\rho_{\text{primal}}$, which reduces consistently to the primal ADMM–DR formulation in Section 4.1.3 and underpins `thm_LP_admm` and `thm_QP_admm`.
- **Counterexample (`PLQErrataExamples.lean`)**: `errata6_algoADMM_dualStep_mismatch` takes $f(x) = \frac{1}{2}x_0^2$, $g(y) = \frac{1}{2}y_0^2$, $A = B = c = 1$, $\rho = 3$, $y_0 = 0$, $w_0 = 0$ on $\mathbb{R}^1$ ($x_1 = 3/4$, $y_1 = 3/16$). The verbatim update $w_1^{\mathrm{bad}} = -1/16$ violates $-B^\top w_1^{\mathrm{bad}} \in \partial g(y_1)$ and differs from $F_{DR}^{\hat{f}, \hat{g}, 1/3, 1/2}(0) = -1/8$ and $F_{DR}^{\hat{g}, \hat{f}, 3, 1/2}(0) = -3/4$ (both directly and after subtracting $B y_1$ or $\rho B y_1$); the unscaled update $w_1 = -3/16$ satisfies $-B^\top w_1 \in \partial g(y_1)$ and $w_1 - \rho B y_1 = -3/4 = F_{DR}^{\hat{g}, \hat{f}, 3, 1/2}(w_0 - \rho B y_0)$, which still differs from $F_{DR}^{\hat{f}, \hat{g}, 1/3, 1/2}(0) = -1/8$.
- **Amended formalization (`PLQOptimization.lean`)**: `unscaledAdmmStep_iff_drOp_dual` and `unscaledAdmmStep_eq_drOp_dual` prove exact step equivalence and invariant propagation for unscaled ADMM with dual update $w_{k+1} = w_k + \rho(Ax_{k+1} + By_{k+1} - c)$ under $F_{DR}^{\hat{g}, \hat{f}, \rho, 1/2}$.

---

### 7. Proximal-Gradient Step-Size Condition ($\lambda = \gamma$) in Lemma 2(5) and Proposition 5(ii)

- **Source location**: Table 1 (line 173), Lemma 2(5) (line 790), and Proposition 5(ii) (lines 819–821) of `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`).
- **Source statement**: Table 1 defines $F_{PG}(x) := \mathrm{prox}_{\gamma g}(x - \lambda\nabla f(x))$ with independent step sizes $\lambda, \gamma > 0$. Lemma 2(5) states $\mathcal{F}_{F_{PG}} = \{x \in \mathbb{R}^n : 0 \in \nabla f(x) + \partial g(x)\} = \arg\min_{x \in \mathbb{R}^n} (f(x) + g(x))$ and Proposition 5(ii) claims linear convergence to an optimal solution, without stating $\lambda = \gamma$.
- **Note**: By the proximal-subdifferential characterization in Section 4.1, $x = \mathrm{prox}_{\gamma g}(x - \lambda\nabla f(x)) \iff \gamma^{-1}((x - \lambda\nabla f(x)) - x) \in \partial g(x) \iff -\frac{\lambda}{\gamma}\nabla f(x) \in \partial g(x)$. For $\lambda \ne \gamma$, fixed points solve $0 \in \frac{\lambda}{\gamma}\nabla f(x) + \partial g(x)$ rather than $0 \in \nabla f(x) + \partial g(x)$, so $\mathcal{F}_{F_{PG}} \ne \arg\min(f + g)$ in general unless $\lambda = \gamma$.
- **Counterexample (`PLQErrataExamples.lean`)**: `errata7_pgOp_fixSet_ne_isMinOn` sets $f(x) = \frac{1}{2}x_0^2$ (`errataPgF`: $1$-smooth, PLQ), $g(x) = -x_0$ (`errataPgG`: $\Gamma_0$, PLQ), $\lambda = 1 \in (0, 2/1)$, and $\gamma = 2$ on $\mathbb{R}^1$, proving $(2) \in \mathcal{F}_{F_{PG}}$ while $0 \notin \nabla f(2) + \partial g(2)$, $(2) \notin \arg\min(f + g)$, and the unique minimizer $(1) \notin \mathcal{F}_{F_{PG}}$.
- **Amended formalization (`ProximalSplitting.lean`, `PLQOptimization.lean`)**: `fixSet_pgOp_eq_neg_smul_gradient_mem_subdifferential` characterizes general $\lambda, \gamma > 0$; `fixSet_pgOp_eq_isMinOn_add` establishes optimality under `(hlam : lam = γ)`; and `linconv_pgOp_of_isPLQ` yields $-\frac{\lambda}{\gamma}\nabla f(\bar{x}) \in \partial g(\bar{x})$ generally and `IsMinOn (f + g)` whenever $\lambda = \gamma$.

---

### 8. Omitted Existence and ADMM Dual-Finiteness Hypotheses in Proposition 5

- **Source location**: Section 4.2, Proposition 5, `LC_EB_PLQ_arXiv.tex` lines 813–822 (`arXiv:2510.27540v1`) (which also writes $A, B \in \mathbb{R}^{n \times m}$ at line 815 rather than $A \in \mathbb{R}^{m \times n_1}$, $B \in \mathbb{R}^{m \times n_2}$).
- **Source statement**: Proposition 5 asserts local error bounds and linear convergence for $F_{prox}, F_{DR}, F_{ADMM}$ and $F_{GD}, F_{GP}, F_{PG}$ without explicitly assuming $\mathcal{F}_F \ne \emptyset$, $S \ne \emptyset$ for $F_{GP}$, or ADMM dual-domain finiteness ($\exists y, \hat{f}(y) < \infty$ and $\exists y, \hat{g}(y) < \infty$, needed for Rockafellar–Wets Prop. 11.32(b) to yield proper $\tilde{f}, \tilde{g} \in \Gamma_0$).
- **Discrepancies**:
  1. A PLQ $\Gamma_0$ (and $L$-smooth) objective need not have a minimizer or fixed point; when $\mathcal{F}_F = \emptyset$, iterates diverge and non-totalized error-bound / linear-convergence statements fail.
  2. For $F_{GP}$, a convex polyhedron $S$ may be empty unless $S \ne \emptyset$ is assumed.
  3. Without $\exists y, \hat{f}(y) < \infty$ and $\exists y, \hat{g}(y) < \infty$, the primal infimal projection $\tilde{f}(w) = \inf_{c - Ax = w} f(x)$ can take $-\infty$, violating $\tilde{f} \in \Gamma_0$ and `IsPLQFunction`.
- **Counterexamples (`PLQErrataExamples.lean`)**:
  1. `errata8_prop5_empty_fixSet_and_divergent` proves that $f(x) = x_0$ on $\mathbb{R}^1$ (`errataLinearObj`, `errataLinearObjE`) is $\Gamma_0$, PLQ, and $1$-smooth with $\lambda = 1 \in (0, 2/1)$ and $\gamma = 1 > 0$, yet $\mathcal{F}_{F_{prox}} = \mathcal{F}_{F_{GD}} = \emptyset$ and iterates diverge from $0$.
  2. `errata8_empty_convex_polyhedron` witnesses `TauCeti.IsConvexPolyhedron (∅ : Set (Euc 1))`.
  3. `errata8_admm_dual_top_and_primal_bot` proves that $f(x) = -x_0$ (`errataPgG`: $\Gamma_0$ and PLQ), $A = 0$, $c = 0$ satisfy $\hat{f}(y) = \top$ for all $y$ and $\tilde{f}(0) = \bot$, violating `InGamma0` and `IsPLQFunction` for $\tilde{f}$.
- **Amended formalization (`PLQOptimization.lean`)**: `linconv_proxOp_of_isPLQ`, `linconv_drOp_of_isPLQ`, `linconv_admmOp_of_isPLQ`, `linconv_admmOp_of_primal`, `linconv_gdOp_of_isPLQ`, `linconv_gpOp_of_isPLQ`, and `linconv_pgOp_of_isPLQ` explicitly include `(hfix : (fixSet ...).Nonempty)` alongside `S.Nonempty`, ADMM dual-finiteness hypotheses, $L$-smoothness, and normalized $A \in \mathbb{R}^{m \times n_1}, B \in \mathbb{R}^{m \times n_2}$.

## Source & Attribution

- **Title**: *Linear Convergence and Error Bounds for Optimization Without Strong Convexity*
- **Author(s)**: Kira van Treek, Javier F. Peña, Juan C. Vera, Luis F. Zuluaga
- **Copyright**: Copyright © 2025 Kira van Treek, Javier F. Peña, Juan C. Vera, Luis F. Zuluaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27540 (`arXiv:2510.27540v1`, posted 2025-10-31); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `LC_EB_PLQ_arXiv.tex`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_2510_27540`, use zero `sorry`s, and compile strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms. Every formalizable definition, example, algorithm, lemma, proposition, theorem, corollary, and remark in the compiled manuscript `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`) is formalized on canonical shared Euclidean, averaged-operator, convex-polyhedral, variational-analytic, subdifferential, and singular-value/pseudoinverse carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Eight compiled statement discrepancies were identified during formalization (documented in [Formalization Notes](#formalization-notes) with compiling counterexamples in [`ErrataExamples.lean`](Papers/arxiv_2510_27540/ErrataExamples.lean), [`PLQErrataExamples.lean`](Papers/arxiv_2510_27540/PLQErrataExamples.lean), and [`ProximalSplitting.lean`](Papers/arxiv_2510_27540/ProximalSplitting.lean), together with proved adjusted formulations under exact hypotheses). The non-theorem outlook remarks in Section 5 regarding plug-and-play image denoisers are external literature commentary rather than proved results of the paper and are outside formalization scope.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2510_27540/Defs.lean) | Core definitions (`Euc`, `fixSet`, `IsNonexpansive`, `IsAveragedOp`, `HasLocalErrorBound`, `HasLinearConvergenceOn`, `tightLinearRate`, `tightErrorBoundConst`, `IsCompatiblePolyhedralCollection`, `piecewiseAffineOp`, `IsPiecewiseAffine`, `relHoffmanConst`, `hoffmanConst`, splitting operators, `IsPLQFunction`, `IsPLFunction`) and `@[simp]`/`_def`/`_iff` APIs |
| [`Equivalence.lean`](Papers/arxiv_2510_27540/Equivalence.lean) | Sections 1–2: gradient-descent averaging, averaged $O(1/\sqrt{k})$ sublinear convergence, local error-bound vs. linear-convergence equivalence, two-sided tight rate bounds, and tightness examples |
| [`PiecewiseLinear.lean`](Papers/arxiv_2510_27540/PiecewiseLinear.lean) | Section 3: nonnegativity/finiteness of relative Hoffman constants and local error bounds for piecewise affine operators (Theorem 4) |
| [`PolyhedralGeometry.lean`](Papers/arxiv_2510_27540/PolyhedralGeometry.lean) | Fourier–Motzkin elimination, polyhedral image/sum closures, PLQ lower semicontinuity and $\Gamma_0$ membership, Frank–Wolfe quadratic attainment, and subdifferential attainment |
| [`ProximalSplitting.lean`](Papers/arxiv_2510_27540/ProximalSplitting.lean) | Section 4.1: Moreau decomposition, proximal/reflector nonexpansiveness and averagedness, dual/primal ADMM reductions, and fixed-point-to-optimality relations (Lemma 2, items 1–6) |
| [`PLQGeometry.lean`](Papers/arxiv_2510_27540/PLQGeometry.lean) | Polyhedral chamber decompositions establishing piecewise affineness of PLQ gradients, proximal/reflector operators, projections, Fenchel conjugates, and affine precompositions/tiltings |
| [`PLQOptimization.lean`](Papers/arxiv_2510_27540/PLQOptimization.lean) | Algorithm 1 (DR), Algorithm 2 (ADMM) unscaled step equivalence, $\Gamma_0$/PLQ preservation for ADMM primal infimal projections, and Section 4.2 convergence (Proposition 5) across all six PLQ algorithms |
| [`LinearProgramming.lean`](Papers/arxiv_2510_27540/LinearProgramming.lean) | Section 4.3: normal-cone chambers $P_J$, Moore–Penrose projections $\Pi_J$, Lemma 3, and Theorem 6 data-independent DR and ADMM convergence bounds |
| [`QuadraticSpectra.lean`](Papers/arxiv_2510_27540/QuadraticSpectra.lean) | Section 4.4 (Part I): quadratic objective, `qpDrOp` chamber decomposition, spectral invariants (`qpLamMax`, `qpLamMinPos`, `qpCond`), spectral norm bounds, and Lemma 4 |
| [`QuadraticProgramming.lean`](Papers/arxiv_2510_27540/QuadraticProgramming.lean) | Section 4.4 (Part II): general PSD QP convergence (`thm_QP_psd_of_exists_isMinOn`), positive-definite attainment/uniqueness, chamber Hoffman bounds, Theorem 7, and Remark 1 ($\gamma_0 = 1/2$) |
| [`ErrataExamples.lean`](Papers/arxiv_2510_27540/ErrataExamples.lean) | Compiling Euclidean counterexamples to smoothness and PSD quadratic optimization discrepancies documented in [Formalization Notes](#formalization-notes) |
| [`PLQErrataExamples.lean`](Papers/arxiv_2510_27540/PLQErrataExamples.lean) | Compiling Euclidean counterexamples to ADMM scaling/dual-update, proximal-gradient ($\lambda \ne \gamma$), and Proposition 5 nonemptiness/dual-finiteness discrepancies documented in [Formalization Notes](#formalization-notes) |

## Source Result Coverage

Note on LaTeX numbering in `LC_EB_PLQ_arXiv.tex`: `proposition` shares the `theorem` counter (`\newtheorem{proposition}[theorem]{Proposition}`), while `lemma`, `corollary`, `definition`, `example`, `algorithm`, and `remark` have separate counters.

| Compiled Source Item | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1: nonexpansive operators, averaged operators, and local error-bound condition | `IsNonexpansive`, `IsAveragedOp`, `fixSet_eq_of_isAveragedOp`, `HasLocalErrorBound` | Exact |
| Example 1 | `fixSet_gdOp_eq_gradient_zero`, `fixSet_gdOp_eq_isMinOn` | Exact |
| Table 1 | `gdOp`, `proxOp`, `gpOp`, `pgOp`, `prOp`, `drOp`, `admmOp` | Exact |
| Example 2 | `isNonexpansive_gdOp_iff_lipschitzWith`, `isAveragedOp_gdOp_iff_lipschitzWith`; counterexample `ErrataExamples.not_isNonexpansive_gdOp_errataGradFun` | Formalization note repaired (see [Formalization Notes](#formalization-notes)) |
| Theorem 1 (i), (ii) | `tendsto_iterate_of_isAveragedOp`, `norm_sub_iterate_le_of_isAveragedOp` | Exact |
| Lemma 1 | `norm_sub_sq_add_norm_sub_fixedPoint_sq_le` | Exact |
| Theorem 2 | `infDist_apply_le_of_hasLocalErrorBound`, `linear_convergence_of_hasLocalErrorBound` | Exact (with non-degeneracy guard `fixSet F ≠ Set.univ`) |
| Proposition 3 | `hasLocalErrorBound_of_hasLinearConvergenceOn` | Exact (with `0 ≤ rhoF` from `HasLinearConvergenceOn`) |
| Corollary 1 | `tightErrorBoundConst_and_tightLinearRate_bounds` | Exact (with `fixSet F ≠ Set.univ` and `HasLocalErrorBound` guards) |
| Example 3 | `ex_gradTight` | Exact |
| Example 4 | `rotOp`, `rotAvgOp`, `ex_rotTight` | Exact |
| Definition 1, Definition 2 | `IsCompatiblePolyhedralCollection`, `piecewiseAffineOp`, `IsPiecewiseAffine`, `relHoffmanConst`, `hoffmanConst` | Exact |
| Theorem 4 | `hasLocalErrorBound_piecewiseAffineOp`, `hasLocalErrorBound_piecewiseAffineOp_of_pos`, `hasLocalErrorBound_piecewiseAffineOp_of_le` | Exact (`H` in `_of_pos`; `max H 1` in general to guard $F = \mathrm{id}$) |
| Section 4.1 (Preliminaries, Sections 4.1.1–4.1.3), Algorithm 1, Algorithm 2 | `moreau_decomposition_proxOp`, `proxOp_eq_iff_mem_subdifferential`, `reflectOp_eq_iff_mem_subdifferential`, `isNonexpansive_reflectOp`, `isAveragedOp_half_proxOp`, `isAveragedOp_drOp`, `drOp_iterate_eq_algoDR`, `admmOp_eq_drOp_dual`, `admmOp_eq_smul_drOp_primal`, `unscaledAdmmStep_eq_drOp_dual`, `admmOp_simple_eq_smul_drOp`; counterexamples in [`PLQErrataExamples.lean`](Papers/arxiv_2510_27540/PLQErrataExamples.lean) | Algorithm 2 dual update & dual DR parameter/order repaired; PR/DR fixed-point equality & ADMM optimality repaired (see [Formalization Notes](#formalization-notes)) |
| Lemma 2 (1)–(6) | (1) `fixSet_proxOp_eq_*`; (2) `fixSet_drOp_eq_fixSet_prOp`, `fixSet_drOp_eq_zero_mem_subdifferential_sum`, `proxOp_image_fixSet_drOp_eq_*`; (3) `mem_fixSet_admmOp_iff`, `scaled_proxOp_image_fixSet_admmOp_eq_zero_mem_subdifferential_sum`, `admm_opt_eq_of_fixSet_admmOp`; (4) `fixSet_gdOp_eq_*`; (5) `fixSet_pgOp_eq_*`; (6) `fixSet_gpOp_eq_*` | (1),(4),(6) Exact; (2),(3),(5) Formalization notes repaired ($\lambda = \gamma$ required for (5) optimality; see [Formalization Notes](#formalization-notes)) |
| Definition 3 (PLQ/PL functions) | `IsPLQFunction`, `IsPLFunction`, `IsPLFunction.isPLQFunction` | Exact |
| Proposition 5 (i), (ii) | `linconv_proxOp_of_isPLQ`, `linconv_drOp_of_isPLQ`, `linconv_admmOp_of_isPLQ`, `linconv_admmOp_of_primal`, `linconv_gdOp_of_isPLQ`, `linconv_gpOp_of_isPLQ`, `linconv_pgOp_of_isPLQ` | (i), (ii) Formalization notes repaired (adds `(fixSet F).Nonempty`, `S.Nonempty`, ADMM dual finiteness, $L$-smoothness, and $\lambda = \gamma$ for `pgOp` optimality; see [Formalization Notes](#formalization-notes)) |
| Section 4.3 (LO model and piecewise-affine DR decomposition), Lemma 3, Theorem 6 | `lpFeasibleSet`, `lpPiece`, `lpSubProj`, `lpDrOp`, `sub_lpDrOp_eq_piecewiseAffineOp`, `relHoffmanConst_lpPieceAffineOp_le_hoffmanConst`, `hoffmanConst_lpPieceAffineOp_le`, `thm_LP_drOp`, `thm_LP_admm` | Generalizes $0 < n \le m$ to arbitrary $m, n$; tight lower bound adds `fixSet F ≠ Set.univ` guard |
| Section 4.4 (QO model and piecewise-affine DR decomposition), Lemma 4, Theorem 7, Remark 1 ($\gamma_0 = 1/2$) | `qpObj`, `qpDrOp`, `sub_qpDrOp_eq_piecewiseAffineOp`, `lem_subGzP_QP_part1`, `lem_subGzP_QP_part2_of_posDef`, `thm_QP_psd_of_exists_isMinOn`, `hoffmanConst_qpPieceAffineOp_le_of_posDef`, `thm_QP_drOp`, `thm_QP_admm`, `thm_QP_remark` | Lemma 4(i) exact; existence, Lemma 4(ii), Theorem 7 & Remark 1 repaired under `Q.PosDef` / optimal-solution existence (see [Formalization Notes](#formalization-notes)) |
