# Coordinate Projected Gradient Descent Minimization and Its Application to Orthogonal Nonnegative Matrix Factorization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Flavia Chorobura, Daniela Lupu, Ion Necoara
- **E-print**: `arXiv:2504.00770v1` (<https://arxiv.org/abs/2504.00770>)
- **DOI**: `10.1109/CDC51059.2022.9992996` (<https://doi.org/10.1109/CDC51059.2022.9992996>)
- **Lean 4 Modules**: `Papers.arxiv_2504_00770.*` (`Papers/arxiv_2504_00770/`)

## Overview & Scope

This formalization covers the composite nonconvex optimization model, adaptive higher-order cyclic Coordinate Projected Gradient Descent (CPGD) algorithm, Kurdyka--Łojasiewicz (KL) convergence rate analysis, and Orthogonal Nonnegative Matrix Factorization (ONMF) specialization in `arXiv:2504.00770v1`.

All mathematical definitions, intermediate lemmas, propositions, theorems, and proofs are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Empirical hyperspectral imaging experiments (Figure 1 and Table 1 on the Salinas dataset) are numerical benchmarks rather than mathematical claims.

## Module Map & Source Correspondence

| Module | Key Declarations (`Papers.arxiv_2504_00770.*`) | Paper Correspondence (`arXiv:2504.00770v1`) |
|:--- |:--- |:--- |
| `Defs.lean` | `BlockVec`, `blockInject`, `blockProj`, `BlockPermDecomp`, `compositeObj`, `Assumption1`, `subdiffDist`, `SatisfiesPaperKL`, `stepPoly`, `adaptiveStepAlpha`, `adaptiveStepHF`, `subproblemQuadObj`, `cpgdBlockUpdate`, `cpgdInnerState`, `cpgdStep`, `cpgdSeq` | Composite objective (Eq. (1)), block smoothness & higher-order Hessian bounds (Assumption 1, Eq. (2)), subdifferential distance (Eq. (3)), KL property (Definition 1, Eq. (4)), and cyclic CPGD algorithm (Algorithm 1, Eqs. (5)–(10)) |
| `Descent.lean` | `block_descent_of_grad_lip`, `norm_blockProj_gradient_sub_le_of_hess_bound`, `cpgdBlockUpdate_descent`, `cpgdSeq_descent`, `compositeObj_cpgdSeq_descent`, `Assumption2`, `mem_limitingSubdiff_compositeObj_of_normalCone`, `norm_cpgdInnerState_le_two_mul_R`, `exists_HF_max_of_assumption2`, `subdiffDist_sq_le_of_assumption2`, `lemma2_unsquared_counterexample` | Block descent inequality (from Assumption 1 [A.1]), sufficient decrease (Lemma 1), bounded-sequence assumption (Assumption 2), uniform stepsize bound (Eq. (11)), and subgradient bound (Lemma 2, Eq. (12)) |
| `Convergence.lean` | `clusterSet`, `clusterSet_cpgdSeq_properties`, `tendsto_infDist_clusterSet_zero`, `recurrence_sublinear_rate`, `recurrence_linear_rate`, `recurrence_superlinear_rate`, `cpgdSeq_kl_recurrence`, `cpgdSeq_kl_convergence_rates`, `cpgdSeq_kl_convergence_rates_from_zero` | Cluster set properties (Lemma 3), non-asymptotic recurrence (Lemma 4(i)–(iii), Eqs. (13)–(16)), and main KL convergence rate (Theorem 3) |
| `ONMF.lean` | `FrobMat`, `ONMFBlockFamily`, `ONMFBlockSpace`, `onmfW`, `onmfV`, `onmfPair`, `nonnegMatSet`, `onmfConstraintSet`, `onmfF`, `onmfPsi`, `onmfObj`, `hasGradientAt_onmfF`, `hasGradientAt_onmfPsi`, `onmfHessPsiCLM`, `norm_blockProj_zero_gradient_onmfF_sub_le`, `norm_blockProj_one_gradient_onmfF_sub_le`, `inner_blockProj_one_hess_onmfPsi_le`, `norm_blockProj_one_hess_onmfPsi_le`, `onmf_hess_opNorm_zero_counterexample` | Section IV ONMF model (Eq. (17)), block gradients ($\nabla_W f$, $\nabla_V f$), block Lipschitz constants $L_1(V) = \|V V^\top\|_F$ and $L_2(W) = \|W^\top W\|_F$, and second-order Hessian analysis of $\psi(W, V) = \frac{\lambda}{2}\|V V^\top - I_r\|_F^2$ |
| `ONMFConvergence.lean` | `onmfFShifted`, `onmfPsiShifted`, `onmfShiftedAssumption1`, `metricProj_onmfConstraintSet_zero`, `metricProj_onmfConstraintSet_one`, `onmf_cpgd_W_update`, `onmf_cpgd_V_update`, `onmf_cpgd_V_update_Vnorm_descent`, `onmf_adaptiveStepAlpha_cubic_root`, `isSemialgebraicEReal_onmfObj_comp`, `onmfObj_satisfiesPaperKL`, `onmf_kl_convergence_rates`, `onmf_joint_nonvacuity_witness` | Concave-quadratic shift establishing `Assumption1` for ONMF, closed-form nonnegative projections, explicit $W_{k+1}$ and $V_{k+1}$ CPGD updates, literal $\|V\|_F$-step descent, depressed cubic stepsize equation, semialgebraicity and KL property of the ONMF objective, specialization of Theorem 3 to ONMF, and concrete $2 \times 2$ intended-domain witness |

## Formalization Notes

The notes below record mathematical adjustments and clarifications relative to `arXiv:2504.00770v1` (*Coordinate projected gradient descent minimization and its application to orthogonal nonnegative matrix factorization*, Flavia Chorobura, Daniela Lupu, Ion Necoara), together with formal counterexamples and verified statements in `Papers.arxiv_2504_00770`.

### 1. Missing Square on $H_{F,\max}$ in Lemma 2 and Theorem 3

- **Compiled Location (`arXiv:2504_00770v1`)**: Lemma 2 (Eq. (12), lines 318, 689, 699, and 724 of `RCD_matrix_fact_cdc22_vers2.tex`) and Theorem 3 (line 377; numbered Theorem 3 in the compiled preprint because Assumptions 1–2 share the `theorem` counter).
- **Statement in Source**: Lemma 2 states the bound
  $$\mathrm{dist}^2(0, \partial F(x_{k+1})) \le C \|x_{k+1} - x_k\|^2 \quad \text{with} \quad C = 4 N L^2 + 4 N L_{\psi,\max}^2 + 2 H_{F,\max},$$
  and Theorem 3 uses this $C$ in $D = \eta_{\min} / (2C)$.
- **Note**: In the proof of Lemma 2 (line 724), squaring the gradient-stationarity bound $\|H_{F_{i_k}^k} d_k^{(i_k)}\| \le H_{F,\max} \|d_k^{(i_k)}\|$ yields
  $$\|H_{F_{i_k}^k} d_k^{(i_k)}\|^2 = (H_{F_{i_k}^k})^2 \|d_k^{(i_k)}\|^2 \le H_{F,\max}^2 \|d_k^{(i_k)}\|^2,$$
  so the third term in $C$ scales quadratically as $2 H_{F,\max}^2$ rather than linearly as $2 H_{F,\max}$. For $H_{F,\max} > 1$, the linear constant $2 H_{F,\max}$ fails.
- **Formal Counterexample & Repair**:
  - Counterexample (`Papers.arxiv_2504_00770.lemma2_unsquared_counterexample` in `Descent.lean`): with $N = 1$, $f(x) = x$, $\psi = 0$, $Q_0 = [0, 1]$, $H_f = 3$, and $x_0 = 1$, one has $L = 0$, $L_{\psi,\max} = 0$, $H_{F,\max} = 3$, $x_1 = \frac{2}{3}$, $\|x_1 - x_0\|^2 = \frac{1}{9}$, and $\mathrm{dist}^2(0, \partial F(x_1)) = 1 > \frac{2}{3} = (4 \cdot 1 \cdot 0^2 + 4 \cdot 1 \cdot 0^2 + 2 \cdot 3) \cdot \frac{1}{9}$.
  - Adjusted formulation (`Papers.arxiv_2504_00770.subdiffDist_sq_le_of_assumption2` in `Descent.lean` and `Papers.arxiv_2504_00770.cpgdSeq_kl_convergence_rates` in `Convergence.lean`): replacing $2 H_{F,\max}$ by $2 H_{F,\max}^2$ in $C = 4 N L^2 + 4 N L_{\psi,\max}^2 + 2 H_{F,\max}^2$ makes Lemma 2 and Theorem 3 valid for all $H_{F,\max} \ge 0$.

### 2. Section IV ONMF Hessian Bound, Concave-Quadratic Shift, and $V$-Step Norm

- **Compiled Location (`arXiv:2504_00770v1`)**: Section IV (Eq. (17), lines 442–463 of `RCD_matrix_fact_cdc22_vers2.tex`).
- **Hessian Operator-Norm Bound at $(0, 0)$**:
  - For $f(W, V) = \frac{1}{2}\|X - W V\|_F^2$ and $\psi(W, V) = \frac{\lambda}{2}\|V V^\top - I_r\|_F^2$, the source states that $\psi$ satisfies `Assumption1.[A.2]` with $p = 2$, $H_{\psi,1} = 0$, and $H_{\psi,2} = 6\lambda$, i.e., $\|\nabla^2_{VV} \psi(W, V)\| \le 6\lambda \|(W, V)\|_F^2$.
  - The partial Hessian of $\psi$ with respect to $V$ is
    $$\nabla^2_{VV} \psi(W, V)[Z] = 2\lambda (Z V^\top V + V Z^\top V + V V^\top Z - Z).$$
    While the quadratic form satisfies $\langle Z, \nabla^2_{VV} \psi(W, V)[Z] \rangle_F \le 6\lambda \|Z\|_F^2 \|V\|_F^2$ (since $\langle Z, -Z \rangle_F = -\|Z\|_F^2 \le 0$), the operator norm at $(W, V) = (0, 0)$ is $\|\nabla^2_{VV} \psi(0, 0)\| = 2\lambda > 0 = 6\lambda \|(0, 0)\|_F^2$ whenever $\lambda > 0$.
  - Counterexample (`Papers.arxiv_2504_00770.onmf_hess_opNorm_zero_counterexample` in `ONMF.lean`): for $m = r = n = 1$ and $\lambda > 0$, $\|\nabla^2_{VV} \psi(0, 0)[1]\|_F = 2\lambda > 0 = 6\lambda \|(0, 0)\|_F^2 \|1\|_F$.
  - Exact Repair (`Papers.arxiv_2504_00770.onmfShiftedAssumption1` in `ONMFConvergence.lean`): absorbing the concave quadratic term $-\lambda \|V\|_F^2$ into $f$ via $\tilde{f}(W, V) = f(W, V) - \lambda \|V\|_F^2$ and $\tilde{\psi}(W, V) = \psi(W, V) + \lambda \|V\|_F^2$ leaves the composite objective $f + \psi = \tilde{f} + \tilde{\psi}$ unchanged, shifts the block Lipschitz constant to $L_2(W) = \|W^\top W\|_F + 2\lambda$, and gives $\nabla^2_{VV} \tilde{\psi}(W, V)[Z] = 2\lambda (Z V^\top V + V Z^\top V + V V^\top Z)$, whose operator norm satisfies $\|\nabla^2_{VV} \tilde{\psi}(W, V)\| \le 6\lambda \|V\|_F^2 \le 6\lambda \|(W, V)\|_F^2$.
- **Full-State Norm vs. $V$-Block Norm in the $V$-Update**:
  - In Algorithm CPGD (Eq. (5), line 220), `adaptiveStepHF` uses the full-state norm $\|(W, V)\|_F^p$ from `Assumption1.[A.2]`, whereas Section IV (lines 455–463) specializes the $V$-update using only $\|V\|_F^2$ and the unshifted condition $H_{f,V} > \|W^\top W\|_F / 2$.
  - In `ONMFConvergence.lean`, `onmf_cpgd_V_update` records the general `cpgdBlockUpdate` formula on $(\tilde{f}, \tilde{\psi})$ (using $\|(W, V)\|_F$ and $H_{f,V} > (\|W^\top W\|_F + 2\lambda)/2$) so that `onmf_kl_convergence_rates` invokes `cpgdSeq_kl_convergence_rates` directly, while `onmf_cpgd_V_update_Vnorm_descent` proves directly from `inner_blockProj_one_hess_onmfPsi_le` that the literal Section IV $V$-update with $\|V\|_F$ and $H_{f,V} > \|W^\top W\|_F / 2$ satisfies block descent for `onmfF + onmfPsi`.

### 3. Explicit Domain Clarifications in Assumptions 1–2 and Theorem 3

- **Nonnegative $H_{\psi_i}$ in `Assumption1` (`RCD_matrix_fact_cdc22_vers2.tex:152, 452`)**: Line 152 writes $H_{\psi_i} > 0$, whereas Section IV (line 452) sets $H_{\psi,1} = 0$ because $\psi(W, V)$ does not depend on $W$. Allowing $0 \le H_{\psi_i}$ in `Assumption1` (`Defs.lean`) accommodates zero-curvature blocks uniformly without altering any proof.
- **Explicit Uniform Upper Bound $H_{f,\max}$ in `Assumption2` (`RCD_matrix_fact_cdc22_vers2.tex:277, 296–308`)**: Eq. (10) writes $H_{f,U_{i_k}} = (L_{i_k} + \eta_{i_k}) / 2$, and Assumption 2(A.5) omits an explicit uniform upper bound on $H_{f,U_{i_k}}$ across outer steps $k$. When $H_{f,\text{seq}} : \mathbb{N} \to \mathrm{Fin}\, N \to \mathbb{R}$ may vary with $k$, an explicit bound `H_f_seq k i ≤ HfMax` is mathematically necessary for $H_{F,\max} < \infty$ in Eq. (11) (otherwise unbounded proximal weights $H_{f,k} \to \infty$ can stall iterates away from stationary points). `Assumption2` in `Descent.lean` makes `H_f_le_max` explicit.
- **KL Neighborhood Entry Index $K_0$ in Theorem 3 (`RCD_matrix_fact_cdc22_vers2.tex:189–200, 380–398`)**: Definition 1 guarantees the KL inequality only in a $(\delta, \varepsilon)$-neighborhood of the cluster set $\Omega(x_0)$, which the sequence enters after finitely many iterations $K_0$. `cpgdSeq_kl_convergence_rates` (`Convergence.lean`) and `onmf_kl_convergence_rates` (`ONMFConvergence.lean`) prove the three rate regimes for $k \ge K_0$, together with the explicit implication showing $K_0 = 0$ whenever the iterates stay inside the KL neighborhood from $k = 0$ (and standalone `cpgdSeq_kl_convergence_rates_from_zero`).

## Source & Attribution

- **Title**: Coordinate projected gradient descent minimization and its application to orthogonal nonnegative matrix factorization
- **Authors / Creators**: Flavia Chorobura, Daniela Lupu, Ion Necoara
- **Copyright Notice**: Copyright © 2025 Flavia Chorobura, Daniela Lupu, Ion Necoara
- **Source Identifiers**: `arXiv:2504.00770v1` (<https://arxiv.org/abs/2504.00770>), DOI `10.1109/CDC51059.2022.9992996` (<https://doi.org/10.1109/CDC51059.2022.9992996>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2504.00770v1`), translating its mathematical definitions, theorem statements, and proofs into formal Lean 4 code.
- **Non-Endorsement Notice**: No endorsement of this adaptation or its authors by Flavia Chorobura, Daniela Lupu, or Ion Necoara is implied.
