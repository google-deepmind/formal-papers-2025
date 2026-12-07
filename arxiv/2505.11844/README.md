# Model-free Dynamic Mode Adaptive Control using Matrix RLS

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record formula-display and indexing discrepancies identified while formalizing `arXiv:2505.11844v1` (*Model-free Dynamic Mode Adaptive Control using Matrix RLS* by Parham Oveissi and Ankit Goel), together with their amended formulations and counterexamples in `Papers.arxiv_2505_11844.MatrixRLS`.

---

### 1. Matrix Trace Derivatives in Appendix V-B, Proposition 5.3

- **Source location**: `arXiv:2505.11844v1`, Section V-B (Appendix, `RLS_appndx.tex`, lines 187–202, Proposition 5.3, citing Petersen & Pedersen 2008).
- **Printed Statement**:
  $$\frac{\partial}{\partial X} \mathrm{tr}(B X X^\mathrm{T}) = X (B + B^\mathrm{T}), \qquad \frac{\partial}{\partial X} \mathrm{tr}(A X B) = A^\mathrm{T} B.$$
- **Note**:
  1. For the quadratic trace functional, $X (B + B^\mathrm{T})$ is the Frobenius gradient of $X \mapsto \mathrm{tr}(B X^\mathrm{T} X) = \mathrm{tr}(X B X^\mathrm{T})$ (where $X \in \mathbb{R}^{m \times n}$ and $B \in \mathbb{R}^{n \times n}$; see Petersen & Pedersen 2008, Equations (110)–(111)). This is the functional actually differentiated in the proof of Proposition 5.1 (`RLS_appndx.tex`, line 59: $\frac{\partial}{\partial \Theta} \mathrm{tr}(\mathcal{X}_k \Theta^\mathrm{T} \Theta) = 2 \Theta \mathcal{X}_k$ for symmetric $\mathcal{X}_k$). By contrast, for $X \mapsto \mathrm{tr}(B X X^\mathrm{T})$ (with $B \in \mathbb{R}^{m \times m}$), the Frobenius gradient is $(B + B^\mathrm{T}) X$, which differs from $X (B + B^\mathrm{T})$ whenever $X$ and $B + B^\mathrm{T}$ do not commute.
  2. For the linear trace functional $X \mapsto \mathrm{tr}(A X B)$, since $\mathrm{tr}(A X B) = \mathrm{tr}(B A X) = \mathrm{tr}((A^\mathrm{T} B^\mathrm{T})^\mathrm{T} X)$, the Frobenius gradient is $A^\mathrm{T} B^\mathrm{T}$ (Petersen & Pedersen 2008, Equation (100)). When $B$ is symmetric (as in the proof of Proposition 5.1, `RLS_appndx.tex` line 63, where $B = I$ and $\frac{\partial}{\partial \Theta} \mathrm{tr}(\mathcal{Y}_k \Theta) = \mathcal{Y}_k^\mathrm{T}$), $A^\mathrm{T} B^\mathrm{T}$ simplifies to $A^\mathrm{T} B$, but for non-symmetric $B$, $A^\mathrm{T} B^\mathrm{T} \neq A^\mathrm{T} B$.
- **Lean Counterexamples and Amended Statements** (`Papers.arxiv_2505_11844.MatrixRLS`):
  - Counterexamples on $2 \times 2$ real matrices:
    - `Papers.arxiv_2505_11844.exists_counterexample_traceQuadLeft_grad`
    - `Papers.arxiv_2505_11844.exists_counterexample_traceBilinear_grad`
  - Repaired Fréchet derivative and gradient theorems:
    - `Papers.arxiv_2505_11844.hasFDerivAt_traceQuadRight` and `Papers.arxiv_2505_11844.traceQuadRightGrad_of_isSymm`
    - `Papers.arxiv_2505_11844.hasFDerivAt_traceQuadLeft` and `Papers.arxiv_2505_11844.traceQuadLeftGrad_of_isSymm`
    - `Papers.arxiv_2505_11844.hasFDerivAt_traceBilinear`, `Papers.arxiv_2505_11844.traceBilinearGrad_of_isSymm`, and `Papers.arxiv_2505_11844.traceBilinearGrad_one`

---

### 2. Summation Index in Section II-A, Equation (7) and Proposition 2.1

- **Source location**: `arXiv:2505.11844v1`, Section II-A (`main_2025_02_22.tex`, lines 238–244, Equation (7), and lines 264–294, Proposition 2.1).
- **Printed Display**:
  $$J_k(\Theta) \stackrel{\triangle}{=} \sum_{i=0}^k \lambda^{k-i} \|\xi_k - \Theta \phi_{k-1}\|_2^2 + \lambda^k \mathrm{tr}(\Theta^\mathrm{T} R_\Theta \Theta).$$
- **Note**:
  1. In Equation (7), the summation variable is $i$, whereas the prediction-error norm inside the sum is printed with a fixed subscript $k$ ($\|\xi_k - \Theta \phi_{k-1}\|_2^2$) rather than the running index $i$ ($\|\xi_i - \Theta \phi_{i-1}\|_2^2$ for $i = 1, \dots, k$, matching Section V-B Equation (49) to which the proof of Proposition 2.1 refers on line 293, as well as the DMDc sum $\sum_i \|x_{i+1} - \Theta \chi_i\|^2$ in Section II-B line 369). If the summand is taken literally with fixed index $k$, the sum $\sum_{i=0}^k \lambda^{k-i} \|\xi_k - \Theta \phi_{k-1}\|_2^2$ depends only on the single pair $(\xi_k, \phi_{k-1})$, and its minimizer does not satisfy the recursive RLS update of Proposition 2.1.
  2. For $\Theta \in \mathbb{R}^{l_\xi \times (l_\xi + l_u)}$ and positive-definite $R_\Theta \in \mathbb{R}^{(l_\xi + l_u) \times (l_\xi + l_u)}$ on the regressor space (line 247), the quadratic regularization trace is $\mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta) = \mathrm{tr}(\Theta R_\Theta \Theta^\mathrm{T})$, consistent with $\mathcal{X}_k = \sum_{i=1}^k \lambda^{k-i} x_i x_i^\mathrm{T} + \lambda^k R_\Theta$ and $\mathrm{tr}(\mathcal{X}_k \Theta^\mathrm{T} \Theta)$ in Section V-B (`RLS_appndx.tex`, lines 24–31).
- **Lean Counterexample and Amended Statements** (`Papers.arxiv_2505_11844.MatrixRLS`):
  - Counterexample to the literal constant-$k$ summand at $k = 2$ with $\lambda = 1 \in (0, 1]$ and $R_\Theta = I$:
    - `Papers.arxiv_2505_11844.dmacMinimizer_ne_literalTypoMinimizer`
  - Repaired DMAC cost function, unique global minimizer characterization, and recursive update (Proposition 2.1):
    - `Papers.arxiv_2505_11844.dmacCost`, `Papers.arxiv_2505_11844.isMinOn_dmacCost_iff`, `Papers.arxiv_2505_11844.dmacMinimizer_succ`, and `Papers.arxiv_2505_11844.dmacCovMatrix_succ`

---

### 3. Regularization Dimension and Trace Order in Appendix V-B, Equation (49)

- **Source location**: `arXiv:2505.11844v1`, Section V-B (Appendix, `RLS_appndx.tex`, lines 11 and 15, Equation (49)).
- **Printed Statement**:
  `RLS_appndx.tex` line 11 writes the regularization term as $\mathrm{tr}(\lambda^k R_\Theta \Theta \Theta^\mathrm{T})$, and line 15 types $R_\Theta \in \mathbb{R}^{l_y \times l_y}$ for $\Theta \in \mathbb{R}^{l_y \times l_x}$.
- **Note**:
  For $\Theta \in \mathbb{R}^{l_y \times l_x}$, the matrix product $\mathcal{X}_k = \sum_{i=1}^k \lambda^{k-i} x_i x_i^\mathrm{T} + \lambda^k R_\Theta$ in `RLS_appndx.tex` line 25 and the quadratic form $\mathrm{tr}(\mathcal{X}_k \Theta^\mathrm{T} \Theta)$ in line 22 require $R_\Theta \in \mathbb{R}^{l_x \times l_x}$ and regularization term $\mathrm{tr}(\lambda^k R_\Theta \Theta^\mathrm{T} \Theta)$ (consistent with $R_\Theta$ acting on the regressor space in Section II-A, line 247). The formalization types `R_Theta : Matrix nx nx ℝ` (dimension $l_x \times l_x$) and defines the regularization term using `(R_Theta * (Thetaᵀ * Theta)).trace` ($\mathrm{tr}(R_\Theta \Theta^\mathrm{T} \Theta)$).
- **Lean Declarations** (`Papers.arxiv_2505_11844.MatrixRLS`):
  - `Papers.arxiv_2505_11844.rlsCost`, `Papers.arxiv_2505_11844.rlsInfoMatrix`, `Papers.arxiv_2505_11844.rlsCost_eq_trace_expansion`

## Source & Attribution

- **Title**: *Model-free Dynamic Mode Adaptive Control using Matrix RLS*
- **Author(s)**: Parham Oveissi, Ankit Goel
- **Copyright**: Copyright © 2025 Parham Oveissi, Ankit Goel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11844 (`arXiv:2505.11844v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, propositions, derivations, and benchmark dynamical system properties in `arXiv:2505.11844v1`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external custom axioms or megatheorems. Empirical MATLAB `ode45` closed-loop trajectory plots and hyperparameter sensitivity curves in Section III are represented by their underlying continuous-time differential equations, spatial semi-discretizations, energy/Lyapunov stability theorems, and sampled-data DMAC configurations.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section II-A | Sampled-data zero-order hold, block regressor $\phi_k = [\xi_k^\mathrm{T}, u_k^\mathrm{T}]^\mathrm{T}$ and parameter matrix $\Theta = [A, B]$, DMAC objective $J_k(\Theta)$, Definition 2.1, and Proposition 2.1 (recursive DMAC estimator and covariance update) | `Papers.arxiv_2505_11844.MatrixRLS` |
| Section II-B | State and input snapshot matrices $X_k, X_{k+1}, U_k, \mathcal{X}_k$, Frobenius norm decomposition into column Euclidean residuals, and exact equivalence of the DMAC identification objective at $\lambda = 1$ with the regularized DMDc objective $J_{\mathrm{dmd}, k}(\Theta)$ | `Papers.arxiv_2505_11844.MatrixRLS` |
| Section II-C | Time-varying full-state feedback with integral action and probing white-noise excitation signal $u_k = K_{\xi, k} \xi_k + K_{q, k} q_k + v_k$ | `Papers.arxiv_2505_11844.FSFI` |
| Section III-A | Mass-Damper-Spring (MCK) system $m \ddot{q} + c \dot{q} + k q = u$, state-space formulation, mechanical energy dissipation, and sampled DMAC setup | `Papers.arxiv_2505_11844.Examples` |
| Section III-B | Connected 3-mass spring system, tridiagonal stiffness matrix $K$, positive definiteness of $-K$, exact energy conservation, Lyapunov stability bounds, and partial-state DMAC sensor setup | `Papers.arxiv_2505_11844.Examples` |
| Section III-C | Van der Pol oscillator $\ddot{q} - \mu(1 - q^2)\dot{q} + q = u$, state-space vector field, and harmonic energy injection/dissipation regimes | `Papers.arxiv_2505_11844.Examples` |
| Section III-D | 1D Burgers' equation, $N$-node periodic central-difference spatial semi-discretization on $[0, 2\pi]$, discrete conservation laws, Dirichlet dissipation identity, and 7-sensor sparse DMAC configuration | `Papers.arxiv_2505_11844.Examples` |
| Section V-A (Appendix) | Full-State Feedback Control with Integral Action, augmented state-space matrices $(A_{\mathrm{a}}, B_{\mathrm{a}}, B_{\mathrm{r}}, C_{\mathrm{a}})$, closed-loop dynamics, Schur stability, stabilizability, and constant-reference asymptotic output tracking ($y_k \to r$) | `Papers.arxiv_2505_11844.FSFI` |
| Section V-B (Appendix) | Matrix Recursive Least Squares objective $J(k, \Theta)$, quadratic trace expansion, Proposition 5.1, Proposition 5.2, and Proposition 5.3 | `Papers.arxiv_2505_11844.MatrixRLS` |
