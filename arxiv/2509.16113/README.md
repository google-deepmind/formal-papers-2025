# A Generalized Canonical Metric for Optimization on the Indefinite Stiefel Manifold

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, geometric constructions, theorems, propositions, corollaries, and optimization algorithms from:

- **Dinh Van Tiep, Duong Thi Viet An, Nguyen Thi Ngoc Oanh, and Nguyen Thanh Son**, *A generalized canonical metric for optimization on the indefinite Stiefel manifold*, `arXiv:2509.16113`, DOI `10.1007/s10957-026-02947-x` (*Journal of Optimization Theory and Applications*, 2026).

All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or extra axioms.

## Formalization Notes

Source: `JOTA_2026_iSt_Canon_Metric.tex` (`arXiv:2509.16113`, DOI `10.1007/s10957-026-02947-x`).

### 1. Intermediate Inverse Exponent in Section 3 (Line 419)

- **Location**: `JOTA_2026_iSt_Canon_Metric.tex`, Section 3, unnumbered display equation on line 419 immediately following Equation (17).
- **Compiled source claim**: Under the choice
  $$\Gamma_3 = (X_\perp^\top A^{-1} X_\perp)^{-1} (X_\perp^\top X_\perp) (X_\perp^\top A^{-1} X_\perp)^{-1},$$
  the source writes the intermediate substitution
  $$X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3 (X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top = X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top$$
  with $\Gamma_3$ in place of $\Gamma_3^{-1}$ (whereas Equation (13) has $\Gamma_3^{-1}$ in the middle factor, and the resulting formula on line 424 is $\mathbf{M}_X = \frac{1}{\rho} A X X^\top A + I_n - X(X^\top X)^{-1} X^\top$).
- **Counterexample**: On $\mathrm{iSt}_{\mathrm{diag}(1, 2), 1}(1, 2)$ with $X = [1, 0]^\top$ and $X_\perp = [0, 1]^\top$, all standing hypotheses hold and $\Gamma_3 = [4]$, so the left-hand side with $\Gamma_3$ evaluates to $\mathrm{diag}(0, 16)$ whereas the right-hand side evaluates to $\mathrm{diag}(0, 1)$ (`Papers.arxiv_2509_16113.line419_counterexample` in `Papers/arxiv_2509_16113/GeneralizedCanonicalMetric.lean`).
- **Formalized statement**: Replacing $\Gamma_3$ by $\Gamma_3^{-1}$ in the intermediate expression yields the exact identity $X_\perp (X_\perp^\top A^{-1} X_\perp)^{-1} \Gamma_3^{-1} (X_\perp^\top A^{-1} X_\perp)^{-1} X_\perp^\top = X_\perp (X_\perp^\top X_\perp)^{-1} X_\perp^\top = I_n - X(X^\top X)^{-1} X^\top$ (`Papers.arxiv_2509_16113.line419_repaired_inv` in `Papers/arxiv_2509_16113/GeneralizedCanonicalMetric.lean`).

## Source & Attribution

- **Title**: *A generalized canonical metric for optimization on the indefinite Stiefel manifold*
- **Author(s)**: Dinh Van Tiep, Duong Thi Viet An, Nguyen Thi Ngoc Oanh, Nguyen Thanh Son
- **Copyright**: Copyright © 2026 Dinh Van Tiep, Duong Thi Viet An, Nguyen Thi Ngoc Oanh, Nguyen Thanh Son (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16113 (`arXiv:2509.16113v2`); DOI: https://doi.org/10.1007/s10957-026-02947-x; Journal of Optimization Theory and Applications, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all theoretical results and optimization algorithms in the compiled source (`JOTA_2026_iSt_Canon_Metric.tex`):

1. **Preliminaries (`Papers.arxiv_2509_16113.Preliminaries`, Section 2)**:
   - Sylvester inertia characterization $i_+(J) \le i_+(A)$ and $i_-(J) \le i_-(A)$ for nonemptiness of $\mathrm{iSt}_{A,J}(k,n) = \{X \in \mathbb{R}^{n \times k} \mid X^\top A X = J\}$.
   - Closedness and $C^\infty$ embedded submanifold structure of dimension $nk - \frac{1}{2}k(k+1)$, boundedness for positive-definite $A$, and unboundedness for indefinite $A$ when $n \ge 2$ and $k \ge 1$.
   - Orthogonal complement matrices $X_\perp$, nonsingularity and explicit block inverse of $E = [X \;\; A^{-1}X_\perp]$, decomposition $Z = XW + A^{-1}X_\perp K$, and $X_\perp$-independence of $A^{-1}X_\perp K$.
   - Curve-velocity and algebraic characterizations of $T_X\mathrm{iSt}_{A,J}(k,n)$, tractable Riemannian metrics $g_{\mathbf{M}_X}(Z_1, Z_2) = \mathrm{tr}(Z_1^\top \mathbf{M}_X Z_2)$, normal spaces, Lyapunov orthogonal projections, and the Lyapunov formula for `TauCeti.Manifold.mgradient`.

2. **Generalized Canonical Metric (`Papers.arxiv_2509_16113.GeneralizedCanonicalMetric`, Section 3)**:
   - Kronecker-sum solving-free characterization $I_k \otimes (J\Gamma_1 J) + (J\Gamma_1 J) \otimes I_k = 2\rho I_{k^2} \iff \Gamma_1 = \rho I_k$.
   - Construction of the generalized canonical metric $\mathbf{M}_X^{-1} = \rho XX^\top + A^{-1}X_\perp \Gamma_3 X_\perp^\top A^{-1}$ and $\mathbf{M}_X$, positive definiteness, and the two smooth $X_\perp$-free parameter choices (`genCanonRiemannianMetric1` and `genCanonRiemannianMetric2`).
   - Characterization of the normal space $T_X\mathrm{iSt}_{A,J}(k,n)_\rho^\perp = \{XU \mid JU \in \mathrm{Sym}(k)\}$ (Proposition 3.1), closed-form tangent and normal projections (Proposition 3.2), closed-form Riemannian gradients (Proposition 3.3), and reductions to the orthogonal Stiefel manifold ($\rho = 2, A = I_n, J = I_k$) and generalized Stiefel manifold ($\mathbf{M}_X = A, J = I_k$).

3. **Quasi-Geodesics (`Papers.arxiv_2509_16113.QuasiGeodesic`, Section 4)**:
   - Symplectic invariance of block matrix exponentials (Lemma 4.1).
   - Equivalence of the normal-acceleration condition $\ddot{Y} + Y U = 0$ ($JU \in \mathrm{Sym}(k)$) on $\mathrm{iSt}_{A,J}(k,n)$ with $\ddot{Y} + YJ(\dot{Y}^\top A \dot{Y}) = 0$, conservation of $S = Y^\top A \dot{Y} = S_0$, and explicit evolution $V(t) = \mathrm{e}^{-t S_0^\top J} V_0 \mathrm{e}^{-t J S_0}$.
   - Existence, global feasibility $Y_\rho(t) \in \mathrm{iSt}_{A,J}(k,n)$ for all $t \in \mathbb{R}$, and uniqueness of the closed-form quasi-geodesic $Y_\rho(t)$ (Propositions 4.2 and 4.3), plus reduction to the generalized and orthogonal Stiefel geodesics (Corollary 4.4).

4. **Quasi-Geodesic Retraction (`Papers.arxiv_2509_16113.Retraction`, Section 5)**:
   - Smooth manifold retraction axioms `(R.1)` and `(R.2)` on `IndefiniteStiefel.IndefiniteStiefelManifold A J`.
   - Construction of $\mathcal{R}_X^{\mathrm{qgeo}}(Z) = Y_\rho(1, Z)$, scaling identity $\mathcal{R}_X^{\mathrm{qgeo}}(tZ) = Y_\rho(t, Z)$, $C^\infty$ smoothness, global retraction proof (Proposition 5.1), and specializations to `WeightedStiefel.weightedStiefelExp` and the orthogonal Stiefel exponential retraction.

5. **Riemannian Gradient Optimization & Numerical Model Analysis (`Papers.arxiv_2509_16113.Optimization` and `Papers.arxiv_2509_16113.NumericalExamples`, Section 6)**:
   - Nonmonotone Zhang–Hager / Armijo Riemannian gradient descent algorithm (Algorithm 1) with alternating Barzilai–Borwein trial step sizes, finite termination of backtracking, and sequence invariants for $\alpha \in [0, 1]$.
   - Monotone Armijo reduction at $\alpha = 0$, global accumulation-point stationarity $\mathrm{grad}\,f(X^*) = 0$ for $\alpha \in [0, 1)$ (referencing Gao–Son–Absil–Stykel, *SIAM J. Optim.* 31(2), 2021, Theorem 5.7), and compact-iterate stationarity at $\alpha = 1$.
   - Exact Euclidean gradients, Hessian rank degeneracy, constraint feasibility, and global optimality properties for the Section 6 trace minimization and $J$-orthogonal Procrustes test models, together with a joint non-degenerate witness on $\mathrm{iSt}_{\mathrm{diag}(1,-1,1), \mathrm{diag}(1,-1)}(2, 3)$.
   - Empirical wall-clock timings and MATLAB floating-point iteration logs reported in Section 6 (Tables 1–2 and Figures 1–2) are outside the scope of mathematical proof formalization.

## Module Map

| File | Namespace / Contents |
|:--- |:--- |
| `Papers/arxiv_2509_16113.lean` | `Papers.arxiv_2509_16113` — top-level module exporting all paper modules |
| `Papers/arxiv_2509_16113/Preliminaries.lean` | Section 2: nonemptiness, submanifold geometry, complements, tangent spaces, tractable metrics |
| `Papers/arxiv_2509_16113/GeneralizedCanonicalMetric.lean` | Section 3: generalized canonical metric, projections, Riemannian gradients, literature reductions |
| `Papers/arxiv_2509_16113/QuasiGeodesic.lean` | Section 4: symplectic exponential invariance, quasi-geodesic ODE, global feasibility & uniqueness |
| `Papers/arxiv_2509_16113/Retraction.lean` | Section 5: quasi-geodesic retraction $\mathcal{R}^{\mathrm{qgeo}}$ and retraction axioms `(R.1)`–`(R.2)` |
| `Papers/arxiv_2509_16113/Optimization.lean` | Section 6: Algorithm 1 (ABB + nonmonotone line search), sequence invariants, step-vanishing stationarity |
| `Papers/arxiv_2509_16113/NumericalExamples.lean` | Section 6: global accumulation-point convergence, Model 1 (trace) & Model 2 (Procrustes) analysis |
| `## Formalization Notes` | Statement discrepancies and formalization notes for `arXiv:2509.16113` |
