# Bivariate Polynomial Histopolation Techniques on Padua, Fekete and Leja Triangles (`arXiv:2506.03025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, propositions, corollaries, and
proofs of *"Bivariate polynomial histopolation techniques on Padua, Fekete and Leja triangles"*
by Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo (`arXiv:2506.03025v1`),
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
external `megatheorem` axioms and zero conditional conjecture or preprint hypotheses.

## Formalization Notes

Source paper: Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo,
*"Bivariate polynomial histopolation techniques on Padua, Fekete and Leja triangles"*,
`arXiv:2506.03025v1` (https://arxiv.org/abs/2506.03025).

Below are minor boundary and indexing discrepancies encountered while formalizing the compiled
statements and proofs of `paper.tex` (`arXiv:2506.03025v1`),
together with their formal counterexamples and verified repairs in
`namespace Papers.arxiv_2506_03025`.

1. **Intermediate separation inequality at `m = 1` in the proof of Proposition 2.1
   (`\label{thmimp}`, `paper.tex:231`)**
   - *Source text*: For $m \in \mathbb{N}$, the proof of Proposition 2.1 writes
     $$\min_{\boldsymbol{x} \neq \boldsymbol{y} \in X_M^{\mathrm{Pad}}} \lVert \boldsymbol{x} - \boldsymbol{y} \rVert_2^2 \ge \left(1 - \cos\frac{\pi}{m+1}\right)^2 + \left(1 - \cos\frac{\pi}{m}\right)^2 > 2\left(1 - \cos\frac{\pi}{m+1}\right)^2.$$
   - *Boundary behavior at $m = 1$*: For $m = 1$, $X_3^{\mathrm{Pad}} = \{(1, 1), (-1, 1), (0, -1)\}$
     has $\lVert (1, 1) - (-1, 1) \rVert_2^2 = 4$, whereas
     $(1 - \cos(\pi / 2))^2 + (1 - \cos \pi)^2 = 1^2 + 2^2 = 5 > 4$
     (`sq_norm_sub_paduaNode_one_eq_four` in `PaduaNodes.lean`).
   - *Formalized resolution*: The intermediate lower bound holds for all $m \ge 2$
     (`sq_norm_sub_paduaNode_ge`), while the strict inequality
     $\lVert \boldsymbol{x} - \boldsymbol{y} \rVert_2^2 > 2(1 - \cos(\pi / (m + 1)))^2$ and
     Proposition 2.1 itself hold for all $m \ge 1$ (`sq_norm_sub_paduaNode_gt`,
     `paduaTriangle_injective_of_cond`).

2. **Degree $m = 1$ boundary in Propositions 2.2 and 2.5 (`\label{prop:stability}`,
   `paper.tex:358`, and `\label{prop:stability2}`, `paper.tex:765`)**
   - *Source text*: Proposition 2.2 assumes
     $h_{\max} < \min\{\frac{\alpha}{2 K (m \ln m)^2}, \sqrt{2}(1 - \cos\frac{\pi}{m+1})\}$, and
     Proposition 2.5 bounds the Padua histopolation Lebesgue constant by
     $\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Pad}}) \le \frac{K}{1 - \alpha} (\ln m)^2$.
   - *Boundary behavior at $m = 1$*: At $m = 1$, $\ln 1 = 0$, so $\frac{K}{1 - \alpha} (\ln 1)^2 = 0$,
     whereas any unisolvent histopolation operator reproduces constant functions and therefore
     satisfies $\mathscr{L}_1(\mathcal{T}_3^{\mathrm{Pad}}) \ge 1 > 0$
     (`padua_histopolation_m_eq_one_lebesgue_counterexample` in `PaduaHistopolation.lean`).
   - *Formalized resolution*: Both results hold as stated with $\ln m$ for all $m \ge 2$
     (`paduaTriangle_unisolvent_of_hmax`, `paduaTriangle_unisolvent_of_hmax_factor`,
     `paduaHistopolationLebesgueConst_le`, `paduaHistopolationLebesgueConst_le_factor`), and hold
     for all $m \ge 1$ when $\ln m$ is replaced by $\ln(m + 1)$
     (`paduaTriangle_unisolvent_of_hmax_shift`, `paduaHistopolationLebesgueConst_le_shift`).

3. **Summation upper limit $D$ vs. $N$ in Proposition 2.3 (`\label{Thm:EstimateOfNorm}`,
   `\eqref{eq:BoundThm}`, `paper.tex:577, 632`, and Section 3.3 `paper.tex:921`)**
   - *Source text*: Proposition 2.3 states $\lVert \hat{\Pi}_d^{\mathrm{Pad}} \rVert_{\mathrm{op}} \le \zeta_d + \eta_d$
     with $\eta_d = \lVert (A^T A)^{-1} A^T \rVert_1 (D + M \lVert W_1 R_1^{-1} Q^T \rVert_1)$,
     obtained in `paper.tex:632` by writing
     $\lVert \boldsymbol{b}(f) \rVert_1 = \sum_{i=1}^D |\mu_i(f)| \le D \lVert f \rVert_\infty$,
     even though $\boldsymbol{b}(f) = [\mu_1(f), \dots, \mu_N(f)]^T \in \mathbb{R}^N$ (`paper.tex:387`).
   - *Counterexamples*:
     - On `friedrichsKellerTriangulation 2` ($N = 8$, $d = 2$, $D = 6$) with $f \equiv 1$,
       $\lVert \boldsymbol{b}(1) \rVert_1 = 8 > 6 = D \lVert 1 \rVert_\infty$
       (`b_norm_one_gt_D_example` in `Regression.lean`).
     - When $N > D + M$, the operator norm $\lVert \hat{\Pi}_d \rVert_{\mathrm{op}}$ itself can
       exceed the literal $D$-expression: for $d = 1$, $M = 1$, $D = 3$, $N = 7$ in the Chebyshev
       basis `cheb2DBasis 1`, every orthogonal QR factorization $(Q, R_1, R_2)$ of $C$ gives
       $\zeta_1(D) + \eta_1(D) = 8287 / 1687$, while $\lVert \hat{\Pi}_1 \rVert_{\mathrm{op}} \ge 9067 / 1687$
       both on $[-1, 1]^2$ and on the 7-triangle domain `literalBoundCounterDomain`
       (`histopolationRegressionCLM_norm_gt_literal_D` in `Benchmarks.lean`).
   - *Formalized resolution*: Replacing $D$ by $N$ yields the unconditional bound
     `histopolationRegressionCLM_norm_le`; when the $M$ constrained triangles are distinct, exact
     histopolation zeros out those $M$ components of $\boldsymbol{b}_1$, sharpening $N$ to $N - M$
     (`histopolationRegressionCLM_norm_le_sharp`) and recovering the literal $D$-expression whenever
     $N \le D + M$ (`histopolationRegressionCLM_norm_le_of_le_add`).

4. **Non-attainment of unconstrained continuous Fekete triangles on $[-1, 1]^2$ (`Section 3.1`,
   `\eqref{eq:FeketeDet}`–`\eqref{eq:LebFek}`, `paper.tex:804-815`)**
   - *Source text*: Section 3.1 defines $\mathcal{T}_M^{\mathrm{Fek}}$ as maximizing the
     generalized Vandermonde determinant $\eqref{eq:FeketeDet}$ over all families of $M$
     nondegenerate triangles in $\Omega$ and states $\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Fek}}) \le \dim(\mathbb{P}_m(\mathbb{R}^2))$.
   - *Openness of nondegenerate triangles*: Over the unrestricted set of nondegenerate triangles in
     $[-1, 1]^2$ at $m = 1$ ($M = 3$), shrinking three corner right triangles toward $(-1, -1)$,
     $(1, -1)$, and $(-1, 1)$ drives $|\det V|$ arbitrarily close to $4$, whereas every
     nondegenerate triple in $[-1, 1]^2$ has centroids strictly inside $(-1, 1)^2$ and hence
     $|\det V| < 4$ strictly (`not_exists_isFeketeTriangles_paduaSquare_one` in
     `FeketeTriangles.lean`).
   - *Formalized resolution*: Defining `IsFeketeTrianglesOn` relative to a candidate family
     $\mathcal{A}$ (with `IsFeketeTriangles Ω m` specialized to all triangles in $\Omega$),
     maximizers always exist over any finite triangulation of full column rank
     (`exists_discrete_isFeketeTrianglesOn`), every maximizer over $\mathcal{A}$ satisfies
     $|\mu_t(\ell_i)| \le 1$ on $\mathcal{A}$ (`abs_triangleAvg_histopolationLagrangeBasis_le_one`),
     and any maximizer over `IsFeketeTriangles Ω m` satisfies
     $\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Fek}}) \le \dim(\mathbb{P}_m(\mathbb{R}^2))$
     (`histopolationLebesgueConst_le_paduaDim_of_isFeketeTriangles`).

## Source & Attribution

- **Title**: *Bivariate polynomial histopolation techniques on Padua, Fekete and Leja triangles*
- **Author(s)**: Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, Federico Nudo
- **Copyright**: Copyright © 2025 Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, Federico Nudo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03025 (`arXiv:2506.03025v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2506_03025` and are
  exported via `Papers/arxiv_2506_03025.lean`.
- **Empirical plots (Section 4)**: Section 4's three benchmark functions $f_1, f_2, f_3$, their
  regularity/non-differentiability properties, their exact uniform norms on $[-1, 1]^2$, the
  total-degree-graded Chebyshev and monomial bases with unit uniform norm, and an explicit
  joint Friedrichs–Keller non-vacuity realization are formalized in `Benchmarks.lean`; floating-point
  convergence plots and randomized mesh experiments in Section 4 are empirical illustrations rather
  than mathematical theorems.
- **Statement discrepancies**: Minor $m = 1$ boundary notes, the $N$ vs. $D$ summation bound in
  Proposition 2.3, and continuous Fekete attainment on $[-1, 1]^2$ are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_03025/PaduaNodes.lean` | Padua points $X_M^{\mathrm{Pad}} \subset [-1, 1]^2$, Dubiner metric, Euclidean separation bounds, unisolvence in $\mathbb{P}_m(\mathbb{R}^2)$, Lagrange basis, nodal interpolation operator, and $\mathscr{L}_1(X_3^{\mathrm{Pad}}) = 2$. |
| `Papers/arxiv_2506_03025/PaduaLebesgue.lean` | Bos–De Marchi–Vianello–Xu $O((\ln m)^2)$ nodal Lebesgue constant bound on the Padua points ($m \ge 2$). |
| `Papers/arxiv_2506_03025/Triangulation.lean` | Planar triangles `Tri2`, Lebesgue cell averages $\mu_i(f)$, integral mean value theorem, 2D cross-product barycentric coordinates, Hormann–Agathos point-in-triangle theorem, `PlanarTriangulation`, Algorithm 1 attribution, and Friedrichs–Keller triangulations $\mathcal{T}_N^{\mathrm{reg}}$ ($N = 2n^2$, $h_{\max} = 2\sqrt{2}/n = 4/\sqrt{N}$, Corollary 2.1). |
| `Papers/arxiv_2506_03025/Histopolation.lean` | Histopolation unisolvence, generalized Vandermonde invertibility, Lagrange histopolation basis $\ell_{t_i}$, continuous linear histopolation operator $\Pi_m$, short Vandermonde formula $\sup_{\xi \in \Omega} \lVert \boldsymbol{p}(\xi) V^{-1} \rVert_1$, and Proposition 2.4 ($\lVert \Pi_m \rVert_{\mathrm{op}} = \mathscr{L}_m(\mathcal{T}_M)$). |
| `Papers/arxiv_2506_03025/PaduaHistopolation.lean` | Padua triangle attribution injectivity (Proposition 2.1), Markov–Lipschitz inequality on $[-1, 1]^2$, Piazzon–Vianello perturbation stability, Padua triangle unisolvence (Proposition 2.2), and $\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Pad}}) \le \frac{K}{1 - \alpha}(\ln m)^2$ (Proposition 2.5). |
| `Papers/arxiv_2506_03025/Regression.lean` | Constrained least-squares histopolation-regression, KKT block system well-posedness and minimality, projector idempotence, attained-minimum Lebesgue inequality, QR direct elimination, and matrix $1$-norm bounds $\zeta_d + \eta_d$ (Proposition 2.3). |
| `Papers/arxiv_2506_03025/FeketeTriangles.lean` | Lagrangian partial derivatives $\partial_{a_i}\mathcal{F}, \partial_{z_j}\mathcal{F}$, exact degree-1 and degree-2 triangle quadrature, basis invariance of Fekete maximizers, discrete Fekete existence, Cramer's-rule bound $\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Fek}}) \le \dim(\mathbb{P}_m(\mathbb{R}^2))$, and $m = 1$ continuous non-attainment on $[-1, 1]^2$. |
| `Papers/arxiv_2506_03025/FeketeLeja.lean` | Column-pivoted QR extraction of approximate Fekete triangles (Algorithm 2), partial-pivoted LU extraction of discrete Leja triangles with progressive determinant maximality (Algorithm 3), finite-mesh bound $\mathscr{L}_2 > \dim(\mathbb{P}_2(\mathbb{R}^2))$ on $\mathcal{T}_8^{\mathrm{reg}}$, and Algorithm 4 row-reordering invariance. |
| `Papers/arxiv_2506_03025/Benchmarks.lean` | Total-degree-graded Chebyshev and monomial bases (`cheb2DBasis`, `monomial2DBasis`) with unit uniform norm on $[-1, 1]^2$, Section 4 benchmark functions $f_1, f_2, f_3$, joint Friedrichs–Keller non-vacuity, and exact 7-triangle counterexample to the literal $D$-expression in Proposition 2.3. |
| `Papers/arxiv_2506_03025/Operators.lean` | Named operators $\Pi_m^{\mathrm{Pad}}$, $\hat{\Pi}_d^{\mathrm{Pad}}$, $\Pi_m^{\mathrm{Fek}}$, $\hat{\Pi}_d^{\mathrm{Fek}}$, $\Pi_m^{\mathrm{Leja}}$, $\hat{\Pi}_d^{\mathrm{Leja}}$ and their exact histopolation, projector idempotence, operator-norm, Lebesgue inequality, $\zeta_d + \eta_d$ bound, and row-reordering theorems. |
