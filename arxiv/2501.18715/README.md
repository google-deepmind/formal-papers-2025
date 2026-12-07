# chebgreen: Learning and Interpolating Continuous Empirical Green's Functions from Data

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, algorithms, and error
analysis of `arXiv:2501.18715v5` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Observations on the compiled text of `main.tex`
(`arXiv:2501.18715v5`):

1. **Order-1 R-equivalence boundary limit (`main.tex:247`)**:
   The rectangular approximate distance function uses the harmonic combination
   $\alpha(x, s) = (\beta_1^{-1} + \beta_2^{-1} + \beta_3^{-1} + \beta_4^{-1})^{-1}$, which is
   indeterminate by division by zero on the boundary where $\beta_i = 0$ for some edge $i$
   (and under Lean's totalized $0^{-1} = 0$, the unguarded formula would evaluate to a positive
   value when one $\beta_i = 0$ and the other three are positive). In the rationalized algebraic
   form $\beta_1 \beta_2 \beta_3 \beta_4 / \sum_i \prod_{j \neq i} \beta_j$, it extends
   continuously by $0$ to the boundary, and we formalize `rEquiv4` and `rectADF` with this
   continuous boundary extension (`rEquiv4_eq_mul_div`, `continuous_rectADF`).

2. **Algorithm 2 Step 3.2 notation typo and Step 4 post-ordering (`main.tex:476, 486`)**:
   In Algorithm 2 Step 3.2 (`main.tex:476`), the text prints
   $\{[\Gamma^{\mathcal{U}}_j, \Gamma^{\mathcal{U}}_j]\}_{j=1}^{N_{\text{models}}}$ with a
   duplicated left symbol; the formalization interpolates the right tangent vectors
   $\Gamma^{\mathcal{V}}_j$ defined on `main.tex:473` (`interpRightQuasimatrix`). In addition,
   Step 4 (`main.tex:486`) orders the retracted singular functions and values against the
   reference basis $\mathcal{U}_0$; `alg2Left`, `alg2Right`, and `alg2SingularValues` formalize
   this post-ordering via `greedyMatch`, preserving Stiefel membership, `sveIntegralOp`, and
   exact node reproduction (`alg2_sveIntegralOp_eq`, `alg2_sveIntegralOp_at_node`).

3. **Helmholtz mode-swap non-resonance guards (`main.tex:504–505`)**:
   For the 1D Dirichlet Helmholtz operator $\mathcal{L}_\theta = d^2/dx^2 + \theta^2$ on $[0, 1]$,
   $\sigma_k(\theta) = 1 / (\theta^2 - (k\pi)^2)$ has a pole at the Dirichlet eigenvalues
   $\theta = k\pi$ (where the Green's function does not exist). The prose statement in
   `main.tex:505` omits the non-resonance conditions $\theta \ne \pi$ and $\theta \ne 2\pi$ when
   stating $|\sigma_1| > |\sigma_2| \iff \theta < \sqrt{5/2}\,\pi$ and
   $|\sigma_1| \le |\sigma_2| \iff \theta \ge \sqrt{5/2}\,\pi$. Accordingly,
   `helmholtz_mode_swap_iff` and `helmholtz_mode_swap_ge_iff` include explicit guards
   `θ ≠ Real.pi` and `θ ≠ 2 * Real.pi`, and `helmholtzSingularValue_denom_eq_zero_iff`
   characterizes the denominator zeros at $\theta = k\pi$ for $\theta \ge 0$.

4. **Quadratic retraction constant along rays (`Proposition 2`, `main.tex:593–601`)**:
   The printed statement asks for the bound $\|R(x, t\eta) - (x + t\eta)\|_H \le L t^2 \|\eta\|_H^2$
   with the same constant $L$ appearing in $\|D^2 R(x, 0)[\eta, \eta]\| \le L \|\eta\|^2$ without a
   factor of $\frac{1}{2}$, which follows strictly by Taylor's theorem whenever $L > 0$: since
   the second-order Taylor remainder satisfies
   $\|R(x, t\eta) - (x + t\eta) - \frac{1}{2} D^2 R(x, 0)[t\eta, t\eta]\| = o(t^2)$, choosing
   $\delta > 0$ small enough absorbs the $o(t^2)$ remainder into the strict slack $(1 - \frac{1}{2})
   L t^2 \|\eta\|^2 = \frac{1}{2} L t^2 \|\eta\|^2$ whenever $\eta \neq 0$ (`quadratic_retraction_error`).
   (Notice that `L > 0` already appears in the paper statement; at $\eta = 0$ both sides vanish.)

5. **Open-ball injectivity radius vs. finite-dimensional Euclidean Stiefel conjecture (`Lemma 1` &
   `Proposition 1`, `main.tex:560–577`, `905–961`)**:
   Lemma 1 cites Harms and Mennucci (2012) for the injectivity radius $\pi$ of the
   infinite-dimensional Hilbert–Stiefel manifold $S_K(L^2(\Omega))$ as a reduction from the
   finite-dimensional Euclidean Stiefel manifolds $S_K(\mathbb{R}^m)$ ($m \ge K + 1$), with the
   standard non-degeneracy conditions $K \ge 1$ and $a < b$ (since $r_{\mathrm{inj}}(S_0) \ne \pi$
   and $r_{\mathrm{inj}}(S_1(\mathbb{R})) \ne \pi$). Stoye and Zimmermann (`arXiv:2403.03782`,
   2024) established injectivity-radius bounds for $S_K(\mathbb{R}^m)$ and noted the full
   injectivity radius $\pi$ for $K \ge 2$ on $S_K(\mathbb{R}^m)$ in the Euclidean metric remains
   open/conjectural in general. Accordingly, `lemma1_injectivityRadius_one_pi`,
   `lemma1_geodesicDist_eq_norm_one`, `prop1_cubic_tangentProj_error_one`,
   `prop1_cubic_tangentProj_error_image_one`, and `combined_algorithm2_error_bound_one` are proved
   unconditionally for $K = 1$, while for arbitrary $K \ge 1$ the formalization states these results
   explicitly conditional on `HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K` (see
   `## Conditional Hypotheses` below).

6. **Poisson piecewise guard typo (`Section 4.1`, `main.tex:686`)**:
   The display of the closed-form Dirichlet Green's function for $-u'' = f$ on $[0, 1]$ prints
   the second branch guard as $x > x$ instead of $x > s$. Formalizing the intended standard
   symmetric expression `poissonGreen x s = min x s * (1 - max x s)` (`s (1 - x)` when $s < x$)
   matches the exact boundary-value problem verified in `poissonGreen_integral_solves_bvp`.

## Conditional Hypotheses

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom kernel axioms. For general frame rank $K \ge 2$, the open
finite-dimensional Euclidean Stiefel injectivity-radius conjecture is passed as an explicit named
`: Prop` hypothesis binder rather than assumed as an axiom:

- **`HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K`** (`arXiv:2403.03782`, Stoye and
  Zimmermann 2024, `PaperLib.Geometry.Riemannian.HilbertStiefel.TangentProjectionError`): asserts
  that for every $m \ge K + 1$, the finite-dimensional Stiefel manifold $S_K(\mathbb{R}^m)$
  equipped with the induced Euclidean (Frobenius) metric has injectivity radius $\pi$.
  - **Unconditional case ($K = 1$)**: proved unconditionally in
    `HilbertStiefel.finiteDimStiefelInjectivityRadiusHypothesis_one`, yielding unconditional
    theorems `lemma1_injectivityRadius_one_pi`, `lemma1_geodesicDist_eq_norm_one`,
    `prop1_cubic_tangentProj_error_one`, `prop1_cubic_tangentProj_error_image_one`,
    `combined_algorithm2_error_bound_one`, and `intended_domain_nonvacuity_rank_one`.
  - **Conditional declarations ($K \ge 1$)**: `lemma1_injectivityRadius_pi_of_rank_of_hypothesis`,
    `lemma1_injectivityRadius_pi_of_hypothesis`, `lemma1_geodesicDist_eq_norm_of_hypothesis`,
    `prop1_cubic_tangentProj_error_of_hypothesis`,
    `prop1_cubic_tangentProj_error_image_of_hypothesis`,
    `combined_algorithm2_error_bound_of_hypothesis`, and `intended_domain_nonvacuity_rank_two` take
    `(hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)` explicitly, while proving the
    Harms–Mennucci infinite-to-finite reduction and downstream bounds unconditionally from `hfin`.

## Source & Attribution

- **Title**: *chebgreen: Learning and Interpolating Continuous Empirical Green's Functions from Data*
- **Author(s)**: Harshwardhan Praveen, Jacob Brown, Christopher Earls
- **Copyright**: Copyright © 2025 Harshwardhan Praveen, Jacob Brown, Christopher Earls (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18715 (`arXiv:2501.18715v5`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Assumptions

All declarations in `Papers/arxiv_2501_18715/` compile with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), backed by shared paper-independent
foundations in `PaperLib/Geometry/Riemannian/HilbertStiefel/`,
`PaperLib/Analysis/Calculus/HermiteGenocchi/DividedDifference`,
`PaperLib/Analysis/Calculus/SecondOrderTaylor`, and `PaperLib/Analysis/Matrix/CompactSVD`.

- Numerical PDE training experiments, empirical benchmark plots, and timing/convergence figures in
  Section 4 of the paper are experimental artifacts outside the scope of deductive mathematical
  theorems; exact analytical reference solutions (Helmholtz singular-value mode swap and 1D Poisson
  closed-form Dirichlet Green's function and BVP verification) are formalized in
  `InterpolationScheme.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_18715/L2Quasimatrix.lean` | `L2Space`, `QuasimatrixSpace`, infinite dimension of $L^2([a,b])$, Theorem 1 tangent projection, GP kernels, Rvachev/Biswas–Shapiro ADFs, Chebyshev nodes, Householder reflectors, Algorithm 1 SVE |
| `Papers/arxiv_2501_18715/InterpolationScheme.lean` | Superposition operator, relative error metrics, Algorithm 2 manifold interpolation (nearest reference, greedy matching, sign alignment, SVE invariance, tangent lift, Lagrange interpolation, `qf` retraction, Step 4 post-ordering), Helmholtz mode swap, 1D Poisson Green's function BVP |
| `Papers/arxiv_2501_18715/ErrorAnalysis.lean` | Lemma 1 ($r_{\mathrm{inj}} = \pi$), Proposition 1 (cubic tangent-projection error), Proposition 2 & Lemma 2 (quadratic `qf` retraction error), Hermite–Genocchi Lagrange interpolation error, combined interpolation bound, non-degenerate $L^2([0,1])$ domain witnesses |
