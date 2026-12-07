# Nonsmooth Newton Methods with Effective Subspaces for Polyhedral Regularization (`arXiv:2511.16514v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton
methods with effective subspaces for polyhedral regularization* (`arXiv:2511.16514v3`).

## Source & Attribution

- **Title**: *Nonsmooth Newton methods with effective subspaces for polyhedral regularization*
- **Author(s)**: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H. Vu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.16514 (`arXiv:2511.16514v3`); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical results in Sections 2–4 and the analytical computations in Section 5.4 of
`main.tex` (`arXiv:2511.16514v3`) are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

Empirical benchmarks, solver runtime comparisons, and image reconstruction plots in Section 5
are outside theorem-proving scope; the analytical regularizer, proximal map,
conjugate, effective subspace, and Poisson KL divergence Hessian formulas of Section 5.4 are
formalized in `CompositeRegularizers.lean`.

Three compiled source formulas in `arXiv:2511.16514v3` whose hypotheses or constants require
sharpening are documented with explicit formal counterexamples in
[Formalization Notes](#formalization-notes) and `Errata.lean`, and their sharp versions are proved
in the corresponding paper modules; a fourth note records the FISTA extrapolation factor that was
corrected from `2` to `3` between `v1` and `v3`.

## Formalization Notes

### 1. Interior points in the $\ell_\infty$ normal-cone and effective-subspace formulas

- **Source location**: `main.tex`, Section 4, Example (ii),
  the normal-cone and effective-subspace equations for $g(x) = \|x\|_\infty$
  (`arXiv:2511.16514v3`).
- **Discrepancy**: For $g(x) = \|x\|_\infty$ with $g^* = \delta_{\mathbb{B}_{\|\cdot\|_1}}$, the
  formulas
  $$N_{\mathbb{B}_{\|\cdot\|_1}}(z) = \mathrm{cone}(\partial\|\cdot\|_1(z)), \qquad
    \mathrm{par}\,\partial g^*(z) = \mathbb{R}^{I(z)} \times \mathbb{R}(\mathrm{sign}(z_i))_{i \notin I(z)}$$
  are stated without restricting $z$ to the boundary $\|z\|_1 = 1$. At any interior point
  $z \in \mathbb{B}_{\|\cdot\|_1}$ with $\|z\|_1 < 1$, both the normal cone
  $N_{\mathbb{B}_{\|\cdot\|_1}}(z)$ and the effective subspace $\mathrm{par}\,\partial g^*(z)$
  equal $\{0\}$, whereas $\mathrm{cone}(\partial\|\cdot\|_1(z))$ and
  $\mathbb{R}^{I(z)} \times \mathbb{R}(\mathrm{sign}(z_i))_{i \notin I(z)}$ are nonzero.
- **Counterexample**: In `Errata.lean` (`Papers.arxiv_2511_16514.counterexample_normalCone_l1UnitBall_interior`,
  `Papers.arxiv_2511_16514.not_forall_normalCone_l1UnitBall_eq_cone_subdiff`,
  `Papers.arxiv_2511_16514.counterexample_effectiveSubspace_lInfFun_interior`,
  `Papers.arxiv_2511_16514.not_forall_effectiveSubspace_lInfFun_eq_signSpan`), for $z = (1/2, 0) \in \mathbb{B}_{\|\cdot\|_1} \subset \mathbb{R}^2$
  we have $z \neq 0$, $\|z\|_1 = 1/2 < 1$, and $w = (1, 0)$ lies in both
  $\mathrm{cone}(\partial\|\cdot\|_1(z))$ and the right-hand subspace of the effective-subspace formula,
  while $w \notin N_{\mathbb{B}_{\|\cdot\|_1}}(z) = \{0\}$ and $w \notin \mathrm{par}\,\partial g^*(z) = \{0\}$.
- **Sharp repair**: Formalized in `RegularizersBasic.lean` with both cases proved explicitly:
  - for $\|z\|_1 < 1$: `Papers.arxiv_2511_16514.normalCone_l1UnitBall_of_lt_one` ($N_{\mathbb{B}_{\|\cdot\|_1}}(z) = \{0\}$)
    and `Papers.arxiv_2511_16514.effectiveSubspace_lInfFun_of_lt_one` ($\mathrm{par}\,\partial g^*(z) = \{0\}$);
  - for $\|z\|_1 = 1$: `Papers.arxiv_2511_16514.normalCone_l1UnitBall_of_eq_one` and
    `Papers.arxiv_2511_16514.effectiveSubspace_lInfFun_of_eq_one`.

### 2. Boundary cardinality case in the sorted $\ell_1$ span formula

- **Source location**: `main.tex`, Section 4, Example (iii),
  Proposition 4.2 (the $\mathrm{span}\,\partial s_k(z)$ formula) (`arXiv:2511.16514v3`).
- **Discrepancy**: In the $|z|_{(k)} > 0$ branch of the $\mathrm{span}\,\partial s_k(z)$ formula in Proposition 4.2, the paper states
  $$\mathrm{span}\,\partial s_k(z) = \mathrm{span}\!\left\{v_k,\, \left(e_j - \frac{\mathrm{sign}(z_j)}{\mathrm{sign}(z_{m_k})} e_{m_k}\right)_{j \in E_k \setminus \{m_k\}}\right\}$$
  without distinguishing the boundary cardinality $k = |T_k| + |E_k|$. When $|z|_{(k)} > 0$ and
  $k = |T_k| + |E_k|$, the constraints $|v_i| \le 1$ and $\sum_{i \in E_k} |v_i| = k - |T_k| = |E_k|$
  force $|v_i| = 1$ (hence $v_i = \mathrm{sign}(z_i)$) for every $i \in E_k$, so $\partial s_k(z) = \{v_k\}$
  is a singleton and $\mathrm{span}\,\partial s_k(z) = \mathrm{span}\{v_k\}$ has dimension $1$.
  Whenever $|E_k| \ge 2$, the difference vectors $e_j - \frac{\mathrm{sign}(z_j)}{\mathrm{sign}(z_{m_k})} e_{m_k}$
  do not lie in $\mathrm{span}\,\partial s_k(z)$.
- **Counterexample**: In `Errata.lean` (`Papers.arxiv_2511_16514.counterexample_span_subdifferential_topKAbsSum_pos`,
  `Papers.arxiv_2511_16514.not_forall_span_subdifferential_topKAbsSum_pos`), on $\mathbb{R}^2$ with OSCAR weights
  $\lambda = (2, 1)$, $z = (3/2, 3/2) \in C_\lambda$, and active index $k = 2 \in A(z)$ (0-indexed
  `k = 1 : Fin 2`), we have $|z|_{(2)} = 3/2 > 0$, $T_2 = \emptyset$, $E_2 = \{1, 2\}$,
  $k = |T_2| + |E_2| = 2$, and $\partial s_2(z) = \{(1, 1)\}$. The vector
  $d = e_1 - e_2 = (1, -1)$ belongs to the unguarded right-hand side of Proposition 4.2,
  whereas $d \notin \mathrm{span}\,\partial s_2(z) = \mathrm{span}\{(1, 1)\}$ and
  $d \notin \mathrm{par}\,\partial g^*(z)$.
- **Sharp repair**: Formalized in `SortedL1.lean` by splitting the $|z|_{(k)} > 0$ case sharply:
  - when $k = |T_k| + |E_k|$: `Papers.arxiv_2511_16514.subdifferential_topKAbsSum_eq_singleton_of_pos_of_eq_card` and
    `Papers.arxiv_2511_16514.span_subdifferential_topKAbsSum_of_pos_of_eq_card` ($\mathrm{span}\,\partial s_k(z) = \mathrm{span}\{v_k\}$);
  - when $k < |T_k| + |E_k|$: `Papers.arxiv_2511_16514.span_subdifferential_topKAbsSum_of_pos_of_lt_card` (the full spanning
    formula of Proposition 4.2).
  The sorted $\ell_1$ effective-subspace formula (`Papers.arxiv_2511_16514.vectorSpan_subdifferential_fenchelConjugate_sortedL1Fun`) remains true
  verbatim.

### 3. Constant factor in the FISTA extrapolation bound (corrected in `v3`)

- **Source location**: `main.tex`, Section 3, the FISTA extrapolation bound
  and Corollary 3.9 (`arXiv:2511.16514v3`; numbered Corollary 3.6 in `v1`).
- **Version history**: For $\beta_k \in (0, 1]$ and $u_k = x_k + \beta_k(x_k - x_{k-1})$, the
  earlier `v1` manuscript bounded
  $$\|(1 + \beta_k)(x_k - \bar{x}) - \beta_k(x_{k-1} - \bar{x})\| \le 2 \max\{\|x_k - \bar{x}\|, \|x_{k-1} - \bar{x}\|\},$$
  underestimating the triangle-inequality factor $1 + 2\beta_k \le 3$ as $2$. This factor was
  already corrected from $2$ to $3$ in `arXiv:2511.16514v3` (along with the corresponding
  constants $\widetilde{C} = \frac{9\ell\eta^2}{2\kappa}$ and $\varepsilon$ in the proof of
  Corollary 3.9).
- **Sharpness witness**: In `Errata.lean` (`Papers.arxiv_2511_16514.counterexample_fista_extrapolate_bound`,
  `Papers.arxiv_2511_16514.counterexample_fista_extrapolate_bound_of_gt_half`,
  `Papers.arxiv_2511_16514.not_forall_fista_extrapolate_bound_two`), on $\mathbb{R}$ with $\bar{x} = 0$, $x_0 = -1$,
  $x_1 = 1$, and constant $\beta_k = b \in (1/2, 1]$, we have
  $\|u_1 - \bar{x}\| = 1 + 2b > 2 = 2 \max\{\|x_1 - \bar{x}\|, \|x_0 - \bar{x}\|\}$, attaining
  equality $\|u_1 - \bar{x}\| = 3 \max\{\|x_1 - \bar{x}\|, \|x_0 - \bar{x}\|\}$ at $b = 1$.
- **Formalization**: In `QuadraticConvergence.lean`, `Papers.arxiv_2511_16514.fista_approx_bound` establishes the sharp
  factor $3\eta$, and `Papers.arxiv_2511_16514.coro_fista_newton_quad_convergence` proves Corollary 3.9 verbatim with
  $\widetilde{C} = \frac{9\ell\eta^2}{2\kappa}$ and $0 < \varepsilon < \min\{1, 1/\widetilde{C}, r/(6\eta(1+\ell))\}$.

### 4. Missing positive-part clamp in the nonnegative $\ell_1$ proximal formula

- **Source location**: `main.tex`, Section 5.4, the nonnegative $\ell_1$ proximal operator formula
  (`arXiv:2511.16514v3`).
- **Discrepancy**: For $g(x) = \lambda \|x\|_1 + \delta_{\mathbb{R}^n_+}(x)$ with $\alpha, \lambda > 0$,
  the middle identity $P_{\mathbb{R}^n_+}(\mathbf{prox}_{\alpha\lambda\|\cdot\|_1}(v))$ is exact,
  but the expanded right-hand side $\max(0, \mathrm{sign}(v) \odot (|v| - \alpha\lambda))$ omits
  the inner positive-part clamp $\max(0, |v| - \alpha\lambda)$ from soft-thresholding. When
  $v_i < 0$ and $|v_i| < \alpha\lambda$, both factors $\mathrm{sign}(v_i)$ and $|v_i| - \alpha\lambda$
  are negative, yielding a strictly positive product instead of $0$.
- **Counterexample**: In `Errata.lean` (`Papers.arxiv_2511_16514.counterexample_proximalMap_nonnegL1Fun`,
  `Papers.arxiv_2511_16514.not_forall_proximalMap_nonnegL1Fun_paperFormula`), on $\mathbb{R}^1$ with $\lambda = 2$,
  $\alpha = 1$, and $v = (-1)$, the true proximal point is $\mathbf{prox}_{\alpha g}(v) = (0)$,
  whereas $\max(0, \mathrm{sign}(-1)(|-1| - 2)) = \max(0, (-1)(-1)) = 1 \neq 0$.
- **Sharp repair**: Formalized in `CompositeRegularizers.lean` as `Papers.arxiv_2511_16514.proximalMap_nonnegL1Fun`
  ($(\mathbf{prox}_{\alpha g}(v))_i = \max(0, v_i - \alpha\lambda)$) and
  `Papers.arxiv_2511_16514.proximalMap_nonnegL1Fun_eq_proj_softThreshold`
  ($(\mathbf{prox}_{\alpha g}(v))_i = \max(0, \mathrm{sign}(v_i) \max(0, |v_i| - \alpha\lambda))$).

## Paper Modules (`Papers/arxiv_2511_16514/`)

All declarations below live in `namespace Papers.arxiv_2511_16514`:

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Defs.lean` | Effective subspace `par(∂g*(z))` (Section 2, Eq. (4)), Hessian operator, quadratic Newton subproblem (Section 3, Eqs. (8)–(9)), coderivative Newton step (Algorithm 2; Section 3, Eqs. (2)–(3)), effective-subspace Newton (Algorithm 1), ISTA-Newton (Algorithm 3), FISTA-Newton (Algorithm 4; Section 3, Eq. (42)), and quadratic convergence (Section 2, Eq. (14)). |
| `QuadraticConvergence.lean` | Generalized-Hessian characterization of tilt stability (Theorem 2.2), composite effective-subspace tilt-stability criterion (Section 3, Eq. (11)), Theorem 3.1, ISTA-Newton Corollary 3.3, and FISTA-Newton Corollary 3.9 (Section 3, Eqs. (41)–(42)). |
| `ConvergenceRemarks.lean` | Section 3 non-degeneracy violation example on `ℝ²` (joint non-vacuity witness for Theorem 3.1 and Corollaries 3.3 and 3.9), Remark 3.4 (Differences: `ℓ₁` active-subspace vs. effective-subspace inclusion), and Remark 3.10 FISTA extrapolation rules (Section 3, Eqs. (46)–(47)). |
| `SubspaceIdentification.lean` | Primal-only characterization of `effectiveSubspace` bypassing `g*` (Section 3, Eq. (3.10)), Fenchel conjugate polyhedrality and relative-interior reciprocity, and Remark 3.4 (Similarities: Section 3, Eqs. (3.31)–(3.33) eventual identification `z_k ∈ ri ∂g(y_k)` and `L_k = T_{y_k} M(y_k) = T_{x̄} M(x̄)`). |
| `VaryingSubspaceExample.lean` | Section 3, Example 3.5: 2D composite problem at a degenerate tilt-stable minimizer with constant active subspace `ℝ × {0}`, alternating effective subspaces (`ℝ²` for even `k`, `ℝ × {0}` for odd `k`), and an unconditional converging Algorithm 1 sequence witness (`η = 1`). |
| `MethodComparisons.lean` | Proposition 3.6 (Section 3, Eqs. (35)–(36)) and Corollary 3.7 relating effective-subspace, coderivative-based, and SCD Newton methods for indicator and support functions of polyhedral convex sets, with 1D and 2D witnesses on `[-1, 1]` and `[-1, 1]²`. |
| `RegularizersBasic.lean` | Proposition 4.1 for support functions, Section 4 Example (i) (`ℓ₁` norm: Eqs. (1)–(2)), and Section 4 Example (ii) (`ℓ∞` norm: Eqs. (3)–(6), sharp interior and boundary cases). |
| `SortedL1.lean` | Section 4 Example (iii): sorted `ℓ₁` norm (Eq. (7), SLOPE and OSCAR weights), dual ball `C_λ` (Eq. (8)), active-constraint normal cone (Eq. (9)), Proposition 4.2 on `∂s_k(z)` and both positive-threshold cardinality branches of `span ∂s_k(z)`, and Eqs. (10)–(16). |
| `CompositeRegularizers.lean` | Proposition 4.3 (Section 4, Eqs. (17)–(18)) for composite polyhedral regularizers `h ∘ K`, Section 4 Example (iv) (1D total variation semi-norm: Eqs. (21)–(24)), and Section 5.4 nonnegative `ℓ₁` regularizer (nonnegative `ℓ₁` proximal formula, conjugate/effective subspace, and Poisson KL Hessian, Eq. (2)). |
| `Errata.lean` | Explicit counterexamples on canonical Euclidean carriers for the formulas documented in [Formalization Notes](#formalization-notes). |

## Supporting Reusable Library Modules (`PaperLib/Optimization/VariationalAnalysis/`)

Paper-independent convex and variational analysis prerequisites developed for this formalization
under standard Lean axioms:

- `PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction`: polyhedral convex functions,
  finite-max and epigraph characterizations, polyhedrality of conjugates, linear precompositions,
  and local face/subdifferential stability.
- `PaperLib.Optimization.VariationalAnalysis.TiltStability`: tilt-stable local minimizers,
  equivalence with strong metric regularity of the subdifferential, and the generalized-Hessian
  lower-definiteness characterization.
- `PaperLib.Optimization.VariationalAnalysis.SubspaceContainingDeriv`: graphical derivatives,
  SCD regularity, and subspace-containing derivatives for polyhedral subdifferentials.
- `PaperLib.Optimization.VariationalAnalysis.PolyhedralSecondOrder`: second-order
  subdifferentials and coderivative calculus for polyhedral convex functions and composite sums
  `f + g`.
