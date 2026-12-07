# Generalized Double Operator Integrals: Finite Dimensions (`arXiv:2503.16239v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shih-Yu Chang, *Generalized Double Operator Integrals: Finite Dimensions*,
compiled from `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`,
submitted `2025-03-20`; initial `v1` submission).

## Formalization Notes

All source citations below refer to compiled text before `\end{document}` (line 1925) in
`SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`, submitted
`2025-03-20`). Each note documents a mathematical statement discrepancy between the literal compiled
text and the true finite-dimensional statement, accompanied by a compiling Lean 4 counterexample on
canonical matrix, probability-measure, or analytic-function-algebra carriers and the sharp repaired
theorem(s).

### 1. Proposition 1 (Section 3.2, lines 367–375)

- **Source statement**: Decomposes $T_{\beta}^{\bm{X}_1,\bm{X}_2}(\bm{Y})$ as the four-term GDOI
  sum
  $$T_{\beta}^{\bm{X}_{1,\bm{P}},\bm{X}_{2,\bm{P}}}(\bm{Y}) +
    T_{\beta}^{\bm{X}_{1,\bm{P}},\bm{X}_{2,\bm{N}}}(\bm{Y}) +
    T_{\beta}^{\bm{X}_{1,\bm{N}},\bm{X}_{2,\bm{P}}}(\bm{Y}) +
    T_{\beta}^{\bm{X}_{1,\bm{N}},\bm{X}_{2,\bm{N}}}(\bm{Y})$$
  with $\bm{X}_{j,\bm{P}}, \bm{X}_{j,\bm{N}}$ substituted directly as parameter matrices.
- **Note**: The nilpotent component $\bm{X}_{j,\bm{N}}$ has spectrum $\{0\}$ (with spectral
  projector $\bm{I}$) rather than the nonzero eigenvalues $\lambda_{k_j}$ and projectors
  $\bm{P}_{k_j,i_j}$ of $\bm{X}_j$. Consequently, the three terms involving $\bm{X}_{j,\bm{N}}$
  evaluate $\beta$ and its partial derivatives at $0$ instead of $\lambda_{k_j}$, and
  $T_\beta^{\bm{X}_{1,\bm{N}},\bm{X}_{2,\bm{P}}}$ does not extract the $\bm{N}\text{–}\bm{P}$
  block of $T_\beta^{\bm{X}_1,\bm{X}_2}(\bm{Y})$.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_prop_decomp_param_parts`
  (`GDOIDefs.lean`) takes $\bm{X}_1 = 2\bm{I} + E_{01}$, $\bm{X}_2 = 3\bm{I} + E_{01}$ (both with
  nonzero nilpotent parts), $\bm{Y} = \bm{I}$, and the entire bivariate polynomial
  $\beta(z_1, z_2) = z_1$, giving $T_\beta^{\bm{X}_1,\bm{X}_2}(\bm{I}) = \bm{X}_1$ while the
  four-term parameter sum equals $2\bm{X}_1 \neq \bm{X}_1$.
- **Amended formalization**: `gdoi_eq_add_parts` splits `gdoi` into its four spectral blocks
  `gdoiPartPP`, `gdoiPartPN`, `gdoiPartNP`, `gdoiPartNN`, and
  `gdoiPartPP_eq_gdoi_semisimplePart` identifies the `PP` block with
  `gdoi β (semisimplePart X₁) (semisimplePart X₂) Y` (`GDOIDefs.lean`).

### 2. Lemma 1 (Section 3.2, lines 379–428)

- **Source statement**: Asserts linear independence of the four matrix families
  $\{\bm{P}_{k_1,i_1}\bm{Y}\bm{P}_{k_2,i_2}, \bm{P}_{k_1,i_1}\bm{Y}\bm{N}_{k_2,i_2}^{q_2},
    \bm{N}_{k_1,i_1}^{q_1}\bm{Y}\bm{P}_{k_2,i_2},
    \bm{N}_{k_1,i_1}^{q_1}\bm{Y}\bm{N}_{k_2,i_2}^{q_2}\}$
  for any fixed matrix $\bm{Y} \neq \bm{0}$.
- **Note**: For a fixed nonzero matrix $\bm{Y}$, $\bm{P}_{k_1,i_1}\bm{Y}\bm{P}_{k_2,i_2}$
  and the associated nilpotent products vanish on every sector $(\lambda_{k_1}, \lambda_{k_2})$
  orthogonal to the support of $\bm{Y}$. Linear independence holds unconditionally in the operator
  space $\mathrm{End}(\mathbb{C}^{n \times n})$, and at a fixed $\bm{Y}$ on sectors whose top-order
  product is nonzero.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_lemma_ind_fixed_Y`
  (`AlgebraicProperties.lean`) takes $\bm{X}_1 = \bm{X}_2 = \mathrm{diag}(0, 1)$ and
  $\bm{Y} = E_{00} \neq \bm{0}$, for which $\bm{P}_1\bm{Y}\bm{P}_1 = \bm{0}$.
- **Amended formalization**: `linearIndependent_spectralFactorOp` (in
  `Module.End ℂ (Matrix ι ι ℂ)`) and `spectralFactor_eval_coeff_eq_zero` (`AlgebraicProperties.lean`).

### 3. Quotient-Space Telescoping Hierarchy & Item 3 (Section 3.2, lines 644–654)

- **Source statement**: Writes
  $\mathcal{Q}_{(0,0),\dots,(0,0)} \subseteq \mathcal{Q}_{(1,0),(0,1),\dots} \subseteq \dots
    \subseteq \mathcal{Q}_{(m_1,n_1),\dots} \subseteq \mathcal{Q}_{\infty,\infty}$
  and states in item 3 that $\mathcal{Q}_{\infty,\infty}$ is trivial (contains only one equivalence
  class) because analytic functions are uniquely determined by all derivatives.
- **Note**: First, $\mathcal{Q}_m = \mathcal{O}(\mathcal{D}) / \mathcal{N}_m$ is a
  quotient algebra: enlarging derivative constraints $m \le m'$ shrinks the vanishing ideal
  $\mathcal{N}_{m'} \subseteq \mathcal{N}_m$, inducing canonical surjective quotient algebra
  homomorphisms $\mathcal{Q}_{m'} \to \mathcal{Q}_m$ in the opposite direction (with nontrivial
  kernel when $m < m'$), rather than subset inclusions $\mathcal{Q}_m \subseteq \mathcal{Q}_{m'}$.
  Second, on a connected domain such as $\mathbb{C}^2$, uniqueness of Taylor coefficients means the
  infinite-order vanishing ideal $\mathcal{N}_{\infty,\infty} = \{0\}$, so
  $\mathcal{Q}_{\infty,\infty} = \mathcal{O}(\mathcal{D}) / \{0\} \cong \mathcal{O}(\mathcal{D})$
  separates distinct analytic functions rather than collapsing to a single equivalence class.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_telescope_quotient` and
  `jetVanishingIdealInf_eq_bot_of_origin` (`AlgebraicProperties.lean`) witness both statements on
  `AnalyticBivarSubalgebra Set.univ` at `S = {(0, 0)}`: the canonical map
  `jetQuotientSurjMap : Q_{(1,0)} →ₐ[ℂ] Q_{(0,0)}` is surjective with nontrivial kernel (via
  $(z_1, z_2) \mapsto z_1$), while `jetVanishingIdealInf = ⊥` and `Q_{∞,∞}` separates every pair
  of distinct constants.
- **Amended formalization**: `jetVanishingIdealOfOrder_anti`, `jetQuotientSurjMap`,
  `jetQuotientSurjMap_surjective`, `jetVanishingIdealInf`, and
  `jetVanishingIdealInf_eq_bot_of_origin` (`AlgebraicProperties.lean`).

### 4. Theorem 4 (Section 4, upper and lower norm bounds, lines 828–935)

- **Source statement**: Claims for general matrices $\bm{X}_1, \bm{X}_2$ the projector-free upper
  bound (leading term $\max |\beta| \|\bm{Y}\|$) and the $\min$-based lower bound (leading term
  $\min \beta \|\bm{Y}\|$).
- **Note**: The proof sets
  $\left\|\sum \beta(\lambda_{k_1}, \lambda_{k_2}) \bm{P}_{k_1,i_1}\bm{Y}\bm{P}_{k_2,i_2}\right\|
  \le \max|\beta| \|\bm{Y}\|$ (and analogously pulls out $\min \beta$ in the lower bound), which
  holds when the spectral projectors are mutually orthogonal projections (Hermitian/normal
  matrices), but fails for non-Hermitian matrices with oblique spectral projectors ($\|\bm{P}\| > 1$).
- **Counterexamples**: `Papers.arxiv_2503_16239.counterexample_thm_gdoi_norm_upper` and
  `counterexample_thm_gdoi_norm_lower` (`NormBounds.lean`) construct explicit $2 \times 2$
  diagonalizable non-Hermitian matrices with zero nilpotent parts and entire bivariate polynomial
  symbols ($\beta(z_1, z_2) = 1 - 2z_1$ and $\beta(z_1, z_2) = 1 + z_1$) violating both the
  projector-free upper bound and the $\min$-based lower bound.
- **Amended formalization**: `gdoi_norm_le_of_isHermitian` and `gdoi_norm_ge_min_of_isHermitian`
  for Hermitian matrices; `gdoi_norm_le` (explicitly incorporating spectral projector norms) and the
  unconditional reverse-triangle bound `gdoi_norm_lower_bound_perm` (`NormBounds.lean`).

### 5. Theorem 6 & Nilpotent Discrepancy Term (Section 5.1, lines 1040–1124)

- **Source statement**: Expresses the discrepancy $\mu(\bm{X}_1, \bm{X}_2, f)$ in
  $T_{f^{[1]}}^{\bm{X}_1,\bm{X}_2}(\bm{X}_1 - \bm{X}_2) -
    T_{f^{[1]}}^{\bm{X}_{1,\bm{P}},\bm{X}_{2,\bm{P}}}(\bm{X}_{1,\bm{P}} - \bm{X}_{2,\bm{P}})$
  as $T_{f(x_1)}^{\bm{X}_{1,\bm{N}},\bm{X}_{2,\bm{P}}}(\bm{I}) -
    T_{f(x_2)}^{\bm{X}_{1,\bm{P}},\bm{X}_{2,\bm{N}}}(\bm{I})$.
- **Note**: As in Proposition 1, evaluating a GDOI with parameter matrix $\bm{X}_{j,\bm{N}}$
  replaces every eigenvalue $\lambda_{k_j}$ of $\bm{X}_j$ by $0$ (and includes the zeroth-order
  projector terms $f(0)\bm{I}$), whereas the actual Taylor nilpotent remainder evaluates
  $f^{(q_j)}(\lambda_{k_j})/q_j!$ at each eigenvalue $\lambda_{k_j}$ of $\bm{X}_j$ for
  $1 \le q_j < m_{k_j}$.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_thm_pert_formula_diff_doi`
  (`Perturbation.lean`) takes $\bm{X}_1 = 2\bm{I} + E_{01}$ ($\lambda_1 = 2$, $N_1 = E_{01}$),
  $\bm{X}_2 = 3\bm{I}$ ($\lambda_2 = 3$), and the entire polynomial $f(z) = z^2$, for which
  `muTerm f X₁ X₂` equals $4 E_{01}$ whereas the literal parameter-substituted expression drops
  $\lambda_1 = 2$ and evaluates to $N_1^2 - \bm{0}^2 = \bm{0}$.
- **Amended formalization**: `muTerm`, `pert_formula_diff_eq_convDOI_add_muTerm`, and
  `pert_formula_diff_eq_convDOI_add_muTerm_of_disj` (`Perturbation.lean`).

### 6. Proposition 2 (Section 5.1, lines 1198–1213)

- **Source statement**: States that if $(\ell_1, \ell_2, r) = (0, 0, 0)$ for
  $\mu(\bm{X}_1, \bm{X}_2, f)$, then both $\bm{X}_1$ and $\bm{X}_2$ are Hermitian.
- **Note**: While Hermitian $\bm{X}_1, \bm{X}_2$ always yield $\mu = 0$ and
  $(\ell_1, \ell_2, r) = (0, 0, 0)$, the converse fails whenever $\bm{X}_1, \bm{X}_2$ are
  non-Hermitian diagonalizable matrices (zero nilpotent parts), even for non-constant entire $f$ and
  disjoint spectra.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_prop_gdoi_div_doi_hermitian`
  (`Perturbation.lean`) takes non-Hermitian diagonalizable
  $\bm{X}_1 = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ ($\sigma(\bm{X}_1) = \{0, 1\}$),
  $\bm{X}_2 = 2\bm{I}$ ($\sigma(\bm{X}_2) = \{2\}$), and the entire function $f = \mathrm{id}$
  ($f'(z) = 1 \neq 0$), satisfying `deviationTriple f X₁ X₂ = 0` while `¬ X₁.IsHermitian`.
- **Amended formalization**: `deviationTriple_eq_zero_iff` and
  `deviationTriple_eq_zero_of_isHermitian` (`Perturbation.lean`).

### 7. Proposition 3 (Section 5.1, lines 1232–1244)

- **Source statement**: Claims that when all $\bm{N}_{k_1,i_1}, \bm{N}_{k_2,i_2}$ are strictly
  lower (or strictly upper) triangular, $\mu(\bm{X}_1, \bm{X}_2, f)$ is nilpotent with exact
  degree $\max_{k_1,i_1,k_2,i_2}[m_{k_1,i_1}, m_{k_2,i_2}]$.
- **Note**: Strict triangularity implies that $\mu(\bm{X}_1, \bm{X}_2, f)$ is strictly
  triangular and hence nilpotent with `nilpotencyClass` at most $n$, but its nilpotency class need
  not equal — or even be bounded above by — $\max(m_{k_1,i_1}, m_{k_2,i_2})$: non-commuting
  strictly upper-triangular nilpotents of class $2$ can have difference of nilpotency class $3$
  (and conversely higher-order terms can also vanish when $f' = 0$).
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_prop_strict_triangular_exact_degree`
  (`Perturbation.lean`) takes $3 \times 3$ matrices $\bm{X}_1 = E_{01}$ ($\sigma(\bm{X}_1) = \{0\}$,
  $m_1 = 2$), $\bm{X}_2 = \bm{I} + E_{12}$ ($\sigma(\bm{X}_2) = \{1\}$, $m_2 = 2$), and the entire
  function $f = \mathrm{id}$, giving $\mu = E_{01} - E_{12}$ with $\mu^2 = -E_{02} \neq \bm{0}$ and
  $\mu^3 = \bm{0}$, so $\mathrm{nilpotencyClass}(\mu) = 3 > \max(2, 2) = 2$.
- **Amended formalization**: `muTerm_isNilpotent_of_strictUpperTriangular` and
  `muTerm_isNilpotent_of_strictLowerTriangular` (`Perturbation.lean`).

### 8. Proposition 4 (Section 5.1, lines 1248–1280)

- **Source statement**: Claims that if all $\bm{N}_{k_1,i_1}$ and $\bm{N}_{k_2,i_2}$ pairwise
  commute, $\mu(\bm{X}_1, \bm{X}_2, f)$ is nilpotent with exact index
  $\min[n, \max m_{k_1,i_1} + \max m_{k_2,i_2}]$.
- **Note**: First, for $\bm{A}_1^{m_1} = \bm{0}$ and $\bm{A}_2^{m_2} = \bm{0}$ commuting,
  $(\bm{A}_1 - \bm{A}_2)^{m_1 + m_2 - 1} = \bm{0}$ (not merely power $m_1 + m_2$), because every
  binomial index $0 \le j \le m_1 + m_2 - 1$ satisfies $j \ge m_1$ or $m_1 + m_2 - 1 - j \ge m_2$.
  Second, `nilpotencyClass` is only bounded above by $\min(n, m_1 + m_2 - 1)$ rather than equal to
  $\min(n, m_1 + m_2)$.
- **Counterexample**: `Papers.arxiv_2503_16239.counterexample_prop_commutative_exact_index`
  (`Perturbation.lean`) takes $4 \times 4$ matrices $\bm{X}_1 = E_{01}$ ($\sigma(\bm{X}_1) = \{0\}$,
  $m_1 = 2$), $\bm{X}_2 = \bm{I} + E_{23}$ ($\sigma(\bm{X}_2) = \{1\}$, $m_2 = 2$, disjoint
  spectra), and entire $f = \mathrm{id}$, giving $\mu = E_{01} - E_{23} \neq \bm{0}$ with
  $\mu^2 = \bm{0}$, so $\mathrm{nilpotencyClass}(\mu) = 2 < \min(4, 2 + 2) = 4$.
- **Amended formalization**: `muTerm_isNilpotent_of_commute` with sharp bound
  `min (Fintype.card ι) (m₁ + m₂ - 1)` (`Perturbation.lean`).

### 9. Theorem 7 (Section 5.2, upper and lower Lipschitz bounds, lines 1287–1351)

- **Source statement**: Applies Theorem 4 directly to deduce projector-free Lipschitz upper bounds
  and $\min$-based lower bounds for $\|f(\bm{X}_1) - f(\bm{X}_2)\|$.
- **Note**: Like Theorem 4, both bounds hold when $\bm{X}_1, \bm{X}_2$ are Hermitian, but fail for
  non-Hermitian matrices with oblique spectral projectors ($\|\bm{P}\| > 1$) even when all nilpotent
  parts vanish.
- **Counterexamples**: `Papers.arxiv_2503_16239.counterexample_thm_lipschitz_upper` and
  `counterexample_thm_lipschitz_lower` (`LipschitzBounds.lean`).
- **Amended formalization**: `lipschitz_norm_le_of_isHermitian`,
  `lipschitz_norm_ge_min_of_isHermitian`, `lipschitz_norm_le`, and `lipschitz_norm_lower_bound_perm`
  (`LipschitzBounds.lean`).

### 10. Theorem 8 (Section 6, lines 1373–1429) & Theorem 9 (Section 6, lines 1465–1494)

- **Source statements**: Theorem 8 asserts projector-free upper bounds and $\min$-based lower
  bounds for $\|T_\beta^{\bm{X}_1,\bm{X}_2,\bm{X}_3}(\bm{Y}_1, \bm{Y}_2)\|$. Theorem 9
  states $T_{f^{[1]}}^{\bm{X}_{1,\ell_1},\bm{X}_{2,\ell_2}}(\bm{Y}) \to
  T_{f^{[1]}}^{\bm{X}_1,\bm{X}_2}(\bm{Y})$ without explicit analyticity hypotheses on $f$, and
  deduces its norm estimate from Theorem 8's projector-free upper bound.
- **Discrepancies**:
  1. Theorem 8's projector-free upper bound fails for non-Hermitian matrices with oblique spectral
     projectors even for entire polynomial symbols $\beta(z_1, z_2, z_3) = 1 - 2z_1$.
  2. Theorem 8's $\min$-based lower bound fails **even for Hermitian matrices** ($\bm{X}_1 =
     \bm{X}_2 = \bm{X}_3 = \bm{I}$, entire symbol $\beta \equiv 1$), because
     $\bm{P}_1 \bm{Y}_1 \bm{P}_2 \bm{Y}_2 \bm{P}_3 = \bm{Y}_1 \bm{Y}_2$ can vanish for nonzero
     orthogonal rank-1 matrices $\bm{Y}_1, \bm{Y}_2$.
  3. Theorem 9's proof cannot rely on Theorem 8's projector-free upper bound for non-Hermitian
     matrices, and for non-Hermitian limits $f$ must be analytic on a neighborhood of the limit
     spectra (see Entry 11 below for non-analytic symbols).
- **Counterexamples**: `Papers.arxiv_2503_16239.counterexample_thm_gtoi_norm_upper` and
  `counterexample_thm_gtoi_norm_lower_hermitian` (`GTOI.lean`).
- **Amended formalization**: `gtoi_norm_le_of_isHermitian`, `gtoi_norm_le`, and
  `gtoi_norm_lower_bound_perm` (`GTOI.lean`), and the unconditional Dunford–Riesz proof of Theorem 9
  (`tendsto_gdoi_dividedDiff`, `tendsto_gdoi_dividedDiff_prod` in `Continuity.lean`).

### 11. Lemma 6(ii), Monomial Divided-Difference Identity, and Theorem 10 (Section 6, lines 1507–1619)

- **Source statements**:
  1. Lemma 6(ii) (lines 1507–1512) states that $\|\beta_\ell - \beta\|_\infty \to 0$ implies
     $T_{\beta_\ell}^{\bm{X}_1,\bm{X}_2}(\bm{Y}) \to T_\beta^{\bm{X}_1,\bm{X}_2}(\bm{Y})$.
  2. In the proof of Theorem 10 (line 1564), the monomial divided difference is written
     $f^{[1]}_{k_1}(x_1, x_2) \define \frac{x_1^{k_1} - x_2^{k_2}}{x_1 - x_2}$ (exponent typo
     $x_2^{k_2}$ in place of $x_2^{k_1}$).
  3. Theorem 10 (lines 1539–1619) states $T_\beta^{\bm{X}_{1,\ell_1},\bm{X}_{2,\ell_2}}(\bm{Y}) \to
     T_\beta^{\bm{X}_1,\bm{X}_2}(\bm{Y})$ as $\bm{X}_{j,\ell_j} \to \bm{X}_j$ without Hermitian or
     analyticity hypotheses on $\beta$.
- **Discrepancies**:
  1. When $\beta_\ell, \beta$ are holomorphic on a fixed open neighborhood $\mathcal{D} \subseteq
     \mathbb{C}^2$ containing $\Lambda_{\bm{X}_1} \times \Lambda_{\bm{X}_2}$ and converge uniformly
     on $\mathcal{D}$, Cauchy's polydisc estimates force all partial derivatives to converge at the
     spectrum, so Lemma 6(ii) **holds unconditionally for all matrices** (proved in
     `tendsto_gdoi_of_tendsto_symbol_analyticOnNhd` and `tendsto_gdoi_of_uniform_analyticOnNhd`).
     However, when uniform convergence holds only on $\mathbb{R}^2$ (as in Theorem 10's real
     Weierstrass approximation step on line 1573) or only in $C^0(\mathbb{C}^2)$ without complex
     analyticity, derivatives at real eigenvalues of defective non-Hermitian matrices can diverge:
     entire symbols $\beta_n(z_1, z_2) = \frac{1}{n+1}\sin((n+1)^2 z_1)$ satisfy
     $\sup_{\mathbb{R}^2} |\beta_n| \le \frac{1}{n+1} \to 0$ yet $\partial_{z_1}\beta_n(0, 0) =
     n + 1 \to \infty$, and globally continuous symbols
     $\beta_n(z_1, z_2) = \frac{(n+1)z_1}{1 + (n+1)^4 |z_1|^2}$ satisfy
     $\sup_{\mathbb{C}^2} |\beta_n| \le \frac{1}{n+1} \to 0$ with $\partial_{z_1}\beta_n(0, 0) =
     n + 1 \to \infty$.
  2. In the monomial divided-difference recurrence on line 1560, the identity requires
     $f^{[1]}_{k_1}(x_1, x_2) = (x_1^{k_1} - x_2^{k_1}) / (x_1 - x_2)$.
  3. Without Hermitian parameter matrices or analyticity of $\beta$ near the limit spectra,
     continuity in $(\bm{X}_1, \bm{X}_2)$ fails even when every approximating matrix is
     diagonalizable with simple eigenvalues converging to a defective limit.
- **Counterexamples**: `Papers.arxiv_2503_16239.counterexample_lemma_continuity_symbol_nonHermitian`,
  `counterexample_lemma_continuity_symbol_global_continuous`, and
  `counterexample_thm_continuity_nonanalytic_nonHermitian` (`Continuity.lean`).
- **Amended formalization**: `tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`,
  `tendsto_gdoi_of_uniform_analyticOnNhd`, `tendsto_gdoi_of_tendsto_symbol_isHermitian`,
  `tendsto_gdoi_of_tendsto_bivarPartialDeriv`, `tendsto_gdoi_of_isHermitian`,
  `tendsto_gdoi_of_analyticOnNhd` (`Continuity.lean`), and `monomialDivDiff_eq_div`
  (`AuxiliaryLemmas.lean`).

### 12. Theorem 11, Lemma 7, Lemma 8, and Theorem 12 (Section 7, lines 1645–1919)

- **Source statements**:
  1. Theorem 11 (Section 7.1, lines 1645–1716) bounds the tail probability
     $\mathrm{Pr}(\|f(\bm{X}_1) - f(\bm{X}_2)\| \ge \delta)$ for independent random matrices
     $\bm{X}_1, \bm{X}_2$ via Theorem 7 without spectral projector weights, pulling uniform bounds
     on the nilpotent powers and spectrum out of expectations.
  2. Lemma 7 (Section 7.2, lines 1730–1784) claims
     $\|\bm{X}_1 - \bm{X}_2\| \le C_{\Lambda,\omega}\|\bm{X}_1 - \bm{X}_2\|^\omega$ for all
     $\bm{X}_1, \bm{X}_2$ with spectra in a bounded domain $\Lambda$ and
     $\|\bm{X}_1 - \bm{X}_2\| \ge \nu$.
  3. Lemma 8 (Section 7.2, lines 1787–1856) bounds the Lipschitz seminorm $D_1(f)$ on a bounded
     domain $\Lambda$ by $C'_{\Lambda,\omega} D_\omega(f)$ without requiring a positive separation
     lower bound when $0 < \omega < 1$.
  4. Theorem 12 (Section 7.2, lines 1861–1919) derives the $\omega$-Hölder bound via Theorem 7,
     Lemma 7, and Lemma 8 without projector norms or explicit separation/norm bounds $\nu, \nu', M$.
- **Discrepancies**:
  1. In Theorem 11, omitting the projector norm sums causes the literal Markov tail bound to fail
     for genuinely non-constant independent random matrices (`Ω = Bool × Bool` under the uniform
     product probability measure, `ProbabilityTheory.IndepFun X₁ X₂ P`, entire polynomial
     $f(z) = -(z - 1)(z - 2)(z - 3)/6$, disjoint spectra, and zero nilpotent parts); additionally,
     pulling $B_1, \dots, B_4$ outside $\mathbb{E}[\cdot]$ requires the spectral derivative,
     projector, and nilpotent norm bounds to hold $P$-almost everywhere uniformly (whereas
     stochastic independence of $\bm{X}_1$ and $\bm{X}_2$ is not required).
  2. In Lemma 7, when $0 < \omega < 1$, restricting spectra to a bounded set $\Lambda$ does not
     bound $\|\bm{X}_1 - \bm{X}_2\|$ across non-Hermitian nilpotent matrices (all of which have
     spectrum $\{0\}$); an explicit upper bound $\|\bm{X}_1 - \bm{X}_2\| \le M$ (automatic for
     Hermitian matrices via $2\sqrt{n}\,R$) is needed for $0 < \omega < 1$, and $C_{\Lambda,\omega}$
     depends on $(\nu, M, \omega)$.
  3. In Lemma 8, when $0 < \omega < 1$, the bound $D_1(f) \le (\nu')^{\omega - 1} D_\omega(f)$
     requires pairwise separation $\nu' \le \|x - y\|$ across distinct points of $\Lambda$ (or
     restriction to pairs separated by $\nu'$, such as separated finite spectra), and the constant
     depends on $(\nu', \omega)$ as well as $\Lambda$.
  4. In Theorem 12, the projector-free upper bound fails for non-Hermitian matrices without spectral
     projector weights, and requires the separation hypotheses $\nu \le \|\bm{X}_1 - \bm{X}_2\|$
     (for $\omega \ge 1$) and $\nu' \le |\lambda_1 - \lambda_2|$ (for $0 < \omega < 1$, making
     $C'_{\Lambda,\omega}$ depend on $\nu'$ and $\omega$ as well as $\Lambda$).
- **Counterexamples**: `Papers.arxiv_2503_16239.counterexample_thm_lipschitz_rm_projector_free`
  (`RandomMatrixBounds.lean`),
  `Papers.arxiv_2503_16239.counterexample_lemma_matrix_diff_bound_unbounded_nilpotent`
  (`AuxiliaryLemmas.lean`), and `Papers.arxiv_2503_16239.counterexample_thm_holder_upper`
  (`HolderEstimation.lean`).
- **Amended formalization**: `lipschitz_tail_bound_random_hermitian` and
  `lipschitz_tail_bound_random_matrices` (`RandomMatrixBounds.lean`); `matrix_diff_le_const_rpow`,
  `matrix_diff_le_const_rpow_of_isHermitian`, `lipschitzQuotient_le_domainHolderSeminorm`,
  `domainHolderSeminorm_one_le_const_mul`, and
  `sup_bipartite_lipschitzQuotient_le_const_mul_domainHolderSeminorm` (`AuxiliaryLemmas.lean`); and
  `holder_norm_le_of_isHermitian`, `holder_norm_le_of_isHermitian_lt_one`, and `holder_norm_le`
  (`HolderEstimation.lean`).

## Source & Attribution

- **Title**: *Generalized Double Operator Integrals: Finite Dimensions*
- **Author(s)**: Shih-Yu Chang
- **Copyright**: Copyright © 2025 Shih-Yu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16239 (`arXiv:2503.16239v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, corollary, adjusted formulation, and counterexample in this
  formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero custom axioms.
- **Coverage**: All 25 formalizable compiled mathematical results of `SpecialCase_and_DOI_v6.tex`
  (1 Corollary, 8 Lemmas, 4 Propositions, and 12 Theorems, together with all named DOI/GDOI/GTOI/jet
  definitions and equations through `\end{document}` at line 1925) are formalized inside
  `namespace Papers.arxiv_2503_16239`.
- **Canonical carriers**: Built directly on Jordan–Chevalley spectral projectors
  (`Module.End.spectralProj`, `Module.End.semisimplePart`, `Module.End.nilpotentPart`), Mathlib's
  `nilpotencyClass`, polydisc Cauchy–Taylor series (`Complex.cauchyPowerCoeff`,
  `Complex.holomorphicTaylorCoeff`), complex domain Hölder seminorms
  (`Complex.domainHolderSeminorm`, `HolderOnWith`), Frobenius norm (`Matrix.frobenius_norm_mul`),
  stochastic independence (`ProbabilityTheory.IndepFun`), complex Bochner and interval integrals,
  and Stone–Weierstrass approximation.
- **Discrepancies & repairs**: Where literal statements in the source preprint fail without
  additional hypotheses (such as Hermitian symmetry, complex-open analyticity of the symbol,
  explicit projector norm weights, spectral separation, or quotient map direction), both the sharp
  amended theorem and a compiling counterexample on genuine matrix, probability-measure, or
  analytic-function-algebra carriers are proved and documented in `## Formalization Notes`.

## Module Architecture

The umbrella module `Papers/arxiv_2503_16239.lean` exports 13 concrete leaf modules under
`Papers/arxiv_2503_16239/`:

1. `SpectralDecomp.lean` — Jordan–Chevalley spectral decomposition (`eigFinset`, `spectralProj`,
   `semisimplePart`, `nilpotentPart`, `spectralNilp`), nilpotency-class bounds via
   `nilpotencyClass`, complex partial derivatives (`bivarPartialDeriv`, `trivarPartialDeriv`), and
   `matrixFun`.
2. `MultivarCalculus.lean` — multivariable partial derivatives `multivarPartialDeriv`, Cauchy
   polydisc derivative estimate `norm_bivarPartialDeriv_le`, polydisc Taylor convergence
   `hasSum_multivar_taylor`, `spectralFactor`, and Theorem 1 (`multivarMatrixFun`,
   `orderedAnalyticEval`).
3. `GDOIDefs.lean` — conventional DOIs (`convDOI`, `convDOIReal`, `convDOILeft`, `convDOIRight`),
   Theorem 2 (`bivarMatrixFun_eq_four_parts`), `gdoi` and its `PP`/`PN`/`NP`/`NN` sectors, and
   Proposition 1 (`gdoiPartPP_eq_gdoi_semisimplePart`, `counterexample_prop_decomp_param_parts`).
4. `AuxiliaryLemmas.lean` — Lemma 3 (`converse_triangle_frobenius_norm_perm`), Lemma 4
   (`DeviationTriple`), commuting and strictly triangular nilpotency lemmas, Lemma 7 matrix
   difference power bounds, Lemma 8 Hölder-to-Lipschitz bounds on `Complex.domainHolderSeminorm`,
   and bivariate monomial divided differences `monomialDivDiff`.
5. `AlgebraicProperties.lean` — Lemma 1 (`linearIndependent_spectralFactorOp`,
   `spectralFactor_eval_coeff_eq_zero`, `counterexample_lemma_ind_fixed_Y`), Lemma 2
   (`gdoiLinearMap_linear_comb`, `gdoiLinearMap_mul_eq_comp`), jet vanishing ideals
   `jetVanishingIdeal`, `jetVanishingIdealInf`, bivariate Hermite interpolation, and Theorem 3
   (`gdoiJetQuotientAlgEquiv`, `gdoiJetQuotientLinearEquiv`, `counterexample_telescope_quotient`).
6. `NormBounds.lean` — Theorem 4 Frobenius-norm bounds (`gdoi_norm_le_of_isHermitian`,
   `gdoi_norm_ge_min_of_isHermitian`, `gdoi_norm_le`, `gdoi_norm_lower_bound_perm`) and
   non-Hermitian counterexamples.
7. `Perturbation.lean` — analytic divided difference `dividedDiff`, Theorem 5
   (`pert_formula_dividedDiff`, `pert_formula`), Corollary 1 (`pert_formula_diff`), Theorem 6
   (`muTerm`, `pert_formula_diff_eq_convDOI_add_muTerm`), and Propositions 2–4.
8. `LipschitzBounds.lean` — Theorem 7 matrix Lipschitz estimates (`lipschitz_norm_le_of_isHermitian`,
   `lipschitz_norm_ge_min_of_isHermitian`, `lipschitz_norm_le`, `lipschitz_norm_lower_bound_perm`)
   and non-Hermitian counterexamples.
9. `GTOI.lean` — Generalized Triple Operator Integrals `gtoi`, eight-sector decomposition
   `gtoiPartsVec`, and Theorem 8 norm estimates (`gtoi_norm_le_of_isHermitian`, `gtoi_norm_le`,
   `gtoi_norm_lower_bound_perm`) with counterexamples.
10. `SecondDividedDiff.lean` — `secondDividedDiff` and Lemma 5 GTOI telescoping identities
    (`gdoi_dividedDiff_sub_left`, `gdoi_dividedDiff_sub_right`).
11. `Continuity.lean` — Dunford–Riesz contour integral continuity (`tendsto_gdoi_of_analyticOnNhd`),
    Theorem 9 (`tendsto_gdoi_dividedDiff`, `tendsto_gdoi_dividedDiff_prod`), Lemma 6
    (`tendsto_gdoi_of_tendsto_arg`, `tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`,
    `tendsto_gdoi_of_uniform_analyticOnNhd`, `tendsto_gdoi_of_tendsto_symbol_isHermitian`,
    `tendsto_gdoi_of_tendsto_bivarPartialDeriv`), and Theorem 10 (`tendsto_gdoi_of_isHermitian`,
    `tendsto_gdoi_of_isHermitian_prod`) with counterexamples.
12. `RandomMatrixBounds.lean` — Theorem 11 Markov-type tail bounds for random matrices
    (`lipschitz_tail_bound_random_hermitian`, `lipschitz_tail_bound_random_matrices`,
    `counterexample_thm_lipschitz_rm_projector_free`).
13. `HolderEstimation.lean` — Theorem 12 matrix Hölder estimates (`holder_norm_le_of_isHermitian`,
    `holder_norm_le_of_isHermitian_lt_one`, `holder_norm_le`, `counterexample_thm_holder_upper`).

## Section-to-Module Correspondence

| Compiled TeX Item (`SpecialCase_and_DOI_v6.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 2, Conventional DOI definitions & varieties | `GDOIDefs.lean` | `convDOI`, `convDOIReal`, `convDOILeft`, `convDOIRight`, `multivarMatrixFun_convDOI`, `orderedAnalyticEval_convDOI` |
| Sec. 2, Theorem 1 (L195–228) | `MultivarCalculus.lean` | `multivarMatrixFun`, `multivarMatrixFun_eq_kappa_split`, `hasSum_multivarMatrixFun_tsum`, `multivarMatrixFun_eq_orderedAnalyticEval` |
| Sec. 3.1, Theorem 2 (L301–330) & GDOI definition | `GDOIDefs.lean` | `bivarMatrixFun_eq_four_parts`, `gdoi`, `gdoi_eq_add_parts`, `gdoi_eq_convDOI_of_isHermitian`, `multivarMatrixFun_gdoi` |
| Sec. 3.2, Proposition 1 (L367–375) | `GDOIDefs.lean` | `gdoi_eq_add_parts`, `gdoiPartPP_eq_gdoi_semisimplePart`, `counterexample_prop_decomp_param_parts` |
| Sec. 3.2, Lemma 1 (L379–428) | `AlgebraicProperties.lean` | `linearIndependent_spectralFactorOp`, `spectralFactor_eval_coeff_eq_zero`, `counterexample_lemma_ind_fixed_Y` |
| Sec. 3.2, Lemma 2 (L459–557) | `AlgebraicProperties.lean` | `gdoiLinearMap_linear_comb`, `gdoiLinearMap_mul_eq_comp` |
| Sec. 3.2, Quotient-space hierarchy & Theorem 3 (L561–697) | `AlgebraicProperties.lean` | `AnalyticBivarSubalgebra`, `jetVanishingIdeal`, `jetVanishingIdealOfOrder_anti`, `jetQuotientSurjMap`, `jetVanishingIdealInf_eq_bot_of_origin`, `gdoiJetQuotientAlgEquiv`, `gdoiJetQuotientLinearEquiv`, `exists_poly_bivarPartialDeriv_eq`, `counterexample_telescope_quotient` |
| Sec. 4, Lemma 3 (L706–825) | `AuxiliaryLemmas.lean` | `le_norm_sum_frobenius`, `converse_triangle_frobenius_norm`, `converse_triangle_frobenius_norm_perm`, `exists_perm_antitone_norm` |
| Sec. 4, Theorem 4 (L828–935) | `NormBounds.lean` | `gdoi_norm_le_of_isHermitian`, `gdoi_norm_ge_min_of_isHermitian`, `gdoi_norm_le`, `gdoi_norm_lower_bound_perm`, `exists_gdoi_norm_lower_bound_sorted`, `counterexample_thm_gdoi_norm_upper`, `counterexample_thm_gdoi_norm_lower` |
| Sec. 5.1, Theorem 5 (L945–1018) | `Perturbation.lean` | `dividedDiff`, `pert_formula_dividedDiff`, `pert_formula` |
| Sec. 5.1, Corollary 1 (L1020–1034) | `Perturbation.lean` | `pert_formula_diff_dividedDiff`, `pert_formula_diff` |
| Sec. 5.1, Theorem 6 & Nilpotent discrepancy term (L1040–1116) | `Perturbation.lean` | `muTerm`, `pert_formula_diff_eq_convDOI_add_muTerm`, `pert_formula_diff_eq_convDOI_add_muTerm_of_disj`, `counterexample_thm_pert_formula_diff_doi` |
| Sec. 5.1, Lemma 4 (L1128–1194) | `AuxiliaryLemmas.lean` | `DeviationTriple`, `DeviationTriple.instLinearOrder`, `DeviationTriple.toLexOrderIso` |
| Sec. 5.1, Proposition 2 (L1198–1213) | `Perturbation.lean` | `deviationTriple`, `deviationTriple_eq_zero_iff`, `deviationTriple_eq_zero_of_isHermitian`, `counterexample_prop_gdoi_div_doi_hermitian` |
| Sec. 5.1, Proposition 3 (L1232–1244) | `Perturbation.lean` | `muTerm_isNilpotent_of_strictUpperTriangular`, `muTerm_isNilpotent_of_strictLowerTriangular`, `counterexample_prop_strict_triangular_exact_degree` |
| Sec. 5.1, Proposition 4 (L1248–1280) | `Perturbation.lean` | `muTerm_isNilpotent_of_commute`, `counterexample_prop_commutative_exact_index` |
| Sec. 5.2, Theorem 7 (L1287–1351) | `LipschitzBounds.lean` | `lipschitz_norm_le_of_isHermitian`, `lipschitz_norm_ge_min_of_isHermitian`, `lipschitz_norm_le`, `lipschitz_norm_lower_bound_perm`, `exists_lipschitz_norm_lower_bound_sorted`, `counterexample_thm_lipschitz_upper`, `counterexample_thm_lipschitz_lower` |
| Sec. 6, GTOI definition & Theorem 8 (L1358–1429) | `GTOI.lean` | `gtoi`, `gtoiPartsVec`, `gtoi_norm_le_of_isHermitian`, `gtoi_norm_le`, `gtoi_norm_lower_bound_perm`, `exists_gtoi_norm_lower_bound_sorted`, `counterexample_thm_gtoi_norm_upper`, `counterexample_thm_gtoi_norm_lower_hermitian` |
| Sec. 6, Lemma 5 (L1434–1461) | `SecondDividedDiff.lean` | `secondDividedDiff`, `gdoi_dividedDiff_sub_left`, `gdoi_dividedDiff_sub_right` |
| Sec. 6, Theorem 9 (L1465–1494) | `Continuity.lean` | `tendsto_gdoi_dividedDiff`, `tendsto_gdoi_dividedDiff_prod` |
| Sec. 6, Lemma 6 (L1498–1537) | `Continuity.lean` | `tendsto_gdoi_of_tendsto_arg`, `tendsto_gdoi_of_tendsto_symbol_analyticOnNhd`, `tendsto_gdoi_of_uniform_analyticOnNhd`, `tendsto_gdoi_of_tendsto_symbol_isHermitian`, `tendsto_gdoi_of_tendsto_bivarPartialDeriv`, `counterexample_lemma_continuity_symbol_nonHermitian`, `counterexample_lemma_continuity_symbol_global_continuous` |
| Sec. 6, Theorem 10 & Monomial divided difference (L1539–1619) | `Continuity.lean`, `AuxiliaryLemmas.lean` | `tendsto_gdoi_of_isHermitian`, `tendsto_gdoi_of_isHermitian_prod`, `tendsto_gdoi_of_analyticOnNhd`, `counterexample_thm_continuity_nonanalytic_nonHermitian`, `monomialDivDiff_eq_div` |
| Sec. 7.1, Theorem 11 (L1645–1716) | `RandomMatrixBounds.lean` | `lipschitz_tail_bound_random_hermitian`, `lipschitz_tail_bound_random_matrices`, `counterexample_thm_lipschitz_rm_projector_free` |
| Sec. 7.2, Lemma 7 (L1730–1784) | `AuxiliaryLemmas.lean` | `matrix_diff_le_const_rpow`, `matrix_diff_le_const_rpow_of_isHermitian`, `counterexample_lemma_matrix_diff_bound_unbounded_nilpotent` |
| Sec. 7.2, Lemma 8 (L1787–1856) | `AuxiliaryLemmas.lean` | `IsHolderOn`, `isHolderOn_iff_exists_holderOnWith`, `Complex.domainHolderSeminorm`, `lipschitzQuotient_le_domainHolderSeminorm`, `domainHolderSeminorm_one_le_const_mul`, `sup_bipartite_lipschitzQuotient_le_const_mul_domainHolderSeminorm` |
| Sec. 7.2, Theorem 12 (L1861–1919) | `HolderEstimation.lean` | `holder_norm_le_of_isHermitian`, `holder_norm_le_of_isHermitian_lt_one`, `holder_norm_le`, `counterexample_thm_holder_upper` |
