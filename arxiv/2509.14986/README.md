# A Discrete Approach to Zhang's Projection Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A discrete approach to Zhang's projection inequality* (`arXiv:2509.14986v1`),
covering all theorems, propositions, lemmas, corollaries, and key remarks across Sections 1–6.
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no external axiomatized theorems or open-conjecture hypotheses.

## Formalization Notes

All notes below refer to the compiled LaTeX source
`DiscreteZhangsInequality-Arxiv.tex` of
*A discrete approach to Zhang's projection inequality* (`arXiv:2509.14986v1`, 2025).

### 1. Missing Factor `(n + 1)⁻¹` in Section 1 Remark (lines 232–238)

- **Source location**: Section 1, second remark (`DiscreteZhangsInequality-Arxiv.tex`, lines 232–238).
- **Note**: Assuming $G_{n-1}(P_{e_n^\perp}(K)) = 1$ (so $P_{e_n^\perp}(K) \cap \mathbb{Z}^n = \{y_0\}$),
  the displayed equation at line 235 writes
  $$n \int_0^\infty r^{n-1} \mu(K \cap (r e_n + K))\,dr = \frac{1}{n + 1} \mathrm{vol}_1(K \cap (y_0 + \langle e_n \rangle))^{n+1} = \frac{(\mu(S_{e_n}(K)))^{n+1}}{(G_{n-1}(P_{e_n^\perp}(K)))^n}.$$
  Since $\mu(S_{e_n}(K)) = \mathrm{vol}_1(K \cap (y_0 + \langle e_n \rangle))$ and
  $G_{n-1}(P_{e_n^\perp}(K)) = 1$, the second equality omits the factor $\frac{1}{n + 1}$.
- **Counterexample**: In `Papers.arxiv_2509_14986.DiscreteZhang`
  (`remark_single_proj_lattice_factor_counterexample`), the convex body
  $K = [0, 1/2] \times [0, 1] \subseteq \mathbb{R}^2$ attains its maximum fiber length along $e_2$
  at $0$ with $G_1(P_{e_2^\perp}(K)) = 1$ and $\mu(S_{e_2}(K)) = 1$, yet the left-hand side equals
  $1/3 \neq 1$.
- **Formalization**: The exact identity with the factor $\frac{1}{n + 1}$ restored is proved in
  `Papers.arxiv_2509_14986.DiscreteZhang` (`identities_sum_of_proj_latticeCount_eq_one`).

### 2. Infimum Construction in the Proof of Lemma `lem:existenceDiscreter0` (lines 1205, 1229–1268)

- **Source location**: Section 5, proof of Lemma `lem:existenceDiscreter0`
  (`DiscreteZhangsInequality-Arxiv.tex`, lines 1205 and 1229–1268).
- **Note**: The statement of Lemma `lem:existenceDiscreter0` holds as stated, but the proof
  defines $\tilde{r}_0(p) = \inf \{r \ge 0 : \tilde{f}(r) \le g_p(r)\}$ and sets $r_0(p) = \tilde{r}_0(p)$
  whenever $\tilde{r}_0(p) < M$, claiming $g_p(k) \ge f(k)$ for all $k \in \mathbb{N}$ with
  $r_0(p) \le k \le M$. When $\tilde{f}(0) = G_{n-1}(P_{e_n^\perp}(K)) = g_p(0)$, this infimum is
  $\tilde{r}_0(p) = 0$, which makes $\lambda = r_0(p)/r = 0$ in the discrete Brunn–Minkowski step
  and does not yield $g_p(k) \ge f(k)$ for $1 \le k \le M$.
- **Counterexample**: In `Papers.arxiv_2509_14986.PurelyDiscreteZhang`
  (`exists_zero_inf_crossing_failure`), the convex body $K = [-1, 0] \times [-2, 2] \subseteq \mathbb{R}^2$
  satisfies $0 \in P_{e_2^\perp}(K)$ and hypotheses `(H)` with $M = 2 \ge 1$; for $p = 1$,
  $m_0(1) = 5$ satisfies Lemma `lem:Existencem0` and $\inf \{r \ge 0 : \tilde{f}(r) \le g_1(r)\} = 0$,
  yet $g_1(1) = 8/5 < 2 = f(1)$.
- **Formalization**: Restricting the infimum to strictly positive radii,
  $\tilde{r}_0(p) = \inf \{r > 0 : \tilde{f}(r) \le g_p(r)\}$, ensures $\tilde{r}_0(p) > 0$
  unconditionally by right local constancy of $\tilde{f}$ at $0$
  (`steinerCubeSliceCount_locallyConst_right`), so $\lambda = \tilde{r}_0(p)/r \in (0, 1)$ is
  strictly positive; taking $r_0(p) = M + 1/2$ in the $\tilde{r}_0(p) = M$, $f(M) > g_p(M)$ subcase
  then completes the proof of Lemma `lem:existenceDiscreter0` (`exists_crossing_discrete_berwald`).

### 3. Coordinate Direction `e_2` vs. `e_1` in the Section 6 Non-Reversibility Remark (lines 1561–1572)

- **Source location**: Section 6, remark following Proposition `prop:ConvexityBallBodies`
  (`DiscreteZhangsInequality-Arxiv.tex`, lines 1561–1572).
- **Note**: For the triangle
  $K = \mathrm{conv}\{(0, 0), (1/2, 1), (1/2, -1)\} \subseteq \mathbb{R}^2$, where
  $K \cap \mathbb{Z}^2 = \{(0, 0)\}$ and $\mathrm{conv}(K_p(\tilde{g}_K)) = -K$, line 1565 states
  $\mathrm{conv}(K_p(\tilde{g}_K)) = -K \subseteq \{x \in \mathbb{R}^2 : \langle x, e_2 \rangle \le 0\}$
  and tests radial functions in direction $e_2$. However, $(-1/2, 1) \in -K$ satisfies
  $\langle (-1/2, 1), e_2 \rangle = 1 > 0$.
- **Counterexample**: `Papers.arxiv_2509_14986.DiscreteCovariogramBallBodies`
  (`remark_reverse_inclusion_e2_counterexample`) verifies
  $(-1/2, 1) \in \mathrm{conv}(K_p(\tilde{g}_K))$ with $\langle (-1/2, 1), e_2 \rangle = 1 > 0$ for
  every $p > 0$.
- **Formalization**: Testing in direction $e_1$ (where $-K \subseteq \{x \in \mathbb{R}^2 : \langle x, e_1 \rangle \le 0\}$
  while $\rho_{K_p(\tilde{g}_{K + C_2})}(e_1) > 0$) establishes the intended non-inclusion
  $K_p(\tilde{g}_{K + C_2}) \not\subseteq c\,\mathrm{conv}(K_p(\tilde{g}_K))$ for every $c > 0$
  and $p > 0$ (`not_ballBody_add_cube_subset_smul_convexHull_remarkTriangle`).

## Source & Attribution

- **Title**: *A discrete approach to Zhang's projection inequality*
- **Author(s)**: David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi
- **Copyright**: Copyright © 2025 David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14986 (`arXiv:2509.14986v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical results in
`DiscreteZhangsInequality-Arxiv.tex` (`arXiv:2509.14986v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable geometric prerequisites in `PaperLib`**:
  - `PaperLib.Geometry.IsotropicConvex.Berwald.{Basic,HarmonicMean,Inequality,FullRange}`:
    real binomial coefficients, 1D harmonic-mean Borell–Brascamp–Lieb inequality, Berwald's
    inequality for concave functions on convex bodies across $-1 < p \le q$, and Ball-body
    inclusions for the covariogram function.
  - `PaperLib.Geometry.Convex.LatticeBrunnMinkowski.{Basic,DiscreteBerwald}`:
    integer lattice point enumerator $G_n$ and lattice measure $dG_n$ on `EuclideanSpace ℝ (Fin n)`,
    open symmetric unit cube $C_n = (-1, 1)^n$, dilation volume and Riemann-sum asymptotics,
    the Iglesias–Yepes Nicolàs–Zvavitch discrete Brunn–Minkowski inequality, the diamond envelope
    $f^\diamond$, and the discrete Berwald inequality.
- **Paper-specific results in `Papers.arxiv_2509_14986`**:
  - Coordinate splitting along $e_n$, hybrid measure $d\mu = dG_{n-1} \otimes dm_1$, Steiner
    symmetrization $S_{e_n}(K)$, and the comparison lemmas for $\mu$ and $G_n$.
  - Positive-exponent Berwald proof of the Gardner–Zhang pre-integration inequality, mixed-exponent
    Ball-body inequalities, and Zhang's projection inequality.
  - Hybrid-measure and lattice-point-enumerator discrete Zhang inequalities, together with an
    independent discrete-to-continuous recovery of the continuous pre-integration inequality.
  - Purely discrete Berwald and Zhang inequalities via the discrete beta sums $B_m(p)$ and an
    independent discrete-to-continuous recovery of the Steiner-form pre-integration inequality.
  - Keith Ball bodies of the discrete covariogram $\tilde{g}_K$ and $\tilde{g}_{K + C_n}$:
    convex-hull inclusion, non-reversibility example, homogeneous moment and volume identities,
    crossing-point lemma, Ball-body inclusion theorem, and $(K \cap \mathbb{Z}^n) - K$ corollary.

Three minor statement and proof-step discrepancies noted during formalization (each accompanied by
a verified counterexample and repair) are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2509_14986` | Umbrella re-exporting all seven paper modules |
| `Papers.arxiv_2509_14986.Preliminaries` | Coordinate projection `projCoord`, `fiberLength`, `hybridMeasure` ($\mu$), `steinerSymm` ($S_{e_n}$), `lem:MuSteiner`, `lem:muyGn` |
| `Papers.arxiv_2509_14986.ContinuousZhang` | Section 3: `lem:IdentitiesIntegral`, `thm:ZhangPreIntegration`, `thm:ZhangPreIntegration2`, `thm:DifferentInclusion`, `cor:Zhang` |
| `Papers.arxiv_2509_14986.DiscreteZhang` | Section 4 & §1 remarks: `lem:IdentitiesSum`, `thm:DiscreteZhangPreIntegration`, `cor:ZhangPreIntegrationLatticePoint`, `cor:DiscreteToContinuous` |
| `Papers.arxiv_2509_14986.PurelyDiscreteBerwald` | Section 5 (part 1): `discreteBetaSum` ($B_m(p)$), `lem:limit`, `rmk:Supports` (including planar hexagon), `lem:Existencem0`, `rmk:m0(p)>1` |
| `Papers.arxiv_2509_14986.PurelyDiscreteZhang` | Section 5 (part 2): `discreteAffineModel` ($g_p$), `lem:existenceDiscreter0`, `thm:CompletelyDiscreteBerwald`, `thm:PurelyDiscreteZhang`, `prop:FromPurelyDiscreteZhangDiscreteZhangToZhang` |
| `Papers.arxiv_2509_14986.DiscreteCovariogramBallBodies` | Section 6 (part 1): `discreteCovariogram` ($\tilde{g}_K$), `rmk:OnePoint`, `prop:ConvexityBallBodies`, reverse-inclusion remark, `lem:Volume K_n(gK)` |
| `Papers.arxiv_2509_14986.DiscreteCovariogramInclusion` | Section 6 (part 2): `rmk:RadialFunctionKcapZn-K`, `lem:r_0`, `thm:InclusionBallBodiesDiscreteCovariogram`, `cor:DifferenceBody` |

## Main Theorem Correspondence (`arXiv:2509.14986v1`)

| Source item | Declaration (`Papers.arxiv_2509_14986.*` or `PaperLib`) |
|:--- |:--- |
| `thm: BM_lattice_point_no_G(K)G(L)>0` | `Convex.discrete_brunn_minkowski` |
| `thm:Berwald` | `Convex.berwald_integral_rpow_le`, `Convex.berwald_integral_rpow_le_of_neg_one_lt` |
| `thm:BerwaldDiscrete` | `Convex.discrete_berwald`, `Convex.discrete_berwald_sum` |
| `lem:IdentitiesIntegral` | `identities_integral` |
| `thm:ZhangPreIntegration` | `zhang_pre_integration` |
| `thm:ZhangPreIntegration2` | `zhang_pre_integration_steiner` |
| `thm:DifferentInclusion` | `different_inclusion_pos`, `different_inclusion_zero_radial`, `different_inclusion_zero_integral` |
| `cor:Zhang` | `zhang_projection_inequality` |
| `lem:MuSteiner` | `hybridMeasure_real_steinerSymm`, `hybridMeasure_real_steinerSymm_add_cube_le` |
| `lem:muyGn` | `latticePointCount_sub_proj_le_hybridMeasure_real`, `hybridMeasure_real_le_latticePointCount_add_proj`, `tendsto_hybridMeasure_real_smul_add_div_rpow` |
| `lem:IdentitiesSum` | `inv_add_one_mul_integral_fiberLength_rpow_eq`, `mul_integral_rpow_hybridMeasure_inter_eq_steinerSymm`, `identities_sum_finset` |
| `thm:DiscreteZhangPreIntegration` | `discrete_zhang_pre_integration` |
| `cor:ZhangPreIntegrationLatticePoint` | `zhang_pre_integration_latticePointCount` |
| `cor:DiscreteToContinuous` | `zhang_pre_integration_of_discrete` |
| `lem:limit` | `tendsto_discreteBetaSum` |
| `lem:Existencem0` | `exists_m0` |
| `lem:existenceDiscreter0` | `exists_crossing_discrete_berwald` |
| `thm:CompletelyDiscreteBerwald` | `completely_discrete_berwald` |
| `thm:PurelyDiscreteZhang` | `purely_discrete_zhang` |
| `prop:FromPurelyDiscreteZhangDiscreteZhangToZhang` | `zhang_pre_integration_steiner_of_purely_discrete` |
| `prop:ConvexityBallBodies` | `convexHull_ballBody_discreteCovariogram_subset` |
| `lem:Volume K_n(gK)` | `integral_ballBody_discreteCovariogram_of_homogeneous`, `volume_real_ballBody_discreteCovariogram` |
| `lem:r_0` | `exists_crossing_discrete_covariogram` |
| `thm:InclusionBallBodiesDiscreteCovariogram` | `ballBody_discreteCovariogram_inclusion` |
| `cor:DifferenceBody` | `inter_int_sub_subset_ballBody_discreteCovariogram` |
