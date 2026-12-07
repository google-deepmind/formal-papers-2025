# Convergence of Ray- and Pixel-Driven Discretization Frameworks in the Strong Operator Topology (`arXiv:2503.03069`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled mathematical definitions, intermediate lemmas, consistency
analyses, and strong operator topology (SOT) convergence theorems in `arXiv:2503.03069`, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered Definitions (2.1, 2.3, 2.4, 2.5, 2.7), Lemmas (2.6, 3.5, 3.6, 3.8), Theorem 3.1,
Corollary 3.3, and Corollary 3.4 in Richard Huber, *"Convergence of Ray- and Pixel-Driven
Discretization Frameworks in the Strong Operator Topology"* (`arXiv:2503.03069`,
`balanced_resolutions.tex`) hold as stated and are formalized
without modification to their mathematical conclusions.

Below we record two minor boundary-margin prose discrepancies in non-theorem remarks/subsections,
each accompanied in `Papers/arxiv-2503.03069/DiscreteConsistency.lean` by both a counterexample to
the literal unguarded phrasing and the sharp boundary-guarded identity proved under standard Lean
axioms.

---

### 1. Remark 3.7 (`balanced_resolutions.tex`, lines 1121–1124): Coarse-Grid Boundary Condition for Discrete Zero-Order Consistency

- **Compiled source statement**: Remark 3.7 notes that the continuous zero-order data consistency
  relation
  $$\int_{-1}^1 [\mathcal{R} f](\phi_1, s)\,\mathrm{d}s = \int_{-1}^1 [\mathcal{R} f](\phi_2, s)\,\mathrm{d}s$$
  for angles $\phi_1, \phi_2 \in [0, \pi)$ and $f \in C_c^\infty(\Omega)$ (citing Ludwig 1966,
  `WOS:A1960WE64800004`) "is also satisfied by $\mathcal{R}_\delta^{\mathrm{pd}} f$ (evaluating
  these integrals leads precisely to the sums (15))."
- **Discrepancy on fixed coarse grids**: In Lemma 3.5 ($\mathrm{intpol}^{\mathrm{pd}}$),
  the exact partition-of-unity equality $\sum_{p=0}^{N_s - 1} \omega_{\delta_s}^{\mathrm{pd}}(x_{ij} \cdot \vartheta_q - s_p) = 1/\delta_s$
  requires $x_{ij} \cdot \vartheta_q \in [s_0, s_{N_s - 1}] = [-1 + \delta_s/2, 1 - \delta_s/2]$.
  For a fixed grid $\delta = (\delta_x, \delta_\phi, \delta_s)$ and an arbitrary
  $f \in C_c^\infty(\Omega)$ supported sufficiently close to $\partial\Omega$, a spatial pixel
  $X_{ij}$ intersecting $\mathrm{supp}(f)$ can have center $x_{ij}$ with
  $|x_{ij} \cdot \vartheta_{q_2}| > 1 - \delta_s / 2$ at one grid angle $\phi_{q_2}$ while
  $|x_{ij} \cdot \vartheta_{q_1}| \le 1 - \delta_s / 2$ at another grid angle $\phi_{q_1}$, causing
  the detector sum at $\phi_{q_2}$ to drop strictly below $1/\delta_s$.
- **Counterexample & sharp condition in Lean**:
  - `Papers.arxiv_2503_03069.exists_contDiff_compactSupport_pixelRadonFn_integral_ne` exhibits an
    explicit uniform `SinogramGrid` ($N_x = 2, N_\phi = 2, N_s = 2$) and a smooth nonnegative bump
    function $f \in C_c^\infty(\Omega)$ whose discrete projections at $\phi_0 = 0$ and
    $\phi_1 = \pi/4$ have strictly unequal detector integrals over $(-1, 1)$.
  - `Papers.arxiv_2503_03069.integral_pixelRadonFn_eq_setIntegral_spatialDomain` and
    `Papers.arxiv_2503_03069.integral_pixelRadonFn_angle_invariant` prove that whenever
    $\mathrm{supp}(f) \subset \overline{B(0, r)}$ with $r + \delta_x / \sqrt{2} \le 1 - \delta_s / 2$
    (which holds for all sufficiently fine grids once $f \in C_c^\infty(\Omega)$ is fixed), every
    overlapping pixel center satisfies $|x_{ij} \cdot \vartheta_q| \le 1 - \delta_s / 2$ and
    $\int_{-1}^1 [\mathcal{R}_\delta^{\mathrm{pd}} f](\phi, s)\,\mathrm{d}s = \int_\Omega f(x)\,\mathrm{d}x$
    for all $\phi \in [a, b)$.

---

### 2. Section 4.2.2 (`balanced_resolutions.tex`, lines 1851–1853): Typographical Reciprocal in Constant-Sinogram Ring Condition

- **Compiled source statement**: In the constant-sinogram ($g \equiv 1$) backprojection discussion,
  line 1852 states that
  $$F_q^{\mathrm{pd}}(ij) := \delta_s \sum_{p=0}^{N_s - 1} \omega_{\delta_s}^{\mathrm{pd}}(\phi_q, x_{ij} \cdot \vartheta_q - s_p)$$
  equals $1$ if $|x_{ij}| \le 1 - \frac{1}{\delta_s}$ (and consequently
  $|x_{ij} \cdot \vartheta_\phi| \le 1 - \frac{1}{\delta_s}$).
- **Typographical slip**: Since $N_s \ge 1$ implies $\delta_s = 2 / N_s \in (0, 2]$, one has
  $1 - 1 / \delta_s \le 1 / 2$ (and $1 - 1/\delta_s \le 0$ for all $N_s \ge 2$), whereas the
  detector endpoints in Lemma 3.5 ($\mathrm{intpol}^{\mathrm{pd}}$) are $s_0 = -1 + \delta_s / 2$ and
  $s_{N_s - 1} = 1 - \delta_s / 2$. Moreover, at $N_s = 1$ ($\delta_s = 2$), one has
  $1 - 1/\delta_s = 1/2 > 0 = 1 - \delta_s/2$, so $|x_{ij}| \le 1 - 1/\delta_s$ does not even imply
  $F_q^{\mathrm{pd}}(ij) = 1$ in general. The intended interior-disk condition matching Lemma 3.5
  ($\mathrm{intpol}^{\mathrm{pd}}$) is $\|x_{ij}\| \le 1 - \frac{\delta_s}{2}$.
- **Counterexample & sharp condition in Lean**:
  - `Papers.arxiv_2503_03069.exists_grid_pixelBackprojFactor_ne_one_of_le_one_sub_inv_deltaS`
    constructs a `SinogramGrid` ($N_x = 4, N_\phi = 1, N_s = 1$, $\delta_s = 2$) and pixel $(2, 2)$
    with $\|x_{2,2}\| = \sqrt{2}/4 \le 1/2 = 1 - 1/\delta_s$ for which
    $F_0^{\mathrm{pd}}(2, 2) = 7/8 \ne 1$.
  - `Papers.arxiv_2503_03069.pixelBackprojFactor_eq_one` and
    `Papers.arxiv_2503_03069.pixelBackprojFn_const_one` prove under the sharp condition
    $\|x_{ij}\| \le 1 - \delta_s / 2$ that $F_q^{\mathrm{pd}}(ij) = 1$ for every angle index $q$ and
    $(\mathcal{R}_\delta^{\mathrm{pd}*} 1)(x) = \pi$ on the interior of $X_{ij}$.

## Source & Attribution

- **Title**: *Convergence of Ray- and Pixel-Driven Discretization Frameworks in the Strong Operator Topology*
- **Author(s)**: Richard Huber
- **Copyright**: Copyright © 2025 Richard Huber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03069v4 (`arXiv:2503.03069v4`); DOI: https://doi.org/10.3934/ipi.2026007; Inverse Problems and Imaging
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

This directory (`Papers/arxiv-2503.03069/`) and umbrella module (`Papers/arxiv-2503.03069.lean`)
formalize the compiled paper `balanced_resolutions.tex` in the
namespace `Papers.arxiv_2503_03069`:

1. **Continuous Radon and Backprojection Geometry (§2.1)**:
   - Planar image domain $\Omega = B(0, 1) \subset \mathbb{R}^2$, limited-angle sinogram domain
     $\mathcal{S}_{\mathcal{A}} = [a, b) \times (-1, 1)$, full-angle sinogram domain
     $\mathcal{S} = [0, \pi) \times (-1, 1)$, and sparse-angle sinogram domain
     $\mathcal{S}_{\mathbb{F}} = \mathbb{F} \times (-1, 1)$.
   - Line geometry $L_{\phi, s} = \{x \in \mathbb{R}^2 \mid x \cdot \vartheta_\phi = s\}$ integrated
     against the 1D Hausdorff measure $\mathcal{H}^1$, continuous $L^2$ operators
     $\mathcal{R}, \mathcal{R}^*, \mathcal{R}_{\mathcal{A}}, \mathcal{R}_{\mathcal{A}}^*,
     \mathcal{R}_{\mathbb{F}}, \mathcal{R}_{\mathbb{F}}^*$, and Hilbert-space adjointness
     $\langle \mathcal{R} f, g \rangle_{L^2} = \langle f, \mathcal{R}^* g \rangle_{L^2}$.
2. **Convolutional Discretization Framework (§2.2)**:
   - Pixel squares $X_{ij}$, boundary-halved basis functions
     $u_{ij} = \chi_{X_{ij}} - \frac{1}{2}\chi_{\partial X_{ij}}$ (Remark 2.8), sinogram cells
     $\Phi_q \times S_p$, closed-form weight kernels $\omega_{\delta_x}^{\mathrm{rd}}$ and
     $\omega_{\delta_s}^{\mathrm{pd}}$ (Definition 2.5), intersection-length representation
     $\omega_{\delta_x}^{\mathrm{rd}}(\phi, x_{ij}\cdot\vartheta_\phi - s) = \frac{1}{\delta_x^2}
     \mathcal{H}^1(L_{\phi, s} \cap X_{ij})$ (Lemma 2.6), finite-rank operators
     $\mathcal{R}_\delta^\omega, \mathcal{R}_\delta^{\omega*}$ (Definition 2.7), discrete adjointness,
     and matrix representations $A, B$ with $A^\top = \frac{\delta_x^2}{\delta_\phi \delta_s} B$ on
     equidistant angular grids.
3. **Strong Operator Topology Convergence (§3)**:
   - Exactness on $U_\delta$ and detector interpolation identities (Lemma 3.5), ray and pixel row/column
     weight-sum estimates (Lemma 3.6), uniform operator-norm bounds across resolution-bounded grid
     families (Lemma 3.8), fixed-angle $L^2((-1, 1))$ slice modulus-of-continuity estimate for
     $\mathcal{R}_\delta^{\mathrm{pd}}$, smooth compact-support $L^2$ density via mollification, and
     the Banach–Steinhaus diagonal SOT criterion.
   - **Theorem 3.1** (full-angle SOT convergence for $\mathcal{R}_{\delta^n}^{\mathrm{rd}}$,
     $\mathcal{R}_{\delta^n}^{\mathrm{rd}*}$, $\mathcal{R}_{\delta^n}^{\mathrm{pd}*}$, and
     $\mathcal{R}_{\delta^n}^{\mathrm{pd}}$), **Corollary 3.3** (limited-angle SOT convergence),
     **Corollary 3.4** (sparse-angle SOT convergence without $\delta_\phi \to 0$), and concrete
     non-vacuity witnesses in balanced, unbalanced, and sparse-angle regimes.
4. **Matrix-Free Active Window Bounds & Numerical Analysis (§4)**:
   - Closed-form active pixel and active detector index intervals for Algorithms 1–2 (§4.1, Eqs.
     (31)–(32)), active set cardinality bounds $\le 2$ per row/angle, discrete zero-order consistency
     (Remark 3.7), and constant-sinogram backprojection identities and error rates (§4.2.2).

*(Note: lines 1451–1609 of `balanced_resolutions.tex` contain a `%`-commented draft section on
fanbeam discretizations that is excluded from the compiled LaTeX document.)*

All numbered Definitions, Lemmas, Theorem 3.1, Corollary 3.3, and Corollary 3.4 hold as stated.
Two minor boundary-margin prose remarks (Remark 3.7 and Section 4.2.2) are documented with both
counterexamples and sharp amended statements in [Formalization Notes](#formalization-notes).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Domains.lean` | Planar domains $\Omega, [-1, 1]^2, \mathcal{S}_{\mathcal{A}}, \mathcal{S}$, line geometry $L_{\phi, s}$, Hausdorff-measure integration, pixel squares $X_{ij}$, basis $u_{ij}$ |
| `Grids.lean` | `LimitedAngleGrid`, `SinogramGrid`, `SparseAngleSet`, `SparseAngleGrid`, angular/detector cells $\Phi_q, S_p$, `sparseSinogramMeasure` |
| `Defs.lean` | Weight functions `rayWeight` and `pixelWeight`, convolutional discrete operators, matrices $A, B$, active window intervals (Algorithms 1–2) |
| `IntersectionLength.lean` | Lemma 2.6 ($\mathcal{H}^1(L_{\phi, s} \cap X_{ij})$), Lemma 3.5 ($\mathrm{exact}^{\mathrm{rd}}$), active pixel cardinality $\le 2$, Lemma 3.6 ($\sum_{ij}^{\mathrm{rd}}, \sum_p^{\mathrm{rd}}$) |
| `ContinuousOperators.lean` | Hilbert spaces `ImageL2`, `LimitedSinogramL2`, `SinogramL2`, `SparseSinogramL2`, bounded continuous operators, adjointness, zero-order consistency |
| `PixelWeights.lean` | Lemma 3.5 ($P_{ijq}$ cases and $\mathrm{intpol}^{\mathrm{pd}}$), active detector cardinality $\le 2$, Lemma 3.6 ($\sum_{ij}^{\mathrm{pd}}$) |
| `PixelForwardEstimate.lean` | $L^2((-1, 1))$ slice modulus of continuity `sliceModulus` and fixed-angle pixel-driven $L^2$ slice approximation bound |
| `DiscreteOperators.lean` | Finite-rank $L^2$ operators `convRadonCLM`, `convBackprojCLM` and ray/pixel/sparse specializations, discrete adjointness, Lemma 3.8 ($\mathrm{BD}^{\mathrm{rd}}, \mathrm{BD}^{\mathrm{pd}}$) |
| `DiscreteConsistency.lean` | Remark 3.7 discrete zero-order consistency and Section 4.2.2 constant-sinogram backprojection identities, error bounds, and boundary counterexamples |
| `ForwardSmoothConvergence.lean` | Quantitative smooth-input $L^2$ approximation bounds for full, limited-angle, and sparse-angle ray- and pixel-driven forward operators |
| `BackprojSmoothConvergence.lean` | Quantitative smooth-input $L^2$ approximation bounds for full, limited-angle, and sparse-angle ray- and pixel-driven backprojection operators |
| `Convergence.lean` | Smooth $L^2$ density, Banach–Steinhaus diagonal SOT criterion, Corollary 3.3, Theorem 3.1, Corollary 3.4, and concrete non-vacuity witnesses |

## Source-to-Lean Correspondence

| Source Item (`balanced_resolutions.tex`) | Lean Declaration(s) (`Papers.arxiv_2503_03069.*`) |
|:--- |:--- |
| Definition 2.1 (Line $L_{\phi, s}$, unit circle $\vartheta_\phi, \vartheta_\phi^\perp$) | `radonDir`, `radonPerp`, `radonLine`, `radonLineParam`, `hausdorffMeasure_radonLine_inter` |
| Remark 2.2 (Antipodal reflection $L_{\phi + \pi, -s} = L_{\phi, s}$) | `radonDir_add_pi`, `radonLine_add_pi_neg`, `radonFn_add_pi_neg` |
| Definition 2.3 (Continuous Radon transform $\mathcal{R} : L^2(\Omega) \to L^2(\mathcal{S})$) | `radonFn`, `limitedRadonCLM`, `radonCLM`, `norm_radonCLM_le`, `sparseRadonCLM` |
| Definition 2.4 (Backprojection $\mathcal{R}^* : L^2(\mathcal{S}) \to L^2(\Omega)$ & adjointness) | `backprojectionFn`, `limitedBackprojectionCLM`, `backprojectionCLM`, `adjoint_limitedRadonCLM`, `adjoint_radonCLM`, `adjoint_sparseRadonCLM` |
| Definition 2.5 (Ray-driven and pixel-driven weight functions $\omega_{\delta_x}^{\mathrm{rd}}, \omega_{\delta_s}^{\mathrm{pd}}$) | `rayUpperS`, `rayLowerS`, `rayKappa`, `rayWeight`, `pixelWeight` |
| Lemma 2.6 (Intersection-length identity $\omega_{\delta_x}^{\mathrm{rd}}(\phi, x_{ij}\cdot\vartheta_\phi - s) = \delta_x^{-2}\mathcal{H}^1(L_{\phi, s} \cap X_{ij})$) | `rayWeight_eq_intersection_length`, `LimitedAngleGrid.rayWeight_eq_intersection_length` |
| Definition 2.7 (Convolutional discretizations $\mathcal{R}_\delta^\omega, \mathcal{R}_\delta^{\omega*}$ and matrices $A, B$) | `convRadonFn`, `convBackprojFn`, `convRadonCLM`, `convBackprojCLM`, `rayRadonCLM`, `pixelRadonCLM`, `rayBackprojCLM`, `pixelBackprojCLM`, `forwardMatrix`, `backprojMatrix`, `transpose_forwardMatrix_eq_smul_backprojMatrix` |
| Remark 2.8 (Boundary-halved pixel basis $u_{ij}$ and $\mathcal{H}^1$/Lebesgue null-set semantics) | `pixelBasis`, `pixelBasis_ae_eq_indicator`, `radonFn_pixelBasis_eq`, `radonFn_pixelBasis_ae_eq_indicator` |
| Theorem 3.1 ($\mathrm{conv}^{\mathrm{rd}}, \mathrm{conv}^{\mathrm{rd}*}, \mathrm{conv}^{\mathrm{pd}*}, \mathrm{conv}^{\mathrm{pd}}$) | `tendsto_full_rayRadonCLM`, `tendsto_full_rayBackprojCLM`, `tendsto_full_pixelBackprojCLM`, `tendsto_full_pixelRadonCLM` |
| Corollary 3.3 (Limited-angle SOT convergence on $\mathcal{S}_{\mathcal{A}}$) | `tendsto_rayRadonCLM`, `tendsto_rayBackprojCLM`, `tendsto_pixelBackprojCLM`, `tendsto_pixelRadonCLM` |
| Corollary 3.4 (Sparse-angle SOT convergence on $\mathcal{S}_{\mathbb{F}}$) | `tendsto_sparseRayRadonCLM`, `tendsto_sparseRayBackprojCLM`, `tendsto_sparsePixelBackprojCLM`, `tendsto_sparsePixelRadonCLM` |
| Lemma 3.5 ($\mathrm{exact}^{\mathrm{rd}}$, active detector set $P_{ijq}$, and $\mathrm{intpol}^{\mathrm{pd}}$) | `rayRadonFn_eq_radonFn_pixelProjection`, `sparseRayRadonFn_eq_radonFn_pixelProjection`, `activeBackprojDetectors_pixelWeight_cases`, `sum_pixelWeight_detectorCenter_eq_inv`, `sum_pixelWeight_detectorCenter_le_inv` |
| Lemma 3.6 ($\sum_{ij}^{\mathrm{rd}}$, $\sum_p^{\mathrm{rd}}$, and $\sum_{ij}^{\mathrm{pd}}$) | `sum_rayWeight_pixelCenter_le`, `sum_rayWeight_detectorCenter_mem_Icc`, `sum_rayWeight_detectorCenter_mem_Icc_general`, `sum_pixelWeight_pixelCenter_le` |
| Remark 3.7 (Zero-order angular moment consistency for $\mathcal{R} f$ and $\mathcal{R}_\delta^{\mathrm{pd}} f$) | `integral_radonFn_angle_invariant`, `integral_pixelRadonFn_angle_invariant`, `exists_contDiff_compactSupport_pixelRadonFn_integral_ne` (see `## Formalization Notes`) |
| Lemma 3.8 ($\mathrm{BD}^{\mathrm{rd}}$ and $\mathrm{BD}^{\mathrm{pd}}$ operator-norm bounds) | `norm_rayRadonCLM_le`, `norm_rayBackprojCLM_le`, `norm_pixelRadonCLM_le`, `norm_pixelBackprojCLM_le`, `csSup_norm_rayRadonCLM_le`, `csSup_norm_rayBackprojCLM_le`, `csSup_norm_pixelRadonCLM_le`, `csSup_norm_pixelBackprojCLM_le` |
| Algorithms 1–2 & §4.1 (Active index intervals and $\le 2$-sparsity) | `activeForwardPixels`, `mem_activeForwardPixels_rayWeight_coord_bounds`, `card_activeForwardPixels_rayWeight_le_two`, `activeBackprojDetectors`, `mem_activeBackprojDetectors_index_bounds`, `card_activeBackprojDetectors_pixelWeight_le_two` |
| Section 4.2.2 (Constant-sinogram backprojection $\mathcal{R}^* 1 = \pi$, $F_q^{\mathrm{pd}}, F_q^{\mathrm{rd}}$) | `backprojectionFn_const_one`, `pixelBackprojFactor_eq_one`, `pixelBackprojFn_const_one`, `exists_grid_pixelBackprojFactor_ne_one_of_le_one_sub_inv_deltaS`, `abs_rayBackprojFactor_sub_one_le`, `abs_rayBackprojFn_const_one_sub_pi_le` (see `## Formalization Notes`) |

*(Note: in `tendsto_pixelRadonCLM`, `tendsto_full_pixelRadonCLM`, and `tendsto_sparsePixelRadonCLM`,
the hypothesis $\delta_x^n \to 0$ is omitted because it follows directly from $\delta_s^n \to 0$
and $\delta_x^n / \delta_s^n \to 0$, strictly generalizing the source statement without unused
propositional hypotheses.)*
