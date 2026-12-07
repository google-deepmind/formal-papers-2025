# Unisolvence of Randomized MultiQuadric Kansa Collocation for Convection-Diffusion with Mixed Boundary Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in **Maryam Mohammadi, Alvise Sommariva, and Marco Vianello**, *Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion with mixed boundary conditions* (`arXiv:2503.00963`).

## Formalization Notes

The following minor statement discrepancy was noted in the compiled LaTeX source (`main.tex`) of Maryam Mohammadi, Alvise Sommariva, and Marco Vianello, *Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion with mixed boundary conditions* (`arXiv:2503.00963`, 2025-03-02). None affects Theorem 1 or the main mathematical conclusions of the paper.

### 1. Base-`e` Exponential Paired with Base-`10` Logarithm in the Trial-Averaged Geometric Mean RMSE Formula

- **Source location**: `arXiv:2503.00963`, Section 3 (`main.tex`, lines 204–205).
- **Note**: Line 204 defines the accuracy metric in prose as *"the geometric mean of Root Mean Square Errors"*, yet the inline formula on line 205 writes
  $$\mathrm{RMSE}_{\mathrm{av}} = \exp\!\left(\frac{1}{m} \sum_{l=1}^m \log_{10}\!\left(\sqrt{\sum_j (u_j - \tilde{u}_{j,l})^2 / N}\right)\right),$$
  pairing the natural exponential $\exp(x) = e^x$ with the base-$10$ logarithm $\log_{10}$. For positive trial errors $\mathrm{RMSE}_l > 0$, this expression evaluates to $\left(\prod_{l=1}^m \mathrm{RMSE}_l\right)^{1 / (m \ln 10)}$ rather than the geometric mean $\left(\prod_{l=1}^m \mathrm{RMSE}_l\right)^{1/m} = \exp\!\left(\frac{1}{m}\sum_{l=1}^m \ln \mathrm{RMSE}_l\right) = 10^{\frac{1}{m}\sum_{l=1}^m \log_{10} \mathrm{RMSE}_l}$.
- **Lean witness**: `Papers.arxiv_2503_00963.exp_mean_logb_ten_ne_geometricMeanRMSE` (`Papers/arxiv_2503_00963/SquareExample.lean`) verifies on $m = 100$ trials with $N = 121$ grid nodes and constant trial error $\mathrm{RMSE}_l = 1/10$ that $\exp\!\left(\frac{1}{100}\sum_{l=1}^{100} \log_{10}(1/10)\right) = e^{-1} \neq 1/10$, whereas the geometric mean equals $1/10$.
- **Amended statements**: `Papers.arxiv_2503_00963.geometricMeanRMSE` together with `geometricMeanRMSE_pow_eq_prod` and `geometricMeanRMSE_eq_ten_rpow_logb` (`Papers/arxiv_2503_00963/SquareExample.lean`).

## Source & Attribution

- **Title**: *Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion with mixed boundary conditions*
- **Author(s)**: Maryam Mohammadi, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2025 Maryam Mohammadi, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00963 (`arXiv:2503.00963v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Formalized analytical content**:
  - Stationary unit-diffusivity convection-diffusion operator $\mathcal{L}u(P) = \Delta u(P) + \langle \nabla u(P), \vec{v}(P) \rangle$, directional derivative $\partial_\nu u(P) = \langle \nabla u(P), \vec{\nu}(P) \rangle$, mixed Dirichlet--Neumann boundary operator $\mathcal{B}u(P) = \chi_{\Gamma_1}(P)u(P) + \chi_{\Gamma_2}(P)\partial_\nu u(P)$, pure Dirichlet/Neumann specializations, and classical solution predicate (Section 2, Eq. `(1)`).
  - MultiQuadric radial basis functions $\phi_C(P) = \sqrt{1 + (\varepsilon \|P - C\|)^2}$ ($\varepsilon > 0$), $C^\infty$ smoothness and real analyticity on $\mathbb{R}^d$ in both evaluation and center variables, exact first and second radial derivatives, exact formulas for $\nabla \phi_C$, $\Delta \phi_C$, $\mathcal{L}\phi_C$, and $\mathcal{B}\phi_C$ (both everywhere in fractional-power form and for $P \neq C$ in radial-quotient form), MultiQuadric trial expansions $u_N$, unsymmetric Kansa collocation matrices $K_N$, and equivalence between $\det K_N \in \mathbb{R}^\times$ and unique solvability of the collocation equations (Section 2, Eqs. `(2)`–`(7)`).
  - General real-analytic interpolation unisolvence: subspace interpolation property `IsUnisolventForSpan` on $\mathrm{span}\{f_1|_A, \dots, f_N|_A\}$, equivalence with invertibility of $[f_j(P_i)]$, existence of an unisolvent $N$-tuple in $A^N$ for any linearly independent family on $A$, real analyticity of the determinant on $A^N$, and zero Lebesgue measure of the singular and non-unisolvent sets in $A^N$ for any open connected set $A \subseteq \mathbb{R}^d$ (Section 2, Lemma 1).
  - Almost sure unisolvence of randomized MultiQuadric Kansa collocation: dual center-variable collocation functions $f_i(C)$, transposition identity $K_N(C) = [f_j(C_i)]^\top$, entire real analyticity in $C \in \mathbb{R}^d$, complex line embedding $C(z) = P_\ell + z U$ and complex branch-point singularity analysis at $z = \pm i / \varepsilon$ proving linear independence of the dual center functions, zero Lebesgue measure of the singular center locus in $(\mathbb{R}^d)^N$, and almost sure nonsingularity and unique solvability for any continuous random center vector $X = (C_1, \dots, C_N)$ with a probability density or $L^1(\mathbb{R}^{dN})$ density (Section 2, Eq. `(8)` and Theorem 1).
  - Multivariate center distributions beyond the i.i.d. setting: specialization to mutually independent continuous centers (`ae_isUnit_det_kansaMatrix_of_iIndepFun`), construction of an explicit correlated two-box continuous center distribution whose coordinates are dependent and admit no almost-everywhere product factorization (`correlatedTwoBox_unisolvence_and_nonProduct`, Section 2, Remark 1), and local uniform random perturbations around fixed collocation nodes (`perturbedUniform_unisolvence`, Section 3).
  - Planar unit-square benchmark setup: open unit square $\Omega = (0, 1)^2$, disjoint boundary split $\partial\Omega = \Gamma_1 \cup \Gamma_2$, outward unit normal $\vec{\nu}$, manufactured smooth reference solution $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$ satisfying the PDE classically, lexicographic uniform $(m + 1) \times (m + 1)$ collocation grid with $(m - 1)^2$ interior nodes and $4m$ boundary nodes, intended-domain instantiation of Theorem 1 on $(0, 1)^2$ (including the $N = 441$ configuration), and collocation RMSE geometric mean across randomized trials (Section 3).
- **Empirical / numerical material outside formal theorem scope**:
  - MATLAB floating-point simulations over $m = 100$ trials, heuristic tuning of $\varepsilon = 2.5$, Figure 1 point-cloud plots (`eqcoptest1`, `eqceptest1`), and the empirical RMSE values reported in Table 1 for $N \in \{121, 441, 961, 1681\}$, $\delta \in \{0.1, 0.01, 0.001, 0\}$, and $\vec{v} \in \{(0,0), (1,1), (1,100), (100,100)\}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.00963`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2503_00963.lean` | Re-exports all four modules below |
| §2 Convection-diffusion PDE, MultiQuadric RBFs, derivatives, and Kansa system (`cd`, `phiA`, `kansa-syst`, `lapl`, `L`, `B`, `derivMQ`) | `Papers/arxiv_2503_00963/OperatorsAndRBF.lean` | `convectionDiffusionOp`, `normalDeriv`, `mixedBoundaryOp`, `IsClassicalConvectionDiffusionSol`, `mqProfile`, `mqRBF`, `contDiff_mqRBF`, `analyticAt_mqRBF`, `analyticAt_mqRBF_center`, `gradient_mqRBF`, `laplacian_mqRBF`, `convectionDiffusionOp_mqRBF`, `mixedBoundaryOp_mqRBF`, `mqTrialFun`, `kansaMatrix`, `kansaRHS`, `isUnit_det_kansaMatrix_iff_existsUnique_collocation` |
| §2 Lemma 1 (real-analytic interpolation unisolvence) & multivariate center probability laws | `Papers/arxiv_2503_00963/AnalyticInterpolation.lean` | `interpolationMatrix`, `IsUnisolventForSpan`, `isUnisolventForSpan_iff_isUnit_det`, `exists_det_interpolationMatrix_ne_zero`, `analyticOnNhd_det_interpolationMatrix`, `volume_det_interpolationMatrix_eq_zero`, `volume_nonUnisolvent_eq_zero`, `perturbedUniformMeasure`, `correlatedTwoBoxMeasure`, `not_indepFun_correlatedTwoBoxMeasure`, `not_exists_product_ae_correlatedTwoBoxDensity` |
| §2 Eq. `(8)`, Theorem 1 (almost sure MQ Kansa unisolvence), & Remark 1 (correlated centers) | `Papers/arxiv_2503_00963/Unisolvence.lean` | `kansaCenterFun`, `kansaMatrix_eq_transpose_interpolationMatrix`, `analyticOnNhd_kansaCenterFun`, `linearIndependent_kansaCenterFun`, `volume_det_kansaMatrix_eq_zero`, `ae_isUnit_det_kansaMatrix_of_hasPDF`, `ae_isUnit_det_kansaMatrix_of_density`, `ae_existsUnique_collocation_of_hasPDF`, `ae_isUnit_det_kansaMatrix_of_iIndepFun`, `correlatedTwoBox_unisolvence_and_nonProduct`, `perturbedUniform_unisolvence` |
| §3 Planar unit square `(0, 1)^2`, manufactured solution, uniform grid, Theorem 1 instantiation, & trial RMSE | `Papers/arxiv_2503_00963/SquareExample.lean` | `unitSquareDomain`, `squareDirichletBoundary`, `squareNeumannBoundary`, `squareOutwardNormal`, `squareRefSol`, `isClassicalConvectionDiffusionSol_squareRefSol`, `squareGridPoints`, `collocationRMSE`, `geometricMeanRMSE`, `exp_mean_logb_ten_ne_geometricMeanRMSE`, `ae_isUnit_det_kansaMatrix_unitSquare`, `perturbedUniform_unisolvence_unitSquare`, `unitSquare_table1_example` |

See `## Formalization Notes` for a minor formula discrepancy noted during formalization of `arXiv:2503.00963`.
