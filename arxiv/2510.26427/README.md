# On a Semi-Discrete Model of Maxwell's Equations in Three and Two Dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Volodymyr Sushch
- **Paper**: *On a semi-discrete model of Maxwell's equations in three and two dimensions*
- **Source**: [`arXiv:2510.26427v1`](https://arxiv.org/abs/2510.26427) (published in *Symmetry* **2025**, *17*(12), 2123; DOI: `10.3390/sym17122123`)
- **Primary source file**: `Maxwell_arxiv.tex`
- **Status**: Complete formalization of Sections 2–4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three minor sign/coefficient discrepancies documented and repaired in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On a semi-discrete model of Maxwell's equations in three and two dimensions*
- **Author(s)**: Volodymyr Sushch
- **Copyright**: Copyright © 2025 Volodymyr Sushch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26427 (`arXiv:2510.26427v1`); DOI: `10.3390/sym17122123`; Symmetry 2025, 17(12), 2123
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

| Paper Section | Source Equations | Lean Module | Main Formalized Results |
|---|---|---|---|
| **Section 2**: Discrete Exterior Calculus on $K(3)$ | `(2.2)`–`(2.4)`, `(2.7)`–`(2.22)` | [`Complex3D.lean`](Papers/arxiv_2510_26427/Complex3D.lean) | Integer grid $\mathbb{Z}^3$, discrete $r$-forms $K^r(3)$ ($r = 0,1,2,3$), coboundary $d^c$ (`dc0`, `dc1`, `dc2`) with $d^c \circ d^c = 0$ (`cochainComplex3D`), discrete cup products (`cup00`–`cup30`) and graded Leibniz rules (`dc1_cup00`–`dc3_cup20`), discrete Hodge star $\ast$ and $\ast^{-1}$ (`dc0_star3_star0`–`dc2_star1_star2`), discrete inner products $(\cdot,\cdot)_V$, codifferential $\delta^c$, discrete integration-by-parts identities (`inner1_dc0_eq`–`inner3_dc2_eq`), and discrete Laplacian $\Delta^c = d^c\delta^c + \delta^c d^c$. |
| **Sections 2–3**: Chain Complex $C(3)$, Duality & Discrete Poincaré Lemma | `(2.1)`, `(2.5)`–`(2.6)`, `(2.14)`–`(2.16)`, `(3.21)`–`(3.22)` | [`ChainComplex3D.lean`](Papers/arxiv_2510_26427/ChainComplex3D.lean) | Free chain complex $C(3)$ (`chainComplex3D`), boundary operator $\partial$ (`bdry1`–`bdry3`) with $\partial \circ \partial = 0$, bilinear pairings (`pair0`–`pair3`), duality $\langle a, d^c \Omega \rangle = \langle \partial a, \Omega \rangle$ (`pair1_dc0`–`pair3_dc2`), finite box chain $V$ (`volumeChain`) and integration-by-parts via $\partial V$ (`inner1_dc0_eq_pair`–`inner3_dc2_eq_pair`), and constructive discrete Poincaré lemma (`discrete_poincare_1`, `discrete_poincare_2`). |
| **Section 3**: 3D Semi-Discrete Maxwell's Equations | `(3.1)`–`(3.26)` | [`Maxwell3D.lean`](Papers/arxiv_2510_26427/Maxwell3D.lean) | 3D semi-discrete Maxwell system (`IsSemiDiscreteMaxwell3D`) and component-wise difference-differential equivalences (`faraday_3d_iff_components`, `ampere_3d_iff_components`, `gauss_electric_3d_iff`, `gauss_magnetic_3d_iff`), discrete Poynting's theorem (`poynting_theorem_3d`, `poynting_theorem_3d_components`), charge-free electric wave equation (`electric_wave_eq_3d`, `electric_wave_eq_3d_components`), electromagnetic potentials (`potentials_satisfy_homogeneous_maxwell`), gauge invariance (`electric_gauge_invariant`), and discrete Lorentz-gauge wave equations (`vector_potential_wave_eq_3d`, `scalar_potential_wave_eq_3d`). |
| **Section 3**: 3D Constitutive Relations, Potential Existence, Component Wave Equations & Witnesses | `(3.11)`–`(3.14)`, `(3.21)`–`(3.22)`, `(3.26)` | [`Maxwell3DExtensions.lean`](Papers/arxiv_2510_26427/Maxwell3DExtensions.lean) | Component-wise constitutive equivalences (`constitutive_B_3d_iff`, `constitutive_D_3d_iff`, `dual_constitutive_B_3d_iff`, `dual_constitutive_D_3d_iff`) and non-equivalence (`constitutive_3d_not_equivalent`), constructive existence of differentiable potentials (`exists_potentials_of_homogeneous_maxwell`), component-wise Lorentz-gauge wave equations (`vector_potential_wave_eq_3d_components`, `scalar_potential_wave_eq_3d_components`), and non-degenerate joint-hypothesis witnesses (`poynting_theorem_3d_nonvacuous`, `electric_wave_eq_3d_nonvacuous`, `potential_wave_eqs_3d_nonvacuous`). |
| **Section 4 (Part 1)**: 2D Reduction on $K(2)$ | `(4.1)`–`(4.9)` | [`Maxwell2D.lean`](Papers/arxiv_2510_26427/Maxwell2D.lean) | 2D cochain complex $K(2)$ (`cochainComplex2D`), discrete Hodge star anticommutation $d^c(\ast\ast A) = -\ast\ast d^c A$ (`dc2D0_star2D2_star2D0`, `dc2D1_star2D1_star2D1`), 2D semi-discrete Maxwell system (`IsSemiDiscreteMaxwell2D`) with component-wise equivalences (`faraday_2d_iff_components`, `gauss_electric_2d_iff`, `ampere_2d_iff_components`, `constitutive_D_2d_iff`, `constitutive_B_2d_iff`), charge-free 2D electric wave equation with five-point stencil form (`electric_wave_eq_2d`, `electric_wave_eq_2d_components`), sign counterexamples, and non-vacuity witness (`electric_wave_eq_2d_nonvacuous`). |
| **Section 4 (Part 2)**: Combinatorial Torus $C(T)$ | `(4.10)`–`(4.21)` | [`CombinatorialTorus.lean`](Papers/arxiv_2510_26427/CombinatorialTorus.lean) | Periodic $2 \times 2$ combinatorial torus $C(T)$ and cochain complex $K(T)$ (`cochainComplexTorus`), boundary identifications (`torus_boundary_identifications`), matrix formulation $\frac{d}{dt}[EH]^\top = \mathcal{M}[EH]^\top$ and $\mathcal{M}_1[EH]^\top = 0$ (`maxwellTorus_iff_matrix_ode`), rank-$3$ reduction (`matM1_rank`, `ker_matM1Ext_iff`, `matM_mulVec_lift9To12`), characteristic polynomial (`matM2_charpoly`, `matM2_det_sub_smul_one`), eigenbasis (`vecH1`–`vecH9`, `linearIndependent_vecHBasis`), and unique general solution of the reduced $9 \times 9$ ODE (`torusGeneralSolution9_solves_ode`, `torusGeneralSolution9_complete`). |
| **Section 4 (Part 2)**: Torus Component Equations & Full Maxwell Completeness | `(4.11)`–`(4.21)` | [`CombinatorialTorusSolution.lean`](Papers/arxiv_2510_26427/CombinatorialTorusSolution.lean) | Periodic embedding equivalence (`isSemiDiscreteMaxwellTorus_iff_2d`), explicit torus component equations (`faraday_torus_iff_components`, `gauss_electric_torus_iff_components`, `ampere_torus_iff_components`, `constitutive_D_torus_iff`, `constitutive_B_torus_iff`), explicit RREF of $\mathcal{M}_1$ (`matM1RowOp_mul_matM1`), complex eigenvectors (`matM2_complex_eigenvector_pos`, `matM2_complex_eigenvector_neg`), full $12$-component torus Maxwell general solution completeness (`torusGeneralSolution12_solves_ode`, `torusGeneralSolution12_solves_maxwell`, `maxwellTorus_general_solution_complete`), and non-vacuity witness (`maxwellTorus_nonvacuous`). |

## Formalization Notes

The following three sign and coefficient discrepancies appear in the compiled source `Maxwell_arxiv.tex` (`arXiv:2510.26427v1`). Each item is accompanied by a compiling Lean counterexample and the sharp corrected statement. (In addition, for the $9 \times 9$ system matrix $\mathcal{M}_2$ at `Maxwell_arxiv.tex:942–946`—where $\mathcal{M}_3$ is a typographical slip for $\mathcal{M}_2$—`matM2_det_sub_smul_one` gives the paper's exact $\det(\mathcal{M}_2 - \lambda I) = -\lambda^3(\lambda - 2)^2(\lambda + 2)^2(\lambda^2 + 8)$ convention, while `matM2_charpoly` gives Mathlib's monic `Matrix.charpoly` $\det(\lambda I - \mathcal{M}_2)$.)

### 1. Sign of the Second Time-Derivative Term in the 2D Electric Wave Equation

- **Source location**: `Maxwell_arxiv.tex`, Section 4, eq. `(4.9)` (line 740) and lines 744–747 (`arXiv:2510.26427v1`).
- **Discrepancy**: In two dimensions, double application of the discrete Hodge star on $1$-forms carries a minus sign: $(\ast\ast E)_{k,s} = -E_{\sigma k, \sigma s}$ (in the unnumbered equation immediately preceding eq. `(4.8)`), which induces the anticommutation identity $d^c(\ast\ast A) = -\ast\ast(d^c A)$ in eq. `(4.8)` (and in particular $d^c(\ast\ast H) = -\ast\ast(d^c H)$ on $0$-forms, `dc2D0_star2D2_star2D0`). Substituting Faraday's law $d^c E = -\mu_0 \ast \frac{dH}{dt}$ into $\Delta^c E = \delta^c d^c E$ (when $\delta^c E = 0$) gives
  $$\delta^c d^c E = -\mu_0 \ast^{-1} d^c (\ast \ast \tfrac{dH}{dt}) = +\mu_0 \ast^{-1} (\ast \ast d^c \tfrac{dH}{dt}) = \mu_0 \ast \left(\varepsilon_0 \ast \frac{d^2 E}{dt^2} + \frac{dJ}{dt}\right) = \frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2} + \mu_0 \ast \frac{dJ}{dt},$$
  matching line 736 of `Maxwell_arxiv.tex`. Subtracting $\frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2}$ from both sides yields
  $$\Delta^c E - \frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2} = \mu_0 \ast \frac{dJ}{dt},$$
  whereas eq. `(4.9)` (line 740) prints $+\frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2}$. Expanding $(\ast\ast E)_{k,s} = -E_{\sigma k, \sigma s}$ in components yields $+\frac{1}{c^2}\frac{d^2 E^i_{\sigma k, \sigma s}}{dt^2}$ in the five-point stencil equations rather than $-\frac{1}{c^2}\frac{d^2 E^i_{\sigma k, \sigma s}}{dt^2}$ (lines 744–747).
- **Lean formalization**:
  - Counterexamples on an explicit 2D Maxwell solution: `Papers.arxiv_2510_26427.electric_wave_eq_2d_paper_sign_counterexample` and `Papers.arxiv_2510_26427.electric_wave_eq_2d_components_paper_sign_counterexample` in [`Maxwell2D.lean`](Papers/arxiv_2510_26427/Maxwell2D.lean).
  - Repaired theorems: `Papers.arxiv_2510_26427.electric_wave_eq_2d` and `Papers.arxiv_2510_26427.electric_wave_eq_2d_components` in [`Maxwell2D.lean`](Papers/arxiv_2510_26427/Maxwell2D.lean).

### 2. Ninth Coordinate of Eigenvector $\mathbf{h}_5$ for $\lambda = -2$

- **Source location**: `Maxwell_arxiv.tex`, Section 4, line 956 (`arXiv:2510.26427v1`).
- **Discrepancy**: The second eigenvector for $\lambda = -2$ of the $9 \times 9$ matrix $\mathcal{M}_2$ is printed as
  $$\mathbf{h}_5^{\mathrm{paper}} = \begin{bmatrix} -\tfrac{1}{2} & \tfrac{1}{2} & \tfrac{1}{2} & -\tfrac{1}{2} & -\tfrac{1}{2} & -1 & 0 & 0 & 0 \end{bmatrix}^\top.$$
  Direct matrix-vector multiplication gives $(\mathcal{M}_2 \mathbf{h}_5^{\mathrm{paper}})_9 = -2 \neq 0 = (-2 \mathbf{h}_5^{\mathrm{paper}})_9$ in the ninth coordinate (in $1$-based indexing). Setting the ninth coordinate to $1$ gives the true eigenvector
  $$\mathbf{h}_5^* = \begin{bmatrix} -\tfrac{1}{2} & \tfrac{1}{2} & \tfrac{1}{2} & -\tfrac{1}{2} & -\tfrac{1}{2} & -1 & 0 & 0 & 1 \end{bmatrix}^\top,$$
  which satisfies $\mathcal{M}_2 \mathbf{h}_5^* = -2 \mathbf{h}_5^*$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2510_26427.vecH5_paper_not_eigenvector` in [`CombinatorialTorus.lean`](Papers/arxiv_2510_26427/CombinatorialTorus.lean).
  - Repaired definition and proof: `Papers.arxiv_2510_26427.vecH5` and `Papers.arxiv_2510_26427.matM2_mulVec_vecH5` in [`CombinatorialTorus.lean`](Papers/arxiv_2510_26427/CombinatorialTorus.lean).

### 3. Oscillatory Mode Coupling in the General Solution on $C(T)$

- **Source location**: `Maxwell_arxiv.tex`, Section 4, lines 970–974 (`arXiv:2510.26427v1`).
- **Discrepancy**: For the complex conjugate eigenvalues $\lambda = \pm 2\sqrt{2}i$ with eigenvectors $\mathbf{h}_8 \pm i \mathbf{h}_9$, the real matrix $\mathcal{M}_2$ acts on the invariant $2$-plane $\mathrm{span}(\mathbf{h}_8, \mathbf{h}_9)$ by $\mathcal{M}_2 \mathbf{h}_8 = 2\sqrt{2}\mathbf{h}_9$ and $\mathcal{M}_2 \mathbf{h}_9 = -2\sqrt{2}\mathbf{h}_8$. Consequently,
  $$\frac{d}{dt}\bigl(c_8 \mathbf{h}_8 \cos(2\sqrt{2}t) + c_9 \mathbf{h}_9 \sin(2\sqrt{2}t)\bigr) = \mathcal{M}_2\bigl(c_8 \mathbf{h}_8 \cos(2\sqrt{2}t) + c_9 \mathbf{h}_9 \sin(2\sqrt{2}t)\bigr)$$
  holds if and only if $c_8 = c_9$. The full two-parameter real oscillatory general solution is
  $$c_8\bigl(\mathbf{h}_8 \cos(2\sqrt{2}t) + \mathbf{h}_9 \sin(2\sqrt{2}t)\bigr) + c_9\bigl(-\mathbf{h}_8 \sin(2\sqrt{2}t) + \mathbf{h}_9 \cos(2\sqrt{2}t)\bigr), \qquad c_8, c_9 \in \mathbb{R}.$$
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2510_26427.torusPaperOscillatory_not_solution` in [`CombinatorialTorus.lean`](Papers/arxiv_2510_26427/CombinatorialTorus.lean).
  - Repaired general solution and completeness theorems: `Papers.arxiv_2510_26427.torusGeneralSolution9`, `Papers.arxiv_2510_26427.torusGeneralSolution9_solves_ode`, and `Papers.arxiv_2510_26427.torusGeneralSolution9_complete` in [`CombinatorialTorus.lean`](Papers/arxiv_2510_26427/CombinatorialTorus.lean), and `Papers.arxiv_2510_26427.torusGeneralSolution12_solves_maxwell` and `Papers.arxiv_2510_26427.maxwellTorus_general_solution_complete` in [`CombinatorialTorusSolution.lean`](Papers/arxiv_2510_26427/CombinatorialTorusSolution.lean).
