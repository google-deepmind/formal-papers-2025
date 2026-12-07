# Lagrange–Hamilton Geometry Applied to a Lotka–Volterra Dynamical System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.09843v1` (*"Lagrange-Hamilton geometry applied to a Lotka-Volterra dynamical system"*, by Ana-Maria Boldeanu and Mircea Neagu), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies encountered while formalizing the compiled LaTeX source `Lotka-Volterra_dynamical_system.tex` of Ana-Maria Boldeanu and Mircea Neagu, *"Lagrange-Hamilton geometry applied to a Lotka-Volterra dynamical system"*, `arXiv:2510.09843v1`. Every counterexample below is verified in Lean on `EuclideanSpace ℝ (Fin 3)` with strictly positive Lotka–Volterra interaction rates $a_{ij} > 0$, strictly positive intrinsic growth rates $b_i > 0$, and strictly positive population states $x_i > 0$.

---

### 1. Intermediate Prefactor in the Semispray Formula (`arXiv:2510.09843v1`, Section 2, display after (5), lines 150–154)

- **Source statement**: Following the geometric Euler–Lagrange equation $\frac{d^2 x^k}{dt^2} + 2 G^k(x, y) = 0$ (5), lines 150–154 write
  $$G^k = \frac{1}{2}\left(\frac{\partial^2 L}{\partial x^j \partial y^k} y^j - \frac{\partial L}{\partial x^k}\right) = -\frac{1}{2}\left[\left(\frac{\partial X^k}{\partial x^j} - \frac{\partial X^j}{\partial x^k}\right) y^j + \frac{\partial X^j}{\partial x^k} X^j\right].$$
- **Note**: For $L(x, y) = \sum_{m=1}^3 (y^m - X^m(x))^2$, one has $\frac{\partial^2 L}{\partial y^i \partial y^k} = 2\delta_{ik}$ (so $g_{ik} = \frac{1}{2}\frac{\partial^2 L}{\partial y^i \partial y^k} = \delta_{ik}$), $\frac{\partial^2 L}{\partial x^j \partial y^k} = -2\frac{\partial X^k}{\partial x^j}$, and $\frac{\partial L}{\partial x^k} = -2\frac{\partial X^j}{\partial x^k}(y^j - X^j)$. Consequently, the Miron–Anastasiei semispray formula $G^k = \frac{1}{4} g^{kl}\bigl(\frac{\partial^2 L}{\partial x^j \partial y^l} y^j - \frac{\partial L}{\partial x^l}\bigr)$ has prefactor $\frac{1}{4}$ rather than $\frac{1}{2}$; the right-hand side $-\frac{1}{2}[\dots]$ and equation (5) correspond to the factor $\frac{1}{4}$, whereas the intermediate $\frac{1}{2}(\dots)$ expression is twice $G^k$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2510_09843.exists_pos_lvSemispray_half_expr_counterexample` and `Papers.arxiv_2510_09843.lvSemispray_half_expr_ne_of_ne_zero` in `Papers/arxiv_2510_09843/LagrangeGeometry.lean`.
  - Amended statement: `Papers.arxiv_2510_09843.lvSemispray_eq_quarter` and `Papers.arxiv_2510_09843.lvSemispray_apply` in `Papers/arxiv_2510_09843/LagrangeGeometry.lean`.

---

### 2. Off-Diagonal Signs in the Jacobian $J$ and Proposition 2 (`arXiv:2510.09843v1`, Section 2, lines 168–183 & Proposition 2, lines 197–218)

- **Source statement**: Lines 168–174 display the Jacobian $J = (\partial X^i / \partial x^j)_{i,j=1..3}$ of $X^i(x) = x_i(b_i - a_{i1} x_1 - a_{i2} x_2 - a_{i3} x_3)$ with off-diagonal entries $+a_{ij} x_i$, and Proposition 2 (lines 197–218) states that $N = -\frac{1}{2}(J - J^{\mathsf{T}})$ has upper-triangular entries
  $$N^1_2 = -\frac{1}{2}(a_{12} x_1 - a_{21} x_2), \quad N^1_3 = -\frac{1}{2}(a_{13} x_1 - a_{31} x_3), \quad N^2_3 = -\frac{1}{2}(a_{23} x_2 - a_{32} x_3).$$
- **Note**: Differentiating $X^i(x) = x_i\bigl(b_i - \sum_{m=1}^3 a_{im} x_m\bigr)$ with respect to $x_j$ for $i \neq j$ yields $\frac{\partial X^i}{\partial x^j} = -a_{ij} x_i$ (the diagonal formulas $J_{11}, J_{22}, J_{33}$ on lines 178–182 are unaffected). Substituting $J_{ij} = -a_{ij} x_i$ ($i \neq j$) into the general identity $N = -\frac{1}{2}(J - J^{\mathsf{T}})$ flips the overall sign of $N$:
  $$N^1_2 = \frac{1}{2}(a_{12} x_1 - a_{21} x_2), \quad N^1_3 = \frac{1}{2}(a_{13} x_1 - a_{31} x_3), \quad N^2_3 = \frac{1}{2}(a_{23} x_2 - a_{32} x_3).$$
  (Note that Proposition 4 and the constant-level quadric equation in Section 4 are unaffected because $F F^{\mathsf{T}} = (-N)(-N)^{\mathsf{T}}$ is invariant under reversing the sign of $N$.)
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_offDiag_ne` and `Papers.arxiv_2510_09843.exists_pos_lotkaVolterra_jacobianMatrix_offDiag_counterexample` (`Papers/arxiv_2510_09843/LotkaVolterra.lean`); `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_ne_paper_sign` and `Papers.arxiv_2510_09843.exists_pos_lvNonlinearConnMatrix_sign_counterexample` (`Papers/arxiv_2510_09843/LagrangeGeometry.lean`).
  - Amended statements: `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_of_ne` (`Papers/arxiv_2510_09843/LotkaVolterra.lean`) and `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_entries` (`Papers/arxiv_2510_09843/LagrangeGeometry.lean`).

---

### 3. Index Slicing and Sign in the Lagrangian $d$-Torsion Matrices (`arXiv:2510.09843v1`, Section 2, lines 225–236 & Proposition 3, lines 239–267)

- **Source statement**: Line 225 defines $R_k = \bigl(R^i_{jk} := \frac{\delta N^i_j}{\delta x^k} - \frac{\delta N^i_k}{\delta x^j}\bigr)_{i,j=1..3}$, line 235 states $R_k = \frac{\partial N}{\partial x^k}$, and Proposition 3 displays three skew-symmetric constant matrices $R_1, R_2, R_3$ with prefactor $-\frac{1}{2}$.
- **Note**:
  1. In the torsion tensor $R^i_{jk} = \frac{\delta N^i_j}{\delta x^k} - \frac{\delta N^i_k}{\delta x^j}$, skew-symmetry holds in the lower pair $(j, k)$. When the third index $k$ is held fixed while $(i, j)$ vary as matrix indices, column $j = k$ vanishes identically ($R^i_{kk} = 0$), so $(R^i_{jk})_{i,j}$ is neither skew-symmetric in $(i, j)$ nor equal to $\frac{\partial N}{\partial x^k}$. By closure of the 2-form $N_{ij} = -\frac{1}{2}(\partial_j X_i - \partial_i X_j)$, the relation with $\frac{\partial N}{\partial x^k}$ holds instead for the contravariant-indexed slice $(R^k_{ji})_{i,j=1..3} = \frac{\partial N}{\partial x^k}$.
  2. Evaluating $\frac{\partial N}{\partial x^k}$ for the Lotka–Volterra nonlinear connection $N$ from Item 2 yields $+\frac{1}{2}$ in place of $-\frac{1}{2}$ in $R_1, R_2, R_3$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2510_09843.lvDTorsionTensor_third_slice_not_skewSymm`, `Papers.arxiv_2510_09843.lvDTorsionTensor_third_slice_ne_lvDTorsionMatrix`, `Papers.arxiv_2510_09843.lvDTorsionMatrix_zero_zero_one_ne_paper_sign`, and `Papers.arxiv_2510_09843.exists_pos_lvDTorsion_counterexample` (`Papers/arxiv_2510_09843/YangMillsQuadrics.lean`).
  - Amended statements: `Papers.arxiv_2510_09843.lvDTorsionMatrix_eq_contravariant_slice`, `Papers.arxiv_2510_09843.lvDTorsionMatrix_zero`, `Papers.arxiv_2510_09843.lvDTorsionMatrix_one`, and `Papers.arxiv_2510_09843.lvDTorsionMatrix_two` (`Papers/arxiv_2510_09843/YangMillsQuadrics.lean`).

---

### 4. Sign and Torsion Term in the KCC Deviation Matrix Formula (`arXiv:2510.09843v1`, Section 2, line 284)

- **Source statement**: With first KCC invariant $\mathcal{E}^i = 2 G^i - N^i_j y^j$ (line 289) and $\mathcal{E} = (\delta\mathcal{E}^i / \delta x^j)_{i,j=1..3}$ (lines 294–308), line 284 defines the KCC deviation curvature matrix by $P = \frac{\partial N}{\partial x^k} y^k + \mathcal{E}$ and lines 318–320 characterize Jacobi stability via strict negativity of the real parts of the eigenvalues of $P$.
- **Note**: While the formulas for $\mathcal{E}^i$ (line 289) and $\delta\mathcal{E}^i / \delta x^j$ (lines 298–308) hold identically as written, differentiating the KCC covariant derivative $\frac{D\xi^i}{dt} = \dot{\xi}^i + N^i_j \xi^j$ along linearized solutions of $\ddot{x}^i + 2 G^i(x, \dot{x}) = 0$ yields $\frac{D^2\xi^i}{dt^2} = P^i_j \xi^j$ with
  $$P^i_j = -2\frac{\partial G^i}{\partial x^j} + \frac{\partial N^i_j}{\partial x^k} y^k + N^i_k N^k_j = R^i_{jk} y^k - \frac{\delta\mathcal{E}^i}{\delta x^j}$$
  (carrying $-\mathcal{E}$ rather than $+\mathcal{E}$ for $\mathcal{E}^i = +(2 G^i - N^i_j y^j)$, and contracting $y^k$ against $R^i_{jk}$ rather than $\partial N^i_j / \partial x^k$). At any positive coexistence rest state $(x^*, 0)$, $\mathrm{tr}(P(x^*, 0)) > 0$ whereas $\mathrm{tr}(\mathcal{E}(x^*, 0)) < 0$, so line 284 has the opposite sign at rest and does not govern $\frac{D^2\xi}{dt^2} = P\xi$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_at_zero_ne_horizDeriv_of_coexistence`, `Papers.arxiv_2510_09843.kccTorsion_y_linear_one_zero_ne`, and `Papers.arxiv_2510_09843.exists_pos_lvKCCDeviationMatrix_counterexample` (`Papers/arxiv_2510_09843/JacobiStability.lean`).
  - Amended statements: `Papers.arxiv_2510_09843.lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec` and `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv` (`Papers/arxiv_2510_09843/JacobiStability.lean`).

---

### 5. Off-Diagonal Signs and Index Range in Proposition 6 (`arXiv:2510.09843v1`, Section 3, Proposition 6, lines 357–390)

- **Source statement**: Proposition 6 writes $\mathbf{N} = (N_{ij})_{i,j=\overline{1,6}}$ for the $3 \times 3$ symmetric matrix $\mathbf{N} = J + J^{\mathsf{T}}$ and lists off-diagonal entries $N_{12} = a_{12} x_1 + a_{21} x_2$, $N_{13} = a_{13} x_1 + a_{31} x_3$, and $N_{23} = a_{23} x_2 + a_{32} x_3$.
- **Note**: Aside from the typographic index bound $\overline{1,6}$ in place of $\overline{1,3}$, the general identity $\mathbf{N} = J + J^{\mathsf{T}}$ and the diagonal entries $N_{11}, N_{22}, N_{33}$ hold as stated, whereas $J_{ij} = -a_{ij} x_i$ ($i \neq j$) from Item 2 gives negative off-diagonal entries:
  $$N_{12} = -(a_{12} x_1 + a_{21} x_2), \quad N_{13} = -(a_{13} x_1 + a_{31} x_3), \quad N_{23} = -(a_{23} x_2 + a_{32} x_3).$$
- **Lean counterexamples & amended theorems**:
  - Counterexample: `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_offDiag_ne_paper` and `Papers.arxiv_2510_09843.exists_pos_lvHamiltonNonlinearConnMatrix_sign_counterexample` (`Papers/arxiv_2510_09843/HamiltonGeometry.lean`).
  - Amended statements: `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_diag` and `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_of_ne` (`Papers/arxiv_2510_09843/HamiltonGeometry.lean`).

---

### 6. Comparison with $R_k$ in Proposition 7 (`arXiv:2510.09843v1`, Section 3, Proposition 7, lines 407–415)

- **Source statement**: Proposition 7 states $\mathbf{R}_k = \frac{\partial}{\partial x^k}[J - J^{\mathsf{T}}] = -2 R_k$ for all $k = \overline{1,3}$.
- **Note**: The first equality $\mathbf{R}_k = \frac{\partial}{\partial x^k}[J - J^{\mathsf{T}}]$ holds identically for every $C^2$ vector field, and since $N = -\frac{1}{2}(J - J^{\mathsf{T}})$, one has $\mathbf{R}_k = -2 \frac{\partial N}{\partial x^k} = -2 (R^k_{ji})_{i,j=1..3}$. However, because of Item 3, $\mathbf{R}_k$ does not equal $-2(R^i_{jk})_{i,j=1..3}$ (for the fixed-third-index matrix of line 225) and has opposite sign to $-2$ times the matrices displayed in Proposition 3.
- **Lean counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_ne_neg_two_fixed_third_index`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero_ne_neg_two_displayed`, and `Papers.arxiv_2510_09843.exists_pos_lvHamiltonDTorsionMatrix_counterexample` (`Papers/arxiv_2510_09843/HamiltonGeometry.lean`).
  - Amended statements: `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_zero`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_one`, and `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_two` (`Papers/arxiv_2510_09843/HamiltonGeometry.lean`).

## Source & Attribution

- **Title**: *Lagrange-Hamilton geometry applied to a Lotka-Volterra dynamical system*
- **Authors**: Ana-Maria Boldeanu and Mircea Neagu
- **Copyright**: Copyright © 2025 Ana-Maria Boldeanu and Mircea Neagu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2510.09843 (formalized version: `arXiv:2510.09843v1`, submitted October 10, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2510_09843/`, `Papers/arxiv_2510_09843.lean`, and the accompanying documentation `README.md` constitute an AI-generated formal mathematical translation and adaptation of `arXiv:2510.09843v1` into Lean 4, including repaired statements and counterexample witnesses for coordinate sign and index conventions documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, equation, proposition, and derivation in `arXiv:2510.09843v1` (Sections 1–4) is formalized inside `namespace Papers.arxiv_2510_09843` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven conjecture hypotheses:

1. **Three-Species Competitive Lotka–Volterra Dynamics (Section 1 & Section 2)**: The competitive vector field $X^i(x) = x_i\bigl(b_i - \sum_{j=1}^3 a_{ij} x_j\bigr)$ on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), equivalence of the component ODE system (1) and the autonomous dynamical system (3), $C^\infty$ smoothness, forward invariance of the open positive octant $(0, \infty)^3$, exact coordinate Jacobian $J = (\partial X^i / \partial x^j)$ and second partial derivatives, and explicit coexistence equilibria.
2. **Least-Squares Lagrangian Geometry & Canonical Cartan Connection on $TM$ (Section 2)**: The least-squares Lagrangian $L(x, y) = \|y - X(x)\|^2$ (4), characterization of $C^1$ and $C^2$ Lotka–Volterra solutions as global minimizers of the action $\int_{t_0}^{t_1} L(x(t), \dot{x}(t))\,dt$, equivalence of the Euler–Lagrange equations with the geometric semispray equation $\ddot{x}^k + 2 G^k(x, \dot{x}) = 0$ (5), the canonical nonlinear connection $N = -\frac{1}{2}(J - J^{\mathsf{T}})$ (Proposition 2), and vanishing of all adapted horizontal and vertical components $L^i_{jk} = 0$, $C^i_{jk} = 0$ of the canonical Cartan linear connection on $TM$.
3. **Cartan $d$-Torsions, Lagrangian Yang–Mills Energy & Constant-Level Quadrics (Section 2 & Section 4)**: The canonical Cartan $d$-torsions $R_1, R_2, R_3$ (Proposition 3), the Lagrangian Yang–Mills electromagnetic-like energy $\mathcal{E}_{\mathrm{YM}}(x) = \frac{1}{2}\mathrm{tr}(F F^{\mathsf{T}})$ with $F = -N$ (Proposition 4), and the constant-level quadric surface $\Sigma_\rho = \{x \in \mathbb{R}^3 \mid \mathcal{E}_{\mathrm{YM}}(x) = \rho\}$ described by
   $$(a_{12} x_1 - a_{21} x_2)^2 + (a_{13} x_1 - a_{31} x_3)^2 + (a_{23} x_2 - a_{32} x_3)^2 = 4\rho$$
   together with its compactness/null-ray dichotomy governed by the cycle condition $a_{12} a_{23} a_{31} = a_{21} a_{32} a_{13}$.
4. **Kosambi–Cartan–Chern (KCC) Invariants & Jacobi Stability (Section 2)**: The first KCC invariant $\mathcal{E}^i = 2 G^i - N^i_j y^j$, its exact four-term adapted horizontal derivative $\delta\mathcal{E}^i / \delta x^j$, the KCC covariant derivative $D\xi / dt = \dot{\xi} + N\xi$ and second covariant variation equation $D^2\xi / dt^2 = P(x, y)\xi$, complex-eigenvalue Jacobi stability predicates, and proof that the least-squares Euler–Lagrange equations of the Lotka–Volterra system are Jacobi unstable at every rest equilibrium (including every strictly positive coexistence equilibrium) and therefore not globally Jacobi stable.
5. **Least-Squares Hamiltonian Cotangent Geometry & Canonical Cartan Connection on $T^*M$ (Section 3)**: The Legendre-dual Hamiltonian $H(x, p) = \frac{1}{4}\|p\|^2 + \langle X(x), p\rangle$ (6) bridged to `TauCeti.linearLegendreMap` and `TauCeti.legendreHamiltonian`, equivalence between Hamilton's equations and the Euler–Lagrange equations, the canonical symmetric Hamiltonian nonlinear connection $\mathbf{N} = J + J^{\mathsf{T}}$ (Proposition 6), the fundamental Hamiltonian metric $g^{ij} = \frac{1}{2}\partial^2 H / (\partial p_i \partial p_j) = \frac{1}{4}\delta^{ij}$ and vanishing adapted components $H^i_{jk} = 0$, $C^{jk}_i = 0$ of the canonical Cartan linear connection on $T^*M$, and the canonical skew-symmetric Hamiltonian Cartan $d$-torsion matrices $\mathbf{R}_k = \frac{\partial}{\partial x^k}(J - J^{\mathsf{T}}) = -2 \frac{\partial N}{\partial x^k}$ (Proposition 7).

Statement discrepancies identified during formalization (stemming from omitted minus signs on the off-diagonal entries of $J$ in Section 2, contravariant vs third-index slicing in $R^i_{jk}$, the prefactor $\frac{1}{4}$ vs $\frac{1}{2}$ in the intermediate partial-derivative formula for $G^k$, and the sign/torsion convention in the KCC deviation display) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.09843v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General $n$-dimensional Lagrange–Hamilton & KCC foundations | `PaperLib.Geometry.LagrangeHamilton` (`Lagrange`, `HorizontalBracket`, `Hamilton`, `JacobiDeviation`, `Benchmarks`) | `LagrangeHamilton.leastSquaresLagrangian`, `LagrangeHamilton.lagrangianSemispray`, `LagrangeHamilton.lagrangianNonlinearConn`, `LagrangeHamilton.lagrangianDTorsion`, `LagrangeHamilton.yangMillsEnergy`, `LagrangeHamilton.kccFirstInvariant`, `LagrangeHamilton.kccDeviationMatrix`, `LagrangeHamilton.leastSquaresHamiltonian`, `LagrangeHamilton.hamiltonianNonlinearConn`, `LagrangeHamilton.hamiltonianDTorsion` |
| Section 1 (Eq. (1)) & Section 2 vector field / Jacobian (Eqs. (2)–(3)) | `Papers.arxiv_2510_09843.LotkaVolterra` | `Papers.arxiv_2510_09843.lotkaVolterraField`, `Papers.arxiv_2510_09843.hasDerivAt_lotkaVolterraField_iff`, `Papers.arxiv_2510_09843.jacobianMatrix_lotkaVolterraField_apply`, `Papers.arxiv_2510_09843.partialDeriv2_lotkaVolterraField`, `Papers.arxiv_2510_09843.mem_posOctant_of_hasDerivAt` |
| Section 2 (Eqs. (4)–(5), Proposition 2, canonical Cartan connection on $TM$) | `Papers.arxiv_2510_09843.LagrangeGeometry` | `Papers.arxiv_2510_09843.lvLagrangian`, `Papers.arxiv_2510_09843.isGlobalMin_lagrangianAction_lvLagrangian_iff`, `Papers.arxiv_2510_09843.lvSemispray`, `Papers.arxiv_2510_09843.eulerLagrange_coord_iff_lvSemispray`, `Papers.arxiv_2510_09843.lvNonlinearConnMatrix_entries`, `Papers.arxiv_2510_09843.lvCartanConn_eq_zero` |
| Section 2 (Propositions 3–4) & Section 4 (quadric $\Sigma_\rho$) | `Papers.arxiv_2510_09843.YangMillsQuadrics` | `Papers.arxiv_2510_09843.lvDTorsionTensor`, `Papers.arxiv_2510_09843.lvDTorsionMatrix`, `Papers.arxiv_2510_09843.lvYangMillsEnergy_eq_half_trace`, `Papers.arxiv_2510_09843.mem_lvEnergyLevelSurface_iff`, `Papers.arxiv_2510_09843.lvEnergyLevelSurface_trichotomy` |
| Section 2 (KCC invariants $\mathcal{E}^i$, $\delta\mathcal{E}^i/\delta x^j$, deviation $P$, Jacobi stability) | `Papers.arxiv_2510_09843.JacobiStability` | `Papers.arxiv_2510_09843.lvKCCFirstInvariant_eq_jacobian`, `Papers.arxiv_2510_09843.lvKCCHorizDerivMatrix_eq_four_terms`, `Papers.arxiv_2510_09843.lvKCCCovDeriv_lvKCCCovDeriv_eq_mulVec`, `Papers.arxiv_2510_09843.lvKCCDeviationMatrix_eq_torsion_sub_horizDeriv`, `Papers.arxiv_2510_09843.not_isLVJacobiStable`, `Papers.arxiv_2510_09843.exists_intended_domain_lotkaVolterra_geometry` |
| Section 3 (Eq. (6), Propositions 6–7, canonical Cartan connection on $T^*M$) | `Papers.arxiv_2510_09843.HamiltonGeometry` | `Papers.arxiv_2510_09843.lvHamiltonian_eq_three`, `Papers.arxiv_2510_09843.lvHamiltonian_legendre_identity`, `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_diag`, `Papers.arxiv_2510_09843.lvHamiltonNonlinearConnMatrix_of_ne`, `Papers.arxiv_2510_09843.lvHamiltonMetricMatrix_eq_quarter_one`, `Papers.arxiv_2510_09843.lvHamiltonCartanConn_eq_zero`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_partialDeriv_sub_transpose`, `Papers.arxiv_2510_09843.lvHamiltonDTorsionMatrix_eq_neg_two_partialDeriv_lagrangianNonlinearConn` |
| Umbrella re-export | `Papers.arxiv_2510_09843` | Re-exports all five paper modules above |
