# Formalization of *Lagrange and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease* (`arXiv:2510.22012`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Ana-Maria Boldeanu and Mircea Neagu, *Lagrange and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease* (`arXiv:2510.22012v1`, compiled source `COVID_v2.tex`).

Every discrepancy below is verified in Lean 4 on the strictly positive epidemiologically admissible parameter set `sampleCovidRates` (`β_s = 1/2`, `β_a = 1/4`, `β_h = 1/8`, `σ = 1/5`, `r = 1/2`, `φ_s = 1/10`, `γ_s = 1/14`, `γ_a = 1/10`, `γ_h = 1/14`, `δ_s = 1/100`, `δ_h = 1/50`, satisfying `IsEpidemiological sampleCovidRates`) and the strictly positive compartment state `sampleState = (10, 2, 4, 2, 1, 1)` (`N = 20`, `B = 21/8`) or the positive-population disease-free equilibrium `sampleDFE = (10, 0, 0, 0, 0, 5)` (`N = 15`) in `Papers/arxiv_2510_22012/ErrataWitnesses.lean`.

---

### 1. Intermediate Semispray Coefficient (`1/2` vs `1/4`)

- **Source location**: `COVID_v2.tex`, Section 2, line 141.
- **Source statement**:
  $$G^k = \frac{1}{2}\left(\frac{\partial^2 L}{\partial x^j \partial y^k} y^j - \frac{\partial L}{\partial x^k}\right) = -\frac{1}{2}\left[\left(\frac{\partial X^k}{\partial x^j} - \frac{\partial X^j}{\partial x^k}\right) y^j + \frac{\partial X^j}{\partial x^k} X^j\right].$$
- **Note**: For $L(x, y) = \sum_{i=1}^6 (y^i - X^i(x))^2$, one has $\frac{\partial^2 L}{\partial y^i \partial y^j} = 2\delta_{ij}$, so the Euler–Lagrange equation $\frac{d}{dt}\frac{\partial L}{\partial y^k} - \frac{\partial L}{\partial x^k} = 0$ expands to $2\ddot{x}^k + \frac{\partial^2 L}{\partial x^j \partial y^k} y^j - \frac{\partial L}{\partial x^k} = 0$. Matching $\ddot{x}^k + 2 G^k = 0$ yields
  $$G^k = \frac{1}{4}\left(\frac{\partial^2 L}{\partial x^j \partial y^k} y^j - \frac{\partial L}{\partial x^k}\right),$$
  which agrees with the right-hand expression on lines 142–144. The middle expression on line 141 omits a factor of $1/2$ and equals $2 G^k$.
- **Formalized statement & counterexample**: `LagrangeHamilton.lagrangianSemispray` uses the exact factor `1 / 4`, yielding `covidSemispray_eq` and `covidEulerLagrange_iff_semispray`; the discrepancy at `(sampleCovidRates, sampleState, 0)` is verified in `erratum_semispray_factor_half`.

---

### 2. Sign of `(B / N²) S` in Six Jacobian Entries and Propagation to Propositions 1 and 5

*(Numbering note: in `COVID_v2.tex`, `proposition` and `remark` share the `theorem` counter, so Remark 4 at line 346 precedes the two Section 3 propositions, which compile as Propositions 5 and 6.)*

- **Source locations**:
  - Jacobian `J`: `COVID_v2.tex`, Section 2, lines 168, 171, 181, 184, 187, 197 (`J₁₁, J₁₂, J₁₆, J₂₁, J₂₂, J₂₆`).
  - Proposition 1 (`N = -(1/2)(J - Jᵀ)`): Section 2, lines 239, 251, 263 (`N¹₂, N¹₆, N²₆` and their skew-symmetric negatives).
  - Proposition 5 (`N_H = J + Jᵀ`): Section 3, lines 404, 417, 420, 432 (`N₁₁, N₁₆, N₂₂, N₂₆` and `N₆₁, N₆₂`).
- **Note**: Writing $B = \beta_s I_s + \beta_a I_a + \beta_h I_h$ and $N = S + E + I_s + I_a + I_h + R$, differentiating $X^1 = -(B/N)S$ and $X^2 = (B/N)S - \sigma E$ with respect to $S, E, R$ uses $\frac{\partial}{\partial x^j}(1/N) = -1/N^2$, which gives
  $$J_{11} = +\frac{B}{N^2} S - \frac{B}{N}, \quad J_{12} = J_{16} = +\frac{B}{N^2} S, \quad J_{21} = -\frac{B}{N^2} S + \frac{B}{N}, \quad J_{22} = -\frac{B}{N^2} S - \sigma, \quad J_{26} = -\frac{B}{N^2} S.$$
  In `COVID_v2.tex`, the sign of the $(B/N^2) S$ term is inverted in all six entries (whereas the remaining 30 entries of $J$, including $J_{13}, J_{14}, J_{15}, J_{23}, J_{24}, J_{25}$, have the exact signs). As a check, the corrected Jacobian satisfies Euler's homogeneity identity $J(x)\,x = X(x)$ (`covidJacobian_mulVec_self`).
- **Propagation**: Substituting the exact Jacobian into $N = -\frac{1}{2}(J - J^t)$ and $\mathbf{N} = J + J^t$ yields the corrected entries:
  - Proposition 1: $N^1_2 = -\frac{B}{N^2} S + \frac{1}{2}\frac{B}{N}$, $N^1_6 = -\frac{1}{2}\frac{B}{N^2} S$, $N^2_6 = +\frac{1}{2}\frac{B}{N^2} S$ (all other upper-triangular entries match `COVID_v2.tex`).
  - Proposition 5: $N_{11} = +2\frac{B}{N^2} S - 2\frac{B}{N}$, $N_{16} = +\frac{B}{N^2} S$, $N_{22} = 2\left(-\frac{B}{N^2} S - \sigma\right)$, $N_{26} = -\frac{B}{N^2} S$ (note that the two opposite sign inversions in $J_{12}$ and $J_{21}$ cancel in $N_{12} = J_{12} + J_{21} = B/N$, so $N_{12}$ and all remaining entries match `COVID_v2.tex`).
- **Formalized statements & counterexamples**: `covidJacobian`, `jacobianMatrix_covidVectorField`, `prop1_lagrangianNonlinearConn`, `prop5_hamiltonianNonlinearConn`; verified against the printed formulas on `(sampleCovidRates, sampleState)` in `erratum_jacobian_six_signs`, `erratum_prop1_lagrangeConn_three_signs`, and `erratum_prop5_hamiltonConn_four_signs`.

---

### 3. Index Placement and Sign of the Lagrangian Cartan `d`-Torsion Matrices `R_k` (Proposition 2)

- **Source location**: `COVID_v2.tex`, Section 2, lines 278–279, 288, and Proposition 2 (lines 292–298).
- **Source statement**: Line 278 defines $R_k = \left(R^i_{jk} := \frac{\delta N^i_j}{\delta x^k} - \frac{\delta N^i_k}{\delta x^j}\right)_{i,j=\overline{1,6}}$ and lines 288 and 296 state that $R_k = \frac{\partial N}{\partial x^k}$ is a skew-symmetric matrix.
- **Note**: For $N = -\frac{1}{2}(J - J^t)$ (velocity-independent) and $C^2$ vector field $X$, symmetry of mixed second partial derivatives gives the cyclic identity
  $$R^i_{jk} = \frac{\partial N^i_j}{\partial x^k} - \frac{\partial N^i_k}{\partial x^j} = -\frac{\partial N^j_k}{\partial x^i} = \frac{\partial N^k_j}{\partial x^i}.$$
  Consequently:
  1. Varying $(i, j)$ at fixed lower index $k$ yields a matrix $(R^i_{jk})_{i,j}$ that is neither skew-symmetric in $(i, j)$ nor equal to $\frac{\partial N}{\partial x^k}$ (for instance, its $(i, k)$ entry is $R^i_{kk} = 0$, whereas $\partial N^i_k / \partial x^k$ is generically nonzero).
  2. Fixing the upper index $k$ gives the skew-symmetric matrix $(R^k_{ij})_{i,j} = -\frac{\partial N}{\partial x^k}$, whose transpose $(R^k_{ji})_{i,j} = \frac{\partial N}{\partial x^k}$ equals $+\frac{\partial N}{\partial x^k}$ and satisfies the Hamiltonian duality $\mathbf{R}_k = -2 R_k$ of Proposition 6.
- **Formalized statements & counterexample**: `covidLagrangeDTorsionMatrix` defines the contravariant-slice skew-symmetric matrix $(R^k_{ji})_{i,j}$, proved equal to $\frac{\partial N}{\partial x^k}$ in `prop2_lagrangianDTorsion_eq_partialDeriv` and linked to $\mathbf{R}_k$ in `prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix`, alongside the cyclic identity `prop2_lagrangianDTorsion_cyclic`. Both the non-skewness/inequality of $(R^i_{jk})_{i,j}$ and the sign inversion of $(R^k_{ij})_{i,j}$ are verified at `(sampleCovidRates, sampleState)` with `k = 5` in `erratum_prop2_dTorsion_index_and_sign`.

---

### 4. Omitted `(N²₃)²` Term in the Expanded Yang–Mills Energy (Proposition 3 and Section 4)

- **Source locations**: `COVID_v2.tex`, Section 2, Proposition 3 (lines 308–311) and Section 4, level hypersurface $\Sigma_\rho$ (lines 467–470).
- **Note**: The skew-symmetric $6 \times 6$ matrix $N$ of Proposition 1 has 13 generically nonzero upper-triangular entries ($N^3_4 = N^4_5 = 0$ are the only two identically zero upper-triangular entries). Hence
  $$\mathcal{EYM}(x) = \frac{1}{2}\mathrm{Trace}(F \cdot F^t) = \sum_{1 \le i < j \le 6} (N^i_j)^2$$
  contains 13 squared terms. Both displayed expansions on lines 308–311 and lines 467–470 list only 12 squares, omitting $(N^2_3)^2$.
- **Formalized statements & counterexample**: `prop3_yangMillsEnergy` and `mem_yangMillsLevelSet_iff_sum_sq` include all 13 squared terms. On `(sampleCovidRates, sampleState)`, `N²₃ = -27/640 ≠ 0` and the true Yang–Mills energy strictly exceeds the 12-term sum (`erratum_prop3_yangMills_missing_N23`).

---

### 5. KCC Deviation Curvature Tensor Formula (`P` in Section 2)

- **Source location**: `COVID_v2.tex`, Section 2, lines 320–321.
- **Source statement**: With $\mathcal{E}^i = 2 G^i - N^i_j y^j$ and $\mathcal{E} = (\delta \mathcal{E}^i / \delta x^j)_{i,j}$, line 320 writes
  $$P = \frac{\partial N}{\partial x^k} y^k + \mathcal{E}.$$
- **Note**: While the paper's expressions for $\mathcal{E}^i$ (lines 325–327) and the four-term expansion of $\frac{\delta \mathcal{E}^i}{\delta x^j}$ (lines 334–344) are exact (`covidKccFirstInvariant_eq`, `covidKccHorizDerivMatrix_eq`), the Jacobi variation equation $\frac{D^2 \xi^i}{dt^2} = P^i_j \xi^j$ for the semispray $\ddot{x}^i + 2 G^i(x, \dot{x}) = 0$ with velocity-independent $N^i_j = \frac{\partial G^i}{\partial y^j}$ yields the KCC deviation curvature matrix
  $$P^i_j = -2\frac{\partial G^i}{\partial x^j} + \frac{\partial N^i_j}{\partial x^k} y^k + N^i_k N^k_j = \left(\frac{\partial N^i_j}{\partial x^k} - \frac{\partial N^i_k}{\partial x^j}\right) y^k - \frac{\delta \mathcal{E}^i}{\delta x^j} = R^i_{jk} y^k - \frac{\delta \mathcal{E}^i}{\delta x^j}.$$
  The expression on line 320 differs in both the sign of $\mathcal{E}$ and the missing $-\frac{\partial N^i_k}{\partial x^j} y^k$ term, so it coincides with neither $+P$ nor $-P$ in general.
- **Formalized statements & counterexample**: `covidKccDeviationMatrix_eq` and `not_isJacobiStableAt_diseaseFree` use the canonical `LagrangeHamilton.kccDeviationMatrix` (derived directly from the Jacobi variation equation); `erratum_kcc_deviation_matrix_formula` proves that the line-320 expression disagrees with $+P$ at `(sampleDFE, 0)` (opposite nonzero trace) and disagrees with $-P$ at `(sampleState, e₅)` (where entry `(0, 5)` of their sum equals `21/6400 ≠ 0`).

---

### 6. Minor Typographical Note

- **Proposition 5 matrix, entry `(6, 5)` (`COVID_v2.tex`, line 397)**: The printed matrix displays `$N_{56}=\gamma_{h}$` in the `(6, 5)` slot where symmetry gives `$N_{65} = N_{56} = \gamma_h$`. The entry value $\gamma_h$ is unaffected.

## Source & Attribution

- **Title**: *Lagrange and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease*
- **Author(s)**: Ana-Maria Boldeanu, Mircea Neagu
- **Copyright**: Copyright © 2025 Ana-Maria Boldeanu, Mircea Neagu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22012 (`arXiv:2510.22012v1`, compiled source `COVID_v2.tex`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes, **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), the complete mathematical content of Sections 1–4 of Boldeanu and Neagu (`arXiv:2510.22012v1`, `COVID_v2.tex`).

The six-compartment COVID-19 autonomous dynamical system of Gumel et al. (2020) is modeled directly on `EuclideanSpace ℝ (Fin 6)` with coordinates `(x 0, x 1, x 2, x 3, x 4, x 5) = (S, E, I_s, I_a, I_h, R)` and open domain `{x | totalPop x ≠ 0}`, where `totalPop x = ∑ i, x i`. All differential-geometric objects are built directly on the canonical Fréchet-derivative and Lagrange–Hamilton geometry definitions in `PaperLib.Geometry.Finsler.Basic` and `PaperLib.Geometry.LagrangeHamilton`:

- **Section 1 & Section 2 (eqs. `(1)`–`(3)` and Jacobian `J`)**: Six-compartment vector field `covidVectorField`, population-conservation balance with the deceased compartment `dD/dt = δ_s I_s + δ_h I_h`, `C^∞` smoothness on `{x | totalPop x ≠ 0}`, exact Fréchet Jacobian `covidJacobian`, and Euler degree-1 homogeneity `J(x) x = X(x)`.
- **Section 2 (eqs. `(4)`–`(5)` and Propositions 1–3)**: Least-squares Lagrangian `L(x, y) = ‖y - X(x)‖²` and global action minimization along ODE solutions; Euclidean metric `g = I` and Euler–Lagrange semispray `G`; canonical Lagrangian nonlinear connection `N = -(1/2)(J - Jᵀ)` (Proposition 1); skew-symmetric Cartan `d`-torsion matrices `R_k = ∂N/∂xᵏ` and vanishing of their lower-right `4 × 4` block (Proposition 2); electromagnetic-like matrix `F = -N` and Lagrangian Yang–Mills energy `EYM(x) = (1/2) tr(F Fᵀ)` expanded into its 13 nonzero upper-triangular squares (Proposition 3).
- **Section 2 (KCC theory & Jacobi stability, Remark 4)**: First KCC invariant `𝓔(x, y) = 2 G - N y`, four-term adapted horizontal derivative matrix `δ𝓔ⁱ/δxʲ`, KCC deviation curvature tensor `P` satisfying the Jacobi variation equation, and proof that every disease-free equilibrium `(S, 0, 0, 0, 0, R)` with `S + R ≠ 0` is Jacobi unstable (so the system is not globally Jacobi stable on `{x | totalPop x ≠ 0} × ℝ⁶`). Because `proposition` and `remark` share the `theorem` counter in `COVID_v2.tex`, Remark 4 precedes the Section 3 propositions, which compile as Propositions 5 and 6.
- **Section 3 (eq. `(6)` and Propositions 5–6)**: Legendre transform `p = ∂L/∂y = 2(y - X)` to the least-squares Hamiltonian `H(x, p) = (1/4) ‖p‖² + ⟪X(x), p⟫`, Hamiltonian canonical nonlinear connection `N_H = J + Jᵀ` (Proposition 5), Hamiltonian Cartan `d`-torsions `R_{H,k} = ∂(J - Jᵀ)/∂xᵏ = -2 R_k` (Proposition 6), and the decomposition `J = (1/2) N_H - N`.
- **Section 4 (Conclusion)**: Constant-level Yang–Mills energy hypersurfaces `Σ_ρ = {x | totalPop x ≠ 0 ∧ EYM(x) = ρ}` (empty for `ρ < 0`, characterized by the 13-square equation for `ρ ≥ 0`) and the combinatorial count `C(6, 3) = 20` of 3-dimensional coordinate projections.

Five calculation and formula discrepancies in `COVID_v2.tex` (the factor `1/2` vs `1/4` in the intermediate semispray formula, six inverted `(B/N²) S` signs in `J` propagating to Propositions 1 and 5, index placement and sign of `R_k` in Proposition 2, the omitted `(N²₃)²` term in Proposition 3 and Section 4, and the sign/torsion mismatch in the KCC deviation matrix formula) are amended in the formalized statements and verified with compiling intended-domain counterexamples. See `## Formalization Notes` for complete details.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2510_22012` and are re-exported by `Papers/arxiv_2510_22012.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_22012/Defs.lean` | `CovidRates`, `IsEpidemiological`, `totalPop`, `infectionForce`, `deceasedRate`, `covidVectorField`, population balance, `C^∞` smoothness, `covidJacobian`, `jacobianMatrix_covidVectorField`, `covidJacobian_mulVec_self`, and positive witnesses (`sampleCovidRates`, `sampleState`, `sampleDFE`). |
| `Papers/arxiv_2510_22012/LagrangeGeometry.lean` | Eqs. `(4)`–`(5)` (`covidLagrangian_eq_sum_six`, `covidSemispray_eq`, `covidEulerLagrange_iff_semispray`), Proposition 1 (`covidLagrangeConn`, `prop1_lagrangianNonlinearConn`), Proposition 2 (`covidLagrangeDTorsionMatrix`, `prop2_lagrangianDTorsion_eq_partialDeriv`), Proposition 3 (`prop3_yangMillsEnergy`), and Section 4 (`yangMillsLevelSet`, `card_coordTripleProjections`). |
| `Papers/arxiv_2510_22012/JacobiAndHamilton.lean` | KCC first invariant (`covidKccFirstInvariant_eq`), horizontal derivative (`covidKccHorizDerivMatrix_eq`), KCC deviation matrix (`covidKccDeviationMatrix_eq`), Jacobi instability at disease-free equilibria (`not_isJacobiStableAt_diseaseFree`), eq. `(6)` & Legendre transform (`covidHamiltonian_eq_sum_six`, `covidHamiltonian_eq_legendre`), Proposition 5 (`covidHamiltonConn`, `prop5_hamiltonianNonlinearConn`), and Proposition 6 (`prop6_hamiltonianDTorsion_eq_partialDeriv_skew`, `prop6_hamiltonianDTorsion_eq_neg_two_smul_partialDeriv`). |
| `Papers/arxiv_2510_22012/ErrataWitnesses.lean` | Matrix duality bridge (`prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix`), joint non-vacuity (`intended_domain_nonvacuity`), and seven compiling counterexample theorems corresponding to `## Formalization Notes`. |
