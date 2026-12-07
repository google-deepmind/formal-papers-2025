# On the Inversion of Polynomials of Discrete Laplace Matrices (`arXiv:2511.19724v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sabia Asghar, Qiyao Peng, Fred Vermolen, and Cornelis Vuik**,
*"On the Inversion of Polynomials of Discrete Laplace Matrices"* (`arXiv:2511.19724v2`), inside
`namespace Papers.arxiv_2511_19724`.

## Formalization Notes

The notes below record three minor typographical and scaling discrepancies in compiled display
equations of `Manuscript.tex` (`arXiv:2511.19724v2`), together with
their Lean 4 counterexamples on genuine carriers and the corresponding amended statements in
`namespace Papers.arxiv_2511_19724`.

### 1. Extra Mesh-Spacing Factor `h` in Intermediate 1D Green's Function Display (Section 4.1, line 355)

- **Compiled location**: `Manuscript.tex`, Section 4.1, proof of
  Theorem 2, unnumbered display at line 355.
- **Compiled text**: Rewriting Equation (22) (line 319:
  `(A^{-1})_{ik} = h^2 ((n + 1 - k)/(n + 1) i - (i - k)_+)`), line 355 writes
  $$(A^{-1})_{ik} = h^2 \left(\frac{n+1-k}{n+1} x_i - (x_i - x_k)_+\right)$$
  with interior nodes $x_i = i h$. Because $x_i = i h$ and $x_k = k h$ already carry one factor of
  $h$, multiplying by $h^2$ produces an overall factor of $h^3$ rather than $h^2$. Notably, the
  immediately following line 359 reverts to the integer-index form
  $h^2 \left(\frac{n+1-k}{n+1} j - (j - k)_+\right)$, so Theorem 2 itself holds as stated.
- **Counterexample in Lean**: `Papers.arxiv_2511_19724.dirichlet1D_line355_counterexample`
  (`Papers/arxiv_2511_19724/Dirichlet1D.lean`) evaluates `Matrix.dirichletLaplacian1D 2 (1 / 3)` on
  real mesh coordinates $x_r = (r + 1) h$ at $n = 2$, $h = 1/3$ for both $(0, 1)$ and $(1, 0)$:
  `Fin 2 × Fin 2` (1-based $(1, 2)$ and $(2, 1)$, exercising the positive-part ramp
  $(x_2 - x_1)_+ = 1/3 > 0$), showing $(A^{-1})_{1,2} = (A^{-1})_{2,1} = 1/27$, whereas the line-355
  coordinate expression evaluates to $1/81 \neq 1/27$ on both entries.
- **Formalization**: `dirichlet1DClosedInv` (`Dirichlet1D.lean`) formalizes the integer-index formula from
  Equation (22) (equivalently $h \left(\frac{n+1-k}{n+1} x_i - (x_i - x_k)_+\right)$ in physical
  coordinates), and `dirichlet1D_closedInv_eq_spectralInv` proves both `(L_{n,h})⁻¹ = dirichlet1DClosedInv n h`
  and `dirichlet1DSpectralInv n h = dirichlet1DClosedInv n h`.

### 2. Repeated `x` Coordinate in Continuous Mixed Dirichlet–Neumann Eigenmodes (Section 4.2, line 525)

- **Compiled location**: `Manuscript.tex`, Section 4.2, unnumbered
  display at line 525.
- **Compiled text**: For the 2D mixed boundary-value problem on $\Omega = (0, 1)^2$ with Dirichlet
  conditions $u(0, y) = u(x, 0) = 0$ and Neumann conditions $\partial u / \partial n = 0$ at $x = 1$
  and $y = 1$ (lines 517–520), line 525 writes
  $$\phi_{k_1, k_2}(x, y) = 2 \sin\left(\frac{\pi}{2}(2k_1 - 1)x\right) \sin\left(\frac{\pi}{2}(2k_2 - 1)x\right),$$
  repeating $x$ in the second sine factor instead of $y$. As written, this function is independent
  of $y$, fails the Dirichlet condition $u(x, 0) = 0$, and does not satisfy $-\Delta \phi = \hat{\lambda}_{k_1, k_2} \phi$.
- **Counterexample in Lean**: `Papers.arxiv_2511_19724.mixed2D_line525_counterexample`
  (`Papers/arxiv_2511_19724/Dirichlet2D.lean`) defines the verbatim line-525 function $\phi$ on
  `EuclideanSpace ℝ (Fin 2)` for $k_1 = k_2 = 1$ (`(0, 0)`) and proves both that it violates the
  Dirichlet boundary condition along $y = 0$ at `!₂[1, 0]` ($\phi(1, 0) = 2 \neq 0$) and that it
  fails the interior eigenvalue equation $-\Delta \phi = \hat{\lambda}_{1,1} \phi$ at
  `!₂[1 / 2, 1 / 2]` ($-\Delta \phi(1/2, 1/2) = 0 \neq (\pi^2 / 2) \cdot 1$).
- **Formalization**: `mixed2DSineFun` (`Dirichlet2D.lean`) evaluates the second factor at `x 1` ($y$), for
  which `neg_laplacian_mixed2DSineFun`, `mixed2DSineFun_dirichlet_bc`, `mixed2DSineFun_neumann_x_one`,
  `mixed2DSineFun_neumann_y_one`, and `intervalIntegral_mixed2DSineFun_mul` establish the continuous
  eigenproblem, mixed boundary conditions, and $L^2((0, 1)^2)$ orthonormality.

### 3. Omitted Mesh-Spacing Factor `h` in Discrete Mixed Dirichlet–Neumann Eigenvalues (Section 4.2, line 529)

- **Compiled location**: `Manuscript.tex`, Section 4.2, unnumbered
  display at line 529.
- **Compiled text**: With mesh spacing $h = 1 / N$ on nodes $x_j = j h, y_j = j h$ ($j = 1, \ldots, N$),
  line 529 displays the discrete eigenvalues as
  $$\lambda_{k_1, k_2} = \frac{4}{h^2} \left(\sin^2\left(\frac{\pi}{4}(2k_1 - 1)\right) + \sin^2\left(\frac{\pi}{4}(2k_2 - 1)\right)\right),$$
  omitting the mesh-spacing factor $h$ inside the sine arguments (note that
  $\sin^2(\frac{\pi}{4}(2k - 1)) = 1/2$ for every integer $k$, which would make every mode equal to
  $4 / h^2$ rather than converging to $\hat{\lambda}_{k_1, k_2}$ as $h \to 0$).
- **Counterexample in Lean**: `Papers.arxiv_2511_19724.mixed2D_line529_counterexample`
  (`Papers/arxiv_2511_19724/Dirichlet2D.lean`) shows at $N = 2$, $h = 1/2$, and $(k_1, k_2) = (1, 1)$
  (`(0, 0) : Fin 2 × Fin 2`) that the verbatim line-529 expression equals $16$, whereas the actual
  eigenvalue of the centered ghost-point discretization `mixed2DLaplacian 2 (1 / 2)` on the `(0, 0)`
  eigenmode is $16 - 8\sqrt{2} \neq 16$.
- **Formalization**: `mixed1DEig` and `mixed2DEig` (`Dirichlet2D.lean`) restore the factor $h$ inside the
  sine arguments ($\frac{4}{h^2}(\sin^2(\frac{\pi}{4}(2k_1 - 1)h) + \sin^2(\frac{\pi}{4}(2k_2 - 1)h))$),
  and `mulVec_mixed2DLaplacian_mode`, `isUnit_mixed2DLaplacian`, `mixed2D_solve_iff`, and
  `mixed2D_inv_apply` establish the exact eigenpairs, invertibility, and spectral solver.

## Source & Attribution

- **Title**: *On the Inversion of Polynomials of Discrete Laplace Matrices*
- **Author(s)**: Sabia Asghar, Qiyao Peng, Fred Vermolen, Cornelis Vuik
- **Copyright**: Copyright © 2025 Sabia Asghar, Qiyao Peng, Fred Vermolen, Cornelis Vuik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19724 (`arXiv:2511.19724v2`, submitted 2025-11-26); DOI: https://doi.org/10.1016/j.rinam.2026.100686; *Results in Applied Mathematics* (Elsevier)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, corollaries, algebraic derivations, and elliptic/parabolic
finite-difference discretizations in `Manuscript.tex` (`arXiv:2511.19724v2`) are proved in Lean 4
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture hypotheses.

- **Empirical figures**: Figures 1–5 in `Manuscript.tex` compare floating-point spectral sums
  against numerical `LU` routines for illustrative parameter values; these benchmark plots are not
  mathematical theorems, while the underlying discrete linear systems, exact solutions, and
  asymptotic `τ → ∞` convergence properties are formalized in full.
- **Formalization notes**: Three typographical/scaling discrepancies in compiled display equations
  (`Manuscript.tex`, lines 355, 525, and 529) are recorded in `## Formalization Notes` alongside
  verified counterexamples and amended formulations.

## Module Structure

| Module | Paper Section | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_19724/SpectralExpansion.lean` | Sections 2 & 3 | Weighted inner products `weightedDot` / `meanDot`, orthogonal-eigenvector linear solvers and entrywise matrix inversion, integer powers `A ^ m` (`m : ℤ`), characteristic-polynomial and algebraic-multiplicity mapping for `P(A)` (`charpoly_aeval_map_complex`, `rootMultiplicity_le_rootMultiplicity_aeval`), diagonalizable `P(A)` similarity (`aeval_eq_conj_diagonal`), SPD preservation (`posDef_aeval_of_coeff_nonneg`), and spectral inversion of `P(A)` (`aeval_solve_iff`, `aeval_inv_apply_eq_sum`). |
| `Papers/arxiv_2511_19724/Dirichlet1D.lean` | Section 4.1 | Continuous 1D Dirichlet Sturm–Liouville eigenproblem (`neg_laplacian_dirichletSineFun`, `intervalIntegral_dirichletSineFun_mul`), discrete 1D Dirichlet Laplacian `Matrix.dirichletLaplacian1D` eigenpairs and projected/normalized DST-I modes, closed-form Green's matrix `dirichlet1DClosedInv` vs. spectral inverse `dirichlet1DSpectralInv` via weighted power/trigonometric sums (`sum_nat_mul_pow`, `sum_nat_mul_sin`, `sum_nat_mul_cos`, `sum_posPart_mul_sin`, `dirichlet1D_closedInv_eq_spectralInv`), and screened Poisson `-u'' + α u = 1` inversion. |
| `Papers/arxiv_2511_19724/Dirichlet2D.lean` | Section 4.2 | Continuous 2D Dirichlet eigenproblem on `(0, 1)^2`, 2D 5-point Kronecker-sum Laplacian `dirichlet2DGridMat`, column-major flattening `flatten2DEquiv` with 1-based forward and piecewise `mod`/`div` inverse formulas, flattened `dirichlet2DMat` solver and entrywise inverse, fourth-order `Δ²u - Δu + u = 1` polynomial inversion, and mixed Dirichlet–Neumann discretization `mixed2DLaplacian` with boundary-halved trapezoidal orthogonality. |
| `Papers/arxiv_2511_19724/DirichletHigherDim.lean` | Section 4.3 | Continuous `d`-dimensional Dirichlet eigenproblem on `(0, 1)^d`, `d`-dimensional finite-difference Dirichlet Laplacian `dirichletMDGridMat`, tensor-product eigenmodes and eigenvalue bounds `0 < λ < 4d / h²`, base-`N` multi-index flattening via `finFunctionFinEquiv` with 1-based algebraic identities, and `d`-dimensional polynomial spectral inversion. |
| `Papers/arxiv_2511_19724/TimeDependent.lean` | Section 4.4 | Semi-discrete parabolic ODE `u'(t) + A u(t) = 0` (`semiDiscreteHeatSol`, `hasDerivAt_semiDiscreteHeatSol`), Backward Euler `(I + Δt A)^τ` binomial matrix-polynomial expansion, closed-form spectral solution, entrywise inverse, energy decay, and `τ → ∞` decay to zero, Crank–Nicolson unconditional `weightedDot` stability and `τ → ∞` decay, and 1D/2D second- and fourth-order parabolic PDE specializations. |
| `Papers/arxiv_2511_19724.lean` | Umbrella | Re-exports all five modules of `Papers.arxiv_2511_19724`. |
