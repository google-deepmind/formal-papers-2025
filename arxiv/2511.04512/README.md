# Preconditioning of GMRES for Helmholtz Problems with Quasimodes (`arXiv:2511.04512v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, and analytical cavity examples in:

> Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud,
> *"Preconditioning of GMRES for Helmholtz problems with quasimodes"*,
> `arXiv:2511.04512v1` (2025).

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2511.04512v1`) during formal verification, together with formal counterexamples and amended statements in `Papers.arxiv_2511_04512`.

### 1. Local Harmonic Ritz GMRES Convergence Bound (`thm:harmonicRitzValues`, `main.tex`, lines 129–142)

- **Compiled statement**: For a non-singular diagonalizable matrix $\mathbf{A} \in \mathbb{C}^{N \times N}$, $J \in [1, l]$, a subset $N_J^{(l)}$ of $J$ harmonic Ritz values at iteration $l$, a subset $\Lambda_J$ of $J$ eigenvalues of $\mathbf{A}$, and $\Lambda_J^c := \sigma(\mathbf{A}) \setminus \Lambda_J$, Theorem 2.6 states for any $m > 0$ with $l + m < N$:
  $$\frac{\|\mathbf{r}_{l+m}\|_2}{\|\mathbf{r}_l\|_2} \leq \left(\sum_{\lambda_i \in \Lambda_J^c} \kappa(\lambda_i)\right) \max_{\lambda_i \in \Lambda_J^c} |s_J^l(\lambda_i)| \min_{q_m \in \mathcal{P}_m^1} \max_{\lambda_i \in \Lambda_J^c} |q_m(\lambda_i)|,$$
  where $s_J^l(z) := \prod_{\lambda_j \in \Lambda_J} (1 - z/\lambda_j) \prod_{\nu_j^{(l)} \in N_J^{(l)}} (1 - z/\nu_j^{(l)})^{-1}$ and $\kappa(\lambda_i) := \|\hat{\mathbf{v}}_i\|_2 \|\mathbf{v}_i\|_2$.
- **Mathematical issues under the stated hypotheses**:
  1. **Repeated eigenvalues in $\Lambda_J^c$**: When an eigenvalue $\lambda \in \Lambda_J^c$ has geometric/algebraic multiplicity $\mu > 1$, the eigenvector expansion $\mathbf{r}_l = \sum_{i=1}^N (\hat{\mathbf{v}}_i^* \mathbf{r}_l)\mathbf{v}_i$ sums over all $N$ eigenbasis indices $i$ whose eigenvalue $\lambda_i$ lies in $\Lambda_J^c$, not over distinct spectral values. Summing $\kappa(\lambda_i)$ only once per distinct eigenvalue $\lambda \in \Lambda_J^c$ undercounts by a factor up to $\mu$.
  2. **Missing pole disjointness $N_J^{(l)} \cap \Lambda_J^c = \emptyset$**: The theorem allows arbitrary $J$-element subsets $N_J^{(l)}$ and $\Lambda_J$ without requiring $N_J^{(l)} \cap \Lambda_J^c = \emptyset$. If a chosen harmonic Ritz value $\nu \in N_J^{(l)}$ coincides with an eigenvalue $\lambda \in \Lambda_J^c$, the factor $(1 - \lambda/\nu)^{-1}$ in $s_J^l(\lambda)$ has a zero denominator (which evaluates to $0$ under totalized division, collapsing the right-hand side to $0$ while $\|\mathbf{r}_{l+m}\|_2 / \|\mathbf{r}_l\|_2 > 0$).
  3. **GMRES stagnation ($\mathbf{r}_l = 0$ or $\deg p_l < J$)**: If $\mathbf{r}_l = 0$, the ratio $\|\mathbf{r}_{l+m}\|_2 / \|\mathbf{r}_l\|_2$ is undefined. Moreover, if GMRES stagnates at iteration $l$ (for instance $\mathbf{r}_l = \mathbf{r}_{l-1} \neq 0$), the minimizing polynomial $p_l \in \mathcal{P}_l^1$ can have degree strictly less than $l$ (even $\deg p_l = 0$, having no roots at all), so a set $N_J^{(l)}$ of $J$ roots of $p_l$ need not exist without a non-stagnation / full-degree hypothesis $\deg p_l = l$.
- **Formal counterexamples & repairs (`Papers/arxiv_2511_04512/GMRESHarmonicRitz.lean`)**:
  - `erratum_repeated_eigenvalues_fin_nine` constructs a diagonalizable matrix on $\mathbb{C}^9$ with a repeated eigenvalue in $\Lambda_J^c$ where the distinct-eigenvalue sum strictly underestimates $\|\mathbf{r}_{l+m}\|_2 / \|\mathbf{r}_l\|_2$.
  - `erratum_pole_disjointness_fin_four` constructs a diagonalizable matrix on $\mathbb{C}^4$ where a harmonic Ritz value in $N_J^{(l)}$ hits an eigenvalue in $\Lambda_J^c$, making the pole-divided bound vanish while $\|\mathbf{r}_{l+m}\|_2 / \|\mathbf{r}_l\|_2 > 0$.
  - `erratum_stagnation_degree_zero_fin_three` constructs a non-singular diagonalizable matrix on $\mathbb{C}^3$ where GMRES stagnates at step $l = 1$ with $\mathbf{r}_1 = \mathbf{r}_0 \neq 0$ and minimizing polynomial $p_1 = 1$ having zero roots.
  - `thm_harmonicRitzValues_general` and `thm_harmonicRitzValues_simple` prove the amended inequality summing $\kappa_i = \|\hat{\mathbf{v}}_i\|_2 \|\mathbf{v}_i\|_2$ over eigenbasis indices $\{i \mid \lambda_i \in \Lambda_J^c\}$ under explicit $\mathbf{r}_l \neq 0$, root membership in $p_l$, and $N_J^{(l)} \cap \Lambda_J^c = \emptyset$ hypotheses.

### 2. Closed Rectangular Cavity Resonance Frequencies (`eq:quasimodes`, `main.tex`, lines 249, 273, 297)

- **Compiled statement**: Equation (10) (`eq:quasimodes`, line 249) writes the closed rectangular cavity resonance wave numbers as
  $$k_{n,m} = \pi \sqrt{\frac{(m + 1/2)^2}{L_{\mathcal{O}}^2} + \frac{n^2}{l_{\mathcal{O}}^2}}, \quad m, n > 0,$$
  whereas lines 273 and 297 evaluate $k_{0,3}$ and $k_{0,13}$ at $L_{\mathcal{O}} = 1.3$ and $l_{\mathcal{O}} = 0.4$ (giving $k_{0,3} \approx 23.5929 \approx 23.591$ and $k_{0,13} \approx 102.1088 \approx 102.11$).
- **Mathematical issues**:
  1. Requiring $m, n > 0$ excludes $m = 0$ (and $n = 0$, the fundamental mode $\sin(\frac{\pi x}{2 L_{\mathcal{O}}})$ with Neumann conditions on top and bottom walls $y \in \{0, l_{\mathcal{O}}\}$), even though the paper's two numerical benchmarks $k_{0,3}$ and $k_{0,13}$ both have $m = 0$.
  2. The formula displays $(m + 1/2)^2 / L_{\mathcal{O}}^2 + n^2 / l_{\mathcal{O}}^2$ (corresponding to index pair $(m, n)$) while labeling the left-hand side $k_{n,m}$.
- **Formal repair (`Papers/arxiv_2511_04512/CavityPML.lean`, `Papers/arxiv_2511_04512/OpenCavityQuasimodes.lean`)**:
  - `cavityResonanceWaveNumber L_O l_O m n` is defined for all $m, n \in \mathbb{N}$ ($m, n \ge 0$), `laplacian_closedCavityMode` and `closedCavityMode_boundary_conditions` verify the eigenvalue and mixed Dirichlet/Neumann boundary conditions for all $m, n \in \mathbb{N}$, and `section4_cavity_resonance_parameters` (in `OpenCavityQuasimodes.lean`) proves $|k_{0,3} - 23.591| < 2 \times 10^{-3}$ and $|k_{0,13} - 102.11| < 2 \times 10^{-3}$ at $L_{\mathcal{O}} = 1.3$, $l_{\mathcal{O}} = 0.4$.

### 3. Compact Support Containment in Quasimode Definition (`def:quasimodes`, `main.tex`, lines 91–92)

- **Compiled statement**: Definition 1.1 (`def:quasimodes`) requires a compact set $K \subset \Omega$ inside the open domain $\Omega \subset \mathbb{R}^2$ such that $\mathrm{supp}(u_j) \subset K$ for all $j$, together with boundary conditions $u_j = 0$ or $\partial_{\boldsymbol{n}} u_j = 0$ on $\Gamma \subseteq \partial\Omega$.
- **Mathematical observation**: Because $\Omega$ is open and $K \subset \Omega$ is compact, $\mathrm{dist}(K, \partial\Omega) > 0$, so every $u_j$ vanishes identically in an open neighborhood of $\partial\Omega$ and therefore satisfies both homogeneous Dirichlet and homogeneous Neumann boundary conditions on every $\Gamma \subseteq \partial\Omega$ automatically (whereas open-cavity quasimodes whose support touches the cavity walls satisfy $K \subseteq \overline{\Omega}$).
- **Formalization (`Papers/arxiv_2511_04512/Quasimodes.lean`)**:
  - Both the literal formulation `IsQuasimodeFamily` ($K \subseteq \Omega$) and the closure-supported formulation `IsClosureSupportedQuasimodeFamily` ($K \subseteq \overline{\Omega}$) are formalized, and `automatic_bcs_of_tsupport_subset_compact_open` / `isQuasimodeFamily_dirichlet_iff_neumann` prove that `IsQuasimodeFamily` automatically satisfies both boundary conditions on any $\Gamma \subseteq \partial\Omega$.

## Source & Attribution

- **Title**: *Preconditioning of GMRES for Helmholtz problems with quasimodes*
- **Author(s)**: Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud
- **Copyright**: Copyright © 2025 Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04512 (`arXiv:2511.04512v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2511_04512` and its supporting `PaperLib` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Formalized mathematical content**: Every mathematical definition, proposition, theorem, equation, and analytical model across Sections 1–4 (`def:quasimodes`, `eq:linsys`, `eq:gmres`, `eq:minResidual`, `def:harmonicRitzValues`, `thm:harmonicRitzValues`, `def:def`, `eq:deflatedLinearSystem`, `eq:singularSystem`, `eq:helmholtzPB`, `eq:quasimodes`, and the Section 4 cavity resonance parameters) is formalized with complete proofs, together with amended statements and counterexamples for the three source-statement discrepancies documented in `## Formalization Notes`.
- **Numerical simulation figures and iteration tables**: Section 4 also reports finite-element solver iteration histories and spectrum plots generated externally in `FreeFEM`/`FFDDM` (`Figures 1–3` and `Table 1`, lines 257–343 of `main.tex`). Those empirical `FreeFEM` run logs are not mathematical theorems, while the underlying PDE/PML problem (`eq:helmholtzPB`), closed-cavity modes (`eq:quasimodes`), open-cavity quasimode family, and wave-number enclosures (`k_{0,3} ≈ 23.591`, `k_{0,13} ≈ 102.11`) are formally proved in `CavityPML.lean` and `OpenCavityQuasimodes.lean`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2511_04512` and are re-exported by [`Papers/arxiv_2511_04512.lean`](Papers/arxiv_2511_04512/).

1. **[`Papers/arxiv_2511_04512/Quasimodes.lean`](Papers/arxiv_2511_04512/Quasimodes.lean)** — *Section 1 (`def:quasimodes`)*:
   - `BoundaryCondition`, `MemH1Loc` (local complex Sobolev space $H^1_{\mathrm{loc}}(\Omega; \mathbb{C})$ with bidirectional bridge to `TauCeti.W12Complex` on relatively compact subdomains), `HasDistHelmholtzResidual`, `HasWeakDirichletBC`, and `HasWeakNeumannBC`.
   - `IsQuasimodeFamily` (literal uniform compact support $K \subset \Omega$) and `IsClosureSupportedQuasimodeFamily` (intended-domain support $K \subseteq \overline{\Omega}$).
   - `automatic_bcs_of_tsupport_subset_compact_open` and `isQuasimodeFamily_dirichlet_iff_neumann`, showing that interior compact support $K \subset \Omega$ automatically forces both weak Dirichlet and weak Neumann boundary conditions on any $\Gamma \subseteq \partial\Omega$.

2. **[`Papers/arxiv_2511_04512/GMRESHarmonicRitz.lean`](Papers/arxiv_2511_04512/GMRESHarmonicRitz.lean)** — *Section 2 (`eq:linsys`, `eq:gmres`, `eq:minResidual`, `def:harmonicRitzValues`, `thm:harmonicRitzValues`)*:
   - `krylovSubspace`, `gmresResidual`, `gmresIterate_eq_isLeast`, `residualPolySet`, and `minResidual_eq_isLeast`.
   - `harmonicRitzValues`, `zero_notMem_harmonicRitzValues`, and `card_harmonicRitzValues_eq_of_gmresResidual_ne`.
   - `exists_min_eval_residualPolySet` (Chebyshev minimax attainment on finite sets), `thm_harmonicRitzValues_general`, `thm_harmonicRitzValues_simple`, and `thm_harmonicRitzValues_simple_attained` (repaired local harmonic Ritz residual bounds for diagonalizable non-singular matrices).
   - `abs_harmonicRitzFilter_sub_one_le` and `exists_delta_harmonicRitzFilter_sub_one_lt` (quantitative near-eigenvalue filter stability $|s_J^{(l)}(\lambda) - 1| \to 0$).
   - `exists_harmonicRitz_local_bound_fin_three` (non-normal active contraction witness) and explicit counterexamples `erratum_repeated_eigenvalues_fin_nine`, `erratum_pole_disjointness_fin_four`, and `erratum_stagnation_degree_zero_fin_three`.

3. **[`Papers/arxiv_2511_04512/ORASDeflation.lean`](Papers/arxiv_2511_04512/ORASDeflation.lean)** — *Section 3 (`def:def`, `P_adef`, `eq:deflatedLinearSystem`, `eq:singularSystem`)*:
   - `IsPartitionOfUnity` and `orasPrecondInv` ($\mathbf{M}_{\mathrm{oras}}^{-1} = \sum_{s=1}^{\mathcal{S}} \mathbf{R}_s^T \mathbf{D}_s \mathbf{B}_s^{-1} \mathbf{R}_s$), with partition reconstruction and non-overlapping local-solve invertibility.
   - `deflationGram` ($\mathbf{E} = \mathbf{Z}^* \mathbf{A} \mathbf{Z}$), `deflationLift` ($\mathbf{Q} = \mathbf{Z} \mathbf{E}^{-1} \mathbf{Z}^*$), `leftDeflationProj` ($\mathbf{P}_{\mathrm{def}} = \mathbf{I} - \mathbf{A}\mathbf{Q}$), and `rightDeflationProj` ($\mathbf{Q}_{\mathrm{def}} = \mathbf{I} - \mathbf{Q}\mathbf{A}$), with idempotence, intertwining, and direct-sum subspace decompositions.
   - `adaptedDeflationPrecond` ($\mathbf{P}_{\mathrm{adef}} = \mathbf{M}_{\mathrm{oras}}^{-1} \mathbf{P}_{\mathrm{def}} + \mathbf{Q}$), `DeflatedLinearSystem`, `eq_singularSystem_nonsingular_iff` (García Ramos–Kehl–Nabben nonsingularity theorem), and `eigenvector_deflation_gram_nonsingular` / `oras_eigenvector_deflation_nonsingular` ($\mathbf{A}\mathbf{P}_{\mathrm{adef}}\mathbf{Z} = \mathbf{Z}$).
   - `exists_nonHermitian_oras_adaptedDeflation_witness` and `exists_adaptedDeflationPrecond_singular_of_isUnit_deflationGram_fin_two`.

4. **[`Papers/arxiv_2511_04512/CavityPML.lean`](Papers/arxiv_2511_04512/CavityPML.lean)** — *Section 4 (`eq:helmholtzPB`, `eq:quasimodes`, closed cavity)*:
   - `incidentPlaneWave` ($u_{\mathrm{inc}}(x, y) = e^{i k (\cos\theta\, x + \sin\theta\, y)}$), `contDiff_incidentPlaneWave`, `laplacian_incidentPlaneWave`, and `incidentPlaneWave_helmholtz`.
   - `pmlDamping`, `pmlStretch`, `pmlOperator`, `pmlOperator_eq_laplacian_add_of_mem_box` (exact reduction of `eq:helmholtzPB` to $-\Delta u - k^2 u = 0$ on $(-L_x, L_x) \times (-L_y, L_y)$), and `HasPMLScatteringProblem.helmholtz_on_dom`.
   - `cavityResonanceWaveNumber`, `closedCavityMode`, `normalizedClosedCavityMode`, `laplacian_closedCavityMode`, `closedCavityMode_boundary_conditions`, and `setIntegral_norm_sq_normalizedClosedCavityMode`.

5. **[`Papers/arxiv_2511_04512/OpenCavityQuasimodes.lean`](Papers/arxiv_2511_04512/OpenCavityQuasimodes.lean)** — *Section 4 (`sec:num`, open-cavity quasimodes & resonance enclosures)*:
   - `openCavityExteriorDomain` and `openCavityExteriorDomain_unbounded` (exterior scattering domain $\Omega = \mathbb{R}^2 \setminus \Gamma_{\mathrm{obs}}$ for the open-cavity obstacle).
   - `exists_openCavity_quasimodeFamily` and `exists_openCavity_closureSupportedQuasimodeFamily` (smooth cutoff extension of closed-cavity eigenmodes yielding quasimode families on $\Omega$ with asymptotic wave numbers $k_{m,n} = \sqrt{(m\pi/L_{\mathcal{O}})^2 + (n\pi/l_{\mathcal{O}})^2}$).
   - `section4_cavity_resonance_parameters` ($L_{\mathcal{O}} = 1.3$, $l_{\mathcal{O}} = 0.4$, $k_{0,3} \approx 23.5929$, $k_{0,13} \approx 102.1088$).

### Reusable `PaperLib` Foundations

General, paper-independent linear-algebra theory developed for this formalization resides in `PaperLib`:
- [`PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/HarmonicRitz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/HarmonicRitz.lean): GMRES residual polynomials, harmonic Ritz values, biorthogonal eigenbasis residual estimates, and harmonic Ritz filter bounds.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/Deflation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Deflation.lean): partitions of unity, complex ORAS preconditioners, two-sided deflation projectors, adapted deflation preconditioners, and García Ramos–Kehl–Nabben nonsingularity criteria.
