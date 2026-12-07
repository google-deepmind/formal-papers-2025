# A Note on Non-Hydrodynamic Solutions of Kinetic Systems (`arXiv:2508.17370v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of **Florian Kogelbauer and Ilya Karlin**, *"A Note on Non-Hydrodynamic Solutions of Kinetic Systems"*, `arXiv:2508.17370v2` (staged source dated 2025-10-21).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of:

- **Authors**: Florian Kogelbauer and Ilya Karlin
- **Title**: *A Note on Non-Hydrodynamic Solutions of Kinetic Systems*
- **Source**: `arXiv:2508.17370v2` (staged source dated 2025-10-21; `main.tex`)

Each item cites the exact compiled equation number and line range in `main.tex`, gives the mathematical derivation of the discrepancy under the paper's standing assumptions ($\varepsilon > 0$, $k \in \mathbb{R}$), points to the compiling Lean 4 counterexample on the paper's actual objects in `Papers/arxiv_2508_17370/Errata.lean`, and points to the amended statement proved in `Papers/arxiv_2508_17370/`.

---

### 1. Small-$\varepsilon$ Leading Coefficients of $A(k^2, \varepsilon)$ and $B(k^2, \varepsilon)$

- **Source location**: Section 3, Eq. (16) (lines 244–250 of `main.tex`, `arXiv:2508.17370v2`, staged 2025-10-21):
  $$A = \varepsilon + \mathcal{O}(\varepsilon^2), \quad B = \varepsilon^2 + \mathcal{O}(\varepsilon^3), \qquad \varepsilon \to 0.$$
- **Note**: Using the definitions of $A(k^2, \varepsilon)$ and $B(k^2, \varepsilon)$ in Eq. (10) (lines 152–159) together with Vieta's identities $\lambda_1 + \lambda_2 = -\varepsilon^{-1} - \lambda_3$ and $\lambda_1 \lambda_2 = 3 k^2 + (\varepsilon^{-1} + \lambda_3)\lambda_3$, the common denominator simplifies to $\varepsilon^2 (3 \lambda_3^2 + 5 k^2) > 0$, giving
  $$A(k^2, \varepsilon) = \frac{4 \lambda_3}{3 \lambda_3^2 + 5 k^2} < 0, \qquad B(k^2, \varepsilon) = \frac{-4}{3 \lambda_3^2 + 5 k^2} < 0.$$
  Substituting $\lambda_3 = -\varepsilon^{-1} + \frac{4}{3} k^2 \varepsilon + \mathcal{O}(\varepsilon^3)$ yields leading prefactors $-\frac{4}{3}$ rather than $+1$:
  $$A(k^2, \varepsilon) = -\frac{4}{3}\varepsilon + \mathcal{O}(\varepsilon^3), \qquad B(k^2, \varepsilon) = -\frac{4}{3}\varepsilon^2 + \mathcal{O}(\varepsilon^4).$$
  Note that the immediately following Chapman–Enskog stress expansion in Eq. (17) (line 253: $\hat{\sigma} = -\frac{4}{3} \varepsilon \mathrm{i} k \hat{u} + \frac{4}{3} \varepsilon^2 k^2 \hat{p} + \mathcal{O}(\varepsilon^3)$) already substitutes these $-\frac{4}{3}$ factors into $\hat{\sigma} = \mathrm{i} k A \hat{u} - k^2 B \hat{p}$.
- **Lean counterexample**: `Papers.arxiv_2508_17370.erratum_slowClosureA_expansion_false`, `Papers.arxiv_2508_17370.erratum_slowClosureB_expansion_false`, and `Papers.arxiv_2508_17370.erratum_slowClosureA_witness_k_one` (`Papers/arxiv_2508_17370/Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2508_17370.slowClosureA_sub_neg_four_thirds_bound`, `Papers.arxiv_2508_17370.slowClosureA_isBigO`, `Papers.arxiv_2508_17370.slowClosureB_sub_neg_four_thirds_bound`, `Papers.arxiv_2508_17370.slowClosureB_isBigO` (`Papers/arxiv_2508_17370/Asymptotics.lean`), and `Papers.arxiv_2508_17370.repaired_slowClosureA_asymptotic`, `Papers.arxiv_2508_17370.repaired_slowClosureB_asymptotic` (`Papers/arxiv_2508_17370/Errata.lean`).

---

### 2. Wave-Number Factor $k^2$ in the $(2, 2)$ Entry of the Navier–Stokes Matrix

- **Source location**: Section 3, Eq. (19) (lines 267–276 of `main.tex`, `arXiv:2508.17370v2`, staged 2025-10-21):
  $$\frac{\partial}{\partial t}\begin{pmatrix} \hat{p}_s \\ \hat{u}_s \end{pmatrix} = \begin{pmatrix} 0 & -\frac{5}{3}\mathrm{i} k \\ -\mathrm{i} k & -\frac{4}{3}\varepsilon \end{pmatrix}\begin{pmatrix} \hat{p}_s \\ \hat{u}_s \end{pmatrix} + \mathcal{O}(\varepsilon^2).$$
- **Note**: In the exact slow hydrodynamic generator Eq. (13) (lines 223–232), the $(2, 2)$ entry is $k^2 A(k^2, \varepsilon)$. Since $A(k^2, \varepsilon) = -\frac{4}{3}\varepsilon + \mathcal{O}(\varepsilon^3)$, the order-$\varepsilon$ viscous damping term in frequency space (corresponding to $\frac{4}{3} \varepsilon \partial_{xx} u$ in physical space) is $-\frac{4}{3} \varepsilon k^2$, not $-\frac{4}{3} \varepsilon$. Whenever $k^2 \neq 1$, the difference between `slowHydroMatrix ε k` and the printed matrix has $(2, 2)$ entry $-\frac{4}{3} \varepsilon (k^2 - 1) + \mathcal{O}(\varepsilon^3)$, which is $\Theta(\varepsilon)$ rather than $\mathcal{O}(\varepsilon^2)$.
- **Lean counterexample**: `Papers.arxiv_2508_17370.erratum_printedNavierStokesMatrix_false`, `Papers.arxiv_2508_17370.erratum_printedNavierStokesMatrix_k_two_false`, and `Papers.arxiv_2508_17370.erratum_printedNavierStokes_det_exp_false` (`Papers/arxiv_2508_17370/Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2508_17370.navierStokesMatrix` (`Papers/arxiv_2508_17370/Defs.lean`), `Papers.arxiv_2508_17370.slowHydroMatrix_sub_navierStokesMatrix_isBigO`, `Papers.arxiv_2508_17370.slowHydro_navierStokes_trajectory_isBigO` (`Papers/arxiv_2508_17370/Asymptotics.lean`), and `Papers.arxiv_2508_17370.repaired_navierStokes_approximation` (`Papers/arxiv_2508_17370/Errata.lean`).

---

### 3. Capillarity Coefficient in the Viscosity-Capillarity Balance Law Eq. (24)

- **Source location**: Section 3, Remark 3.1, Eq. (24) (lines 318–322 of `main.tex`, `arXiv:2508.17370v2`, staged 2025-10-21):
  $$\frac{1}{2}\frac{\partial}{\partial t}\int_{-\infty}^{\infty} \left(\frac{3}{5}\lvert p\rvert^2 + \lvert u\rvert^2\right) dx + \frac{\partial}{\partial t}\int_{-\infty}^{\infty} -\frac{5}{3} k^2 B(k^2) \lvert\hat{p}\rvert^2\, dk = \int_{-\infty}^{\infty} k^2 A(k^2) \lvert\hat{u}\rvert^2\, dk.$$
- **Note**: By Plancherel's theorem and the slow hydrodynamic ODE Eq. (13) ($\partial_t \hat{p} = -\frac{5}{3}\mathrm{i} k \hat{u}$, $\partial_t \hat{u} = -\mathrm{i} k (1 - k^2 B)\hat{p} + k^2 A \hat{u}$), multiplying the $\hat{p}$-equation by $\frac{3}{5}(1 - k^2 B)\overline{\hat{p}}$ and the $\hat{u}$-equation by $\overline{\hat{u}}$ and taking real parts gives
  $$\frac{\partial}{\partial t}\left[\frac{1}{2}\left(\frac{3}{5}\lvert\hat{p}\rvert^2 + \lvert\hat{u}\rvert^2\right) - \frac{3}{10} k^2 B(k^2, \varepsilon)\lvert\hat{p}\rvert^2\right] = k^2 A(k^2, \varepsilon)\lvert\hat{u}\rvert^2,$$
  because the cross terms $\frac{3}{5}(1 - k^2 B)\,\mathrm{Re}(-\frac{5}{3}\mathrm{i} k \hat{u}\overline{\hat{p}}) = -(1 - k^2 B)\,\mathrm{Re}(\mathrm{i} k \hat{u}\overline{\hat{p}})$ and $\mathrm{Re}(-\mathrm{i} k (1 - k^2 B)\hat{p}\overline{\hat{u}}) = (1 - k^2 B)\,\mathrm{Re}(\mathrm{i} k \hat{u}\overline{\hat{p}})$ cancel only when $\lvert\hat{p}\rvert^2$ carries the weight $\frac{1}{2}\cdot\frac{3}{5}(1 - k^2 B) = \frac{3}{10} - \frac{3}{10} k^2 B$. Thus the capillarity integrand prefactor is $-\frac{3}{10} k^2 B(k^2, \varepsilon)$ rather than $-\frac{5}{3} k^2 B(k^2, \varepsilon)$ (differing by $-\frac{5}{3} - \left(-\frac{3}{10}\right) = -\frac{41}{30}$).
- **Lean counterexample**: `Papers.arxiv_2508_17370.erratum_viscCap_printed_coeff_false` (`Papers/arxiv_2508_17370/Errata.lean`), evaluated on a smooth, real-valued, band-limited physical-space solution of `IsGradPDESolution 1` lying in `slowManifold 1 k` for every $k \neq 0$.
- **Formalized statement**: `Papers.arxiv_2508_17370.viscCap_hasDerivAt`, `Papers.arxiv_2508_17370.viscCap_antitone` (`Papers/arxiv_2508_17370/ViscosityCapillarity.lean`), and `Papers.arxiv_2508_17370.repaired_viscCap_hasDerivAt` (`Papers/arxiv_2508_17370/Errata.lean`).

---

### Minor Typographical Note (Silent Normalization)

- **Line 290 (Eq. (21))**: writes $\lambda_3 \hat{\rho}_f = -\frac{5}{3}\mathrm{i} k \hat{u}_f$ using $\hat{\rho}_f$ in place of the pressure variable $\hat{p}_f$ of Eqs. (20)–(22) (and Eq. (23) on line 310 immediately substitutes $\hat{p}_f$). Formalized directly on the pressure component `v 0` in `Papers.arxiv_2508_17370.fast_manifold_p_u_relation`.

## Source & Attribution

- **Title**: *A Note on Non-Hydrodynamic Solutions of Kinetic Systems*
- **Authors**: Florian Kogelbauer and Ilya Karlin (Department of Mechanical and Process Engineering, ETH Zürich)
- **Copyright**: Copyright © 2025 Florian Kogelbauer and Ilya Karlin, retained under the source license below.
- **Source**: https://arxiv.org/abs/2508.17370v2 (`arXiv:2508.17370v2`, staged e-print dated 2025-10-21; `math.AP`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code: https://creativecommons.org/licenses/by/4.0/legalcode .
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2508_17370/` (`Papers/arxiv_2508_17370.lean` and `Papers/arxiv_2508_17370/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the preprint `arXiv:2508.17370v2`. Mathematical definitions, equations, asymptotic statements, and proofs have been translated into machine-checked Lean 4 declarations inside `namespace Papers.arxiv_2508_17370`, with minor typographical/coefficient statement discrepancies documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or ETH Zürich is implied.

## Mathematical Scope & Verification Status

Every compiled mathematical definition, equation, asymptotic relation, spectral property, physical-space PDE synthesis, fast-manifold divergence theorem, and remark formula in `main.tex` is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` or open-conjecture assumptions:

- **Physical-space PDEs and Fourier bridge (`Defs.lean`, `FourierTransform.lean`, `FourierPDE.lean`)**: The 1D three-component linear Grad PDE (Eq. (1)) and 1D acoustic Euler analogue on $\mathbb{R} \times \mathbb{R}$ via classical Fréchet/Gateaux derivatives (`HasDerivAt`); forward unitary 1D Bochner–Fourier transform ($\widehat{f}(k) = (2\pi)^{-1/2} \int_{\mathbb{R}} e^{-\mathrm{i} x k} f(x)\, dx$, Eq. (2)) reducing smooth $L^1$ PDE solutions to the wave-number ODE Eq. (3); and inverse Bochner–Fourier synthesis turning compactly supported Hermitian $L^2$ spectral profiles into smooth ($C^\infty$), band-limited, real-valued Sobolev ($H^s(\mathbb{R})$ for all $s \in \mathbb{R}$) classical solutions satisfying Plancherel energy identities.
- **Spectral theory, Cardano diffusion root, and eigenvectors (`Defs.lean`, `Spectral.lean`)**: Characteristic polynomial $P_k(\lambda)$ (Eq. (5)), non-normality $L_k L_k^* \neq L_k^* L_k$ for $k \neq 0$, depressed cubic reduction and closed-form Cardano diffusion eigenvalue $\lambda_3(k)$ (Eq. (14)) via the odd real cube root `Real.signedCbrt`, conjugate acoustic modes $\{\lambda_{\mathrm{ac}}, \lambda_{\mathrm{ac}}^*\}$, Vieta symmetric-function identities, strict spectral gap
  $$-\frac{1}{\varepsilon} < \lambda_3(k) < -\frac{5}{9\varepsilon} < -\frac{2}{9\varepsilon} < \mathrm{Re}\,\lambda_{\mathrm{ac}}(k) < 0 \qquad (\varepsilon > 0,\ k \neq 0),$$
  high-wavenumber accumulation limits $\lambda_3(k) \to -\frac{5}{9\varepsilon}$ and $\mathrm{Re}\,\lambda_{\mathrm{ac}}(k) \to -\frac{2}{9\varepsilon}$ as $\lvert k\rvert \to \infty$ (Figure 1), explicit eigenvector matrix $Q$ (Eq. (6)), Vandermonde determinant, invertibility, mutual non-orthogonality of eigenvectors, and conjugation symmetries.
- **Slow and fast invariant manifolds and constitutive closures (`Manifolds.lean`)**: Two-dimensional slow spectral manifold $\mathcal{M}_{\mathrm{slow}}$ (Eq. (8)) and one-dimensional fast spectral manifold $\mathcal{M}_{\mathrm{fast}}$ (Eq. (11)), direct-sum decomposition $\mathbb{C}^3 = \mathcal{M}_{\mathrm{slow}} \oplus \mathcal{M}_{\mathrm{fast}}$, uniqueness of $\mathcal{M}_{\mathrm{slow}}$ as the invariant plane of minimal decay rate, slow closure functions $A(k^2, \varepsilon)$ and $B(k^2, \varepsilon)$ (Eq. (10)), equivalence of membership in $\mathcal{M}_{\mathrm{slow}}$ with Eq. (9), reduced $2 \times 2$ slow hydrodynamic system Eq. (13), fast constitutive closure Eq. (12), pressure-velocity relation Eq. (21), and equivalence of fast-manifold trajectories with both reduced $2 \times 2$ fast systems Eq. (20) and Eq. (22).
- **Small-Knudsen asymptotics and slow-manifold attraction (`Asymptotics.lean`)**: Exact small-$\varepsilon$ expansions $\lambda_3 = -\varepsilon^{-1} + \frac{4}{3} k^2 \varepsilon + \mathcal{O}(\varepsilon^3)$, $A = -\frac{4}{3}\varepsilon + \mathcal{O}(\varepsilon^3)$, $B = -\frac{4}{3}\varepsilon^2 + \mathcal{O}(\varepsilon^4)$, the $\mathcal{O}(\varepsilon^3)$ Chapman–Enskog stress expansion, Duhamel matrix-exponential perturbation bounds giving $\mathcal{O}(\varepsilon)$ convergence to the Euler flow and $\mathcal{O}(\varepsilon^2)$ convergence to the Navier–Stokes flow on $\mathcal{M}_{\mathrm{slow}}$, and exponential decay of the fast component relative to any nonzero slow component as $t \to +\infty$.
- **Fast-manifold divergence in decay rates and viscosity-capillarity balance (`Divergence.lean`, `ViscosityCapillarity.lean`, `Errata.lean`)**: The rewriting identity Eq. (23) and quantitative dichotomy proving no $2 \times 2$ closure matrix reproducing the fast-manifold dynamics can keep its entries $\mathcal{O}(1)$ as $\varepsilon \to 0^+$; divergence of fast frequency trajectories ($\to 0$ for $t > 0$, $\to +\infty$ in norm for $t < 0$ and for $\partial_t\rvert_{t=0}$) and non-convergence to Euler and Navier–Stokes trajectories; genuine smooth, real-valued, band-limited physical-space fast solutions of Eq. (1) with $\varepsilon$-independent nonzero initial velocity whose $L^2(\mathbb{R})$ energy decays to $0$ as $\varepsilon \to 0^+$ for every $t > 0$ (hence failing to converge in $L^2(\mathbb{R})$ to the energy-conserving Euler solution) while $\lVert\partial_t u(0, \cdot)\rVert_{L^2(\mathbb{R})} \to +\infty$; Slemrod's nonlocal viscosity-capillarity energy-dissipation balance (Eq. (24), Remark 3.1); and compiling counterexamples and amended statements for three typographical/coefficient discrepancies documented in `## Formalization Notes`.

## Module Mapping

All declarations live in `namespace Papers.arxiv_2508_17370`:

| Paper Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Eqs. (1), (3), (4), (5), (14) | `Papers/arxiv_2508_17370/Defs.lean` | `IsGradPDESolution`, `IsEulerPDESolution`, `gradMatrix`, `gradMatrix_non_normal`, `eulerMatrix`, `navierStokesMatrix`, `gradCharPoly`, `charpoly_gradMatrix`, `lambdaDiff`, `lambdaAc`, `lambdaAcConj` |
| §2 Fourier transform Eq. (2), forward Eq. (1) $\to$ Eq. (3) | `Papers/arxiv_2508_17370/FourierTransform.lean` | `bochnerFourier_hasDerivAt`, `hasDerivAt_bochnerFourierInv`, `integral_bochnerFourierInv_re_sq_eq`, `isGradFreqODESolution_of_isGradPDESolution` |
| §2 Inverse Fourier PDE synthesis & Euler energy conservation | `Papers/arxiv_2508_17370/FourierPDE.lean` | `gradSynthReal`, `isGradPDESolution_gradSynthReal`, `eulerSynthReal`, `isEulerPDESolution_eulerSynthReal`, `integral_eulerSynthReal_energy_conserved` |
| §2 Eqs. (5), (6), Figure 1 | `Papers/arxiv_2508_17370/Spectral.lean` | `eval_gradCharPoly_lambdaDiff`, `gradCharPoly_map_splits`, `neg_inv_lt_lambdaDiff`, `lambdaDiff_lt_neg_five_ninths`, `lambdaDiff_lt_lambdaAc_re`, `tendsto_lambdaDiff_atTop_abs`, `tendsto_lambdaAc_re_atTop_abs`, `eigMatrix`, `gradMatrix_mul_eigMatrix`, `linearIndependent_eigVec`, `eigVec_not_pairwise_orthogonal` |
| §2–§3 Eqs. (8)–(12), (13), (20)–(22) | `Papers/arxiv_2508_17370/Manifolds.lean` | `slowManifold`, `fastManifold`, `isCompl_slowManifold_fastManifold`, `slowManifold_unique_invariant_min_decay`, `slowClosureA`, `slowClosureB`, `mem_slowManifold_iff_closure`, `slowHydroMatrix`, `isSlowHydroODESolution_iff_gradFreq`, `mem_fastManifold_iff_closure`, `fast_manifold_p_u_relation`, `isGradFreqODESolution_mem_fastManifold_iff_reduced` |
| §3 Small-$\varepsilon$ Chapman–Enskog limits & slow attraction (Eqs. (15)–(19), lines 240–278) | `Papers/arxiv_2508_17370/Asymptotics.lean` | `lambdaDiff_add_inv_isBigO`, `lambdaDiff_order_one_bound`, `slowClosureA_isBigO`, `slowClosureB_isBigO`, `slowClosure_stress_chapmanEnskog_isBigO`, `slowHydro_euler_trajectory_isBigO`, `slowHydro_navierStokes_trajectory_isBigO`, `tendsto_fastProj_gradFreq_atTop`, `tendsto_norm_fastProj_div_slowProj_atTop` |
| §3 Fast-manifold divergence Eq. (23) & physical-space blowup | `Papers/arxiv_2508_17370/Divergence.lean` | `fast_expand_identity`, `fast_rewriting_dichotomy`, `fast_rewriting_not_both_bounded`, `fast_closure_matrix_unbounded`, `tendsto_fastFreqTrajectory_zero_of_pos`, `fastFreqTrajectory_not_tendsto_euler`, `fastFreqTrajectory_not_tendsto_navierStokes`, `isGradPDESolution_fastPDESol`, `fastPDESol_not_tendsto_euler_L2`, `exists_physical_fastPDESol_divergence` |
| §3 Remark 3.1 Viscosity-capillarity energy-dissipation balance Eq. (24) | `Papers/arxiv_2508_17370/ViscosityCapillarity.lean` | `viscCapEnergy`, `viscCapDissipation`, `viscCap_hasDerivAt`, `viscCap_antitone` |
| Statement discrepancy counterexamples & amended forms (`## Formalization Notes`) | `Papers/arxiv_2508_17370/Errata.lean` | `erratum_slowClosureA_expansion_false`, `erratum_slowClosureB_expansion_false`, `erratum_printedNavierStokesMatrix_false`, `erratum_printedNavierStokes_det_exp_false`, `erratum_viscCap_printed_coeff_false` |
| Paper umbrella re-export | `Papers/arxiv_2508_17370.lean` | Re-exports all nine submodules |
