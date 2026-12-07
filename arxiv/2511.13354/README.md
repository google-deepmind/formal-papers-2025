# Half-plane Green's function for anti-plane elastic 1D hexagonal QCs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva**, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354v1`).

## Source & Attribution

- **Title**: *Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs*
- **Author(s)**: Tsviatko V. Rangelov, George D. Manolis, Petia S. Dineva
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.13354 (`arXiv:2511.13354v1`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2511_13354/`, the umbrella `Papers/arxiv_2511_13354.lean`, and this `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint (`RMD_QCs.tex`). No endorsement by or affiliation with the original authors or their institutions (Bulgarian Academy of Sciences; Aristotle University of Thessaloniki) is implied.

## Scope

- **Source coverage**: Formalizes every mathematical definition, constitutive law, spectral reduction, fundamental solution derivation (including non-uniqueness under homogeneous perturbations), image-method half-plane Green's function, uncoupled `R₃ = 0` limit and `R₃ → 0⁺` convergence, and full-plane/half-plane SH free-field wave solution in Sections 2, 3.1, 3.2, and 4 of `RMD_QCs.tex`. (Sections 1 and 5 contain narrative introduction and conclusions prose with no formal theorems.)
- **Canonical carriers**: Spatial domains use `EuclideanSpace ℝ (Fin 2)` (with coordinates `(x₀, x₁)` matching the paper's `(x₁, x₂)`), matrices use `Matrix (Fin 2) (Fin 2) ℝ` / `ℂ`, differential operators use `Elasticity.planarPartial` / `Elasticity.planarScalarLaplacian`, distributional PDEs use Schwartz test functions `𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` and `TemperedDistribution` (`𝓢'`), and cylinder/Kelvin wavefunctions use `Complex.hankelH1Int` and the slit-plane analytic continuation `Complex.besselKSlit` (continuing `Complex.besselK` onto the negative imaginary axis `-i k r`).
- **Statement discrepancies**: Four minor repairable statement discrepancies in `RMD_QCs.tex` (`arXiv:2511.13354v1`) have machine-checked counterexamples on genuine parameters satisfying the paper's assumptions together with proved repaired theorems in `Papers/arxiv_2511_13354/Errata.lean` (detailed under `## Formalization Notes` below).

## Module & Section Map

| Source section / labels | Lean module | Summary of contents |
| :--- | :--- | :--- |
| Section 2 (`\label{sec2}`, `\eqref{eq1}`–`\eqref{eq3}`, `\eqref{eq4}`, `\eqref{eq7}`) | [Constitutive.lean](Papers/arxiv_2511_13354/Constitutive.lean) (`Constitutive/{Core,EquationsOfMotion}.lean`) | `2 × 2` constitutive & frequency matrices (`qcConstitutiveMatrix`, `qcFrequencyMatrix`), `IsPosDefQC` / `IsWellPosedQC`, positive definiteness & invertibility, anti-plane phonon/phason strains, stresses, boundary tractions, coupled Helmholtz operators, and time-domain equilibrium equivalence. |
| Section 3.1 (`\eqref{eq71}`–`\eqref{eq73}`, `\eqref{eq72}`, `\eqref{eq8}`–`\eqref{eq9}`, Remark `\ref{rem1}`) | [SpectralDecoupling.lean](Papers/arxiv_2511_13354/SpectralDecoupling.lean) (`SpectralDecoupling/{Diagonalization,RotationAndLimits,DecouplingAndDispersion}.lean`) | Eigenvalues `a₁ ≥ a₂`, discriminant, Vieta identities, repaired eigenvectors `qcEigenvectorOne` / `qcEigenvectorTwo`, mixing angle `ψ ∈ (0, π/2)`, orthogonal rotation `Q(ψ)`, similarity diagonalizations (coupled and `R₃ = 0`), matrix operator decoupling equivalence, and fast/slow mode dispersion (`c₂ < c₁`, `k₁ < k₂`). |
| Section 3.1 (`\eqref{eq4}`–`\eqref{eq5}`, `\eqref{eq10}`, `\eqref{eq12}`–`\eqref{eq13-2}`) | [FundamentalSolution.lean](Papers/arxiv_2511_13354/FundamentalSolution.lean) | Scalar Helmholtz fundamental solution `qcScalarFundSol` (`H₀⁽¹⁾` and `K₀^{slit}` forms), decoupled `h` (`\eqref{eq12-1}`) and coupled `v* = Q h` (`\eqref{eq12}`), matrix & exchange symmetry, `C^∞` regularity, classical & full distributional PDE `[C Δ + Γ] v* = -δ(x - ξ) I₂`, repaired derivatives `\eqref{eq13-2}`, and fundamental strains, stresses, and tractions. |
| Section 3.2 (`\label{sec3-2}`, `\eqref{eq12-3}`, `\eqref{eq6-1}`, Remark `\ref{rem1}`, `\eqref{eq12-r}`, `\eqref{eq12-g}`) | [HalfPlaneGreen.lean](Papers/arxiv_2511_13354/HalfPlaneGreen.lean) (`HalfPlaneGreen/{ImageAndPDE,BoundaryAndLimits,Witnesses}.lean`) | Lower half-plane `ℝ²_-`, boundary `x₂ = 0` (`{x | x 1 = 0}`), reflection `qcImagePoint`, correction term `y`, Green's matrix `g* = v* + y`, homogeneous PDE `[C Δ + Γ] y = 0`, fundamental-solution superposition & non-uniqueness, distributional half-plane PDE on `ℝ²_-`, image derivative cancellation & vanishing boundary tractions, `R₃ = 0` specializations, and physical `R₃ → 0⁺` convergence to `qcIsoFundSol` / `qcIsoHalfPlaneGreen`. |
| Section 4 (`\label{sec4}`, `\eqref{eq14}`–`\eqref{eq18-2}`) | [FreeFieldWaves.lean](Papers/arxiv_2511_13354/FreeFieldWaves.lean) | Full-plane shear wave ansatz, dispersion matrices, similarity reduction & determinant factorization, fast (`S₁`) & slow (`S₂`) wave modes, complete mode classification, half-plane free-field solutions with traction-free `Ox₁` boundary, and mode-preserving reflection uniqueness. |
| Formalization notes (`\eqref{eq73}`, `\eqref{eq13-2}`, Remark `\ref{rem1}`, line 344 `$Ox_2$`) | [Errata.lean](Papers/arxiv_2511_13354/Errata.lean) | Compiling counterexamples on genuine well-posed and uncoupled quasicrystal parameters together with repaired theorems. |
| Umbrella re-export | [../arxiv-2511.13354.lean](Papers/arxiv_2511_13354/) | Re-exports all declarations in `Papers.arxiv_2511_13354.*`. |

## Formalization Notes

Four minor repairable statement discrepancies in `RMD_QCs.tex` (`arXiv:2511.13354v1`) are verified with machine-checked counterexamples under standard Lean axioms on genuine parameters satisfying the paper's assumptions, together with proved repaired theorems in [Errata.lean](Papers/arxiv_2511_13354/Errata.lean) (and all downstream sections proved cleanly on the repaired statements):

### 1. Eigenvector sign in `\eqref{eq73}` (`RMD_QCs.tex:142-148`, `arXiv:2511.13354v1`)

- **Printed statement**: Equation `\eqref{eq73}` prints the normalized eigenvectors of $C = \begin{pmatrix} c_{44} & R_3 \\ R_3 & K_2 \end{pmatrix}$ for eigenvalues $a_1 > a_2$ (`\eqref{eq71}`) as
  $$\mathbf{q}_1 = \frac{1}{\sqrt{(c_{44} - a_1)^2 + R_3^2}}(R_3,\, c_{44} - a_1), \qquad \mathbf{q}_2 = \frac{1}{\sqrt{(K_2 - a_2)^2 + R_3^2}}(K_2 - a_2,\, R_3),$$
  followed by $\mathbf{Q} = [\mathbf{q}_1 \mid \mathbf{q}_2] = \begin{pmatrix} \cos\psi & -\sin\psi \\ \sin\psi & \cos\psi \end{pmatrix}$ with $\psi = \arccos\!\bigl(R_3 / \sqrt{(c_{44}-a_1)^2+R_3^2}\bigr) \in (0, \pi/2)$.
- **Note**: For every well-posed coupled quasicrystal (`IsWellPosedQC c44 R3 K2`, in particular $R_3 > 0$), one has $a_1 > c_{44}$ and $K_2 > a_2$, so $c_{44} - a_1 < 0$ and $K_2 - a_2 > 0$. Consequently, the second coordinate of $\mathbf{q}_1$ and first coordinate of $\mathbf{q}_2$ carry the opposite sign required both by $C \mathbf{q}_i = a_i \mathbf{q}_i$ and by $\mathbf{q}_1 = (\cos\psi, \sin\psi)$, $\mathbf{q}_2 = (-\sin\psi, \cos\psi)$ for $\psi \in (0, \pi/2)$.
- **Formalized counterexamples (`Errata.lean`)**: `Papers.arxiv_2511_13354.printedEigenvectorOne_not_eigenvector` and `Papers.arxiv_2511_13354.printedEigenvectorTwo_not_eigenvector` prove that the printed vectors fail the eigenvalue equations for every `IsWellPosedQC c44 R3 K2`, with concrete instantiations `Papers.arxiv_2511_13354.printedEigenvectorOne_witness_not_eigenvector` and `Papers.arxiv_2511_13354.printedEigenvectorTwo_witness_not_eigenvector` at $(c_{44}, R_3, K_2) = (4, 1, 3)$.
- **Repaired statement**:
  $$\mathbf{q}_1 = \frac{1}{\sqrt{(a_1 - c_{44})^2 + R_3^2}}(R_3,\, a_1 - c_{44}), \qquad \mathbf{q}_2 = \frac{1}{\sqrt{(K_2 - a_2)^2 + R_3^2}}(a_2 - K_2,\, R_3),$$
  formalized in `Papers.arxiv_2511_13354.qcEigenvectorOne`, `Papers.arxiv_2511_13354.qcEigenvectorTwo`, and `Papers.arxiv_2511_13354.repaired_eigenvectors_eq`.

### 2. Sign in decoupled fundamental matrix derivatives `\eqref{eq13-2}` (`RMD_QCs.tex:236-243`, `arXiv:2511.13354v1`)

- **Printed statement**: Differentiating `\eqref{eq12-1}` using $K_0'(z) = -K_1(z)$ and $r = \sqrt{(x_1 - \xi_1)^2 + (x_2 - \xi_2)^2}$, `\eqref{eq13-2}` prints
  $$h^u_{31,j} = -i k_1 \frac{\cos\psi}{2\pi a_1}\frac{r_j}{r}K_1(-i k_1 r), \qquad h^u_{32,j} = -i k_1 \frac{\sin\psi}{2\pi a_1}\frac{r_j}{r}K_1(-i k_1 r),$$
  $$h^w_{31,j} = +i k_2 \frac{\sin\psi}{2\pi a_2}\frac{r_j}{r}K_1(-i k_2 r), \qquad h^w_{32,j} = -i k_2 \frac{\cos\psi}{2\pi a_2}\frac{r_j}{r}K_1(-i k_2 r).$$
- **Note**: With $r_j = x_j - \xi_j$ (matching line 186 and $\tilde{r}_2/\tilde{r} = -r_2/r$ on line 266), the chain rule yields
  $$\frac{\partial}{\partial x_j} K_0(-i k r) = K_0'(-i k r) \cdot (-i k)\frac{r_j}{r} = (-K_1(-i k r))\cdot (-i k)\frac{r_j}{r} = +i k \frac{r_j}{r} K_1(-i k r),$$
  so the two minus signs cancel and each entry of `\eqref{eq13-2}` carries the opposite sign to $\partial_{x_j} h$.
- **Formalized counterexamples (`Errata.lean`)**: `Papers.arxiv_2511_13354.printedDecoupledDerivEntry_eq_neg_planarPartial` proves that under `IsPosDefQC c44 R3 K2`, $0 < \rho$, $0 < \omega$, and $x \neq \xi$, every entry equals the negative of the actual partial derivative; `Papers.arxiv_2511_13354.printedDecoupledDeriv_witness_ne` verifies strict inequality on all four entries at $(c_{44}, R_3, K_2) = (4, 1, 3)$, $\rho = 1$, $\omega = 1$, $x = (1, 0)$, $\xi = 0$, $j = 0$.
- **Repaired statement**: Flipping the sign on all four entries of `\eqref{eq13-2}`, proved in `Papers.arxiv_2511_13354.planarPartial_qcDecoupledFundMat` and `Papers.arxiv_2511_13354.repaired_decoupled_deriv_eq`.

### 3. Uncoupled `R₃ = 0` limit in Remark `\ref{rem1}` (`RMD_QCs.tex:270-287`, `arXiv:2511.13354v1`)

- **Printed statement**: At $R_3 = 0$, Remark `\ref{rem1}` (line 272) states that the eigenvalues in `\eqref{eq71}` are $a_1 = c_{44}$, $a_2 = K_2$, $\psi = 0$, $\mathbf{Q} = \mathbf{I}_2$, and prints the wave numbers as $k_1 = \sqrt{\rho / c_{44}}$, $k_2 = \sqrt{\rho / K_2}$.
- **Note**:
  1. The printed wave numbers omit the angular frequency factor $\omega$ present in lines 186 and 320 ($k_1 = \sqrt{\rho / c_{44}}\,\omega$, $k_2 = \sqrt{\rho / K_2}\,\omega$); for $\omega \neq 1$, $\sqrt{\rho / c_{44}}$ fails to solve $[c_{44} \Delta + \rho \omega^2] p = 0$.
  2. Under `\eqref{eq71}`, $a_1 = \max(c_{44}, K_2)$ and $a_2 = \min(c_{44}, K_2)$, so when $c_{44} < K_2$ one obtains $a_1 = K_2 \neq c_{44}$, $a_2 = c_{44} \neq K_2$, and $\psi = \pi/2 \neq 0$ (while for $K_2 < c_{44}$ at $R_3 = 0$, the angle formula $\arccos(R_3/\sqrt{(c_{44}-a_1)^2+R_3^2})$ has $0/0$ indeterminacy with right-hand limit $\psi \to 0$ as $R_3 \to 0^+$). Directly setting $\psi = 0, \mathbf{Q} = \mathbf{I}_2$ diagonalizes $C(c_{44}, 0, K_2)$ to $\mathrm{diag}(c_{44}, K_2)$ for all $c_{44}, K_2$, and the $R_3 \to 0^+$ limit of the coupled fundamental solution and half-plane Green's function recovers `\eqref{eq12-r}` and `\eqref{eq12-g}` for all $c_{44}, K_2 > 0$.
- **Formalized counterexamples (`Errata.lean`)**: `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_ne` and `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_pde_ne_zero` witness the omitted-$\omega$ discrepancy at $(4, 0, 3)$, $\rho = 1$, $\omega = 2$; `Papers.arxiv_2511_13354.remarkOne_eigenvalue_angle_witness_ne` witnesses the $c_{44} < K_2$ ordering/angle mismatch at $(1, 0, 4)$.
- **Repaired statements**: `Papers.arxiv_2511_13354.repaired_remarkOne_waveNumber`, `Papers.arxiv_2511_13354.repaired_remarkOne_diagonalization`, the physical $R_3 \to 0^+$ limits `Papers.arxiv_2511_13354.tendsto_qcFundSol_zero_coupling` and `Papers.arxiv_2511_13354.tendsto_qcHalfPlaneGreen_zero_coupling`, and the uncoupled PDE/traction theorems for `Papers.arxiv_2511_13354.qcIsoFundSol` and `Papers.arxiv_2511_13354.qcIsoHalfPlaneGreen`.

### 4. Boundary axis label `$Ox_2$` in Section `\ref{sec4-2}` (`RMD_QCs.tex:344`, `arXiv:2511.13354v1`)

- **Printed statement**: Line 344 states that the half-plane free-field solutions `\eqref{eq18-1}`–`\eqref{eq18-2}` (combining $e^{i k (x_1 \cos\varphi + x_2 \sin\varphi)} + e^{i k (x_1 \cos\varphi - x_2 \sin\varphi)}$) have zero traction on $Ox_2$.
- **Note**: Reflecting $x_2 \mapsto -x_2$ cancels $\partial_{x_2}$ along the horizontal boundary $Ox_1$ ($x_2 = 0$, matching the half-plane $\mathbb{R}^2_- = \{x_2 < 0\}$ of Section `\ref{sec3-2}`), whereas along the vertical axis $Ox_2$ ($x_1 = 0$, normal $(1, 0)$) both phonon and phason tractions are nonzero.
- **Formalized counterexamples (`Errata.lean`)**: `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_ne_zero` and `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_ne_zero` prove nonvanishing phonon and phason tractions along $Ox_2$ at $0$ for every `IsWellPosedQC c44 R3 K2`, $0 < \rho$, $0 < \omega$, $A \neq 0$, $\varphi \in (0, \pi/2)$, with concrete witnesses `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_witness_ne_zero` and `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_witness_ne_zero` at $(4, 1, 3)$, $\rho = 1$, $\omega = 1$, $A = 1$, $\varphi = \pi/4$.
- **Repaired statement**: Replace $Ox_2$ by $Ox_1$ ($\{x \mid x_2 = 0\}$), formalized in `Papers.arxiv_2511_13354.repaired_freeField_traction_free_Ox1` and `FreeFieldWaves.lean`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2511_13354'
```
