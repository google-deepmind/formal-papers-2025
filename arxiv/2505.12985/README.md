# Stark Energy Shifts due to Quantum Gravity in RGUP Algebra (`arXiv:2505.12985v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaurav Bhandari and S. D. Pathak, *"Stark Energy Shifts due to Quantum Gravity in RGUP Algebra"* (`arXiv:2505.12985v1`, source file `GS_St.tex`), checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

This note records nine mathematical discrepancies and analytical subtleties observed while formalizing Gaurav Bhandari and S. D. Pathak, *"Stark Energy Shifts due to Quantum Gravity in RGUP Algebra"* (`arXiv:2505.12985v1`, `GS_St.tex`), together with the corresponding compiling counterexamples and amended statements in `Papers/arxiv_2505_12985/`.

### 1. Eq. (2.5) (`GS_St.tex:89-93`): Omitted Isotropy / Second-Moment Assumption in KMM Minimal Position Uncertainty

- **Compiled source statement**: From the $D$-dimensional KMM algebra (Eqs. (2.1)–(2.3)) and Robertson–Schrödinger uncertainty relation (Eq. (2.4)), Eq. (2.5) states unconditionally that $(\Delta x^i)_{\mathrm{minimal}} = \hbar \sqrt{D \alpha_1 + \alpha_2}$.
- **Note**: For $D \ge 2$ and $\alpha_1 > 0$, the commutator `[x^i, p^i]` contains $\alpha_1 \sum_{k=1}^D (p^k)^2 + \alpha_2 (p^i)^2$. Without an isotropy or directional second-moment assumption such as $\mathrm{Var}_\psi(p^i) \le \langle \psi, (p^k)^2 \psi \rangle$ for all $k$ (e.g., isotropic zero-mean momentum variances), states can allocate smaller variance to $p^k$ ($k \neq i$) than to $p^i$, allowing $\sigma_\psi(x^i)$ to fall strictly below $\hbar \sqrt{D \alpha_1 + \alpha_2}$ while still satisfying the diagonal $D$-dimensional KMM commutators `[x^k, p^k]\psi` (Eq. (2.1), $i = j$) for every $k$ and `[p^k, p^m] = 0` (Eq. (2.3)) used in the Robertson–Schrödinger uncertainty derivation.
- **Lean counterexample**: `Papers.arxiv_2505_12985.exists_kmm_strict_reduction_of_nonisotropic` (for all $D \ge 2, \hbar > 0, \alpha_1 > 0, \alpha_2 \ge 0$) and `exists_kmm_strict_reduction_dim_two` (at $D = 2, \hbar = 1, \alpha_1 = 1, \alpha_2 = 0$, giving $\sigma_\psi(X_0) = 9/8 < \sqrt{2}$ on `EuclideanSpace ℂ (Fin 2)` in `Papers/arxiv_2505_12985/RGUPAlgebra.lean`).
- **Formalized statement**: `kmm_minimal_length`, `kmm_minimal_length_of_zero_mean_isotropic`, `kmm_minimal_length_tight`, and `exists_kmm_minimal_length_tight` in `RGUPAlgebra.lean`.

### 2. Eq. (2.8) (`GS_St.tex:105`): Swapped Deformation Coefficients at $\alpha_2 = 2\alpha_1$

- **Compiled source statement**: In the Stetsko–Tkachuk specialization $\alpha_2 = 2\alpha_1$, Eq. (2.8) prints $[x^i, p^j] = i\hbar[(1 + 2\alpha_1 p^2)\delta^{ij} + \alpha_1 p^i p^j]$.
- **Note**: Direct evaluation of Eq. (2.1) at $\alpha_2 = 2\alpha_1$ and explicit computation of $[x_0^i, p_0^j (1 + \alpha_1 p_0^2)]$ give the swapped coefficients $i\hbar[(1 + \alpha_1 p^2)\delta^{ij} + 2\alpha_1 p^i p^j]$ (plus an $\mathcal{O}(\alpha_1^2)$ correction when written in terms of deformed momenta $p^i$).
- **Lean 4 counterexample and formalization**: `not_eq_stPosOp_stMomOp_comm_paper_105` (diagonal $i = j$, $D \ge 2$), `not_eq_stPosOp_stMomOp_comm_paper_105_of_ne` (off-diagonal $i \neq j$), and `nonvacuity_stPosOp_stMomOp_comm_paper_105` in `WeylAlgebra ℂ (Fin D)` (`RGUPAlgebra.lean`), disproving both exact and $\mathcal{O}(\alpha_1)$ forms of Eq. (2.8).
- **Formalized statement**: `stPosOp_stMomOp_two_mul_comm` and `stPosOp_stMomOp_two_mul_comm_stMomOp` in `RGUPAlgebra.lean`.

### 3. Eq. (2.13) (`GS_St.tex:136`): Sign discrepancy in the Relativistic Position–Position Commutator

- **Compiled source statement**: From Eqs. (2.11)–(2.12), Eq. (2.13) prints $[x^\mu, x^\nu] = i\hbar \gamma^2 \frac{-2\alpha + \alpha'}{1 + (\epsilon - \alpha)\gamma^2 p^\rho p_\rho}(x^\mu p^\nu - x^\nu p^\mu)$.
- **Note**: Evaluating $[x_0^\mu - \alpha\gamma^2 p_0^2 x_0^\mu + \alpha'\gamma^2 p_0^\mu(p_0\cdot x_0) + \xi\hbar\gamma^2 p_0^\mu, x^\nu]$ yields $+2\alpha + \alpha'$ (rather than $-2\alpha + \alpha'$) at order $\gamma^2$, along with explicit $\mathcal{O}(\gamma^4)$ higher-order terms in the Weyl algebra.
- **Lean 4 counterexample and formalization**: `not_eq_rgupFourPosOp_comm_paper_136` and `nonvacuity_rgupFourPosOp_comm_paper_136` in `WeylAlgebra ℂ (Fin 4)` (`Papers/arxiv_2505_12985/MinkowskiRGUP.lean`), disproving both the cleared-denominator and bare forms whenever $\hbar, \gamma, \alpha \neq 0$ and $\mu \neq \nu$.
- **Formalized statement**: `rgupFourPosOp_comm_std` and `rgupFourPosOp_comm_repaired` in `MinkowskiRGUP.lean`.

### 4. Eq. (3.1) (`GS_St.tex:187`) and Downstream Equations: Omitted $m^2$ in the $p^4$ Kinetic Correction

- **Compiled source statement**: Eq. (3.1) writes the relativistic hydrogen kinetic energy as $\mathcal{H} = \frac{p^2}{2m} - \frac{p^4}{8mc^2} + U$, and propagates $8mc^2$ into Eqs. (3.7)–(3.9), (3.11), (3.15)–(3.16), (3.26), (3.28), (3.30), and (3.31).
- **Note**: Expanding $\sqrt{p^2 c^2 + m^2 c^4} - mc^2 = \frac{p^2}{2m} - \frac{p^4}{8m^3c^2} + \mathcal{O}(p^6/(m^5 c^4))$ requires $8m^3c^2$ in the denominator of the $p^4$ term (the printed expression agrees only when $m = 1$). Note also that Eqs. (3.11), (3.26), (3.28), (3.30), and (3.31) mix symbols $m$ and $m_e$.
- **Lean 4 counterexample and formalization**: `paperKineticEnergy_sub_trueRelativistic`, `paperKineticEnergy_ne_trueRelativistic`, and `paperKineticEnergy_ne_trueRelativistic_witness` in `Papers/arxiv_2505_12985/ElectrostaticRGUP.lean` (plus `groundLinearShift_sub_correctedGroundLinearShift` in `GroundStateStark.lean`).
- **Formalized statement**: `trueRelativisticKineticEnergy`, `trueRelativisticKineticEnergy_dispersion_match`, and `correctedVrgup` in `ElectrostaticRGUP.lean`.

### 5. Eqs. (3.7) and (3.8) (`GS_St.tex:220, 224`) and Downstream Equations: Incorrect $(1 - 2\beta(mc)^2)$ vs. $(1 - 4\beta(mc)^2)$ Coefficient on $p^4$

- **Compiled source statement**: After substituting $p^\mu = (1 - \beta(mc)^2)p_0^\mu$ (Eq. (3.4)), Eqs. (3.7)–(3.8) apply a single overall factor $(1 - 2\beta(mc)^2)$ to $\frac{p^2}{2m} - \frac{p^4}{8mc^2}$, giving $V_{\mathrm{RGUP}} = -2\beta(mc)^2\left(\frac{p^2}{2m} - \frac{p^4}{8mc^2}\right) - eEz(1 - \beta(mc)^2)$, and propagate this into Eqs. (3.9), (3.11), (3.15)–(3.16), (3.26), (3.28), (3.30), and (3.31).
- **Note**: While $p^2 = (1 - \beta(mc)^2)^2 p_0^2 = (1 - 2\beta(mc)^2)p_0^2 + \mathcal{O}(\beta^2)$, the quartic term satisfies $p^4 = (1 - \beta(mc)^2)^4 p_0^4 = (1 - 4\beta(mc)^2)p_0^4 + \mathcal{O}(\beta^2)$. Consequently, `paperStarkPerturbation` and `paperHamiltonianShift` differ from the exact first-order expansion of the deformed Hamiltonian at linear order $\mathcal{O}(\beta)$, even holding the paper's $8mc^2$ denominator fixed.
- **Lean 4 counterexample and formalization**: `paperStarkPerturbation_sub_correctedLinearVrgup`, `paperStarkPerturbation_ne_correctedLinearVrgup`, `not_isLittleO_exactDeformedPaper_sub_paperStarkPerturbation`, `paperHamiltonianShift_ne_exactDeformedPaper`, `paperStarkPerturbation_ne_correctedVrgup`, and `starkPerturbation_erratum_witness` in `ElectrostaticRGUP.lean`.
- **Formalized statement**: `correctedLinearVrgup`, `correctedVrgup`, `isBigO_exactDeformedPaper_sub_correctedLinearVrgup`, `isBigO_exactDeformedTrue_sub_correctedVrgup` (`ElectrostaticRGUP.lean`), `correctedLinearVrgup_groundExpect`, `correctedGroundLinearShift` (`GroundStateStark.lean`), and `trueCorrected_eq_correctedVrgup` (`DegenerateStark.lean`).

### 6. Eqs. (3.14)–(3.16) (`GS_St.tex:256-266`): Distributional Biharmonic Singularity at the Origin in $V'_{\mathrm{RGUP}} |1,0,0\rangle$

- **Compiled source statement**: Eqs. (3.14)–(3.15) apply completeness to write $\sum_{n \neq 1, l, m} |\langle n,l,m | V'_{\mathrm{RGUP}} | 1,0,0 \rangle|^2 = \langle 1,0,0 | (V'_{\mathrm{RGUP}})^2 | 1,0,0 \rangle$ and drop $\mathcal{O}(\beta^2)$ terms in Eq. (3.16) to obtain Eq. (3.19).
- **Note**: Because $\psi_{100}(x) \propto e^{-\|x\|/a_0}$ has a Coulomb cusp at $x = 0$, $\Delta \psi_{100}(x) = (a_0^{-2} - 2/(a_0\|x\|))\psi_{100}(x) \in L^2(\mathbb{R}^3)$, so its distributional Laplacian carries a nonzero Dirac mass $(8\pi/a_0)\psi_{100}(0)\delta_0$ and $\Delta \psi_{100} \notin \mathrm{dom}(\Delta_{L^2})$. Consequently, $p^4 |1,0,0\rangle \notin L^2(\mathbb{R}^3)$ (and $V'_{\mathrm{RGUP}} |1,0,0\rangle \notin L^2(\mathbb{R}^3)$ for $\beta \neq 0$), so the untruncated $\mathcal{O}(\beta^2)$ completeness norm $\|(V'_{\mathrm{RGUP}})|1,0,0\rangle\|_{L^2}^2$ diverges; only the $\mathcal{O}(\beta)$ dipole truncation (which vanishes at $x = 0$ and eliminates the $\delta_0$ singularity) is well-posed in $L^2(\mathbb{R}^3)$.
- **Lean 4 proof and exact $H^2$ formalization**: `integral_laplacian_mul_laplacian_psi100Real`, `not_mem_domain_weakLaplacianLp_laplacianPsi100Lp`, and `integral_psi100_mul_laplacian_laplacian_psi100Real` in `GroundStateBiharmonic.lean`; exact weak $H^2$ form `vPrimeMatrixElement`, dipole vector `vPrimeDipoleLp`, `unsold_bessel_dipole_le`, and `unsold_bessel_vPrimeMatrixElement_odd_le` (with $2p_0$ witness `unsold_bessel_vPrimeMatrixElement_odd_le_witness_psi210`) in `GroundStateStark.lean`.

### 7. Eq. (3.24) (`GS_St.tex:298`): Omitted Factor of $1/2$ in the Upper Bound on $\beta$

- **Compiled source statement**: Inverting Eq. (3.22), $\alpha_p < (1 - 2\beta(mc)^2)\frac{16 a_0^3}{3}$, Eq. (3.24) prints $\beta < \frac{1}{(mc)^2}\left(1 - \frac{3\alpha_p}{16 a_0^3}\right)$.
- **Note**: Solving $(1 - 2\beta(mc)^2)\frac{16 a_0^3}{3} > \alpha_p$ for $\beta$ gives $\beta < \frac{1}{2(mc)^2}\left(1 - \frac{3\alpha_p}{16 a_0^3}\right)$, half of Eq. (3.24). With the paper's numerical inputs (`GS_St.tex:300`), the repaired upper bound lies in $(10^{42}, 1.08 \times 10^{42})$, whereas Eq. (3.24) evaluates to $(2.14 \times 10^{42}, 2.15 \times 10^{42})$; any midpoint value (such as $\beta = 1.5 \times 10^{42}$) satisfies Eq. (3.24) while violating Eq. (3.22).
- **Lean 4 counterexample and formalization**: `paperBetaBound_eq_two_mul_repaired`, `paperBetaBound_erratum_disproof`, and `betaBound_numerical_bounds` in `Papers/arxiv_2505_12985/GroundStateStark.lean`.
- **Formalized statement**: `repairedBetaBound` and `polarizability_bound_iff_beta_lt_repaired` in `GroundStateStark.lean`.

### 8. Eqs. (3.26), (3.28), (3.30), and (3.31) (`GS_St.tex:350-355`): Omitted Factor $1/(2m_e)$ in $M$ and $P$

- **Compiled source statement**: Evaluating Eq. (3.8) on the $n = 2$ eigenstates, Eqs. (3.26), (3.28), (3.30), and (3.31) define $M = \frac{\hbar^2}{4a_0^2} - \frac{13}{16a_0^4}\frac{\hbar^4}{8m_e c^2}$ and $P = \frac{\hbar^2}{4a_0^2} - \frac{7}{48a_0^4}\frac{\hbar^4}{8m_e c^2}$.
- **Note**: Because $\langle n, l, m | (-\Delta) | n, l, m \rangle = \frac{1}{4a_0^2}$ for $n = 2$, dividing by $2m_e$ in $\frac{p^2}{2m_e}$ yields $\frac{\hbar^2}{8m_e a_0^2}$ in the leading term of $M$ and $P$ rather than $\frac{\hbar^2}{4a_0^2}$ (equal only when $2m_e = 1$).
- **Lean 4 counterexample and formalization**: `paperM_paperP_missing_mass_erratum` and `degenerateStark_physical_witness` in `Papers/arxiv_2505_12985/DegenerateStark.lean`.
- **Formalized statement**: `exactPaperKineticM`, `exactPaperKineticP`, `n2PerturbationEntry_eq_starkN2Matrix`, and `trueCorrected_eq_correctedVrgup` in `DegenerateStark.lean`.

### 9. Eqs. (3.32)–(3.34) (`GS_St.tex:369, 373-374`): Spurious Eigenvalues $\Delta' = 0$ and $\Delta'' = -4\beta(mc)^2 P$ in the $n = 2$ Spectrum

- **Compiled source statement**: Truncating the $4 \times 4$ determinant of `starkN2Matrix` (`GS_St.tex:359-365`) to $\mathcal{O}(\beta)$ in Eq. (3.32) produces the factored equation $\lambda(\lambda + 4\beta(mc)^2 P)\left(\lambda^2 + 2\lambda\beta(mc)^2(M+P) - 9a_0^2 e^2 |\vec{E}|^2(1 - 2\beta(mc)^2)\right) = 0$, from which Eqs. (3.33)–(3.34) report $\Delta'_{\mathrm{shift}} = 0$ and $\Delta''_{\mathrm{shift}} = -4\beta(mc)^2 P$.
- **Note**: The $m = \pm 1$ subspace in `starkN2Matrix` is diagonal with both entries equal to $-2\beta(mc)^2 P$, so the exact characteristic polynomial has the factor $(\lambda + 2\beta(mc)^2 P)^2 = \lambda^2 + 4\beta(mc)^2 P \lambda + 4\beta^2(mc)^4 P^2$. Dropping the $\mathcal{O}(\beta^2)$ constant term splits a double root at $-2\beta(mc)^2 P$ into two spurious roots $0$ and $-4\beta(mc)^2 P$ that deviate from the true degenerate eigenvalue $-2\beta(mc)^2 P$ at linear order $\mathcal{O}(\beta)$ (`¬ =o(β)`) and do not lie in `spectrum ℝ (starkN2Matrix ...)` whenever $\beta(mc)^2 P \neq 0$ and the block determinants are nonzero.
- **Lean 4 counterexample and formalization**: `paperN2Charpoly_roots_and_isBigO`, `disproof_paper_spurious_eigenvalues`, and `degenerateStark_physical_witness` in `Papers/arxiv_2505_12985/DegenerateStark.lean`.
- **Formalized statement**: `starkN2Matrix_charpoly`, `starkN2Matrix_charpoly_splits`, `starkN2Matrix_spectrum_and_eigenvectors`, `trueN2DegenerateEigenvalue`, `trueN2SplitPlus`, `trueN2SplitMinus`, `isBigO_trueN2Split_sub_paper`, and `tendsto_trueN2Eigenvalues_zero` in `DegenerateStark.lean`.

## Source & Attribution

- **Title**: *Stark Energy Shifts due to Quantum Gravity in RGUP Algebra*
- **Author(s)**: Gaurav Bhandari, S. D. Pathak
- **Copyright**: Copyright © 2025 Gaurav Bhandari, S. D. Pathak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12985 (`arXiv:2505.12985v1`); arXiv gr-qc (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every formalizable mathematical definition, operator-algebraic computation, asymptotic expansion, $L^2(\mathbb{R}^3)$ integral expectation, polarizability bound, and $4 \times 4$ degenerate perturbation calculation across Sections 2 and 3 of `GS_St.tex` (`arXiv:2505.12985v1`) is proved inside `namespace Papers.arxiv_2505_12985` under standard Lean axioms:

- **Section 2 — Non-relativistic KMM and Stetsko–Tkachuk Algebras (`RGUPAlgebra.lean`)**: Realizes the $D$-dimensional Kempf–Mangano–Mann (KMM) and Stetsko–Tkachuk deformed position/momentum operators in `WeylAlgebra ℂ (Fin D)`, proves the KMM commutation relations, resolves the Eq. (2.8) coefficient swap via a faithful polynomial-representation disproof (`not_eq_stPosOp_stMomOp_comm_paper_105`) and repaired commutator (`stPosOp_stMomOp_two_mul_comm`), and proves the Robertson–Schrödinger minimal position uncertainty bound (`kmm_minimal_length`) and tightness (`kmm_minimal_length_tight`, `exists_kmm_minimal_length_tight`), together with explicit 2D counterexamples demonstrating the necessity of the momentum isotropy assumption (`exists_kmm_strict_reduction_of_nonisotropic`, `exists_kmm_strict_reduction_dim_two`).
- **Section 2 — Minkowski RGUP Algebra and Dispersion Limits (`MinkowskiRGUP.lean`)**: Defines the `(- + + +)` Minkowski bilinear form `minkowskiMetric` (bridged to `TauCeti.lorentzForm`), formalizes the 4-parameter RGUP position and momentum operators in `WeylAlgebra ℂ (Fin 4)` with exact $\mathcal{O}(\gamma^4)$ remainder formulas (`rgupFourPosOp_rgupFourMomOp_comm`), provides a formal counterexample to the sign $-2\alpha + \alpha'$ in Eq. (2.13) (`not_eq_rgupFourPosOp_comm_paper_136`) and establishes the repaired commutator (`rgupFourPosOp_comm_std`, `rgupFourPosOp_comm_repaired`), derives the Lorentz-covariant and Stetsko–Tkachuk specializations, proves the Heisenberg ($\gamma \to 0$) and spatial KMM limits, characterizes the quadratic mass-shell branch `dispersionRoot` with explicit $\mathcal{O}(\gamma^4)$ error bounds (`dispersionRoot_asymptotic_bound`), and establishes the $c \to \infty$ and classical $-\hbar^2 \Delta$ differential-operator limits (`sum_spatialMomOp_sq_eq_neg_ħ_sq_smul_laplacian`).
- **3D Hydrogen Eigenfunctions (`HydrogenRadial.lean`)**: Builds the 3D Lebesgue radial integration layer on `EuclideanSpace ℝ (Fin 3)`, coordinate parity/permutation symmetries, pointwise Laplacians away from $0$, and orthonormal $n = 1, 2$ hydrogen eigenstates (`psi100Lp`, `orthonormal_n2Basis`) in `Lp ℂ 2 volume`.
- **Section 3 Intro (`ElectrostaticRGUP.lean`)**: Formalizes the classical and RGUP-deformed electrostatic Lagrangian densities, bridges `MinkowskiRGUP.dispersionRoot` to `rgupDerivFactor` (`rgupDerivFactor_onShell_dispersionRoot_isBigO`), proves the $c \to \infty$ minimal-length electric field limit (`tendsto_relGupField_atTop`), models both the paper's `paperKineticEnergy`, `paperHamiltonianShift`, `paperStarkPerturbation` and the corrected `trueRelativisticKineticEnergy`, `correctedLinearVrgup`, `correctedVrgup`, and formally establishes the missing-$m^2$ and $(1 - 2\beta)$ vs. $(1 - 4\beta)$ discrepancies against `exactDeformedPaperHamiltonian` (`not_isLittleO_exactDeformedPaper_sub_paperStarkPerturbation`).
- **Section 3 — Ground State ($n = 1$) (`GroundStateLaplacian.lean`, `GroundStateBiharmonic.lean`, `GroundStateStark.lean`)**: Evaluates exact $L^2(\mathbb{R}^3)$ expectation values on `psi100` ($\langle z \rangle = 0$, $\langle z^2 \rangle = a_0^2$, $\langle -\Delta \rangle = 1/a_0^2$, $\langle \Delta^2 \rangle = 5/a_0^4$, and dipole-Laplacian vanishing), proves the exact distributional biharmonic Coulomb-cusp identity (`integral_laplacian_mul_laplacian_psi100Real`) and non-membership $\Delta \psi_{100} \notin \mathrm{dom}(\Delta_{L^2})$ (`not_mem_domain_weakLaplacianLp_laplacianPsi100Lp`), proves the ground-state linear shift (`groundLinearShift`, `correctedGroundLinearShift`) and $c \to \infty$ limit, formulates the exact weak $H^2$ matrix element `vPrimeMatrixElement` and $L^2$ dipole component `vPrimeDipoleLp`, derives the Unsöld–Bessel polarizability upper bounds (`unsold_bessel_dipole_le`, `unsold_bessel_vPrimeMatrixElement_odd_le`, with $2p_0$ witness `unsold_bessel_vPrimeMatrixElement_odd_le_witness_psi210`), proves the truncated polarizability and Stark shift bounds (`polarizability_lt_paper_bound_hydrogen`, `starkShift_gt_paper_bound`), and disproves the missing factor of $1/2$ in Eq. (3.24) (`paperBetaBound_erratum_disproof`, `betaBound_numerical_bounds`).
- **Section 3 — Degenerate State ($n = 2$) (`DegenerateStark.lean`)**: Proves azimuthal rotation equivariance and $[L_z, g] = 0$, $[L_z, \Delta] = 0$, establishes the general azimuthal selection rule (`azimuthal_selection_rule_operator`), computes every exact $n = 2$ matrix entry on `n2BasisFun` (`n2PerturbationEntry_eq_starkN2Matrix`), documents the omitted $1/(2m_e)$ factor in $M, P$ (`paperM_paperP_missing_mass_erratum`), factors the $4 \times 4$ characteristic polynomial (`starkN2Matrix_charpoly_splits`), determines the exact spectrum and eigenvectors (`starkN2Matrix_spectrum_and_eigenvectors`), provides a formal counterexample to the truncated spurious eigenvalues $\Delta' = 0$ and $\Delta'' = -4\beta(mc)^2 P$ (`disproof_paper_spurious_eigenvalues`), verifies the $\mathcal{O}(\beta^2)$ accuracy of `paperN2SplitPlus`/`paperN2SplitMinus` and the $\beta \to 0$ linear Stark limit (`tendsto_trueN2Eigenvalues_zero`), and instantiates a full $L^2(\mathbb{R}^3)$ witness (`degenerateStark_physical_witness`).

Note on scope: Table 1 (`GS_St.tex:309-323`) reports comparative literature bounds from previously published experiments ($10^{36}$, $10^{21}$, $10^6$, $10^{50}$, $10^{60}$, $10^{78}$); only the paper's own derived bound (Eqs. (3.24)–(3.25)) is formalized mathematically (`betaBound_numerical_bounds`). Statement discrepancies and analytical subtleties uncovered during formalization (with compiling Lean proofs and amended statements) are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2505_12985.lean` — Root umbrella importing all eight paper modules.
- `Papers/arxiv_2505_12985/RGUPAlgebra.lean` — Section 2 non-relativistic KMM and Stetsko–Tkachuk algebras (`GS_St.tex:80-117`).
- `Papers/arxiv_2505_12985/MinkowskiRGUP.lean` — Section 2 Minkowski RGUP algebra and dispersion limits (`GS_St.tex:119-172`).
- `Papers/arxiv_2505_12985/HydrogenRadial.lean` — 3D $L^2(\mathbb{R}^3)$ radial integration, Laplacians, and $n = 1, 2$ eigenfunctions.
- `Papers/arxiv_2505_12985/ElectrostaticRGUP.lean` — Section 3 intro (`GS_St.tex:184-226`).
- `Papers/arxiv_2505_12985/GroundStateLaplacian.lean` — $1s$ pointwise/iterated Laplacians and $L^2$ kinetic/biharmonic expectations (`GS_St.tex:238`).
- `Papers/arxiv_2505_12985/GroundStateBiharmonic.lean` — Distributional biharmonic Coulomb-cusp identity and $\Delta\psi_{100} \notin \mathrm{dom}(\Delta_{L^2})$ (`GS_St.tex:238, 255-266`).
- `Papers/arxiv_2505_12985/GroundStateStark.lean` — Section 3 ground state ($n = 1$) (`GS_St.tex:228-323`): dipole moments, linear shift, weak $H^2$ form, polarizability, and Eq. (3.24) bound.
- `Papers/arxiv_2505_12985/DegenerateStark.lean` — Section 3 degenerate state ($n = 2$) (`GS_St.tex:327-377`).
- `## Formalization Notes` — Statement discrepancies and formalization notes with Lean counterexamples and repairs.

## Verification

Build and check axioms under standard Lean axioms via:

```bash
lake build
lake exe axioms --module Papers.arxiv_2505_12985
```
