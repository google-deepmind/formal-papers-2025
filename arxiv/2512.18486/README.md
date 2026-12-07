# Formalization of `arXiv:2512.18486v1`: Uniqueness Theorem with Normal Components on a Sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Rajavardhan Talashila, *"Uniqueness Theorem: With Normal Components Specified on External Spherical Surface"* (`arXiv:2512.18486v1`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2512_18486` (see `## Scope & Axioms` below for regularity/multipole hypotheses, boundaries, and `## Formalization Notes` repairs).

## Formalization Notes

The notes below record the five statement and formula discrepancies found while formalizing Rajavardhan Talashila, *"Uniqueness Theorem: With Normal Components Specified on External Spherical Surface"* (`arXiv:2512.18486v1`, `Unique_J_Sphere.tex`), together with the amended formulas proved in `Papers.arxiv_2512_18486` and compiling counterexamples in [`HalfWaveDipole.lean`](Papers/arxiv_2512_18486/HalfWaveDipole.lean).

---

### 1. Sign mismatch in Eq. `(eq:Xlm)` (`Unique_J_Sphere.tex`, lines 161–168)

- **Compiled statement**: Section 3 writes
  $$\mathbf{X}_{lm}(\theta, \phi) = \frac{1}{\sqrt{l(l+1)}}\frac{1}{i}(\mathbf{r}\times\nabla)\bigl(Y_{lm}(\theta,\phi)\bigr) = \frac{1}{\sqrt{l(l+1)}}\frac{1}{i}\left(-\frac{\partial Y_{lm}}{\partial\theta}\hat{\phi} + \frac{1}{\sin\theta}\frac{\partial Y_{lm}}{\partial\phi}\hat{\theta}\right).$$
- **Note**: In the right-handed spherical triad $(\hat{r}, \hat{\theta}, \hat{\phi})$ ($\hat{r} \times \hat{\theta} = \hat{\phi}$, $\hat{r} \times \hat{\phi} = -\hat{\theta}$), the angular momentum operator $(\mathbf{r}\times\nabla) Y_{lm}$ equals $\frac{\partial Y_{lm}}{\partial\theta}\hat{\phi} - \frac{1}{\sin\theta}\frac{\partial Y_{lm}}{\partial\phi}\hat{\theta}$, so the two expressions in lines 162 and 164–167 differ by an overall minus sign. Subsequent formulas in the paper (`eq:Zlm`, `eq:E-expanded`, `eq:H-expanded`, `eq:Coeff_radial`) consistently use the spherical-coordinate right-hand side.
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_18486.paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY` (`PaperVectorHarmonics.lean`) proves $\frac{1}{\sqrt{l(l+1)}\, i}(\mathbf{r} \times \nabla)Y_{lm} = -\mathbf{X}_{lm}$ everywhere on $\mathbb{R}^3 \setminus \{0\}$.
  - `Papers.arxiv_2512_18486.erratum_Xlm_cross_grad_sign_counterexample` (`HalfWaveDipole.lean`) exhibits $(l, m) = (1, 0)$ at $x = (1, 0, 0)^T \ne 0$, where both expressions are nonzero and unequal.

---

### 2. Orthonormality indices, missing $(\mathbf{Z}, \mathbf{Y})$ relation, and $l = 0$ exclusion in Eq. `(eq:Orthonormal-Y-X-Z)` (`Unique_J_Sphere.tex`, lines 218–230)

- **Compiled statement**: Lines 220–230 write
  $$\int \mathbf{X}_{l'm'} \cdot \mathbf{X}^*_{lm}\, d\Omega = \delta_{lm}\delta_{l'm'}, \quad \int \mathbf{Z}_{l'm'} \cdot \mathbf{Z}^*_{lm}\, d\Omega = \delta_{lm}\delta_{l'm'}, \quad \int \mathbf{Y}_{l'm'} \cdot \mathbf{Y}^*_{lm}\, d\Omega = \delta_{lm}\delta_{l'm'},$$
  duplicate $\int \mathbf{X}_{l'm'} \cdot \mathbf{Y}^*_{lm}\, d\Omega = 0$ on line 227 in place of $\int \mathbf{Z}_{l'm'} \cdot \mathbf{Y}^*_{lm}\, d\Omega = 0$, and assert validity *"for all the possible values of $l$, $l'$, $m$ and $m'$."*
- **Note**:
  1. The Kronecker delta pairs degree with degree and order with order ($\delta_{ll'}\delta_{mm'}$), not $\delta_{lm}\delta_{l'm'}$.
  2. Line 227 repeats the $(\mathbf{X}, \mathbf{Y})$ orthogonality instead of stating $\int \mathbf{Z}_{l'm'} \cdot \mathbf{Y}^*_{lm}\, d\Omega = 0$.
  3. At $l = 0$ ($m = 0$), $\mathrm{Grad}\, Y_{00} = 0$, so $\mathbf{X}_{00} = \mathbf{Z}_{00} = 0$ and their $L^2(\mathbb{S}^2)$ self-inner products vanish ($0 \ne 1$); hence the $\mathbf{X}$ and $\mathbf{Z}$ normalization identities require $l, l' \ge 1$ (with $|m| \le l$, $|m'| \le l'$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_18486.erratum_orthonormal_l0_and_delta_counterexample` (`HalfWaveDipole.lean`) verifies both $\langle \mathbf{X}_{00}, \mathbf{X}_{00} \rangle = 0 \ne 1$, $\langle \mathbf{Z}_{00}, \mathbf{Z}_{00} \rangle = 0 \ne 1$, and $\langle \mathbf{Y}_{10}, \mathbf{Y}_{10} \rangle = 1 \ne \delta_{1,0}\delta_{1,0} = 0$.
  - `MultipoleOrthonormality.lean` (`vectorSphericalInner_paperVectorHarmonicX`, `vectorSphericalInner_paperVectorHarmonicZ`, `vectorSphericalInner_paperVectorHarmonicY`, and `vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY`) proves the corrected $\delta_{ll'}\delta_{mm'}$ orthonormality for $l, l' \ge 1$ together with all six mutual orthogonalities.

---

### 3. Missing $-ik$ factor in Eq. `(eq:Coeff_Electric)` (`Unique_J_Sphere.tex`, line 259)

- **Compiled statement**: Line 259 writes
  $$a_E(l, m) = \frac{r_0}{Z_0} \left(\left[\frac{\partial}{\partial r}\bigl(r h_l^{(1)}(kr)\bigr)\right]_{r = r_0}\right)^{-1} \int \mathbf{Z}^*_{lm} \cdot \mathbf{E}\, d\Omega.$$
- **Note**: In Eq. `(eq:E-expanded)` (lines 176–177), the coefficient multiplying $a_E(l, m)\mathbf{Z}_{lm}$ at $r = r_0$ is $Z_0 \frac{i}{k r_0} \left.\frac{\partial}{\partial r}(r h_l^{(1)}(kr))\right|_{r=r_0}$. Dividing by $\frac{i}{k r_0} = \frac{1}{-i k r_0}$ introduces a missing factor $-i k = k / i$ in the numerator:
  $$a_E(l, m) = \frac{-i k r_0}{Z_0} \left(\left[\frac{\partial}{\partial r}\bigl(r h_l^{(1)}(kr)\bigr)\right]_{r = r_0}\right)^{-1} \int \mathbf{Z}^*_{lm} \cdot \mathbf{E}\, d\Omega.$$
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_18486.erratum_coeffAE_tangential_electric_counterexample` (`HalfWaveDipole.lean`) evaluates the source expression for the $(l, m) = (1, 0)$ outgoing electric dipole mode with $r_0 = Z_0 = k = 1$ and $a_E(1, 0) = 1$, obtaining $i \ne 1$.
  - `Papers.arxiv_2512_18486.coeffAE_eq_tangential_electric_integral` (`MultipoleEquivalence.lean`) proves the amended formula with $-i k r_0 / Z_0$.

---

### 4. Missing $ik$ factor in Eq. `(eq:Coeff_Magnetic)` (`Unique_J_Sphere.tex`, line 278)

- **Compiled statement**: Line 278 writes
  $$a_M(l, m) = r_0 \left(\left[\frac{\partial}{\partial r}\bigl(r h_l^{(1)}(kr)\bigr)\right]_{r = r_0}\right)^{-1} \int \mathbf{Z}^*_{lm} \cdot \mathbf{H}\, d\Omega.$$
- **Note**: In Eq. `(eq:H-expanded)` (lines 188–189, noting $\mathbf{B} = \mu_0 \mathbf{H}$), the coefficient multiplying $a_M(l, m)\mathbf{Z}_{lm}$ at $r = r_0$ is $-\frac{i}{k r_0} \left.\frac{\partial}{\partial r}(r h_l^{(1)}(kr))\right|_{r=r_0}$. Inverting $-\frac{i}{k r_0} = \frac{1}{i k r_0}$ yields a missing factor $i k = -k / i$:
  $$a_M(l, m) = i k r_0 \left(\left[\frac{\partial}{\partial r}\bigl(r h_l^{(1)}(kr)\bigr)\right]_{r = r_0}\right)^{-1} \int \mathbf{Z}^*_{lm} \cdot \mathbf{H}\, d\Omega.$$
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_18486.erratum_coeffAM_tangential_magnetic_counterexample` (`HalfWaveDipole.lean`) evaluates the source expression for the $(l, m) = (1, 0)$ outgoing magnetic dipole mode with $r_0 = Z_0 = k = 1$ and $a_M(1, 0) = 1$, obtaining $-i \ne 1$.
  - `Papers.arxiv_2512_18486.coeffAM_eq_tangential_magnetic_integral` (`MultipoleEquivalence.lean`) proves the amended formula with $i k r_0$.

---

### 5. Spurious $1/Z_0$ factor in the dual magnetic dipole $\mathbf{H}$ expansion (`Unique_J_Sphere.tex`, lines 425–430)

- **Compiled statement**: Under electromagnetic duality $\mathbf{E}_{\mathrm{mag}} = -Z_0 \mathbf{H}_{\mathrm{elec}}$ and $\mathbf{H}_{\mathrm{mag}} = \frac{1}{Z_0} \mathbf{E}_{\mathrm{elec}}$ (lines 416–420), lines 425–430 write
  $$\mathbf{E} = -Z_0 \sum_{l, m} a_M(l, m) h_l(kr) \mathbf{X}_{lm}, \qquad \mathbf{H} = \frac{1}{Z_0} \sum_{l, m} \frac{i}{k} a_M(l, m) \nabla \times \bigl(h_l(kr)\mathbf{X}_{lm}\bigr).$$
- **Note**: In Eq. `(eq:E-Jackson)`, the electric multipole terms of $\mathbf{E}_{\mathrm{elec}}$ already carry an overall factor $Z_0$, which cancels against $1/Z_0$ under $\mathbf{H}_{\mathrm{mag}} = Z_0^{-1}\mathbf{E}_{\mathrm{elec}}$. Keeping an extra $1/Z_0$ in $\mathbf{H}$ violates Faraday's law $\nabla \times \mathbf{E} = i\omega \mu_0 \mathbf{H}$ whenever $Z_0 \ne 1$ (and correspondingly $\hat{r} \cdot \mathbf{H}_{\mathrm{mag}} = Z_0^{-1} (\hat{r} \cdot \mathbf{E}_{\mathrm{elec}})$ rather than being numerically equal to $\hat{r} \cdot \mathbf{E}_{\mathrm{elec}}$ when $Z_0 \ne 1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2512_18486.erratum_magnetic_dipole_impedance_counterexample` (`HalfWaveDipole.lean`) takes $\varepsilon_0 = 1$, $\mu_0 = 4$, $\omega = 1/2$ ($Z_0 = 2$, $k = 1$) on the $(1, 0)$ dipole mode and proves that $(E_{\mathrm{src}}, H_{\mathrm{src}})$ with $1/Z_0$ fails `SatisfiesMaxwellEquations` on $\mathbb{R}^3 \setminus \{0\}$, whereas $(E_{\mathrm{src}}, H_{\mathrm{dual}})$ without $1/Z_0$ solves Maxwell's equations.
  - `emDual_jackson_magneticDipole_eq`, `halfWaveMagDipole_satisfiesMaxwell_medium`, and `halfWaveMagDipole_radial_eq_inv_mul` (`HalfWaveDipole.lean`) prove the repaired duality formulas and Maxwell verification.

## Source & Attribution

- **Title**: *Uniqueness Theorem: With Normal Components Specified on External Spherical Surface*
- **Author(s)**: Rajavardhan Talashila
- **Copyright**: Copyright © 2025 Rajavardhan Talashila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18486 (`arXiv:2512.18486v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Regularity and Physical Regime**:
  - Punctured spherical domains $V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j} \subset \mathbb{R}^3$ (`IsPuncturedSphericalDomain`) require each internal obstacle $V_j$ to be an open `IsGaussGreenBoundaryDomain` with Lebesgue-null boundary strictly inside $B(0, r_0)$ and pairwise disjoint closures; concrete instantiations are proved for open Euclidean balls (`isPuncturedSphericalDomain_balls`, `isPuncturedSphericalDomain_twoBalls`) and bounded uniformly $C^{2,0}$ domains (`exists_isGaussGreenBoundaryDomain_of_hasCkHolderBoundary`).
  - Electromagnetic fields $(E, H)$ are assumed $C^1$ on $\mathbb{R}^3$ in the interior Gauss--Green arguments and $L^2(\mathbb{S}^2)$-convergent to their outgoing multipole expansions (`IsOutgoingMultipoleExpansionOnSphere`, `IsOutgoingMultipoleExpansionOnExterior`) at nonzero real wavenumber $k_R \ne 0$ and $\mu_0 > 0$.
  - The lossless ($\sigma = 0$) uniqueness theorem is formalized via the paper's zero-dissipation limit (`IsLosslessDissipationLimit`) and an asymptotic-flux limit using Fatou's lemma (`conventional_uniqueness_lossless_asymptotic_dissipation`), matching Section 2 (`Unique_J_Sphere.tex`, lines 138–140).
  - Section 5 includes a one-sentence remark attributing an arbitrary-surface extension to Rumsey (1959); that literature pointer is outside the spherical-surface theorem proved in Section 4.
  - Five minor sign, index, factor, and duality-impedance discrepancies identified in the source LaTeX are amended in the main formalization and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2512_18486/`)

- [`../arxiv-2512.18486.lean`](Papers/arxiv_2512_18486/) — Umbrella module re-exporting all nine paper submodules.
- [`PuncturedGaussGreen.lean`](Papers/arxiv_2512_18486/PuncturedGaussGreen.lean) — Complex 3D Gauss--Green divergence theorem, `IsPuncturedSphericalDomain`, complex Poynting vector calculus, and boundary flux vanishing.
- [`ConventionalUniqueness.lean`](Papers/arxiv_2512_18486/ConventionalUniqueness.lean) — Conventional time-harmonic uniqueness for lossy anisotropic/simple media, interior PEC obstacles, and $\sigma \to 0^+$ lossless dissipation limits.
- [`PaperVectorHarmonics.lean`](Papers/arxiv_2512_18486/PaperVectorHarmonics.lean) — Scalar and vector spherical harmonics $(Y_{lm}, \mathbf{X}_{lm}, \mathbf{Z}_{lm}, \mathbf{Y}_{lm})$, spherical triad formulas, Cartesian gradient $\nabla Y_{lm}$, and the exact sign identity for Eq. `(eq:Xlm)`.
- [`MultipoleCurlCalculus.lean`](Papers/arxiv_2512_18486/MultipoleCurlCalculus.lean) — $C^\infty$ smoothness, curl, and double-curl Helmholtz identities for outgoing Hankel multipole modes on $\mathbb{R}^3 \setminus \{0\}$.
- [`MultipoleExpansion.lean`](Papers/arxiv_2512_18486/MultipoleExpansion.lean) — Equivalence of Jackson curl `(eq:E-Jackson)`–`(eq:H-Jackson)` and expanded `(eq:E-expanded)`–`(eq:H-expanded)` forms plus Maxwell equation verification.
- [`MultipoleOrthonormality.lean`](Papers/arxiv_2512_18486/MultipoleOrthonormality.lean) — Repaired vector spherical harmonic $L^2(\mathbb{S}^2)$ orthonormality `(eq:Orthonormal-Y-X-Z)`, tangential duality, sphere measure positivity, and outgoing multipole predicates.
- [`MultipoleEquivalence.lean`](Papers/arxiv_2512_18486/MultipoleEquivalence.lean) — Coefficient extraction formulas (`(eq:Coeff_radial)`, repaired `(eq:Coeff_Electric)`, repaired `(eq:Coeff_Magnetic)`) and full three-way equivalence on $S_e$ and $\{r \ge r_0\}$.
- [`ProposedTheorem.lean`](Papers/arxiv_2512_18486/ProposedTheorem.lean) — Section 4 proposed uniqueness theorems (lossy, PEC, lossless dissipation-limit, asymptotic-flux, and full interior + exterior uniqueness) and nontrivial $C^\infty$ joint non-vacuity witnesses.
- [`HalfWaveDipole.lean`](Papers/arxiv_2512_18486/HalfWaveDipole.lean) — Section 6 half-wave electric dipole recovery from $\hat{r} \cdot \mathbf{E}$ on $r_0 = \lambda/4$, azimuthal symmetry, $\theta$-parity, pure $\hat{\theta}$-polarization, $O(r^{-2})$ vs. $O(r^{-1})$ decay, electromagnetic duality with the repaired magnetic dipole, and counterexamples for all five formalization notes.
- `## Formalization Notes` — Statement discrepancies in `arXiv:2512.18486v1` with repairs and compiling counterexamples.

### Reusable `PaperLib/` Modules Added

- [`PaperLib/Analysis/SpecialFunctions/SphericalBessel/HankelNonvanishing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/SphericalBessel/HankelNonvanishing.lean) — Exact squared-modulus decompositions, unconditional real-axis nonvanishing of $h_n^{(1)}(t)$, $h_n^{(2)}(t)$, and $\mathcal{H}_n(t)$ for $t \ne 0$, scaled radial derivative formulas, and contrast with interior Bessel roots $\xi_{n,m}$.
- [`PaperLib/Analysis/SpecialFunctions/SphericalBessel/VectorHarmonicOrthogonality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/SphericalBessel/VectorHarmonicOrthogonality.lean) — Right-handed spherical triad $(\hat{e}_r, \hat{e}_\theta, \hat{e}_\varphi)$, solid-harmonic realization `Electromagnetism.sphericalAngularHarmonic`, polar surface-gradient expansion, and full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of $(U_l^m, V_l^m, Y_l^m\hat{x})$.

## Correspondence to `arXiv:2512.18486v1`

| Source Section / Label | Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Abstract, Sec. 4 (`sec:Proof`), `fig:Volume-description` | Punctured spherical volume $V = B(0,r_0) \setminus \bigcup \overline{V_j}$, $C^1$ Poynting divergence | `puncturedSphericalVolume`, `IsPuncturedSphericalDomain`, `isPuncturedSphericalDomain_twoBalls`, `integral_div3DC_puncturedSphericalVolume`, `re_div3DC_complexPoyntingVector_of_maxwell` |
| Sec. 2 (`sec:Uniqueness-conventional`) | Conventional uniqueness (lossy, PEC, $\sigma \to 0^+$ limit) | `conventional_uniqueness_lossy_anisotropic`, `conventional_uniqueness_lossy`, `conventional_uniqueness_lossy_pec`, `IsLosslessDissipationLimit`, `conventional_uniqueness_lossless_dissipation_limit`, `conventional_uniqueness_lossless_asymptotic_dissipation` |
| Sec. 3 (`eq:Ylm-sph-harmonic`, `eq:Xlm`, `eq:Zlm`, `eq:Ylm`) | Spherical harmonics $Y_{lm}$ and vector harmonics $\mathbf{X}_{lm}, \mathbf{Z}_{lm}, \mathbf{Y}_{lm}$ | `paperHarmonicY`, `paperVectorHarmonicX`, `paperVectorHarmonicZ`, `paperVectorHarmonicY`, `paperVectorHarmonicX_polar`, `paperVectorHarmonicZ_polar`, `paperVectorHarmonicY_polar`, `paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY` |
| Sec. 3 (`eq:E-Jackson`, `eq:H-Jackson`, `eq:E-expanded`, `eq:H-expanded`) | Jackson curl vs. expanded outgoing multipole forms and Maxwell satisfaction | `curl3DC_sphericalHankel1_paperVectorHarmonicX`, `curl3DC_curl3DC_sphericalHankel1_paperVectorHarmonicX`, `jacksonElectricMode_eq_expandedElectricMode`, `jacksonMagneticFieldMode_eq_expandedMagneticFieldMode`, `satisfiesMaxwellEquations_multipoleSum_medium`, `satisfiesMaxwellEquations_multipoleSum_freeSpace` |
| Sec. 3 (`eq:Orthonormal-Y-X-Z`) | Repaired $L^2(\mathbb{S}^2)$ orthonormality and $l=0$ sharpness | `vectorSphericalInner_paperVectorHarmonicX`, `vectorSphericalInner_paperVectorHarmonicZ`, `vectorSphericalInner_paperVectorHarmonicY`, `vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicZ`, `vectorSphericalInner_paperVectorHarmonicX_paperVectorHarmonicY`, `vectorSphericalInner_paperVectorHarmonicZ_paperVectorHarmonicY`, `vectorSphericalInner_paperVectorHarmonicX_Z_zero` |
| Sec. 3 (`eq:Coeff_radial`, `eq:Coeff_Electric`, `eq:Coeff_Magnetic`) | Radial and tangential multipole coefficient recovery | `coeffAE_eq_radial_integral`, `coeffAM_eq_radial_integral`, `coeffAM_eq_radial_induction_integral`, `coeffAE_eq_tangential_electric_integral`, `coeffAM_eq_tangential_electric_integral`, `coeffAE_eq_tangential_magnetic_integral`, `coeffAM_eq_tangential_magnetic_integral` |
| Sec. 3–4 (3-way equivalence) | Equivalence of $(E_r,B_r)$, $E_t$, $B_t$ on $S_e$ and exterior | `tfae_boundaryCharacterization_of_isOutgoingMultipoleOnSphere`, `tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior`, `matchesTangentialOn_outerSphere_of_matchesRadialOnSphere` |
| Abstract, Sec. 4 (`sec:Proof`) | Proposed uniqueness theorem on $V$ (and exterior) + non-vacuity | `proposed_uniqueness_lossy`, `proposed_uniqueness_lossy_pec`, `proposed_uniqueness_lossless_dissipation_limit`, `proposed_uniqueness_lossless_dissipation_limit_pec`, `proposed_uniqueness_interior_exterior_lossy`, `proposed_uniqueness_interior_exterior_lossless_dissipation_limit`, `proposed_uniqueness_interior_exterior_lossless_pec`, `proposed_uniqueness_lossless_asymptotic_dissipation`, `proposed_uniqueness_lossy_joint_nonvacuity`, `proposed_uniqueness_lossless_joint_nonvacuity` |
| Sec. 6 (`Dipole_Comparision.png`, `rE_Dipole_Coeff.png`) | Half-wave electric dipole, $\lambda/4$ recovery, polarization, decay, duality, magnetic dipole | `halfWaveDipoleAE`, `halfWaveDipole_satisfiesMaxwell_medium`, `halfWaveDipoleAE_eq_radial_integral`, `halfWaveDipole_eqOn_exterior_of_matchesRadial`, `halfWaveDipole_r_dot_E_eq_on_quarterWave`, `halfWaveDipole_radial_phi_indep`, `halfWaveDipole_radial_odd_theta`, `halfWaveDipole_phi_component_eq_zero`, `halfWaveDipole_theta_component_factor_sin`, `halfWaveDipole_theta_tendsto_zero_axis`, `halfWaveDipole_radial_decay`, `halfWaveDipole_theta_decay`, `satisfiesMaxwellEquations_emDual`, `emDual_jackson_magneticDipole_eq`, `halfWaveMagDipole_satisfiesMaxwell_medium`, `halfWaveMagDipole_radial_eq_inv_mul`, `halfWaveMagDipole_polarization` |

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`) using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
