# First and Second Moments and Fractional Anisotropy of General von Mises–Fisher and Peanut Distributions (`arXiv:2503.09851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Alexandra Shyntar and Thomas Hillen, *"First and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut Distributions"*, `arXiv:2503.09851v1` (`main.tex`).

## Formalization Notes

Formalized source: `main.tex` (`arXiv:2503.09851v1`, Alexandra Shyntar and Thomas Hillen, *"First and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut Distributions"*).

### 1. Sign Typo in the Three-Dimensional Peanut Fractional Anisotropy Formula (Eq. (36))

* **Source location**: `main.tex`, line 495 (`arXiv:2503.09851v1`, Lemma 4.3, Eq. (36)).
* **Printed statement**:
  $$\mathrm{FA}_3 = \sqrt{\frac{2\left[(2\hat{\lambda}_1 + \hat{\lambda}_2 - \hat{\lambda}_3)^2 + (2\hat{\lambda}_2 - \hat{\lambda}_1 - \hat{\lambda}_3)^2 + (2\hat{\lambda}_3 - \hat{\lambda}_1 - \hat{\lambda}_2)^2\right]}{3\left[(\mathrm{tr}(A) + 2\hat{\lambda}_1)^2 + (\mathrm{tr}(A) + 2\hat{\lambda}_2)^2 + (\mathrm{tr}(A) + 2\hat{\lambda}_3)^2\right]}}$$
* **Issue**: In the first squared term of the numerator, $+\hat{\lambda}_2$ is printed instead of $-\hat{\lambda}_2$. Substituting the eigenvalues $\lambda_i = \frac{s^2}{\mu(n+2)}\left(1 + \frac{2\hat{\lambda}_i}{\mathrm{tr}(A)}\right)$ (`main.tex:491`) and their mean $\bar{\lambda} = \frac{5s^2}{3\mu(n+2)}$ into Definition 4.2(2) (Eq. (32), `main.tex:469`) gives
  $$\lambda_1 - \bar{\lambda} = \frac{2s^2}{3\mu(n+2)\mathrm{tr}(A)}(2\hat{\lambda}_1 - \hat{\lambda}_2 - \hat{\lambda}_3).$$
  With the printed $+\hat{\lambda}_2$ sign, the expression fails permutation symmetry in $(\hat{\lambda}_1, \hat{\lambda}_2, \hat{\lambda}_3)$ and fails to vanish in the isotropic case $A = I_3$ ($\hat{\lambda}_1 = \hat{\lambda}_2 = \hat{\lambda}_3 = 1$, $\mathrm{tr}(A) = 3$), where the true $\mathrm{FA}_3$ is $0$ while the printed formula evaluates to $\sqrt{8/225} = 2\sqrt{2}/15 \ne 0$ (verified in `Papers.arxiv_2503_09851.erratum_FA3_peanut_printed_sign_counterexample` in [`Papers/arxiv_2503_09851/Umbrella.lean`](Papers/arxiv_2503_09851/Umbrella.lean)).
* **Formalization repair**: Formalized in `Papers.arxiv_2503_09851.fractionalAnisotropy3_peanut` ([`Papers/arxiv_2503_09851/Anisotropy.lean`](Papers/arxiv_2503_09851/Anisotropy.lean)) with the corrected symmetric numerator $(2\hat{\lambda}_1 - \hat{\lambda}_2 - \hat{\lambda}_3)^2 + (2\hat{\lambda}_2 - \hat{\lambda}_1 - \hat{\lambda}_3)^2 + (2\hat{\lambda}_3 - \hat{\lambda}_1 - \hat{\lambda}_2)^2$.

### 2. Omitted $s^2/\mu$ Prefactor in the Large-$k$ Limit of $\beta(k)$ (Eq. (44))

* **Source location**: `main.tex`, line 568 (`arXiv:2503.09851v1`, proof of Theorem 4.4, Eq. (44)).
* **Printed statement**:
  $$\lim_{k \to \infty} \beta(k) = \frac{s^2}{\mu} \lim_{k \to \infty} \frac{\frac{e^k}{\sqrt{2\pi k}}[1 - \dots]}{\frac{e^k}{\sqrt{2\pi k}}[1 - \dots]} = 1.$$
* **Issue**: The prefactor $\frac{s^2}{\mu}$ written on the left-hand side of the limit is inadvertently dropped on the right-hand side; the limit equals $\frac{s^2}{\mu}$ (and equals $1$ only when $s^2 = \mu$). For example, at $n = 3$, $s = 2$, $\mu = 1$, $\lim_{k \to +\infty} \beta(k) = 4 \ne 1$ (verified in `Papers.arxiv_2503_09851.erratum_biVmfBeta_atTop_prefactor_counterexample` in [`Papers/arxiv_2503_09851/Umbrella.lean`](Papers/arxiv_2503_09851/Umbrella.lean)).
* **Formalization repair**: Formalized in `Papers.arxiv_2503_09851.tendsto_biVmfBeta_atTop` ([`Papers/arxiv_2503_09851/Anisotropy.lean`](Papers/arxiv_2503_09851/Anisotropy.lean)) with the exact limit `s ^ 2 / μ`.

### 3. Symmetry and Non-Degeneracy Domain Hypotheses

* **Anisotropy matrix symmetry (Theorem 3.2 vs. Lemma 4.3)**: `main.tex` (`191–194`, Theorem 3.2 `397–403`) defines the peanut distribution for a positive definite matrix $A$ without assuming symmetry and retains $A + A^T$ in $\mathrm{Var}[q]$, whereas Lemma 4.3 (`main.tex:485`) explicitly adds symmetry. Accordingly, `isProbabilityMeasure_peanutMeasure` and `covMatrix_peanutMeasure` in [`Papers/arxiv_2503_09851/Peanut.lean`](Papers/arxiv_2503_09851/Peanut.lean) assume only non-symmetric positive definiteness (`∀ x ≠ 0, 0 < x ⬝ᵥ A *ᵥ x`), while Lemma 4.3 in [`Papers/arxiv_2503_09851/Anisotropy.lean`](Papers/arxiv_2503_09851/Anisotropy.lean) uses Mathlib's symmetric `A.PosDef`.
* **Concentration `0 < k`, dimension `2 ≤ n`, and velocity-jump parameters `s ≠ 0, 0 < μ`**: Although `main.tex:184` introduces the concentration parameter as $k \ge 0$, every printed Bessel-ratio identity in Theorems 2.1 and 4.4 and the covariance formula in Lemma 2.2 divides by $k$ or $I_{n/2-1}(k)$ (which vanish at $k = 0$), so `0 < k` is required in those statements (while the $k \to 0^+$ isotropic regime is formalized via `𝓝[>] 0` limits in `Anisotropy.lean`, and `isProbabilityMeasure_bimodalVonMisesFisherMeasure` and `integral_coe_bimodalVonMisesFisherMeasure` hold for all `0 ≤ k`). Likewise, `s ≠ 0` and `0 < μ` guard the velocity-jump diffusion tensor against degeneracy (`D = 0` or sign inversion in $R$), and `2 ≤ n` is required in `anisotropyRatio_bimodalVonMisesFisher` because at $n = 1$ the sole eigenvalue is $\alpha + \beta$, yielding $R = 1 \ne 1 + \beta/\alpha$.

## Source & Attribution

- **Title**: *First and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut Distributions*
- **Author(s)**: Alexandra Shyntar, Thomas Hillen
- **Copyright**: Copyright © 2025 Alexandra Shyntar, Thomas Hillen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09851 (`arXiv:2503.09851v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

* [`Papers/arxiv_2503_09851/Umbrella.lean`](Papers/arxiv_2503_09851/Umbrella.lean) — Root export module re-exporting all submodules and recording machine-checked counterexamples to the sign typo in Eq. (36) and the omitted $s^2/\mu$ prefactor in Eq. (44).
* [`Papers/arxiv_2503_09851/VonMisesFisher.lean`](Papers/arxiv_2503_09851/VonMisesFisher.lean) — Section 2: unimodal von Mises–Fisher moments (Theorem 2.1, Eqs. (9)–(10)), symmetric bimodal von Mises–Fisher mixture (Lemma 2.2, Eq. (22)), half-integer modified Bessel ratio identities, and three-dimensional $\coth$ formulas (Eqs. (23)–(24)).
* [`Papers/arxiv_2503_09851/Peanut.lean`](Papers/arxiv_2503_09851/Peanut.lean) — Section 3: antipodal vanishing of expectation and all odd moments for even spherical quadratic-form densities (Lemma 3.1, covering the ODF Eq. (25) and Bingham Eq. (26) forms), fourth-moment polarization on $\mathbb{S}^{n-1}$, and the $n$-dimensional peanut distribution (Eq. (3)) and its variance-covariance matrix (Theorem 3.2).
* [`Papers/arxiv_2503_09851/Anisotropy.lean`](Papers/arxiv_2503_09851/Anisotropy.lean) — Section 4: velocity-jump diffusion tensor (Definition 4.1, Eq. (30)), fractional anisotropy indices $\mathrm{FA}_2, \mathrm{FA}_3$ and anisotropy ratio $R$ (Definition 4.2, Eqs. (31)–(33)), eigenvalues and uniform bounds for the peanut distribution (Lemma 4.3, Eqs. (34)–(37)), and eigenvalues, bounds, and $k \to 0^+$ / $k \to +\infty$ asymptotic limits for the bimodal von Mises–Fisher distribution (Theorem 4.4, Eqs. (38)–(46)).

## Paper-to-Lean Fidelity Table

| Source Result (`arXiv:2503.09851v1`) | Source Location | Lean Declaration (`Papers.arxiv_2503_09851.*`) | Canonical Carriers | Hypotheses | Status | Notes |
|---|---|---|---|---|---|---|
| Unimodal vMF density (Eq. (2)) | `main.tex:185-187` | `TauCeti.Probability.vonMisesFisherMeasure`, `vonMisesFisherMeasure_eq_withDensity_besselI` | `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, `Real.besselI` | `1 ≤ n`, `0 < k` | Reused upstream | Reused directly from `TauCeti` |
| Theorem 2.1 — expectation (Eq. (9)) | `main.tex:232-235` | `integral_coe_vmf` | `EuclideanSpace ℝ (Fin n)`, `TauCeti.Probability.vonMisesFisherMeasure` | `1 ≤ n`, `0 < k` | Proved | Reduces $n=1$ and $n \ge 2$ uniformly |
| Theorem 2.1 — covariance (Eq. (10)) | `main.tex:236-238` | `covariance_inner_vmf`, `covMatrix_vmf` | `Matrix (Fin n) (Fin n) ℝ`, `TauCeti.covMatrix` | `1 ≤ n`, `0 < k` | Proved | Both bilinear form and matrix form |
| Lemma 2.2 (Eq. (22)) — bimodal vMF law & moments | `main.tex:329-339` | `bimodalVonMisesFisherMeasure`, `isProbabilityMeasure_bimodalVonMisesFisherMeasure`, `integral_coe_bimodalVonMisesFisherMeasure`, `covMatrix_bimodalVonMisesFisherMeasure` | `Measure (sphere 0 1)`, `TauCeti.covMatrix` | `1 ≤ n`, `0 ≤ k` (`0 < k` for covariance) | Proved | Symmetric mixture $\frac{1}{2}\mu(u,k)+\frac{1}{2}\mu(-u,k)$ |
| 3D vMF $\coth$ formulas (Eqs. (23)–(24)) | `main.tex:346-361` | `besselI_three_halves_div_one_half`, `besselI_five_halves_div_one_half_sub_sq`, `integral_coe_vmf_three`, `covMatrix_vmf_three` | `EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ` | `0 < k` | Proved | Exact half-integer Bessel ratios |
| Lemma 3.1 — vanishing odd moments (incl. ODF Eq. (25) & Bingham Eq. (26)) | `main.tex:371-383` | `integral_uniformSphereMeasure_even_smul_odd`, `integral_toSphere_even_smul_odd`, `integral_toSphere_quadForm_id_eq_zero`, `integral_toSphere_inv_quadForm_id_eq_zero`, `integral_toSphere_quadForm_odd_moment_eq_zero`, `integral_toSphere_inv_quadForm_odd_moment_eq_zero` | `InnerProductSpace ℝ E`, `TauCeti.Probability.uniformSphereMeasure E` | Antipodal symmetry $w(-x)=w(x)$, $\Phi(-x)=-\Phi(x)$ | Proved | Covers expectation and all odd moments |
| Peanut density (Eq. (3)) & Theorem 3.2 | `main.tex:192-194`, `397-403` | `peanutMeasure`, `isProbabilityMeasure_peanutMeasure`, `integral_coe_peanutMeasure`, `covMatrix_peanutMeasure` | `Matrix (Fin n) (Fin n) ℝ`, `TauCeti.covMatrix` | `1 ≤ n`, `∀ x ≠ 0, 0 < x ⬝ᵥ A *ᵥ x` | Proved | Non-symmetric positive definite $A$; uses fourth-moment sphere polarization |
| Definition 4.1 (Eq. (30)) — diffusion tensor | `main.tex:445-452` | `diffusionTensor`, `diffusionTensor_def`, `isHermitian_diffusionTensor` | `Matrix (Fin n) (Fin n) ℝ`, `TauCeti.covMatrix` | Arbitrary $s, \mu \in \mathbb{R}$, spherical measure $q$ | Defined & proved | Proved symmetric (`Matrix.IsHermitian`) |
| Definition 4.2 (Eqs. (31)–(33)) — $\mathrm{FA}_2, \mathrm{FA}_3, R$ | `main.tex:458-481` | `fractionalAnisotropy2`, `fractionalAnisotropy3`, `anisotropyRatio` | `Matrix.IsHermitian.eigenvalues` | `hD : D.IsHermitian`, `[NeZero n]` for $R$ | Defined | Permutation-invariant spectral definitions |
| Lemma 4.3 (Eqs. (34)–(37)) — peanut diffusion tensor, eigenvalues & bounds | `main.tex:484-511` | `diffusionTensor_peanut`, `eigenvalues_diffusionTensor_peanut`, `fractionalAnisotropy2_peanut`, `fractionalAnisotropy3_peanut`, `anisotropyRatio_peanut` | `Matrix.PosDef`, `Matrix.IsHermitian.eigenvalues` | `1 ≤ n`, `s ≠ 0`, `0 < μ`, `A.PosDef` | Proved | Amended sign typo in Eq. (36) (see `## Formalization Notes`) |
| Theorem 4.4 (Eqs. (38)–(46)) — bimodal vMF diffusion tensor, eigenvalues, bounds & limits | `main.tex:517-583` | `diffusionTensor_bimodalVonMisesFisher`, `eigenvalues_diffusionTensor_bimodalVonMisesFisher`, `fractionalAnisotropy2_bimodalVonMisesFisher`, `fractionalAnisotropy3_bimodalVonMisesFisher`, `anisotropyRatio_bimodalVonMisesFisher`, `tendsto_*_nhdsGT`, `tendsto_*_atTop` | `Matrix.IsHermitian.eigenvalues`, `Filter.Tendsto` | `1 ≤ n` (`2 ≤ n` for $R$), `s ≠ 0`, `0 < μ`, `0 < k` | Proved | Includes $k \to 0^+$ and $k \to +\infty$ limits; repaired $s^2/\mu$ factor in $\lim_{k\to\infty}\beta(k)$ (Eq. (44); see `## Formalization Notes`) |
