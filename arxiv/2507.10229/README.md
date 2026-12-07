# Quantized Orbital Angular Momentum from Discrete Chaotic Phase Surfaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Netzer Moriya, *"Quantized Orbital Angular Momentum from Discrete Chaotic Phase Surfaces"*, `arXiv:2507.10229v1` (`CT_11.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2507_10229.lean`](Papers/arxiv_2507_10229/): root export module re-exporting all formalization leaves.
- [`Papers/arxiv_2507_10229/Basic.lean`](Papers/arxiv_2507_10229/Basic.lean): Section 2 azimuthal Fourier OAM decomposition (`oamAmplitude`, `ensemblePhaseFactor`, `ensembleOamAmplitude`, `phaseFourierCoeff`, `coherentOamPower`, `incoherentOamPower`), harmonic orthogonality (`integral_cexp_int_sub_mul_I`), Fubini amplitude interchange (`ensembleOamAmplitude_eq_integral_oamAmplitude`), and the fundamental OAM selection rule (`oamSelectionRule`, Theorem 2.1).
- [`Papers/arxiv_2507_10229/DiscreteChaos.lean`](Papers/arxiv_2507_10229/DiscreteChaos.lean): Section 3 discrete chaotic phase surface model (`discreteChaoticPhase`, Eq. (10)), zero-mean Gaussian characteristic factor (`integral_cexp_I_mul_gaussian`), independent ensemble phase and amplitude factorization (`ensemblePhaseFactor_discreteChaos`, `ensembleOamAmplitude_discreteChaos`), the discrete OAM level structure theorem (`oamLevelStructure`, Theorem 3.1, Eq. (13)) with allowed/forbidden/decoherence-ratio corollaries, and Section 8.5 coherent-versus-incoherent power bounds (`coherentOamPower_le_incoherentOamPower`, `coherenceRatio`).
- [`Papers/arxiv_2507_10229/UniversalScaling.lean`](Papers/arxiv_2507_10229/UniversalScaling.lean): Section 4 discretized Gaussian bias distribution (`gaussianBiasWeight`, `discreteGaussianNorm`, `discreteGaussianPMF`, Eq. (14)), Gaussian OAM power spectrum (`coherentOamPower_discreteGaussian`, Eq. (15)), dimensionless coordinate and universal profile collapse (`dimensionlessOamCoord`, `universalProfile`, `discreteGaussian_exact_profile`, `universalProfile_continuous_limit`, Eq. (18)), Section 5 Boltzmann statistical-mechanics correspondence (`boltzmannEnergy`, `partitionFunction`, `discreteGaussianPMF_eq_boltzmann`), and Section 8.1 internal forbidden-level benchmark (`benchmarkAllowedSet`, `benchmark_allowed_pos`, `benchmark_internal_forbidden`).
- [`Papers/arxiv_2507_10229/ContinuousBias.lean`](Papers/arxiv_2507_10229/ContinuousBias.lean): Section 7 continuous-bias model (`continuousBiasPhase`), exact azimuthal overlap kernel (`continuousBiasKernel`), high-temperature Gaussian suppression bound (`continuousBias_gaussian_suppression`), and the atomless uniform counterexample (`continuousBias_uniformUnit_im_pos`, `continuousBias_uniformUnit_ne_zero`) documented in `## Formalization Notes`.

## Scope & Discrepancies

- **Analytical scope**: All theorems, definitions, selection rules, level-structure formulas, universal scaling profiles, statistical-mechanics identities, and coherent/incoherent power bounds in Sections 2–5, 7, and 8 of `arXiv:2507.10229v1` are formalized and proved under standard Lean axioms. Monte Carlo simulation data plots and empirical fit statistics ($N = 15{,}000$ realizations, Pearson $R^2$, reduced $\chi^2 / \mathrm{dof}$) in Section 8 are numerical experiments rather than mathematical theorems, while the underlying analytical benchmark parameters ($\mu_\alpha = 1$, $\sigma_\alpha = 2$, $\sigma = 0.5$, allowed set $\{-2, 0, 2, 4\}$, internal forbidden modes $\{-1, 1, 3\}$) are formalized in `UniversalScaling.lean`.
- **Note**: Section 7.1 (`CT_11.tex`, Eq. (20), lines 379–384) asserts that every continuous bias distribution yields $\langle a_\ell(r) \rangle = 0$ by applying the integer Kronecker delta $\delta_{\alpha,\ell}$ to non-integer $\alpha \in \mathbb{R}$. See `## Formalization Notes` for details and the formal counterexample in `ContinuousBias.lean`.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Netzer Moriya, *"Quantized Orbital Angular Momentum from Discrete Chaotic Phase Surfaces"*, `arXiv:2507.10229v1` (`CT_11.tex`).

### 1. Non-Vanishing Ensemble OAM Amplitude for Continuous Bias Distributions (Section 7.1, Eq. (20), lines 379–384)

- **Source location**: `CT_11.tex`, Section 7.1 (*Why Continuous Models Fail*), Eq. (20) (lines 379–381) and following conclusion (line 384).
- **Source statement**: For a continuous random variable $\alpha$ with probability density $p(\alpha)$ in $\phi(r,\theta) = \alpha\theta + \delta(r,\theta)$, the paper writes
  $$\langle a_\ell(r) \rangle = E_0 e^{-\sigma^2/2} \int p(\alpha) \delta_{\alpha,\ell}\, d\alpha = 0$$
  and concludes that continuous bias models cannot generate non-zero ensemble OAM regardless of distribution shape.
- **Note**: The azimuthal integral $\frac{1}{2\pi}\int_0^{2\pi} e^{i(\alpha - \ell)\theta}\, d\theta$ equals the Kronecker delta $\delta_{\alpha,\ell}$ only when $\alpha \in \mathbb{Z}$. For non-integer $\alpha \in \mathbb{R} \setminus \mathbb{Z}$, the phase $\alpha\theta$ has a non-integer winding jump across $\theta = 0 \equiv 2\pi$, so the exact azimuthal overlap kernel is
  $$K_\ell(\alpha) = \frac{1}{2\pi}\int_0^{2\pi} e^{i(\alpha - \ell)\theta}\, d\theta = \frac{e^{2\pi i(\alpha - \ell)} - 1}{2\pi i(\alpha - \ell)} \ne 0.$$
  Consequently, although an atomless distribution assigns measure zero to the singleton $\{\ell\}$, the integral $\int_{\mathbb{R}} K_\ell(\alpha)\, d\mu_\alpha(\alpha)$ over $\mathbb{R} \setminus \{\ell\}$ does not vanish in general.
- **Formal counterexample & repair (`Papers/arxiv_2507_10229/ContinuousBias.lean`)**:
  - `Papers.arxiv_2507_10229.continuousBiasKernel_eq_div_of_ne` and `Papers.arxiv_2507_10229.continuousBiasKernel_ne_zero_of_not_int` establish the exact kernel and its non-vanishing for $\alpha \notin \mathbb{Z}$.
  - `Papers.arxiv_2507_10229.continuousBias_uniformUnit_im_pos` and `Papers.arxiv_2507_10229.continuousBias_uniformUnit_ne_zero` instantiate the atomless continuous uniform probability distribution $P = \mathrm{Unif}(0, 1]$ (`uniformUnitMeasure`, `uniformUnitMeasure_noAtoms`) with $\delta = 0$ ($v = 0$), $E_0 = 1$, $\ell = 0$, $r = 0$, proving $\mathrm{Im}\langle a_0(0)\rangle > 0$ and $\langle a_0(0)\rangle \ne 0$.
  - `Papers.arxiv_2507_10229.ensembleOamAmplitude_continuousBias` gives the exact representation $\langle a_\ell(r) \rangle = E_0 e^{-v/2} \int_\Omega K_\ell(\alpha(\omega))\, dP(\omega)$, and `Papers.arxiv_2507_10229.continuousBias_gaussian_suppression` proves asymptotic suppression in the wide-distribution limit $v_\alpha \to \infty$ for $\alpha \sim \mathcal{N}(\mu_\alpha, v_\alpha)$.

## Source & Attribution

- **Title**: *Quantized Orbital Angular Momentum from Discrete Chaotic Phase Surfaces*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2025 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10229 (`arXiv:2507.10229v1`); arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
