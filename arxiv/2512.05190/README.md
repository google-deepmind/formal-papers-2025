# Formalization of `arXiv:2512.05190v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farshid Jafarpour, *"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"* (`arXiv:2512.05190v2`; *Phys. Rev. Research* 8, 033082 (2026)), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation*
- **Author(s)**: Farshid Jafarpour
- **Copyright**: Copyright © 2026 Farshid Jafarpour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05190 (`arXiv:2512.05190v2`); DOI: https://doi.org/10.1103/tld7-xr8p; Phys. Rev. Research 8, 033082 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

All mathematical claims, PDE/ODE checks, Laplace-transform identities, small-noise asymptotic expansions, Bellman–Harris moment recursions, compound Poisson–exponential laws, Green's function representations, narrow Gamma specializations, dimensional scalings, and asymmetric-division renewal results in `main.tex` (`arXiv:2512.05190v2`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2512_05190`:

- **Growth dynamics & Bellman–Harris branching**: Section 2's Feller square-root additivity and Itô log-mass asymptotics are formalized via the drift/diffusion coefficients, Gaussian sum laws, and differential identities; the Bellman–Harris moment recursion and compound Poisson–exponential law are formalized on canonical probability measures (`TauCeti.Probability.compoundPoissonMeasure`, `ProbabilityTheory.gammaMeasure`) together with the Laplace-transform and moment derivations from Appendix A.
- **Figures**: The schematic diagram (Fig. 1, `schematic.png`) illustrates the single-cell SDE, conditional division density $f(s_d \mid s_b)$, symmetric partitioning kernel $\pi(r)$, population tree $N_t$, mean-rescaled law $\rho_W(w)$, and snapshot cell-size histogram. The three analytical plots in `arXiv:2512.05190` (`det_size_dist.pdf`, `CSR_size_dist_sigma001.pdf`, `CSR_size_dist_sigma02.pdf`) plot the closed-form densities proved in `DeterministicDivision.lean` and `CellSizeMoments.lean`.
- **Source discrepancy and repair (Section 5)**: In `main.tex:398-405` (Eqs. (53)–(54)), the backward-lineage formula for asymmetric division places a factor of $2$ outside $\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi - F_d^{\mathrm{bck}}(s)$ rather than multiplying $\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi$. `AsymmetricDivision.lean` proves concrete counterexamples to the literal formulas (`asymDetSizeDensity_dirac_half_neg`, `integral_asymDetSizeDensity_eq_zero`, `integral_asymDetSizeDensity_dirac_half_eq_zero`, `asymDetSizeDensity_dirac_half_ne_detGeneralSizeDensity`, `absorbedMassZero_add_integral_asymSizeDensity_eq_zero`, and `asymSizeDensity_dirac_half_neg`, witnessed by `dirac_half_gamma_two_one_valid`) and formalizes the repaired densities (`asymDetSizeDensityRepaired`, `asymSizeDensityRepaired`) together with nonnegativity, symmetric reduction, PDE satisfaction, and total normalization. See [Formalization Notes](#formalization-notes).

## Modules

| Module | Paper sections | Key declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_05190.lean`](Papers/arxiv_2512_05190/) | Umbrella export | Imports all 9 paper submodules |
| [`PopulationGrowth.lean`](Papers/arxiv_2512_05190/PopulationGrowth.lean) | Sec. 1–2 (`eq:intro_feller`, `eq:s_tot`, Eqs. 2, 5–6), Sec. 6 (Eq. 57) | `fellerDrift`, `fellerDiffusion`, `hasLaw_sum_fellerDiffusion_mul_gaussian`, `tendsto_itoLogMassDrift_atTop`, `tendsto_deriv_log_div_atTop`, `criticalShrinkingTimescale`, `fellerIncrement_lt_zero_iff` |
| [`DeterministicDivision.lean`](Papers/arxiv_2512_05190/DeterministicDivision.lean) | Sec. 3.1 (`sec:det_size_dist`, Eqs. 7–12) | `homSol1`, `homSol2`, `detSizeDensity`, `detFlux`, `detSizeDensity_total_mass`, `detSizeDensity_eq_exp_moving_average`, `detMeanSize`, `detVarSize`, `isBigO_detMeanSize_sub`, `isBigO_detVarSize_sub` |
| [`BellmanHarris.lean`](Papers/arxiv_2512_05190/BellmanHarris.lean) | Sec. 3.2 (Eqs. 13–21), Sec. 3.3 (`eq:exp_prefactor`, Eq. 22) | `survivalLaplace`, `genTimeLaplace`, `survivalLaplace_ode`, `divProb_eq`, `absProb_eq`, `kummerM_one_sub_natCast`, `genTimeLaplace_natCast`, `expGrowthPrefactor_eq` |
| [`GenerationTimeAsymptotics.lean`](Papers/arxiv_2512_05190/GenerationTimeAsymptotics.lean) | Sec. 3.2 (`eq:gen_time_mean_var`, Eq. 19), Sec. 6 (Eqs. 55–56) | `genTimeMean`, `genTimeVar`, `genTimeMean_asymptotic`, `genTimeVar_asymptotic`, `tendsto_genTimeCV_div_sigma`, `tendsto_genTimeCV_div_sigma'` |
| [`BellmanHarrisMoments.lean`](Papers/arxiv_2512_05190/BellmanHarrisMoments.lean) | Sec. 3.3 (`eq:mom_rec`, `eq:MRD`, Eqs. 22–26), App. A (Eqs. 60–62) | `expGrowthPrefactor_eq_inv_detMeanSize`, `bellmanHarris_branching_moment_rec`, `bhMomentClosed`, `bhMomentClosed_rec`, `compoundPoissonExpMeasure`, `cgf_id_compoundPoissonExpMeasure`, `integral_pow_compoundPoissonExpMeasure_eq_bhMomentClosed`, `variance_id_compoundPoissonExpMeasure` |
| [`TotalPopulation.lean`](Papers/arxiv_2512_05190/TotalPopulation.lean) | Sec. 3.3 (`eq:tot_pop_mass`, Eqs. 26–31) | `massLaplace`, `massLaplace_pde`, `tendsto_massLaplace_rescaled`, `massDensity`, `massMeasure`, `massMeasure_eq_compoundPoisson`, `massDensity_pde`, `tendsto_rescaledMassDensity_atTop`, `tendsto_massMeasure_real_singleton_zero_atTop` |
| [`CellSizeRegulation.lean`](Papers/arxiv_2512_05190/CellSizeRegulation.lean) | Sec. 4.1–4.2 (Eqs. 32–44), App. B–C (Eqs. 63–67, 70–74) | `symBirthRate`, `symDivRate`, `treeBirthDensity`, `symBirthRate_solves_renewal`, `transportDiffOp_smoothingOp`, `detGeneralSizeDensity`, `expMovingAvg`, `fokkerPlanckSizeOp_expMovingAvg_detGeneralSizeDensity`, `absorbedMassZero_add_integral_expMovingAvg`, `greenIntegral_eq_expMovingAvg`, `fokkerPlanckSizeOp_asympSizeExpansion` |
| [`CellSizeMoments.lean`](Papers/arxiv_2512_05190/CellSizeMoments.lean) | Sec. 1 (`main.tex:91`), Sec. 3 scaling, Sec. 4.2 (Eqs. 45–47), App. B (Eqs. 68–69) | `popSizeMean`, `popSizeVar`, `popSizeMean_detGeneralSizeDensity_isBigO`, `popSizeVar_detGeneralSizeDensity_isBigO`, `absorbedMassZero_eq_green`, `narrowGammaBirthCDF`, `popSizeMean_narrowGamma`, `popSizeVar_narrowGamma`, `dimSizeDensity`, `dimMeanSize_detGeneralSizeDensity_isBigO`, `dimVarSize_detGeneralSizeDensity_isBigO` |
| [`AsymmetricDivision.lean`](Papers/arxiv_2512_05190/AsymmetricDivision.lean) | Sec. 5 (`eq:asym_decomp`, `eq:asym_n(s)_exact`, Eqs. 48–54) | `genTimeLaplace_at_one`, `asymBirthRate_solves_renewal`, `asymDetSizeDensity`, `integral_asymDetSizeDensity_eq_zero`, `asymDetSizeDensity_dirac_half_neg`, `absorbedMassZero_add_integral_asymSizeDensity_eq_zero`, `asymSizeDensity_dirac_half_neg`, `asymDetSizeDensityRepaired`, `asymSizeDensityRepaired`, `asymDetSizeDensityRepaired_nonneg`, `asymDetSizeDensityRepaired_dirac_half`, `fokkerPlanckSizeOp_asymSizeDensityRepaired`, `absorbedMassZero_add_integral_asymSizeDensityRepaired` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2512_05190
```

## Formalization Notes

Reference: Farshid Jafarpour, *"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"*, `arXiv:2512.05190v2` (DOI: `10.1103/tld7-xr8p`, *Phys. Rev. Research* 8, 033082 (2026)), `main.tex`.

### Section 5: Factor-of-2 Placement in the Backward-Lineage Asymmetric Size Distribution

- **Source location**: `main.tex:398-405`, Section 5 (*Partitioning Noise & Asymmetric Division*), Eq. (53) (unlabeled displayed formula for $n_0(s)$) and Eq. (54).
- **Printed statement in `arXiv:2512.05190v2`**:

  $$n_0(s) = \frac{2}{\langle 1/s_d \rangle_{\mathrm{bck}}}\,
    \frac{\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi - F_d^{\mathrm{bck}}(s)}{s^2},$$

  and, for $\sigma > 0$,

  $$n(s) = n_{\mathrm{abs}}\,\delta(s) + \frac{2}{\langle 1/s_d \rangle_{\mathrm{bck}}}
    \int_s^\infty \frac{\langle r\,F_d^{\mathrm{bck}}(s'/r) \rangle_\pi - F_d^{\mathrm{bck}}(s')}{s'^2}\,
    \frac{e^{(s - s')/\sigma^2}}{\sigma^2}\,ds'.$$

- **Discrepancy**: The factor of $2$ appears outside the parenthesized numerator rather than multiplying the first term $\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi$. Because $\pi$ is a probability density supported on $(0, 1)$, changing variables $u = s / r$ for any regular division-size CDF $F_d^{\mathrm{bck}}(s) = \int_0^s f_d^{\mathrm{bck}}(u)\,du$ gives

  $$\int_0^\infty \frac{r\,F_d^{\mathrm{bck}}(s/r)}{s^2}\,ds = \int_0^\infty \frac{F_d^{\mathrm{bck}}(u)}{u^2}\,du = \int_0^\infty \frac{f_d^{\mathrm{bck}}(u)}{u}\,du,$$

  independently of $r \in (0, 1)$, so the unadjusted difference $\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi - F_d^{\mathrm{bck}}(s)$ integrates against $s^{-2}$ to $0$ over $(0, \infty)$ instead of $\langle 1/s_d \rangle_{\mathrm{bck}}$ (and takes negative values when $F_d^{\mathrm{bck}}(s) > \langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi$). Moreover, under symmetric specialization $\pi(r) = \delta(r - \tfrac{1}{2})$, $F_d^{\mathrm{bck}}(s) = F_b(s/2)$, and $\langle 1/s_d \rangle_{\mathrm{bck}} = \frac{1}{2}\langle 1/s_b \rangle_{\mathrm{lin}}$, the literal factor $2/\langle 1/s_d \rangle_{\mathrm{bck}}$ gives $4/\langle 1/s_b \rangle_{\mathrm{lin}}$ multiplying $\tfrac{1}{2} F_b(s) - F_b(s/2)$ rather than recovering Eq. (43).

- **Formalized counterexamples** (in [`Papers/arxiv_2512_05190/AsymmetricDivision.lean`](Papers/arxiv_2512_05190/AsymmetricDivision.lean), proved under standard Lean axioms):
  - `Papers.arxiv_2512_05190.asymDetSizeDensity` and `Papers.arxiv_2512_05190.asymSizeDensity`: literal formalizations of Eqs. (53)–(54).
  - `Papers.arxiv_2512_05190.integral_asymDetSizeDensity_eq_zero`: proves $\int_0^\infty n_0^{\mathrm{lit}}(s)\,ds = 0$ for every probability measure $\pi$ supported almost surely on $(0, 1)$ and every regular CDF $F_d^{\mathrm{bck}}(s) = \int_0^s f_d^{\mathrm{bck}}(u)\,du$ with integrable $f_d^{\mathrm{bck}}$ and $f_d^{\mathrm{bck}}(u)/u$ on $(0, \infty)$.
  - `Papers.arxiv_2512_05190.dirac_half_gamma_two_one_valid`: proves that $\pi = \delta_{1/2}$ (symmetric around $1/2$ and supported on $(0, 1)$) and $\mathrm{Gamma}(2, 1)$ (smooth probability distribution on $(0, \infty)$ with $\langle 1/s_d \rangle_{\mathrm{bck}} = 1$) satisfy all standing and Section 5 hypotheses.
  - `Papers.arxiv_2512_05190.asymDetSizeDensity_dirac_half_neg`: proves `asymDetSizeDensity (Measure.dirac (1 / 2)) (cdf (gammaMeasure 2 1)) 1 4 < 0`.
  - `Papers.arxiv_2512_05190.integral_asymDetSizeDensity_dirac_half_eq_zero`: proves that the same concrete instance integrates to $0$ on $(0, \infty)$.
  - `Papers.arxiv_2512_05190.asymDetSizeDensity_dirac_half_ne_detGeneralSizeDensity`: proves that the literal formula at $\pi = \delta_{1/2}$, $F_d^{\mathrm{bck}}(s) = F_b(s/2)$, $\langle 1/s_d \rangle_{\mathrm{bck}} = \frac{1}{2}\langle 1/s_b \rangle_{\mathrm{lin}}$ differs from `Papers.arxiv_2512_05190.detGeneralSizeDensity` at $s = 4$.
  - `Papers.arxiv_2512_05190.absorbedMassZero_add_integral_asymSizeDensity_eq_zero`: proves that for every $\sigma \ne 0$, Eq. (54) (`asymSizeDensity`) has total mass $n_{\mathrm{abs}} + \int_0^\infty n^{\mathrm{lit}}(s)\,ds = 0$ instead of $1$.
  - `Papers.arxiv_2512_05190.asymSizeDensity_dirac_half_neg`: proves that for every $\sigma > 0$, `asymSizeDensity σ (Measure.dirac (1 / 2)) (cdf (gammaMeasure 2 1)) 1 4 < 0`.

- **Sharp repair**: Moving the factor of $2$ inside the parentheses yields

  $$n_0^{\mathrm{rep}}(s) = \frac{1}{\langle 1/s_d \rangle_{\mathrm{bck}}}\,
    \frac{2\,\langle r\,F_d^{\mathrm{bck}}(s/r) \rangle_\pi - F_d^{\mathrm{bck}}(s)}{s^2},$$

  formalized as `Papers.arxiv_2512_05190.asymDetSizeDensityRepaired`, with $\sigma > 0$ exponential smoothing `Papers.arxiv_2512_05190.asymSizeDensityRepaired`. Under the Section 5 hypotheses ($\pi$ symmetric on $(0, 1)$ with mean $1/2$ and regular $F_d^{\mathrm{bck}}$), the repaired declarations satisfy:
  - nonnegativity (`Papers.arxiv_2512_05190.asymDetSizeDensityRepaired_nonneg`);
  - exact reduction to the symmetric-division formulas (`Papers.arxiv_2512_05190.asymDetSizeDensityRepaired_dirac_half`, `Papers.arxiv_2512_05190.asymSizeDensityRepaired_dirac_half`);
  - the deterministic transport ODE and steady-state Fokker–Planck PDE (`Papers.arxiv_2512_05190.transportDiffOp_asymDetSizeDensityRepaired`, `Papers.arxiv_2512_05190.fokkerPlanckSizeOp_asymSizeDensityRepaired`);
  - total normalization $\int_0^\infty n_0^{\mathrm{rep}}(s)\,ds = 1$ and $n_{\mathrm{abs}} + \int_0^\infty n^{\mathrm{rep}}(s)\,ds = 1$ (`Papers.arxiv_2512_05190.integral_asymDetSizeDensityRepaired_Ioi`, `Papers.arxiv_2512_05190.absorbedMassZero_add_integral_asymSizeDensityRepaired`).
