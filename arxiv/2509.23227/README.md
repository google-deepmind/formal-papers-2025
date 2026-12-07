# Global energy minimizers for a diffusion-aggregation model on sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Global energy minimizers for a diffusion-aggregation model on sphere*
by Razvan C. Fetecau, Hansol Park, and Vishnu Vaidya (`arXiv:2509.23227`).

## Source & Attribution

- **Title**: *Global energy minimizers for a diffusion-aggregation model on sphere*
- **Author(s)**: Razvan C Fetecau, Hansol Park, Vishnu Vaidya
- **Copyright**: Copyright © 2026 Razvan C Fetecau, Hansol Park, Vishnu Vaidya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23227 (`arXiv:2509.23227v1`); DOI: https://doi.org/10.1088/1361-6544/ae6961; Nonlinearity (Rank #70)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, auxiliary identities, variational stability characterizations, bifurcation branches,
and global energy minimizer classifications of `arXiv:2509.23227` across all three nonlinear
diffusion regimes — subquadratic ($1 < m < 2$, $d \ge 1$), quadratic ($m = 2$, $d \ge 1$), and
superquadratic ($m > 2$, $d = 2$) — are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms.

Section 4.4 and Figures 1–8 present numerical computations and
plots illustrating the theoretical branches and critical thresholds for sample parameters
($m \in \{1.5, 2, 3\}$, $d = 2$); those visualizations serve as illustrations of the proved
analytical statements rather than separate formal mathematical claims.

## Module Architecture

Every declaration belongs to `namespace Papers.arxiv_2509_23227` and is exported through
`Papers/arxiv_2509_23227.lean`:

| Module | Mathematical Role |
|:--- |:--- |
| `Defs.lean` | Core carriers (`AmbientSpace`, `UnitSphere`, `sphereMeasure`), free energy, center of mass, equilibrium/stability predicates, critical thresholds `kappa1`/`kappa2`/`kappa3`, transition maps `transitionH`/`transitionF`, and canonical profiles |
| `SphereZonal.lean` | Surface area identities, spherical caps, orthogonal invariance, zonal integration formulas, and spherical trigonometric moments |
| `AppendixD.lean` | Beta-Gamma evaluations, continuity/positivity of `transitionH`, $\eta \to -\infty$ binomial asymptotics ($\lim_{\eta \to -\infty} H(\eta) = \kappa_1^{-1}$), closed-form Gamma formula for $\kappa_2$, and $\lim_{m \to 1^+} \kappa_2 = \infty$ |
| `AppendixAB.lean` | Hyperbolic Cayley sign analysis of `functionalH`, monotonicity trichotomy of `transitionH`, strict ordering of $\kappa_1$ and $\kappa_2$, and $(g_1 g_2)'$ ODE identities |
| `AppendixC.lean` | Rescaled spherical-cap moments, integration-by-parts identities, monotonicity of `transitionF` for $1 < m < 2$, and $(\bar{g}_1 \bar{g}_2)'$ ODE identities |
| `UniformStability.lean` | Center-of-mass reformulation of free energy, first/second variation at $\rho_{\mathrm{uni}}$, sharp Rayleigh-quotient minimization, linear/Onsager consistency, and stability thresholds at $\kappa_1$ |
| `CanonicalProfiles.lean` | Radon-Nikodym bridges on $\mathbb{S}^d$, $\|c_\rho\| < 1$, KKT-to-zonal reduction, Boltzmann vs. strict support contrast, moment/energy equations, and fixed-moment canonical profiles |
| `CriticalPoints.lean` | Density- and measure-level global minimizers, rotational symmetry, directional convex-combination first variation, full KKT equilibrium equivalence, and moment-constrained Bregman lower bound |
| `ReducedEnergy.lean` | One-dimensional reduced energy `reducedEnergy` on $[0, 1)$, continuity, coercivity as $s \to 1^-$, envelope derivative $E_{\mathrm{red}}'(s) = s(\kappa_{\mathrm{eff}}(s) - \kappa)$, and global minimizer reduction to equilibria |
| `SubquadraticMinimizers.lean` | Subquadratic ($1 < m < 2$, $d \ge 1$) full-support and cap-supported inverse branches, bifurcation from $\rho_{\mathrm{uni}}$, global minimizers, and general $m > 1$ sign extension |
| `QuadraticMinimizers.lean` | Quadratic ($m = 2$, $d \ge 1$) closed-form formulas, transition degeneracy $\kappa_2 = \kappa_1$, equilibrium classification, degenerate bifurcation limit, and global minimizers |
| `SuperquadraticAnalysis.lean` | Exact $d = 2$ moment evaluations, turning point $\bar{\phi}(m)$ and unimodality of `transitionF`, $\kappa_3 < \kappa_2 < \kappa_1$, multi-branch inverses `phiBranch1`/`phiBranch2`/`etaBranch`, and energy-weight monotonicity for $m > 2$ |
| `SuperquadraticEquilibria.lean` | Section 6.1 ($m > 2, d = 2$): unimodality lemma, threshold $\kappa_3$, branches $\rho_{\kappa,1}$ and $\rho_{\kappa,2}$, uniform limit at $\kappa_1^-$, weak Dirac concentration as $\kappa \to \infty$, and equilibrium classification |
| `SuperquadraticMinimizers.lean` | Section 6.2 ($m > 2, d = 2$): monotonicity of $E[\rho_{\mathrm{uni}}] - E[\rho_{\kappa,1}]$ and $E[\rho_{\kappa,2}] - E[\rho_{\kappa,1}]$, strict ordering $E[\rho_{\kappa,1}] < E[\rho_{\kappa,2}]$ on $(\kappa_3, \kappa_1)$, fourth threshold $\kappa_c \in (\kappa_3, \kappa_1)$, and density-/measure-level global minimizers |

## Main Source Correspondence

- **Section 2**: `isProbDensity_rnDeriv_of_absolutelyContinuous`,
  `freeEnergy_eq_entropy_sub_centerOfMass_sq`, `isEquilibrium_iff_exists_kkt`,
  `support_csProfile_ssubset_univ`, `support_boltzmann_eq_univ`.
- **Section 3**: `sInf_calF` / `iInf_extCalF`,
  `calF_ge_of_linear_secondVar_nonneg`,
  `isSecondOrderStable_uniformDensity_iff` / `isStrictLInftyLocalMin_uniformDensity` /
  `not_isLInftyLocalMin_uniformDensity_of_gt`,
  `kappa1_one` / `tendsto_kappa1_nhdsGT_one`.
- **Section 4 & Appendices A–D**:
  `deriv_transitionH_neg` / `strictAntiOn_transitionH` / `strictMonoOn_transitionH`, `tendsto_transitionH_atBot` / `inv_lim_transitionH_eq_kappa1`, `tendsto_subquadFsEquil_uniform_nhdsGT_kappa1`, `strictMonoOn_transitionF`, `prop_bif_mg1`,
  `rmk_kappa2`,
  `thm_gminimizers` / `thm_gminimizers_measure`,
  `rmk_calc_extend`.
- **Section 5**: `rmk_kappa1_m2`,
  `prop_bif_m2`, `tendsto_quadCsEquil_uniform_nhdsGT_kappa1` /
  `quadFsProfile_critical_ne_uniformDensity`,
  `thm_gminimizers_m2` / `thm_gminimizers_m2_measure`.
- **Section 6**: `lem_F_monotone_mg2`,
  `rmk_kappa3`, `prop_bif_mg2`,
  `thm_gminimizers_mg2` / `thm_gminimizers_mg2_measure`.
