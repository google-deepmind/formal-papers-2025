# Large-Time Behavior of Pressureless Euler–Poisson Equations with Background States

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Young-Pil Choi, Dong-ha Kim, Dowan Koo, and Eitan Tadmor
- **Title**: *Large-time behavior of pressureless Euler--Poisson equations with background states*
- **Source**: `arXiv:2506.07812v1` (`CKKT_EP_Large-Time_v2.tex`)

## Source & Attribution

- **Title**: *Large-time behavior of pressureless Euler--Poisson equations with background states*
- **Author(s)**: Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor
- **Copyright**: Copyright © 2025 Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07812 (`arXiv:2506.07812v1`); DOI: https://doi.org/10.1016/j.physd.2025.134979; Physica D: Nonlinear Phenomena 483 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and main theorems of
`arXiv:2506.07812v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No custom axioms, imported megatheorems, or open-conjecture hypotheses are used, and no sections of
the compiled paper are omitted.

The periodic spatial domain $\mathbb{T} = [-1/2, 1/2)$ of unit length is modeled on Mathlib's
canonical quotient circle `UnitAddCircle = ℝ / ℤ` equipped with normalized Haar measure of total
mass $1$, building directly on shared `PaperLib` infrastructure:

- `PaperLib.Analysis.Sobolev.TorusSpacetimeCalculus` (`UnitAddCircle.spaceTimeLift`,
  `UnitAddCircle.spaceDeriv`, `UnitAddCircle.timeDeriv`, `UnitAddCircle.torusLInfNorm`, Clairaut
  mixed partials, circle integration by parts, and 1D Sobolev/Poincaré inequalities),
- `PaperLib.Analysis.Sobolev.VerticalAverageOscillation` (`VerticalOscillation.circleDeriv`),
- `PaperLib.Analysis.ODE.NonautonomousFlow` (`ODE.nonautFlowGlobal`, `ODE.nonautFlow`), and
- `PaperLib.Analysis.PDE.MaxwellBoltzmannPotential` (`TauCeti.PDE.maxwellBoltzmannU`).

Classical solutions $(\rho, u, \phi)$ on $[0, \infty) \times \mathbb{T}$ are represented as
genuine real-valued spacetime fields satisfying pointwise differentiability, spatial $C^2$ elliptic
regularity, and the Euler–Poisson partial differential equations on $(0, \infty) \times \mathbb{T}$
with continuous extension to $t = 0$. In Theorem 1.1(2),
`Papers.arxiv_2506_07812.general_exponential_convergence_param_indep` establishes a prefactor
$C_2$ depending only on $(C_1, \rho_\pm, M, c_\pm, \|u_0\|_{L^1(\mathbb{T})})$ (independent of $\nu$,
$r_1$, and $\bar{c}$) and a decay rate $r_2$ depending only on $(r_1, \nu, \bar{c})$, while
`Papers.arxiv_2506_07812.generalDecayConst2` and
`Papers.arxiv_2506_07812.generalDecayRate2` provide constructive formulas used in the cold-ion
application. In Proposition 3.1, taking $\kappa = (\lambda / 2) e^{-3A}$
(`Papers.arxiv_2506_07812.coldIonKappa`) bounds all three free-energy components uniformly for
every initial potential amplitude $A = \sqrt{2\mathcal{E}(0)} \ge 0$
(`Papers.arxiv_2506_07812.coldIonKappa_le_min_coeffs`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Shared predicates, norms, and Lyapunov functionals | `Papers/arxiv_2506_07812/Defs.lean` | `Papers.arxiv_2506_07812.IsClassicalEulerPoisson`, `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson`, `Papers.arxiv_2506_07812.HasDensityVelBounds`, `Papers.arxiv_2506_07812.HasBackgroundBounds`, `Papers.arxiv_2506_07812.generalQuantNorm5`, `Papers.arxiv_2506_07812.coldIonQuantNorm6`, `Papers.arxiv_2506_07812.IsPhasePlaneSol`, `Papers.arxiv_2506_07812.phaseLyapunov`, `Papers.arxiv_2506_07812.coldIonFreeEnergy`, `Papers.arxiv_2506_07812.coldIonCross` |
| Section 1: Systems `(1.1)`–`(1.4)` and `(1.9)`–`(1.10)`, neutrality, conservation laws, and uniform bounds | `Papers/arxiv_2506_07812/System.lean` | `Papers.arxiv_2506_07812.IsClassicalEulerPoisson.of_pos_time`, `Papers.arxiv_2506_07812.IsClassicalEulerPoisson.neutrality`, `Papers.arxiv_2506_07812.IsClassicalEulerPoisson.mass_conserved`, `Papers.arxiv_2506_07812.IsClassicalEulerPoisson.mean_velocity_eq`, `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson.exp_phi_neutrality`, `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson.timeDeriv_poisson`, `Papers.arxiv_2506_07812.hasDensityVelBounds_iff_eLpNorm`, `Papers.arxiv_2506_07812.isClassicalColdIonEulerPoisson_dampedConst` |
| Section 2: Phase-plane ODE `(2.2)` and Lemma 2.1 | `Papers/arxiv_2506_07812/PhasePlane.lean` | `Papers.arxiv_2506_07812.phaseLambda`, `Papers.arxiv_2506_07812.phaseLyapunovDeriv_le`, `Papers.arxiv_2506_07812.exp_gronwall_of_hasDerivAt`, `Papers.arxiv_2506_07812.phase_asymptotic_decay_param_indep`, `Papers.arxiv_2506_07812.phase_asymptotic_decay`, `Papers.arxiv_2506_07812.phase_exponential_decay_param_indep`, `Papers.arxiv_2506_07812.phase_exponential_decay`, `Papers.arxiv_2506_07812.phasePlane_nonconst_witness` |
| Section 1.1 & Section 2.1: Characteristic reduction `(2.1)`–`(2.2)` and Theorem 1.1 | `Papers/arxiv_2506_07812/GeneralBackground.lean` | `Papers.arxiv_2506_07812.charCurve`, `Papers.arxiv_2506_07812.charCurve_backward_hit`, `Papers.arxiv_2506_07812.lagrS`, `Papers.arxiv_2506_07812.lagrW`, `Papers.arxiv_2506_07812.isPhasePlaneSol_lagr`, `Papers.arxiv_2506_07812.torusLInfNorm_u_le`, `Papers.arxiv_2506_07812.general_asymptotic_convergence`, `Papers.arxiv_2506_07812.general_exponential_convergence_uniform`, `Papers.arxiv_2506_07812.general_exponential_convergence_param_indep`, `Papers.arxiv_2506_07812.general_exponential_convergence`, `Papers.arxiv_2506_07812.general_nonconst_witness`, `Papers.arxiv_2506_07812.erratum_line705_counterexample` |
| Section 3.1: Cold-ion free energy dissipation `(3.1)` and Proposition 3.1 | `Papers/arxiv_2506_07812/EnergyEstimate.lean` | `Papers.arxiv_2506_07812.hasDerivAt_coldIonFreeEnergy`, `Papers.arxiv_2506_07812.abs_phi_le_sqrt_two_energy`, `Papers.arxiv_2506_07812.integral_maxwellBoltzmannU_phi_le`, `Papers.arxiv_2506_07812.coldIon_energy_exponential_decay_explicit`, `Papers.arxiv_2506_07812.coldIon_energy_exponential_decay`, `Papers.arxiv_2506_07812.exists_coldIon_dampedConst_decay_witness` |
| Section 1.2 & Section 3.2: Cold plasma ion Theorem 1.4 | `Papers/arxiv_2506_07812/ColdIon.lean` | `Papers.arxiv_2506_07812.hasBackgroundBounds_exp_phi`, `Papers.arxiv_2506_07812.torusLInfNorm_exp_phi_sub_one_exp_decay`, `Papers.arxiv_2506_07812.integral_abs_u0_le_sqrt_energy`, `Papers.arxiv_2506_07812.coldIon_exponential_convergence_explicit`, `Papers.arxiv_2506_07812.coldIon_exponential_convergence`, `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson.exists_exponential_convergence`, `Papers.arxiv_2506_07812.coldIon_dampedConst_convergence_witness` |

## Formalization Notes

- **Mean-velocity absolute value in the $L^2(\mathbb{T})$ velocity bound (`CKKT_EP_Large-Time_v2.tex:705`, `arXiv:2506.07812v1`)**: In the proof of Theorem 1.1, setting $m(t) := \int_{\mathbb{T}} u(t, x)\,\mathrm{d}x$, the intermediate decomposition writes $\|u\|_{L^2(\mathbb{T})} \le \|u - m(t)\|_{L^2(\mathbb{T})} + m(t)$ without absolute values around $m(t)$. Because $\|m(t)\|_{L^2(\mathbb{T})} = \lvert m(t)\rvert$ on $\mathbb{T}$, whenever the initial mean velocity $m(0) = \int_{\mathbb{T}} u_0(x)\,\mathrm{d}x$ is negative, $m(t) = m(0)e^{-\nu t} < 0$ for all $t \ge 0$; for instance, on the global classical solution $\rho(t, x) = 1$, $u(t, x) = -e^{-t}$, $\phi(t, x) = 0$, $c(t, x) = 1$ with $\nu = k = 1$, $\|u(t)\|_{L^2(\mathbb{T})} = e^{-t} > 0$ while $\|u(t) - m(t)\|_{L^2(\mathbb{T})} + m(t) = -e^{-t} < 0$ for every $t \ge 0$. The formalization refutes the un-absoluted inequality on this global classical solution and proves the repaired estimate $\|u\|_{L^2(\mathbb{T})} \le \|u - m(t)\|_{L^2(\mathbb{T})} + \lvert m(t)\rvert$ in `Papers.arxiv_2506_07812.erratum_line705_counterexample`, using $\lvert m(t)\rvert \le \|u_0\|_{L^1(\mathbb{T})} e^{-\nu t}$ (`Papers.arxiv_2506_07812.IsClassicalEulerPoisson.abs_mean_velocity_le` and `Papers.arxiv_2506_07812.torusLInfNorm_u_le`) to establish Theorem 1.1 (`Papers.arxiv_2506_07812.general_asymptotic_convergence` and `Papers.arxiv_2506_07812.general_exponential_convergence`) without modification.
- **Cold-ion free-energy dissipation coefficient $\kappa$ in Proposition 3.1 (`EnergyEstimate.lean`)**: In the proof of Proposition 3.1, the three dissipation coefficients for the kinetic, electric, and entropy terms in $\frac{\mathrm{d}}{\mathrm{d}t}(\mathcal{E}(t) + \lambda\mathcal{C}(t))$ are $2\nu - \Lambda\lambda \ge \nu$, $\lambda / 2$, and $\lambda e^{-3A}$ (with $A = \sqrt{2\mathcal{E}(0)}$). The manuscript sets $\kappa := \min\{\nu, \lambda e^{-3A}\} = \lambda e^{-3A}$, which exceeds the electric-energy coefficient $\lambda / 2$ whenever $A < (\ln 2) / 3$. To close the Gronwall bound uniformly for all initial free energies $\mathcal{E}(0) \ge 0$, the formalization defines `Papers.arxiv_2506_07812.coldIonKappa` as $\kappa = (\lambda / 2) e^{-3A}$ and verifies $\kappa \le \min(\nu, \lambda / 2, \lambda e^{-3A})$ in `Papers.arxiv_2506_07812.coldIonKappa_le_min_coeffs`, establishing Proposition 3.1 (`Papers.arxiv_2506_07812.coldIon_energy_exponential_decay_explicit` and `Papers.arxiv_2506_07812.coldIon_energy_exponential_decay`) without altering its statement.
