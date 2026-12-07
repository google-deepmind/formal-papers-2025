# Formalization of `arXiv:2512.15118v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all mathematical definitions, analytical arguments, equilibria, bifurcation thresholds, stochastic well-posedness/positivity/boundedness theorems, and Euler–Maruyama discretization results from `arXiv:2512.15118v1`, carried out strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of `main.tex` (*Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian Influenza Dynamics in Dairy Cattle*, Parul Tiwari, Malavika Smitha, Hammed Olawale Fatoyinbo, `arXiv:2512.15118v1`). Each discrepancy is accompanied by a compiling counterexample theorem under the paper's standing parameter assumptions and a verified amended formulation.

---

### 1. Omitted $S^* = \Lambda/\mu$ Factor in the Displayed Formula Eq. (6) (`main.tex:438–448`)

#### Compiled source location
- `main.tex` (`arXiv:2512.15118v1`), Section 3.2.2, Eq. (6) (`main.tex:438–448`).

#### Note
The paper computes the disease-free equilibrium $\mathrm{DFE} = (S^*, 0, 0, 0, 0, 0)$ with $S^* = \Lambda/\mu$ (`main.tex:387–390`), forms the linearized new-infection matrix $F$ with entry $F_{0,3} = \beta_B S^* / K$ (`main.tex:399`), defines $\mathcal{R}_0 = \rho(F V^{-1})$ (`main.tex:421`), and explains in the prose immediately following Eq. (6) (`main.tex:475`) that environmental virus produces new infections at a rate proportional to $\beta_B S^* / (K\varepsilon)$. However, the displayed formula Eq. (6) (`main.tex:443`) writes $\frac{\beta_B}{K\,\varepsilon}$ instead of $\frac{\beta_B S^*}{K\,\varepsilon} = \frac{\beta_B (\Lambda/\mu)}{K\,\varepsilon}$.

In addition, the endemic equilibrium scalar equation Eq. (20) (`main.tex:608–610`) matches the condition $1 < \mathcal{R}_0$ at $E^{**} \to 0^+$ if and only if the $S^* = \Lambda/\mu$ factor is present in $\mathcal{R}_0$: on parameter sets where the omitted-factor expression (`printedR0`) is strictly below $1$ while $\rho(FV^{-1}) > 1$, a unique strictly positive endemic equilibrium exists despite Eq. (6) giving a value below $1$.

#### Compiling counterexamples
1. **`Papers.arxiv_2512_15118.printedR0_baselineRates_ne_spectralRadius`** (`BasicReproductionNumber.lean`): On the baseline Table 2 parameters `baselineRates` (where all parameters are strictly positive, $0 < \nu < 1$, and $S^* = \Lambda/\mu = 3000$), `printedR0 baselineRates` is strictly distinct from `(spectralRadius ℂ (ngmComplex baselineRates)).toReal`.
2. **`Papers.arxiv_2512_15118.exists_printedR0_lt_one_and_endemicEquilibrium`** (`EndemicEquilibrium.lean`): On `envDrivenRates := { baselineRates with betaB := 5 / 1000 }`, every model rate and noise intensity is strictly positive with $0 < \nu < 1$, `printedR0 envDrivenRates < 1` (specifically $\approx 0.0475 < 1$), yet `1 < basicReprodNum envDrivenRates` ($\approx 1.4586 > 1$) and the ODE system admits a unique endemic equilibrium with all six compartments strictly positive.

#### Repaired formalization
- `Papers.arxiv_2512_15118.basicReprodNum` includes the factor `p.Lambda / p.mu` in the environmental term and equals `(spectralRadius ℂ (ngmComplex p)).toReal` for all `NonnegRates p` (`spectralRadius_ngmComplex`).
- `Papers.arxiv_2512_15118.printedR0_eq_basicReprodNum_of_unit_dfe` proves that the printed expression agrees with $\rho(F V^{-1})$ when $S^* = \Lambda/\mu = 1$.
- `Papers.arxiv_2512_15118.existsUnique_endemicEquilibrium_iff` proves that an endemic equilibrium exists (and is unique) if and only if $1 < \mathrm{basicReprodNum}\; p$.

---

### 2. Omitted Asymptomatic Disease-Induced Mortality Term $-d I_{a,t}$ in the Host Sum Drift (`main.tex:346, 351`)

#### Compiled source location
- `main.tex` (`arXiv:2512.15118v1`), Section 3.1.2, lines 346 and 351.

#### Note
Both the deterministic system Eq. (1) (`main.tex:166`), Figure 1 (`main.tex:217`), the stochastic system Eq. (3) (`main.tex:279`), and the endemic equation Eq. (10) (`main.tex:487`) include the disease-induced mortality term $-d I_a$ in the $I_a$ equation as well as $-d I_s$ in the $I_s$ equation. When summing the five host equations for $N_t = S_t + E_t + I_{s,t} + I_{a,t} + R_t$, `main.tex:346` writes the drift as $\Lambda - \mu N_t - d I_{s,t}$ and `main.tex:351` writes $\frac{d}{dt}\mathbb{E}[N_t] = \Lambda - \mu \mathbb{E}[N_t] - d \mathbb{E}[I_{s,t}]$, omitting $-d I_{a,t}$ and $-d \mathbb{E}[I_{a,t}]$.

Because $d \ge 0$ and $I_{s,t}, I_{a,t} \ge 0$ almost surely on the nonnegative orthant, the subsequent differential inequality $\frac{d}{dt}\mathbb{E}[N_t] \le \Lambda - \mu \mathbb{E}[N_t]$ (`main.tex:352`) and all resulting upper bounds remain completely valid.

#### Compiling counterexamples
1. **`Papers.arxiv_2512_15118.exists_baselineRates_host_drift_ne_symptomatic_only`** (`DeterministicSystem.lean`): Exhibits an explicit nonnegative state on `baselineRates` where the exact sum of the five host drift coordinates equals $\Lambda - \mu N - d(I_s + I_a)$ and is strictly smaller than $\Lambda - \mu N - d I_s$, while remaining $\le \Lambda - \mu N$.
2. **`Papers.arxiv_2512_15118.exists_baselineRates_sde_host_drift_ne_symptomatic_only`** (`StochasticBoundedness.lean`): Constructs the unique strictly positive global strong SDE solution on `baselineRates` and proves that for all $t \ge 0$ almost surely, the exact host-sum Itô drift $\Lambda - \mu N_t - d(I_{s,t} + I_{a,t})$ is strictly smaller than $\Lambda - \mu N_t - d I_{s,t}$ while satisfying $\le \Lambda - \mu N_t$.

#### Repaired formalization
- `Papers.arxiv_2512_15118.hasDerivWithinAt_totalPop_of_isOdeSolution` and `hasDerivAt_totalPop_of_isOdeSolution` (`DeterministicSystem.lean`) state the exact total host ODE balance $\frac{d}{dt}N(t) = \Lambda - \mu N(t) - d(I_s(t) + I_a(t))$.
- `Papers.arxiv_2512_15118.isMultiLocalItoProcess_totalPop` (`StochasticBoundedness.lean`) states the exact total host Itô SDE with drift $\Lambda - \mu N_t - d(I_{s,t} + I_{a,t})$, from which the variation-of-constants expectation bound `integral_totalPop_le_of_isStrongSDESolution` is proved.

---

### 3. Omitted Asymptomatic Noise Intensity $\sigma_a$ in Table 2 (`main.tex:661–700`)

#### Compiled source location
- `main.tex` (`arXiv:2512.15118v1`), Section 4, Table 2 (`main.tex:661–700`), and Section 4.2 (`main.tex:777`).

#### Note
Both Eq. (2) (`main.tex:229`) and Eq. (3) (`main.tex:270`) include five independent multiplicative noise intensities $(\sigma_S, \sigma_e, \sigma_s, \sigma_a, \sigma_B)$, and Section 4.2 (`main.tex:777`) tests the baseline moderate noise intensity $\sigma_k = 0.050$ uniformly across $k = S, E, I_a, I_s$. However, Table 2 (`main.tex:661–700`) prints $\sigma_s = 0.05$, $\sigma_S = 0.05$, $\sigma_e = 0.05$, and $\sigma_B = 0.05$ while omitting the entry for $\sigma_a$.

#### Formalized convention
- `Papers.arxiv_2512_15118.baselineRates` (`Model.lean`) sets `sigmaIa := 5 / 100` to match the uniform baseline noise intensity $0.05$ printed for every other compartment in Table 2 and used in Section 4.2 (`main.tex:777`). All general model, well-posedness, positivity, boundedness, and discretization theorems quantify over arbitrary `EpidemiologicalRates` / `NonnegRates p`, leaving `sigmaIa` unrestricted.

---

### Clarification Note (Non-Formalization Note Consistency)

- Table 1 (`main.tex:258`) describes $d$ in prose as "Disease-induced mortality rate in symptomatic cattle", whereas every mathematical equation and diagram in the paper (Eq. (1), Figure 1, Eq. (3), Eq. (10)) applies $d$ symmetrically to both $I_s$ and $I_a$. Consistent with all model equations and diagrams, our formalization applies $d$ to both $I_s$ and $I_a$.

## Source & Attribution

- **Title**: *Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian Influenza Dynamics in Dairy Cattle*
- **Author(s)**: Parul Tiwari, Malavika Smitha, Hammed Olawale Fatoyinbo
- **Copyright**: Copyright © 2025 Parul Tiwari, Malavika Smitha, Hammed Olawale Fatoyinbo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15118 (`arXiv:2512.15118v1`, version formalized: `arXiv:2512.15118v1`, 2025-12-17); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**:
  - Six-compartment state $(S, E, I_s, I_a, R, B)$ on `EuclideanSpace ℝ (Fin 6)`, nonnegative orthant `ODE.nonnegOrthant (Fin 6)`, and invariant/truncation boxes `ODE.boxCube (Fin 6)`.
  - General filtered probability spaces $(\Omega, m\Omega, \mathcal{F}, P)$ driven by five independent pre-Brownian motions `IsFilteredIndepPreBrownian ℱ B P` with a.s. continuous sample paths and general $\mathcal{F}_0$-measurable initial states `X₀`, using `IsFilteredMultiItoProcess` and `ProbabilityTheory.IsStrongSDESolution` (together with concrete baseline/endemic witnesses on canonical 5D Wiener space `MultiWienerSpace (Fin 5)`, `multiWienerMeasure (Fin 5)`, and `multiWienerFiltration (Fin 5)`).
  - Next-generation spectral radius via `spectralRadius ℂ` over `Matrix (Fin 4) (Fin 4) ℂ`.
  - Discrete stochastic scheme via `ProbabilityTheory.eulerMaruyamaStep`.
- **Non-theorem empirical content in Section 4**:
  - The formalization models the baseline Table 2 parameters (`baselineRates`), a concrete supercritical endemic regime (`endemicRates`, setting $\beta_a = 1/2$ with $\mathcal{R}_0 \approx 3.9858 > 1$, since `main.tex:712` reports $\mathcal{R}_0 = 3.1945$ for an increased $\beta_a$ simulation without printing that specific $\beta_a$ value), the five-Brownian Euler–Maruyama discretization (`EulerMaruyamaScheme`), and all analytical monotonicity/antitonicity signs of $\mathcal{R}_0$ referenced in the PRCC discussion (`BasicReproductionNumber`).
  - Empirical sample-path plots, Monte Carlo LHS/PRCC bar charts (`DFEa.pdf`, `EE.pdf`, `sensitivity_hammed.png`, `beta_a07.pdf`, `beta_a009.pdf`, `gamma_04.pdf`, `gamma_005.pdf`, `S_varySigma.pdf`, `Ia_varySigma.pdf`, `Is_varySigma.pdf`), and qualitative biological/policy prose in Sections 1, 5, and 6 are outside the scope of mathematical theorems.
  - Uncompiled material inside `\begin{comment}...\end{comment}` blocks (`main.tex:450–472, 842–937`) is excluded from the formalized source.

## Module Architecture & Source Correspondence

All paper declarations live in `namespace Papers.arxiv_2512_15118` under [`Papers/arxiv_2512_15118/`](Papers/arxiv_2512_15118/):

| Module | Source Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2512_15118/Model.lean) | Section 2 (Eq. (1), Fig. 1, Eq. (2), Eq. (3), Table 1, Table 2, Section 3.1.1 local Lipschitz claim) | `EpidemiologicalRates`, `NonnegRates`, `totalPop`, `forceOfInfection`, `odeDrift`, `sdeDiff`, `truncatedOdeDrift`, `truncatedSdeDiff`, `lipschitzWith_truncatedOdeDrift`, `lipschitzWith_truncatedSdeDiff`, `baselineRates`, `endemicRates` |
| [`DeterministicSystem.lean`](Papers/arxiv_2512_15118/DeterministicSystem.lean) | Section 2 & Section 3.1 (Eq. (1), lines 161–175, 335–337, 341–374) | `IsOdeSolution`, `existsUnique_isOdeSolution`, `coord_pos_of_isOdeSolution`, `recovered_eq_of_isOdeSolution`, `hasDerivAt_totalPop_of_isOdeSolution`, `totalPop_le_of_isOdeSolution`, `envLoad_le_of_isOdeSolution`, `norm_le_of_isOdeSolution`, `exists_baselineRates_host_drift_ne_symptomatic_only` |
| [`BasicReproductionNumber.lean`](Papers/arxiv_2512_15118/BasicReproductionNumber.lean) | Section 3.2.1–3.2.2 (DFE & $\mathcal{R}_0$, lines 378–448, 474–476) & Section 4.1 ($\mathcal{R}_0$ sensitivity, lines 724–732) | `dfeState`, `eq_dfeState_iff`, `sdeDiff_dfeState_infected_eq_zero`, `hasFDerivAt_infectedDrift_dfeState`, `newInfectionMatrix`, `transitionMatrix`, `transitionMatrixInv`, `ngmMatrix`, `basicReprodNum`, `spectrum_ngmComplex`, `spectralRadius_ngmComplex`, `printedR0`, `printedR0_baselineRates_ne_spectralRadius`, `basicReprodNum_strictMono_*`, `basicReprodNum_strictAnti_*`, `basicReprodNum_lt_iff_nu` |
| [`EndemicEquilibrium.lean`](Papers/arxiv_2512_15118/EndemicEquilibrium.lean) | Section 3.2.3 (Eqs. (7)–(20), lines 478–631) | `alphaS`, `alphaA`, `rhoEE`, `zetaEE`, `cEE`, `directCoeff`, `envCoeff`, `endemicLambda`, `endemicS`, `endemicN`, `endemicState`, `endemicCharMap`, `endemicEq_relations`, `isEndemicEquilibrium_iff`, `not_exists_endemicEquilibrium_of_le_one`, `existsUnique_endemicEquilibrium_iff`, `exists_printedR0_lt_one_and_endemicEquilibrium` |
| [`EulerMaruyamaScheme.lean`](Papers/arxiv_2512_15118/EulerMaruyamaScheme.lean) | Section 4 (Euler–Maruyama update rule, lines 632–657, Table 2) | `emGridTime`, `wienerIncrement`, `stdNormalIncrement`, `hpaiEMStep`, `hpaiEMTrajectory`, `stronglyMeasurable_hpaiEMTrajectory`, `condExp_hpaiEMTrajectory_sub`, `integral_hpaiEMTrajectory_succ`, `integral_totalPop_hpaiEMTrajectory_succ`, `integral_norm_noise_step_sq`, `hpaiEMTrajectory_eq_forwardEuler_of_zero_noise`, `integral_hpaiEMTrajectory_baselineRates_one` |
| [`StochasticBarrier.lean`](Papers/arxiv_2512_15118/StochasticBarrier.lean) | Section 3.1.1 (clamped barrier invariance & stopped semimartingale expectation, lines 269–296) | `isFilteredMultiItoProcess_coord`, `clampedSolution_mem_nonnegOrthant`, `integral_stoppedProcess_eq_of_ambientNullAugmentation`, `lipschitzWith_pair_truncated`, `mem_closedBall_of_le_hittingAfter` |
| [`StochasticWellPosedness.lean`](Papers/arxiv_2512_15118/StochasticWellPosedness.lean) | Section 3.1.1 (global strong existence, uniqueness, and $\mathbb{R}_+^6$ invariance, lines 269–296) | `exists_nonneg_isStrongSDESolution`, `indist_of_isStrongSDESolution_of_mem_nonnegOrthant`, `existsUnique_nonneg_isStrongSDESolution`, `existsUnique_nonneg_isStrongSDESolution_baselineRates`, `existsUnique_nonneg_isStrongSDESolution_endemicRates` |
| [`StochasticPositivity.lean`](Papers/arxiv_2512_15118/StochasticPositivity.lean) | Section 3.1.1 (Eq. (4), Eq. (5), lines 296–338) | `coordNoise`, `coordBrownianChan`, `sdeDiff_apply_eq_mul`, `odeDrift_abs_le_on_bounded`, `isMultiLocalItoProcess_log_coord`, `coord_pos_of_isStrongSDESolution`, `recovered_eq_of_isStrongSDESolution`, `recovered_nonneg_of_isStrongSDESolution`, `existsUnique_pos_isStrongSDESolution` |
| [`StochasticBoundedness.lean`](Papers/arxiv_2512_15118/StochasticBoundedness.lean) | Section 3.1.2 (host & environmental first moments and boundedness, lines 295, 339–376) | `hostTotalDiff`, `sum_host_sdeDiff`, `isMultiLocalItoProcess_totalPop`, `exists_baselineRates_sde_host_drift_ne_symptomatic_only`, `integral_totalPop_le_of_isStrongSDESolution`, `sup_integral_totalPop_le`, `integral_envLoad_le_of_isStrongSDESolution`, `sup_integral_envLoad_le`, `integral_norm_le_of_isStrongSDESolution`, `measureReal_norm_ge_le_of_isStrongSDESolution`, `existsUnique_bounded_isStrongSDESolution` |

### Reusable `PaperLib` Modules Added

Two general-purpose SDE library modules were added under `PaperLib/Probability/StochasticDifferentialEquation/` to supply multidimensional global Picard existence, pathwise uniqueness, and Gronwall–Doob $L^2$ stability under standard Lean axioms:

- `PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard` (`PaperLib/Probability/StochasticDifferentialEquation/LipschitzPicard.lean`): `IsFilteredIndepPreBrownian`, `IsStrongSDESolution`, ambient null-augmentation continuous modifications, stopped local uniqueness, and global pathwise uniqueness.
- `PaperLib.Probability.StochasticDifferentialEquation.PicardIteration` (`PaperLib/Probability/StochasticDifferentialEquation/PicardIteration.lean`): $L^2$ Picard existence, running-supremum $L^2$ bounds and initial-data stability, and global strong existence and uniqueness for general $\mathcal{F}_0$-measurable initial conditions.
