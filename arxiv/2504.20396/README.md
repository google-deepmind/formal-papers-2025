# Formalization of `arXiv:2504.20396v1`: Generalizing the Levins Metapopulation Model to Time-Varying Colonization and Extinction Rates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing `arXiv:2504.20396v1`, together with compiling Lean counterexamples and amended theorem statements in `Papers.arxiv_2504_20396`.

### 1. Sign and Boundary Term in the Puccia–Levins Covariance Formula (Section 3.2, Eq. (3.11))

- **Source location**: `arXiv:2504.20396v1`, Section 3.2, Eq. (3.11).
- **Note**: Eq. (3.11) writes
  $$E_t(p) = 1 - \frac{E_t(e)}{E_t(c)} + \frac{\mathrm{Cov}(c, p)}{E_t(c)}, \qquad \mathrm{Cov}(c, p) = E_t(cp) - E_t(c)E_t(p).$$
  Dividing $p' = c(t)p(1 - p) - e(t)p$ by $p(t) > 0$, integrating over $[0, t]$, and dividing by $t E_t(c)$ gives $\frac{\ln p(t) - \ln p(0)}{t E_t(c)} = 1 - \frac{E_t(cp)}{E_t(c)} - \frac{E_t(e)}{E_t(c)} = 1 - \frac{E_t(e)}{E_t(c)} - E_t(p) - \frac{\mathrm{Cov}(c,p)}{E_t(c)}$, so the exact finite-time identity carries a minus sign before $\mathrm{Cov}(c,p)/E_t(c)$ and includes the boundary term $-\frac{\ln p(t) - \ln p(0)}{t E_t(c)}$. On non-constant periodic positive solutions, the boundary term vanishes at integer multiples of the period while the covariance term is nonzero, so the `+` sign discrepancy persists even in the limit $t \to +\infty$.
- **Lean counterexample**: `Papers.arxiv_2504_20396.puccia_levins_plus_sign_counterexample` (`Papers/arxiv_2504_20396/LevinsModel.lean`) constructs smooth $2\pi$-periodic rates $c(t) = 3 + \sin t \in [2, 4]$ and $e(t) = 2 + \sin t + \cos t / (3 + \sin t) \in [1/2, 7/2]$ with $\beta^+(e - c) = -1 < 0$ and the exact positive $2\pi$-periodic solution $p(t) = (3 + \sin t)^{-1} \in [1/4, 1/2]$. At every $t = 2k\pi$ ($k \ge 1$), $\ln p(t) - \ln p(0) = 0$, the repaired minus-sign identity holds, and the `+` sign identity fails because $E_t(p) > 1/3 = 1 - E_t(e)/E_t(c)$ forces $\mathrm{Cov}(c, p) < 0$.
- **Amended Lean theorems**: `timeAverage_levins_eq` and `tendsto_timeAverage_levins_sub` (`Papers/arxiv_2504_20396/LevinsModel.lean`).

### 2. Omitted Constant Factor `L ≥ 1` in Linear Growth Estimate (Appendix A, Proposition 2(b))

- **Source location**: `arXiv:2504.20396v1`, Appendix A, Proposition 2(b).
- **Note**: Part (b) states that when $\beta^-(\mathcal{D}) > 0$ there exist $L \ge 1$ and $\eta > 0$ such that every nontrivial solution $x$ of $\dot{x} = \mathcal{D}(t)x$ satisfies
  $$|x_0| \le L |x(t)| e^{-\eta(t - t_0)} \quad \text{or} \quad |x_0| e^{\eta(t - t_0)} \le |x(t)| \quad \text{for all } 0 \le t_0 \le t.$$
  The first inequality holds (and yields the exponential divergence of $|x(t)|$), whereas the second inequality drops the multiplicative factor $L \ge 1$ on the right-hand side; multiplying the first inequality by $e^{\eta(t - t_0)}$ gives $|x_0| e^{\eta(t - t_0)} \le L |x(t)|$.
- **Lean counterexample**: `Papers.arxiv_2504_20396.linear_growth_unit_factor_counterexample` (`Papers/arxiv_2504_20396/LevinsModel.lean`) takes smooth $2\pi$-periodic bounded rates $c(t) = 2 + \cos t \in [1, 3]$ and $e(t) = 3 - \cos t \in [2, 4]$ with $\beta^-(e - c) = 1 > 0$ and the solution $x(t) = \exp(t - 2\sin t)$ starting at $x(0) = 1$; at $t = \pi/2$, $|x(\pi/2)| = \exp(\pi/2 - 2) < 1 < |x(0)|\exp(\eta \pi / 2)$ for every $\eta > 0$.
- **Amended Lean theorem**: `levins_linear_growth_of_bohlLower_pos` (`Papers/arxiv_2504_20396/LevinsModel.lean`).

### 3. Omitted `p(0) < 1` Condition in Section 4.4 Cases I and II (Eqs. (4.2)–(4.3)) for `β⁻(e - c) > 0`

- **Source location**: `arXiv:2504.20396v1`, Section 4.4, Case I (Eq. (4.2), second bullet) and Case II (Eq. (4.3), second bullet).
- **Note**: For both Case I ($p' = c(t)(1 - p) - e(t)p(1 - p)$, Eq. (4.2)) and Case II ($p' = c(t)p(1 - p) - e(t)p(1 - p)$, Eq. (4.3)), the second bullet assumes $\beta^-(e - c) > 0$ and asserts a conclusion for "any solution" without restricting $p(0) < 1$ (whereas Case II's first bullet explicitly writes $p(0) \in (0, 1]$). Because $(1 - p)$ divides the right-hand side of both differential equations, $p(t) \equiv 1$ is an exact steady state with $p(0) \in (0, 1]$ for all rates $c, e$. At $p(0) = 1$, Case II yields $p(t) \equiv 1 \not\to 0$, and Case I yields $1 - p(t) \equiv 0$, which cannot equal $(\int_0^t \Phi^{-1}(t, s) e(s)\,ds + r(t))^{-1}$ for any $r(t) \to 0$ (nor for any function $r$ keeping the denominator nonzero).
- **Lean counterexamples**: `Papers.arxiv_2504_20396.rescuePropagule_erratum_counterexample` and `Papers.arxiv_2504_20396.rescueLevins_erratum_counterexample` (`Papers/arxiv_2504_20396/ScenariosAndExtensions.lean`), both instantiated with $c \equiv 2$, $e \equiv 3$ ($\beta^-(e - c) = 1 > 0$), and $p \equiv 1$.
- **Amended Lean theorems**: `rescuePropagule_asymptotic_of_bohlLower_pos` (assuming `p 0 < 1`) and `rescueLevins_extinction_of_bohlLower_pos` (assuming `0 ≤ p 0` and `p 0 < 1`) (`Papers/arxiv_2504_20396/ScenariosAndExtensions.lean`).

### 4. Omitted Odd-Index Switching Bounds in Appendix B.1 (Eq. (B.6))

- **Source location**: `arXiv:2504.20396v1`, Appendix B.1, Eq. (B.6).
- **Note**: The weak-persistence construction defines $T_0 = 0$, $T_1 = \Delta^{-1}\ln(\varepsilon_1^{-1}[p(0)^{-1} - (e+\Delta)/\Delta])$, and $T_{2n+1} = T_{2n} + \Delta^{-1}\ln(\varepsilon_{2n+1}^{-1}[\varepsilon_{2n}^{-1} - (e+\Delta)/\Delta])$ for a positive sequence $\varepsilon_n \to 0$ subject only to $\Delta \in (0, e)$, $p(0) < \Delta/(e + \Delta)$, and the even-index coupling condition in Eq. (B.6) ($\varepsilon_{2n} < \Delta / (\Delta(1 + \varepsilon_{2n-1}) + e)$). Those conditions alone do not keep the odd-step logarithm arguments above $1$, so $T_1 - T_0$ and $T_{2n+1} - T_{2n}$ can be negative unless one also requires the odd-index upper bounds
  $$\varepsilon_1 < p(0)^{-1} - \frac{e + \Delta}{\Delta} \quad \text{and} \quad \varepsilon_{2n+1} < \varepsilon_{2n}^{-1} - \frac{e + \Delta}{\Delta} \quad (n \ge 1).$$
- **Lean counterexample**: `Papers.arxiv_2504_20396.weakPersistence_odd_bound_counterexample` (`Papers/arxiv_2504_20396/WeakPersistenceAndErrata.lean`) chooses $e = 2$, $\Delta = 1$, $p_0 = 1/4 < 1/3$, $\varepsilon_1 = 2$, and $\varepsilon_n = 1/(10n)$ for $n \ge 2$, which satisfies $0 < \Delta < e$, $0 < p_0 < \Delta/(e + \Delta)$, $\varepsilon_n > 0$, $\varepsilon_n \to 0$, and Eq. (B.6) for every $n \ge 1$, yet gives $T_1 = \ln(1/2) < 0 = T_0$.
- **Amended Lean theorems**: `weakSwitchTimes_strictMono`, `tendsto_weakSwitchTimes_atTop`, `weakPersistence_asymptotics`, and the concrete non-vacuity inhabitant `exists_weakPersistence_witness` (`Papers/arxiv_2504_20396/WeakPersistenceAndErrata.lean`).

## Source & Attribution

- **Title**: *Generalizing the Levins metapopulation model to time varying colonization and extinction rates*
- **Author(s)**: Gonzalo Robledo, Ramiro Bustamante
- **Copyright**: Copyright © 2025 Gonzalo Robledo, Ramiro Bustamante (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20396 (`arXiv:2504.20396v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization verifies the deterministic mathematical theory of Gonzalo Robledo and Ramiro Bustamante, *Generalizing the Levins metapopulation model to time varying colonization and extinction rates* (`arXiv:2504.20396v1`), together with the seasonal/extinction regimes illustrated in Figure 1.

All formalized statements, proofs, and counterexamples are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Exact coverage boundaries and formalization notes:

- **Deterministic scope & background commentary**: All formalizable deterministic ODE equations, spectral characterizations, persistence/extinction criteria, constant-rate tables, Coppel admissibility results, Figure 1 periodic attractors and extinction trajectories, Section 4.4 model extensions, and the Appendix B.1 weak-persistence construction are formalized. Remark 2 (Section 2.1, summarizing Levins's 1970 stochastic extinction-variance modal distribution heuristic) is historical literature commentary outside the deterministic ODE model and is not formalized as a probabilistic theorem.
- **Uniform colonization lower bound (Section 2.2, Eq. (2.5))**: The paper's standing hypothesis `∃ cStar > 0, ∀ t ≥ 0, cStar ≤ c t` from Section 2.2, Eq. (2.5) is stated explicitly on Appendix B, Theorem 2 (`levins_liminf_zero_of_zero_mem_spectrum`), Section 4.2 periodic critical extinction (`levins_periodic_critical_tendsto_zero`), and Section 4.4 Case III (`mainlandIsland_asymptotic`). As shown in `theorem2_infimum_sharpness_witness`, dropping this uniform lower bound while keeping pointwise positivity `c(t) > 0` allows bounded continuous rates with `β⁻(e - c) = β⁺(e - c) = 0` to support a constant solution `p ≡ 1/2`.
- **Section 4.2 periodic critical result (Amster et al., 2024, Lemma 6.3)**: The `ω`-periodic critical extinction statement cited in Section 4.2 (`0 ∈ [β⁻(e - c), β⁺(e - c)]` implies `limsup p = 0` / `p(t) → 0`) is proved directly in Lean under standard Lean axioms (`levins_periodic_critical_tendsto_zero`) rather than assumed. (The broader almost-periodic generality in Amster et al. (2024) is not stated in Section 4.2 and is not assumed.)
- **Statement discrepancies**: Four discrepancies between the compiled source statements in `arXiv:2504.20396v1` and what holds mathematically are amended in the main Lean theorems and witnessed by compiling Lean counterexamples documented in `## Formalization Notes`.
- **Routine formalization guards**: In Section 4.4, the `b = 0` limit of the Hanski–Gyllenberg equation (`isHanskiGyllenbergSolOn_zero_iff`) carries the domain guard `p(t) ≠ 0` so the quotient `p / (0 + 1 * p)` cancels cleanly; in Appendix A, Theorem 1(ii), `levins_extinction_of_bohlLower_pos` holds for all `p(0) > 0` by taking the existential constant `max L₀ (L₀ * p(0))` (and `levins_extinction_of_bohlLower_pos_of_le_one` keeps `L₀` unchanged when `p(0) ≤ 1`).

## File Structure

- Reusable scalar Bohl exponent, dichotomy spectrum, and half-line Coppel admissibility infrastructure:
  - [`PaperLib/Dynamics/NonautonomousDichotomy/ScalarBohlSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NonautonomousDichotomy/ScalarBohlSpectrum.lean)
  - [`PaperLib/Dynamics/NonautonomousDichotomy/ScalarCoppelAdmissibility.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NonautonomousDichotomy/ScalarCoppelAdmissibility.lean)
  - [`PaperLib/Dynamics/NonautonomousDichotomy/ScalarBohlExamples.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Nonautonomous/NonautonomousDichotomy/ScalarBohlExamples.lean)
- Paper formalization (`namespace Papers.arxiv_2504_20396`):
  - [`Papers/arxiv_2504_20396/LevinsModel.lean`](Papers/arxiv_2504_20396/LevinsModel.lean)
  - [`Papers/arxiv_2504_20396/ScenariosAndExtensions.lean`](Papers/arxiv_2504_20396/ScenariosAndExtensions.lean)
  - [`Papers/arxiv_2504_20396/WeakPersistenceAndErrata.lean`](Papers/arxiv_2504_20396/WeakPersistenceAndErrata.lean)
  - [`Papers/arxiv_2504_20396.lean`](Papers/arxiv_2504_20396/)
  - `## Formalization Notes`

## Section-to-Declaration Mapping

| Source location (`arXiv:2504.20396v1`) | Lean module | Main Lean declarations (`Papers.arxiv_2504_20396`) |
|:--- |:--- |:--- |
| §2.1 Eqs. (2.2)–(2.3), Remark 1 | `LevinsModel.lean` | `IsClassicalLevinsSolOn`, `classicalLevinsSol`, `classicalLevins_asymptotic`, `classicalLevins_tendsto` |
| §2.2 Eqs. (2.4)–(2.5) | `LevinsModel.lean` | `IsLevinsSolOn`, `levinsSol`, `levinsSol_eq_bernoulliLogisticIVP`, `pos_of_isLevinsSolOn`, `eqOn_levinsSol_of_isLevinsSolOn`, `levinsSol_le_one_of_le_one`, `levinsSol_lt_one_of_lt_one` |
| §3 Eq. (3.1) & §3.1 Eqs. (3.2)–(3.9) | `LevinsModel.lean` & `ScalarBohlSpectrum` | `levinsDiff`, `levinsTransition`, `levinsLinear_eq_levinsTransition_mul`, `levinsLinear_eq_exp_timeAverage`, `Dynamics.timeAverage`, `Dynamics.bohlLower`, `Dynamics.bohlUpper`, `Dynamics.lyapunovLower`, `Dynamics.lyapunovUpper` |
| §3.2 Eqs. (3.10)–(3.11) (Eq. (3.11) repaired) | `LevinsModel.lean` | `levins_persistence_of_bohlUpper_neg`, `pucciaCov`, `timeAverage_levins_eq`, `tendsto_timeAverage_levins_sub`, `puccia_levins_plus_sign_counterexample` |
| §3.2 Figure 1 | `LevinsModel.lean`, `ScenariosAndExtensions.lean` | `levins_sin_cos_bohl`, `levins_sin_cos_dichotomy`, `levins_fig1_periodic_attractor`, `levins_fig1_regimes` |
| §3.3 Eq. (3.12) & Appendix B, Theorem 2, Eq. (B.3) | `ScenariosAndExtensions.lean` | `levins_liminf_zero_of_zero_mem_spectrum` |
| §4.2 Periodic critical regime (Amster et al., 2024, Lemma 6.3) | `ScenariosAndExtensions.lean` | `levins_periodic_critical_tendsto_zero` |
| §4.4 Eq. (4.1), Table 1 (General form) | `ScenariosAndExtensions.lean` | `IsGeneralLevinsSolOn`, `isLevinsSolOn_iff_isGeneralLevinsSolOn` |
| §4.4 Case I, Eq. (4.2) (rescue + propagule rain) | `ScenariosAndExtensions.lean` | `IsRescuePropaguleSolOn`, `rescuePropagule_persistence_of_bohlUpper_neg`, `rescuePropagule_asymptotic_of_bohlLower_pos`, `rescuePropagule_const_tendsto`, `rescuePropagule_erratum_counterexample` |
| §4.4 Case II, Eq. (4.3) (rescue + Levins) | `ScenariosAndExtensions.lean` | `IsRescueLevinsSolOn`, `rescueLevins_persistence_of_bohlUpper_neg`, `rescueLevins_extinction_of_bohlLower_pos`, `rescueLevins_erratum_counterexample` |
| §4.4 Case III, Eq. (4.4) (mainland–island) | `ScenariosAndExtensions.lean` | `IsMainlandIslandSolOn`, `mainlandIslandTransition`, `mainlandIslandSol`, `isMainlandIslandSolOn_mainlandIslandSol_Ici`, `eqOn_mainlandIslandSol_of_isMainlandIslandSolOn`, `mainlandIsland_asymptotic` |
| §4.4 Hanski–Gyllenberg model (`b = 1`, `b = 0`) | `ScenariosAndExtensions.lean` | `IsHanskiGyllenbergSolOn`, `isHanskiGyllenbergSolOn_one_iff`, `isHanskiGyllenbergSolOn_zero_iff` |
| Appendix A, Definitions 1–2, Eqs. (A.1)–(A.3), Proposition 1, Remark 3 | `LevinsModel.lean` & `ScalarBohlSpectrum` | `levins_scalarDichotomySpectrum_eq_Icc`, `levins_hasForwardScalarExpDichotomy_iff`, `levins_hasBackwardScalarExpDichotomy_iff`, `levins_hasScalarExpDichotomy_zero_iff` |
| Appendix A, Proposition 2 | `LevinsModel.lean` | `levins_linear_decay_of_bohlUpper_neg`, `levins_linear_growth_of_bohlLower_pos`, `linear_growth_unit_factor_counterexample` |
| Appendix A, Theorem 1 (Eqs. (A.4)–(A.6)) & Tables 2–3 | `LevinsModel.lean` | `levins_explicit_formula`, `levins_persistence_of_bohlUpper_neg`, `levins_persistence_invariance_of_bohlUpper_neg`, `levins_extinction_of_bohlLower_pos_of_le_one`, `levins_extinction_of_bohlLower_pos`, `levins_const_colonization_{extinction,persistence}`, `levins_const_extinction_{persistence,extinction}` |
| Appendix B, Proposition 3 (Eqs. (B.1)–(B.2)) | `ScenariosAndExtensions.lean` & `ScalarCoppelAdmissibility` | `levins_hasScalarExpDichotomy_zero_iff_forall_bounded`, `levins_bohlUpper_neg_iff_forall_inhomog_bounded`, `levins_bohlLower_pos_iff_existsUnique_bounded`, `levins_hasScalarExpDichotomy_zero_iff_bounded_one`, `levins_hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded` |
| Appendix B.1, Eqs. (B.4)–(B.6) | `WeakPersistenceAndErrata.lean` | `weakSwitchTimes`, `weakSwitchTimes_strictMono`, `tendsto_weakSwitchTimes_atTop`, `weakColonization`, `weakPersistenceInvSol`, `weakPersistenceSol`, `weakPersistenceInvSol_eq_variation_of_constants`, `weakPersistence_asymptotics`, `exists_weakPersistence_witness`, `weakPersistence_odd_bound_counterexample`, `theorem2_infimum_sharpness_witness` |
