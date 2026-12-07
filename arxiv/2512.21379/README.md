# Sensitivity Analysis of the Consistency Assumption (`arXiv:2512.21379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Knaeble, Qinyun Lin, Erich Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified when formalizing Brian Knaeble, Qinyun Lin, Erich Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`, compiled source `Short.tex`):

1. **Strict vs. non-strict inequalities in the shifted causal identification interval (`Short.tex:358`, Eq. (16))**:
   - *Compiled source*: From $L \le \psi \le U$ (Eq. (14), line 345) and $K = \frac{1}{N}\sum_{i=1}^N K_i$ (Eq. (15), line 352), line 358 displays strict inequalities $L - K < \tau < U - K$.
   - *Discrepancy*: Since $\tau = \psi - K$, equality holds on one or both sides whenever $L = \psi$ or $\psi = U$ (in particular in the randomized-trial case $f = 0$ on line 347, where the text notes $L = \psi = U$).
   - *Formalization & counterexample*: Formalized with non-strict inequalities $L - K \le \tau \le U - K$ in `PopulationStudy.causalEstimand_mem_shifted_bounds` (`Papers/arxiv_2512_21379/Sensitivity.lean`), with a compiling counterexample on a non-degenerate 4-unit population study at $f = 0$ in `not_strict_maininterval_at_f_eq_zero` (`Papers/arxiv_2512_21379/Applications.lean`).

2. **Lower bound of the background linear program on the open unit cube in the golf application (`Short.tex:433`, Section 4.1)**:
   - *Compiled source*: With Table 1 cell proportions $(0.005, 0.05, 0.495, 0.45)$ and variance bounds $(f, g) = (0.125, 0.03)$, line 433 states that solving `(13)` yields $0.05 \le \psi \le 0.43$.
   - *Discrepancy*: While a coarser or restricted discretization can produce a positive minimum near $0.05$, over the full open unit cube $C = (0, 1)^3$ defined in line 311, placing mass near $\pi = 0.99$ with $r_0 = 0.99$ keeps $(1 - \pi)r_0$ small while allowing $r_1 - r_0 < 0$, yielding LP-feasible distributions with objective $-232/825 \approx -0.2812 < 0.05$ (and continuous infimum $\approx -0.296$).
   - *Formalization & counterexample*: `golfNegWitness_feasible` and `not_five_hundredths_le_lpMinBound_golf` (`Papers/arxiv_2512_21379/Applications.lean`) construct an explicit two-point LP-feasible distribution on `UnitCube3` with objective $-232/825$, paired with dual and primal certificates `-3/10 ≤ lpMinBound ≤ -232/825` and `43/100 ≤ lpMaxBound ≤ 9/20`.

3. **Arithmetic rounding in the Table 3 vaccine risk difference (`Short.tex:486, 504`, Section 4.3)**:
   - *Compiled source*: Using the Table 3 trial counts ($8 / 21{,}728$ vaccinated cases and $162 / 21{,}720$ unvaccinated cases), lines 486 and 504 state that the risk difference is $-0.64\%$.
   - *Discrepancy*: The exact risk difference from Table 3 is $8/21{,}728 - 162/21{,}720 = -4357/614495 \approx -0.0070904$ ($-0.71\%$), while subtracting the rounded percentages printed in line 486 ($0.04\% - 0.7\%$) gives $-0.66\%$.
   - *Formalization & counterexample*: `vaccineData_riskDiff_eq` and `vaccineData_riskDiff_ne_neg_sixty_four_ten_thousandths` (`Papers/arxiv_2512_21379/DrugAndVaccine.lean`) establish the exact rational value $-4357/614495$ and its inequality with $-64/10000$.

4. **Ill-typed conditional independence in version unconfounding (`Short.tex:221, 251–264`, Eq. (8))**:
   - *Compiled source*: Line 221 defines $R_{i|x} := E(Y_i \mid \mathcal{F}_{i,1}) \mid (X_i = x)$, and Eq. (8) (lines 251–255) defines version unconfounding as $\forall i \in I,\, (R_{i|0}, R_{i|1}) \perp X_i$.
   - *Discrepancy*: Because $R_{i|0}$ and $R_{i|1}$ are conditioned on the disjoint events $\{X_i = 0\}$ and $\{X_i = 1\}$, $(R_{i|0}, R_{i|1})$ is not a jointly defined random variable on $\Omega_i$, so $(R_{i|0}, R_{i|1}) \perp X_i$ is ill-typed as written. Moreover, replacing $(R_{i|0}, R_{i|1})$ by the unconditioned stage-1 random variable $E(Y_i \mid \mathcal{F}_{i,1})$ on $\Omega_i$ (`IndividualTrial.IsVersionUnconfounded`) forces $r_{i|1} = r_{i|0}$ and $\psi = 0$ under $0 < \pi_i < 1$, which fails in consistent trials with nonzero treatment effects.
   - *Formalization & witness*: Both the ambient-space predicate `IndividualTrial.IsVersionUnconfounded` (with `natCondPrognosis_true_eq_false_of_isVersionUnconfounded` and `PopulationStudy.nonCausalEstimand_eq_zero_of_isVersionUnconfounded`) and the non-collapsing interventional repair `IntermediateIso.IsInterventionalVersionUnconfounded` ($E(Y_{i,x} \mid \mathcal{F}_{i,x,1}) \perp X_i$ on $\Omega_{i,x}$ under Eq. (1), eliminating version-effect bias without forcing $\psi = 0$) are formalized in `Papers/arxiv_2512_21379/Model.lean` and `Papers/arxiv_2512_21379/Sensitivity.lean`, with a non-degenerate consistent witness `intvVersionUnconfounded_witness_and_counterexample` (`Papers/arxiv_2512_21379/Applications.lean`) satisfying `IsInterventionalVersionUnconfounded` and $\tau = \psi = 1/2 \neq 0$ while refuting `IndividualTrial.IsVersionUnconfounded`. (Eq. (8) is explicitly not assumed in Sections 3–4, `Short.tex:264`.)

## Source & Attribution

- **Title**: *Sensitivity Analysis of the Consistency Assumption*
- **Author(s)**: Brian Knaeble, Qinyun Lin, Erich Kummerfeld, Kenneth A. Frank
- **Copyright**: Copyright © 2025 Brian Knaeble, Qinyun Lin, Erich Kummerfeld, Kenneth A. Frank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21379 (`arXiv:2512.21379v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2512_21379/Model.lean`](Papers/arxiv_2512_21379/Model.lean) — Section 2 ("Notation and definitions"):
  - Three-stage filtered probability spaces `ThreeStageSpace` built on `MeasureTheory.Filtration` ($\mathcal{F}_{i,0} \subseteq \mathcal{F}_{i,1} \subseteq \mathcal{F}_{i,2}$), measure-preserving measurable equivalences `MeasureSpaceIso`, and `IndividualTrial` with outset isomorphisms at $\mathcal{F}_{i,0}$ and optional intermediate-time isomorphisms `IntermediateIso` at $\mathcal{F}_{i,1}$ (Eq. (1)).
  - Dichotomous treatment $X_i$, natural outcome $Y_i$, stochastic potential outcomes $Y_{i,x}$ (Eq. (2)), propensity $\pi_i$, interventional prognosis $r_i(x)$ (Eq. (3)), natural conditional prognosis $r_{i|x}$ (Eq. (4)), and intermediate conditional prognosis $E(Y_i \mid \mathcal{F}_{i,1})$ with tower property.
  - Stochastic consistency $(Y_i \mid X_i = x) =^d Y_{i,x}$ (Eq. (5)) via `ProbabilityTheory.IdentDistrib` and equivalence with $r_{i|x} = r_i(x)$ (Eq. (6)) under $0 < \pi_i < 1$.
  - Finite population `PopulationStudy` with uniform measure $\mathrm{Pr}$, background/version/observed/interventional unconfounding (Eqs. (7)–(10), plus `IntermediateIso.IsInterventionalVersionUnconfounded`), and estimands $\tau$ (Eq. (11)) and $\psi$ (Eq. (12)).
- [`Papers/arxiv_2512_21379/Sensitivity.lean`](Papers/arxiv_2512_21379/Sensitivity.lean) — Section 3 ("Mathematical methods"):
  - Open unit 3-cube `UnitCube3`, contingency table data `ContingencyData`, background linear program feasibility `IsBackgroundLPFeasible` (Eq. (13)), and partial-identification bounds `[lpMinBound, lpMaxBound]` (Eq. (14)).
  - Point-identification collapse $L = \mathrm{RD} = U$ in randomized experiments ($f = 0$), general dual certificates (`lpObjective_ge_of_dual`, `lpObjective_le_of_dual`, four-corner specializations), and finite discrete measure feasibility (`discreteCubeMeasure_feasible`).
  - Individual and population version-confounding bias parameters $K_i$ and $K$ (Eq. (15)), exact identity $\tau = \psi - K$, shifted causal identification interval $L - K \le \tau \le U - K$ (`causalEstimand_mem_shifted_bounds`, repaired from strict `<`, plus strict-interior `causalEstimand_mem_strict_shifted_bounds` under $L < \psi < U$), Cornfield-style null conditions, the decomposition $K_i = \delta_{i,1} + \delta_{i,2}$ (Eqs. (17a)–(19)) under Eq. (1), and vanishing of bias under `IsInterventionalVersionUnconfounded` + consistency.
- [`Papers/arxiv_2512_21379/Applications.lean`](Papers/arxiv_2512_21379/Applications.lean) — Joint non-vacuity and Section 4.1:
  - Concrete non-degenerate `FiniteStageSpace` and `mkThresholdTrial` / `mkThresholdIso` constructors with strictly nested filtrations $\mathcal{F}_0 \subsetneq \mathcal{F}_1 \subsetneq \mathcal{F}_2$, joint non-vacuity witness `heterogeneousStudy_joint_nonvacuity`, counterexample `not_strict_maininterval_at_f_eq_zero` for Eq. (16), and Eq. (8) witness `intvVersionUnconfounded_witness_and_counterexample`.
  - Golf putting study (Table 1, Section 4.1): exact table statistics ($RR = 10$, $\mathrm{RD} = 9/100$), certified LP brackets (`-3/10 ≤ L ≤ -232/825` and `43/100 ≤ U ≤ 9/20`), and golfer version-confounding witness `golfTrial` ($\delta_{i,1} = 0$, $K_i = \delta_{i,2} = 5/12 \ge 0.05$).
- [`Papers/arxiv_2512_21379/DrugAndVaccine.lean`](Papers/arxiv_2512_21379/DrugAndVaccine.lean) — Sections 4.2–4.3:
  - PATH marijuana and hard-drug study (Table 2, Eq. (20)): exact relative risk ($RR = 613369/53998 \approx 11.36$), dual and primal LP certificates ($0 < 7/50 \le L \le 4/25$ and $103/200 \le U \le 53/100$), and inconsistency-bias witness `drugTrial` ($\delta_{i,1} \neq 0$, $\tau_i = 0$, $K_i = 3/5 \ge 0.15$).
  - BNT162b2 vaccine trials (Table 3, Eq. (21)): exact Table 3 arm risks and risk difference ($\mathrm{RD} = -4357/614495 \approx -0.709\%$), randomized-trial point identification at $f = 0$, general bias-toward-the-null theorem under $r_i(0) > r_{i|0} = r_{i|1} > r_i(1)$, and open-label witness `vaccineOpenLabelTrial` ($\delta_{i,1} = 0$, $\delta_{i,2} > 0$).

## Scope & Mathematical Notes

- All theorems are proven in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Narrative exposition, the photograph in Figure 1 (`Approach.jpg`), and informal finite-sample Law-of-Large-Numbers approximations connecting empirical cell counts to population expectations are outside the formal theorem scope; finite-population empirical bridges are formulated explicitly via `ContingencyData.ofPopulationStudy` and `IsBackgroundLPFeasible`.
- Four minor statement discrepancies in `arXiv:2512.21379v1` are documented with compiling counterexamples/witnesses in `## Formalization Notes`.
