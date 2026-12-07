# Lean 4 Formalization of `arXiv:2511.12218v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record claims in Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other ruin-related quantities"* (`arXiv:2511.12218v1`), that do not hold as printed under the paper's standing assumptions, together with compiling Lean 4 counterexamples and the amended statements proved in this formalization.

---

### 1. Theorem 1 and Remark 1 (Section 3.1, eq. (7) and unnumbered display following Theorem 1)

#### Compiled Source Location
- **Theorem 1** (Section 3.1, eq. (7)):
  $$\int_0^{\infty} (1 + t)^{\gamma} \left|\psi(t) - \widetilde{\psi}(t)\right| dt \leq \frac{c}{c - \lambda M^X_{\gamma}} \left( \frac{\nu_{\gamma+1}(F, \widetilde{F})}{\gamma + 1} + \nu_{\gamma}(F, \widetilde{F}) M^L_{\gamma} + \frac{|\lambda - \widetilde{\lambda}|}{c} M^{\widetilde{X}}_{\gamma + 1} \left(1 + M^L_{\gamma}\right) \right).$$
- **Remark 1** ($\gamma = 0$, Section 3.1):
  $$\mathbb{K}(\psi, \widetilde{\psi}) \leq \frac{c}{c - \lambda \mu} \left( \nu_1(F, \widetilde{F}) + \frac{\mathbb{K}(F, \widetilde{F})\, \mathbb{E}[X^2]}{2\theta \mu} + \frac{|\lambda - \widetilde{\lambda}|\, \widetilde{\mu}}{c} \left(1 + \frac{\mathbb{E}[X^2]}{2\theta \mu}\right) \right).$$

#### Note
- **Missing $(\lambda / c)$ multiplier on the first two terms**: In the proof of Theorem 1, the intermediate bound on $I_1$ carries the prefactor $\frac{\lambda}{c}$ in front of $\frac{\nu_{\gamma+1}(F, \widetilde{F})}{\gamma+1} + \nu_{\gamma}(F, \widetilde{F}) M^{\widetilde{L}}_{\gamma}$. That factor $\frac{\lambda}{c}$ was dropped when assembling eq. (7) and Remark 1 (even though $\lambda / c$ need not be $\leq 1$ when $\mu < c / \lambda$). Remark 1 at $\gamma = 0$ also uses $M_0^L = \mathbb{E}[X^2]/(2\theta \mu)$ in place of $M_0^{\widetilde{L}} = \mathbb{E}[\widetilde{X}^2]/(2\widetilde{\theta}\widetilde{\mu})$ and replaces $M_1^{\widetilde{X}} = \widetilde{\mu} + \mathbb{E}[\widetilde{X}^2]/2$ by $\widetilde{\mu}$ in the third term.
- **Additional adjustments in the Lean formalization**:
  - **Moment order**: `weightedDist_strictRuinProb_le` assumes finite $(\gamma + 2)$-th claim moments (`Integrable (fun z ↦ |z| ^ (γ + 2)) μ₁` and `μ₂`) rather than $(\gamma + 1)$-th moments, which is needed to ensure finiteness of $M^{\widetilde{X}}_{\gamma+1}$ on the right-hand side and of the Fubini bound on $\int_0^{\infty} (1+u)^{\gamma} \int_u^{\infty} |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt\,du$.
  - **Second-process condition and $M^{\widetilde{L}}_{\gamma}$**: Splitting the triangle inequality at $T\widetilde{\psi}$ places $M^{\widetilde{L}}_{\gamma}$ (`ruinWeightedMoment γ P₂ c N₂ X₂`) on the right-hand side (symmetrically, swapping the two processes yields $M^L_{\gamma}$ with $\frac{c}{c - \widetilde{\lambda} M^{\widetilde{X}}_{\gamma}}$), and requires only the net-profit condition `claimLoadRatio lam₂ μ₂ c < 1` for the second process alongside the contraction condition $\lambda_1 M^X_{\gamma} < c$ for the first.

#### Counterexample (Hyperexponential vs. Exponential Claim Laws at $\gamma = 0$)
Take $\gamma = 0$, $\lambda_1 = \lambda_2 = 10$, $c = 1$ (so $\lambda_1 / c = 10 > 1$), $F = \frac{19}{20} \mathrm{Exp}(200) + \frac{1}{20} \mathrm{Exp}(1)$ ($\mu_1 = \frac{219}{4000}$, $\lambda_1 \mu_1 = \frac{219}{400} < 1$), and $\widetilde{F} = \mathrm{Exp}(200)$ ($\mu_2 = \frac{1}{200}$, $\lambda_2 \mu_2 = \frac{1}{20} < 1$). Here $|\lambda_1 - \lambda_2| = 0$, so the third term vanishes identically, isolating the missing $(\lambda_1 / c) = 10$ prefactor:
- Omitting $(\lambda_1 / c)$ gives $\frac{c}{c - \lambda_1 \mu_1} \left( \nu_1(F, \widetilde{F}) + \mathbb{K}(F, \widetilde{F}) M_0^L \right) < \nu_0(\psi, \widetilde{\psi})$ (and similarly with $M_0^{\widetilde{L}} = \mathbb{E}[\widetilde{X}^2] / (2 \theta_2 \mu_2)$), whereas restoring the $\lambda_1 / c = 10$ factor gives a valid upper bound.

#### Amended Statement and Lean References
- **Sharp amended bound**:
  $$\nu_{\gamma}(\psi, \widetilde{\psi}) \leq \frac{c}{c - \lambda_1 M^X_{\gamma}} \left( \frac{\lambda_1}{c} \left( \frac{\nu_{\gamma+1}(F, \widetilde{F})}{\gamma + 1} + \nu_{\gamma}(F, \widetilde{F}) M^{\widetilde{L}}_{\gamma} \right) + \frac{|\lambda_1 - \lambda_2|}{c} M^{\widetilde{X}}_{\gamma + 1} \left(1 + M^{\widetilde{L}}_{\gamma}\right) \right),$$
  and when $\lambda_1 / c \leq 1$ (`weightedDist_strictRuinProb_le_of_div_le_one`), the unscaled form without $\lambda_1 / c$ holds.
- **Lean declarations** in [`WeightedRuinContinuity.lean`](Papers/arxiv_2511_12218/WeightedRuinContinuity.lean):
  - `Papers.arxiv_2511_12218.weightedDist_strictRuinProb_le` (amended Theorem 1)
  - `Papers.arxiv_2511_12218.kantorovichDist_strictRuinProb_le` (repaired Remark 1)
  - `Papers.arxiv_2511_12218.exists_counterexample_unedited_weighted_ruin_bound` (compiling counterexample)

---

### 2. Theorem 2 (Section 3.2, eq. (18))

#### Compiled Source Location
- **Theorem 2** (Section 3.2, eq. (18)):
  $$\sup_{u \geq 0} |\overline{G}(u, y) - \overline{\widetilde{G}}(u, y)| \leq \frac{1}{c - \lambda_1 \mu_1} \left( \lambda_1 \int_y^{\infty} |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt + |\lambda_1 - \lambda_2|\, \mu_2 \right).$$

#### Note
In the defective renewal equation for the deficit-at-ruin tail $\overline{G}(u, y)$ (eq. (16)),
$$\overline{G}(u, y) = \frac{\lambda}{c} \left( \int_0^u \overline{G}(u - t, y)\,\overline{F}(t)\,dt + \int_{u + y}^{\infty} \overline{F}(t)\,dt \right),$$
the convolution integral $\int_0^u \overline{G}(u - t, y)\,(\overline{F}(t) - \overline{\widetilde{F}}(t))\,dt$ ranges over $t \in (0, u]$, which includes $t \in (0, y]$ whenever $u > 0$ and $y > 0$. The proof of Theorem 2 bounded $|\int_0^u \overline{\widetilde{G}}(u - t, y)(\overline{F}(t) - \overline{\widetilde{F}}(t))\,dt| + |\int_{u+y}^{\infty} (\overline{F}(t) - \overline{\widetilde{F}}(t))\,dt|$ by $\int_y^{\infty} |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt$, omitting the contribution of $\int_0^y |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt$.

#### Counterexample (Atomless Continuous Claim Laws at $y = 1$)
Take $\lambda_1 = \lambda_2 = 1$, $c = 2$, $y = 1$, and two atomless continuous claim distributions $F, \widetilde{F}$ supported on $(0, \infty)$ that agree on $[1, \infty)$ (so $\int_1^{\infty} |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt = 0$ and $|\lambda_1 - \lambda_2| = 0$, making the unedited right-hand side equal to $0$) while $\overline{F}(t) > \overline{\widetilde{F}}(t)$ on $(1/2, 3/4)$ and $\overline{F}(t) \geq 1/8$ on $(3/2, 5/2)$. Then for $u \in (0, 1/2)$, $\overline{G}(u, 1) > \overline{\widetilde{G}}(u, 1)$, so $\sup_{u \geq 0} |\overline{G}(u, 1) - \overline{\widetilde{G}}(u, 1)| > 0$.

#### Amended Statement and Lean References
- **Sharp amended bound**:
  $$\sup_{u \geq 0} |\overline{G}(u, y) - \overline{\widetilde{G}}(u, y)| \leq \frac{1}{c - \lambda_1 \mu_1} \left( \lambda_1 \mathcal{Q}_0(F, \widetilde{F}) + |\lambda_1 - \lambda_2|\, \mu_2 \right),$$
  where $\mathcal{Q}_0(F, \widetilde{F}) = \int_0^y |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt + \int_y^{\infty} |\overline{F}(t) - \overline{\widetilde{F}}(t)|\,dt$ (`tailTruncDist_zero_eq_Ioc_add`), which reduces to the unedited bound $\mathcal{Q}_y(F, \widetilde{F})$ whenever $y = 0$ or $\overline{F} = \overline{\widetilde{F}}$ almost everywhere on $(0, y)$.
- **Lean declarations**:
  - `Papers.arxiv_2511_12218.supDist_deficitTail_le` and `Papers.arxiv_2511_12218.supDist_deficitTail_le_symm` in [`Deficit/Continuity.lean`](Papers/arxiv_2511_12218/Deficit/Continuity.lean) (amended Theorem 2)
  - `Papers.arxiv_2511_12218.supDist_deficitTail_le_of_ae_eq_Ioc` in [`Deficit/Continuity.lean`](Papers/arxiv_2511_12218/Deficit/Continuity.lean) (exact recovery when $\overline{F} = \overline{\widetilde{F}}$ a.e. on $(0, y)$)
  - `Papers.arxiv_2511_12218.deficitTail_unitMean_benchmark_bound` and `Papers.arxiv_2511_12218.exists_counterexample_unedited_deficit_bound` in [`Deficit/Benchmarks.lean`](Papers/arxiv_2511_12218/Deficit/Benchmarks.lean) (unit-mean benchmark bound and compiling counterexample)

---

### 3. Section 3.2 Table 2(a) Discrepancy and Section 4 Perturbed Risk Process Notes

- **Table 2(a) at $y = 2.00$ (Section 3.2, Example 2)**: For $\theta = 1$ comparing $\mathrm{Erlang}(3, 3)$ against $\mathrm{Exp}(1)$, Table 2(a) prints `0.1905` for `DK2` at $y = 2.00$, whereas the exact value of $\mathcal{Q}_2(\mathrm{Erlang}(3, 3), \mathrm{Exp}(1)) = e^{-2} - 11 e^{-6} \approx 0.1081$ (`tailTruncDist_erlang33Law_expMeasure_of_two_le` in [`Deficit/Benchmarks.lean`](Papers/arxiv_2511_12218/Deficit/Benchmarks.lean)).
- **Zero-reserve claim ruin probability $\psi_s(0) = 0$ (Section 4)**: The introductory paragraph of Section 4 states $\psi_s(0) = 1$ alongside $\psi_t(u) = \psi_d(u) + \psi_s(u)$ and $\psi_d(0) = 1$. When $\sigma > 0$, immediate Brownian oscillation forces strict ruin at time $0$ with zero deficit almost surely, so $\psi_s(0) = 0$ (`claimRuinProb_zero` in [`PerturbedRiskProcess/Surplus.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Surplus.lean)).
- **Geometric ratio in eq. (23) and eq. (24) (Section 4)**: Equations (23) and (24) print $(\theta / (1 + \theta))^n$ in the series for $\overline{K}(u)$ and $\psi_t(u)$; the formalization (`perturbedAuxTail` and `perturbedConvolutionTail` in [`PerturbedRiskProcess/AuxiliaryTail.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/AuxiliaryTail.lean)) uses the correct geometric ratio $\phi = 1 / (1 + \theta) = \lambda \mu / c$ (`claimLoadRatio`), i.e., $(1 - \phi) \sum_{n=0}^{\infty} \phi^{n+1} \overline{A^{*(n+1)}}(u)$ and $(1 - \phi) \sum_{n=0}^{\infty} \phi^n \overline{A^{*n} * H_1}(u)$.
- **Theorem 3 generalization and stochastic-to-analytical scope boundary (Section 4)**: `supDist_perturbedAuxTail_le` in [`PerturbedRiskProcess/Continuity.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Continuity.lean) drops the unnecessary hypotheses $D \geq \widetilde{D}$ and $\mu \geq \widetilde{\mu}$ from Theorem 3. Regarding scope, [`PerturbedRiskProcess/Surplus.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Surplus.lean) formalizes the stochastic process (`perturbedRuinProb`, `oscillationRuinProb`, `claimRuinProb`, `perturbedMaxAggregateLoss`), its disjoint decomposition (`perturbedRuinProb_eq_add`), zero-reserve identities, and distributional invariance, while [`PerturbedRiskProcess/AuxiliaryTail.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/AuxiliaryTail.lean), [`Continuity.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Continuity.lean), and [`Iteration.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Iteration.lean) formalize Tsai's analytical compound-geometric tail `perturbedAuxTail` ($\overline{K}(u)$) and `perturbedConvolutionTail` ($\overline{K * H_1}(u)$); the Wiener–Hopf / record-high identification $\psi_t(u) = \overline{K * H_1}(u)$ and $\overline{K}(u) = \frac{1}{1+\theta}\psi_d(u) + \psi_s(u)$ from Dufresne–Gerber (1991) and Tsai (2003) is treated as external background.
- **Lemma 1 proof display (Section 4.2, line 794)**: The final summation in the inductive step prints $-(1 - \phi)\sum_{j=1}^n \phi^j A^{*(j+1)}(u)$ instead of $-(1 - \phi)\sum_{i=1}^n \phi^i A^{*(i)}(u)$; the theorem statement is unaffected and proved in `Papers.arxiv_2511_12218.perturbedAuxIter_const_eq` ([`PerturbedRiskProcess/Iteration.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Iteration.lean)).
- **Table 4 caption (Section 4.2, line 857; first numerical table of Example 4)**: Prints $D = 1, c = \lambda = 1$ in the caption whereas the text (line 838) and all table entries use $\lambda = c = 1/2, D = 1/4, \beta = 2, u = 1$, formalized alongside the second Example 4 table (Table 5, line 839) in `Papers.arxiv_2511_12218.example4_table2_and_table3_exact` ([`PerturbedRiskProcess/Iteration.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Iteration.lean)).

## Source & Attribution

- **Title**: *Some continuity estimates for ruin probability and other ruin-related quantities*
- **Author(s)**: Lazaros Kanellopoulos
- **Copyright**: Copyright © 2025 Lazaros Kanellopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12218 (`arXiv:2511.12218`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the definitions, renewal equations, contraction operators, continuity estimates, Banach fixed-point approximations, explicit analytical benchmarks, and formalization notes repairs from Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other ruin-related quantities"* (`arXiv:2511.12218v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2511_12218` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for Cramér–Lundberg risk processes, integrated tail distributions, Pollaczek–Khinchine compound-geometric representations, and diffusion-perturbed risk processes.

## Module Map

- [`WeightedRuinMetrics.lean`](Papers/arxiv_2511_12218/WeightedRuinMetrics.lean): Section 2 and Section 3.1 foundational definitions — maximal aggregate loss `maxAggregateLoss`, relative security loading `relativeSecurityLoading`, weighted supremum norm `weightedSupNorm`, weighted tail distance `weightedDist`, Kantorovich metric `kantorovichDist`, weighted survival-tail moments `weightedTailMoment`, and weighted ruin moments `ruinWeightedMoment`.
- [`WeightedRuinRenewal.lean`](Papers/arxiv_2511_12218/WeightedRuinRenewal.lean): Section 3.1 renewal equation for the classical ultimate ruin probability `strictRuinProb_eq_renewal`, contractive renewal operator `ruinRenewalOp`, contraction estimate `weightedDist_ruinRenewalOp_le`, and finiteness/upper bounds for `ruinWeightedMoment`.
- [`WeightedRuinContinuity.lean`](Papers/arxiv_2511_12218/WeightedRuinContinuity.lean): Section 3.1 repaired **Theorem 1** (`weightedDist_strictRuinProb_le`) and **Remark 1** (`kantorovichDist_strictRuinProb_le`), compiling hyperexponential-versus-exponential counterexample (`exists_counterexample_unedited_weighted_ruin_bound`) demonstrating why the `\lambda_1 / c` prefactor is necessary when `\lambda_1 / c > 1`, and **Example 1** (`hyperexpExample1Law`, `exists_crossing_hyperexpExample1_expMeasure_one`, `hyperexpExample1_table1_bound`).
- [`Deficit/Basic.lean`](Papers/arxiv_2511_12218/Deficit/Basic.lean): Section 3.2 classical ruin time `classicalRuinTime`, deficit-at-ruin CDF `deficitCdf`, and tail `deficitTail` (`G(u, y)` and `\overline{G}(u, y)`), together with the canonical renewal-walk tail `stepDeficitTail`.
- [`Deficit/Renewal.lean`](Papers/arxiv_2511_12218/Deficit/Renewal.lean): Section 3.2 first-arrival conditioning proof that `deficitTail` satisfies the defective renewal equation (`deficitTail_eq_renewal`) and equals the compound-geometric renewal solution `stepDeficitTail`.
- [`Deficit/Continuity.lean`](Papers/arxiv_2511_12218/Deficit/Continuity.lean): Section 3.2 uniform norm `supDist`, contractive deficit renewal operator `deficitRenewalOp`, truncated tail distance `tailTruncDist`, decomposition `tailTruncDist_zero_eq_Ioc_add`, repaired **Theorem 2** (`supDist_deficitTail_le`, `supDist_deficitTail_le_symm`), and exact recovery of the unedited bound when `\overline{F} = \overline{\widetilde{F}}` a.e. on `(0, y)` (in particular at `y = 0`, `supDist_deficitTail_le_of_ae_eq_Ioc`).
- [`Deficit/Benchmarks.lean`](Papers/arxiv_2511_12218/Deficit/Benchmarks.lean): Section 3.2 compiling atomless-density counterexample (`exists_counterexample_unedited_deficit_bound`) showing the necessity of the `(0, y)` tail-difference term at `y = 1`, and **Example 2** (`erlang33Law`, `hyperexpDeficitLaw`, `deficitTail_unitMean_benchmark_bound`) + **Remark 2**.
- [`PerturbedRiskProcess/Surplus.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Surplus.lean): Section 4 diffusion-perturbed surplus process `perturbedSurplus`, total ruin probability `perturbedRuinProb` (`\psi_t`), oscillation ruin probability `oscillationRuinProb` (`\psi_d`), claim ruin probability `claimRuinProb` (`\psi_s`), maximal aggregate loss `perturbedMaxAggregateLoss`, and zero-reserve identity (`\psi_d(0) = 1`, `\psi_s(0) = 0`).
- [`PerturbedRiskProcess/AuxiliaryTail.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/AuxiliaryTail.lean): Section 4 & Section 4.1 oscillation record-high law `oscillationLaw` (`H_1 = \mathrm{Exp}(c / D)`), claim-oscillation convolution `oscillationClaimLaw` (`A = H_1 * H_2`) and density `oscillationClaimDensity`, Tsai's compound-geometric auxiliary survival tail `perturbedAuxTail` (`\overline{K}(u)`), total ruin convolution tail `perturbedConvolutionTail` (`\overline{K * H_1}(u)`), defective renewal equation `perturbedAuxTail_eq_renewal`, and renewal operator `perturbedRenewalOp` (`T_d`).
- [`PerturbedRiskProcess/Continuity.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Continuity.lean): Section 4.1 contraction estimate `supDist_perturbedRenewalOp_le`, `L^1` density bound `integral_abs_sub_oscillationClaimDensity_le`, **Theorem 3** (`supDist_perturbedAuxTail_le`), total ruin continuity bound `supDist_perturbedConvolutionTail_le`, and **Example 3** (`hyperexpExample3Law`, `perturbedAuxTail_exp_vs_hyperexp_bound`).
- [`PerturbedRiskProcess/Iteration.lean`](Papers/arxiv_2511_12218/PerturbedRiskProcess/Iteration.lean): Section 4.2 Banach fixed-point iterates `perturbedAuxIter` (`\overline{K}_n = T_d^n \overline{K}_0`), uniform convergence `tendsto_supDist_perturbedAuxIter`, **Lemma 1** (`perturbedAuxIter_const_eq`), **Remark 3** (`perturbedAuxIter_claimLoadRatio_eq`, `tendsto_perturbedAuxIter_claimLoadRatio`), **Example 4** two-exponential closed-form solution (`perturbedAuxTail_expMeasure_eq`) and `Erlang(2, \beta)` iterative Poisson-tail formula (`perturbedAuxIter_expMeasure_erlang2`, `example4_table2_and_table3_exact`), and joint non-vacuity verification (`joint_nonvacuity_all_main_theorems`).

## Scope & Verification Notes

- Every definition, lemma, proposition, theorem, corollary, and analytical example in the compiled source of `arXiv:2511.12218v1` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Where two theorem statements in `arXiv:2511.12218v1` omit positive terms that are required for mathematical validity (Theorem 1 / Remark 1 and Theorem 2), the formalization proves the sharp amended inequalities and includes compiling counterexamples on genuine continuous distributions showing that the unedited expressions fail; see `## Formalization Notes` for full details.
- Numerical tables (Tables 1–5) are formalized via the exact analytical expressions and symbolic bounds from which their entries are computed.
