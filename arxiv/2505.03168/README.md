# Approximation of Markov Chain Expectations and the Key Role of Stationary Distribution Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain
Expectations and the Key Role of Stationary Distribution Convergence* (`arXiv:2505.03168`,
DOI `10.1017/jpr.2026.10093`, `main_in_template.tex`).

## Scope

This formalization covers **all sections, theorems, propositions, corollaries, remarks, and
examples** of `arXiv:2505.03168` in `Papers/arxiv_2505_03168/` under standard Lean axioms, using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for discrete- and continuous-state Markov
kernels, integral probability metrics, Wasserstein duality, random iterated function systems,
countable-state jump processes, and first-transition regenerative theory. All declarations reside
inside `namespace Papers.arxiv_2505_03168`. Three minor Case-1 statement discrepancies in the
source text are refuted by explicit counterexample theorems and repaired in full under
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *Approximation of Markov chain expectations and the key role of stationary distribution convergence*
- **Author(s)**: Peter W. Glynn, Zeyu Zheng
- **Copyright**: Copyright © 2026 Peter W. Glynn, Zeyu Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03168 (`arXiv:2505.03168v1`); DOI: https://doi.org/10.1017/jpr.2026.10093; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Section | Key Results Formalized |
| :--- | :--- | :--- |
| [Interchange.lean](Papers/arxiv_2505_03168/Interchange.lean) | Sec. 1–2 | IPM seminorms (`ipmDist`, `weightedBoundedSet`, `lipBoundedSet`), TV duality (`ipmDist_unitBoundedSet_eq_tvDist`), Remark 2.1–2.2, Theorem 1 (`tendsto_iSup_ipmDist_pow_of_interchange`), diagonal convergence, Proposition 1 (`tendsto_iSup_tvDist_pow_of_interchange`), lag-`m` covariances (`tendsto_iSup_abs_cov_sub_of_interchange`) |
| [CountableInterchange.lean](Papers/arxiv_2505_03168/CountableInterchange.lean) | Sec. 1–2 | Corollary 1 via Scheffé (`tendsto_iSup_tsum_abs_pow_sub_of_pointwise`), equivalence with diagonal convergence (`forall_tendsto_pow_seq_iff_tendsto_iSup_tsum_abs`), Remark 2.3 absorbing truncations (`truncateExtendKernel`), Corollary 2 weighted interchange (`tendsto_iSup_tsum_weighted_abs_pow_sub`), `ℕ` catastrophic-reset benchmark (`resetKernel`) |
| [LipschitzWeak.lean](Papers/arxiv_2505_03168/LipschitzWeak.lean) | Sec. 2 | Random IFS `Lip_b(1)` inclusion (`hasFunctionInclusion_lipBoundedSet_one_of_randomIFS`), Remark 2.4 `W_1` duality (`ipmDist_lipSet_one_eq_wassersteinEDist_toReal`), Proposition 2 (`tendsto_iSup_ipmDist_lipBoundedSet_pow_of_weak_interchange`), Example 2.1 `GI/G/1` Lindley queue (`tendsto_iSup_ipmDist_lipBoundedSet_lindleyKernel_pow`, `exists_lindley_monotone_interchange_witness`) |
| [ContractiveIFS.lean](Papers/arxiv_2505_03168/ContractiveIFS.lean) | Sec. 2 | Example 2.2 contractive random IFS (`randomIFSKernel`, `betaIFS`, `betaIFSLimit`, `tendsto_iSup_ipmDist_lipBoundedSet_contractiveIFS_pow`, `exists_contractiveIFS_interchange_witness`) |
| [FirstTransition.lean](Papers/arxiv_2505_03168/FirstTransition.lean) | Sec. 3 | Extended `ℝ≥0∞` first-transition expectation (`firstTransitionExpectation`), Bellman equation (3.2) & minimality, excursion renewal identities (Eqs. `(3.4)`–`(3.8)`), cylinder TV convergence, and Sec. 3 mean-hitting-time discrepancy (`exists_markovKernel_meanHittingTime_ne_firstTransitionExpectation`, repair `firstTransitionExpectation_zero_indicator_one`) |
| [FirstTransitionLimits.lean](Papers/arxiv_2505_03168/FirstTransitionLimits.lean) | Sec. 3 | Dominated prefix-sum convergence (`tendsto_of_dominated_prefix_tsum_seq`), Theorem 2 (`tendsto_firstTransitionExpectation_of_unitBounded`), regenerative cycle ratio & Proposition 3 (`tendsto_firstTransitionExpectation_of_weighted`), and `ℕ` first-transition benchmark (`tendsto_firstTransitionExpectation_resetKernel_linear`) |
| [Counterexample.lean](Papers/arxiv_2505_03168/Counterexample.lean) | Sec. 4 | `[0, 1]` counterexample (`ceKernel`, `ceUnifOrbit`), Cesàro TV convergence, Proposition 2 hypotheses `(4.2)`–`(4.5)`, Eq. `(4.1)` discrepancy (`exists_ceKernel_paperStepCount_ne_dirac_one`) + sharp repair (`ceKernel_pow_repairedStepCount_add_one`), failure of `Lip_b(1)` inclusion and diagonal/strong interchange, Feller modification (`ceFellerKernel`, `continuous_ceFellerKernel`), and periodic `ℕ` remark (`exists_periodic_countable_interchange_counterexample`) |
| [JumpProcesses.lean](Papers/arxiv_2505_03168/JumpProcesses.lean) | Sec. 5 | Embedded jump chain convergence, skeleton interchange (`tendsto_iSup_tvDist_jumpTransitionKernel_nat`), Proposition 4 (`tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange`), continuous-time exit/re-entry reduction (`ctmcFirstTransitionExpectation_eq_embedded`), continuous-time cycle ratios, and Sec. 5 cycle-occupation discrepancy (`twoStateFlipQ_erratum_unnormalized_cycle`) |
| [JumpFirstTransition.lean](Papers/arxiv_2505_03168/JumpFirstTransition.lean) | Sec. 5 | Continuous-time excursion decomposition, eventual holding-rate positivity, Proposition 5 (`tendsto_ctmcFirstTransitionExpectation_of_weighted`, `.toReal`, `unitBoundedSet`), and `ℕ` jump truncation benchmark (`truncNatResetStepQ`, `tendsto_ctmcFirstTransitionExpectation_truncNatResetStepQ_linear`) |

## Formalization Notes

Three minor Case-1 statement discrepancies in `main_in_template.tex`
(`arXiv:2505.03168`) are refuted by explicit standard-Lean-axioms counterexample theorems and
repaired in full so all downstream theorems and examples hold intact:

1. **Section 3 — Mean Hitting Time Recovery (`main_in_template.tex:457`)**:
   - *Source statement*: After defining $u_n^*(x) = \mathbb{E}_{n, x}[\sum_{j=0}^{T} \exp(-\sum_{k=0}^{j-1} \alpha(X_k)) r(X_j)]$ with $T = \inf\{n \ge 0 : X_n \in C^c\}$ (Eq. `(3.1)`), the text states that setting $\alpha(y) = 0$ and $r = e$ gives the mean hitting time of $C_n^c$ starting from $x$.
   - *Discrepancy & counterexample*: Because the sum in Eq. `(3.1)` includes $j = T$ when $T < \infty$, setting $\alpha \equiv 0$ and $r \equiv 1$ yields $u_n^*(x) = \mathbb{E}_{n, x}[T] + \mathbb{P}_{n, x}(T < \infty)$ (`Papers.arxiv_2505_03168.firstTransitionExpectation_zero_one`), exceeding $\mathbb{E}_{n, x}[T]$ by $1$ when $T < \infty$ almost surely. `Papers.arxiv_2505_03168.exists_markovKernel_meanHittingTime_ne_firstTransitionExpectation` (`FirstTransition.lean`) exhibits the irreducible two-state flip chain `boolFlipKernel` on `Bool` with $C = \{\mathrm{true}\}$ satisfying all Section 3 and Theorem 2 hypotheses, where $\mathbb{E}_{\mathrm{true}}[T] = 1$ while $u^*( \mathrm{true}) = 2$ and $\mathbb{E}_{\mathrm{false}}[T] = 0$ while $u^*(\mathrm{false}) = 1$.
   - *Sharp repair*: Setting $\alpha \equiv 0$ and $r = \mathbf{1}_C$ (`C.indicator 1`) drops the terminal $j = T$ summand and gives $u_n^*(x) = \mathbb{E}_{n, x}[T]$ identically (`Papers.arxiv_2505_03168.firstTransitionExpectation_zero_indicator_one`). Theorem 2 and Proposition 3 remain unaffected since $r = \mathbf{1}_C \in \mathcal{F}_e$.

2. **Section 4 — Hitting Step Count in Eq. `(4.1)` (`main_in_template.tex:591-596`)**:
   - *Source statement*: For $x \in (2^{-n}, 1]$, the text writes $m_n(x) \triangleq n - \lfloor \log_2 x \rfloor$ and $P_{n, x}(X_{m_n(x) + 1} \in \cdot) = \delta_1(\cdot)$.
   - *Discrepancy & counterexample*: For $x \in (2^{-n}, 1]$, $\log_2 x \le 0$, so $n - \lfloor \log_2 x \rfloor$ overcounts the halvings needed to reach $(2^{-n-1}, 2^{-n}]$ whenever $x$ is not an integer power of $2$. `Papers.arxiv_2505_03168.exists_ceKernel_paperStepCount_ne_dirac_one` (`Counterexample.lean`) verifies at $n = 1$ and $x = 3 / 4 \in (2^{-1}, 1]$ on `ceKernel 1` (with unique stationary distribution `ceUnifOrbit 1`) that `paperStepCount 1 (3 / 4) = 2`, yet `(ceKernel 1 ^ 3) (3 / 4) = Measure.dirac (1 / 2) ≠ Measure.dirac 1`.
   - *Sharp repair*: Setting `repairedStepCount n x := Int.toNat (Int.ceil (n + Real.logb 2 x))` ($\lceil n + \log_2 x \rceil$) yields `(ceKernel n ^ (repairedStepCount n x + 1)) x = Measure.dirac ceOne` for every $n \in \mathbb{N}$ and $x \in (2^{-n}, 1]$ (`Papers.arxiv_2505_03168.ceKernel_pow_repairedStepCount_add_one`), with `repairedStepCount n x + 1 → ∞` as $n \to \infty$, preserving all Section 4 counterexample conclusions.

3. **Section 5 — Unnormalized Continuous-Time Cycle Occupation Identity (`main_in_template.tex:726`)**:
   - *Source statement*: Line 726 displays $\pi_n(y) = \mathbb{E}_{n, x} \int_0^{\tau(x)} \mathbb{I}(X(t) = y)\,dt$ without dividing by the mean return time $\mathbb{E}_{n, x}[\tau(x)] = (\pi_n(x) \lambda_n(x))^{-1}$ (whereas line 730 for general $w \ge 0$ properly divides by $\mathbb{E}_{n, x}[\tau(x)]$).
   - *Discrepancy & counterexample*: For a non-explosive irreducible positive-recurrent jump process with holding rates $\lambda_n(x) = -Q_n(x, x) > 0$, the expected cycle occupation integral equals $\pi_n(y) \cdot \mathbb{E}_{n, x}[\tau(x)] = \frac{\pi_n(y)}{\pi_n(x) \lambda_n(x)}$ (`Papers.arxiv_2505_03168.lintegral_indicator_ctmcReentryTime_eq`), not $\pi_n(y)$. `Papers.arxiv_2505_03168.twoStateFlipQ_erratum_unnormalized_cycle` (`JumpProcesses.lean`) exhibits `twoStateFlipQ 1` on `Bool` (unique stationary law `twoStateFlipUniform` assigning mass $1 / 2$ to `true`), where at $x = y = \mathrm{true}$ the expected cycle integral equals $1 \ne 1 / 2$ while $\mathbb{E}[\tau(\mathrm{true})] = 2$.
   - *Sharp repair*: Dividing by $\mathbb{E}_{n, x}[\tau(x)]$ recovers $\pi_n(y)$ (`Papers.arxiv_2505_03168.lintegral_indicator_ctmcReentryTime_eq` and `Papers.arxiv_2505_03168.ctmcCycleRatio_eq`); Proposition 5 relies on the normalized formula at line 730 and holds in full.

In addition, the following minor typographical slips in `main_in_template.tex`
are resolved quietly in the formalization:

* Line 70 (Eq. `(1.4)`): `P_n^n(x, y)` reads as `P_n^m(x, y)` (`m → ∞` inner limit).
* Lines 292 & 297 (Proof of Corollary 2): `r → ∞` reads as `b → ∞` (`b` is the truncation level).
* Lines 383 & 389 (Example 2.2): condition (b) writes `\le \infty` for `<\infty`, and line 389
  refers to condition (b) instead of contraction condition (a) (`r < 1`) for `Lip_b(1)` inclusion.
* Line 602 (Section 4): the Cesàro limit to $\pi_n$ prints `as n → ∞` instead of `as m → ∞`.
* Line 627 (Section 4): the Feller interpolation interval prints `(2^{-n+1}, 2^{-n})` with swapped
  endpoints for `(2^{-n}, 2^{-n+1})`.
* Line 706 (Proof of Proposition 4): `T_{m-1} \le t < T_{m+1}` reads as `T_m \le t < T_{m+1}` (the
  disjoint holding intervals `[T_m, T_{m+1})`).
