# Formalization of `arXiv:2501.03270v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kosto V. Mitov and Nikolay M. Yanev, *"Markov branching process with infinite variance and non-homogeneous immigration with infinite mean"* (`arXiv:2501.03270v1`, submitted 2025-01-04).

## Formalization Notes

The following five printed statements in `main.tex` (`arXiv:2501.03270v1`) do not hold as stated under the paper's standing assumptions. Each is disproved on genuine critical processes in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean) and replaced by the sharp corrected statement in [`Model.lean`](Papers/arxiv_2501_03270/Model.lean), [`LimitTheorems.lean`](Papers/arxiv_2501_03270/LimitTheorems.lean), and [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean).

1. **Boundary condition $\Phi(t; 0) = 1$ in Eq. `(2)` (`main.tex:217`)**:
   - *Printed statement*: Equation `(2)` states $\Phi(t; s) = \exp(-\int_0^t r(t - u)(1 - g(F(u; s)))\,\mathrm{d}u)$ with $\Phi(t; 0) = 1$.
   - *Correction*: At $s = 0$, $\Phi(t; 0) = \exp(-I(t; 0)) = 1 - P_t < 1$ whenever $t > 0$ and $\int_0^t r(t - u)q(u)\,\mathrm{d}u > 0$ (disproved in `erratum_eq_2_phi_zero_lt_one` in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean); corrected formula in `IsCriticalMBPNPI.prob_pos_eq` in [`Model.lean`](Papers/arxiv_2501_03270/Model.lean)).

2. **Conditional CDF convergence at $x = 0$ in Theorem 5.1-(iii) (`main.tex:694`) and Theorem 5.3 (`main.tex:978`)**:
   - *Printed statement*: Theorem 5.1-(iii) states $\lim_{t \to \infty} \mathbb{P}\{Y(t)/W(\mu t) \le x \mid Y(t) > 0\} = (dQ + R D(\alpha, \gamma; x)) / (dQ + R)$ for all $x \ge 0$, and Theorem 5.3 states $\lim_{t \to \infty} \mathbb{P}\{Y(t)/W(\mu t) \le x \mid Y(t) > 0\} = D_{\gamma, d}(x)$ for all $x \ge 0$.
   - *Correction*: On the event $\{Y(t) > 0\}$, $Y(t)/W(\mu t) > 0$ almost surely, so the finite-$t$ conditional CDF at $x = 0$ is identically $0$ for all large $t$, whereas the limit CDFs evaluate to $w = dQ / (dQ + R) > 0$ at $x = 0$ when $d > 0$ and to $d / (1 + d) > 0$ at $x = 0$ when $d > 0$. Convergence holds for all $x > 0$ (disproved at $x = 0$ in `erratum_thm_5_1_iii_cdf_zero_fails` and `erratum_thm_5_3_cdf_zero_fails` in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean); sharp results for $x > 0$ in `IsCriticalMBPNPI.theorem_5_1_iii` in [`LimitTheorems.lean`](Papers/arxiv_2501_03270/LimitTheorems.lean) and `IsCriticalMBPNPI.theorem_5_3_cdf` in [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean)).

3. **Normalizing factor $W(t)$ instead of $W(\mu t)$ in Theorem 5.5-(i)–(ii) (`main.tex:1201,1213`)**:
   - *Printed statement*: Theorem 5.5-(i)–(ii) normalizes $Y(t)$ by $W(t)$ while writing the limiting Laplace transforms without a $\mu$-scaling factor.
   - *Correction*: Since $W(\mu t)/W(t) \to \mu^{1/\gamma}$, normalizing by $W(t)$ shifts the Laplace parameter $\lambda$ to $\mu^{1/\gamma}\lambda$, which differs strictly from the stated limit whenever $\mu \ne 1$. The stated limits hold for $Y(t)/W(\mu t)$ (disproved for $Y(t)/W(t)$ in `erratum_thm_5_5_i_wrong_norm_mu_ne_one` in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean); corrected results in `IsCriticalMBPNPI.theorem_5_5_i_laplace`, `IsCriticalMBPNPI.theorem_5_5_i_cdf`, `IsCriticalMBPNPI.theorem_5_5_ii_laplace`, and `IsCriticalMBPNPI.theorem_5_5_ii_cdf` in [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean)).

4. **Exponent $1 - \theta$ instead of $-\alpha/\gamma$ in Theorem 5.5-(ii) (`main.tex:1220,1278`)**:
   - *Printed statement*: Theorem 5.5-(ii) writes $(u\lambda^\gamma + 1)^{1 - \theta}$ inside the integral defining $\hat{D}_2(\lambda)$ (and $(1 - u)^\theta$ at `main.tex:1278`).
   - *Correction*: On the boundary $\theta + \alpha/\gamma = 1$, the integrand carries $(1 - u)^{-\theta}(u\lambda^\gamma + 1)^{-\alpha/\gamma} = (1 - u)^{-\theta}(u\lambda^\gamma + 1)^{-(1 - \theta)}$. With the positive exponent $+ (1 - \theta)$, the integral grows with $\lambda$ and makes the printed formula strictly negative for large $\lambda$ (disproved at $\theta = 1/2, \alpha = 1/4, \gamma = 1/2, K = 1, \lambda = 16$ in `erratum_thm_5_5_ii_printed_exponent_negative` in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean); corrected formula in `IsCriticalMBPNPI.theorem_5_5_ii_laplace` in [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean)).

5. **Normalizing factor $\overleftarrow{\Psi}(W(t))$ instead of $\overleftarrow{\Psi}(R(t))$ in Theorem 5.5-(iii) (`main.tex:1225`)**:
   - *Printed statement*: Theorem 5.5-(iii) normalizes $Y(t)$ by $\overleftarrow{\Psi}(W(t))$ when $0 < \theta < 1$, $0 < \alpha/\gamma < 1$, and $t r(t) q(t) \to \infty$.
   - *Correction*: As shown in the proof (`main.tex:1292–1311`) and in Comment 5.5, the unconditional limit $e^{-\lambda^\alpha}$ requires normalizing by $\overleftarrow{\Psi}(R(t))$ (of regular-variation index $(1 - \theta)/\alpha$), whereas $\overleftarrow{\Psi}(W(t))$ has regular-variation index $1/(\gamma\alpha) \ne (1 - \theta)/\alpha$ whenever $\theta + 1/\gamma \ne 1$ (disproved in `erratum_thm_5_5_iii_psiInv_W_vs_R` in [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean); corrected results in `IsCriticalMBPNPI.theorem_5_5_iii_laplace`, `IsCriticalMBPNPI.theorem_5_5_iii_cdf_of_lt_one`, and `IsCriticalMBPNPI.comment_5_5_normalizing_indices` in [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean)).

## Source & Attribution

- **Title**: *Markov branching process with infinite variance and non-homogeneous immigration with infinite mean*
- **Author(s)**: Kosto V. Mitov, Nikolay M. Yanev
- **Copyright**: Copyright © 2025 Kosto V. Mitov, Nikolay M. Yanev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03270 (`arXiv:2501.03270v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, remarks, and comments from Sections 1–5 of `main.tex` (`arXiv:2501.03270v1`) are formalized under `namespace Papers.arxiv_2501_03270` under standard Lean axioms. The Feller Tauberian tail-decay asymptotics in `comment_5_1_ii_tail` (Comment 5.1-(ii)) and `comment_5_3_tail` (Comment 5.3) explicitly include the non-endpoint restriction $\alpha < 1$ and $\gamma < 1$, respectively, as required by Feller's Tauberian theorem (Vol. 2, Ch. XIII, eq. `(5.20)`), and `IsCriticalMBPNPI.theorem_5_5_iii_cdf_of_eq_one` records the degenerate $\delta_0$ limit when $0 < \theta < 1$ and $\alpha = 1$ (where $\gamma \in (0, 1]$ forces $\alpha / \gamma \ge 1$).

## Module Overview

- [`Model.lean`](Papers/arxiv_2501_03270/Model.lean): Critical Markov branching process with non-homogeneous Poisson immigration (`IsCriticalMBPNPI`), Kolmogorov backward equation, Sevastyanov–Yanev PGF formula, scale functions $V(x)$ and $W(y)$, tail scale $\Psi(x)$ and generalized inverse $\overleftarrow{\Psi}(y)$, and Proposition 3.1.
- [`KernelAsymptotics.lean`](Papers/arxiv_2501_03270/KernelAsymptotics.lean): Regular variation and asymptotic equivalences for $V(x)$, $W(y)$, $q(t; s)$, $q(t)$, $Q(t)$, $\Delta(s)$, and $Q$ (Lemmas 3.1–3.2 and Comments 3.1–3.2).
- [`NonExtinction.lean`](Papers/arxiv_2501_03270/NonExtinction.lean): Asymptotic behavior of the non-extinction probability $P_t = \mathbb{P}\{Y(t) > 0\}$ across all parameter regimes (Theorems 4.1–4.3 and Comments 4.1–4.3).
- [`LimitTheorems.lean`](Papers/arxiv_2501_03270/LimitTheorems.lean): Stationary limit distribution for integrable $r$ and $q$, and conditional scaling limits when $\theta > 1$ (Theorems 5.1–5.2, Remark 5.1, and Comments 5.1–5.2).
- [`LimitTheoremsCritical.lean`](Papers/arxiv_2501_03270/LimitTheoremsCritical.lean): Conditional and unconditional scaling limits on the boundary $\theta = 1$ and in the sub-unit regime $0 < \theta < 1$ (Theorems 5.3–5.5 and Comments 5.3–5.5).
- [`TauberianHelpers.lean`](Papers/arxiv_2501_03270/TauberianHelpers.lean): Feller Tauberian tail-decay and dominated-convergence helpers used in Comments 5.1-(ii), 5.3, and 5.5-(i)–(ii).
- [`Witnesses.lean`](Papers/arxiv_2501_03270/Witnesses.lean): Non-degenerate critical process instantiations using generalized Sibuya offspring and immigrant laws (`genSibuyaPMF`), critical binary offspring (`criticalBinaryPMF`), and shifted power-law Poisson intensity $r(t) = c (t + 1)^{-\theta}$, verifying joint theorem hypotheses across regimes.
- [`Errata.lean`](Papers/arxiv_2501_03270/Errata.lean): Formal disproofs on genuine processes of five printed statement slips in `arXiv:2501.03270v1` (documented in `## Formalization Notes`).

## Correspondence with `arXiv:2501.03270v1`

| Paper Item | Compiled Location | Lean Declaration (`Papers.arxiv_2501_03270`) |
| --- | --- | --- |
| Model & Eqs. `(1)`–`(10)` | Sections 1–2 | `IsCriticalMBPNPI`, `cumIntensity`, `qZero`, `cumQ`, `deltaTotal`, `qTotal`, `immigrantScalePsi`, `immigrantScalePsiInv` |
| Proposition 3.1 | Section 3 | `IsCriticalMBPNPI.proposition_3_1` |
| Lemma 3.1 & Comment 3.1 | Section 3 | `IsCriticalMBPNPI.lemma_3_1`, `IsCriticalMBPNPI.comment_3_1_finite_offspring_variance` |
| Lemma 3.2 & Comment 3.2 | Section 3 | `IsCriticalMBPNPI.lemma_3_2`, `IsCriticalMBPNPI.comment_3_2_finite_immigrant_mean` |
| Theorem 4.1 & Comment 4.1 | Section 4 | `IsCriticalMBPNPI.theorem_4_1`, `IsCriticalMBPNPI.comment_4_1_gt_right`, `IsCriticalMBPNPI.comment_4_1_gt_left`, `IsCriticalMBPNPI.comment_4_1_eq_gt_one`, `IsCriticalMBPNPI.comment_4_1_eq_one` |
| Theorem 4.2 & Comment 4.2 | Section 4 | `IsCriticalMBPNPI.theorem_4_2_i`, `IsCriticalMBPNPI.theorem_4_2_ii`, `IsCriticalMBPNPI.comment_4_2_i`, `IsCriticalMBPNPI.comment_4_2_ii` |
| Theorem 4.3 & Comment 4.3 | Section 4 | `IsCriticalMBPNPI.theorem_4_3_i`, `IsCriticalMBPNPI.theorem_4_3_ii`, `IsCriticalMBPNPI.theorem_4_3_iii`, `IsCriticalMBPNPI.comment_4_3_gt`, `IsCriticalMBPNPI.comment_4_3_eq` |
| Theorem 5.1, Remark 5.1 & Comment 5.1 | Section 5 | `stationaryLimitPMF`, `pgf_stationaryLimitPMF`, `IsCriticalMBPNPI.theorem_5_1_i`, `IsCriticalMBPNPI.theorem_5_1_ii`, `IsCriticalMBPNPI.theorem_5_1_iii`, `IsCriticalMBPNPI.remark_5_1_stationary_pgf`, `IsCriticalMBPNPI.comment_5_1_explicit_power_law`, `IsCriticalMBPNPI.comment_5_1_log_boundary`, `IsCriticalMBPNPI.comment_5_1_ii_tail` |
| Theorem 5.2 & Comment 5.2 | Section 5 | `IsCriticalMBPNPI.theorem_5_2_i`, `IsCriticalMBPNPI.theorem_5_2_ii`, `IsCriticalMBPNPI.comment_5_2` |
| Theorem 5.3 & Comment 5.3 | Section 5 | `IsCriticalMBPNPI.theorem_5_3_laplace`, `IsCriticalMBPNPI.theorem_5_3_cdf`, `IsCriticalMBPNPI.theorem_5_3_cdf_of_eq_zero`, `IsCriticalMBPNPI.comment_5_3_atom_zero`, `IsCriticalMBPNPI.comment_5_3_tail` |
| Theorem 5.4 & Comment 5.4 | Section 5 | `IsCriticalMBPNPI.theorem_5_4_i_laplace`, `IsCriticalMBPNPI.theorem_5_4_i_cdf`, `IsCriticalMBPNPI.theorem_5_4_ii_pgf`, `IsCriticalMBPNPI.theorem_5_4_ii_pmf`, `IsCriticalMBPNPI.comment_5_4_coincidence` |
| Theorem 5.5 & Comment 5.5 | Section 5 | `IsCriticalMBPNPI.theorem_5_5_i_laplace`, `IsCriticalMBPNPI.theorem_5_5_i_cdf`, `IsCriticalMBPNPI.theorem_5_5_ii_laplace`, `IsCriticalMBPNPI.theorem_5_5_ii_cdf`, `IsCriticalMBPNPI.theorem_5_5_iii_laplace`, `IsCriticalMBPNPI.theorem_5_5_iii_cdf_of_lt_one`, `IsCriticalMBPNPI.theorem_5_5_iii_cdf_of_eq_one`, `IsCriticalMBPNPI.comment_5_5_normalizing_indices`, `IsCriticalMBPNPI.comment_5_5_i_tail`, `IsCriticalMBPNPI.comment_5_5_ii_tail` |
