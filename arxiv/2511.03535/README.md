# Asymptotics of the Location MLE for the Pearson Type VII Distribution (`arXiv:2511.03535v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Kazuki Okamura, *Asymptotics of the maximum likelihood estimator of the location parameter of Pearson Type VII distribution*, Sankhya A 88, 670–711 (2026), `arXiv:2511.03535v2` (`loc-MLE-Pearson7-revision-arXiv-v2.tex`).

### 1. Endpoint $x = 0$ in Lemma 5.7

- **Location**: `loc-MLE-Pearson7-revision-arXiv-v2.tex:1072-1076` (`\label{lem:Petrov-2}`, `arXiv:2511.03535v2`).
- **Compiled statement**: For i.i.d. random variables $(Z_i)_{i \ge 1}$ with $|Z_1| \le M$ a.s., $E[Z_1] = 0$, and $\sigma^2 \coloneqq \mathrm{Var}(Z_1) > 0$, the lemma states that for every $\eta > 0$ there exists $r > 0$ such that for every $x \in [0, r]$ there exists $N$ such that for all $n \ge N$,
  $$P\!\left(\sum_{i=1}^{n} Z_i \ge n x\right) \ge \exp\!\left(-\frac{n x^2}{2\sigma^2}(1 + \eta)\right).$$
- **Note**: The closed left endpoint $x = 0$ is included in $x \in [0, r]$. At $x = 0$, the right-hand side evaluates to $\exp(0) = 1$, which would require $P(\sum_{i=1}^n Z_i \ge 0) = 1$ for all sufficiently large $n$. This fails for any non-degenerate mean-zero bounded i.i.d. sequence; for example, for i.i.d. symmetric Rademacher variables $Z_i \in \{-1, +1\}$ ($M = 1$, $E[Z_1] = 0$, $\sigma^2 = 1 > 0$), the all-negative event $\{Z_1 = \dots = Z_n = -1\}$ has probability $2^{-n} > 0$, so $P(\sum_{i=1}^n Z_i \ge 0) \le 1 - 2^{-n} < 1$ for every $n \ge 1$.
- **Formalized counterexample**: Proved under standard Lean axioms in `Papers/arxiv_2511_03535/BahadurEfficiency.lean` as `Papers.arxiv_2511_03535.not_petrov_lemma_2_at_zero` and `Papers.arxiv_2511_03535.not_petrov_lemma_2_literal` on an i.i.d. Rademacher sequence.
- **Adjusted formulation and downstream impact**: Restricting the interval to $x \in (0, r]$ makes the statement true; this sharp version is proved in `Papers.arxiv_2511_03535.petrov_lemma_2_repaired` (derived from `ProbabilityTheory.petrov_lower_tail_bounded_iid` in `PaperLib/Probability/LargeDeviations/PetrovBoundedTail.lean`). Every downstream use in Section 5 (Theorem 1.4) applies the lemma at strictly positive deviations $x = -G_m(\epsilon) > 0$ or $x = -G_m(\epsilon / a_n) > 0$, so all main theorems of the paper hold verbatim without change.

## Source & Attribution

- **Title**: *Asymptotics of the maximum likelihood estimator of the location parameter of Pearson Type VII distribution*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2026 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03535 (`arXiv:2511.03535v2`); DOI: https://doi.org/10.1007/s13171-026-00438-9; Sankhya A 88, 670-711 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, propositions, and all six main theorems (Sections 1–7) of Kazuki Okamura's paper (`loc-MLE-Pearson7-revision-arXiv-v2.tex`, `arXiv:2511.03535v2`). Section 8 consists solely of R numerical simulation tables and contains no mathematical theorems.

All declarations in `Papers.arxiv_2511_03535` and all supporting library modules are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). A minor closed-endpoint discrepancy ($x \in [0, r]$ vs. $x \in (0, r]$) in Lemma 5.7 is documented in `## Formalization Notes` together with a formalized Rademacher counterexample and adjusted formulation; all six main theorems hold verbatim.

## Module Structure

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Probability/Distributions/PearsonVII.lean` — Canonical Pearson Type VII distribution `ProbabilityTheory.pearsonVIIMeasure`, density, normalization, Student-$t$ and Cauchy identifications, moment integrability, tail bounds, and exact score/Fisher-information integrals.
- `PaperLib/Probability/LargeDeviations/PetrovBoundedTail.lean` — Petrov's non-asymptotic upper and uniform lower exponential tail inequalities for bounded centered i.i.d. sums (`ProbabilityTheory.petrov_upper_tail_bounded_iid`, `ProbabilityTheory.petrov_lower_tail_bounded_iid_uniform`, `ProbabilityTheory.petrov_lower_tail_bounded_iid`).
- `PaperLib/Probability/Independence/KolmogorovLIL.lean` — Kolmogorov's law of the iterated logarithm for bounded centered i.i.d. sums (`ProbabilityTheory.kolmogorov_lil_bounded_iid`).

### Paper Modules (`Papers/arxiv_2511_03535/`)

All paper declarations live in `namespace Papers.arxiv_2511_03535` and are re-exported by `Papers/arxiv_2511_03535.lean`:

- `Papers/arxiv_2511_03535/Defs.lean` — Empirical and population negative log-likelihoods (`empNegLogLik`, `expectedLoss`), Fréchet mean set (`frechetMeanSet`), score kernel and derivatives (`scoreKernel`, `empScore`, `expectedScore`, `scoreVariance`), location MLE predicate (`IsLocationMLE`, `IsLocationMLEFamily`), location-shift equivariance, measurable MLE existence (`exists_isLocationMLEFamily`), non-vacuity witness (`exists_pearsonVII_iid_model`), Lipschitz/Taylor bounds, and exact evaluations at $t = 0$.
- `Papers/arxiv_2511_03535/StrongConsistency.lean` — Section 2 and Theorem 1.1: coercive lower bound, boundedness of minimizers, uniform law of large numbers on compact sets, uniqueness of the population minimizer $C_{\nu_m} = \{0\}$, stability of minimizers, confinement proposition, and strong consistency `mle_strong_consistency`.
- `Papers/arxiv_2511_03535/ScoreConcentration.lean` — Score and score-derivative Hoeffding concentration (`lem:lv2-Azuma`, `lem:lv3-Azuma`), local strict monotonicity of $G_m$ around $0$ (`lem:decreasing-origin`, `rM2`, `cM2`), Taylor and variance asymptotics (`lem:GH-epsilon`, `eq:asymp-GH`, `eq:G-over-H`), and the CLT/Slutsky limit for $\sqrt{n} D_n(y / \sqrt{n})$.
- `Papers/arxiv_2511_03535/LossTailBounds.lean` — Expected-loss asymptotics (`lem:tilde-F-asymptotics`, `eq:F-asymptotics`) and empirical-loss exponential and polynomial tail bounds (`lem:pre-interporation-tail`, `lem:interpolation-tail`, `lem:origin-small`, `lem:pre-interporation-tail-2`, `lem:interpolation-tail-2`, `lem:origin-small-2`).
- `Papers/arxiv_2511_03535/AsymptoticNormality.lean` — Eventual uniqueness (`prop:non-cpt-unique-stable`), localization event `goodEvent` ($\mathcal{A}_n$), exponential decay of $P(\mathcal{A}_n^c)$ and score-tail comparison (`eq:diff-MLE-D`), and Theorem 1.2: `mle_asymptotic_normality`.
- `Papers/arxiv_2511_03535/Integrability.lean` — Section 6 and Theorem 1.5: fundamental tail decomposition (`eq:tail-fund`), polynomial tail decay, and $L^{c_m' n - 1}$ integrability `mle_integrability`.
- `Papers/arxiv_2511_03535/LawOfIteratedLogarithm.lean` — Section 4 and Theorem 1.3: LIL score decomposition (`eq:RST`), component limits (`eq:lim-R`, `eq:lim-S`, `eq:lim-T`), and `mle_law_of_iterated_logarithm`.
- `Papers/arxiv_2511_03535/BahadurEfficiency.lean` — Section 5 and Theorem 1.4: Petrov tail lemmas (`petrov_lemma_1`, repaired `petrov_lemma_2_repaired`), Rademacher counterexample to literal `lem:Petrov-2` at $x = 0$ (`not_petrov_lemma_2_at_zero`, `not_petrov_lemma_2_literal`), Bahadur efficiency upper/lower bounds (`mle_bahadur_efficiency_upper`, `mle_bahadur_efficiency_lower`), and moderate deviations (`mle_moderate_deviation`, `mle_bahadur_efficiency_and_moderate_deviation`).
- `Papers/arxiv_2511_03535/VarianceAsymptotics.lean` — Section 7 and Theorem 1.6: truncated quadratic CLT limit (`eq:AE-1st`), layer-cake tail representation (`eq:integral-AE-diff`), three-regime tail estimates (`eq:1st-integral-estimate`, `eq:2nd-integral-estimate`, `eq:3rd-integral-estimate`), and variance asymptotics `mle_variance_asymptotics` / `mle_variance_asymptotics_eq`.

## Main Theorem Correspondence

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2511_03535`) |
| --- | --- | --- |
| Theorem 1.1 (`thm:SLLN`) — Strong consistency | `loc-MLE-Pearson7-revision-arXiv-v2.tex:111-113` | `mle_strong_consistency` |
| Theorem 1.2 (`thm:CLT`) — Asymptotic normality | `loc-MLE-Pearson7-revision-arXiv-v2.tex:120-123` | `mle_asymptotic_normality` |
| Theorem 1.3 (`thm:LIL`) — Law of the iterated logarithm | `loc-MLE-Pearson7-revision-arXiv-v2.tex:134-136` | `mle_law_of_iterated_logarithm` |
| Theorem 1.4 (`thm:BH`) — Bahadur efficiency & moderate deviation | `loc-MLE-Pearson7-revision-arXiv-v2.tex:142-154` | `mle_bahadur_efficiency_and_moderate_deviation` |
| Theorem 1.5 (`thm:integrability`) — Polynomial tail & $L^p$ integrability | `loc-MLE-Pearson7-revision-arXiv-v2.tex:164-170` | `mle_integrability` |
| Theorem 1.6 (`thm:AE`) — Variance asymptotics | `loc-MLE-Pearson7-revision-arXiv-v2.tex:179-181` | `mle_variance_asymptotics` |
| Lemma 5.7 (`lem:Petrov-2`) — Endpoint $x = 0$ counterexample & repair | `loc-MLE-Pearson7-revision-arXiv-v2.tex:1072-1076` | `not_petrov_lemma_2_literal`, `petrov_lemma_2_repaired` |
