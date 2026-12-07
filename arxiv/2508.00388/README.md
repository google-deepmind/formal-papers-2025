# An Improved Copson Inequality (`arXiv:2508.00388`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An improved Copson inequality*
- **Author(s)**: Bikram Das, Atanu Manna
- **Copyright**: Copyright © 2025 Bikram Das, Atanu Manna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00388 (`arXiv:2508.00388v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, and proofs in Bikram Das and Atanu Manna, *An improved Copson inequality* (`arXiv:2508.00388`, compiled source `General_Copson_v4.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Extended improved discrete Hardy inequality (Section 1)**: For any finitely supported complex sequence $(A_n)_{n \ge 0}$ with $A_0 = 0$ and strictly positive real sequences $(\lambda_n)_{n \ge 1}$ and $(\mu_n)_{n \ge 1}$ (with boundary convention $\mu_0 = 0$),
  $$\sum_{n=1}^{\infty} w_n(\lambda, \mu) |A_n|^2 \le \sum_{n=1}^{\infty} \frac{|A_n - A_{n-1}|^2}{\lambda_n}, \qquad w_n(\lambda, \mu) = \frac{1}{\lambda_n} + \frac{1}{\lambda_{n+1}} - \frac{\mu_{n-1}}{\lambda_n \mu_n} - \frac{\mu_{n+1}}{\lambda_{n+1} \mu_n}.$$
- **Improved Hardy inequality with power weights $n^\alpha$ (Section 2)**: For $\alpha \in [0, 1)$, Lemma 2.1 (`one_add_two_rpow_sub_gt`) and Theorem 2.2 (`improved_power_hardy_le`, `improved_power_hardy`) establish the two-sided strict improvement
  $$\sum_{n=1}^{\infty} |A_n - A_{n-1}|^2 n^\alpha \ge \sum_{n=1}^{\infty} w_n(\alpha) |A_n|^2 > \frac{(\alpha - 1)^2}{4} \sum_{n=1}^{\infty} \frac{|A_n|^2}{n^2} n^\alpha$$
  for every nontrivial finitely supported sequence $A$ with $A_0 = 0$.
- **Improved Copson inequality for decreasing weights $(q_n)_{n \ge 1}$ (Section 3.1)**: For any positive non-increasing sequence $(q_n)_{n \ge 1}$ with partial sums $Q_n = \sum_{k=1}^n q_k$ and $\alpha \in [1/3, 1)$, Lemma 3.1 (`copsonBinomTerm_pos`), Lemma 3.2 (`copsonWeight_gt_of_antitone`), and Theorem 3.3 (`improved_decreasing_copson_le`, `improved_decreasing_copson`) establish
  $$\sum_{n=1}^{\infty} \frac{Q_n^\alpha |A_n - A_{n-1}|^2}{q_n} \ge \sum_{n=1}^{\infty} w_n(q, Q) |A_n|^2 > \frac{(\alpha - 1)^2}{4} \sum_{n=1}^{\infty} \frac{q_n}{Q_n^{2-\alpha}} |A_n|^2.$$
- **Improved Copson inequalities for increasing weights $q_n = n$ and $q_n = n^3$ (Section 3.2)**:
  - For $q_n = n$ with $S_n = \frac{n(n+1)}{2}$ and $\alpha \in [0, 1)$, Lemma 3.5 (`linear_third_deriv_domination`), Lemma 3.6 (`linearCopsonWeight_gt_of_Ico_17_50` and its full-range extension `linearCopsonWeight_gt`), and Theorem 3.4 (`improved_linear_copson_le`, `improved_linear_copson`) prove the two-sided strict improvement on all of $\alpha \in [0, 1)$.
  - For $q_n = n^3$ with $\hat{S}_n = \left(\frac{n(n+1)}{2}\right)^2$ and $\alpha \in [0, 1/2]$, Lemma 3.8 (`cubicCopsonWeight_gt`) and Theorem 3.7 (`improved_cubic_copson_le`, `improved_cubic_copson`) prove the corresponding two-sided strict improvement.

### Formalization Notes

- **Nontriviality condition for strict inequalities**: Following the standing convention stated in Section 1 of the preprint ("unless all $a_n$ is null"), the strict right-hand inequalities (`improved_power_hardy`, `improved_decreasing_copson`, `improved_linear_copson`, `improved_cubic_copson`) assume `A ≠ 0`, while companion `*_le` theorems hold for all finitely supported sequences with $A_0 = 0$ including $A = 0$.
- **Full-range proof of Theorem 3.4**: Theorem 3.4 is stated in the paper for $\alpha \in [0, 1)$, while Lemmas 3.5 and 3.6 establish the pointwise weight bound on $[17/50, 1)$. The formalization proves both Lemmas 3.5 and 3.6 on $[17/50, 1)$ and extends the pointwise weight bound to $[0, 1)$ (`linearCopsonWeight_gt`), establishing Theorem 3.4 across its full stated interval.
- **Auxiliary notation in Lemma 3.8**: In the proof of Lemma 3.8, the intermediate display for $V(n)$ writes $(1 + 2/n)^\alpha$ where $(1 + 2/n)^{2\alpha}$ is intended (matching $\hat{w}_n(n^3, S)$ in Theorem 3.7 and $V(x)$ immediately below); the formalization uses the consistent $(1 + 2/n)^{2\alpha}$ expression.
- **Sign in the proof of Lemma 3.1**: In the proof of Lemma 3.1 for $k = 6$, the prose on `[1/3, 27/50]` writes $J_2'(1/3) > 0$; in fact $J_2'(27/50) < 0$, so $J_2'$ is negative and $J_2$ is strictly decreasing on `[1/3, 27/50]` with $J_2(27/50) > 0$, yielding $J_2(\alpha) > 0$ on `[1/3, 27/50]` as claimed.

## Module Map

- [`Papers/arxiv_2508_00388.lean`](Papers/arxiv_2508_00388/): Root umbrella re-exporting all formalization modules.
- [`Papers/arxiv_2508_00388/Basic.lean`](Papers/arxiv_2508_00388/Basic.lean): Weight definitions (`extendedHardyWeight` aliasing `SequenceSpace.hardyPotentialWeight`, `copsonPartialSum`, `powerHardyWeight`, `copsonWeight`, `linearCopsonWeight`, `cubicCopsonWeight`), specialization bridges, `extended_improved_hardy` (instantiating `SequenceSpace.discrete_weighted_hardy_le_finsupp`), `copson_extended_hardy_le`, and calculus/series helpers.
- [`Papers/arxiv_2508_00388/PowerHardy.lean`](Papers/arxiv_2508_00388/PowerHardy.lean): Lemma 2.1 (`one_add_two_rpow_sub_gt`), pointwise weight bound (`powerHardyWeight_gt`), Theorem 2.2 (`improved_power_hardy_le`, `improved_power_hardy`), and non-vacuity instantiation.
- [`Papers/arxiv_2508_00388/DecreasingCopson.lean`](Papers/arxiv_2508_00388/DecreasingCopson.lean): Binomial expansion coefficients (`copsonBinomTerm`), Lemma 3.1 (`copsonBinomTerm_pos`), Lemma 3.2 (`copsonWeight_gt_of_antitone`), Theorem 3.3 (`improved_decreasing_copson_le`, `improved_decreasing_copson`), and harmonic-weight non-vacuity check.
- [`Papers/arxiv_2508_00388/IncreasingCopson.lean`](Papers/arxiv_2508_00388/IncreasingCopson.lean): Lemma 3.5 (`linear_third_deriv_domination`), Lemma 3.6 (`linearCopsonWeight_gt_of_Ico_17_50`, `linearCopsonWeight_gt`), Theorem 3.4 (`improved_linear_copson_le`, `improved_linear_copson`), Lemma 3.8 (`cubicCopsonWeight_gt`), Theorem 3.7 (`improved_cubic_copson_le`, `improved_cubic_copson`), and non-vacuity checks.
