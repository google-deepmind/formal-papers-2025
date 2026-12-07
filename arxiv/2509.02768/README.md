# Sequential Change Detection with Differential Privacy (`arXiv:2509.02768`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Liyan Xie and Ruizhi Zhang, *Sequential Change Detection With Differential Privacy*, `TIT_final.tex` (`arXiv:2509.02768v2`, DOI `10.1109/TIT.2025.3644744`, CC BY 4.0).

All 11 theorems, lemmas, and corollaries in the manuscript are faithfully formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive mathematical divergences. For Theorem 4 (relaxed $(\epsilon, \delta)$-DP of $\delta$-DP-CUSUM), the formalization makes explicit the implicit conventions of the paper: positive stopping-time index ($t > 0$), nonnegativity ($t \ge 0$) in the infimum defining $A_\delta$ (`tailQuantileLevel`), and differing-coordinate distributions $\mu, \mu' \in \{\mu_0, \mu_1\}$.

## Source & Attribution

- **Title**: *Sequential Change Detection With Differential Privacy*
- **Author(s)**: Liyan Xie, Ruizhi Zhang
- **Copyright**: Copyright © 2025 Liyan Xie, Ruizhi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02768v2 (`arXiv:2509.02768v2`); DOI: https://doi.org/10.1109/TIT.2025.3644744; IEEE Transactions on Information Theory (accepted December 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algorithms, lemmas, theorems, corollaries, asymptotic optimality results, remarks, and analytical domain examples in `TIT_final.tex` (`arXiv:2509.02768v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Classical and Differentially Private Sequential Change Detection (`Defs.lean`)**:
  - Pre-change, post-change, and changepoint product stream measures $\mathbf{P}_\infty, \mathbf{P}_0, \mathbf{P}_\tau$ (Eq. (1)), filtrations, average run length (ARL), conditional essential supremum, and Lorden's worst-case average detection delay $\mathrm{WADD}(T)$ (Eq. (2)).
  - Classical CUSUM statistic $S_t$ and stopping time $T(b)$ (Eqs. (3)–(4)).
  - Fixed-database $\epsilon$-DP (Definition 1) bridged to `InformationTheory.IsSeedDifferentiallyPrivate`, and sequential $\epsilon$-DP for stopping times (Definition 2, Eq. (6)).
  - Log-likelihood ratio sensitivity $\Delta(\ell)$ (Definition 3), DP-CUSUM and warm-start relaxed DP-CUSUM statistics and stopping times (Eqs. (7)–(8), Algorithm 1), privacy scaling factor $h(\epsilon, \Delta) = \min\{\epsilon/(2\Delta), 1\}$ (Eq. (9)), and tail quantile threshold $A_\delta$ (Eq. (15)).
- **Appendix Lemmas & Exact CUSUM Performance (`AppendixLemmas.lean`)**:
  - Closed-form suffix-sum representation of $S_t$ (Eq. (3)) and equivalence with `Statistics.Sequential.cusumProcess` / `cusumStoppingTime`.
  - Prefix-neighbor sensitivity bound $\Delta_t \le \Delta$ (Lemma 3).
  - Pre-change CUSUM tail bound $\mathbf{P}_\infty(S_t \ge b) \le e^{-b}$ (Lemma 4) and MGF bound $\mathbf{E}_\infty[e^{\lambda S_t}] \le (1-\lambda)^{-1}$ (Corollary 3, Eq. (21)).
  - Exact CUSUM ARL lower bound $\mathbf{E}_\infty[T(\log \gamma)] \ge \gamma$ and first-order asymptotic WADD $\mathrm{WADD}(T(\log \gamma)) / (\log \gamma / I_0) \to 1$ (Lemma 1, Eq. (5)).
- **Differential Privacy Guarantees (`PrivacyGuarantees.lean`)**:
  - Pure sequential $\epsilon$-DP of DP-CUSUM for bounded LLR sensitivity (Theorem 1).
  - Tail quantile concentration $\mathbf{P}_i(2|\ell(X)| > A_\delta) \le \delta/2$ (Eq. (15)) and relaxed $(\epsilon, \delta)$-DP of $\delta$-DP-CUSUM (Theorem 4, Eq. (16)).
  - Warm-start relaxed DP guarantees for $n > n_0$ (Remark 1).
- **Average Run Length & Threshold Calibration (`ArlBounds.lean`)**:
  - Nonasymptotic pre-change ARL lower bound $\mathbf{E}_\infty[\tilde{T}(b)] \ge e^{h(\epsilon,\Delta)b - 2} / (4(b+1)^2)$ for $b > 2$ (Theorem 2, Eq. (10)), warm-start extension for $n > n_0$ (Remark 1), and unbounded-LLR $\delta$-DP-CUSUM ARL lower bound (Corollary 1, Eq. (17)).
  - Existence, uniqueness, monotonicity, and logarithmic scaling $b_\gamma / (\log \gamma / h) \to 1$ of the calibrated threshold (Eqs. (11) and (19)).
- **WADD Reduction, Renewal Overshoot & Nonasymptotic Delay Bounds (`WaddReduction.lean`, `RenewalOvershoot.lean`, `WaddSubgaussian.lean`, `WaddBounds.lean`)**:
  - Lorden WADD reduction $\mathrm{WADD}(\tilde{T}(b)) = \mathbf{E}_0[\tilde{T}(b)]$ (Lemma 2, Eq. (12)) and warm-start upper bound for $n > n_0$ (Remark 1).
  - Nonasymptotic WADD upper bound $\mathrm{WADD}(\tilde{T}(b)) \le \frac{b}{I_0} + \frac{4\Delta}{I_0^{3/2}\epsilon}\sqrt{b} + C$ (Theorem 3, Eq. (13)) and first-order asymptotic optimality $\limsup_{\gamma\to\infty} \mathrm{WADD}(\tilde{T}(b_\gamma)) / (\log \gamma / (h(\epsilon,\Delta)I_0)) \le 1$, matching classical CUSUM when $\epsilon \ge 2\Delta$ (Eq. (14)).
  - Unbounded-LLR sub-Gaussian WADD upper bound (Corollary 2, Eq. (18)) and calibrated first-order asymptotic optimality when $\epsilon \ge 2 A_\delta$ (Eq. (20)).
- **Analytical Examples & Domain Witnesses (`Examples.lean`)**:
  - Gaussian mean-shift analysis $N(0,1) \to N(\mu,1)$ (Example 1, Fig. 1), parameter monotonicity in $\epsilon, \delta, |\mu|$ (Remark 2), and joint non-vacuity domain witnesses for the Laplace (Section V-A) and Gaussian (Section V-B) benchmarks. (Monte Carlo simulation curves in Section V are empirical plots and not formalized.)

## Module Map

- `Papers/arxiv_2509_02768.lean` — Top-level umbrella export importing all modules below.
- `Papers/arxiv_2509_02768/Defs.lean` — Core probability spaces, filtrations, sensitivity, CUSUM/DP-CUSUM processes, DP predicates, ARL, and WADD.
- `Papers/arxiv_2509_02768/AppendixLemmas.lean` — Suffix-sum CUSUM representation, prefix sensitivity, Mei's tail/MGF bounds, and exact CUSUM performance.
- `Papers/arxiv_2509_02768/PrivacyGuarantees.lean` — Pure $\epsilon$-DP, relaxed $(\epsilon,\delta)$-DP, and warm-start DP theorems.
- `Papers/arxiv_2509_02768/ArlBounds.lean` — Pre-change ARL lower bounds and calibrated threshold asymptotics.
- `Papers/arxiv_2509_02768/WaddReduction.lean` — Shift-and-restart inequalities and WADD reduction to $\tau = 0$.
- `Papers/arxiv_2509_02768/RenewalOvershoot.lean` — Unclipped random-walk stopping time, Wald identity, noise decomposition, and overshoot potential bounds.
- `Papers/arxiv_2509_02768/WaddSubgaussian.lean` — Uniform sub-Gaussian post-change ARL upper bound.
- `Papers/arxiv_2509_02768/WaddBounds.lean` — Bounded-LLR and sub-Gaussian WADD bounds and calibrated asymptotic optimality.
- `Papers/arxiv_2509_02768/Examples.lean` — Gaussian and Laplace analytical derivations, monotonicity, and joint domain witnesses.
