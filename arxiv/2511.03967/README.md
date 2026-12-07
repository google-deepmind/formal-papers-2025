# Formalization of `arXiv:2511.03967v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, lemmas, theorems, and proofs from:

> Wuxia Chen, Sean Moushegian, Vahid Tarokh, and Taposh Banerjee, *"Score-Based Quickest Change Detection and Fault Identification for Multi-Stream Signals"*, `arXiv:2511.03967v1` (2025).

Formalized entirely **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero external axiomatized theorems and zero open-conjecture hypotheses. Six localized statement discrepancies identified in `arXiv:2511.03967v1` (omitted non-negative truncation in the non-recursive `Z_i(n)` formula and Lemma C.1 proof; misprinted `(E_j[U_j^+])^2` in Lorden's overshoot derivation and `ζ_{ij}(b)`; and omitted tail/moment hypotheses in Lemma 5.1(a), Lorden's post-change excess bound, and the overshoot supremum `ω_i < ∞`) are refuted by compiling counterexamples on genuine continuous change-point models and formally repaired (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Score-Based Quickest Change Detection and Fault Identification for Multi-Stream Signals*
- **Author(s)**: Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee
- **Copyright**: Copyright © 2025 Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03967 (`arXiv:2511.03967v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Full theoretical scope**: Every compiled mathematical definition, assumption, lemma, theorem, and appendix proof in Sections II–V and Appendices A–C of `main.tex` (`arXiv:2511.03967v1`) is formalized inside `namespace Papers.arxiv_2511_03967`.
- **Numerical experiments (Section VI, Figures 1–5)**: The empirical Gauss–Bernoulli RBM Monte Carlo simulations and Dublin Temple Bar U-Net video-stream evaluations are experimental illustrations/plots without formal theorem statements; Section VI is complemented by a fully verified, non-vacuous two-stream (`Fin 2`) shifted Gaussian witness in [`GaussianExample.lean`](Papers/arxiv_2511_03967/GaussianExample.lean) instantiating Theorems 5.2–5.4 and unified threshold calibration jointly.
- **Indexing convention**: Discrete observation times are `0`-indexed (`t : ℕ`, with pre-change count `ν : ℕ` matching `t < ν` pre-change and `ν ≤ t` post-change, and filtration `obsFiltration X hm ν` generating `σ(X_{k,t} : k ∈ ι, t < ν)`), corresponding to the paper's `1`-indexed `n ≥ 1` (`Z_i(n)` shifted by 1 so `Z_i(0) = 0` and stopping time `T_i(b) ≥ 1`).
- **Standard Lean axioms only**: Every declaration depends solely on `propext`, `Classical.choice`, and `Quot.sound`.

## Architecture & Module Map

### Reusable `PaperLib` Modules

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib.InformationTheory.FisherInformation.HyvarinenScore` | Proper scoring rules, Fisher divergence $D_F(P \parallel Q)$, Hyvärinen score $S_H(x, q)$, scale invariance, and integration-by-parts identity (`HasHyvarinenRegularity`) |
| `PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen` | Isotropic Euclidean Gaussian density/measure, `C^∞` regularity, exact closed-form Hyvärinen score, `HasHyvarinenRegularity`, and strict propriety |
| `PaperLib.Statistics.Sequential.LordenOvershoot` | First-passage and CUSUM stopping times, Lorden's (1970) excess-over-the-boundary bound `E[(X^+)^2] / E[X]`, and `L¹`-only renewal linear bound + asymptotic delay |
| `PaperLib.Statistics.Sequential.StochasticMonotonicity` | Head-started CUSUM processes, pathwise monotonicity, Pollak–Siegmund–Ville tail bound, and two-sided random-walk exit decomposition |

### Paper Modules (`Papers/arxiv_2511_03967/`)

| File | Mathematical Content |
| :--- | :--- |
| [`../arxiv_2511_03967.lean`](Papers/arxiv_2511_03967/) | Top-level umbrella exporting all 15 paper modules |
| [`Defs.lean`](Papers/arxiv_2511_03967/Defs.lean) | Multi-stream change-point model `IsChangePointFamily`, canonical infinite-product realization, diagnosis classes `falseAlarmClass` and `diagnosisClass`, and `lordenDelay` |
| [`ProblemFormulation.lean`](Papers/arxiv_2511_03967/ProblemFormulation.lean) | `min-SCUSUM` statistic `channelScusum`, stopping times `channelStoppingTime` / `minScusumStoppingTime`, diagnosis rule `minScusumDiagnosis`, and drift consistency |
| [`FalseAlarm.lean`](Papers/arxiv_2511_03967/FalseAlarm.lean) | Lemma 5.1 (`exists_scusumMultiplier_*`, repaired with finite positive MGF), Shiryaev–Roberts martingale `channelSRStat`, Theorem 5.2 (`exp_div_card_le_integral_untopA_minScusumStoppingTime`), and `minScusum_mem_falseAlarmClass` |
| [`DelayAnalysis.lean`](Papers/arxiv_2511_03967/DelayAnalysis.lean) | Appendix A off-target ARL lower bound, repaired Lorden on-target bounds (`hsq`, Eq. (28)–(29)), and `L¹`-only Theorem 5.3 (`tendsto_lordenDelay_div`, `tendsto_lordenDelay_log_div`) |
| [`ConditionalSurvival.lean`](Papers/arxiv_2511_03967/ConditionalSurvival.lean) | Lemma C.1 (`cond_measureReal_channelScusum_ge_le_exp_neg`), head-started `headExpectedStoppingTime` (`L_{ij}(x; b)`), overshoot `supOvershoot` (`ω_i`, repaired with `hbdd`), and Lemma A.1 / Lemma C.2 (`lowerBoundAux`) |
| [`StrictPositivity.lean`](Papers/arxiv_2511_03967/StrictPositivity.lean) | Time-shift Markov decomposition and Lemma C.3 (`cond_prob_channelStoppingTime_gt_pos_of_large`) |
| [`ConditionalIsolation.lean`](Papers/arxiv_2511_03967/ConditionalIsolation.lean) | Five-step division-free decomposition of `P_{ν,j}(T_i ≤ T_j ∣ T > ν)` (`proof:prob_upperbound`) |
| [`FalseIsolation.lean`](Papers/arxiv_2511_03967/FalseIsolation.lean) | Repaired remainder `zetaError`, Theorem 5.4 (`cond_prob_misisolation_le` under `hbdd`, `hsq`), worst-case bound `worstCaseFalseIsolationProb_minScusum_le`, and unified calibration `exists_alpha_minScusum_mem_diagnosisClass` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataCounterexamples.lean) | Genuine 1D Gaussian counterexamples disproving Errata 1–3 (`main.tex:771`, `1418–1435`, `1675`, `1842`) |
| [`ErrataTailCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataTailCounterexamples.lean) | Genuine 1D quartic-exponential / normal counterexample disproving literal Lemma 5.1(a) without finite MGF (Erratum 4, `main.tex:930–934`) |
| [`ErrataSecondMomentCounterexample.lean`](Papers/arxiv_2511_03967/ErrataSecondMomentCounterexample.lean) | Genuine 1D normal / squared-Cauchy counterexample disproving Lorden bounds without `(U_j^+)^2 ∈ L¹(P_j)` (Erratum 5, `main.tex:1418–1435, 1675`) |
| [`ErrataOvershootBump.lean`](Papers/arxiv_2511_03967/ErrataOvershootBump.lean) | Disjoint `C²` polynomial bump series and bounded `C³` antiderivative supporting Erratum 6 |
| [`ErrataOvershootModel.lean`](Papers/arxiv_2511_03967/ErrataOvershootModel.lean) | Normalized 1D perturbed-Gaussian change-point model satisfying all standing assumptions for Erratum 6 |
| [`ErrataOvershootCounterexample.lean`](Papers/arxiv_2511_03967/ErrataOvershootCounterexample.lean) | Proof that `ω_i` is unbounded (`literal_omega_finite_false_bump`) on the 1D bump model (Erratum 6, `main.tex:1517–1520`) |
| [`GaussianExample.lean`](Papers/arxiv_2511_03967/GaussianExample.lean) | Concrete two-stream (`Fin 2`) shifted Gaussian witness verifying every hypothesis of Theorems 5.2–5.4 jointly |

## Key Formalized Results

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_03967.*`) | Notes |
| :--- | :--- | :--- |
| Definitions 3.1–3.2, Assumption 3.3 | `InformationTheory.fisherDivergence`, `hyvarinenScore`, `HasHyvarinenRegularity` | `PaperLib` canonical carriers |
| Definition 3.4, Eq. (14)–(16) | `scusumIncrement`, `channelScusum`, `channelStoppingTime`, `minScusumStoppingTime`, `minScusumDiagnosis` | Erratum 1 disproved at L771 |
| Section V-A (Consistency) | `integral_channelIncrement_inf_neg`, `integral_channelIncrement_postChange_self_pos` | Negative pre-change / positive post-change drift |
| Lemma 5.1 | `exists_scusumMultiplier_of_mgf_ge_one`, `exists_scusumMultiplier_of_prob_le_zero_lt_one`, `integral_exp_mul_scoreDiff_lt_one_of_prob_le_zero_eq_one` | Erratum 4 (`hmgf`) + dichotomy `(b)` |
| Theorem 5.2 | `ofReal_exp_div_card_le_lintegral_minScusumStoppingTime`, `minScusum_mem_falseAlarmClass` | `E_∞[T(b)] ≥ exp b / |ℐ|` |
| Theorem 5.3 | `tendsto_lordenDelay_div`, `tendsto_lordenDelay_log_div`, `tendsto_lordenDelay_scusum_abs_log_div` | `L¹`-only linear delay bound; first-order optimal |
| Theorem 5.4, Eq. (24) | `cond_prob_misisolation_le`, `worstCaseFalseIsolationProb_minScusum_le`, `exists_alpha_minScusum_mem_diagnosisClass` | Repaired `zetaError` + `hsq` + `hbdd` (Errata 3, 5, 6) |
| Lemma A.1, Eq. (29) | `lowerBoundAux_le_headExpectedStoppingTime`, `integral_untopA_channelStoppingTime_postChange_self_le` | Repaired with `hbdd` (Erratum 6) and `hsq` (Errata 3, 5) |
| Lemma C.1 | `prob_minScusumStoppingTime_gt_pos_inf`, `cond_measureReal_channelScusum_ge_le_exp_neg` | Erratum 2 proof-display disproved |
| Lemma C.2 | `deriv_lowerBoundAux_eq`, `neg_deriv_lowerBoundAux_le` | Exact derivative & bound |
| Lemma C.3 | `cond_prob_channelStoppingTime_gt_pos_of_large` | Large-threshold positivity |
| Errata 1–6 disproofs (`main.tex`) | `exists_channelScusum_ne_sup'_Ico_gaussian`, `exists_headCusum_prob_ne_sup'_Ico_gaussian`, `exists_gaussian_lorden_and_zeta_counterexample`, `literal_existLambda_a_false_quartic`, `literal_lorden_without_L2_false_cauchySq`, `literal_omega_finite_false_bump` | Genuine 1D models under standard Lean axioms |
| Section VI (Non-vacuity) | `exists_alpha_minScusum_mem_diagnosisClass_multiGaussian`, `tendsto_lordenDelay_log_div_multiGaussian` | Two-stream shifted Gaussian model |

## Formalization Notes

All declarations below are formalized inside `namespace Papers.arxiv_2511_03967` **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** on genuine continuous change-point models over `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions of `arXiv:2511.03967v1` (`IsChangePointFamily`, all four `HasHyvarinenRegularity` pairs, and strict Fisher divergences $D_F(f \parallel g), D_F(g \parallel f) > 0$). Items 1–3 live in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataCounterexamples.lean), Item 4 in [`ErrataTailCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataTailCounterexamples.lean), Item 5 in [`ErrataSecondMomentCounterexample.lean`](Papers/arxiv_2511_03967/ErrataSecondMomentCounterexample.lean), and Item 6 across [`ErrataOvershootBump.lean`](Papers/arxiv_2511_03967/ErrataOvershootBump.lean), [`ErrataOvershootModel.lean`](Papers/arxiv_2511_03967/ErrataOvershootModel.lean), and [`ErrataOvershootCounterexample.lean`](Papers/arxiv_2511_03967/ErrataOvershootCounterexample.lean).

### 1. Omitted Outer Zero-Truncation in the Non-Recursive SCUSUM Formula

- **Source location**: `main.tex:771` (`arXiv:2511.03967v1`, Section IV, unnumbered display immediately following Eq. (14)).
- **Discrepancy**: After defining the recursive SCUSUM statistic $Z_i(0) = 0$ and $Z_i(n) = \max(0, Z_i(n-1) + Y_i(X_{i,n}))$ in Eq. (14) (`main.tex:763–766`), `main.tex:771` writes the closed form
  $$Z_i(n) = \max_{1 \le k \le n} \sum_{t=k}^n Y_i(X_{i,t}),$$
  omitting the non-negative reset $\max(0, \cdot)$. Whenever every suffix sum $\sum_{t=k}^n Y_i(X_{i,t})$ is negative (in particular at $n = 1$ whenever $Y_i(X_{i,1}) < 0$), the recursion gives $Z_i(1) = 0$ whereas the untruncated display is strictly negative.
- **Disproof ([`ErrataCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataCounterexamples.lean))**: `Papers.arxiv_2511_03967.exists_channelScusum_ne_sup'_Ico_gaussian` (together with `channelScusum_one_ne_sup'_Ico_of_pos` and `prob_channelScusum_one_ne_sup'_Ico_pos`) constructs a path and shows that the disagreement event at horizon $n = 1$ has strictly positive $P_\infty$-probability on the 1D Gaussian model ($\mathcal{N}(0, 1)$ vs. $\mathcal{N}(0, 10^2)$).
- **Repair**: The true non-recursive identity for `channelScusum` is $Z_i(n) = \max\bigl(0,\, \max_{1 \le k \le n} \sum_{t=k}^n Y_i(X_{i,t})\bigr)$ (`Papers.arxiv_2511_03967.channelScusum_eq_max_zero_sup'_Ico`), and all downstream theorems are proved from the recursive definition Eq. (14).

### 2. Omitted Lower Truncation in the Head-Start Exceedance Display (Lemma C.1 Proof)

- **Source location**: `main.tex:1842–1845` (and `1853–1854`, `arXiv:2511.03967v1`, Appendix C, proof of Lemma C.1).
- **Discrepancy**: While verifying stochastic monotonicity of the head-started CUSUM process $Z_i^{(x)}(n)$ ($Z_i(0) = x \ge 0$), `main.tex:1842` asserts the equality
  $$P_\infty(Z_i(n) \ge y \mid Z_i(0) = x_1) = P_\infty\!\left(\max_{1 \le k \le n} \sum_{t=k}^n Y_i(t) \ge y - x_1\right).$$
  Because $Z_i^{(x_1)}$ resets to $0$ upon falling below $0$, paths with $x_1 + Y_i(1) < 0$ and $y - x_1 \le Y_i(2) < y$ satisfy $\max_{1 \le k \le 2} \sum_{t=k}^2 Y_i(t) = Y_i(2) \ge y - x_1$ while $Z_i^{(x_1)}(2) = \max(0, Y_i(2)) < y$. Hence for every $0 < x_1 < y$, the left-hand exceedance probability at $n = 2$ is strictly smaller than the right-hand probability.
- **Disproof ([`ErrataCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataCounterexamples.lean))**: `Papers.arxiv_2511_03967.exists_headCusum_prob_ne_sup'_Ico_gaussian` (together with `headCusumProcess_two_prob_lt_sup'_Ico_gaussian` and `headCusumProcess_two_one_two_prob_lt_gaussian`) proves the strict inequality $P_\infty(Z^{(x_1)}(2) \ge y) < P_\infty(\max_{1 \le k \le 2} \sum_{t=k}^2 Y_t \ge y - x_1)$ on the 1D Gaussian model at $(x_1, y) = (1, 2)$ and $(x_1, y) = (\lambda/2, \lambda)$.
- **Repair**: The exact head-started closed form is $Z_i^{(x)}(n) = \max\bigl(x + \sum_{t=1}^n Y_i(t),\, Z_i^{(0)}(n)\bigr)$ (`ProbabilityTheory.headCusumProcess_eq_max` in `PaperLib.Statistics.Sequential.StochasticMonotonicity`). Lemma C.1 itself remains valid and is proved in full (`Papers.arxiv_2511_03967.cond_measureReal_channelScusum_ge_le_exp_neg`) directly from pathwise monotonicity `headCusumProcess_mono_headStart`.

### 3. First Moment Squared `(\mathbb{E}_j[U_j^+])^2` in Place of `\mathbb{E}_j[(U_j^+)^2]` in Lorden's Bounds and `\zeta_{ij}(b)`

- **Source location**: `main.tex:1418–1431` (Appendix A, Eq. (28) and the unnumbered display at `1430`) and `main.tex:1675` (Appendix B, definition of $\zeta_{ij}(b)$, matching the commented formula at `main.tex:1148`, `arXiv:2511.03967v1`).
- **Discrepancy**: In Lorden's excess-over-the-boundary inequality, `main.tex:1419–1424` and `1430` write the squared expectation $\mathbb{E}_j[Y_j^+]^2 / \mathbb{E}_j[Y_j]$ and $\lambda_j \mathbb{E}_j[U_j^+]^2 / I_j$ rather than the second moment $\mathbb{E}_j[(Y_j^+)^2] / \mathbb{E}_j[Y_j]$ and $\lambda_j \mathbb{E}_j[(U_j^+)^2] / I_j$ (whereas `main.tex:1434`, Eq. (29), prints the true second moment $\mathbb{E}_j[(U_j^+)^2] / I_j^2$). Appendix B (`main.tex:1675`) then carries the misprinted $(\mathbb{E}_j[U_j^+])^2$ into the numerator of $\zeta_{ij}(b)$. On the 1D Gaussian model at $b = 2\lambda$, the misprinted stopping-time bound evaluates below $1.06$ while $\mathbb{E}_j[T_j(b)] \ge 1 + P_j(U_j < 2) > 1.16$, falsifying both the misprinted stopping-time bound and the misprinted overshoot bound; moreover, $(\mathbb{E}_j[U_j^+])^2 < \mathbb{E}_j[(U_j^+)^2]$ strictly, so the misprinted formula strictly underestimates $\zeta_{ij}(b)$. *(Minor typographical note: `main.tex:1429` also writes $\mathbb{E}_j[R_j(T_j(b))]$ on the left-hand side of Wald's identity where $\mathbb{E}_j[V_j(T_j(b))] = b + \mathbb{E}_j[R_j(T_j(b))]$ is intended.)*
- **Disproof ([`ErrataCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataCounterexamples.lean))**: `Papers.arxiv_2511_03967.exists_gaussian_lorden_and_zeta_counterexample` (together with `lorden_misprinted_stoppingTime_bound_false_gaussian`, `lorden_misprinted_overshoot_bound_false_gaussian`, `posPart_expectation_sq_lt_integral_sq_gaussian`, and `zeta_misprinted_lt_zeta_true_gaussian`) refutes the misprinted bounds under all standing hypotheses.
- **Repair**: Formalized with the true second moment $\mathbb{E}_j[(U_j^+)^2]$ (`LordenOvershoot.lean`, [`DelayAnalysis.lean`](Papers/arxiv_2511_03967/DelayAnalysis.lean)), defining `Papers.arxiv_2511_03967.zetaError` with $\int (U_j^+)^2 \, dP_j$ and proving Theorems 5.3 and 5.4 (`cond_prob_misisolation_le`, `worstCaseFalseIsolationProb_minScusum_le`, `exists_alpha_minScusum_mem_diagnosisClass`) in full under standard Lean axioms.

### 4. Omitted Exponential-Moment Hypothesis in Lemma 5.1(a)

- **Source location**: `main.tex:930–936` (`arXiv:2511.03967v1`, Section V-B, Lemma 5.1 part `(a)`).
- **Discrepancy**: Lemma 5.1(a) (`main.tex:934`) claims that whenever $P_\infty\{U_i(X_{i,n}) \le 0\} < 1$, there exists $\lambda_i \in (0, \infty)$ such that $\mathbb{E}_\infty[\exp(\lambda_i U_i(X_{i,n}))] = 1$, without assuming finiteness of the right-tail moment-generating function $\mathbb{E}_\infty[\exp(\lambda U_i)]$ for $\lambda > 0$. On `EuclideanSpace ℝ (Fin 1)` with pre-change quartic-exponential density $f(x) \propto \exp(-x^4/4)$ (`quarticPreFamily`) and post-change standard normal density $g(x) = \mathcal{N}(0, 1)$ (`stdNormalPostFamily`), $U(x) \sim \frac{1}{2} x^6$ dominates $x^4/4$ as $|x| \to \infty$, so $\mathbb{E}_\infty[\exp(\lambda U)] = \infty$ for every $\lambda > 0$ (not `Integrable`, Bochner expectation $0 \neq 1$), even though all standing hypotheses and $P_\infty\{U \le 0\} < 1$ hold.
- **Disproof ([`ErrataTailCounterexamples.lean`](Papers/arxiv_2511_03967/ErrataTailCounterexamples.lean))**: `Papers.arxiv_2511_03967.literal_existLambda_a_false_quartic` (with `prob_scoreDiff_le_zero_lt_one_quartic`, `lintegral_exp_mul_scoreDiff_eq_top_quartic`, `not_integrable_exp_mul_scoreDiff_quartic`, and `integral_exp_mul_scoreDiff_eq_zero_quartic`) verifies every standing hypothesis plus $P_\infty\{U \le 0\} < 1$ and refutes the existence of any $\lambda > 0$ with $\mathbb{E}_\infty[\exp(\lambda U)] = 1$.
- **Repair**: [`FalseAlarm.lean`](Papers/arxiv_2511_03967/FalseAlarm.lean) proves `Papers.arxiv_2511_03967.exists_scusumMultiplier_of_prob_le_zero_lt_one` with the explicit finite-MGF hypothesis `hmgf : ∀ lam > 0, Integrable ...` alongside the sharp single-point criterion `exists_scusumMultiplier_of_mgf_ge_one`; all downstream theorems taking $\lambda$ retain the explicit hypothesis $\mathbb{E}_\infty[\exp(Y_i(X_{i,0}))] = 1$ (which implies integrability).

### 5. Omitted Post-Change Second-Moment Condition `(U_j^+)^2 \in L^1(P_j)` in Lorden's Bounds

- **Source location**: `main.tex:1418–1435` (Appendix A, Eq. (28), unnumbered display at `1430`, Eq. (29)) and `main.tex:1132–1163, 1672–1675` (Theorem 5.4, Eq. (24), and $\zeta_{ij}(b)$ in `arXiv:2511.03967v1`).
- **Discrepancy**: Appendix A invokes Lorden's (1970) overshoot bound without requiring $\mathbb{E}_j[(U_j^+)^2] < \infty$. On `EuclideanSpace ℝ (Fin 1)` with pre-change normal density $f = \mathcal{N}(0, 1)$ (`stdNormalPreFamily`) and post-change squared-Cauchy density $g(x) = (2/\pi)/(1+x^2)^2$ (`cauchySqPostFamily`), every standing hypothesis holds — including existence of $\lambda > 0$ with $\mathbb{E}_\infty[\exp(\lambda U)] = 1$ (`exists_cauchySq_scusumMultiplier`) — yet $(U_j^+)^2 \notin L^1(P_j)$ (extended integral $\top$, so Lean's Bochner integral assigns $0$). Consequently, at $b = \min(\lambda I_j / 2, 1) > 0$, $\mathbb{E}_j[T_j(b)] \ge 1 > \frac{1}{2} \ge b / (\lambda I_j) + 0$ and $\mathbb{E}_j[V_j(T_j(b)) - b] \ge \lambda I_j - b > 0$, falsifying literal unguarded Eq. (29) and Eq. (28) (and leaving the unguarded $\zeta_{ij}(b)$ denominator-moment well-posedness incomplete).
- **Disproof ([`ErrataSecondMomentCounterexample.lean`](Papers/arxiv_2511_03967/ErrataSecondMomentCounterexample.lean))**: `Papers.arxiv_2511_03967.literal_lorden_without_L2_false_cauchySq` (together with `not_integrable_posPart_sq_scoreDiff_cauchySq`, `lintegral_posPart_sq_scoreDiff_eq_top_cauchySq`, `lorden_stoppingTime_without_L2_false_cauchySq`, and `lorden_overshoot_without_L2_false_cauchySq`) proves the failure under all standing assumptions.
- **Repair**: [`DelayAnalysis.lean`](Papers/arxiv_2511_03967/DelayAnalysis.lean) isolates the finite positive-part second moment `(max (scoreDiff f g j (X j 0 ω)) 0) ^ 2` integrability hypothesis `hsq` in `integral_overshoot_channelStoppingTime_postChange_self_le` and `integral_untopA_channelStoppingTime_postChange_self_le` (and downstream in [`FalseIsolation.lean`](Papers/arxiv_2511_03967/FalseIsolation.lean) for Theorem 5.4 and `C(α, β)` calibration), while proving Theorem 5.3 (`tendsto_lordenDelay_div`, `tendsto_lordenDelay_log_div`, `tendsto_lordenDelay_scusum_abs_log_div`) unconditionally under $L^1$ alone via `exists_linear_bound_integral_untopA_channelStoppingTime_postChange_self`.

### 6. Omitted Boundedness Hypothesis for the Conditional Overshoot Supremum `\omega_i`

- **Source location**: `main.tex:1517–1520` (and downstream appearances at `1527`, `1558`, `1567`, `1675`, `1144`, `1161` in `arXiv:2511.03967v1`, Appendix A / Section V-D).
- **Discrepancy**: At `main.tex:1520`, the paper asserts unconditionally that $\omega_i \triangleq \sup_{t > 0} \mathbb{E}_\infty[Y_i(X_{i,1}) - t \mid Y_i(X_{i,1}) \ge t]$ is finite. In fact, all standing assumptions (including $\mathbb{E}_\infty[\exp(\lambda_i U_i)] = 1$, all four `HasHyvarinenRegularity` pairs, and positive Fisher divergences) do not prevent increasingly sharp oscillations in $\log g$ from producing unbounded conditional residual overshoots. Perturbing a Gaussian exponent on `EuclideanSpace ℝ (Fin 1)` by a bounded $C^3$ integral of exponentially spaced polynomial spikes (`bumpPreFamily` = $\mathcal{N}(0, 1)$, `bumpPostFamily` $\propto \exp(-x^2 - \mathrm{bumpAntideriv}(x))$), we verify all standing hypotheses and prove that for every $\lambda > 0$, the conditional overshoot set in `supOvershoot` is not bounded above (`¬ BddAbove ...`), refuting $\omega_i < \infty$.
- **Disproof ([`ErrataOvershootBump.lean`](Papers/arxiv_2511_03967/ErrataOvershootBump.lean), [`ErrataOvershootModel.lean`](Papers/arxiv_2511_03967/ErrataOvershootModel.lean), [`ErrataOvershootCounterexample.lean`](Papers/arxiv_2511_03967/ErrataOvershootCounterexample.lean))**: `Papers.arxiv_2511_03967.literal_omega_finite_false_bump` (and `overshoot_not_bddAbove_bump`) constructs the $C^2$ bump model, proves `isChangePointFamily_bump`, `hasHyvarinenRegularity_bump_{ff,fg,gf,gg}`, `fisherDivergence_bump_{fg,gf}_pos`, and `exists_bump_scusumMultiplier`, and refutes `ω_i < ∞` for all $\lambda > 0$.
- **Repair**: [`ConditionalSurvival.lean`](Papers/arxiv_2511_03967/ConditionalSurvival.lean) and [`FalseIsolation.lean`](Papers/arxiv_2511_03967/FalseIsolation.lean) carry the explicit bounded-overshoot hypothesis `hbdd` (`BddAbove ...`) in `supOvershoot_nonneg`, `lowerBoundAux_le_headExpectedStoppingTime`, `cond_measureReal_channelStoppingTime_le_le`, `cond_prob_misisolation_le`, `worstCaseFalseIsolationProb_minScusum_le`, `tendsto_worstCaseFalseIsolationProb_log_atTop`, and `exists_alpha_minScusum_mem_diagnosisClass`.
