# Formalization of *Adaptive control mechanisms in gradient descent algorithms* (`arXiv:2508.19100v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Iannelli, *Adaptive control mechanisms in gradient descent algorithms* (`arXiv:2508.19100v1`), contained strictly inside `namespace Papers.arxiv_2508_19100` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All items below concern the compiled text of Andrea Iannelli, *Adaptive control mechanisms in gradient descent algorithms* (`arXiv:2508.19100v1`, `main.tex`, submitted 2025-08-26) prior to `\end{document}`, excluding commented lines. Each counterexample is formalized on the genuine convex, $1$-smooth quadratic objective $f(t) = t^2 / 2$ on $\mathbb{R}$ ($L_{\mathrm{s}} = 1$, $x^\star = 0$) satisfying `IsStandingAssumption f` in [Errata.lean](Papers/arxiv_2508_19100/Errata.lean) under standard Lean axioms.

---

### 1. Theorem 1, Eq. (8a): extra factor $(1 + \alpha_k L_{\mathrm{s}})$ on $L_{\mathrm{s}} \alpha_k \in ((1 + \sqrt{5})/2, 2)$

- **Source location**: `main.tex:190-198` (Theorem 1, Eq. (8a)) and Appendix `main.tex:511, 522-528` (Eq. (30)).
- **Note**: Theorem 1 states that whenever $L_{\mathrm{s}}\alpha_k \in (0, 2)$,
  $$V^{\mathrm{s}}_{k+1}(x^\star) - V^{\mathrm{s}}_k(x^\star) \le -\frac{\alpha_k}{L_{\mathrm{s}}}(2 - \alpha_k L_{\mathrm{s}})(1 + \alpha_k L_{\mathrm{s}})\|\nabla f(x_{k+1})\|^2.$$
  In the proof (`main.tex:511`), Eq. (30) yields $-\frac{\alpha_k}{L_{\mathrm{s}}}(1 + \alpha_k L_{\mathrm{s}} - (\alpha_k L_{\mathrm{s}})^2)\|\nabla f(x_k)\|^2$, and gradient-norm monotonicity $\|\nabla f(x_k)\|^2 \ge \|\nabla f(x_{k+1})\|^2$ is applied to obtain Eq. (8a). However, $1 + t - t^2 \ge 0$ holds only on $t \in (0, (1 + \sqrt{5})/2]$; for $t \in ((1 + \sqrt{5})/2, 2)$ the coefficient becomes negative and monotonicity reverses the inequality.
- **Counterexample (`counterexample_lyapunovSmooth_sub_le_golden`, `not_lyapunovSmooth_sub_le_golden`)**: Take $f(t) = t^2/2$ on $\mathbb{R}$ ($L_{\mathrm{s}} = 1$, $x^\star = 0$), constant stepsize $\alpha_k = 7/4 \in ((1+\sqrt{5})/2, 2)$, and $x_k = (-3/4)^k$. Every hypothesis of Theorem 1 (including $\limsup_{k\to\infty} L_{\mathrm{s}}\alpha_k \ne 2$ and $\liminf_{k\to\infty}\alpha_k \ne 0$) holds, yet at $k = 0$,
  $$V^{\mathrm{s}}_1(0) - V^{\mathrm{s}}_0(0) = \frac{9}{16} - 1 = -\frac{7}{16} > -\frac{693}{1024} = -\frac{7}{4}\Bigl(2 - \frac{7}{4}\Bigr)\Bigl(1 + \frac{7}{4}\Bigr)\Bigl(-\frac{3}{4}\Bigr)^2.$$
- **Resolution**: Proved on the full interval $L_{\mathrm{s}}\alpha_k \in (0, 2)$ with coefficient $-\frac{\alpha_k}{L_{\mathrm{s}}}(2 - \alpha_k L_{\mathrm{s}})$ in `lyapunovSmooth_sub_le_of_mem_Ioo`, and with the strengthened factor $(1 + \alpha_k L_{\mathrm{s}})$ under $0 \le 1 + \alpha_k L_{\mathrm{s}} - (\alpha_k L_{\mathrm{s}})^2$ (i.e. $L_{\mathrm{s}}\alpha_k \in (0, (1 + \sqrt{5})/2]$) in `lyapunovSmooth_sub_le_golden` ([GlobalSmoothGD.lean](Papers/arxiv_2508_19100/GlobalSmoothGD.lean)).

---

### 2. Appendix Eq. (42) (`main.tex:581`): $\mathcal{O}(1/\sqrt{k})$ bound presented as implying Theorem 1, Eq. (8c)

- **Source location**: `main.tex:200` (Eq. (8c)) and Appendix `main.tex:567-582` (Eq. (42)).
- **Note**: Both Eq. (8c) ($\|\nabla f(x_k)\| \le \frac{L_{\mathrm{s}}}{c_2}\frac{\|x_0 - x^\star\|}{k}$) and Appendix Eq. (42) ($\|\nabla f(x_n)\|^2 \le \frac{L_{\mathrm{s}}^2\|x_0 - x^\star\|^2}{c_2^2 n}$) hold true under the stated hypotheses, but taking square roots in Eq. (42) yields only $\mathcal{O}(1/\sqrt{n})$ decay rather than $\mathcal{O}(1/n)$. The direct constant $c_2$ extracted from Eq. (42) does not imply Eq. (8c).
- **Counterexample (`sqrt_rate_not_implies_linear_rate`, `counterexample_sqrt_rate_same_constant`)**: On $f(t) = t^2 / 2$ with $L_{\mathrm{s}} = 1$, $\alpha_k = 1/100$, $x_k = (99/100)^k$, and $x^\star = 0$, the constant $c_2 = \sqrt{20099 / 10^6} > 0$ satisfies Appendix Eq. (42) for every $k \ge 1$ while violating Eq. (8c) with the same constant $c_2$ at $k = 100$.
- **Resolution**: Appendix Eq. (42) is formalized as `norm_gradient_le_sqrt_of_hasLipschitzGrad`, and the full $\mathcal{O}(1/k)$ gradient-norm bound of Eq. (8c) is proved via a weighted telescoping Lyapunov-objective identity in `norm_gradient_le_of_hasLipschitzGrad` ([GlobalSmoothGD.lean](Papers/arxiv_2508_19100/GlobalSmoothGD.lean)), with problem-independent $c_2 > 0$.

---

### 3. Theorem 2, Eq. (16c) and Appendix Eq. (56): unguarded $\gamma_k \in (0, 1)$ and reversed bound $\alpha_k \ge \gamma_k / L_k$

- **Source location**: `main.tex:302-316` (Theorem 2, Eq. (16c), where line 313 is commented out in the compiled source) and Appendix `main.tex:700` (Eq. (56)).
- **Discrepancies**:
  1. At `main.tex:700` (Eq. (56)), the proof writes $\alpha_k \ge \gamma_k / L_k \ge \gamma_k / L_{D^\star} > 0$. By Eq. (14) (`main.tex:277`), $\alpha_k = \min\{\alpha_k^{(1)}, \alpha_k^{(2)}\} \le \gamma_k / L_k$, so the inequality goes in the opposite direction whenever $\alpha_k^{(2)} < \alpha_k^{(1)}$.
  2. In the compiled statement of Theorem 2 (`main.tex:280, 303-315`), the only requirement on $(\gamma_k)_{k \in \mathbb{N}}$ is $\gamma_k \in (0, 1)$. Without excluding $\liminf_{k\to\infty} \gamma_k = 0$ and $\limsup_{k\to\infty} \gamma_k = 1$, stepsizes can shrink summably to $0$ and $\|\nabla f(x_k)\| \to 0$ can fail.
- **Counterexamples**:
  - `counterexample_affgd_step_ge_bound1` / `not_affgd_step_ge_bound1`: on $f(t) = t^2 / 2$ with $\alpha_{\mathrm{init}} = 1/16$, $\gamma_{\mathrm{init}} = 1/2$, $\gamma_k \equiv 1/2$, $x_0 = 1$, every AFFGD hypothesis holds while $\alpha_0 = 1/4 < 1/2 = \gamma_0 / L_0$.
  - `counterexample_affgd_grad_tendsto_zero_liminf` / `not_affgd_grad_tendsto_zero_of_limsup`: with $\alpha_{\mathrm{init}} = \gamma_{\mathrm{init}} = 1/2$ and $\gamma_k = 2^{-(k+2)}$ ($\limsup \gamma_k = 0 \ne 1$, $\liminf \gamma_k = 0$), $\alpha_k = 2^{-(k+2)}$ and $\|\nabla f(x_k)\| = x_k > 1/2$ for all $k \in \mathbb{N}$.
  - `counterexample_affgd_grad_tendsto_zero_limsup` / `not_affgd_grad_tendsto_zero_of_liminf`: with $\alpha_{\mathrm{init}} = 1/4$, $\gamma_{\mathrm{init}} = 1/2$, and $\gamma_k = 1 - 2^{-(k+3)}$ ($\liminf \gamma_k = 1 \ne 0$, $\limsup \gamma_k = 1$), $\alpha_k = \alpha_k^{(2)} \le \frac{5}{49}(2/3)^k$ and $\|\nabla f(x_k)\| = x_k \ge 34/49 > 1/2$ for all $k \in \mathbb{N}$.
- **Resolution**: Under `Filter.limsup γ atTop ≠ 1` and `Filter.liminf γ atTop ≠ 0`, induction on $\alpha_k / (1 - \gamma_k^2)$ establishes a uniform positive lower bound $\alpha_{\min} \le \alpha_k$ in `affgd_step_ge_of_limsup_liminf`, yielding $\|\nabla f(x_k)\| \to 0$ (`tendsto_norm_gradient_affgd_zero_of_limsup_liminf`) and Opial iterate convergence (`tendsto_affgd_minimizer`) in [AFFGD.lean](Papers/arxiv_2508_19100/AFFGD.lean).

---

### 4. Lemma 3, Eqs. (21)–(22): unsquared stepsize ratio in $V^{\mathrm{p}}_k$

- **Source location**: `main.tex:370` (Eq. (21)), `main.tex:374` (Eq. (22)), and Appendix `main.tex:724` (Eq. (58)).
- **Note**: Eq. (21) defines the candidate Lyapunov function using the unsquared stepsize ratio $\alpha_{k-1} / \alpha_k$:
  $$V^{\mathrm{p},\mathrm{unsq}}_k(x^\star) \coloneqq \|x_k - x^\star\|^2 + \frac{\alpha_{k-1}}{\alpha_k}\|x_{k+1} - x_k\|^2.$$
  However, Appendix `main.tex:724` (Eq. (58)) uses $-\alpha_k^2 \|\nabla f(x_{k+1})\|^2 = -\frac{\alpha_k^2}{\alpha_{k+1}^2}\|x_{k+2} - x_{k+1}\|^2$, which requires the squared ratio $(\alpha_{k-1} / \alpha_k)^2$ in Eq. (21) in order for Eq. (22) to hold.
- **Counterexample (`counterexample_lyapunovPerturbedUnsquared`, `not_lyapunovPerturbedUnsquared_sub_le`)**: On $f(t) = t^2 / 2$ with $x^\star = 0$, $x_0 = 1$, $\alpha_{\mathrm{init}} = 6$, $\gamma_k \equiv 1/2$, $a_0 = 1/4$, and $a_k = 1/3$ ($k \ge 1$), every hypothesis of Lemma 3 holds ($L_k = 1 > 0$, $\alpha_0 = 2$, $\alpha_k = 3/2$ for $k \ge 1$), while for `lyapunovPerturbedUnsquared` at $k = 0$:
  $$V^{\mathrm{p},\mathrm{unsq}}_1(0) - V^{\mathrm{p},\mathrm{unsq}}_0(0) = 4 - 13 = -9 > -22 = -\Bigl(\frac{6^2}{2^2} - \frac{(1/2)^2}{(1/4)^2}\Bigr)\|x_1 - x_0\|^2 - 2\alpha_0 F_1.$$
- **Resolution**: `lyapunovPerturbed` in [Defs.lean](Papers/arxiv_2508_19100/Defs.lean) adopts the squared ratio $(\alpha_{k-1}/\alpha_k)^2$, under which Eq. (22) and monotonicity under the growth condition Eq. (23) are proved in `lyapunovPerturbed_sub_le` and `lyapunovPerturbed_antitone_of_growth_bound` ([Robustness.lean](Papers/arxiv_2508_19100/Robustness.lean)).

## Source & Attribution

- **Title**: *Adaptive control mechanisms in gradient descent algorithms*
- **Author(s)**: Andrea Iannelli
- **Copyright**: Copyright © 2025 Andrea Iannelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19100v1 (`arXiv:2508.19100v1`); arXiv `math.OC`, `cs.SY`, `eess.SY` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Repairs

- **Mathematical scope**: Every definition, assumption, lemma, theorem, and analytical property in Sections 2, 3, 4, and the Appendix of `main.tex` (plus the closed-loop interconnection structure of `figures/block_diagram.tex`) is formalized. The three empirical simulation plots in Section 4 (`Comparison_AGD`, `Comparison_AFFGD`, `Comparison_AFFGD_BLS_robust`, whose graphics files are not included in the arXiv source bundle) are out of scope; all analytical claims accompanying Section 4 (the logistic regression smoothness constant $L_{\mathrm{s}} = \frac{1}{4N}\sigma_{\max}(S)^2$, its minimality for $y_i = \pm 1$, the adaptive $\gamma_k$ recursion and directionality/interval bounds, and a concrete 2D non-separable AFFGD witness) are formally proved.
- **Discrepancies and repairs**: Several compiled results require minor side conditions or repairs documented with compiling Lean counterexamples in `## Formalization Notes`:
  1. Theorem 1, Eq. (8a): the $(1 + \alpha_k L_{\mathrm{s}})$ factor holds on $L_{\mathrm{s}} \alpha_k \in (0, (1 + \sqrt{5})/2]$ (`lyapunovSmooth_sub_le_golden`), while on the full interval $(0, 2)$ the decrease holds with $(2 - \alpha_k L_{\mathrm{s}})$ (`lyapunovSmooth_sub_le_of_mem_Ioo`).
  2. Theorem 1, Eq. (8c): Appendix Eq. (42) proves $\mathcal{O}(1/\sqrt{k})$ (`norm_gradient_le_sqrt_of_hasLipschitzGrad`); the full $\mathcal{O}(1/k)$ gradient rate is proved via a weighted telescoping Lyapunov-objective argument (`norm_gradient_le_of_hasLipschitzGrad`).
  3. Theorem 2, Eq. (16c) and Appendix Eq. (56) (`main.tex:700`): convergence uses explicit non-degeneracy assumptions `Filter.limsup γ atTop ≠ 1` and `Filter.liminf γ atTop ≠ 0` (via induction on $\alpha_k / (1 - \gamma_k^2)$ in `affgd_step_ge_of_limsup_liminf`), alongside `[ProperSpace E]` (which holds in particular on $\mathbb{R}^n$ and every finite-dimensional Hilbert space) for closed-ball compactness and Opial iterate convergence.
  4. Lemma 3, Eqs. (21)–(22): the perturbation Lyapunov function requires the squared stepsize ratio $(\alpha_{k-1}/\alpha_k)^2$ (`lyapunovPerturbed`) rather than the first-power ratio written in Eq. (21).
- **Routine formalization conventions**: Index bounds `k ≥ 1` in Eq. (8c) (for $1/k$) and `k ≥ 2` in Eq. (16b) (for the non-empty sum $\sum_{i=1}^{k-1} \alpha_i$, alongside the sharp `k ≥ 1` bound `optGap_le_affgd_sharp` retaining $2\alpha_0 / (1 - \gamma_0^2)$), explicit flat-step handling (`seqLocalSmoothness f x k = 0`) in `IsAFFGDStepSeq`, and explicit non-degeneracy (`y ≠ x` and `0 < localSmoothnessEst f y x`) in Lemma 2 (`exists_convex_differentiable_localSmoothness_tight`, `main.tex:263-268`) are made explicit.

## Module Architecture

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2508_19100/Defs.lean) | §§2–4 | `IsLocallySmooth`, `IsStandingAssumption`, `IsGDSeq`, `localSmoothnessEst`, `seqLocalSmoothness`, `IsAFFGDStepSeq`, `lyapunovSmooth`, `lyapunovAFFGD`, `lyapunovPerturbed`, `lyapunovPerturbedUnsquared`, `logisticRegressionLoss` |
| [GlobalSmoothGD.lean](Papers/arxiv_2508_19100/GlobalSmoothGD.lean) | §1, §2, App. 5.1 | Pythagoras identity, Beck's Bregman lower bound (Lemma 4), gradient monotonicity, Theorem 1 in both $(0, 2)$ and $(0, (1+\sqrt{5})/2]$, $\mathcal{O}(1/k)$ optimality gap and gradient-norm rates, Appendix Eq. (42) $\mathcal{O}(1/\sqrt{k})$ bound, non-vacuity witness |
| [LocalSmoothness.lean](Papers/arxiv_2508_19100/LocalSmoothness.lean) | §3.1, App. 5.2 | Lemma 1 parts (i)–(iii) and Lemma 2 (constructive 1D Huber-type tightness witness embedded into any nontrivial real Hilbert space) |
| [AFFGD.lean](Papers/arxiv_2508_19100/AFFGD.lean) | §3.2, App. 5.3 | Assumption 1 tangent bridge, $C^2$ local smoothness, AFFGD stepsize properties (Eq. (14)), closed-ball Bregman lower bound, Theorem 2, uniform stepsize lower bound `affgd_step_ge_of_limsup_liminf`, $\mathcal{O}(1/k)$ optimality-gap rate, gradient convergence, Opial global iterate convergence (`tendsto_affgd_minimizer`) in proper real Hilbert spaces, joint non-vacuity and non-globally-smooth quartic witnesses |
| [Robustness.lean](Papers/arxiv_2508_19100/Robustness.lean) | §3.3, App. 5.4 | Small-perturbation transfer via `scaledGamma` ($a_k \in (\gamma_k, 1)$), Lemma 3 in general real Hilbert spaces, Lyapunov decrease, summability, and convergence under growth bound Eq. (23) ($\alpha_k \le (a_k/\gamma_k)\alpha_{k-1}$), and joint non-vacuity witnesses (including strict $L_k \alpha_k > 1$) |
| [LogisticRegression.lean](Papers/arxiv_2508_19100/LogisticRegression.lean) | §4 | Feature operator `logisticFeatureMap` (`‖S‖ = S.singularValue 0`), convexity and gradient of logistic regression loss, global smoothness $L_{\mathrm{s}} = \frac{1}{4N}\sigma_{\max}(S)^2$ and minimality for $y_i = \pm 1$, adaptive $\gamma_k$ recursion (Eq. (25)) and directionality/interval lemmas, 2D non-separable AFFGD witness |
| [Errata.lean](Papers/arxiv_2508_19100/Errata.lean) | — | Compiling counterexamples on $f(t) = t^2 / 2$ for each discrepancy in `## Formalization Notes` |

## Canonical Upstream Carriers Reused

- `TauCeti.HasLipschitzGrad`, `TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound`, `TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman`, `TauCeti.hasLipschitzGrad_half_norm_sq`
- `Optimization.gradient_eq_zero_of_isMinOn`, `Optimization.clusterSet`, `Optimization.clusterSet_nonempty_of_isCompact`, `Optimization.clusterSet_eq_singleton_iff_tendsto_of_isCompact`
- `ContinuousLinearMap.singularValue`, `ContinuousLinearMap.singularValue_zero`
- `EuclideanSpace ℝ (Fin n)`
