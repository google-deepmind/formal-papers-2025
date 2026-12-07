# Lean 4 Formalization of `arXiv:2511.03953v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

> **Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels**  
> Wuxia Chen, Taposh Banerjee, Vahid Tarokh  
> `arXiv:2511.03953v1` (`https://arxiv.org/abs/2511.03953`)

All declarations are isolated inside `namespace Papers.arxiv_2511_03953`, exported via
[`Papers/arxiv_2511_03953.lean`](Papers/arxiv_2511_03953/), and proved completely under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom
axioms.

## Formalization Notes

The notes below record mathematical discrepancies and implicit conventions identified in `main.tex`
(`arXiv:2511.03953v1`, *Conditional Score Learning for Quickest Change Detection in Markov Transition
Kernels* by Wuxia Chen, Taposh Banerjee, and Vahid Tarokh) during Lean 4 formalization, together
with their amended statements and constructive Lean 4 witnesses.

---

### 1. Missing Factor of `1/2` in Conditional Drift and Hyvärinen–Fisher Identities (`Eqs. (5)–(8)`)

- **Source location**: `main.tex`, Section 2.2
  (`Eq. (5)` at L177–180, `Eq. (6)` at L185–188, `Eq. (7)` at L191–194, and
  `Eq. (8)` at L197–200).
- **Description of discrepancy**:
  In `Eq. (2)` (L144–148), the conditional Hyvärinen score
  carries the standard factor of $\frac{1}{2}$ on the squared score norm:
  $$S_H(y, x; p) \triangleq \frac{1}{2} \|\nabla_y \log p(y \mid x)\|^2 + \Delta_y \log p(y \mid x),$$
  whereas `Eq. (4)` (L174–176) defines the conditional
  Fisher divergence *without* a factor of $\frac{1}{2}$:
  $$D_F(p \| q \mid x) \triangleq \mathbb{E}_{y \sim p(\cdot \mid x)}
    \left\|\nabla_y \log p(y \mid x) - \nabla_y \log q(y \mid x)\right\|^2.$$
  Expanding $\frac{1}{2}\|s_p - s_q\|^2 = \frac{1}{2}\|s_p\|^2 - \langle s_p, s_q \rangle +
  \frac{1}{2}\|s_q\|^2$ and integrating by parts gives
  $$\mathbb{E}_{y \sim p(\cdot \mid x)}\!\left[\frac{1}{2}\|\nabla_y \log p(y \mid x)\|^2 + S_H(y, x; q)\right]
    = \frac{1}{2} D_F(p \| q \mid x)$$
  in `Eq. (5)` rather than $D_F(p \| q \mid x)$, and consequently
  $$\mathbb{E}_{y \sim p(\cdot \mid x)}[s(y, x; p, q)] = -\frac{1}{2} D_F(p \| q \mid x), \qquad
    \mathbb{E}_{(x, y) \sim p}[s(y, x; p, q)] = -\frac{1}{2}\mathbb{E}_{x \sim \pi_p}[D_F(p \| q \mid x)],$$
  and $\mathbb{E}_{(x, y) \sim q}[s(y, x; p, q)] = +\frac{1}{2}\mathbb{E}_{x \sim \pi_q}[D_F(q \| p \mid x)]$
  in `Eqs. (6)–(8)` rather than $\mp D_F(\cdot \mid x)$.
- **Constructive counterexample and repair**:
  - **Counterexample**: In
    [`Papers/arxiv_2511_03953/GaussianKernelWitness.lean`](Papers/arxiv_2511_03953/GaussianKernelWitness.lean),
    `gaussian_conditional_drift_half_factor_counterexample` evaluates unit-variance 1D Gaussian
    transition densities $p_0(y \mid x) = \mathcal{N}(y; 0, 1)$ and
    $p_1(y \mid x) = \mathcal{N}(y; 1, 1)$ on `EuclideanSpace ℝ (Fin 1)`:
    - Conditional scores: $\nabla_y \log p_0(y) = -y$ and $\nabla_y \log p_1(y) = -(y - 1)$, so
      $D_F(p_0 \| p_1 \mid ()) = \mathbb{E}_{p_0}[1] = 1$.
    - Hyvärinen score difference: $s(y, (); p_0, p_1) = (\frac{1}{2}y^2 - 1) - (\frac{1}{2}(y - 1)^2 - 1)
      = y - \frac{1}{2}$, so $\int p_0(y \mid ()) s(y, (); p_0, p_1)\,dy = -\frac{1}{2}
      = -\frac{1}{2} D_F(p_0 \| p_1 \mid ()) \ne -D_F(p_0 \| p_1 \mid ()) = -1$.
  - **Formalized repairs**: `integral_hyvarinen_identity`, `integral_hyvarinenDiff_given_x`,
    `stationary_negative_drift`, and `stationary_positive_drift` in
    [`Papers/arxiv_2511_03953/ConditionalScore.lean`](Papers/arxiv_2511_03953/ConditionalScore.lean).

---

### 2. Non-Integer Upper Summation Limit $L^*$ in Theorem 6.2 (Unnumbered Display Following `Eq. (27)`)

- **Source location**: `main.tex`, Section 6.2, Theorem 6.2 (`Eq. (27)` and the unnumbered
  `align*` display following it at L613–625).
- **Description of discrepancy**:
  In the proof of Theorem 6.2, the continuous truncation point
  $L^* = \frac{-1 + \sqrt{1 + 8A}}{2}$ (where $A = \exp(8\delta(b - \mu)/\mu^2) > 1$) is
  real-valued, whereas the finite sum $\sum_{N=1}^L \frac{N(N+1)}{2}$ in `Eq. (27)` and the
  unnumbered `align*` display following it (`main.tex` L624, written with upper limit $L^*$)
  ranges over integer indices $N = 1, \dots, L$. Taking the integer floor $L = \lfloor L^* \rfloor$
  guarantees $L \ge 1$ for all $A > 1$ (since $\sqrt{1 + 8A} > 3 \implies L^* > 1$) and ensures
  $N(N + 1) \le L(L + 1) \le 2A$ so every summand $1 - \frac{N(N+1)}{2A}$ is nonnegative. By
  convexity of $u \mapsto u^{-2}$ between $u_1 = \sqrt{L(L+1)/2}$ and
  $u_2 = \sqrt{(L+1)(L+2)/2}$, the integer sum satisfies
  $$1 + \sum_{N=1}^{\lfloor L^* \rfloor} \left(1 - \frac{N(N+1)}{2A}\right) \ge \frac{2\sqrt{2}}{3}\sqrt{A}$$
  for every real $A > 1$.
- **Constructive counterexample and repair**:
  - **Counterexample**: In
    [`Papers/arxiv_2511_03953/GaussianKernelWitness.lean`](Papers/arxiv_2511_03953/GaussianKernelWitness.lean),
    `theorem62_noninteger_limit_counterexample` evaluates $A = 2 > 1$, showing that
    $L^* = \frac{-1 + \sqrt{17}}{2} \in (1, 2)$ is not a natural number
    ($\forall n \in \mathbb{N},\, n \ne L^*$), while its integer floor $L = \lfloor L^* \rfloor = 1$
    yields $1 + (1 - \frac{2}{4}) = \frac{3}{2} \ge \frac{2\sqrt{2}}{3}\sqrt{2} = \frac{4}{3}$.
  - **Formalized repairs**: `floor_opt_quadratic_sum_bound` and `mtbfa_exponential_lower_bound` in
    [`Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean`](Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean).

---

### 3. Implicit Positivity Condition $I > 0$ in Theorem 7.1

- **Source location**: `main.tex`, Section 7, Theorem 7.1 (definition of $n_0$ and
  `Eqs. (30)–(31)` at L633–688).
- **Description of implicit convention**:
  Theorem 7.1 defines $I \triangleq \mathbb{E}_1[\varphi(s(B_t))] < \infty$ and
  $n_0 \triangleq \lfloor (b + \mu)/I \rfloor$ without writing $0 < I$ explicitly in the theorem
  statement. However, strict positivity $0 < I$ is needed so that $n_0$ is well-defined,
  $n_0(b) \to \infty$ as $b \to \infty$, and the Hoeffding lower-tail condition $b - n I < 0$ for
  $n \ge n_0 + 1$ (`Eqs. (30)–(31)`) is satisfied. Under non-degenerate conditional Fisher
  divergence, Section 2.2 (`Eq. (8)`) and the truncation drift-preservation result in Section 5.2
  guarantee strictly positive post-change drift.
- **Formalized clarification**:
  `detection_delay_nonasymptotic_upper_bound` and `detection_delay_asymptotic_upper_bound` in
  [`Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean`](Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean) make this
  implicit positivity assumption explicit via the hypothesis `hI : 0 < I`. Joint non-vacuity
  alongside Theorem 6.2 is witnessed by `witness_joint_main_theorems_nonvacuous` in
  [`Papers/arxiv_2511_03953/GaussianKernelWitness.lean`](Papers/arxiv_2511_03953/GaussianKernelWitness.lean) with
  $I = 1/4 > 0$.

## Source & Attribution

- **Title**: Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels
- **Authors**: Wuxia Chen, Taposh Banerjee, Vahid Tarokh
- **Source version**: `arXiv:2511.03953v1` (`https://arxiv.org/abs/2511.03953`, compiled from
  `main.tex`)
- **Copyright**: Original paper copyright © 2025 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  `https://creativecommons.org/licenses/by/4.0/`; full legal code at
  `https://creativecommons.org/licenses/by/4.0/legalcode`), provided without warranties.
- **Modifications**: Mathematical definitions, lemmas, propositions, theorems, and constructive
  witnesses have been translated and formalized in Lean 4; no endorsement by the original authors is
  implied.

## Module Structure

- [`Papers/arxiv_2511_03953/ConditionalScore.lean`](Papers/arxiv_2511_03953/ConditionalScore.lean) — Section 2 (`Eqs. (1)–(8)`):
  conditional score $\nabla_y \log p(y \mid x)$, conditional Hyvärinen score $S_H(y, x; p)$,
  score difference $s(y, x; p, q)$, conditional Fisher divergence $D_F(p \| q \mid x)$,
  multivariate integration by parts on `EuclideanSpace ℝ (Fin d)`, and stationary drift sign
  identities.
- [`Papers/arxiv_2511_03953/ScoreMatching.lean`](Papers/arxiv_2511_03953/ScoreMatching.lean) — Section 3 (`Eqs. (9)–(15)`):
  joint vs. conditional score identity, conditional score-matching objective $J(\theta)$,
  integration-by-parts elimination of the unknown target score, and surrogate loss $\widetilde{J}(\theta)$
  minimizer equivalence.
- [`Papers/arxiv_2511_03953/ChangePointModel.lean`](Papers/arxiv_2511_03953/ChangePointModel.lean) — Sections 4–5
  (`Assumption 4.1`, `Lemma 4.2`, `Eqs. (16)–(21)`): time-inhomogeneous change-point Markov chain
  laws $\mathbb{P}_\infty$ and $\mathbb{P}_\nu$, `MTBFA` and `MD` criteria, consecutive-pair Markov
  chain $B_t = (X_t, X_{t+1})$ and $(l+1)$-step Doeblin minorization inheritance, untruncated and
  truncated SCUSUM stopping times, and exponential-tail truncation drift preservation.
- [`Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean`](Papers/arxiv_2511_03953/FalseAlarmAndDelay.lean) — Sections 6–7
  (`Lemma 6.1`, `Theorem 6.2`, `Theorem 7.1`, `Eqs. (22)–(34)`): Glynn–Ormoneit Hoeffding
  concentration inequalities for Markov chains and contiguous blocks of consecutive pairs,
  exponential lower bound on the mean time before false alarm, and non-asymptotic and asymptotic
  upper bounds on expected detection delay.
- [`Papers/arxiv_2511_03953/GaussianKernelWitness.lean`](Papers/arxiv_2511_03953/GaussianKernelWitness.lean) — Section 8.1
  (`Eqs. (35)–(36)`) & constructive witnesses: discrete-time isotropic Gaussian Markov transition
  kernel with Langevin nonlinear drift and closed-form conditional score, constructive
  counterexamples for Notes 1 and 2 in `## Formalization Notes`, and joint non-vacuity witness on
  a two-state Markov chain satisfying all hypotheses of `Theorem 6.2` and `Theorem 7.1`
  simultaneously.
- [`PaperLib/Probability/MarkovChain/DoeblinHoeffding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/DoeblinHoeffding.lean) —
  Reusable library module establishing the consecutive-pair lifted Markov kernel
  `ProbabilityTheory.Kernel.pairLiftKernel`, Doeblin minorization inheritance
  `IsDoeblinMinorized.pairLiftKernel`, total-variation oscillation contraction, and the
  Glynn–Ormoneit Hoeffding concentration inequality `IsMarkovChain.glynnOrmoneit_hoeffding_abs_ge_le`.

## Source Correspondence Table

| Source reference (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2, `Eq. (1)` (`main.tex:131–153`) | `condScore`, `condScore_apply`, `condScore_of_cond_indep`, `condScore_of_indep` | Positive conditional density $p(y \mid x) > 0$ and differentiability in $y \in \mathbb{R}^d$; Lean encodes $p : \alpha \to \mathbb{R}^d \to \mathbb{R}$ and `gradient (fun z ↦ Real.log (p x z)) y` | $\nabla_y \log p(y \mid x)$ equals the gradient of $\log p(x, \cdot)$ at $y$, and equals $0$ when $p(x, \cdot)$ is constant (`condScore_of_indep`) | `EuclideanSpace ℝ (Fin d)`, `gradient`, `Real.log` | Canonical `EuclideanSpace` carrier; exact `gradient` operator; zero surrogate coordinates | `FAITHFUL` |
| Section 2, `Eq. (2)` (`main.tex:142–153`) | `condHyvarinenScore`, `condHyvarinenScore_of_indep` | Twice-differentiable conditional density $p(y \mid x) > 0$ on $\mathbb{R}^d$ | $S_H(y, x; p) = \frac{1}{2} \|\nabla_y \log p(y \mid x)\|^2 + \sum_{i=1}^d \partial_{y_i}^2 \log p(y \mid x)$ | `partialDeriv`, `condScore`, `Finset.univ` | Exact $1/2$ norm-squared coefficient and coordinate Laplacian sum | `FAITHFUL` |
| Section 2.1, `Eq. (3)` (`main.tex:159–164`) | `hyvarinenDiff`, `hyvarinenDiff_swap`, `hyvarinenDiff_self` | Pair of positive smooth transition densities $p, q$ on $\mathbb{R}^d$ | $s(y, x; p, q) = S_H(y, x; p) - S_H(y, x; q)$, antisymmetric under swapping $p, q$ (`hyvarinenDiff_swap`) | `condHyvarinenScore` | Exact sign convention $S_H(\cdot; p) - S_H(\cdot; q)$ matching Sections 2, 5, and 8 | `FAITHFUL` |
| Section 2.2, `Eq. (4)` (`main.tex:172–182`) | `condFisherDiv`, `condFisherDiv_nonneg`, `condFisherDiv_eq_zero_iff_ae`, `condFisherDiv_eq_zero_iff_ae_withDensity` | Integrable squared score difference under conditional law $\mu_x$; nonnegativity holds unconditionally (`condFisherDiv_nonneg`) | $D_F(p \| q \mid x) = \int \|\nabla_y \log p(y \mid x) - \nabla_y \log q(y \mid x)\|^2 \, d\mu_x(y) \ge 0$, vanishing iff scores agree $\mu_x$-a.e. | `MeasureTheory.integral`, `condScore` | Exact squared Euclidean norm definition without $1/2$; full a.e. characterization | `FAITHFUL` |
| Section 2.2, `Eq. (5)` (`main.tex:177–182`) | `integral_partialDeriv_eq_zero_of_tendsto`, `integral_mul_divergence_eq_neg_integral_inner`, `integral_laplacian_log_self_eq_neg_fisher`, `integral_hyvarinen_identity` | Boundary decay of $p(x, y) \partial_{y_i} \log q(x, y)$ as $\lvert y_i \rvert \to \infty$ (`Tendsto ... atBot/atTop (𝓝 0)`) and Bochner integrability of each coordinate term | Integration by parts on $\mathbb{R}^d$ gives $\int p(x, y) (\frac{1}{2}\|\nabla_y \log p(y \mid x)\|^2 + S_H(y, x; q))\,dy = \frac{1}{2} D_F(p \| q \mid x)$ (reconciling the $1/2$ factor relative to Eq. (4)) | `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin d)`, `PiLp.volume_preserving_toLp` | Rigorous Fubini + improper-integral boundary decay hypotheses; $1/2$ factor verified via `gaussian_conditional_drift_half_factor_counterexample` | `SOURCE REPAIRED (counterexample in Note 1)` |
| Section 2.2, `Eq. (6)` (`main.tex:184–188`) | `integral_laplacian_log_other_eq_neg_inner`, `integral_hyvarinenDiff_given_x`, `integral_hyvarinenDiff_given_x_nonpos` | Boundary decay of $p(x, y) \partial_{y_i} \log p(x, y)$ and $p(x, y) \partial_{y_i} \log q(x, y)$ plus coordinate integrability | $\int p(x, y) s(y, x; p, q)\,dy = -\frac{1}{2} D_F(p \| q \mid x) \le 0$ (repairing the omitted $1/2$ factor in `Eq. (6)`) | `hyvarinenDiff`, `condFisherDiv` | Exact $1/2$ factor verified against 1D Gaussian counterexample; nonpositivity proved | `SOURCE REPAIRED (counterexample in Note 1)` |
| Section 2.2, `Eq. (7)` (`main.tex:189–194`) | `stationary_negative_drift`, `stationary_negative_drift_nonpos`, `stationary_negative_drift_strict` | Stationary marginal $\pi_p$ on $\alpha$, conditional boundary decay and integrability for $\pi_p$-a.e. $x$ | $\mathbb{E}_{(x,y) \sim p}[s(y, x; p, q)] = -\frac{1}{2} \int D_F(p \| q \mid x)\,d\pi_p(x) \le 0$, strictly $< 0$ when $D_F > 0$ on a positive-measure set | `MeasureTheory.integral`, `condFisherDiv` | Exact stationary expectation with repaired $1/2$ factor and strict negativity | `SOURCE REPAIRED (counterexample in Note 1)` |
| Section 2.2, `Eq. (8)` (`main.tex:195–201`) | `stationary_positive_drift`, `stationary_positive_drift_nonneg`, `stationary_positive_drift_strict` | Stationary post-change marginal $\pi_q$ on $\alpha$, conditional boundary decay and integrability for $\pi_q$-a.e. $x$ | $\mathbb{E}_{(x,y) \sim q}[s(y, x; p, q)] = +\frac{1}{2} \int D_F(q \| p \mid x)\,d\pi_q(x) \ge 0$, strictly $> 0$ when $D_F > 0$ on a positive-measure set | `MeasureTheory.integral`, `condFisherDiv` | Exact stationary expectation with repaired $1/2$ factor and strict positivity | `SOURCE REPAIRED (counterexample in Note 1)` |
| Section 3.1, `Eq. (9)` (`main.tex:251–258`) | `joint_vs_cond_score` | Marginal density $\pi(x) > 0$, conditional density $p(\cdot \mid x)$ continuous and nonzero at $y$, joint density $\pi(x) p(y \mid x)$ | $\nabla_y \log (\pi(x) p(y \mid x)) = \nabla_y \log p(y \mid x)$ | `gradient`, `Real.log` | Exact identity for every $(x, y)$ with positive densities | `FAITHFUL` |
| Section 3.1, `Eqs. (10)–(11)` (`main.tex:260–295`) | `condScoreMatchingLoss`, `condScoreMatchingLoss_nonneg`, `condScoreMatchingLoss_expand` | Joint density $\pi(x) p(y \mid x) \ge 0$, score network $\psi(y, x; \theta)$, square-integrability | $J(\theta) = \frac{1}{2}\mathbb{E}_{p_{\mathrm{joint}}}[\|\psi(y, x; \theta) - \nabla_y \log p(y \mid x)\|^2] \ge 0$ expands into $\frac{1}{2}\mathbb{E}[\|\psi\|^2] + \frac{1}{2}\mathbb{E}[\|\nabla_y \log p\|^2] - \mathbb{E}[\langle \psi, \nabla_y \log p \rangle]$ | `condScore`, `RealInnerProductSpace` | Exact quadratic expansion with all three terms | `FAITHFUL` |
| Section 3.1, `Eqs. (12)–(15)` (`main.tex:303–344`) | `cross_term_eq_divergence`, `surrogateScoreMatchingLoss`, `condScoreMatchingLoss_eq_surrogate_add_const`, `isMinOn_condScoreMatchingLoss_iff`, `condScoreMatchingLoss_eq_zero_iff_ae` | Boundary decay of $p(x, y) \psi_i(y, x; \theta)$ as $\lvert y_i \rvert \to \infty$ (`Eq. (14)`) and integrability under $\pi(x) p(y \mid x)$ | $-\mathbb{E}[\langle \psi, \nabla_y \log p \rangle] = \mathbb{E}[\nabla_y \cdot \psi(y, x; \theta)]$, so $J(\theta) = \widetilde{J}(\theta) + C_p$ where $\widetilde{J}(\theta) = \mathbb{E}[\sum_i (\frac{1}{2}\psi_i^2 + \partial_{y_i}\psi_i)]$ matches `main.tex:336` verbatim and shares exact minimizers on any $s$ (`isMinOn_condScoreMatchingLoss_iff`) | `partialDeriv`, `IsMinOn`, `Filter.Tendsto` | Exact `1/2` factor matching `Eq. (15)` (`main.tex:336`); zero-loss a.e. characterization | `FAITHFUL` |
| Section 4, `Eqs. (16)–(17)` (`main.tex:353–381`) | `changePointKernel`, `noChangeLaw`, `changePointLaw`, `changePointLaw_zero`, `mtbfa`, `meanDelay`, `meanDelay_zero_of_one_le` | Markov kernels `P Q : Kernel E E` (`[IsMarkovKernel P] [IsMarkovKernel Q]`), initial law `π₀ : Measure E`, change-point `ν : ℕ`, stopping time `T : (ℕ → E) → ℕ∞` | $\mathbb{P}_\infty = \mathrm{markovChainLaw}\,\pi_0\,P$, $\mathbb{P}_\nu = \mathrm{inhomMarkovChainLaw}\,\pi_0\,(\text{if } t < \nu \text{ then } P \text{ else } Q)$, $\mathrm{MTBFA}(T) = \mathbb{E}_\infty[T]$, $\mathrm{MD}(T) = \mathbb{E}_\nu[T - \nu \mid T > \nu]$, and $\mathrm{MD}(T) = \mathbb{E}_1[T]$ at $\nu = 0$ when $T \ge 1$ | `TauCeti.Probability.markovChainLaw`, `ProbabilityTheory.inhomMarkovChainLaw` | Built directly on canonical `TauCeti` and `PaperLib` Markov path laws | `FAITHFUL` |
| Section 4, Assumption 4.1 & Lemma 4.2 (`main.tex:386–405`) | `pairProcessOfPath`, `hasLaw_pairProcessOfPath`, `IsDoeblinMinorized.pairLiftKernel` | `IsDoeblinMinorized (P ^ l) lam phi` on `Kernel E E` (`[MeasurableSpace E]`) | Consecutive-pair trajectory $B_t = (X_t, X_{t+1})$ is a homogeneous Markov chain with kernel `P.pairLiftKernel`, which satisfies $(l+1)$-step Doeblin minorization `IsDoeblinMinorized (P.pairLiftKernel ^ (l + 1)) lam (phi ⊗ₘ P)` | `ProbabilityTheory.Kernel.pairLiftKernel`, `IsDoeblinMinorized` | Universe-polymorphic on arbitrary `[MeasurableSpace E]`; proved unconditionally from `IsDoeblinMinorized` | `FAITHFUL` |
| Section 5, `Eqs. (18)–(19)` & truncation definition (`main.tex:428–460`) | `truncateScore`, `untruncatedSCUSUM`, `truncatedSCUSUM`, `cusumProcess_pair_eq_sup'_sum_Icc`, `one_le_truncatedSCUSUM` | Score function `s : E × E → ℝ`, truncation bound `M : ℝ` (`0 ≤ M`), threshold `b : ℝ` (`0 < b`) | $\varphi_M(x) = \max(-M, \min(M, x))$, untruncated and truncated SCUSUM stopping times $T(b) = \inf\{n \ge 1 : \max_{1 \le k \le n}\sum_{i=k}^n \varphi_M(s(X_{i-1}, X_i)) \ge b\} \ge 1$ | `ProbabilityTheory.cusumProcess`, `ProbabilityTheory.cusumStoppingTime` | Built directly on canonical `PaperLib` CUSUM process and stopping time | `FAITHFUL` |
| Section 5.2, `Eqs. (20)–(21)` & Remark (`main.tex:470–517`) | `integral_truncateScore_eq_decomp`, `measureReal_lt_le_of_integrable_exp_abs`, `neg_leftTail_truncation_error_le`, `exists_threshold_integral_truncateScore_lt_zero`, `exists_threshold_integral_truncateScore_pos` | Integrable score $X$ with $\mathbb{E}[e^{\lambda \lvert X \rvert}] < \infty$ for some $\lambda > 0$ and $\mathbb{E}[X] < 0$ (resp. $\mathbb{E}[X] > 0$) | Exact decomposition of $\mathbb{E}[\varphi_M(X)]$, exponential tail bound $\mathbb{P}(X < x) \le \mathbb{E}[e^{\lambda \lvert X \rvert}] e^{\lambda x}$, and existence of $M_0 > 0$ preserving strict negative (resp. positive) drift for all $M \ge M_0$ | `MeasureTheory.Integrable`, `MeasureTheory.integral`, `truncateScore` | Generalizes density-based integration by parts via layer-cake representation without requiring a Lebesgue density | `GENERALIZES` |
| Section 6.1, Lemma 6.1 (`main.tex:529–541`) | `markov_hoeffding_bound`, `pairChain_block_hoeffding_ge_le`, `pairChain_block_hoeffding_le_le` | `IsDoeblinMinorized (κ ^ l) lam phi` (`0 < l`, `0 < lam`), bounded observable $\lvert f(y) \rvert \le M$ (`0 < M`), `n * ε > μ_f` | $\mathbb{P}(\lvert S_n - \mathbb{E}[S_n] \rvert \ge n\varepsilon) \le 2\exp(-2(n\varepsilon - \mu_f)^2 / (n\mu_f^2))$, plus upper/lower-tail bounds on arbitrary contiguous blocks `Finset.Ico k (k + m)` of consecutive pairs with $\mu = 2((l+1)+1)M/\lambda$ | `Kernel.glynnOrmoneit_hoeffding_abs_ge_le`, `IsMarkovChain.glynnOrmoneit_hoeffding_ge_le` | Proved unconditionally via coupling + Azuma–Hoeffding in `DoeblinHoeffding.lean`; generalizes $\epsilon > 0$ to $\mu_f < n\epsilon$ and arbitrary block offsets $k$ | `GENERALIZES` |
| Section 6.2, Theorem 6.2 (`main.tex:547–627`) | `quadratic_lower_bound_eq31`, `floor_opt_quadratic_sum_bound`, `mtbfa_exponential_lower_bound` | Pre-change Doeblin minorization `IsDoeblinMinorized (P ^ l) lam phi` (`0 < lam`), stationary negative drift $\mathbb{E}_\infty[\varphi_M(s(B_t))] = -\delta < 0$, threshold $b > \mu = 2((l+1)+1)M/\lambda$ (with $(\tilde{l}, \tilde{\lambda}) = (l + 1, \lambda)$ from `IsDoeblinMinorized.pairLiftKernel`) | $\mathbb{E}_\infty[T(b)] \ge \frac{2\sqrt{2}}{3} \exp\!\left(\frac{4\delta(b - \mu)}{\mu^2}\right)$ | `mtbfa`, `truncatedSCUSUM`, `pairChain_block_hoeffding_ge_le` | Integer floor $L = \lfloor (-1 + \sqrt{1 + 8A})/2 \rfloor$ in the unnumbered `align*` display following `Eq. (27)` repaired (`floor_opt_quadratic_sum_bound`, `theorem62_noninteger_limit_counterexample`); jointly inhabited in `witness_joint_main_theorems_nonvacuous` | `SOURCE REPAIRED (counterexample in Note 2)` |
| Section 7, Theorem 7.1 (`main.tex:633–688`) | `detection_delay_nonasymptotic_upper_bound`, `detection_delay_asymptotic_upper_bound` | Post-change Doeblin minorization `IsDoeblinMinorized (Q ^ l) lam phi` (`0 < lam`), stationary positive drift $\mathbb{E}_1[\varphi_M(s(B_t))] = I > 0$ (implicit in $n_0 = \lfloor (b + \mu)/I \rfloor \to \infty$), threshold $b \in \mathbb{R}$ ($b \ge I$ in the asymptotic rate) | $\mathbb{E}_1[T(b)] \le 1 + n_0 + 1 + \sqrt{\frac{2\pi(n_0+1)}{C}} + \frac{2}{C}e^{-C(n_0+1)/2} < \infty$ with $n_0 = \lfloor (b + \mu)/I \rfloor$, $C = 2I^2/\mu^2$, and $\mathbb{E}_1[T(b)] \le 1 + n_0(b)(1 + \eta(b))$ with $\eta(b) \to 0$ as $b \to \infty$ | `mtbfa`, `truncatedSCUSUM`, `pairChain_block_hoeffding_le_le` | Jointly inhabited in `witness_joint_main_theorems_nonvacuous`; explicit `0 < I` guards $n_0 = \lfloor (b + \mu)/I \rfloor$ (Note 3) | `FAITHFUL (implicit convention clarified in Note 3)` |
| Section 8.1, `Eqs. (35)–(36)` (`main.tex:723–751`) | `gaussianTransitionDensity`, `hasGradientAt_log_gaussianTransitionDensity`, `gradient_log_gaussianTransitionDensity`, `langevinTransitionMean`, `gradient_log_langevinGaussianTransitionDensity` | Noise scale $\sigma > 0$, drift $\mu : \mathbb{R}^d \to \mathbb{R}^d$ (specialized to $\mu(x) = x + (f(x) - \nabla V(x))$), states $x, y \in \mathbb{R}^d$ | $\nabla_y \log p(y \mid x) = -\frac{1}{\sigma^2}(y - \mu(x)) = -\frac{1}{\sigma^2}(y - x - (f(x) - \nabla V(x)))$ | `EuclideanSpace ℝ (Fin d)`, `gradient`, `Real.tanh` | Generalizes $d = 10$ to arbitrary `d : ℕ` on `EuclideanSpace ℝ (Fin d)` | `GENERALIZES` |
