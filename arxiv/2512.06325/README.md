# Limit Theorems for the Wiener Process with Resetting (`arXiv:2512.06325`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. V. Logachov, O. M. Logachova, A. A. Yambartsev, and K. A. Zaykov,
*"Limit theorems for the Wiener process with resetting"* (`arXiv:2512.06325v1`), proved
unconditionally under standard Lean axioms.

## Formalization Notes

This file documents two statement discrepancies encountered when formalizing
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, and K. A. Zaykov,
*"Limit theorems for the Wiener process with resetting"* (`wr1.tex`),
together with their sharp mathematical repairs and compiled Lean 4 counterexample witnesses in
`namespace Papers.arxiv_2512_06325`.

---

### 1. Condition 3 of $\widetilde{\mathbb{AC}}_0[0, 1]$ and Continuous Singular Functions (`wr1.tex:364`)

### Source Text (`wr1.tex:357`–`wr1.tex:369`)

In Section 2 (`wr1.tex:357`), the domain $\widetilde{\mathbb{AC}}_0[0, 1] \subset \mathbb{D}[0, 1]$
of the resetting action functional $I(f)$ is specified by three conditions:
1. $f(0) = 0$ (`wr1.tex:361`);
2. at every point of discontinuity $t \in (0, 1]$, $f(t) = 0$ (`wr1.tex:363`);
3. *"for any two consecutive points of discontinuity $t^* < t^{**}$, the function defined as*
   $$\tilde{f}(s) = \begin{cases} f(s), & \text{if } s \in [t^*, t^{**}), \\ \lim_{u \uparrow t^{**}} f(u), & \text{if } s = t^{**}, \end{cases}$$
   *belongs to $\mathbb{AC}[t^*, t^{**}]$ (if $f \in \mathbb{D}[0, 1]$ has only one point of discontinuity $t^*$, we set $t^{**} = 1$, and consider the segment $[0, t^*]$ separately)."* (`wr1.tex:364`–`wr1.tex:369`).

### Mathematical Analysis

Condition 3 quantifies absolute continuity over pairs of consecutive discontinuity points
(plus $[0, t^*]$ and $[t^*, 1]$ when there is a single discontinuity point $t^*$), leaving the
zero-discontinuity case ($f \in C([0, 1])$) and any discontinuity-free prefix/suffix interval
unconstrained when taken literally:

- Let $c \in C([0, 1])$ be the **Cantor–Lebesgue staircase** (`cantorStaircase` in
  `Papers/arxiv-2512.06325/ResettingRate.lean`), which satisfies $c(0) = 0$, $c(1) = 1$, is
  continuous everywhere on $[0, 1]$ (hence has zero points of discontinuity, vacuously satisfying
  literal Conditions 2 and 3), and has $\dot{c}(t) = 0$ for Lebesgue-almost every $t \in [0, 1]$.
- Under the literal definition (`IsLiteralResettingAC0` and `literalResettingRate` in
  `Papers/arxiv-2512.06325/ResettingRate.lean`), $c$ is admissible with $\dot{c} = 0$ a.e., giving
  $$I_{\mathrm{lit}}(c) \le \lambda(1 - 0) + 0 = \lambda < \infty$$
  (`isLiteralResettingAC0_cantorStaircase`, `literalResettingRate_cantorStaircase_le`).
- By contrast, in the Section 3.1.2 proof (`wr1.tex:666`–`wr1.tex:689`), the authors explicitly
  deduce that any limit trajectory $f$ with finite rate must be absolutely continuous on every
  excursion interval $(a, b)$ on which $f$ has no discontinuities (including when $f$ is
  continuous on all of $[0, 1]$). Because `cantorStaircase` is continuous, nonconstant, and not
  absolutely continuous on $[0, 1]$ (`not_absolutelyContinuousOnInterval_cantorStaircase`), its
  true rate in Theorem 1 is $+\infty$ (`resettingRate_cantorStaircase_eq_top`).
- Since Borel LDP rate functions on metric spaces are unique, the rescaled Wiener process with
  resetting does **not** satisfy an LDP in $L^1([0, 1])$ with rate functional
  `literalResettingRate r` for any $r > 0$
  (`not_hasLDP_stdResettingWiener_literalResettingRate` in
  `Papers/arxiv-2512.06325/Theorem1LDP.lean`).

### Repair Formalized in Lean

In `IsResettingAC0` (`Papers/arxiv-2512.06325/ResettingRate.lean`), Condition 3 is stated cleanly
and uniformly over all discontinuity-free subintervals: for every $0 \le a \le s \le 1$ such that
$f(a) = 0$ and $f$ is continuous on $(a, s]$, the restriction of $f$ to $[a, s]$ is absolutely
continuous (`AbsolutelyContinuousOnInterval f a s`). Equivalently (`IsResettingL2Rep` and
`isResettingAC0_iff_isResettingL2Rep`), $f(0) = 0$, $f(t) = 0$ at every discontinuity point
$t \in (0, 1)$, and there exists $v \in L^2([0, 1])$ such that $f(s) - f(a) = \int_a^s v(u)\,\mathrm{d}u$
on every discontinuity-free interval $[a, s]$ with $0 \le a \le s < 1$. Under this repaired domain,
Theorem 1 (`hasLDP_rescaledWienerResetting_lpOne`, `hasLDP_stdResettingWiener_lpOne`) and Remark 1
(`hasLDP_rescaledWienerResetting_lp`, `hasLDP_stdResettingWiener_lp`) hold unconditionally.

---

### 2. Omitted Minus Sign in Display `(07-06-25-2)` of Theorem 2 (`wr1.tex:405`)

### Source Text (`wr1.tex:402`–`wr1.tex:411`)

Theorem 2 (`wr1.tex:402`) writes in equation `(07-06-25-2)` (`wr1.tex:405`–`wr1.tex:410`):
$$I_{\sup}(x) := \lim_{n \to \infty} \frac{1}{n} \ln \mathbf{P}\!\left(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x\right) = \begin{cases} \infty, & x < 0, \\ \sqrt{2\lambda}\,x, & x \in [0, \sqrt{2\lambda}], \\ \lambda + \frac{x^2}{2}, & x > \sqrt{2\lambda}. \end{cases}$$

### Mathematical Analysis

1. **Missing minus sign for $x > 0$:** Because $\mathbf{P}(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x) \le 1$,
   every scaled logarithmic probability $\frac{1}{n}\ln \mathbf{P}(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x)$
    lies in $[-\infty, 0]$, whereas for every $\lambda > 0$ and $x > 0$ the right-hand side of
   `(07-06-25-2)` is strictly positive ($\sqrt{2\lambda}\,x > 0$ and $\lambda + x^2 / 2 > 0$).
   In Section 3.2, equations `(02.05.3)` (`wr1.tex:831`) and `(02.05.5)` (`wr1.tex:894`) explicitly
   establish the upper and lower bounds with the negative sign $-I_{\sup}(x)$:
   $$\limsup_{n \to \infty} \frac{1}{n}\ln \mathbf{P}\!\left(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x\right) \le -I_{\sup}(x), \qquad \liminf_{n \to \infty} \frac{1}{n}\ln \mathbf{P}\!\left(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x\right) \ge -I_{\sup}(x).$$
   Thus the minus sign in front of $I_{\sup}(x)$ was omitted as a typographical slip in display
   `(07-06-25-2)`. The impossibility of the literal positive limit $+I_{\sup}(x)$ for any
   $r > 0$ and $x > 0$ is formalized in `not_tendsto_sup_rescaledWienerResetting_pos_rate`
   (`Papers/arxiv-2512.06325/Theorem2Supremum.lean`).
2. **Range $x < 0$:** Since $\sup_{t \in [0, 1]} |\xi_n(t)| \ge 0$ identically, for $x < 0$ one has
   $\mathbf{P}(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x) = 1$ and hence
   $\lim_{n \to \infty} \frac{1}{n}\ln \mathbf{P}(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x) = 0$,
   whereas $I_{\sup}(x) = +\infty$ for $x < 0$ is the value of the **distributional LDP rate
   function** of the nonnegative random variables $M_n := \sup_{t \in [0, 1]} |\xi_n(t)|$ on
   $\mathbb{R}$ (reflecting $\mathbf{P}(M_n \in (-\infty, 0)) = 0$).

### Repair Formalized in Lean

In `Papers/arxiv-2512.06325/Theorem2Supremum.lean`, `supremumRate r x` defines $I_{\sup}(x) \in [0, \infty]$
by the exact three-branch formula of `(07-06-25-2)`, and we prove both:
- **Exact logarithmic tail asymptotics (`tendsto_sup_rescaledWienerResetting_tail`):** for every
  $r > 0$ and $x \ge 0$,
  $$\lim_{n \to \infty} \frac{1}{n}\ln \mathbf{P}\!\left(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x\right) = -I_{\sup}(x);$$
- **Full distributional LDP on $\mathbb{R}$ (`hasLDP_sup_rescaledWienerResetting`):** for every
  $r > 0$, the laws of $M_n = \sup_{t \in [0, 1]} |\xi_n(t)|$ on $\mathbb{R}$ satisfy `HasLDP` at
  speed $n \to \infty$ with good rate function `supremumRate r` (including $I_{\sup}(x) = \infty$
  for all $x < 0$).

---

### 3. Standing Positivity Hypothesis on the Reset Rate (`wr1.tex:258`)

Section 2 introduces the resetting clock as a homogeneous Poisson process with rate $\lambda > 0$
(`wr1.tex:258`), and repeats $\lambda > 0$ explicitly in Lemma 2 (`wr1.tex:966`). In Theorems 1 and
2 (`wr1.tex:387`, `wr1.tex:402`), this standing assumption $r = \lambda > 0$ is made explicit as
`(hr : 0 < r)` in `isGoodRateFunction_resettingRate`, `hasLDP_rescaledWienerResetting_lpOne`,
`isGoodRateFunction_supremumRate`, `tendsto_sup_rescaledWienerResetting_tail`, and
`hasLDP_sup_rescaledWienerResetting` (when $r = 0$, $I_{\sup}(x) = 0$ on $[0, \infty)$ has
non-compact sublevel sets).

Two statement discrepancies in `wr1.tex` (Condition 3 of $\widetilde{\mathbb{AC}}_0[0, 1]$ on
`wr1.tex` lines 364–369 regarding continuous singular paths such as the Cantor–Lebesgue staircase,
and a missing minus sign in display `(07-06-25-2)` of Theorem 2 on `wr1.tex` lines 405–410) are
repaired in `IsResettingAC0` and `tendsto_sup_rescaledWienerResetting_tail`, accompanied by
machine-checked counterexample witnesses for the literal unamended formulas
(`not_hasLDP_stdResettingWiener_literalResettingRate` and
`not_tendsto_sup_rescaledWienerResetting_pos_rate`). Full details and exact line citations are
recorded in `README.md` (`## Formalization Notes`).

## Source & Attribution

- **Source work:** A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov,
  *"Limit theorems for the Wiener process with resetting"*, `arXiv:2512.06325` (v1, 2025),
  <https://arxiv.org/abs/2512.06325> (archived TeX source in
  `wr1.tex`; license record in
  `SOURCE_LICENSE.txt`).
- **Copyright & License:** Copyright (c) 2025 the author(s). Distributed under the Creative Commons
  Attribution 4.0 International License (**CC BY 4.0**,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adapted work notice (CC BY 4.0 Section 3(a)):** This directory contains an AI-generated Lean 4
  adaptation translating and formalizing the definitions, lemmas, propositions, remarks, and
  theorems of `wr1.tex`, together with two mathematical statement repairs documented in
  `README.md` (`## Formalization Notes`). No endorsement by the original authors is implied.

## Mathematical Overview

Let $B = (B(t))_{t \ge 0}$ be a standard one-dimensional Wiener process and $\nu = (\nu(t))_{t \ge 0}$
be an independent homogeneous Poisson counting process with reset rate $r = \lambda > 0$ and jump
times $0 = t_0 < t_1 < t_2 < \dots$. The **Wiener process with resetting at the origin** is given
pathwise by

$$\xi(t) = B(t) - B(t_{\nu(t)}), \qquad t \ge 0,$$

with diffusive hydrodynamic scaling $\xi_n(t) = \frac{1}{n}\xi(nt)$ for $t \in [0, 1]$. Because
càdlàg resetting jumps prevent exponential tightness in the uniform topology on $\mathbb{D}[0, 1]$,
Section 2 establishes a sample-path large deviation principle for $\xi_n$ in $L^1([0, 1])$ (and
more generally $L^p([0, 1])$ for $1 \le p < \infty$, Remark 1) with good rate functional

$$I(u) = \inf_{\substack{f \in \widetilde{\mathbb{AC}}_0[0, 1] \\ f = u \text{ a.e.}}}
  \left(\lambda\bigl(1 - t_{\max}(f)\bigr)
  + \frac{1}{2}\int_0^1 \dot{f}(t)^2\,\mathrm{d}t\right),$$

where $t_{\max}(f)$ is the length of the longest zero-valued plateau of $f$. Section 3.2 combines
this functional LDP with an explicit variational calculation over excursion intervals to derive the
exact logarithmic tail asymptotics of $\sup_{t \in [0, 1]} |\xi_n(t)|$, exhibiting a phase
transition at $x = \sqrt{2\lambda}$ between the linear regime $I_{\sup}(x) = \sqrt{2\lambda}\,x$
and the quadratic regime $I_{\sup}(x) = \lambda + x^2 / 2$.

## Source-to-Lean Correspondence

Every compiled numbered definition, proposition, remark, lemma, and theorem of `wr1.tex`
is formalized in `namespace Papers.arxiv_2512_06325`:

| Source Item (`wr1.tex`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2512_06325`) | Module |
|:--- |:--- |:--- |:--- |
| Equation `(16-05-25-1-1)` & jump-sum formula (lines 267–274) | $\xi(t) = B(t) - B(t_{\nu(t)}) = B(t) - \sum_{k=1}^{\nu(t)} \xi(t_k-)$ a.s. | `poissonJumpTime`, `lastResetTime`, `wienerResetting`, `ae_wienerResetting_eq_sub_sum_leftLim` | `ResettingProcess.lean` |
| Equation `(16-05-25-1-2)` (lines 288–296) | Rescaled process $\xi_n(t) = w_n(t) - w_n(t_{\nu(nt)}/n) = n^{-1}\xi(nt)$ in $\mathbb{D}[0, 1]$ and $L^p([0, 1])$ | `rescaledWienerResetting`, `rescaledWienerResetting_apply`, `rescaledWienerResettingLp`, `rescaledWienerResettingLpOne` | `ResettingProcess.lean` |
| **Definition 1** (lines 303–318) | Borel large deviation principle (`HasLDP`) and rate / good rate functions | `hasLDP_borel_bounds` (re-using `ProbabilityTheory.HasLDP`, `IsRateFunction`, `IsGoodRateFunction`) | `PathSpaces.lean` |
| **Definition 2** (lines 320–329) | Local large deviation principle (`ll.d.p.`) on metric balls | `HasLocalLDP`, `hasLDP_of_isExponentiallyTight_of_hasLocalLDP` | `PathSpaces.lean` |
| **Definition 3** (lines 331–338) | Exponential tightness at speed $n \to \infty$ | `isExponentiallyTight_invSpeed_iff_forall_pos` (via `ProbabilityTheory.IsExponentiallyTight`) | `PathSpaces.lean` |
| Notation list (`\widetilde{\mathbb{AC}}_0[0, 1]`, lines 357–385) | Resetting absolutely continuous càdlàg paths, $t_{\max}(f)$, and resetting rate $I(f)$ | `IsResettingAC0`, `IsResettingL2Rep`, `maxZeroIntervalLength`, `resettingRateCadlag`, `resettingRate`, `resettingRateLp` | `ResettingRate.lean` |
| **Theorem 1** (lines 387–394) | Full LDP for $(\xi_n)_{n \ge 1}$ in $L^1([0, 1])$ with good rate functional $I$ | `isGoodRateFunction_resettingRate`, `hasLDP_rescaledWienerResetting_lpOne`, `hasLDP_stdResettingWiener_lpOne` | `Theorem1LDP.lean` |
| **Remark 1** (lines 396–398) | Extension of Theorem 1 to $L^p([0, 1])$ for all $1 \le p < \infty$ | `isGoodRateFunction_resettingRateLp`, `hasLDP_rescaledWienerResetting_lp`, `hasLDP_stdResettingWiener_lp` | `Theorem1LDP.lean` |
| **Theorem 2** (lines 402–412) | Logarithmic tail asymptotics $\lim_{n\to\infty} \frac{1}{n}\ln\mathbf{P}(\sup_{t\in[0,1]} |\xi_n(t)| \ge x) = -I_{\sup}(x)$ and full distributional LDP | `supremumRate`, `isGoodRateFunction_supremumRate`, `tendsto_sup_rescaledWienerResetting_tail`, `hasLDP_sup_rescaledWienerResetting` | `Theorem2Supremum.lean` |
| **Lemma 1** (lines 417–424) | Contraction transfer of LDPs from $(C([0, 1]), \|\cdot\|_\infty)$ to $(L^p([0, 1]), \|\cdot\|_p)$ | `hasLDP_lpOne_of_continuous`, `hasLDP_lp_of_continuous` | `PathSpaces.lean` |
| **Proposition 1** (lines 435–449) | Schilder's theorem for $w_n(t) = B(nt)/n$ in $C([0, 1])$ and $L^1([0, 1])$ | `cameronMartinRate`, `cameronMartinRateL1`, `hasLDP_rescaledBrownian_continuous`, `hasLDP_rescaledBrownian_lpOne`, `hasLDP_rescaledBrownian_lp` | `CameronMartin.lean`, `Schilder.lean` |
| **Remark 2** (lines 451–453) | Exponential tightness of $(w_n)_{n \ge 1}$ in $C([0, 1])$ and $L^1([0, 1])$ | `isExponentiallyTight_rescaledBrownian_continuous`, `isExponentiallyTight_rescaledBrownian_lpOne` | `Schilder.lean` |
| Section 3.1.1 & Lemma A.1 (lines 454–529) | Compactness of bounded-variation closures in $L^p([0, 1])$ and exponential tightness of $(\xi_n)$ | `isCompact_closure_boundedVariationCadlagSet`, `isExponentiallyTight_rescaledWienerResetting_lp`, `isExponentiallyTight_rescaledWienerResetting_lpOne` | `ResettingProcess.lean` |
| **Lemma 2** (lines 966–998) | Functional Mogulskii LDP for $\nu_n(t) = \nu(nt)/n$ on $(\mathbb{D}[0, 1], \|\cdot\|_\infty, \mathcal{B}_{\mathrm{cyl}})$ | `mogulskiiPoissonRate`, `isGoodRateFunction_mogulskiiPoissonRate`, `hasLDP_rescaledPoisson_cadlag`, `hasLDP_stdResettingPoisson_cadlag` | `CadlagSpace.lean`, `MogulskiiRate.lean`, `PoissonMogulskii.lean` |
| Sections 3.1.2–3.1.3 (lines 530–824) | Local LDP upper and lower bounds for $(\xi_n)$ in $L^1([0, 1])$ and $L^p([0, 1])$ | `iInf_limsup_ball_rescaledWienerResetting_le`, `le_liminf_ball_rescaledWienerResetting` | `LocalLDPUpper.lean`, `LocalLDPLower.lean`, `Theorem1LDP.lean` |
| Section 3.2 (lines 826–926) | Variational identity `(02.05.10)`, non-closedness of $A_x$, openness of $C_x$, and upper/lower supremum bounds `(02.05.3)` & `(02.05.5)` | `supremumRate_eq_iInf_Ioc`, `not_isClosed_essSupGeSet`, `isOpen_essSupGtSet`, `limsup_sup_rescaledWienerResetting_ge_le`, `le_liminf_sup_rescaledWienerResetting_ge` | `Theorem2Supremum.lean` |

## Module Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv-2512.06325.lean` | Root umbrella module re-exporting all 12 submodules |
| `Papers/arxiv-2512.06325/PathSpaces.lean` | Path-space embeddings, Definitions 1–3, Pukhalskii local-to-global LDP theorem, and Lemma 1 |
| `Papers/arxiv-2512.06325/CadlagSpace.lean` | Uniform càdlàg space $\mathbb{D}[0, 1]$ with cylindrical $\sigma$-algebra and $L^p([0, 1])$ embeddings |
| `Papers/arxiv-2512.06325/MogulskiiRate.lean` | Homogeneous Poisson divergence and goodness of the functional Mogulskii rate on $\mathbb{D}[0, 1]$ |
| `Papers/arxiv-2512.06325/CameronMartin.lean` | Cameron–Martin space $\mathbb{AC}_0([0, 1])$ and goodness of the Cameron–Martin rate on $C([0, 1])$ and $L^1([0, 1])$ |
| `Papers/arxiv-2512.06325/Schilder.lean` | Proposition 1 (Schilder's theorem) and Remark 2 (exponential tightness of rescaled Brownian motion) |
| `Papers/arxiv-2512.06325/PoissonMogulskii.lean` | Canonical Wiener–Poisson space `StdResettingSpace` and Lemma 2 (Poisson Mogulskii LDP on $\mathbb{D}[0, 1]$) |
| `Papers/arxiv-2512.06325/ResettingProcess.lean` | Wiener process with resetting, jump-sum formula, Lemma A.1, and $L^p([0, 1])$ exponential tightness (§3.1.1) |
| `Papers/arxiv-2512.06325/ResettingRate.lean` | Space $\widetilde{\mathbb{AC}}_0[0, 1]$, excursion decomposition, resetting rate $I(f)$, and Cantor staircase witness |
| `Papers/arxiv-2512.06325/LocalLDPLower.lean` | Local LDP lower bound for $(\xi_n)$ in $L^p([0, 1])$ (§3.1.3) |
| `Papers/arxiv-2512.06325/LocalLDPUpper.lean` | Compact trajectory regularity and finite-excursion Cameron–Martin lower bounds (§3.1.2) |
| `Papers/arxiv-2512.06325/Theorem1LDP.lean` | Local LDP upper bound, Theorem 1 ($L^1$ LDP), Remark 1 ($L^p$ LDP), and literal Condition 3 disproof |
| `Papers/arxiv-2512.06325/Theorem2Supremum.lean` | Variational calculation for $I_{\sup}$, Theorem 2 (supremum tail asymptotics and LDP), and literal sign disproof |
