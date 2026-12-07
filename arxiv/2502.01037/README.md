# Formalization of `arXiv:2502.01037`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Direct inversion scheme of time-domain fluorescence diffuse optical tomography by asymptotic analysis of peak time** by Shuli Chen, Junyong Eom, Gen Nakamura, and Goro Nishimura (`arXiv.tex`, `arXiv:2502.01037`), compiled **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms.

All Lean declarations reside inside namespace `Papers.arxiv_2502_01037` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `MeasureTheory` Lebesgue/interval integrals, and `TauCeti.Real.erfc` via `PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics`).

## Formalization Notes

### Formalization notes and Adjusted formulations (`arXiv:2502.01037`)

This document records mathematical statement discrepancies identified while formalizing Shuli Chen, Junyong Eom, Gen Nakamura, and Goro Nishimura, *"Direct inversion scheme of time-domain fluorescence diffuse optical tomography by asymptotic analysis of peak time"* (`arXiv.tex`, `arXiv:2502.01037`, CC BY 4.0). For each item below, the formalization in `Papers/arxiv-2502.01037/` commits both an explicit Lean 4 counterexample satisfying all standing and local assumptions of the compiled paper and a sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Summary of items:

1. **Lemma 2.1 (Eq. (2.5))**: missing bounds on $t / \lambda$ and depth $x_{c_3} / \lambda$.
2. **Proposition 2.4 (Eq. (2.11))**: unstated depth-scaling assumption $x_{c_3} - \sqrt{v D}\lambda = O(1)$.
3. **Definition 2.2 (Eq. (2.8))**: non-uniqueness of positive roots on $(0, \infty)$ due to a spurious root in $(0, t_0)$.
4. **Theorem 2.3 (Eq. (2.9))**: branch selection on $(t_0, \infty)$ and missing depth-control assumption from Proposition 2.4.
5. **Lemma 2.5 (Eq. (2.21))**: remainder order is $\Theta(\lambda^{-1/2} \dots)$ rather than $O(\lambda^{-3/2} \dots)$, and $t > \lambda k^{-1/2}$ requires separation $(1 + \delta)\lambda k^{-1/2} \le t$.
6. **Theorem 2.7 (Eq. (2.25))**: omitted $O(1)$ shift $\frac{1}{2}(k - \ell^{-1})^{-1}(\alpha_\lambda^2 - c_R)$.
7. **Large-lifetime distance inversion (Eqs. (1.5), (4.2), (4.3))**: $\alpha_\lambda^2$ cancels identically upon inverting $t$, while an $O(1)$ shift $(k - \ell^{-1})^{-1/2}(c_R / 2 - 1 / 4)$ remains.

---

### 1. Lemma 2.1: Asymptotic Behavior of $u_m(t)$ (`arXiv.tex:317–342`)

- **Compiled statement**: Assuming $x_d, x_s \in \partial\Omega$, $x_c \in \Omega$, and (2.3),
  $\bigl|\|x_d - x_c\|^2 - \|x_s - x_c\|^2\bigr| \le C t$, Lemma 2.1 asserts $u_m(t) = u_m^a(t) + O(u_m^a(t)\lambda^{-1})$ as $\lambda \gg 1$.
- **Note**: Inequality (2.3) constrains only the difference between source and detector squared distances, leaving both $t$ and the target depth $x_{c_3}$ free relative to $\lambda$:
  - *Fixed depth and time*: For $v=D=\mu_a=\beta=c=1$, $x_c = (0,0,1)$, $t = 10$, and $x_d = x_s = (L,0,0)$ with $L \to \infty$, (2.3) holds identically ($0 \le t$), yet $u_m(10) \ge \frac{3}{2} u_m^a(10)$ as $\lambda \to \infty$.
  - *Quadratic time with proportional depth*: Even when $x_c = (0,0,\lambda)$ ($x_{c_3} = \lambda$) and $x_d = x_s = (0,0,0)$, taking $t = \lambda^2$ gives a Lévy-convective mass of order $\Theta(1)$ on $s \in [t/10, t/4]$ where the Robin kernel product $\hat{\mathcal{K}}(x_{c_3}; t-s)\hat{\mathcal{K}}(x_{c_3}; s)$ exceeds $(x_{c_3}/(x_{c_3} + \beta v D t))^2$ by a constant factor, keeping $|u_m(t) - u_m^a(t)| / u_m^a(t)$ bounded away from $0$ as $\lambda \to \infty$.
- **Lean counterexamples** (`Papers/arxiv_2502_01037/SmallLifetime.lean`):
  - `Papers.arxiv_2502_01037.zeroLifetimeResponse_asymp_counterexample_fixed_depth`
  - `Papers.arxiv_2502_01037.zeroLifetimeResponse_asymp_counterexample_quad_time`
- **Adjusted formulation** (`Papers/arxiv_2502_01037/SmallLifetime.lean`):
  - `Papers.arxiv_2502_01037.zeroLifetimeResponse_asymp`: proves $|u_m(t) - u_m^a(t)| \le C_1 u_m^a(t)\lambda^{-1}$ under the added hypotheses $t \ge t_{\min} > 0$, $C_{\mathrm{lo}}\lambda \le t \le C_{\mathrm{hi}}\lambda$, and $x_{c_3} \ge \varepsilon_0 \lambda$ ($\varepsilon_0 > 0$).
  - `Papers.arxiv_2502_01037.zeroLifetimeResponse_asymp_of_horiz_bound`: deduces the same estimate automatically when the horizontal offsets satisfy $(x_{d,1}-x_{c,1})^2 + (x_{d,2}-x_{c,2})^2 + (x_{s,1}-x_{c,1})^2 + (x_{s,2}-x_{c,2})^2 \le R^2$.

---

### 2. Proposition 2.4: Zero-Lifetime Peak Time $t_0$ (`arXiv.tex:373–433`)

- **Compiled statement**: For the unique positive root $t_0 > 0$ of $P(t) = 0$ (Eq. (2.10)),
  $$t_0 = k^{-1/2}\lambda - \frac{7}{4}k^{-1} + \frac{\sqrt{k}}{\sqrt{k} + \beta\sqrt{vD}}k^{-1} + O(\lambda^{-1}) \quad (\lambda \gg 1).$$
- **Note**: At `arXiv.tex:415`, the proof substitutes $x_{c_3} \sim \sqrt{v D}\lambda$, which does not hold uniformly for $x_c \in \Omega$ when the horizontal coordinates of $x_d, x_s, x_c$ grow with $\lambda$. When $v=D=k=\beta=1$, $x_c=(0,0,1)$, and $x_d=x_s=(L,0,0)$ ($L \to \infty$), the Robin denominator $x_{c_3} + \beta\sqrt{vD}\lambda k^{-1/2}$ drops the $O(1)$ contribution of $x_{c_3}$, changing the $O(1)$ coefficient from $-5/4$ to $-7/4$ and leaving a persistent error strictly above $1/4$ for all $\lambda \ge 11$.
- **Lean counterexamples** (`Papers/arxiv_2502_01037/ZeroLifetimePeak.lean`):
  - `Papers.arxiv_2502_01037.zeroLifetimeApproxPeakTime_asymp_fixed_depth_gap`
  - `Papers.arxiv_2502_01037.zeroLifetimeApproxPeakTime_asymp_counterexample_fixed_depth`
- **Adjusted formulations** (`Papers/arxiv_2502_01037/ZeroLifetimePeak.lean`):
  - `Papers.arxiv_2502_01037.zeroLifetimeApproxPeakTime_asymp_general`: proves unconditionally for all $x_{c_3} > 0$:
    $$t_0 = k^{-1/2}\lambda - \frac{3}{4}k^{-1} - \frac{\beta v D \lambda k^{-3/2}}{x_{c_3} + \beta v D k^{-1/2}\lambda} + O(\lambda^{-1}).$$
  - `Papers.arxiv_2502_01037.zeroLifetimeApproxPeakTime_asymp` and `zeroLifetimeApproxPeakTime_asymp_of_horiz_bound`: restore (2.11) under depth control $|x_{c_3} - \sqrt{vD}\lambda| \le M$ or bounded horizontal offsets.

---

### 3. Definition 2.2: Non-Uniqueness of Positive Roots (`arXiv.tex:353–361`)

- **Compiled statement**: Defines the small-lifetime approximate peak time $t_0^p$ as *"the positive solution to $P(t) = \ell(P'(t) + P(t)^2)$"* (Eq. (2.8)).
- **Note**: For any $\ell > 0$, the equation $P(t) = \ell(P'(t) + P(t)^2)$ has more than one positive root on $(0, \infty)$. Multiplying by $t^4$ gives a continuous function approaching $-\ell\lambda^4 < 0$ as $t \to 0^+$ and equaling $-\ell t_0^4 P'(t_0) > 0$ at $t = t_0$ (since $P(t_0) = 0$ and $P'(t_0) < 0$), guaranteeing at least one spurious root $t_1 \in (0, t_0)$ for every $\ell > 0$ alongside the physical root $t_2 > t_0$ for small $\ell > 0$.
- **Lean disproofs** (`Papers/arxiv_2502_01037/SmallLifetimePeak.lean`):
  - `Papers.arxiv_2502_01037.exists_smallLifetimePeakRoot_lt_zeroLifetimeApproxPeakTime`
  - `Papers.arxiv_2502_01037.exists_two_smallLifetimePeakRoots`
- **Adjusted formulation** (`Papers/arxiv_2502_01037/SmallLifetimePeak.lean`):
  - `Papers.arxiv_2502_01037.existsUnique_isSmallLifetimePeakRoot_gt` and `smallLifetimeApproxPeakTime_spec`: prove existence and uniqueness on the physical branch $(t_0, \infty)$ (specifically within $(t_0, t_0 + 2\ell)$) for all sufficiently small $\ell > 0$.

---

### 4. Theorem 2.3: Small-Lifetime Peak-Time Expansion (`arXiv.tex:363–478`)

- **Compiled statement**: States
  $$t_0^p = k^{-1/2}\lambda - \frac{7}{4}k^{-1} + \frac{\sqrt{k}}{\sqrt{k} + \beta\sqrt{vD}}k^{-1} + \ell + O(\lambda^{-1}) \quad (\lambda \gg 1).$$
- **Note**: Theorem 2.3 relies on Definition 2.2 (branch selection) and Proposition 2.4 (depth scaling $x_{c_3} \sim \sqrt{vD}\lambda$). Fixing $x_c = (0,0,1)$ and taking $x_d = x_s = (L,0,0)$ with $L \to \infty$ produces an error strictly exceeding $1/8$ for arbitrarily small $\ell > 0$.
- **Lean counterexample** (`Papers/arxiv_2502_01037/SmallLifetimePeak.lean`):
  - `Papers.arxiv_2502_01037.smallLifetimeApproxPeakTime_asymp_counterexample_fixed_depth`
- **Adjusted formulations** (`Papers/arxiv_2502_01037/SmallLifetimePeak.lean`, `Papers/arxiv_2502_01037/DistanceInversion.lean`):
  - `Papers.arxiv_2502_01037.smallLifetimeApproxPeakTime_sub_zeroLifetimeApproxPeakTime_asymp`: proves $|t_0^p - (t_0 + \ell)| = O(\ell^2 \lambda^{-1})$ uniformly for all $x_{c_3} > 0$.
  - `Papers.arxiv_2502_01037.smallLifetimeApproxPeakTime_asymp` and `smallLifetimeApproxPeakTime_asymp_of_horiz_bound`: prove (2.9) under depth control $|x_{c_3} - \sqrt{vD}\lambda| \le M$ or bounded horizontal offsets.
  - `Papers.arxiv_2502_01037.smallLifetimeInvDist_asymp`: proves the corresponding small-lifetime distance inversion (4.1) to $O(t^{-1})$ accuracy under the same depth control.

---

### 5. Lemma 2.5: Laplace/Lévy Asymptotic Integral (`arXiv.tex:530–539`)

- **Compiled statement**: Assuming $t > \lambda k^{-1/2}$,
  $$\int_0^t e^{-(ks + \lambda^2 s^{-1})} f(s)\,ds = k^{-3/4}(\pi\lambda)^{1/2} e^{-2\lambda\sqrt{k}} f(\lambda k^{-1/2}) + O\bigl(\lambda^{-3/2} e^{-2\lambda\sqrt{k}} f(\lambda k^{-1/2})\bigr)$$
  as $\lambda \gg 1$, where $f(s) = C_0 s^{-3/2} \bigl(x_{c_3}/(x_{c_3} + \beta v D s)\bigr)^2$.
- **Discrepancies**:
  1. *Remainder order*: Near the saddle $s_0 = \lambda k^{-1/2}$, the second-order Taylor remainder of $(x_{c_3}/(x_{c_3} + \beta v D s))^2$ scales as $\Theta(\lambda^{-2})(s - s_0)^2$, while the Lévy-weighted second moment $\int_0^\infty s^{-3/2} e^{-(ks + \lambda^2/s)} (s - s_0)^2\,ds$ scales as $\Theta(\lambda)$ relative to the zeroth moment, yielding a relative remainder of order $\Theta(\lambda^{-1/2})$ rather than $O(\lambda^{-3/2})$. Taking $v=D=\mu_a=\beta=c=1$, $x_d=x_s=(0,0,0)$, $x_c=(0,0,\lambda)$, and $t=2\lambda$ exceeds $C\lambda^{-3/2} e^{-2\lambda} f(\lambda)$ for every $C$.
  2. *Upper-limit separation*: Because the saddle width is $\Theta(\lambda^{1/2})$, requiring only $t > \lambda k^{-1/2}$ allows $t = \lambda k^{-1/2} + 1$, which truncates within $O(\lambda^{-1/2})$ standard deviations of the saddle and loses at least $1/4$ of the main term, giving a counterexample to both $O(\lambda^{-3/2}\dots)$ and $O(\lambda^{-1/2}\dots)$.
- **Lean counterexamples** (`Papers/arxiv_2502_01037/LargeLifetimeIntegral.lean`):
  - `Papers.arxiv_2502_01037.integral_asymptoticResponse_counterexample_rem_order`
  - `Papers.arxiv_2502_01037.integral_asymptoticResponse_counterexample_tight_t`
- **Adjusted formulations** (`Papers/arxiv_2502_01037/LargeLifetimeIntegral.lean`):
  - `Papers.arxiv_2502_01037.integral_Ioi_asymptoticResponse_asymp` (half-line $(0,\infty)$) and `Papers.arxiv_2502_01037.integral_asymptoticResponse_asymp` (finite horizon $(1+\delta)\lambda k^{-1/2} \le t$ for any $\delta > 0$): prove the sharp remainder $O(\lambda^{-1/2} e^{-2\lambda\sqrt{k}} f(\lambda k^{-1/2}))$.

---

### 6. Theorem 2.7: Large-Lifetime Peak-Time Expansion (`arXiv.tex:579–645`)

- **Compiled statement**: Assuming (2.22) and (2.24),
  $$t_\infty^p = (k - \ell^{-1})^{-1/2}\lambda + (k - \ell^{-1})^{-3/4}\alpha_\lambda\lambda^{1/2} + O(\lambda^{-1/2}) \quad (\lambda \gg 1).$$
- **Note**: In the proof (`arXiv.tex:603–636`), replacing $((k - \ell^{-1})^{-1/2}\lambda + \varepsilon)^{-1}$ and expanding $\log\bigl((x_{c_3} + \beta v D t)/(x_{c_3} + \beta v D t_0)\bigr)$ and $\log t^{3/2}$ drops $O(\alpha_\lambda \lambda^{-1/2})$ terms inside the equation for $\varepsilon^2$, omitting the exact $O(1)$ shift
  $$\frac{1}{2}(k - \ell^{-1})^{-1}(\alpha_\lambda^2 - c_R), \qquad c_R := \frac{3}{2} + \frac{2\beta v D t_0}{x_{c_3} + \beta v D t_0} \in \Bigl[\frac{3}{2}, \frac{7}{2}\Bigr] \quad \bigl(t_0 = (k - \ell^{-1})^{-1/2}\lambda\bigr).$$
  Consequently, $|t_\infty^p - t_{\mathrm{peak}}^l|$ fails to be $O(\lambda^{-1/2})$ both when $\alpha_\lambda \to \infty$ ($\ell = \lambda$) and when $\alpha_\lambda \in [4/5, 6/5]$ is bounded away from $0$ and $\infty$ ($\ell = 4\sqrt{\pi}\lambda^{1/2}$).
- **Lean counterexamples** (`Papers/arxiv_2502_01037/LargeLifetimeAsymp.lean`):
  - `Papers.arxiv_2502_01037.largeLifetimeApproxPeakTime_asymp_counterexample_unbounded_alpha`
  - `Papers.arxiv_2502_01037.largeLifetimeApproxPeakTime_asymp_counterexample_bounded_alpha`
- **Adjusted formulations** (`Papers/arxiv_2502_01037/LargeLifetimeAsymp.lean`):
  - `Papers.arxiv_2502_01037.largeLifetimeApproxPeakTime_asymp_two_term`: bounds $|t_\infty^p - t_{\mathrm{peak}}^l| \le 21 k_0^{-1}(1 + \alpha_\lambda^2)$ uniformly for $k - \ell^{-1} \ge k_0 > 0$ and all $x_{c_3} > 0$.
  - `Papers.arxiv_2502_01037.largeLifetimeApproxPeakTime_asymp_three_term` and `largeLifetimeApproxPeakTime_asymp_three_term_of_alpha_le`: restore $\frac{1}{2}(k - \ell^{-1})^{-1}(\alpha_\lambda^2 - c_R)$ and prove remainder $O((1 + \alpha_\lambda^3)\lambda^{-1/2})$ (or $O(\lambda^{-1/2})$ when $\alpha_\lambda \le A$).

---

### 7. Large-Lifetime Distance Inversion (Eqs. (1.5), (4.2), `arXiv.tex:216–226, 763–800`)

- **Compiled statement**: Inverting (2.25) yields
  $$\lambda = (k - \ell^{-1})^{1/2} t - \tilde\alpha_t t^{1/2} + \frac{\tilde\alpha_t^2}{2}(k - \ell^{-1})^{-1/2} + O(t^{-1/2}) \quad (t \gg 1).$$
- **Note**: Substituting the sharp three-term expansion of $t = t_\infty^p$ gives
  $$(k - \ell^{-1})^{1/2} t = \lambda + (k - \ell^{-1})^{-1/4}\alpha_\lambda\lambda^{1/2} + \frac{1}{2}(k - \ell^{-1})^{-1/2}(\alpha_\lambda^2 - c_R) + O\bigl((1 + \alpha_\lambda^3)\lambda^{-1/2}\bigr),$$
  while
  $$\alpha_\lambda t^{1/2} = (k - \ell^{-1})^{-1/4}\alpha_\lambda\lambda^{1/2} + \frac{1}{2}(k - \ell^{-1})^{-1/2}\alpha_\lambda^2 + O\bigl((1 + \alpha_\lambda^3)\lambda^{-1/2}\bigr).$$
  Thus the $\alpha_\lambda^2$ terms cancel identically rather than leaving $+\frac{1}{2}\tilde\alpha_t^2(k - \ell^{-1})^{-1/2}$, and $(\alpha_\lambda - \tilde\alpha_t) t^{1/2} = \frac{1}{4}(k - \ell^{-1})^{-1/2} + O\bigl((1 + \tilde\alpha_t^3) t^{-1/2}\bigr)$, leaving the exact constant $(k - \ell^{-1})^{-1/2}(c_R / 2 - 1 / 4)$. The formula (4.2) diverges like $\tilde\alpha_t^2 / 2$ when $\ell = \lambda$ and retains an $O(1)$ error strictly exceeding $1/8$ when $\ell = 4\sqrt{\pi}\lambda^{1/2}$.
- **Lean counterexamples** (`Papers/arxiv_2502_01037/LargeLifetimeInvCounterexamples.lean`):
  - `Papers.arxiv_2502_01037.largeLifetimeInvDistPaper_counterexample_unbounded_alpha`
  - `Papers.arxiv_2502_01037.largeLifetimeInvDistPaper_counterexample_bounded_alpha`
- **Adjusted formulations** (`Papers/arxiv_2502_01037/LargeLifetimeInvAsymp.lean`, `Papers/arxiv_2502_01037/LargeLifetimeTargetAsymp.lean`):
  - `Papers.arxiv_2502_01037.largeLifetimeInvDistSharp_asymp` and `largeLifetimeInvDistSharp_asymp_of_alpha_le`: prove $O((1 + \tilde\alpha_t^3) t^{-1/2})$ (and $O(t^{-1/2})$ when $\alpha_\lambda \le A$) accuracy for `largeLifetimeInvDistSharp k ℓ t cR`.
  - `Papers.arxiv_2502_01037.largeLifetimeInvDistTwoTerm_asymp`: centers the unknown-depth term at its midpoint, achieving error at most $\frac{1}{2}(k - \ell^{-1})^{-1/2} + O((1 + \tilde\alpha_t^3) t^{-1/2})$ uniformly across all $x_{c_3} > 0$, and implies end-to-end target convergence in `reconstructTarget_largeLifetime_relReconError_asymp`.

## Source & Attribution

- **Title**: *Direct inversion scheme of time-domain fluorescence diffuse optical tomography by asymptotic analysis of peak time*
- **Author(s)**: Shuli Chen, Junyong Eom, Gen Nakamura, Goro Nishimura
- **Copyright**: Copyright © 2025 Shuli Chen, Junyong Eom, Gen Nakamura, Goro Nishimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01037 (`arXiv:2502.01037v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Findings

This formalization covers every mathematical definition, analytical integral identity, peak-time equation, asymptotic expansion, distance-inversion relation, three-S-D-pair geometric reconstruction formula, Lipschitz stability estimate, tissue-parameter benchmark check, and end-to-end asymptotic target error bound in the compiled preprint `arXiv.tex`:

1. **Mathematical Discrepancies, Counterexamples, and Adjusted formulations (`## Formalization Notes`)**: Seven compiled statements in `arXiv:2502.01037` omit required hypotheses, pick a non-unique branch, or state an incorrect remainder order or $O(1)$ term under the paper's standing assumptions:
   - **Lemma 2.1 (Eq. (2.5))**: (2.3) leaves $t$ and $x_{c_3}$ unconstrained relative to $\lambda$; both fixed-depth ($x_{c_3}=1, t=10$) and quadratic-time ($x_{c_3}=\lambda, t=\lambda^2$) counterexamples are proved, along with the repaired sharp theorem under $t \ge t_{\min} > 0$, $C_{\mathrm{lo}}\lambda \le t \le C_{\mathrm{hi}}\lambda$, and $x_{c_3} \ge \varepsilon_0 \lambda$.
   - **Proposition 2.4 (Eq. (2.11))**: relies on $x_{c_3} \sim \sqrt{vD}\lambda$, which does not follow from $x_c \in \Omega$; proved is both an unconditional arbitrary-depth expansion (`zeroLifetimeApproxPeakTime_asymp_general`), the repaired expansion under $|x_{c_3} - \sqrt{vD}\lambda| \le M$, and a fixed-depth counterexample.
   - **Definition 2.2 (Eq. (2.8))**: on $(0,\infty)$, the equation $P(t) = \ell(P'(t) + P(t)^2)$ always admits a second root in $(0, t_0)$ (`exists_two_smallLifetimePeakRoots`); uniqueness holds on the physical branch $(t_0, \infty)$ for small $\ell > 0$ (`existsUnique_isSmallLifetimePeakRoot_gt`).
   - **Theorem 2.3 (Eq. (2.9))**: inherits both branch selection on $(t_0, \infty)$ and depth control $|x_{c_3} - \sqrt{vD}\lambda| \le M$; proved are the repaired expansion, bounded-horizontal corollary, small-lifetime distance inversion (4.1) (`smallLifetimeInvDist_asymp`), and a fixed-depth counterexample.
   - **Lemma 2.5 (Eq. (2.21))**: the true second-order Taylor remainder around the saddle $s_0 = \lambda k^{-1/2}$ is $\Theta(\lambda^{-1/2} e^{-2\lambda\sqrt{k}} f(s_0))$ rather than $O(\lambda^{-3/2} \dots)$, and assuming only $t > \lambda k^{-1/2}$ permits $t = \lambda k^{-1/2} + 1$ which drops at least $1/4$ of the main term. Both counterexamples and the sharp theorem under $(1+\delta)\lambda k^{-1/2} \le t$ are proved.
   - **Theorem 2.7 (Eq. (2.25))**: omits an $O(1)$ shift $\frac{1}{2}(k - \ell^{-1})^{-1}(\alpha_\lambda^2 - c_R)$; counterexamples are proved both when $\alpha_\lambda \to \infty$ ($\ell = \lambda$) and when $\alpha_\lambda \in [4/5, 6/5]$ ($\ell = 4\sqrt{\pi}\lambda^{1/2}$), alongside sharp two-term and three-term expansions.
   - **Large-lifetime distance inversion (Eqs. (1.5), (4.2), (4.3))**: inverts with $+\frac{1}{2}\tilde\alpha_t^2(k - \ell^{-1})^{-1/2}$ whereas $\alpha_\lambda^2$ cancels identically and an $O(1)$ shift $(k - \ell^{-1})^{-1/2}(c_R/2 - 1/4)$ remains. Counterexamples for both $\alpha_\lambda \to \infty$ and bounded $\alpha_\lambda$, sharp target-dependent $O((1+\tilde\alpha_t^3)t^{-1/2})$ inversion, and target-independent inversion feeding end-to-end target convergence (`reconstructTarget_largeLifetime_relReconError_asymp`) are proved.
   See [Formalization Notes](#formalization-notes) for full details and exact theorem citations.
2. **Coupled PDE Forward Kernel**: The coupled diffusion PDEs (1.1) and (1.2) (`diffusionOp`, `robinBoundaryOp`, `fluorescenceConv`) are formulated directly, and the analytical zero-lifetime integral representation (2.1) (`zeroLifetimeResponse`) cited from Eom et al. (2024) and convolved response `emissionResponse` (`U_m`) are defined and studied directly in Lean.
3. **Numerical Figures & Simulation Tables (Sections 3 and 5)**: Figures 3.1–3.3 and Tables 1–4 report numerical PDE peak-time evaluations and simulated reconstructions rather than proved mathematical theorems. In [`Benchmark.lean`](Papers/arxiv_2502_01037/Benchmark.lean), the biological-tissue parameters (3.1), time-jitter model (5.1), relative reconstruction error (5.2), zero-noise exactness, and joint geometric and `LargeLifetimeCondition` satisfiability for Examples 5.1 and 5.2 are verified under standard Lean axioms, complemented by the end-to-end asymptotic error bound [`LargeLifetimeTargetAsymp.lean`](Papers/arxiv_2502_01037/LargeLifetimeTargetAsymp.lean).

### Source Notation Clarifications

Minor typographical discrepancies in `arXiv.tex` do not affect mathematical soundness once resolved consistently:
- Figure 4.1 caption (`arXiv.tex:840`) refers to $A, B, C$ as the three S-D pair centers and $C$ again as the target, whereas the figure geometry and equations `(4.7)–(4.10)` (`arXiv.tex:824–877`) use $O(0,0,0)$ for the initial S-D center, $A, B$ for the shifted centers, and $C$ for the target; the formalization follows `(4.7)–(4.10)` and the diagram.
- `arXiv.tex:540` and `768` print `(k - \ell)^{-1/2}` instead of `(k - \ell^{-1})^{-1/2}` (Eqs. (2.22), (4.2)).
- `arXiv.tex:961` writes `x_c = (10, 10, 30)` in prose while Example 5.2 (`arXiv.tex:940`) and Table 4 (`arXiv.tex:970`) use `x_c = (8, 7, 30)` (`benchmarkTarget30`).
- `arXiv.tex:982` (Eq. (6.1)) omits the square on $\lambda$ relative to (1.4) (`arXiv.tex:195`); `distParam` follows (1.4).

## Module Map

- [`Papers/arxiv-2502.01037.lean`](Papers/arxiv_2502_01037/): Root export module importing all 14 submodules.
- [`LevySubordinator.lean`](Papers/arxiv_2502_01037/LevySubordinator.lean): Half-line Cauchy–Schlömilch integrals, Lévy Laplace moments, and finite-time Lévy subordinator convolution identities.
- [`ForwardModel.lean`](Papers/arxiv_2502_01037/ForwardModel.lean): Half-space geometry (`upperHalfSpace`, `boundaryPlane`, `frontier_upperHalfSpace_eq_boundaryPlane`), differential operators (`diffusionOp`, `robinBoundaryOp`), convolution (`fluorescenceConv` limit as $\ell \to 0^+$ and IBP identities), `distParam`, `robinKernelFactor` enveloping bounds, `zeroLifetimeResponse`, `emissionResponse`, `asymptoticResponse`, and `asymptoticLogDeriv`.
- [`SmallLifetime.lean`](Papers/arxiv_2502_01037/SmallLifetime.lean): Repaired quantitative Lemma 2.1 (`zeroLifetimeResponse_asymp`, `zeroLifetimeResponse_asymp_of_horiz_bound`) and fixed-depth / quadratic-time counterexamples.
- [`ZeroLifetimePeak.lean`](Papers/arxiv_2502_01037/ZeroLifetimePeak.lean): Unique existence and global maximum of `t₀` (`zeroLifetimeApproxPeakTime_isPeakTime`), unconditional arbitrary-depth expansion (`zeroLifetimeApproxPeakTime_asymp_general`), depth-controlled Proposition 2.4 (`zeroLifetimeApproxPeakTime_asymp*`), and fixed-depth counterexample.
- [`SmallLifetimePeak.lean`](Papers/arxiv_2502_01037/SmallLifetimePeak.lean): Multiplicity disproof on `(0, ∞)` (`exists_two_smallLifetimePeakRoots`), sharp uniqueness on `(t₀, ∞)` (`existsUnique_isSmallLifetimePeakRoot_gt`, `smallLifetimeApproxPeakTime`), amended Theorem 2.3 (`smallLifetimeApproxPeakTime_asymp*`), and fixed-depth counterexample.
- [`LargeLifetimeIntegral.lean`](Papers/arxiv_2502_01037/LargeLifetimeIntegral.lean): Sharp half-line and finite-horizon Lemma 2.5 (`integral_Ioi_asymptoticResponse_asymp`, `integral_asymptoticResponse_asymp`) plus counterexamples to the $O(\lambda^{-3/2})$ remainder and unseparated $t > \lambda k^{-1/2}$.
- [`LargeLifetimePeak.lean`](Papers/arxiv_2502_01037/LargeLifetimePeak.lean): Equations (1.8) and (1.9) / (2.23), `LargeLifetimeCondition`, unique existence of `largeLifetimeApproxPeakTime`, `largeLifetimeAlpha`, `largeLifetimeAsympProfile`, and exact logarithmic excess-time bounds (`largeLifetime_eps_bounds`).
- [`LargeLifetimeAsymp.lean`](Papers/arxiv_2502_01037/LargeLifetimeAsymp.lean): Sharp two-term (`largeLifetimeApproxPeakTime_asymp_two_term`) and three-term (`largeLifetimeApproxPeakTime_asymp_three_term*`) expansions alongside unbounded- and bounded-$\alpha_\lambda$ counterexamples to Theorem 2.7 (Eq. (2.25)).
- [`DistanceInversion.lean`](Papers/arxiv_2502_01037/DistanceInversion.lean): Small-lifetime distance inversion (`smallLifetimeInvDist_asymp`), large-lifetime inversion definitions (`largeLifetimeInvDistPaper`, `largeLifetimeInvDistSharp`, `largeLifetimeInvDistTwoTerm`), and regime bounds.
- [`LargeLifetimeInvAsymp.lean`](Papers/arxiv_2502_01037/LargeLifetimeInvAsymp.lean): Sharp three-term (`largeLifetimeInvDistSharp_asymp*`) and target-independent two-term (`largeLifetimeInvDistTwoTerm_asymp`) large-lifetime distance inversion theorems.
- [`LargeLifetimeInvCounterexamples.lean`](Papers/arxiv_2502_01037/LargeLifetimeInvCounterexamples.lean): Unbounded- and bounded-$\alpha_\lambda$ counterexamples proving (4.2) does not achieve $O(t^{-1/2})$ error.
- [`InversionScheme.lean`](Papers/arxiv_2502_01037/InversionScheme.lean): Sphere radius (`sphereRadius`, `sphereRadius_exact`), shifted pairs (`shiftedPair`), three-perpendiculars identities, three-S-D-pair reconstruction (`reconstructTarget`), exact 3D recovery (`reconstructTarget_eq_target`), and explicit local Lipschitz stability (`reconstructTarget_lipschitz_local`, `reconstructTarget_dist_lipschitz_local`).
- [`Benchmark.lean`](Papers/arxiv_2502_01037/Benchmark.lean): Section 3/5 biological-tissue parameters (`tissueParams_pos`), multiplicative jitter model (`noisyPeakTime`), relative error (`relReconError`), and joint non-vacuity and recovery for Examples 5.1 and 5.2 (`benchmark_tissue_nonvacuity_and_recovery`).
- [`LargeLifetimeTargetAsymp.lean`](Papers/arxiv_2502_01037/LargeLifetimeTargetAsymp.lean): End-to-end large-lifetime three-S-D-pair target reconstruction error convergence (`reconstructTarget_largeLifetime_relReconError_asymp`).

## Verification

All modules build cleanly and pass axiom and linter verification under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2502_01037
```
