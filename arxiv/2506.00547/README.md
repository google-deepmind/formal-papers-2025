# Symmetrization for High-Dimensional Dependent Random Variables (`arXiv:2506.00547v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan B. Hill, *Symmetrization for high dimensional dependent random
variables* (`arXiv:2506.00547v1`, compiled source `symm_convex_dep_v12.tex`),
verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `symm_convex_dep_v12.tex` (`arXiv:2506.00547v1`,
Jonathan B. Hill, *Symmetrization for high dimensional dependent random variables*).

Each statement discrepancy below is witnessed by a compiling formal counterexample on a concrete
finite probability space or asymptotic sequence in `Papers/arxiv_2506_00547/Errata.lean`
(verified under standard Lean axioms) and addressed in the corresponding formalized theorems.

---

### 1. Boundedness Assumption on Block Multipliers in Proposition 2.1

- **Location**: `symm_convex_dep_v12.tex`, Proposition 2.1 (lines 338–352) and Appendix A
  (lines 826–834).
- **Note**: Proposition 2.1 assumes only that $\{\varepsilon_l\}_{l=1}^{\mathcal{N}_n}$ are
  independent random variables, yet the second (desymmetrization) inequality states
  $$\mathbb{E}\psi\Big(\max_i \Big|\frac{1}{n}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l \mathcal{S}_{n,l}(i)\Big|\Big) + \mathcal{R}_n \le \mathbb{E}\psi(\max_i |\bar{x}_{i,n}|) + 2\mathcal{R}_n.$$
  Without a uniform bound $|\varepsilon_l| \le 1$ almost surely, the block-multiplied partial sum
  $\mathcal{X}_n^*(i) = n^{-1/2}\sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)$ is not
  confined to $[-\sqrt{n}\,\mathcal{U}_n, \sqrt{n}\,\mathcal{U}_n]$, so the integral representation
  on $[0, \sqrt{n}\,\mathcal{U}_n]$ at lines 829–830 misses the tail beyond $\sqrt{n}\,\mathcal{U}_n$.
- **Counterexample (`erratum_prop21_unbounded_multiplier`)**: On the uniform finite probability
  space `Bool × (Fin 2 → Bool)` with $p = 1$, $\mathcal{N}_2 = 2$, $b_2 = 1$ ($n = 2$),
  $\mathcal{U}_2 = 1$, $\psi(x) = x^2$, zero-mean non-degenerate $x_{1,0}, x_{1,1} \in \{-1, +1\}$
  equal to $\pm 1$ determined by the first coordinate, and independent
  $\varepsilon_0, \varepsilon_1 \in \{-10, +10\}$ determined by the second coordinate, we have
  $\mathbb{E}|\bar{x}_{1,2}|^2 = 1$, $\mathbb{E}|\frac{1}{2}(\varepsilon_0 x_{1,0} + \varepsilon_1 x_{1,1})|^2 = 50$,
  and $\mathcal{R}_2 \le 2$ for every $\boldsymbol{X}_2$, yielding $1 + 2\mathcal{R}_2 \le 5 < 50 + \mathcal{R}_2$.
- **Resolution**: `symmetrization_bounded_lower` and `symmetrization_bounded` in
  `Papers/arxiv_2506_00547/BoundedSymmetrization.lean` include the hypothesis
  `∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1` (while `symmetrization_bounded_upper` requires no boundedness
  assumption on $\varepsilon_l$).

---

### 2. Tail Remainder and Blocking Constants in Proposition 2.2

- **Location**: `symm_convex_dep_v12.tex`, Section 2.2 (lines 409–459) and Proposition 2.2
  (lines 461–478).
- **Note**:
  1. In the second (desymmetrization) inequality of Proposition 2.2, the paper places the
     unmultiplied tail remainder $\mathcal{R}_{n,2}'$ on the upper side when bounding
     $\frac{1}{2}\mathbb{E}\psi(2\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l \mathcal{S}_{n,l}(i)|) + \mathcal{R}_{n,1}' + \mathcal{R}_{n,2}'$
     from above in terms of $\frac{1}{2}\mathbb{E}\psi(2\max_i |\bar{x}_{i,n}|)$. Reversing the
     truncation, Hölder, and Minkowski steps on the block-multiplied average yields the symmetrized
     tail remainder
     $$\tilde{\mathcal{R}}_{n,2}' := \frac{1}{2}\mathbb{P}\Big(\max_i \Big|\frac{1}{n}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l \mathcal{S}_{n,l}(i)\Big| \ge \mathcal{U}_n\Big)^{(r-1)/r} \max_{1 \le t \le n} \|\psi(2\max_i |\eta_t x_{i,t}|)\|_r.$$
  2. In the change of variables $v = \frac{1}{2}\psi^{-1}(u)$ at line 411 ($du = 2\psi'(2v)\,dv$),
     the factor $2$ cancels the outer $\frac{1}{2}$, so with
     $\mathcal{R}_{n,1}' := \frac{1}{2}(\rho_n + \rho_n^*) n^{-1/2} \int_0^{\sqrt{n}\mathcal{U}_n} \psi'(2v/\sqrt{n})\,dv$
     (line 430), the blocking contribution in the upper bound is $2\mathcal{R}_{n,1}'$ rather than
     $\mathcal{R}_{n,1}'$ (matching the normalization in Eq. (2.7) at line 494), and $4\mathcal{R}_{n,1}'$
     in the lower bound.
- **Counterexample (`erratum_prop22_desymmetrization_tail`)**: On the uniform space
  `Bool × (Fin 2 → Bool)` with $p = 1$, $\mathcal{N}_2 = 2$, $b_2 = 1$ ($n = 2$), $\mathcal{U}_2 = 1$,
  $r = 2$, $\psi(x) = x^2$, zero-mean non-degenerate $x_{1,0} = 2Z$, $x_{1,1} = -2Z$
  ($Z \in \{-1, +1\}$ with equal probabilities), iid Rademacher $\varepsilon_0, \varepsilon_1$,
  and any process $\boldsymbol{X}_2$ (e.g. $\boldsymbol{X}_2 = 0$), we have $\bar{x}_{1,2} = 0$
  identically, so $\mathcal{R}_{2,2}' = 0$ and $\mathcal{R}_{2,1}' \le 2$, whereas
  $\frac{1}{2}\mathbb{E}[(2|\frac{1}{2}(\varepsilon_0 x_{1,0} + \varepsilon_1 x_{1,1})|)^2] = 4$,
  giving $0 + 2(\mathcal{R}_{2,1}' + \mathcal{R}_{2,2}') \le 2 + \mathcal{R}_{2,1}' < 4 + \mathcal{R}_{2,1}' + \mathcal{R}_{2,2}'$.
- **Resolution**: `symmetrization_unbounded_upper`, `symmetrization_unbounded_lower`, and
  `symmetrization_unbounded` (`Papers/arxiv_2506_00547/UnboundedSymmetrization.lean`) as well as
  `symmetrization_unbounded_centered` (`Papers/arxiv_2506_00547/CorollaryAndExamples.lean`) use
  $2\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}'$ in the upper bound and
  $4\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}' + \tilde{\mathcal{R}}_{n,2}'$ in the lower bound.

---

### 3. Conditional Hoeffding $q$-th Moment Constant and $2^{q-1}$ Scaling (Section 3)

- **Location**: `symm_convex_dep_v12.tex`, Section 3 (lines 643–651), Theorem 3.1
  (lines 673–678), and Corollary 3.2 (lines 707–711).
- **Note**:
  1. Integrating the conditional Hoeffding tail bound
     $\mathbb{P}_{\mathfrak{X}^{(n)}}(\max_i |n^{-1}\sum_l \varepsilon_l \mathcal{S}_{n,l}(i)| \ge r) \le 2p \exp(-n r^2 / (2 c^2 \max_i n^{-1}\sum_l \mathcal{S}_{n,l}(i)^2))$
     via $\mathbb{E}[Z^q] = \int_0^\infty q r^{q-1}\mathbb{P}(Z \ge r)\,dr$ produces a $q$-dependent
     factor $C_{\mathrm{Hoeff}}(q)$ from the tail integral above the threshold
     $r_0 = c\sqrt{2\ln(2p)/n}\,(\max_i n^{-1}\sum_l \mathcal{S}_{n,l}(i)^2)^{1/2}$, which is omitted
     in the leading factor $2^{q/2} c^q (\ln(2p)/n)^{q/2}$ at line 648.
  2. Combining Proposition 2.2 with the conditional Hoeffding bound for $\psi(x) = x^q$ gives
     $\frac{1}{2}\mathbb{E}[(2\max_i |\cdots|)^q] = 2^{q-1}\mathbb{E}[\max_i |\cdots|^q]$ on the
     leading term and unhalved $2\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}'$ (rather than
     $1\cdot\mathbb{E}[\max_i |\cdots|^q]$ and $\frac{1}{2}\{\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}'\}$
     at lines 673–677 and 707–711).
- **Counterexample (`erratum_hoeffding_qth_moment_const`)**: On the uniform space
  `Bool × (Fin 2 → Bool)` with $p = 1$, $\mathcal{N}_2 = 2$, $b_2 = 1$ ($n = 2$), $q = 4$,
  zero-mean non-degenerate $x_{1,0} = x_{1,1} \in \{-1, +1\}$ independent of iid Rademacher
  $\varepsilon_0, \varepsilon_1 \in \{-1, +1\}$ (so $\mathbb{E}\varepsilon_l = 0$,
  $\mathbb{E}\varepsilon_l^2 = 1$, and $|\varepsilon_l| \le 1 < c$ for $c = 1001/1000$), we have
  $\mathcal{S}_{2,0}^2(1) = \mathcal{S}_{2,1}^2(1) = 1$, so the claimed Hoeffding bound evaluates
  to $2^2 c^4 (\ln 2 / 2)^2 \cdot 1 = (\ln 2)^2 c^4 < 0.492$, whereas the exact fourth moment is
  $\mathbb{E}|n^{-1}(\varepsilon_0 \mathcal{S}_{2,0}(1) + \varepsilon_1 \mathcal{S}_{2,1}(1))|^4 = 1/2$.
- **Resolution**: `cond_hoeffding_max_moment` includes `hoeffdingMaxMomentConst q`, and
  `maximal_moment_bound_general`, `maximal_moment_bound_case_a`,
  `maximal_moment_bound_case_b_of_const`, `maximal_moment_bound_case_b` (`MaximalMoment.lean`) and
  `cor_maximal_moment_case_a`, `cor_maximal_moment_case_b` (`CorollaryAndExamples.lean`) carry
  $2^{q-1} \mathrm{condHoeffdingBound}$ together with the exact $2^{q-1}(\rho_n+\rho_n^*)\mathcal{U}_n^q$
  and $\mathcal{R}_{n,2}'$ remainder terms.

---

### 4. Spurious $n^{-q/2}$ Factor in Remainder Formulas for $\psi(x) = x^q$

- **Location**: `symm_convex_dep_v12.tex`, Remark 2.2 (lines 357–359), Theorem 3.1
  (line 679), and Corollary 3.2 (line 702).
- **Note**: For $\psi(x) = x^q$ ($q \ge 1$), $\psi'(v/\sqrt{n}) = q n^{-(q-1)/2} v^{q-1}$, so
  $$n^{-1/2} \int_0^{\sqrt{n}\,\mathcal{U}_n} \psi'(v/\sqrt{n})\,dv = n^{-1/2} \cdot q n^{-(q-1)/2} \cdot \frac{(\sqrt{n}\,\mathcal{U}_n)^q}{q} = \mathcal{U}_n^q,$$
  with no remaining $n^{-q/2}$ factor. Remark 2.2 writes $\mathcal{R}_n = \mathcal{U}_n^q n^{-q/2}\{\rho_n + \rho_n^*\}$
  and Theorem 3.1 writes $\mathcal{R}_{n,1}' = 2^q \mathcal{U}_n^q n^{-q/2}\{\rho_n + \rho_n^*\}$,
  whereas the exact FTC evaluations are $\mathcal{R}_n = (\rho_n + \rho_n^*)\mathcal{U}_n^q$ and
  $\mathcal{R}_{n,1}' = 2^{q-2}(\rho_n + \rho_n^*)\mathcal{U}_n^q$ (so
  $2\mathcal{R}_{n,1}' = 2^{q-1}(\rho_n + \rho_n^*)\mathcal{U}_n^q$, consistent with Eq. (2.7) and
  Example 1 at lines 520 and 605).
- **Counterexample (`erratum_remainder_scaling_factor`)**: Exact FTC evaluations
  `boundedRemainder_rpow_eq` and `truncationBlockingRemainder_rpow_eq` prove
  $\mathcal{R}_n = (\rho_n + \rho_n^*)\mathcal{U}_n^q > \mathcal{U}_n^q n^{-q/2}(\rho_n + \rho_n^*)$
  for every $q \ge 1$, $n \ge 2$, $\mathcal{U}_n > 0$, and $\rho_n + \rho_n^* > 0$.
- **Resolution**: `boundedRemainder_rpow_eq` (`BoundedSymmetrization.lean`),
  `subexp_combined_remainder_le` (`UnboundedSymmetrization.lean`), and `maximal_moment_bound_*`
  (`MaximalMoment.lean`) use the exact FTC remainder evaluations without the spurious $n^{-q/2}$
  factor.

---

### 5. Blocking Scaling, Case (a) Dimension Exponent, and Lower Truncation Growth in Corollary 3.2

- **Location**: `symm_convex_dep_v12.tex`, Corollary 3.2 (Eq. (3.1), lines 701–720) and
  Remark 3.1 (line 729).
- **Note**:
  1. Without the spurious $n^{-q/2}$ factor in $\mathcal{R}_{n,1}'$, assuming
     $\mathcal{U}_n = o(n^{1/2})$ yields a blocking remainder
     $2^{q-1}(\rho_n + \rho_n^*)\mathcal{U}_n^q = o((\rho_n + \rho_n^*) n^{q/2})$ rather than
     $o(\rho_n + \rho_n^*)$, because $\mathcal{U}_n^q$ can diverge.
  2. In Case (a), since $\mathcal{R}_{n,2}'$ carries the power $(\ln p_n)^{(r-1)/r}$, obtaining a
     tail remainder of order $o(1/g_n)$ requires $\ln(p_n) = o(g_n^{-r/(r-1)} \mathcal{M}_n^{-qr/(r-1)} \ln[n / \max_i \mathbb{E}|\bar{x}_{i,n}|^q])$
     (with exponent $g_n^{-r/(r-1)}$ rather than $g_n^{-1}$ at line 714).
  3. Because $\mathcal{U}_n$ appears in the denominator of $\mathcal{R}_{n,2}'$, the upper-growth
     hypothesis $\mathcal{U}_n = o(n^{1/2})$ together with $\mathcal{U}_n \to \infty$ does not by
     itself prevent $\mathcal{R}_{n,2}'$ from violating $o(1/g_n)$ in either Case (a) or Case (b); a
     matching lower truncation growth assumption (such as $(n/\max_i\mathbb{E}|\bar{x}_{i,n}|^q)^\delta \le \mathcal{U}_n^q/\max_i\mathbb{E}|\bar{x}_{i,n}|^q$
     in Case (a) and $n^{\phi/2} \le \mathcal{U}_n^\phi \ln(\ln p_n)$ in Case (b)) is needed alongside
     $\mathcal{U}_n = o(n^{1/2})$.
- **Counterexamples (`erratum_cor32_rates`, `erratum_cor32_truncation_lower_growth`)**:
  - `erratum_cor32_rates`: for every $q \ge 1$, $\mathcal{U}_n = n^{1/4}$ satisfies
    $\mathcal{U}_n = o(n^{1/2})$ while $2^{q-1}\mathcal{U}_n^q \ne o(1)$; and for $g_n = n$, $r = 2$,
    $(g_n^{-1})^{(r-1)/r} = n^{-1/2} \ne o(n^{-1})$.
  - `erratum_cor32_truncation_lower_growth`: $\mathcal{U}_n = \ln(n + 2)$ satisfies both
    $\mathcal{U}_n \to \infty$ and $\mathcal{U}_n = o(n^{1/2})$, yet at $r = 2$, $q = 2$ it fails the
    $o(1/g_n)$ Case (a) tail bound for $p_n = 3$, $g_n = \mathcal{U}_n^{1/4} \to \infty$, and fails
    the $o(1/g_n)$ Case (b) tail bound ($\phi = 1/2$) for $p_n = 16$,
    $g_n = n^{3/8}/\mathcal{U}_n \to \infty$.
- **Resolution**: `cor_maximal_moment_rem_case_a`, `cor_maximal_moment_rem_case_b`
  (`MaximalMoment.lean`) and `cor_maximal_moment_case_a`, `cor_maximal_moment_case_b`
  (`CorollaryAndExamples.lean`) prove the $o((\rho_n + \rho_n^*) n^{q/2})$ blocking rate and the
  $o(1/g_n)$ tail bounds under the corrected $g_n^{-r/(r-1)}$ exponent and explicit lower
  truncation growth conditions.

---

### 6. Convexity Range of $\exp(a x^b) - 1$ (Section 2)

- **Location**: `symm_convex_dep_v12.tex`, Section 2 (lines 253–254).
- **Note**: Section 2 states that $\exp(a x^b) - 1$ belongs to the non-decreasing convex loss
  class $\Psi$ on $[0, \infty)$ for all $a, b > 0$. For $0 < b < 1$, however, $x \mapsto \exp(a x^b) - 1$
  has negative second derivative near $x = 0$ and is not convex on $[0, \infty)$.
- **Counterexample (`erratum_exp_rpow_nonconvex`)**: Taking $a = 1$ and $b = 1/2$,
  $\psi(0.01) = \exp(0.1) - 1 > 0.1 > 0.02 > 0.01(\exp(1) - 1) = 0.99\,\psi(0) + 0.01\,\psi(1)$,
  violating convexity on $[0, \infty)$.
- **Resolution**: `isConvexLoss_exp_rpow_sub_one` (`Papers/arxiv_2506_00547/Defs.lean`) includes the
  condition `1 ≤ b` alongside `0 < a`.

## Source & Attribution

- **Title**: *Symmetrization for high dimensional dependent random variables*
- **Author(s)**: Jonathan B. Hill
- **Copyright**: Copyright © 2025 Jonathan B. Hill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00547v1 (`arXiv:2506.00547v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every definition, convex loss construction, two-sided bounded and
  unbounded symmetrization inequality, high-dimensional log-exp concentration lemma, sub-exponential
  optimal truncation example, conditional Hoeffding $q$-th moment inequality, and maximal moment
  theorem/corollary/remark in `symm_convex_dep_v12.tex` (Sections 1–3 and Appendix A). Examples
  cited only from a separate supplemental appendix are outside the compiled document.
- **Formalization notes**: Six statement discrepancies discovered during formalization are documented with
  compiling finite-space and asymptotic counterexamples in
  [Formalization Notes](#formalization-notes) and
  [`Papers/arxiv_2506_00547/Errata.lean`](Papers/arxiv_2506_00547/Errata.lean), and repaired in the corresponding theorems.

## Module Structure

| Module | Contents | Source Sections / Labels |
|:--- |:--- |:--- |
| `Papers.arxiv_2506_00547.Defs` | Sample means, block-wise multipliers, $\ell_\infty$ maxima, Kolmogorov distances, $\Psi$, Edmundson–Madansky bound, remainder functionals | Sections 1–2, Eqs. (2.1)–(2.3), Eq. (2.6) |
| `Papers.arxiv_2506_00547.BoundedSymmetrization` | Layer-cake / FTC expectation bounds, bounded symmetrization (Prop 2.1), polynomial remainder and direct Kolmogorov distance (Remarks 2.2–2.3) | Section 2.1, Proposition 2.1, Appendix A.1 (Eqs. (A.1)–(A.2)) |
| `Papers.arxiv_2506_00547.Concentration` | Log-exp tail inequality Eq. (A.3) and Lemma 2.3 Claims (a), (b), and (c) | Lemma 2.3, Appendix A (Eq. (A.3)) |
| `Papers.arxiv_2506_00547.UnboundedSymmetrization` | Truncation split Eq. (2.4), Hölder/Minkowski tail bounds, unbounded symmetrization (Prop 2.2), moment equivalences (Remark 2.4), sub-exponential optimal truncation (Remark 2.5) | Section 2.2, Proposition 2.2, Remark 2.4, Eq. (2.7) |
| `Papers.arxiv_2506_00547.MaximalMoment` | Conditional Hoeffding $q$-th moment inequality, Theorem 3.1 (general, Case (a), Case (b)), Corollary 3.2 tail rates, Remarks 3.1–3.2 | Section 3, Theorem 3.1, Corollary 3.2 |
| `Papers.arxiv_2506_00547.CorollaryAndExamples` | Centered unbounded symmetrization Eq. (1.1), non-binding dimension lemma, Example 1 optimal remainder vanishing, full asymptotic Corollary 3.2(a)–(b) | Eq. (1.1), Eq. (2.7), Example 1, Corollary 3.2 (Eq. (3.1)) |
| `Papers.arxiv_2506_00547.Errata` | Six formal counterexamples witnessing the source discrepancies documented in `## Formalization Notes` | — |
| `Papers.arxiv_2506_00547` | Umbrella module exporting all seven submodules | — |
