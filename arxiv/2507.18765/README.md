# Formalization of `arXiv:2507.18765v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the analytical results from:

> Christopher J. Greyson-Gaito, Sabrina H. Streipert, Gail S. K. Wolkowicz,
> *Adding a fecundity-survival trade-off to a discrete population model with maturation delay*,
> `arXiv:2507.18765v2` (`DOI: 10.1016/j.mbs.2026.109767`).

## Formalization Notes

All items below concern compiled statements and proofs in `arXiv:2507.18765v2`
(`TradeOff_arXiv_Version2.tex`, preceding `\end{document}`),
for Greyson-Gaito, Streipert, and Wolkowicz, *Adding a fecundity-survival trade-off to a discrete
population model with maturation delay*. Each discrepancy is accompanied by a verified Lean
counterexample satisfying the paper's standing assumptions and a sharp amended theorem under
`namespace Papers.arxiv_2507_18765`.

### 1. Boundedness Criterion (`Prop:bound`, Section 2, lines 193–220)

- **Compiled statement**: Proposition 2.3 defines
  $\overline{m} := \max_{0 \le i \le \tau} m(\tau, N_{-i})$ solely over the initial history
  $N_{-\tau}, \dots, N_0$, and concludes that all solutions with nonnegative initial conditions are
  bounded whenever either ($p(0) + \overline{m} \le 1$ and `(H)`) or ($p(0) + \overline{m} > 1$,
  $\overline{m} < 1$, and $\limsup_{x \to \infty} x p(x)$ is finite).
- **Note**: Bounding $m(\tau, x)$ only on the initial history does not prevent
  $m(\tau, N_{t-\tau})$ from exceeding $1$ along later iterates; additionally, the proof on
  lines 212–218 implicitly invokes an upper bound $0 \le \overline{N}^0 \le M / (1 - \overline{m})$
  omitted from the statement.
- **Lean counterexample**: [`propBound_counterexample`](Papers/arxiv_2507_18765/GeneralModel.lean) constructs
  $p(z) = 1 / (1 + z)$, $g(\tau, x) = 4(\tau + 1)$,
  $\widetilde{p}(\tau, x) = (1/16 + 16x^2) / (1 + 16x^2)$, and positive initial data
  `init = fun _ ↦ 1 / 20` with $\tau = 1$. All standing assumptions (`IsMatureSurvival p`,
  $g > 0$ increasing in $\tau$, $0 < \widetilde{p} \le 1$, $C^1$ regularity,
  $\lim_{x\to\infty} x p(x) = 1$), $\overline{m} = 41/52 < 1$, and $p(0) + \overline{m} > 1$ hold,
  yet the orbit grows geometrically and is unbounded.
- **Formalization**: [`delayOrbitOf_bddAbove_of_uniform_bound`](Papers/arxiv_2507_18765/GeneralModel.lean) and
  [`delayOrbitOf_bddAbove_of_uniform_bound_continuousOn`](Papers/arxiv_2507_18765/GeneralModel.lean) prove uniform
  boundedness by assuming $m(\tau, x) \le \overline{m} < 1$ and $x p(x) \le M$ for all $x \ge 0$,
  yielding the global bound $\max\{\overline{N}^0, M / (1 - \overline{m})\}$.

### 2. Critical Delay Extinction Under Hypothesis `(H)` (`lem:1`, Section 3, lines 397–404)

- **Compiled statement**: Lemma 3.3 assumes hypothesis `(H)` (`IsMatureSurvival p`:
  $p \in C^1([0, \infty), [0, 1])$, strictly decreasing for $z > 0$, $\lim_{z\to\infty} p(z) = 0$)
  and concludes that there exists $\tau_c \ge 0$ such that $N^*_0 = 0$ is globally asymptotically
  stable for all $\tau \ge \tau_c$.
- **Note**: Hypothesis `(H)` permits the boundary value $p(0) = 1$ (for instance
  $p(z) = 1 / (1 + z)$). Whenever $p(0) = 1$ and $0 < m(\tau) < 1$, the persistence inequality
  $p(0) < 1 - m(\tau)$ fails for every $\tau \in \mathbb{N}$, leaving a positive equilibrium
  $N^*_+(\tau) > 0$ for all delays. (In Sections 3.1 and 3.2, the concrete Beverton–Holt and Ricker
  survival laws automatically satisfy $p(0) < 1$.)
- **Lean counterexample**: [`lem1_counterexample`](Papers/arxiv_2507_18765/GeneralModel.lean) exhibits $p(z) = 1 / (1 + z)$
  with $(a, b, K, \overline{p}) = (1, 1/2, 1, 1/2)$, where `IsMatureSurvival p` and
  $0 < m(\tau) < 1$ hold for every $\tau \in \mathbb{N}$ while $N^*_+(\tau) = m(\tau)/(1 - m(\tau))$
  persists, so $0$ is not globally asymptotically stable on `nonnegOrthant τ` for any $\tau$.
- **Formalization**: [`constDelay_zero_gas_eventually_of_p_zero_lt_one`](Papers/arxiv_2507_18765/GeneralModel.lean)
  establishes eventual global asymptotic stability of $0$ for all $\tau \ge \tau_c$ under `(H)`
  together with $p(0) < 1$.

### 3. BH-Constant Persistence Interval (`Nstarex`, Section 3.1, lines 437–446; Appendix B, lines 905–929)

- **Compiled statement**: When the global peak of $m(\tau)$ exceeds $\alpha / (1 + \alpha)$, Theorem
  3.5 states that there exist $\tau_1 < \tau_2$ such that
  $N^*_+(\tau) > 0 \iff \tau \in (\tau_1, \tau_2)$, adding that: (i) if $m(0) < \alpha/(1+\alpha)$,
  then $\tau_1 > 0$ and $(\tau_1, \tau_2) \subset \mathbb{R}^+$; and (ii) if $m(0) \ge 0$, then
  $\tau_1 \le 0$ and $N^*_+(\tau) > 0$ for $\tau \in (0, \tau_2)$.
- **Discrepancies**:
  1. When $\widehat{\tau} \le 0$, $m(\tau)$ is already strictly decreasing on $[0, \infty)$; thus
     even if the unconstrained peak over $\tau \in \mathbb{R}$ exceeds $\alpha / (1 + \alpha)$ and
     $m(0) < \alpha / (1 + \alpha)$, both roots satisfy $\tau_1 < \tau_2 \le 0$ and
     $N^*_+(\tau) \le 0$ for every $\tau \ge 0$.
  2. The condition $m(0) \ge 0$ in the final sentence is a typographical slip for
     $m(0) \ge \alpha / (1 + \alpha)$: whenever $0 \le m(0) < \alpha / (1 + \alpha)$ and
     $\widehat{\tau} > 0$, one has $\tau_1 > 0$, so $N^*_+(\tau) \le 0$ on $(0, \tau_1]$.
  3. Positivity $N^*_+(\tau) = \frac{(1+\alpha)m(\tau) - \alpha}{\beta(1 - m(\tau))} > 0$ also
     requires the standing hypothesis $m(\tau) < 1$ from assumption `(A)`.
- **Lean counterexamples**:
  - [`bhNstarex_counterexample`](Papers/arxiv_2507_18765/BHConstant.lean) at
    $(a, b, K, \overline{p}, \alpha, \beta) = (3, 3, 1, e^{-1}, 13/5, 1)$ satisfies all standing
    hypotheses, $0 < m(\tau) < 1$ for $\tau \ge 0$, peak $> \alpha/(1+\alpha)$, and
    $m(0) < \alpha/(1+\alpha)$, yet $\widehat{\tau} < 0$ and $N^*_+(\tau) \le 0$ for all $\tau \ge 0$.
  - [`bhNstarex_counterexample_m0_nonneg`](Papers/arxiv_2507_18765/BHConstant.lean) at
    $(a, b, K, \overline{p}, \alpha, \beta) = (1, 1, 1, e^{-1/4}, 1, 1)$ satisfies
    $0 \le m(0) < \alpha/(1+\alpha)$ and $\widehat{\tau} > 0$, giving a counterexample to positivity on $(0, \tau_2)$.
  - [`bhNstarex_counterexample_m_ge_one`](Papers/arxiv_2507_18765/BHConstant.lean) at
    $(a, b, K, \overline{p}, \alpha, \beta, \tau) = (4, 1, 1, 1/2, 1, 1, 0)$ shows
    $N^*_+(0) < 0$ when $m(0) > 1$.
- **Adjusted formulations**: [`bhNstarex_nonpersist_of_peak_le`](Papers/arxiv_2507_18765/BHConstant.lean),
  [`bhNstarex_exists_real_interval`](Papers/arxiv_2507_18765/BHConstant.lean), [`bhNstarex_interval_unique`](Papers/arxiv_2507_18765/BHConstant.lean),
  and [`bhNstarex_sign_cases`](Papers/arxiv_2507_18765/BHConstant.lean) give the exact real persistence interval
  $(\tau_1, \tau_2)$ around $\widehat{\tau}$ (under $m(\tau) < 1$) and its complete sign
  classification relative to $0$ and $\widehat{\tau}$.

### 4. Sign of Optimal Delay $\widehat{\tau}$ (`ThmexNstar`, Section 3.1, lines 452–460)

- **Compiled statement**: Theorem 3.6 defines
  $\widehat{\tau} := \frac{1}{K} \ln\left(\frac{b P + b K}{a e^K P}\right) > 0$ (and line 460
  writes $\widehat{\tau} \in \mathbb{R}_+$) under assumption `(A)` and existence of $N^*_+(\tau)$.
- **Note**: $\widehat{\tau} \le 0$ whenever $b(P + K) \le a e^K P$ (equivalently
  $\overline{p} \le \overline{p}_c(0)$), even when all standing assumptions, assumption `(A)`,
  and $N^*_+(\tau) > 0$ hold.
- **Lean counterexample**: [`bhThmexNstar_counterexample_tauHat_neg`](Papers/arxiv_2507_18765/BHConstant.lean) gives
  $(a, b, K, \overline{p}, \alpha, \beta, \tau) = (1, 1, 1, e^{-1}, 1/10, 1, 0)$, where all
  standing assumptions, `0 < mConst < 1`, and `0 < bhConstEquil` hold while $\widehat{\tau} < 0$.
- **Formalization**: [`bhConstEquilReal_strictMonoOn`](Papers/arxiv_2507_18765/BHConstant.lean) and
  [`bhConstEquilReal_strictAntiOn`](Papers/arxiv_2507_18765/BHConstant.lean) establish monotonicity of $N^*_+(\tau)$ for
  $\tau \le \widehat{\tau}$ and antitonicity for $\tau \ge \widehat{\tau}$ (within $\{m < 1\}$)
  without assuming $\widehat{\tau} > 0$.

### 5. Supercritical Instability Threshold in Ricker-Constant (`thm:GASNstar`, Section 3.2, lines 587–589; Appendix H, lines 1073–1099)

- **Compiled statement**: Theorem 3.15 asserts for fixed $\tau \in \mathbb{N}$
  that if $1 - e^{-\alpha} < m(\tau) < 1 - e^{-\alpha-2}$, then $N^*_+ > 0$ is locally
  asymptotically stable, and *"if $m(\tau) > 1 - e^{-\alpha-2}$, then $N^*_+$ is unstable."*
- **Note**: Appendix H shows that Clark's $\ell^1$ sufficient condition
  (22) is violated when $m(\tau) > 1 - e^{-\alpha-2}$ ($\beta N^*_+ > 2$). Because
  Clark's inequality is sufficient rather than necessary, its failure implies instability for odd
  $\tau$ (via an eigenvalue crossing $-1$), but does not imply instability for even $\tau$: at
  $\tau = 0$, $N^*_+$ remains locally asymptotically stable on the entire window
  $(1 - e^{-\alpha}, 1)$, and at even $\tau \ge 2$, stability persists strictly past
  $1 - e^{-\alpha-2}$ up to the first Neimark–Sacker threshold.
- **Lean counterexamples**:
  - [`rickerGasNstar_counterexample_tau_zero`](Papers/arxiv_2507_18765/RickerConstant.lean) at
    $(a, b, K, \overline{p}, \alpha, \beta, \tau) = (1, 1/100, 1, 99/100, 1, 1, 0)$ (and
    generally [`periodNS_counterexample_tau_zero`](Papers/arxiv_2507_18765/RickerBifurcations.lean)) shows $N^*_+(0)$ is
    locally asymptotically stable despite $1 - e^{-\alpha-2} < m(0) < 1$ and $\beta N^*_+(0) > 2$.
  - [`rickerGasNstar_counterexample_tau_two`](Papers/arxiv_2507_18765/RickerConstant.lean) at
    $(\alpha, \beta, K, b, \overline{p}, \tau) = (1, 1, 1, 1/100, 99/100, 2)$ and
    $a = (24/25) / \overline{p}^3 + b e^{-3}$ ($m(2) = 24/25 > 1 - e^{-3}$, $\beta N^*_+(2) > 2$)
    proves Schur stability of the $3 \times 3$ companion matrix and local asymptotic stability of
    $N^*_+(2)$.
- **Adjusted formulations**: [`rickerConst_posEquil_las_of_lt`](Papers/arxiv_2507_18765/RickerConstant.lean) (LAS on
  $(1 - e^{-\alpha}, 1 - e^{-\alpha-2})$ for all $\tau$),
  [`rickerConst_clark_sum_ge_one_of_ge`](Papers/arxiv_2507_18765/RickerConstant.lean) (exact Clark $\ell^1$ violation),
  [`rickerConst_posEquil_unstable_of_odd_gt`](Papers/arxiv_2507_18765/RickerConstant.lean) (instability for odd $\tau$), and
  [`rickerConst_tau_two_threshold`](Papers/arxiv_2507_18765/RickerConstant.lean) (sharp $\tau = 2$ stability exchange at the
  Neimark–Sacker value $a^*$).

### 6. Derivative Sign and $\tau_r$-Threshold Theorem (Section 3.2, lines 607–620)

- **Compiled statement**: Lines 608–611 display $m'(\tau) > 0$ for $\tau > \tau_r$ (alongside
  $m'(\tau) = 0$ at $\tau = \tau_r$ and $m'(\tau) < 0$ for $\tau > \tau_r$). The unlabelled theorem on
  lines 616–620 assumes $\tau_r > 0$, $\beta N^*_+ < 2$, and $m(0) \le 1 - e^{-\alpha} < m(\tau_r)$,
  and asserts that $N^*_0 = 0$ is globally asymptotically stable for
  $\tau \in [0, \tau_r) \cup (\tau_c, \infty)$ while $N^*_+$ exists and is locally asymptotically
  stable for $\tau \in (\tau_r, \tau_c)$.
- **Note**: The first case of the derivative display is a typographical slip for
  $\tau < \tau_r$. Because $m(\tau)$ increases on $[0, \tau_r]$ to its global maximum $m(\tau_r)$
  and decreases on $[\tau_r, \infty)$, the level $1 - e^{-\alpha}$ is crossed at a threshold
  $\tau_1 < \tau_r$ (with $0 < \tau_1$ when $m(0) < 1 - e^{-\alpha}$) and again at $\tau_2 > \tau_r$.
  Consequently, $N^*_+$ already exists and $N^*_0 = 0$ is already unstable on $(\tau_1, \tau_r]
  \subset [0, \tau_r)$.
- **Lean counterexample**: [`rickerTauThreshold_counterexample`](Papers/arxiv_2507_18765/RickerConstant.lean) constructs
  $(a, b, K, \overline{p}, \alpha, \beta) = (1, 2, 1, e^{-1/10}, 1/2, 1)$ satisfying all standing
  hypotheses, $\tau_r > 1 > 0$, $m(0) < 1 - e^{-\alpha} < m(\tau_r)$, and
  $\beta N^*_+ < 2$ throughout ($m(s) < 1 - e^{-\alpha-2}$ for all $s \ge 0$), where at the integer
  delay $\tau = 1 \in [0, \tau_r)$ a positive equilibrium already exists and $N^*_0 = 0$ is neither
  Lyapunov stable nor globally asymptotically stable.
- **Adjusted formulations**: [`deriv_mConstReal_sign`](Papers/arxiv_2507_18765/RickerConstant.lean),
  [`mConstReal_strictMonoOn_rickerTauR`](Papers/arxiv_2507_18765/RickerConstant.lean),
  [`mConstReal_strictAntiOn_rickerTauR`](Papers/arxiv_2507_18765/RickerConstant.lean),
  [`rickerTauThreshold_subcritical_gas`](Papers/arxiv_2507_18765/RickerConstant.lean), and
  [`rickerTauThreshold_repaired`](Papers/arxiv_2507_18765/RickerConstant.lean) prove the corrected derivative signs and the
  sharp two-threshold persistence interval $(\tau_1, \tau_2)$ straddling $\tau_r$.

### 7. Existence and Uniqueness of Even-Delay Neimark–Sacker Bifurcation (`thm:PeriodNS`, Section 3.2, lines 661–664; Appendix K, lines 1217–1274)

- **Compiled statement**: Theorem 3.19 states that for every even $\tau$, there
  exists a **unique** $a^* > 0$ such that the Ricker-Constant system undergoes a Neimark–Sacker
  bifurcation at $a = a^*$ for $N^* > 0$.
- **Discrepancies**:
  1. **Zero delay ($\tau = 0$, even)**: The $1 \times 1$ Jacobian at $N^*_+ > 0$ has unique
     eigenvalue $A + m \in (1 - e^{-1}, 1) \subset (0, 1)$ across the entire feasible range
     $1 - e^{-\alpha} < m(0) < 1$; thus $N^*_+$ is always locally asymptotically stable and the
     characteristic polynomial has no unit-circle or non-real roots.
  2. **Higher even delays (e.g., $\tau = 6$)**: For any $b, \overline{p}, \alpha > 0$ and
     $K \in \mathbb{R}$, at $\tau = 6$ there exist at least two distinct values $a_2 \ne a_3$ inside
     the positive-equilibrium window $1 - e^{-\alpha} < m(6) < 1$ whose characteristic polynomials
     have non-real unit-circle roots on distinct angular branches ($\theta_2 \in (4\pi/7, 7\pi/12)$
     and $\theta_3 \in (6\pi/7, 11\pi/12)$).
- **Lean counterexamples**: [`periodNS_counterexample_tau_zero`](Papers/arxiv_2507_18765/RickerBifurcations.lean) (for
  $\tau = 0$), [`periodNS_nonunique_tau_six`](Papers/arxiv_2507_18765/RickerBifurcations.lean) (parametric non-uniqueness at
  $\tau = 6$), and [`periodNS_counterexample_tau_six`](Papers/arxiv_2507_18765/RickerBifurcations.lean) (concrete witness at
  $(b, K, \overline{p}, \alpha) = (1, 1, 1/2, 1/2)$).
- **Adjusted formulations**: [`periodNS_exists_even_ge_two`](Papers/arxiv_2507_18765/RickerBifurcations.lean) proves existence of a
  unit-circle conjugate root crossing for every even $\tau \ge 2$, and
  [`periodNS_unique_tau_two`](Papers/arxiv_2507_18765/RickerBifurcations.lean) proves full existence, uniqueness,
  subcritical Schur stability, and supercritical instability at $\tau = 2$.

## Source & Attribution

- **Title**: *Adding a fecundity-survival trade-off to a discrete population model with maturation delay*
- **Author(s)**: Christopher J. Greyson-Gaito, Sabrina H. Streipert, Gail S. K. Wolkowicz
- **Copyright**: Copyright © 2025 Christopher J. Greyson-Gaito, Sabrina H. Streipert, Gail S. K. Wolkowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18765 (`arXiv:2507.18765v2`); DOI: https://doi.org/10.1016/j.mbs.2026.109767; arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Analytical coverage**: Every analytical definition, proposition, lemma, theorem, corollary, remark formula, and appendix proof across Sections 2, 3, 3.1, 3.2, 4.1, 4.2, and Appendices A–M of `arXiv:2507.18765v2` (`TradeOff_arXiv_Version2.tex`) is formalized faithfully under `Papers.arxiv_2507_18765`.
- **Statement discrepancies & repairs**: Seven places where compiled source statements omit boundary hypotheses or misstate stability/uniqueness regimes are accompanied by explicit Lean counterexamples on canonical model instances and sharp amended theorems in `## Formalization Notes`.
- **Explicit scope boundaries (open conjectures & numerical experiments)**:
  1. *Ricker-Constant positive-equilibrium GAS conjecture (Section 3.2, Appendix I)* and *BH-BH equilibrium unimodality observation (Section 4.1)*: Both are explicitly open in the preprint (supported by numerical plots); local asymptotic stability of the Ricker-Constant positive equilibrium is proved (`rickerConst_posEquil_las_of_lt`), and neither open conjecture is asserted.
  2. *Numerical bifurcation and orbit continuation diagrams (Figures 1–10, Appendix N)*: XPPAUT continuation plots and long-time numerical simulations in the preprint are illustrative computational experiments and are not formalized as numerical simulations.
  3. *Bifurcation scope (`thm:PeriodD`, `thm:PeriodNS`, Appendices J–K)*: The formalization proves the exact linearized spectral bifurcation criteria from Appendices J–K—real eigenvalue `-1` crossing with nonzero derivative and supercritical instability for odd $\tau$ (`periodD_odd_exists_unique`, `periodD_odd_hasDerivAt_eval_neg_one`, `periodD_odd_supercritical_not_lyapunovStable`), absence of `-1` eigenvalues for even $\tau$ (`periodD_even_not_eigenvalue_neg_one`), conjugate unit-circle crossings for even $\tau \ge 2$ (`periodNS_exists_even_ge_two`), counterexamples at $\tau = 0$ and $\tau = 6$, and full subcritical Schur stability / supercritical instability exchange at $\tau = 2$ (`periodNS_unique_tau_two`)—without deriving nonlinear center-manifold normal-form nondegeneracy coefficients for $\tau \ge 4$.

## Module & Section Map

Umbrella entrypoint: [`Papers/arxiv-2507.18765.lean`](Papers/arxiv_2507_18765/)

| Source Section / Appendix | Module | Formalized Content |
|:--- |:--- |:--- |
| Sec. 2–4 ((3)–(27)) | [`ModelDefs.lean`](Papers/arxiv_2507_18765/ModelDefs.lean) | Orthant state spaces (`nonnegOrthant`, `nontrivialNonneg`, `posOrthant`), von Bertalanffy `growthRate`, hypothesis `(H)` (`IsMatureSurvival`), survival laws (`bevHoltSurv`, `rickerSurv`, `constImmatureSurv`, `bhImmSurv`, `rickerCohortStep`), delay maps & orbits (`delayStep`, `delayOrbitOf`, `bhConstStep`, `rickerConstStep`, `bhBHStep`, `rickerRickerMap`), closed-form equilibria (`bhConstEquil`, `rickerConstEquil`, `bhBHEquil`) |
| Sec. 2–3 (`Proppos`, `Propbound`, `Prop:bound`, `thm:1`, `thm:2`, `lem:1`, `thm:NstarLAS1`, App. A) | [`GeneralModel.lean`](Papers/arxiv_2507_18765/GeneralModel.lean) | Nonnegativity/positivity of orbits, unboundedness for $\inf m(\tau, x) > 1$, `Prop:bound` counterexample & sharp uniform-bound repair, equilibrium dichotomy & zero GAS/instability for general `IsMatureSurvival`, `lem:1` counterexample (`p 0 = 1`) & adjusted formulation (`p 0 < 1`), near-threshold local stability of $N^*_+$ |
| Sec. 3.1 (`Nstarex`, `ThmexNstar`, Remark $\overline{p}_c$, `thm:N0GAS`, `thm:NstarLAS`, `thm:NstarGAS`, `thm:N0LAS`, App. B–G) | [`BHConstant.lean`](Papers/arxiv_2507_18765/BHConstant.lean) | Clark $\ell^1$ linearization, exact calculus of $m(\tau)$, $\widehat{\tau}$, $\overline{p}_c(\tau)$, and $N^*_+(\tau)$, disproofs & adjusted formulations of `Nstarex` and `ThmexNstar`, global stability of $0$ (`thm:N0GAS`) and $N^*_+$ (`thm:NstarLAS`, `thm:NstarGAS` via monotone delay convergence), transcritical exchange, eventual `0`-LAS/GAS, and joint non-vacuity witness |
| Sec. 3.2 (`thm:PeriodD`, `thm:PeriodNS`, App. J–K) | [`RickerBifurcations.lean`](Papers/arxiv_2507_18765/RickerBifurcations.lean) | Linearized companion matrix `rickerCharpoly`, unique odd-$\tau$ period-doubling threshold with nonzero derivative & supercritical instability, non-existence of period doubling for even $\tau$, `thm:PeriodNS` counterexamples at $\tau = 0$ (no unit-circle roots) and $\tau = 6$ (two distinct roots $a_2 < a_3$), sharp existence for even $\tau \ge 2$, and full uniqueness/stability-exchange proof at $\tau = 2$ |
| Sec. 3.2 (`cor:N0GASR`, unlabelled `τ_c` corollary, Remark intervals, `thm:GASNstar`, $\tau_r$-threshold theorem, App. H) | [`RickerConstant.lean`](Papers/arxiv_2507_18765/RickerConstant.lean) | Equilibrium trichotomy & critical extinction delay, equivalent $a$- and $\overline{p}^{\tau+1}$-window inequalities, Clark $\ell^1$ LAS for $1 - e^{-\alpha} < m(\tau) < 1 - e^{-\alpha-2}$, `thm:GASNstar` counterexamples at $\tau = 0$ and $\tau = 2$ with odd-delay instability & $\tau = 2$ sharp threshold, `rickerTauR` derivative calculus, and counterexample/two-threshold repair of the $\tau_r$-threshold theorem |
| Sec. 4.1–4.2 (`lem:BHBHinequlity`, `T2N0`, `0`-GAS, `N^*_+`-LAS, `thm:GASNstarBH`, `thm:RR_PD`, App. L–M) | [`CohortModels.lean`](Papers/arxiv_2507_18765/CohortModels.lean) | BH-BH continuity/monotonicity on `[0, ∞)` and `(0, ∞)`, equilibria characterization, `T2N0` LAS/Lyapunov stability & `0`-GAS, Clark bound & `N^*_+` LAS, BH-BH interior `thm:GASNstarBH` via monotone delay convergence, Ricker–Ricker Jacobian `rickerRickerZeroJacobian` at $0$ and non-existence of $-1$ eigenvalues for even $\tau$ (`thm:RR_PD`), and non-vacuity witness |

## Reusable Infrastructure

Foundational stability, Schur linearization, monotone delay convergence, companion-matrix characteristic polynomials, Clark $\ell^1$ criteria, and spectral instability results used in this formalization live in `PaperLib.Dynamics.DifferenceEquation.Stability`, `PaperLib.Dynamics.DifferenceEquation.MonotoneDelay`, and `PaperLib.Dynamics.DifferenceEquation.SpectralInstability`.
