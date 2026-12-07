# Robust Stochastic Outperformance under Kullback–Leibler Ambiguity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ozan Hür, *"Robust Stochastic Outperformance under Kullback–Leibler
Ambiguity"* (`arXiv:2509.01346v1`).

## Formalization Notes

The notes below record five compiled-source statement discrepancies in Ozan Hür, *"Robust Stochastic
Outperformance under Kullback–Leibler Ambiguity"* (`arXiv:2509.01346v1`,
`outperformance.tex`), together with the corresponding Lean 4
counterexample witnesses on Borel probability measures on $\mathbb{R}$ satisfying the paper's
standing assumptions and the sharp amended theorems proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Proposition 2.1 (`outperformance.tex`, lines 150–179) and Equation (3) (lines 189–194): Supremum vs. Maximum over Thresholds $a \in \mathbb{R}$

- **Compiled source statement (`arXiv:2509.01346v1`)**: Proposition 2.1 states that for arbitrary
  Borel probability laws $P, Q \in \mathcal{P}(\mathbb{R})$ with cumulative distribution functions
  $F$ and $G$, the optimal transport cost $T(P, Q) := \min_{\gamma \in \Pi(P, Q)} \int I_{\{y > x\}}\,\mathrm{d}\gamma$
  satisfies
  $$T(P, Q) = \max_{a \in \mathbb{R}} \bigl[F(a) - G(a)\bigr],$$
  justifying replacement of $\sup$ by $\max$ via Kantorovich dual attainment
  (Villani 2009, Theorem 5.10(iii)).
- **Mathematical note**: While Kantorovich duality attains its supremum over general measurable dual
  potentials (and the primal minimum over couplings $\gamma \in \Pi(P, Q)$ is always attained),
  restricting to the parametric family of right-closed half-line indicators $I_{(-\infty, a]}$ for
  $a \in \mathbb{R}$ yields the supremum $\sup_{a \in \mathbb{R}} [F(a) - G(a)]$ rather than an
  unconditional maximum:
  1. When $P = \mathcal{N}(1, 1)$ and $Q = \mathcal{N}(0, 1)$ (so $Q \in \mathcal{Q}_1(P)$ with
     smooth, strictly increasing CDFs), $T(P, Q) = 0 = \sup_{a \in \mathbb{R}} [F(a) - G(a)]$,
     whereas $F(a) - G(a) < 0$ for every $a \in \mathbb{R}$.
  2. Even in the strict outperformance regime $T(P, Q) > 1/2$ with $Q \in \mathcal{Q}_\varepsilon(P)$,
     taking $P = \frac{3}{4}\,\mathrm{Uniform}(-1, 0) + \frac{1}{4}\delta_0$ and
     $Q = \frac{1}{8}\,\mathrm{Uniform}(-1, 0) + \frac{7}{8}\delta_0$ yields mutually absolutely
     continuous laws with finite relative entropy and $T(P, Q) = \frac{5}{8} > \frac{1}{2}$, while
     $F(a) - G(a) < \frac{5}{8}$ for every $a \in \mathbb{R}$ (approaching $\frac{5}{8}$ as
     $a \uparrow 0^-$).
- **Counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2509_01346.gaussian_shift_no_dual_maximizer` and
    `Papers.arxiv_2509_01346.exists_mem_klBall_outperforming_no_dual_maximizer` in
    [Errata.lean](Papers/arxiv_2509_01346/Errata.lean) (and `not_exists_cdf_sub_eq_transportOutperf_uniform_dirac` in
    [TransportDuality.lean](Papers/arxiv_2509_01346/TransportDuality.lean)).
  - Amended theorems: `Papers.arxiv_2509_01346.exists_isCoupling_couplingOutperfProb_eq_transportOutperf`
    (unconditional primal attainment), `Papers.arxiv_2509_01346.transportOutperf_eq_iSup_cdf_sub`
    (unconditional supremum representation $T(P, Q) = \sup_{a \in \mathbb{R}} [F(a) - G(a)]$), and
    `Papers.arxiv_2509_01346.exists_cdf_sub_eq_transportOutperf_of_continuous` (threshold
    attainment when `cdf Q` is continuous and $T(P, Q) > 0$, covering every $Q \in \mathcal{Q}_\varepsilon(P)$
    when $P$ is atomless) in [TransportDuality.lean](Papers/arxiv_2509_01346/TransportDuality.lean).

---

### 2. Proposition 2.2(i) & (iii) (`outperformance.tex`, lines 196–232): Interior Threshold Condition and Bounded Relative-Entropy Range $(0, -\log(1 - F(a)))$

- **Compiled source statement (`arXiv:2509.01346v1`)**: For a fixed threshold $a \in \mathbb{R}$ and
  radius $\varepsilon > 0$, Proposition 2.2 states in (iii) that
  $\lambda \mapsto D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P)$ is continuous and strictly decreasing
  on $(0, \infty)$ and hence admits a unique $\lambda(a) > 0$ with
  $D_{\mathrm{KL}}(Q_{\lambda(a), a} \Vert P) = \varepsilon$ for every $\varepsilon > 0$, and states
  in (i) that the inner problem $\min_{Q \ll P}\{Q((-\infty, a]) : D_{\mathrm{KL}}(Q \Vert P) \le \varepsilon\}$
  has a unique solution given by the exponential tilt $Q_{\lambda, a}$ ($\lambda > 0$).
- **Mathematical note**:
  1. When $F(a) \in \{0, 1\}$, $Q_{\lambda, a} = P$ and $D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P) = 0$
     for all $\lambda > 0$, so the map is constant rather than strictly decreasing.
  2. When $0 < F(a) < 1$, $\lambda \mapsto D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P)$ is indeed
     continuous and strictly decreasing on $(0, \infty)$, with
     $\lim_{\lambda \to \infty} D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P) = 0$ and finite right-hand
     limit $\lim_{\lambda \downarrow 0^+} D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P) = -\log(1 - F(a))$.
     Consequently, for $\varepsilon \ge -\log(1 - F(a))$ (for example, $P = \mathcal{N}(0, 1)$,
     $a = 0$ where $F(0) = 1/2$, and $\varepsilon = 1 > \log 2$), no $\lambda > 0$ satisfies
     $D_{\mathrm{KL}}(Q_{\lambda, 0} \Vert P) = \varepsilon$; moreover, the conditional upper-tail
     measure on $(a, \infty)$ lies in $\mathcal{Q}_\varepsilon(P)$ with $Q((-\infty, a]) = 0$
     (whereas $Q_{\lambda, a}((-\infty, a]) > 0$ for every $\lambda > 0$), and when
     $\varepsilon > -\log(1 - F(a))$ on $\mathcal{N}(0, 1)$ at $a = 0$, distinct measures in
     $\mathcal{Q}_\varepsilon(P)$ attain the minimum value $0$.
- **Counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2509_01346.gaussian_inner_problem_counterexample` in
    [Errata.lean](Papers/arxiv_2509_01346/Errata.lean), together with `not_strictAntiOn_klDiv_dirac_zero` and
    `twoPointMeasure_counterexample` in [ExponentialTilt.lean](Papers/arxiv_2509_01346/ExponentialTilt.lean).
  - Amended theorems: `Papers.arxiv_2509_01346.strictAntiOn_toReal_klDiv_tiltedMeasure`,
    `Papers.arxiv_2509_01346.existsUnique_pos_toReal_klDiv_tiltedMeasure_eq_iff` (exact iff
    characterization $0 < F(a) < 1 \land 0 < \varepsilon < -\log(1 - F(a))$), and
    `Papers.arxiv_2509_01346.existsUnique_inner_minimizer_of_lt_neg_log` in
    [ExponentialTilt.lean](Papers/arxiv_2509_01346/ExponentialTilt.lean), plus the full three-regime characterization of
    $\inf_{Q \in \mathcal{Q}_\varepsilon(P)} Q((-\infty, a])$ and Remark 2.3 reduction
    `Papers.arxiv_2509_01346.robustOutperfVal_eq_iSup_fixedLambdaObj` in
    [ThresholdOptimiser.lean](Papers/arxiv_2509_01346/ThresholdOptimiser.lean).

---

### 3. Proposition 2.5(i) (`outperformance.tex`, lines 289–326): Non-Compactness of $\mathrm{Range}(F)$ and Existence of a Threshold Maximizer $a^\star \in \mathbb{R}$

- **Compiled source statement (`arXiv:2509.01346v1`)**: Proposition 2.5(i) states that for any
  cumulative distribution function $F$ of $P \in \mathcal{P}(\mathbb{R})$ and any $\lambda > 0$,
  there exists at least one maximizer $a^\star \in \mathbb{R}$ of $\phi_\lambda(a) = F(a) - G_{\lambda, a}(a)$,
  arguing in the proof (lines 314–316) that $\mathrm{Range}(F)$ is compact in both continuous and
  denumerable discrete cases.
- **Mathematical note**: Because cumulative distribution functions are right-continuous rather than
  left-continuous, $\mathrm{Range}(F)$ need not be closed or compact: if $F(a)$ approaches the
  unique profile maximizer $x^\star(\lambda) = (1 + e^{-1/(2\lambda)})^{-1} \in (1/2, 1)$ strictly
  from below as $a \uparrow a_0^-$ and jumps at an atom $a_0$ to a value above $x^\star(\lambda)$,
  then $x^\star(\lambda) \in \overline{\mathrm{Range}(F)} \setminus \mathrm{Range}(F)$ and
  $\phi_\lambda(a) < h_\lambda(x^\star(\lambda)) = \sup_{b \in \mathbb{R}} \phi_\lambda(b)$ for
  every $a \in \mathbb{R}$. This occurs both for strictly increasing mixed Gaussian–atomic CDFs and
  for purely atomic denumerable discrete distributions with atoms at $-1/(n+1)$ ($n \in \mathbb{N}$)
  and $0$. By contrast, uniqueness of any maximizer in Proposition 2.5(ii) holds unconditionally
  under `StrictMono (cdf P)` alone via strict unimodality of $h_\lambda$.
- **Counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2509_01346.exists_strictMono_cdf_no_maximizer_fixedLambdaObj`
    and `Papers.arxiv_2509_01346.exists_countable_discrete_no_maximizer_fixedLambdaObj` in
    [Errata.lean](Papers/arxiv_2509_01346/Errata.lean).
  - Amended theorems: `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_closure_range_subset`
    (existence whenever $\overline{\mathrm{Range}(F)} \subseteq \mathrm{Range}(F) \cup \{0, 1\}$),
    `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_continuous`,
    `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_finite_range`,
    `Papers.arxiv_2509_01346.eq_of_isMaxOn_fixedLambdaObj_of_strictMono` (unconditional uniqueness
    under `StrictMono (cdf P)`), and
    `Papers.arxiv_2509_01346.existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono` in
    [ThresholdOptimiser.lean](Papers/arxiv_2509_01346/ThresholdOptimiser.lean).

---

### 4. Multiplier Selection Display (`outperformance.tex`, lines 331–342): Direction of Monotonicity in $\lambda$

- **Compiled source statement (`arXiv:2509.01346v1`)**: Lines 333–342 select multipliers satisfying
  $$\lambda > \lambda_{\mathrm{crit}} := \inf\Bigl\{\lambda > 0 : \max_{a \in \mathbb{R}} \phi_\lambda(a) > \tfrac{1}{2}\Bigr\}$$
  to ensure $\max_{a \in \mathbb{R}} \phi_\lambda(a) > \frac{1}{2}$, noting that for
  $\lambda \le \lambda_{\mathrm{crit}}$ the regularization is too strong.
- **Mathematical note**: In the Lagrangian $L(Q; \lambda) = Q((-\infty, a]) + \lambda(D_{\mathrm{KL}}(Q \Vert P) - \varepsilon)$,
  larger $\lambda$ enforces stronger Kullback–Leibler regularization: for $0 < F(a) < 1$,
  $\lambda \mapsto \phi_\lambda(a)$ is strictly decreasing on $(0, \infty)$ with
  $\lim_{\lambda \to \infty} \phi_\lambda(a) = 0$. For any continuous CDF $F$ (such as
  $P = \mathcal{N}(0, 1)$), $\max_{a \in \mathbb{R}} \phi_\lambda(a) = \frac{1 - e^{-1/(2\lambda)}}{1 + e^{-1/(2\lambda)}} > \frac{1}{2}$
  holds if and only if $0 < \lambda < \frac{1}{2 \log 3}$, so
  $\inf\{\lambda > 0 : \sup_{a \in \mathbb{R}} \phi_\lambda(a) > 1/2\} = 0$, while at $\lambda = 1 > 0$
  one has $\max_{a \in \mathbb{R}} \phi_1(a) < \frac{1}{2}$. (By contrast, the fixed-$\lambda$
  reverse sensitivity characterization in Section 3, line 407 — taking the smallest $\lambda > 0$
  with $\max_{a \in \mathbb{R}} \phi_\lambda(a) \le p^\dagger$ — matches this decreasing
  dependence.)
- **Counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2509_01346.gaussian_multiplier_selection_counterexample` in
    [Errata.lean](Papers/arxiv_2509_01346/Errata.lean).
  - Amended theorems: `Papers.arxiv_2509_01346.strictAntiOn_fixedLambdaObj`,
    `Papers.arxiv_2509_01346.exists_half_lt_fixedLambdaObj_iff`,
    `Papers.arxiv_2509_01346.half_lt_iSup_fixedLambdaObj_iff` ($0 < \lambda < \frac{1}{2 \log 3}$),
    and `Papers.arxiv_2509_01346.sInf_fixedLambdaObj_le_eq` in
    [ThresholdOptimiser.lean](Papers/arxiv_2509_01346/ThresholdOptimiser.lean).

---

### 5. Reverse Sensitivity Display (`outperformance.tex`, lines 402–406): Sublevel Infimum vs. Transition Radius for $\varepsilon_{\mathrm{crit}}(p^\dagger)$

- **Compiled source statement (`arXiv:2509.01346v1`)**: Given a target stress level
  $p^\dagger \in (\tfrac{1}{2}, 1)$, lines 402–406 define the critical Kullback–Leibler radius
  $$\varepsilon_{\mathrm{crit}}(p^\dagger) := \inf\Bigl\{\varepsilon > 0 : \max_{Q : D_{\mathrm{KL}}(Q \Vert P) \le \varepsilon}\ \min_{\gamma \in \Pi(P, Q)} \mathbb{P}_\gamma(Y > X) \le p^\dagger\Bigr\}.$$
- **Mathematical note**: Because the robust outperformance value
  $V_\varepsilon := \sup_{Q \in \mathcal{Q}_\varepsilon(P)} T(P, Q)$ vanishes at $\varepsilon = 0$,
  is nondecreasing in $\varepsilon$, and satisfies the Pinsker bound $2 V_\varepsilon^2 \le \varepsilon$
  for every $\varepsilon \ge 0$, every radius $\varepsilon \in (0, 2 (p^\dagger)^2]$ already lies in
  $\{\varepsilon > 0 : V_\varepsilon \le p^\dagger\}$. Consequently, for every benchmark law
  $P \in \mathcal{P}(\mathbb{R})$ (such as $P = \mathcal{N}(0, 1)$) and every
  $p^\dagger \in (\tfrac{1}{2}, 1)$, the literal sublevel infimum
  $\inf\{\varepsilon > 0 : V_\varepsilon \le p^\dagger\}$ equals $0$. The non-trivial critical
  transition radius where $V_\varepsilon$ crosses $p^\dagger$ is the superlevel infimum
  $\inf\{\varepsilon > 0 : V_\varepsilon > p^\dagger\}$ — equivalently, for continuous $F$ and
  $p^\dagger \in (0, 1)$, the sublevel supremum $\sup\{\varepsilon > 0 : V_\varepsilon \le p^\dagger\}$
  — which satisfies $\tfrac{1}{2} < 2(p^\dagger)^2 \le \varepsilon_{\mathrm{crit}}(p^\dagger) \le -\log(1 - p^\dagger)$
  for all $p^\dagger \in (\tfrac{1}{2}, 1)$.
- **Counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2509_01346.gaussian_klStressRadius_sublevel_sInf_counterexample`
    in [Errata.lean](Papers/arxiv_2509_01346/Errata.lean).
  - Amended definitions & theorems: `Papers.arxiv_2509_01346.klStressRadius`,
    `Papers.arxiv_2509_01346.two_mul_sq_robustOutperfVal_le`,
    `Papers.arxiv_2509_01346.klStressRadius_eq_sSup_le`, and
    `Papers.arxiv_2509_01346.klStressRadius_bounds_of_mem_Ioo` in
    [ThresholdOptimiser.lean](Papers/arxiv_2509_01346/ThresholdOptimiser.lean).

## Source & Attribution

- **Title**: *Robust Stochastic Outperformance under Kullback–Leibler Ambiguity*
- **Author**: Ozan Hür
- **Copyright**: Copyright © 2025 Ozan Hür (retained under the Creative Commons Attribution 4.0
  International license; no separate verbatim copyright notice appears in the compiled LaTeX
  source).
- **Source**: <https://arxiv.org/abs/2509.01346> (`arXiv:2509.01346v1`, 2025-09-01); arXiv
  `math.PR` (2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided as-is and without warranties of any
  kind as set forth in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all Lean modules under
  `Papers/arxiv_2509_01346/` and `Papers/arxiv_2509_01346.lean`, together with `README.md` and
  `## Formalization Notes`) is an AI-generated adapted work translating and formalizing the mathematical
  statements and proofs of `arXiv:2509.01346v1` in Lean 4, with explicit statement refinements and
  counterexample witnesses documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- **Formalized version**: `arXiv:2509.01346v1` (all compiled mathematical definitions,
  propositions, remarks, and quantitative bounds across Sections 1–3 strictly before
  `\end{document}` in `outperformance.tex`).
- **Canonical carriers**: Probability distributions on $\mathbb{R}$ are modeled directly by Borel
  measures `MeasureTheory.Measure ℝ` with `[IsProbabilityMeasure P]`, cumulative distribution
  functions by `ProbabilityTheory.cdf`, relative entropy by `InformationTheory.klDiv`, exponential
  tilts by `MeasureTheory.Measure.tilted`, couplings and primal transport costs by
  `TauCeti.IsCoupling` and `TauCeti.transportCost`, and first-order stochastic dominance by
  `ProbabilityTheory.IsStochasticallyDominated` and `ProbabilityTheory.IsMonotoneCoupling`.
- **Statement refinements and counterexamples**: Five compiled statements in `arXiv:2509.01346v1`
  require sharp boundary or regularity hypotheses on general Borel probability measures on
  $\mathbb{R}$ and are formalized alongside standing-assumption-compliant counterexamples in
  [Errata.lean](Papers/arxiv_2509_01346/Errata.lean) and `## Formalization Notes`:
  1. **Proposition 2.1**: Unconditionally for all $P, Q \in \mathcal{P}(\mathbb{R})$,
     the adversarial coupling cost satisfies $T(P, Q) = \sup_{a \in \mathbb{R}} [F(a) - G(a)]$;
     attainment of a maximizing threshold $a \in \mathbb{R}$ holds when $G$ is continuous and
     $T(P, Q) > 0$, whereas discontinuous or strictly dominated pairs in $\mathcal{Q}_\varepsilon(P)$
     need not attain the supremum on $\mathbb{R}$.
  2. **Proposition 2.2(i) & (iii)**: Strict decrease of
     $\lambda \mapsto D_{\mathrm{KL}}(Q_{\lambda, a} \Vert P)$ on $(0, \infty)$ holds when
     $0 < F(a) < 1$, in which case its range is the bounded interval $(0, -\log(1 - F(a)))$. Thus
     existence and uniqueness of $\lambda(a) > 0$ solving
     $D_{\mathrm{KL}}(Q_{\lambda(a), a} \Vert P) = \varepsilon$ — and unique exponential-tilt
     optimality in the inner programme — hold iff $0 < F(a) < 1$ and
     $0 < \varepsilon < -\log(1 - F(a))$.
  3. **Proposition 2.5(i) & (ii)**: Uniqueness of any global maximizer of
     $\phi_\lambda$ holds unconditionally under `StrictMono (cdf P)`; existence of a maximizer
     $a^\star \in \mathbb{R}$ holds whenever $\overline{\mathrm{Range}(F)} \subseteq \mathrm{Range}(F) \cup \{0, 1\}$
     (including every continuous CDF and every finite-range discrete CDF), whereas CDFs with left
     discontinuities jumping across $x^\star(\lambda) = (1 + e^{-1/(2\lambda)})^{-1}$ need not
     attain their supremum.
  4. **Multiplier selection (Section 2)**: Because $\lambda \mapsto \phi_\lambda(a)$ is strictly
     decreasing on $(0, \infty)$ when $0 < F(a) < 1$, outperformance
     $\sup_{a \in \mathbb{R}} \phi_\lambda(a) > 1/2$ for continuous $F$ corresponds to
     $0 < \lambda < \frac{1}{2 \log 3}$ rather than $\lambda > \lambda_{\mathrm{crit}}$.
  5. **Reverse sensitivity critical radius (Section 3)**: Because the robust outperformance value
     $V_\varepsilon$ vanishes at $\varepsilon = 0$, is nondecreasing in $\varepsilon$, and satisfies
     $2 V_\varepsilon^2 \le \varepsilon$, the sublevel set $\{\varepsilon > 0 : V_\varepsilon \le p^\dagger\}$
     contains $(0, 2(p^\dagger)^2]$ and has infimum $0$ for every $p^\dagger \in (\tfrac{1}{2}, 1)$;
     the non-trivial transition radius is $\varepsilon_{\mathrm{crit}}(p^\dagger) = \inf\{\varepsilon > 0 : V_\varepsilon > p^\dagger\}$
     (equivalently $\sup\{\varepsilon > 0 : V_\varepsilon \le p^\dagger\}$ for continuous $F$).

## Module Structure & Source Correspondence

| Module | Paper sections & results | Key declarations (`Papers.arxiv_2509_01346`) |
|:--- |:--- |:--- |
| [TransportDuality.lean](Papers/arxiv_2509_01346/TransportDuality.lean) | Section 1 (Problem Statement, Eqs. (1)–(2)); Section 2, Proposition 2.1 & Equation (3) | `IsOutperformingRV`, `couplingOutperfProb`, `klBall`, `klBall_zero_eq_singleton`, `transportOutperf`, `robustOutperfVal`, `IsRobustlyOutperforming`, `exists_isCoupling_couplingOutperfProb_eq_transportOutperf`, `transportOutperf_eq_iSup_cdf_sub`, `exists_cdf_sub_eq_transportOutperf_of_continuous`, `robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall` |
| [ExponentialTilt.lean](Papers/arxiv_2509_01346/ExponentialTilt.lean) | Section 2, Proposition 2.2 (Eqs. (4)–(6)), Remark 2.4 (fixed-$\lambda$ dual), Proposition 2.6 (Eq. (7)) | `tiltPartition`, `tiltedMeasure`, `rnDeriv_tiltedMeasure`, `fixedLambdaObj`, `fixedLambdaObj_eq`, `cdf_tiltedMeasure_self`, `toReal_klDiv_tiltedMeasure`, `strictAntiOn_toReal_klDiv_tiltedMeasure`, `existsUnique_pos_toReal_klDiv_tiltedMeasure_eq_iff`, `optimalMultiplier`, `existsUnique_inner_minimizer_of_lt_neg_log`, `cdf_tiltedMeasure_le_cdf`, `isStochasticallyDominated_tiltedMeasure`, `exists_isMonotoneCoupling_tiltedMeasure` |
| [ThresholdOptimiser.lean](Papers/arxiv_2509_01346/ThresholdOptimiser.lean) | Section 2, Remark 2.3 (single-variable reduction), Proposition 2.5, Multiplier Selection; Section 3, Reverse Sensitivity; Standard Gaussian Benchmark | `existsUnique_mem_klBall_cdf_le`, `sInf_cdf_klBall_of_mem_Ioo`, `robustOutperfVal_eq_iSup_fixedLambdaObj`, `tiltProfile`, `optCdfLevel`, `exists_isMaxOn_fixedLambdaObj_of_closure_range_subset`, `exists_isMaxOn_fixedLambdaObj_of_continuous`, `eq_of_isMaxOn_fixedLambdaObj_of_strictMono`, `existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono`, `critOutperfMultiplier`, `fixedLambdaStressMultiplier`, `klStressRadius`, `two_mul_sq_robustOutperfVal_le`, `gaussianReal_zero_one_benchmark` |
| [Errata.lean](Papers/arxiv_2509_01346/Errata.lean) | Counterexample witnesses on Borel probability measures on $\mathbb{R}$ for statement discrepancies 1–5 | `gaussian_shift_no_dual_maximizer`, `exists_mem_klBall_outperforming_no_dual_maximizer`, `gaussian_inner_problem_counterexample`, `exists_strictMono_cdf_no_maximizer_fixedLambdaObj`, `exists_countable_discrete_no_maximizer_fixedLambdaObj`, `gaussian_multiplier_selection_counterexample`, `gaussian_klStressRadius_sublevel_sInf_counterexample` |
| [../arxiv_2509_01346.lean](Papers/arxiv_2509_01346/) | Umbrella module re-exporting all submodules | Imports all four submodules |
