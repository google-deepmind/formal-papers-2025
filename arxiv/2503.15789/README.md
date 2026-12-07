# Distribution of $\theta$-Powers and Their Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siddharth Iyer, *Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`, submitted 2025-03-20).

## Scope

Every compiled theorem, lemma, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_2503_15789` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. The open Duffin–Schaeffer analogue posed at the end of Section 1 (Conjecture 1.7) is stated as the `Prop` definition `PowerSumDuffinSchaefferConjecture`. Three intermediate proof-step discrepancies in the source preprint are documented with compiling counterexamples and repairs in `## Formalization Notes`; all main theorems and corollaries of the paper hold as stated.

## Formalization Notes

The notes below record discrepancies encountered in compiled proof steps of Siddharth Iyer, *Distribution of $\theta$-powers and their sums* (`arXiv:2503.15789v1`, submitted 2025-03-20, `main.tex`). All main theorems, lemmas, and corollaries of the preprint remain true as stated; the items below affect intermediate proof steps and are accompanied by compiling Lean 4 counterexamples in `Papers/arxiv_2503_15789/ErrataCounterexamples.lean` and verified repairs in the main formalization.

### 1. Section 4.2 (`main.tex`, lines 742–750): Ceiling-Power Remainder Bound and Explicit Constant

- **Source statement**: For $\theta \ge 2$ and $x \ge 2$, setting $f_{-,\theta}(x) = \lfloor x^{1/\theta}\rfloor^\theta$, $f_{+,\theta}(x) = \lceil x^{1/\theta}\rceil^\theta$, and $y = x - f_{-,\theta}(x)$, line 744 asserts
  $$f_{+,\theta}(y) - y \le \theta \cdot y^{1 - 1/\theta},$$
  and lines 748–749 deduce
  $$\lceil (x - f_{-,\theta}(x))^{1/\theta}\rceil^\theta + \lfloor x^{1/\theta}\rfloor^\theta \le x + \theta^{2 - 1/\theta} \cdot x^{1 - 2/\theta + 1/\theta^2}.$$
- **Note**: In the mean value theorem applied to $t \mapsto t^\theta$ on $[y^{1/\theta}, \lceil y^{1/\theta}\rceil]$, the intermediate point can exceed $y^{1/\theta}$, and for $0 < y < 1$ we have $f_{+,\theta}(y) = 1$ while $\theta y^{1 - 1/\theta} \to 0$ as $y \to 0^+$. As a result, line 744 fails both for $0 < y < 1$ and for $y > 1$, and the deduced explicit constant $\theta^{2 - 1/\theta}$ in lines 748–749 also fails for large $\theta$.
- **Lean counterexamples** (`Papers/arxiv_2503_15789/ErrataCounterexamples.lean`):
  - `counterexample_upperPowApprox_sub_lt_one`: at $\theta = 2$ and $x = 65/16$, $y = 1/16 \in (0, 1)$, and $2 y^{1 - 1/2} = 1/2 < 15/16 = f_{+,2}(y) - y$.
  - `counterexample_upperPowApprox_sub_gt_one`: at $\theta = 2$ and $x = 521/100$, $y = 121/100 > 1$, and $2 y^{1 - 1/2} = 22/10 < 279/100 = f_{+,2}(y) - y$.
  - `counterexample_explicit_two_le_gap_constant`: at $\theta = 10$ and $x = 3$, $y = 2$, and $x + 10^{2 - 1/10} x^{1 - 2/10 + 1/10^2} < 303 < 1025 = f_{+,10}(y) + f_{-,10}(x)$.
- **Repair** (`Papers/arxiv_2503_15789/TwoPowerGaps.lean`): Splitting into $0 \le y < 1$ (`upperPowApprox_sub_le_one_of_lt_one`, giving $f_{+,\theta}(y) - y \le 1$) and $1 \le y$ (`upperPowApprox_sub_le_of_one_le`, using $\lceil y^{1/\theta}\rceil \le 2 y^{1/\theta}$ to obtain $f_{+,\theta}(y) - y \le \theta \cdot 2^{\theta - 1} y^{1 - 1/\theta}$) establishes Theorem 1.4 for all $\theta \ge 2$ and $x \ge 1$ with $D_\theta = \theta^{2 - 1/\theta} 2^{\theta - 1} + 1$ (`exists_twoPowerSumSet_mem_Icc_of_two_le`).

### 2. Section 5 (`main.tex`, line 771): Reduction to $0 < \rho(\cdot) \le 1$

- **Source statement**: Under the assumptions $\rho(\cdot) \ge 0$ and $\sum_{m=1}^\infty \rho(m)/m < \infty$ of Theorem 1.5, line 771 states: "Without loss of generality assume that $0 < \rho(\cdot) \le 1$."
- **Note**: While replacing $\rho$ by $\max(\rho(m), 1/m)$ enforces $\rho > 0$ without shrinking the solution set or losing summability of $\rho(m)/m$, the upper bound $\rho(m) \le 1$ cannot be assumed without loss of generality: a nonnegative sequence with $\sum_{m=1}^\infty \rho(m)/m < \infty$ may be unbounded and exceed $1$ on an infinite set of indices, so neither pointwise truncation (which shrinks the solution set) nor constant rescaling reduces to $\rho \le 1$.
- **Lean counterexample** (`Papers/arxiv_2503_15789/ErrataCounterexamples.lean`): `unboundedSummableWeight` (taking value $2^r$ at $m = 4^r$ for $r \ge 1$ and $0$ otherwise) and `counterexample_wlog_weight_le_one` prove that $\rho \ge 0$ and $\sum_{m=1}^\infty \rho(m)/m < \infty$, while $\rho$ is unbounded, exceeds $1$ on an infinite set, and admits no pointwise majorant $\rho' \le 1$.
- **Repair** (`Papers/arxiv_2503_15789/MetricPowerEstimates.lean`, `Papers/arxiv_2503_15789/MetricPowerSums.lean`): Lemma 5.5 is proved unconditionally for any nonnegative $\rho$ (`volume_approxExponentSet_le_uncond`, handling $m^{-k}\rho(m) > 1$ directly via $\mu(U(\omega)) \le \Upsilon - \gamma \le \Upsilon m^{-k}\rho(m)$), establishing Theorem 1.5 (`ae_finite_powerSumApproxSolutions`) for all nonnegative $\rho$ with $\sum_{m=1}^\infty \rho(m)/m < \infty$ without assuming $\rho \le 1$.

### 3. Section 5, Lemma 5.5 (`main.tex`, line 897): Interval Cover Over $D(\omega)$

- **Source statement**: For fixed $0 < \gamma < \Upsilon$, $m \ge C_\gamma$, and $\omega \in P(m)$, with $D(\omega) = \{\theta \in [\gamma, \Upsilon] : f_\theta(\omega) \in \mathbb{Z}\}$ enumerated as $d(1, \omega) < \dots < d(g(\omega), \omega)$, line 897 asserts
  $$U(\omega) \subseteq \bigcup_{h=1}^{g(\omega)} [d(h, \omega) - u_-(h, \omega),\, d(h, \omega) + u_+(h, \omega)].$$
- **Note**: An exponent $\theta \in U(\omega) \subseteq [\gamma, \Upsilon]$ can approximate an integer $b$ lying strictly below $f_\gamma(\omega)$ or strictly above $f_\Upsilon(\omega)$. The unique real solution $\theta_0$ of $f_{\theta_0}(\omega) = b$ then lies outside $[\gamma, \Upsilon]$ and is omitted from $D(\omega)$, leaving $\theta$ outside every interval centered at points of $D(\omega)$.
- **Lean counterexample** (`Papers/arxiv_2503_15789/ErrataCounterexamples.lean`): `counterexample_approxExponentSet_cover_arbitrarily_large_m` constructs fixed $0 < \gamma < \Upsilon$ and $\rho(n) = 1/n$ (satisfying $0 < \rho \le 1$ and $\sum_{n=1}^\infty \rho(n)/n < \infty$) such that for every threshold $C \in \mathbb{N}$, there exist $m \ge \max(C, 2)$ and $\omega \in P(m)$ satisfying both $\pm 1/\log m$ shift inequalities of Lemma 5.1 on $[\gamma, \Upsilon]$ for which an element of $U(\omega)$ lies outside $\bigcup_{h=1}^{g(\omega)} [d(h, \omega) - u_-(h, \omega), d(h, \omega) + u_+(h, \omega)]$.
- **Repair** (`Papers/arxiv_2503_15789/MetricPowerEstimates.lean`): Passing to the extended integer level set $D_{\mathrm{ext}}(\omega) = \{\theta \in [\gamma/2, \Upsilon + 1] : f_\theta(\omega) \in \mathbb{Z}\}$ captures every nearest integer $b$ for sufficiently large $m$ (once $1/\log m \le \min(\gamma/2, 1)$), yielding the stated measure bound $\mu(U(\omega)) \le B_{k,\Upsilon} m^{-k}\rho(m)$ in `volume_approxExponentSet_le` and `volume_approxExponentSet_le_uncond`.

## Source & Attribution

- **Title**: *Distribution of $\theta$-powers and their sums*
- **Author(s)**: Siddharth Iyer
- **Copyright**: Copyright © 2025 Siddharth Iyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15789 (`arXiv:2503.15789v1`, submitted 2025-03-20); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Sections & Results |
|:--- |:--- |
| `Papers/arxiv_2503_15789.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv_2503_15789/RadicalGalois.lean` | Section 2 notation ($p_j, P_\xi, P_\xi^*, S_\xi, S_\xi^*, M(w)$); Section 3 Lemmas 3.1 (`isGalois_cyclotomicRadicalField`) and 3.2 (`exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero`) |
| `Papers/arxiv_2503_15789/RootSumsModOne.lean` | Section 3 Lemmas 3.3 (`exists_radicalLatticeNonzero_distInt_le`), 3.4 (`exists_radicalLattice_sub_fract_le`), 3.5 (`exists_pos_coeff_radicalEval_distInt_le`); Theorem 1.1 (`exists_root_sum_distInt_le`, `rootSumGapExponent_ge`, `rootSumGapExponent_two_ge`, `rootSumGapExponent_two_pow_sub_one`); Section 1 improvement $\gamma^*(k, d)$ (`improvedRootSumGapExponent_two_two`, `exists_root_sum_distInt_le_improved`) |
| `Papers/arxiv_2503_15789/TwoPowerLocal.lean` | Section 4 definitions ($\BigSquare{\theta}, \Psi(\theta), s_\theta(x), E_\theta(x), H_{\theta, Q}(t), I_{\theta, x}(t), k_\theta(x), G_\theta(z)$); Lemmas 4.1, 4.2, 4.3, 4.4, 4.5, 4.6 |
| `Papers/arxiv_2503_15789/TwoPowerGaps.lean` | Section 4 integer offset $l_\theta(x)$ and $\theta \ge 2$ repaired gap bound; Theorem 1.4 (`exists_twoPowerSumSet_mem_Icc`, `exists_twoPowerSumSet_mem_Icc_at`); Corollary 1.3 (`exists_two_rpow_distInt_le`, `inf'_two_rpow_distInt_le`); Section 1 single-power Lemma 1.2 (`exists_single_rpow_distInt_le`, `inf'_single_rpow_distInt_le`) |
| `Papers/arxiv_2503_15789/MetricPowerEstimates.lean` | Section 5 sets $P(m), D(\omega), U(\omega)$, sums $f_\theta(\omega)$, offsets $u_\pm(h, \omega)$; Lemmas 5.1, 5.2, 5.3, 5.4 (`offsetPos_le`, `offsetNeg_le`, `exists_sortedIntLevel_offset_le`), 5.5 (`volume_approxExponentSet_le`, `volume_approxExponentSet_le_uncond`) |
| `Papers/arxiv_2503_15789/MetricPowerSums.lean` | Section 5 sets $V(m), W$, Borel–Cantelli measure-zero bound (`volume_infApproxSet_eq_zero`), Theorem 1.5 (`ae_finite_powerSumApproxSolutions`, `ae_finite_powerSumApproxSolutions_int`, `volume_infinite_powerSumApproxSolutions_eq_zero`); Section 1 metric lower bound (`ae_forall_eps_exists_lower_bound_powerSum`); Section 1 open Conjecture 1.7 (`PowerSumDuffinSchaefferConjecture`) |
| `Papers/arxiv_2503_15789/ExceptionalExponents.lean` | Section 6 Engel-type series $S, \phi, U(\mathbf{s}, h), S(\Phi), S^*(\Phi)$; Theorem 1.6 (`dense_and_uncountable_infinitely_many_pow_distInt_le`); transcendental $\Phi(n) = 2^{-n}$ corollary (`uncountable_transcendental_infinitely_many_pow_distInt_le_two_pow`); negative resolution of Dubickas's question (`exists_transcendental_forall_rpow_infinitely_many_distInt_le`) |
| `Papers/arxiv_2503_15789/ErrataCounterexamples.lean` | Compiling Lean 4 counterexamples for the three compiled proof-step discrepancies documented in `## Formalization Notes` |

## Canonical Upstream Carriers

- `Real.distInt` (`PaperLib.NumberTheory.Analytic.FareyArcs.Defs`) for the distance $\|x\| = \min_{m \in \mathbb{Z}} |x - m|$ to the nearest integer.
- `Real.linearIndependent_prod_rpow_prime_lt` (`PaperLib.NumberTheory.Real.BesicovitchNthRoot`) for Besicovitch's linear independence of prime $d$-th roots.
- `Int.fract`, `IsGalois`, `MeasureTheory.volume`, `MeasureTheory.measure_limsup_atTop_eq_zero`, `IsAlgebraic`, `Algebraic.countable`, `taylor_mean_remainder_lagrange_iteratedDeriv`, and `exists_hasDerivAt_eq_slope` from `Mathlib`.
