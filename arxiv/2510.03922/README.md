# The Critical Curve of Long-Range Percolation on Oriented Trees (`arXiv:2510.03922v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olivier Couronné, Sandro Gallo, and Leonardo T. Rolla, *"The critical curve of long-range percolation on oriented trees"* (`arXiv:2510.03922v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Lower bound in Theorem `thm:bounds` for general $l \ge 2$** (`multirange251208.tex`, Theorem `thm:bounds`, Section 1, line 222, and Section 2.2, lines 562–575):
   - **Compiled claim**: For any $d \ge 2$, $1 \le l < k < \infty$, and $p \in [0, 1/d^l]$, Theorem `thm:bounds` asserts
     $$\frac{1 - p d^l}{d^k(1 - p^{k-l+1})} \le q_c(p).$$
     In Section 2.2 (lines 562–568), this is derived from the step $\mathbb{P}(Y_{i-l} = 1 \mid Y_{i-k} = 1) \ge p^{k-l}$, obtained by opening short edges of length $l$ across a gap of length $k - l$.
   - **Note**: Opening short edges of length $l$ can bridge a gap of length $k - l$ only when $l \mid (k - l)$ (in which case $(k - l)/l$ short edges are needed, giving the exponent $(k - l)/l$ rather than $k - l$). When $l \ge 2$ and $l \nmid (k - l)$, no path of short edges connects depth $i - k$ to depth $i - l$. In particular, for $(d, l, k) = (2, 2, 3)$ and $p = 1/8 \in [0, 1/4]$, the claimed lower bound is
     $$\frac{1 - \frac{1}{8} \cdot 4}{8 \cdot \left(1 - \left(\frac{1}{8}\right)^2\right)} = \frac{4}{63} \approx 0.063492,$$
     whereas evaluating $\det(I/2 - Q(1/8, 19/300)) < 0$ shows $\rho_Q(1/8, 19/300) > 1/2$, so $\theta(1/8, 19/300) > 0$ and
     $$q_c\left(\frac{1}{8}\right) \le \frac{19}{300} \approx 0.063333 < \frac{4}{63}.$$
   - **Formalization**: The compiling counterexample on the genuine two-edge percolation carrier is proved in [`thm_bounds_lower_counterexample`](Papers/arxiv_2510_03922/TwoEdgeCounterexample.lean). When $l = 1$ (so $l \mid (k - 1)$ with $(k - 1)/1 = k - 1$), the lower bound holds verbatim and is proved in [`thm_bounds_lower_of_l_eq_one`](Papers/arxiv_2510_03922/TwoEdgeBounds.lean).

2. **All-$n > k$ quantifier in Section 3 assumption `\eqref{eq:assumption_conjecture}`** (`multirange251208.tex`, Section 3, lines 704–710):
   - **Compiled claim**: For fixed $d \ge 2$, $m = 2$, $l = 1$, and $k \ge 2$, the paper states verbatim (line 706) that there exists $C(k, d) > 0$ such that for all $p < \frac{1}{2d}$, $\frac{1}{2d^k} < q < \frac{2}{d^k}$, and **all** $n > k$,
     $$\mathbb{P}(Y_{n-k} = 1 \mid Y_{n-1} = 1) \le C(k, d) p.$$
   - **Note**: For any finite $n > k$ (in particular $n = k + 1$ on horizon $M = k + 1$), the conditional probability $\mathbb{P}_{p,q}(Y_{n-k}^{(M)} = 1 \mid Y_{n-1}^{(M)} = 1)$ remains bounded below by a positive function of $q$ alone as $p \to 0^+$: opening the two distinct length-$k$ edges from depth $1$ to depth $1 + k$ and from depth $k$ to depth $2k$ makes $Y_1^{(k+1)} = 1$ and $Y_k^{(k+1)} = 1$, so at $q = d^{-k} \in (\frac{1}{2d^k}, \frac{2}{d^k})$ we have
     $$r_{k+1}^{(k+1)}(p, q) \ge q^2 = d^{-2k} > 0$$
     for every $p \ge 0$, contradicting $\le C(k, d) p$ for sufficiently small $p > 0$ (and at $p = 0$ for all $n > k$). The Section 3 arguments (lines 734–785) only require this bound asymptotically for $n \ge N(p, q)$ (or for the Yaglom limit $r_{p, q} = \lim_{i \to \infty} r_i$) with $p > 0$.
   - **Formalization**: The literal line 706 statement [`AssumptionConjectureLiteral`](Papers/arxiv_2510_03922/CurveConvexity.lean) is disproved for every $d \ge 2$ and $k \ge 2$ in [`not_assumptionConjectureLiteral`](Papers/arxiv_2510_03922/CurveConvexity.lean). The repaired asymptotic formulation [`AssumptionConjecture`](Papers/arxiv_2510_03922/CurveConvexity.lean) (holding for $n \ge N(p, q)$ and $0 < p < \frac{1}{2d}$) drives the conditional derivative and non-concavity proofs ([`hasDerivWithinAt_qc_zero_of_assumption`](Papers/arxiv_2510_03922/CurveConvexity.lean), [`conjectureConvexity_of_assumption`](Papers/arxiv_2510_03922/CurveConvexity.lean)) and is proved unconditionally for $k = 2$ in [`assumptionConjecture_two`](Papers/arxiv_2510_03922/CurveConvexity.lean).

## Source & Attribution

- **Title**: *The critical curve of long-range percolation on oriented trees*
- **Author(s)**: Olivier Couronné, Sandro Gallo, Leonardo T. Rolla
- **Copyright**: Copyright © 2025 Olivier Couronné, Sandro Gallo, Leonardo T. Rolla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03922 (`arXiv:2510.03922v3`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, proposition, and corollary in Sections 1–3 of `arXiv:2510.03922v3` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- In Section 1 (`conj:convexity`) and Section 3 (`\eqref{eq:assumption_conjecture}`), the paper's unproved convexity conjecture and its supporting conditional-probability ansatz are stated as explicit `Prop` definitions (`ConjectureConvexity` and the asymptotic `AssumptionConjecture`), with both the conditional implication (`conjectureConvexity_of_assumption`) and the unconditional proofs for $k = 2$ (`assumptionConjecture_two`, `conjectureConvexity_two`) formalized.
- Numerical plot figures (`Figure 1` / `k2pdf` and `Figure 2` / `fig1.pdf`) are illustrative visualizations of Theorem `thm:multi-edges` and Theorem `thm:bounds` and contain no separate mathematical claims beyond those proved theorems.
- See `## Formalization Notes` for two mathematical discrepancies in `arXiv:2510.03922v3` (the general-$l$ lower bound in Theorem `thm:bounds` when $l \ge 2$ and $l \nmid (k - l)$, and the all-$n > k$ quantifier in line 706 `\eqref{eq:assumption_conjecture}`), each accompanied by a compiling counterexample on the genuine percolation carrier and its repaired formalization.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2510_03922.lean`](Papers/arxiv_2510_03922/) | Top-level public umbrella importing all 15 modules |
| [`Model.lean`](Papers/arxiv_2510_03922/Model.lean) | Oriented $d$-regular tree `TreeVertex d`, long-range edges `LongRangeEdge d k`, product Bernoulli measure `percMeasure`, percolation probability `theta`, `criticalSurface`, and two-edge curves `pc`, `qc` |
| [`MarkovMatrix.lean`](Papers/arxiv_2510_03922/MarkovMatrix.lean) | Window states `State km`, `NonzeroState km`, shift operator `shiftBoolVec`, full transition matrix `fullTransMatrix`, and reduced matrix `transMatrix` ($Q(\mathbf{p})$) |
| [`SpectralRadius.lean`](Papers/arxiv_2510_03922/SpectralRadius.lean) | Spectral radius `rhoQ`, Perron–Frobenius eigenvector & characteristic polynomial root (`rhoQ_isRoot_charpoly`), Gelfand growth rate, continuity (`continuous_rhoQ`), and primitivity (`transMatrix_isPrimitive`, `lemma:primitive`) |
| [`RayMarkovChain.lean`](Papers/arxiv_2510_03922/RayMarkovChain.lean) | Ray reachability `rayReachProb`, backward indicator chain `rayBackReach`, exact $(k_m - 1)$-step Markov chain law (`prob_rayWindow_eq`), and exponential decay rate (`tendsto_rayReachProb_rpow`, `lemma:utorho`) |
| [`SubcriticalExtinction.lean`](Papers/arxiv_2510_03922/SubcriticalExtinction.lean) | First-moment level bound and subcritical extinction (`theta_eq_zero_of_rhoQ_lt_inv_d`, `lemma:percu` subcritical case) |
| [`CriticalSurface.lean`](Papers/arxiv_2510_03922/CriticalSurface.lean) | Embedded Galton–Watson branching process construction and supercritical survival (`theta_pos_of_inv_d_lt_rhoQ`, `lemma:percu` supercritical case) |
| [`MultiEdgeTheorem.lean`](Papers/arxiv_2510_03922/MultiEdgeTheorem.lean) | Critical surface spectral radius characterization (`criticalSurface_subset_rhoQ_eq_inv_d`, `cor:rhocrit`), characteristic polynomial equation (`criticalSurface_subset_charpoly_zero`, `thm:multi-edges`), and $l=1, k=2$ rational relation (`p_eq_rational_on_criticalSurface_one_two`, `\eqref{eq:pcexplicit}`) |
| [`TwoEdgeRecursion.lean`](Papers/arxiv_2510_03922/TwoEdgeRecursion.lean) | Exact two-edge recursion (`rayReachProb_twoEdge_rec`, `\eqref{eq:rec}`), `\eqref{eq:upper3}` (`rayReachProb_twoEdge_ge`), `\eqref{eq:lower3}` (`rayReachProb_twoEdge_le_of_l_eq_one`), and general-$l$ bound `rayReachProb_twoEdge_le_general` |
| [`TwoEdgeBounds.lean`](Papers/arxiv_2510_03922/TwoEdgeBounds.lean) | Proposition `prop:easybounds`, Theorem `thm:bounds` (`thm_bounds_upper` for $1 \le l < k$, `thm_bounds_lower_of_l_eq_one` for $l = 1$), strict chord bound (`qc_gt_line` for all $1 \le l < k$), slope at $1/d$ (`hasDerivWithinAt_qc_inv_d`), and monotonicity in $k$ (`qc_strictAnti_in_k`) |
| [`TwoEdgeCounterexample.lean`](Papers/arxiv_2510_03922/TwoEdgeCounterexample.lean) | Counterexample (`thm_bounds_lower_counterexample`) showing `thm:bounds` lower bound fails at $(d, l, k) = (2, 2, 3), p = 1/8$ |
| [`CurveMonotonicity.lean`](Papers/arxiv_2510_03922/CurveMonotonicity.lean) | Supermultiplicative lower bound (`rhoQ_ge_twoEdge_supermult`), `pc_lt_inv_d_pow` & `qc_lt_inv_d_pow` (`lemma:sillybound`), and axis spectral radii (`rhoQ_twoEdge_q_zero`, `rhoQ_twoEdge_p_zero`, `lemma:pczero`) |
| [`CurveStrictMonotonicity.lean`](Papers/arxiv_2510_03922/CurveStrictMonotonicity.lean) | Strict monotonicity (`pc_strictAnti`, `qc_strictAnti`, `thm:curvemonot`) and continuity (`continuousOn_qc`, `continuousOn_pc`) |
| [`PrimitiveConvergence.lean`](Papers/arxiv_2510_03922/PrimitiveConvergence.lean) | Perron–Frobenius power convergence (`tendsto_primitive_pow_div_rpow`) and row-ratio convergence (`tendsto_primitive_row_ratio`) for primitive nonnegative matrices |
| [`YaglomLimit.lean`](Papers/arxiv_2510_03922/YaglomLimit.lean) | Conditional recursion (`rayReachProb_twoEdge_l_one_rec_cond`, `\eqref{eq:recursionci}`), Yaglom limit `yaglomLimit` & ratio `yaglomBackRatio`, convergence `tendsto_condBackReachProb`, `\eqref{eq:second_rec}` (`rayReachProb_twoEdge_l_one_eventually_between`), fixed-point identity `qc_eq_yaglomBackRatio`, and $k=2$ bound `yaglomBackRatio_two_le` |
| [`CurveConvexity.lean`](Papers/arxiv_2510_03922/CurveConvexity.lean) | Explicit curves `qc_one_two_eq` & `pc_one_two_eq` (`\eqref{eq:pcexplicit}`), disproof `not_assumptionConjectureLiteral`, repaired `AssumptionConjecture`, `ConjectureConvexity`, conditional derivative `hasDerivWithinAt_qc_zero_of_assumption`, `conjectureConvexity_of_assumption`, and unconditional $k=2$ `assumptionConjecture_two` & `conjectureConvexity_two` |

## Main Results Mapped to Source

| Source Location | Paper Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, eq. `\eqref{def:matrixQ}` | Transition matrix $Q(\mathbf{p})$ on $\{0,1\}^{k_m} \setminus \{\mathbf{0}\}$ | `transMatrix` |
| Section 1, `thm:multi-edges` | Critical surface lies in $\{\mathbf{p} : P_Q(1/d) = 0\}$ when $\gcd(k_1, \dots, k_m) = 1$ | `criticalSurface_subset_charpoly_zero` |
| Section 1, eq. `\eqref{eq:pcexplicit}` & line 176 | Explicit critical curves $p_c(q)$ and $q_c(p)$ for $m = 2, l = 1, k = 2$ | `pc_one_two_eq`, `twoEdgeProb_pc_one_two_mem_criticalSurface`, `p_eq_rational_on_criticalSurface_one_two`, `qc_one_two_eq` |
| Section 1, `prop:easybounds` | $\frac{1 - p d^l}{d^k} \le q_c(p) \le \frac{1 - p d^l}{(1 - p) d^k}$ | `prop_easybounds_lower`, `prop_easybounds_upper` |
| Section 1, `thm:bounds` | $\frac{1 - p d^l}{d^k(1 - p^{k-l+1})} \le q_c(p) \le \frac{1 - p d^l}{d^k - p d^l}$ | `thm_bounds_upper` ($1 \le l < k$), `thm_bounds_lower_of_l_eq_one` ($l = 1$), `thm_bounds_lower_counterexample` ($l = 2, k = 3$ counterexample) |
| Section 1, line 229 & line 265 | Curve lies strictly above line connecting $(d^{-l}, 0)$ and $(0, d^{-k})$; $q_c'(d^{-1}) = \frac{-d}{d^k - 1}$ ($l = 1$); $q_c$ strictly decreasing in $k$ | `qc_gt_line`, `hasDerivWithinAt_qc_inv_d`, `qc_strictAnti_in_k` |
| Section 1, `thm:curvemonot` & line 239 | $p_c$ and $q_c$ are continuous and strictly decreasing | `pc_strictAnti`, `qc_strictAnti`, `continuousOn_qc`, `continuousOn_pc` |
| Section 1, `conj:convexity` & line 252 | Non-concavity of $p \mapsto q_c(p)$ on $[0, \delta]$ ($\delta \le d^{-1}$) for $l = 1$ (unconditional for $k = 2$) | `ConjectureConvexity`, `conjectureConvexity_two` |
| Section 2.1, `lemma:utorho` | $\lim_{n \to \infty} u_n(\mathbf{p})^{1/n} = \rho_Q(\mathbf{p})$ | `tendsto_rayReachProb_rpow` |
| Section 2.1, `lemma:percu` | $\rho_Q(\mathbf{p}) < 1/d \implies \theta(\mathbf{p}) = 0$ and $\rho_Q(\mathbf{p}) > 1/d \implies \theta(\mathbf{p}) > 0$ | `theta_eq_zero_of_rhoQ_lt_inv_d`, `theta_pos_of_inv_d_lt_rhoQ` |
| Section 2.1, `cor:rhocrit` & `lemma:primitive` | Critical surface contained in $\{\rho_Q = 1/d\}$; $Q(\mathbf{p})$ primitive when $\gcd = 1$ and $\mathbf{p} \in (0, 1)^m$ | `criticalSurface_subset_rhoQ_eq_inv_d`, `transMatrix_isPrimitive` |
| Section 2.2, eqs. `\eqref{eq:rec}`, `\eqref{eq:upper3}`, `\eqref{eq:lower3}` | Two-edge recursion and upper/lower recursive bounds for $u_i$ | `rayReachProb_twoEdge_rec`, `rayReachProb_twoEdge_ge`, `rayReachProb_twoEdge_le_of_l_eq_one` |
| Section 2.3, `lemma:sillybound` & `lemma:pczero` | $p_c(q) < d^{-l}$ ($q > 0$), $q_c(p) < d^{-k}$ ($p > 0$), $\rho_Q(p, 0) = p^{1/l}$, $\rho_Q(0, q) = q^{1/k}$ | `pc_lt_inv_d_pow`, `qc_lt_inv_d_pow`, `rhoQ_twoEdge_q_zero`, `rhoQ_twoEdge_p_zero` |
| Section 3, eqs. `\eqref{eq:assumption_conjecture}`, `\eqref{eq:recursionci}`, `\eqref{eq:second_rec}` | Conditional recursion, Yaglom limit $\lambda$ and $r_{p, q}$, $q_c$ fixed-point equation, disproof of literal line 706, repaired ansatz, $q_c'(0) = -d^{1-k}$, and `conj:convexity` | `rayReachProb_twoEdge_l_one_rec_cond`, `yaglomLimit`, `yaglomBackRatio`, `tendsto_condBackReachProb`, `rayReachProb_twoEdge_l_one_eventually_between`, `qc_eq_yaglomBackRatio`, `yaglomBackRatio_two_eq`, `yaglomBackRatio_two_le`, `AssumptionConjectureLiteral`, `not_assumptionConjectureLiteral`, `AssumptionConjecture`, `assumptionConjecture_two`, `hasDerivWithinAt_qc_zero_of_assumption`, `conjectureConvexity_of_assumption` |
