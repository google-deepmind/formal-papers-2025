# A Combinatorial Perspective on the Kemeny Constant and More (`arXiv:2510.26207`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Luis Fredes and Jean-François Marckert, *A combinatorial perspective on the Kemeny constant and more* (`arXiv:2510.26207`, source: `Main.tex` and `courbe.png`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Recorded against the compiled text of Luis Fredes and Jean-François Marckert, *A combinatorial perspective on the Kemeny constant and more* (`arXiv:2510.26207`, `Main.tex`).

1. **Theorem 1.3 domain radius (`Main.tex`, lines 375–376)**:
   - *Printed statement*: Parts $(i)$ and $(ii)$ of Theorem 1.3 state the identity for $\mathbf{K}_u^{\ge 0}(x)$ on $\bar{B}(0, R_t)$.
   - *Correction*: Since $t = 0$ in Theorem 1.3, the convergence radius is $R_0$ ($\bar{B}(0, R_0)$), matching the proof at line 437. In general, $R_t$ agrees with $R_0$ for $t = 0$; [`kemenySeries_zero_eq_of_mem_closedBall`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) establishes the identity on `Metric.closedBall 0 (hittingClosedRadius hM hIrr)` (with `hittingClosedRadius hM hIrr ∈ (1, hittingOpenRadius hM hIrr)` uniform across `t = 0`), while [`kemenySeries_eq_of_mem_closedBall`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) treats general $t$.

2. **Strict degree equalities for $\mathbf{K}^{\ge 0}$, $\mathbf{K}^{\ge 1}$, and $\pi_v$ (`Main.tex`, lines 376, 380, 472, and 507)**:
   - *Printed statement*: Line 380 states that $\mathbf{K}^{\ge 0}(x)$ has degree $|V| - 1$ (likewise line 376 and line 507 for $\deg \mathbf{K}^{\ge 1} = |V|$), and line 472 states that $\deg \pi_v(x) = |V| - 1$.
   - *Correction*: For an irreducible stochastic matrix $\mathsf{M}$ on $V$, the exact upper bounds are $\deg \mathbf{K}^{\ge 0} \le |V| - 1$, $\deg \mathbf{K}^{\ge 1} \le |V|$, and $\deg \pi_v \le |V| - 1$ ([`natDegree_kemenyPoly_le`](Papers/arxiv_2510_26207/Defs.lean), [`natDegree_minorDetPoly_le`](Papers/arxiv_2510_26207/Defs.lean)), with $\deg \mathbf{K}^{\ge 0} = |V| - 1$ if and only if $\det \mathsf{M} \ne 0$ ([`natDegree_kemenyPoly_eq_iff`](Papers/arxiv_2510_26207/Defs.lean)).
   - *Counterexamples*:
     - [`counterexample_kemenyPoly_natDegree_lt`](Papers/arxiv_2510_26207/Example.lean): for the irreducible `2 × 2` uniform matrix $\mathsf{M} = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$, `kemenyPoly M = 1` has degree `0 < 1 = |V| - 1`, and `X * kemenyPoly M` has degree `1 < 2 = |V|`.
     - [`counterexample_minorDetPoly_natDegree_lt`](Papers/arxiv_2510_26207/Example.lean): for the irreducible `2 × 2` matrix $\mathsf{M} = \begin{pmatrix} 0 & 1 \\ 1/2 & 1/2 \end{pmatrix}$, deleting row and column `1` leaves `M 0 0 = 0`, so `minorDetPoly M 1 = 1` has degree `0 < 1 = |V| - 1`.

3. **Missing partition sum $\mathbf{Z}$ in equation (1.18) (`Main.tex`, line 454)**:
   - *Printed statement*: Evaluating equation (1.17) at $t = 1$, line 454 writes $\sum_m m K_m^{\ge 1} = \mathbb{E}_u(\tau_X^{\ge 1}) + \sum_{v \in V} \sum_{s=1}^{|V|-1} \frac{\pi_v^{(s)}(0)}{(s-1)!}$.
   - *Correction*: In equation (1.17), $\sum_{s=0}^{|V|-1} \pi_v^{(s)}(0) / s! = \pi_v(1) = \pi_v = \mathbf{Z} \rho_v$, not $\rho_v$. Thus the first term is $Q^{\ge 1}(u) = \mathbf{Z}\,\mathbb{E}_u(\tau_X^{\ge 1})$ rather than $\mathbb{E}_u(\tau_X^{\ge 1})$ ([`sum_mul_kemenyCoeff_one_eq`](Papers/arxiv_2510_26207/FunctionalKemeny.lean)). Since $\pi_v$ is only unique up to positive scaling, $\mathbf{Z} = \sum_{v \in V} \pi_v$ need not equal $1$ (and depends on $\mathsf{M}$).
   - *Counterexample*: [`counterexample_eq_geid3_missing_Z`](Papers/arxiv_2510_26207/Example.lean) verifies on $\mathsf{M} = \begin{pmatrix} 0 & 1 \\ 1/2 & 1/2 \end{pmatrix}$ ($\mathbf{Z} = 3/2$) that the left-hand side strictly differs from the printed right-hand side omitting $\mathbf{Z}$.

4. **Missing outer sum $\sum_{v \in V}$ in the Leibniz identity (`Main.tex`, line 493)**:
   - *Printed statement*: Differentiating equation (1.6), line 493 writes $\mathbf{K}^{\ge 1,(n)}(1) = \sum_{s=0}^n \binom{n}{s} \mathsf{G}_{u,v}^{\ge 1,(s)}(1) \pi_v^{(n-s)}(1)$ without summing over $v \in V$ (the sum $\sum_{v \in V}$ immediately reappears in equation (2.4) at line 498).
   - *Correction*: The formalization restores the sum over $v \in V$ in [`iteratedDeriv_kemenySeries_one_eq_leibniz`](Papers/arxiv_2510_26207/RecursionAndMoments.lean).

5. **Claimed $u$-independence for $n \ge |V| + 1$ (`Main.tex`, lines 509–511)**:
   - *Printed statement*: For $n \ge |V| + 1$, lines 509–511 display $\sum_{v \in V} \frac{\mathbb{E}_u(\mathsf{Fac}_n(\tau_v^{\ge 1}))}{n!} \pi_v^{(0)}(1) = \mathbf{Z}\,\mathbb{E}_u(\frac{\mathsf{Fac}_n(\tau_X^{\ge 1})}{n!}) = -\sum_{s=1}^{|V|-1} \sum_{v \in V} \frac{\mathbb{E}_u(\mathsf{Fac}_{n-s}(\tau_v^{\ge 1}))}{(n-s)!} \frac{\pi_v^{(s)}(1)}{s!}$ and remark *"and again, this does not depend on $u$"*.
   - *Correction*: While the algebraic equality holds for every fixed $u \in V$ ([`sum_descFactorial_hittingLaw_eq_neg_sum`](Papers/arxiv_2510_26207/RecursionAndMoments.lean)), the common value of both sides generally depends on $u$ once $n \ge 2$ (and in particular for $n \ge |V| + 1$). Indeed, at $|V| = 2$ and $n = 3$, the right-hand side reduces to $-\sum_{v \in V} \frac{\mathbb{E}_u(\mathsf{Fac}_2(\tau_v^{\ge 1}))}{2!} \pi_v'(1)$, which depends on $u$ via second factorial hitting moments.
   - *Counterexample*: [`counterexample_higher_degree_u_dependent`](Papers/arxiv_2510_26207/Example.lean) proves on $\mathsf{M} = \begin{pmatrix} 0 & 1 \\ 1/2 & 1/2 \end{pmatrix}$ at $n = 3 = |V| + 1$ that the left-hand side at $u = 0$ differs from its value at $u = 1$ (specifically `2` versus `1`).

6. **Domain boundary guards in Corollary 2.5 and Corollary 2.9 (`Main.tex`, lines 539, 553–556, and 578–580)**:
   - *Printed statement*: Corollary 2.5 states both formulas on $B(0, R_1)$ without excluding zeros of $\det(\mathrm{Id}_d - x\mathsf{M})$ outside $B(0, 1)$ (note $R_1 > 1$ can exceed $1$, while $(\mathrm{Id}_d - x\mathsf{M})^{-1}$ has a pole at $x = 1$), and Corollary 2.9 divides by $x$ without requiring $x \ne 0$ (or writing the cleared form $x \frac{d}{dx}\det(\mathrm{Id}_d - x\mathsf{M}) = -\sum_v \mathbb{E}_v(x^{\tau_v^{\ge 1}})\pi_v(x)$).
   - *Correction*: In [`TabooDeterminants.lean`](Papers/arxiv_2510_26207/TabooDeterminants.lean), the resolvent-matrix formulas of Corollary 2.5 are proved on `Metric.ball 0 1` ([`hittingPgf_self_eq_one_sub_inv_diag_of_norm_lt_one`](Papers/arxiv_2510_26207/TabooDeterminants.lean), [`inv_one_sub_smul_eq_hittingPgf_div_of_norm_lt_one`](Papers/arxiv_2510_26207/TabooDeterminants.lean)) and on `Metric.ball 0 (hittingOpenRadius hM hIrr)` under `det ≠ 0` ([`hittingPgf_self_eq_one_sub_inv_diag`](Papers/arxiv_2510_26207/TabooDeterminants.lean), [`inv_one_sub_smul_eq_hittingPgf_div`](Papers/arxiv_2510_26207/TabooDeterminants.lean)), while Corollary 2.9 is proved in both cleared form for all `x ∈ B(0, R_open)` ([`mul_deriv_det_one_sub_smul_eq`](Papers/arxiv_2510_26207/TabooDeterminants.lean)) and divided form for `x ≠ 0` ([`deriv_det_one_sub_smul_eq`](Papers/arxiv_2510_26207/TabooDeterminants.lean)).

7. **Sign typo in the `(3, 4)` entry of $G^{\ge 0}(x)$ (`Main.tex`, lines 733–734)**:
   - *Printed statement*: In Section 3, the `(3, 4)` entry (0-indexed `(2, 3)`) of $G^{\ge 0}(x)$ is printed as $\frac{(-31x^2 - 69x - 36)x}{5x^3 + 69x^2 - 432x + 432}$.
   - *Correction*: Direct expansion of the `(2, 3)` entry of $\mathrm{Adj}(\mathrm{Id}_4 - x\mathsf{M}) / \pi_3(x)$ gives $\frac{x(-31x^2 + 69x + 36)}{5x^3 + 69x^2 - 432x + 432}$ ([`exampleMatrix_hittingPgf_2_3_repaired`](Papers/arxiv_2510_26207/Example.lean); note also that at $x = 1$ a stochastic transition matrix must satisfy $G^{\ge 0}_{2,3}(1) = 1$, whereas $\frac{-31 - 69 - 36}{5 + 69 - 432 + 432} = -\frac{136}{74} \ne 1$ while $\frac{-31 + 69 + 36}{74} = 1$).
   - *Counterexample*: [`counterexample_exampleMatrix_G34_sign`](Papers/arxiv_2510_26207/Example.lean) proves at $x = 1/2 \in B(0, 1)$ that `hittingPgf isStochasticMatrix_exampleMatrix 0 2 3 (1 / 2)` (`251 / 1871`) is not equal to the printed formula (`-313 / 1871`).

## Source & Attribution

- **Title**: *A combinatorial perspective on the Kemeny constant and more*
- **Author(s)**: Luis Fredes, Jean-François Marckert
- **Copyright**: Copyright © 2025 Luis Fredes, Jean-François Marckert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26207 (`arXiv:2510.26207v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- All compiled mathematical definitions, propositions, lemmas, corollaries, theorems, remarks, and the worked example in `Main.tex` (Sections 1–3) and `courbe.png` are proved inside `namespace Papers.arxiv_2510_26207` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`IsStochasticMatrix`, `Matrix.IsIrreducible`, `markovChainLaw`, `hittingAfter`, `complexPgf`, `Matrix.fderiv_det_apply_adjugate`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- No axioms, `megatheorem`s, or unproved conjecture hypotheses are used.
- Minor source discrepancies in `Main.tex` (e.g., $\bar{B}(0, R_0)$ vs $\bar{B}(0, R_t)$, polynomial degree inequalities vs strict equalities when $\det \mathsf{M} = 0$ or minor terms cancel, the partition-sum factor $\mathbf{Z}$ in `(1.18)`, non-independence of starting state $u$ for $n \ge |V| + 1$, and a sign typo in the `(3, 4)` entry of $G^{\ge 0}(x)$ in Section 3) are repaired cleanly in the theorems and documented with compiling counterexamples in `## Formalization Notes`.

## Module Architecture

| Module | File | Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2510_26207.lean`](Papers/arxiv_2510_26207/) | Re-exports all seven modules |
| Core definitions & setup | [`Defs.lean`](Papers/arxiv_2510_26207/Defs.lean) | `transitionKernel`, irreducibility bridge, $\pi_v(x)$, adjugate invariant measure $\pi_v$ & positivity on $[0, 1]$, `kemenyPoly`, $\tau_v^{\ge t}$, `hittingPgf`, `meanHittingTimeReal`, `kemenyWeightedSum`, `kemenySeries` |
| Analyticity & Lemma 1.6 | [`AnalyticRadius.lean`](Papers/arxiv_2510_26207/AnalyticRadius.lean) | Footnote 1 exponential tail decay and convergence radius $R > 1$, Markov shift for hitting laws, Neumann series on $B(0, 1)$, Lemma 1.6, and $C_{\mathrm{Geo}(x)}$ on $[0, 1)$ |
| Functional Kemeny & Prop. 1.1 | [`FunctionalKemeny.lean`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) | Theorem 1.3, Corollary 1.5, deterministic radius dichotomy (Remark 1.4), coefficient extraction (`(1.14)`, repaired `(1.18)`), Proposition 1.1, and Corollary 1.2 |
| Recursion, moments & variance | [`RecursionAndMoments.lean`](Papers/arxiv_2510_26207/RecursionAndMoments.lean) | Corollary 2.1, Section 2.1 linear recursion (Lemma 2.2), falling factorial moments (`(2.2)`), repaired Leibniz rule and Corollary 2.3, higher-degree identity ($n \ge |V| + 1$), and variance spread (Remark 2.4, `(2.6)`) |
| Taboo matrices & tilted kernels | [`TabooDeterminants.lean`](Papers/arxiv_2510_26207/TabooDeterminants.lean) | Taboo matrix $\mathsf{M}^{\star v}$, `(2.7)`–Corollary 2.5, resolvent matrix `(2.11)`, Corollary 2.6, Jacobi derivative (Corollary 2.9), Kac's identity (Corollary 2.10), and Proposition 2.11 |
| Eigenvalue representation | [`Eigenvalues.lean`](Papers/arxiv_2510_26207/Eigenvalues.lean) | Characteristic polynomial factorization, simplicity of eigenvalue `1`, `(2.14)`, Lemma 2.13, and Proposition 2.12 |
| Worked example & formalization notes | [`Example.lean`](Papers/arxiv_2510_26207/Example.lean) | Section 3 `4 × 4` chain, `courbe.png` sign separation, variance non-constancy, joint non-vacuity witness, and 5 formalization notes counterexamples |

## Key Formalized Results

| Paper Reference | Main Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Invariant measure `(1.1)` | `adjugate_one_sub_eq_stationaryDetMeasure`, `stationaryDetProb_pos`, `isStationaryMeasure_stationaryDetProb` | [`Defs.lean`](Papers/arxiv_2510_26207/Defs.lean) |
| Proposition 1.1 & Corollary 1.2 | `kemenyWeightedSum_one_eq_const`, `stationaryHittingMean_one_eq_const`, `kemenyWeightedSum_eq_mul_add_zero`, `integral_hittingAfter_indep_stationary_eq_const` | [`FunctionalKemeny.lean`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) |
| Theorem 1.3 & Corollary 1.5 | `kemenySeries_zero_eq_kemenyPoly`, `kemenySeries_zero_eq_of_mem_closedBall`, `kemenySeries_eq_pow_mul_kemenyPoly`, `kemenySeries_eq_of_mem_closedBall` | [`FunctionalKemeny.lean`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) |
| Remark 1.4 & Footnote 2 | `IsDeterministicMatrix`, `forall_hittingLaw_one_finite_support_iff_isDeterministicMatrix`, `forall_summable_hittingLaw_one_iff_isDeterministicMatrix`, `exists_fin_two_kemenyPoly_entire_not_summable_hittingLaw` | [`FunctionalKemeny.lean`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) |
| Lemma 1.6 (`(1.10)`) | `inv_one_sub_smul_eq_hittingPgf_mul_diag`, `hittingPgf_mul_minorDetC_div_det_eq_inv` | [`AnalyticRadius.lean`](Papers/arxiv_2510_26207/AnalyticRadius.lean) |
| Sec. 1.4 coefficients (`(1.14)`) & `(1.18)` | `kemenyCoeff_eq_kemenyPoly_coeff`, `kemenyCoeff_eq_zero_of_add_card_le`, `sum_mul_kemenyCoeff_one_eq` | [`FunctionalKemeny.lean`](Papers/arxiv_2510_26207/FunctionalKemeny.lean) |
| Corollary 2.1 & Lemma 2.2 | `hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius`, `hittingLaw_zero_eq_neg_sum_recursion` | [`RecursionAndMoments.lean`](Papers/arxiv_2510_26207/RecursionAndMoments.lean) |
| Moments `(2.2)`, Corollary 2.3, $n \ge \lvert V \rvert + 1$ | `iteratedDeriv_hittingPgf_eq_integral_descFactorial`, `iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq`, `sum_descFactorial_hittingLaw_eq_neg_sum` | [`RecursionAndMoments.lean`](Papers/arxiv_2510_26207/RecursionAndMoments.lean) |
| Remark 2.4 (`(2.6)`) | `exists_const_stationaryHittingVar_add`, `sup_stationaryHittingVar_sub_inf_eq`, `stationaryHittingVar_exampleMatrix_ne` | [`RecursionAndMoments.lean`](Papers/arxiv_2510_26207/RecursionAndMoments.lean), [`Example.lean`](Papers/arxiv_2510_26207/Example.lean) |
| Taboo identities `(2.7)`–Corollary 2.6 | `hittingPgf_eq_pow_mul_inv_zeroColMatrix`, `hittingPgf_zero_eq_self_sub_add_inv_zeroColMatrix_mul`, `inv_one_sub_smul_eq_hittingPgf_div`, `sum_hittingPgf_div_one_sub_hittingPgf_self_eq_inv_hittingOpenRadius` | [`TabooDeterminants.lean`](Papers/arxiv_2510_26207/TabooDeterminants.lean) |
| Corollaries 2.9 & 2.10 | `deriv_det_one_sub_smul_eq`, `stationaryDetProb_eq_inv_meanHittingTimeReal` | [`TabooDeterminants.lean`](Papers/arxiv_2510_26207/TabooDeterminants.lean) |
| Proposition 2.11 | `minorDet_pos_of_mem_Icc`, `minorDet_pos_of_mem_Ioo_via_tiltedMatrix`, `tiltedDetProb`, `integral_pow_hittingAfter_indep_tiltedDetProb_eq_const` | [`Defs.lean`](Papers/arxiv_2510_26207/Defs.lean), [`TabooDeterminants.lean`](Papers/arxiv_2510_26207/TabooDeterminants.lean) |
| Proposition 2.12 & Lemma 2.13 | `exists_eigenvalueEnum_zero_eq_one`, `prod_one_sub_eigenvalue_eq_detPartitionSum`, `iteratedDeriv_two_det_one_sub_smul_one_eq`, `kemenyConstant_eq_one_add_sum_inv_one_sub_eigenvalue` | [`Eigenvalues.lean`](Papers/arxiv_2510_26207/Eigenvalues.lean) |
| Section 3 example & Figure `courbe.png` | `exampleMatrix`, `stationaryDetProb_exampleMatrix`, `det_one_sub_smul_exampleMatrix`, `exampleMatrix_hittingPgf_all_entries`, `minorDet_exampleMatrix_sign_separation`, `joint_nonvacuity_exampleMatrix` | [`Example.lean`](Papers/arxiv_2510_26207/Example.lean) |
