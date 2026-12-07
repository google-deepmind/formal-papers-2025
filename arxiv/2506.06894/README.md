# Formalization of `arXiv:2506.06894v1` (Abdesselam)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Abdelmalek Abdesselam, *Proof of a conjecture by Starr and
log-concavity for random commuting permutations* (`arXiv:2506.06894v1`,
`BivariateAsymptoticsV1.tex`).

## Formalization Notes

This document records verified statement discrepancies between the compiled preprint
`BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`: Abdelmalek
Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting permutations*)
and the Lean 4 formalization in `Papers.arxiv_2506_06894`, together with formal counterexamples
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies and Formal Counterexamples

1. **Exponent and $(\ln 2)$ coefficient in Theorem 1.3 (`\label{mainthm3}`, `BivariateAsymptoticsV1.tex:115`) and Section 1.2 (`\label{constdefsec}`, `BivariateAsymptoticsV1.tex:266--269`)**
   - **Printed text**: Line 115 prints $\mathscr{E}_3(u) := J_1 u + J_{2,\mathrm{log}}\, u^2 \ln u + J_2 u$ (linear final term $+ J_2 u$), and lines 266--269 define $J_2$ with numerator term $-2(\ln 2)\zeta(-1)\zeta(0)\zeta(3)$ inside the bracket.
   - **Amended form**: Line 115 should read $+ J_2 u^2$, matching the Section 5 asymptotic iteration $v_n = 2 u_n$ where $v_n^2 \ln v_n = 4 u_n^2 (\ln 2 + \ln u_n)$ produces $-4(\ln 2)\zeta(-1)\zeta(0)\zeta(3)$ in the numerator of $J_2$. The amended constant is `Papers.arxiv_2506_06894.constJ2`, the literally printed constant is `Papers.arxiv_2506_06894.constJ2Printed`, and `Papers.arxiv_2506_06894.starrCorrThree` uses the repaired expression.
   - **Formal counterexamples (retaining all Theorem 1.3 hypotheses $s \in (0, 1)$, $k_n \sim s n^{2/3}$, plus standing non-vacuity via `Papers.arxiv_2506_06894.canonicalOrbitSeq` and `Papers.arxiv_2506_06894.nonvacuity_mainTheorems_and_logConcavity`)**:
     - `Papers.arxiv_2506_06894.constJ2_lt_constJ2Printed`, `Papers.arxiv_2506_06894.constJ2Printed_neg`, and `Papers.arxiv_2506_06894.constJ2_neg` (`LogConcavity.lean`) prove $J_2 < J_{2,\mathrm{printed}} < 0$ via the exact functional-equation identity `Papers.arxiv_2506_06894.deriv_realZeta_neg_one`.
     - `Papers.arxiv_2506_06894.not_isEquivalent_starrThree_printed_linear` (`LogConcavity.lean`) disproves Theorem 1.3 with $+ J_2 u^2$ replaced by $+ c u$ for every $c < 0$ (covering both $c = J_2$ and $c = J_{2,\mathrm{printed}}$).
     - `Papers.arxiv_2506_06894.not_isEquivalent_starrThree_printed_constJ2Printed` (`LogConcavity.lean`) disproves Theorem 1.3 with $+ J_{2,\mathrm{printed}}\, u^2$ even after restoring the quadratic exponent $u^2$.
   - **Formalized statement**: `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrThree` (`MainTheorems.lean`) establishes Theorem 1.3 with `starrCorrThree`.

2. **Branch domain condition in Proposition 2.1 (`\label{Zmprop}`, `BivariateAsymptoticsV1.tex:568`)**
   - **Printed text**: Line 568 introduces the formulas for $\mathscr{C}_{a,1}^{[\ell]}$ and $\mathscr{C}_{a,0}^{[\ell]}$ with the condition "If $a \in \mathbb{N} \cup S_{\ell,m}$" instead of "If $a \in \mathbb{N} \cap S_{\ell,m}$" (as used in the proof at line 610).
   - **Amended form**: The branch applies to $a \in \mathbb{N} \cap S_{\ell,m}$ (`Papers.arxiv_2506_06894.staircaseZCoeff` and `Papers.arxiv_2506_06894.multiZCoeff_staircaseAlpha_eq` in `StaircaseZ.lean`).
   - **Formal counterexample**: `Papers.arxiv_2506_06894.staircaseZCoeff_two_two_zero_one_ne_printed_cup` (`LogConcavity.lean`) shows at $(\ell, m, a, b) = (2, 2, 0, 1)$, where $0 \in \mathbb{N} \setminus S_{2,2}$, that $\mathscr{C}_{0,1}^{[2]}(2, 1) = 0$ whereas the printed expression evaluates to $1 / 24$.

3. **Missing $(-1)^a / a!$ prefactor in Proposition 2.1 (`\label{Zmprop}`, `BivariateAsymptoticsV1.tex:578`)**
   - **Printed text**: Line 578 omits the prefactor $\frac{(-1)^a}{a!}$ in front of the $\zeta'$ sum $\sum_{\substack{j=1 \\ j \neq a+m+1}}^\ell \zeta'(-a-m+j) \prod_{\substack{r=1 \\ r \notin \{a+m+1, j\}}}^\ell \zeta(-a-m+r)$ in $\mathscr{C}_{a,0}^{[\ell]}$ for $a \in \mathbb{N} \cap S_{\ell,m}$.
   - **Amended form**: The prefactor $\frac{(-1)^a}{a!}$ multiplies both terms inside $\mathscr{C}_{a,0}^{[\ell]}$ (`Papers.arxiv_2506_06894.staircaseZCoeff`, `Papers.arxiv_2506_06894.multiZCoeff_staircaseAlpha_eq`, and `Papers.arxiv_2506_06894.ofReal_staircaseZCoeff` in `StaircaseZ.lean`).
   - **Formal counterexample**: `Papers.arxiv_2506_06894.staircaseZCoeff_two_zero_one_zero_ne_printed` (`StaircaseZ.lean`) proves at $(\ell, m, a, b) = (2, 0, 1, 0)$ (where $1 \in \mathbb{N} \cap S_{2,0}$) that $\mathscr{C}_{1,0}^{[2]}(0, -1) = \frac{1}{2} + \frac{1}{2}\ln(2\pi)$, differing from the printed value $\frac{1}{2} - \frac{1}{2}\ln(2\pi)$.

4. **Spurious factor of $2$ in the minor-patch lower bound (`BivariateAsymptoticsV1.tex:1023`)**
   - **Printed text**: Line 1023 states $\mathrm{Re}\,Q_n(\theta, \omega) \ge 2\rho_n\,\mathrm{Re}\,W_n(\theta, \omega)$, whereas $\mathrm{Re}(1 - e^{iu}) = 2\sin^2(u/2)$ already accounts for the factor $2$ from line 901.
   - **Amended form**: The valid inequality is $\mathrm{Re}\,Q_n(\theta, \omega) \ge \rho_n\,\mathrm{Re}\,W_n(\theta, \omega)$ (`Papers.arxiv_2506_06894.re_saddleQ_ge_minorSeriesW` in `SaddlePatchBounds.lean`), which still yields the minor-patch exponential decay bound with $\eta_{\mathrm{min}} < \bigl(1 - \frac{1}{\sqrt{2}}\bigr) \frac{[(\ell-1)s]^{\ell-1}}{\mathcal{K}_\ell}$.
   - **Formal counterexample**: `Papers.arxiv_2506_06894.not_two_mul_minorSeriesW_le_re_saddleQ` (`SaddlePatchBounds.lean`) refutes $2\rho\,\mathrm{Re}\,W(t, \theta, \omega) \le \mathrm{Re}\,Q_{n,k}^{[2]}(t, \rho, \theta, \omega)$ at $\ell = 2, t = 1, \rho = 1, \theta = 0, \omega = 5\pi/6$ for all $n, k \in \mathbb{N}$.

5. **Missing absolute value and numerator factor $c$ in Section 3.2 minor-patch Case 1 (`BivariateAsymptoticsV1.tex:1079, 1092`)**
   - **Printed text**: Line 1079 prints $\mathrm{Re}\,W_n(\theta, \omega) \ge (e^{t_n} - 1)^{-1} - \frac{1}{2} - \frac{e^{t_n}\sin\theta}{Y_n(\theta)}$ (omitting $|\cdot|$ around $\sin\theta$), and line 1092 prints $f'(\theta) = \frac{\cos\theta - 1}{(c - \cos\theta)^2}$ for $f(\theta) = \frac{\sin\theta}{c - \cos\theta}$ (omitting $c$ in $c\cos\theta - 1$).
   - **Amended form**: Line 1079 requires $|\sin\theta|$ and line 1092 requires $(c\cos\theta - 1) / (c - \cos\theta)^2$; `Papers.arxiv_2506_06894.abs_sin_div_sub_cos_le` and `Papers.arxiv_2506_06894.re_minorSeriesW_ge_case1` (`SaddlePatchBounds.lean`) establish the intended Case 1 lower bound directly via $(c - \cos\theta)^2 - (c^2 - 1)\sin^2\theta = (c\cos\theta - 1)^2 \ge 0$.
   - **Formal counterexamples**:
     - `Papers.arxiv_2506_06894.not_minorSeriesW_re_ge_printed_line1079` (`LogConcavity.lean`) refutes the line 1079 inequality at $(t, \theta, \omega) = (1, -\pi/2, 2\pi/3) \in \mathcal{D}_{\mathrm{min}}(1)$ satisfying Case 1's assumption $|\omega| > \pi / 2$.
     - `Papers.arxiv_2506_06894.deriv_sin_div_sub_cos_ne_printed_line1092` (`LogConcavity.lean`) proves at $c = 2 > 1, \theta = 0$ that $f'(0) = 1 \neq 0$.

### Notation and Proof-Structure Notes

- **Sign exponent in $D_p$ (`\label{constdefsec}`, `BivariateAsymptoticsV1.tex:215`)**: Prints $(-1)^{\sum_{j \ge 1} m_j}$ while the summation variable is $\mathbf{m} = (m_j)_{j \ge 2}$; `Papers.arxiv_2506_06894.constD` (`Defs.lean`) sums over $j \ge 2$, matching Lagrange--Bürmann reversion (`Papers.arxiv_2506_06894.coeff_substInvOfIsUnit_constC` in `ReversionFormula.lean`).
- **Proof-text typographical notes**: In the 3rd case of the proof of Proposition 2.1 (`BivariateAsymptoticsV1.tex:638`), the tuple `(0, 1)` is repeated where the second subcase computes $(p, k_{a+m+1}) = (1, 0)$. In Section 4 (`BivariateAsymptoticsV1.tex:1359`), the series for $f^{-1}$ prints $t + b_2 t + b_3 t^3 + \cdots$ instead of $t + b_2 t^2 + b_3 t^3 + \cdots$. In Section 5 (`BivariateAsymptoticsV1.tex:1498`), the intermediate reciprocal factor for $\ell = 2$ prints $1 + \frac{\zeta(0)}{\zeta(2)} t + o(t)$ instead of $1 - \frac{\zeta(0)}{\zeta(2)} t + o(t)$ before line 1499 returns to the exact simplified expression.
- **Section 6 log-concavity proof gap (`BivariateAsymptoticsV1.tex:1606--1615`)**: Applying Theorems 1.1--1.3 separately at $k_n - 1$, $k_n$, and $k_n + 1$ leaves $o(1)$ relative errors whose difference is not guaranteed to be $o\bigl(n^{-(\ell-1)/\ell}\bigr)$. The formalization proves the Section 6 finite-difference asymptotics (`FiniteDifferences.lean`) and closes the proof of Corollary 1.4 rigorously via a common-contour saddle-point analysis (`ContourLogConcavity.lean` and `LogConcavity.lean`).

## Source & Attribution

- **Title**: *Proof of a conjecture by Starr and log-concavity for random commuting permutations*
- **Author(s)**: Abdelmalek Abdesselam
- **Copyright**: Copyright © 2025 Abdelmalek Abdesselam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06894 (`arXiv:2506.06894v1`, formalized from version `arXiv:2506.06894v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries of
`arXiv:2506.06894v1` are formalized in `Papers.arxiv_2506_06894` strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external
oracles. Every declaration uses canonical shared mathematical carriers:

- Commuting permutation tuples and joint orbit counts `Equiv.Perm.IsCommutingTuple`,
  `Equiv.Perm.jointOrbitCount`, and `Equiv.Perm.commutingOrbitCount` (`PaperLib.Combinatorics.Enumerative.CommutingPermutations`),
- All-orders asymptotic Poincaré expansions and composition/reversion calculus
  `Asymptotics.HasAllOrdersPoincareExpansion` (`PaperLib.Analysis.Asymptotics.PoincareScale` and
  `PaperLib.Analysis.Asymptotics.PoincareComposition`).

Several minor typographical statement discrepancies in `arXiv:2506.06894v1` (most notably the
exponent $+ J_2 u^2$ and coefficient $-4(\ln 2)$ in Theorem 1.3 and $J_2$, the intersection
condition $a \in \mathbb{N} \cap S_{\ell,m}$ and prefactor $(-1)^a/a!$ in Proposition 2.1, and
Section 3.2 minor-patch inequalities) are documented in `## Formalization Notes` together with formal
counterexamples under standard Lean axioms, and repaired in the formalized definitions and
theorems. In addition, Section 6's proof of Corollary 1.4 cannot deduce the
$n^{-(\ell-1)/\ell}$ gap directly from Theorems 1.1--1.3 applied separately at $k_n \mp 1$
because of $o(1)$ relative errors; the formalization pairs the Section 6 finite-difference
estimates (`FiniteDifferences.lean`) with a common-contour saddle-point comparison at $(t_n,
\rho_n)$ (`ContourLogConcavity.lean`) to close the proof unconditionally.

## Module Architecture

- **Root export**: `Papers/arxiv_2506_06894.lean` re-exports all 14 paper modules in
  `Papers.arxiv_2506_06894`.
- **Supporting library leaves**:
  - `PaperLib/Combinatorics/Enumerative/CommutingPermutations.lean`: commuting $\ell$-tuples in
    $\mathfrak{S}_n$, joint orbit partitions, $A(\ell, n, k)$, and the Bryan--Fulman bivariate
    generating-function identity.
  - `PaperLib/Analysis/Asymptotics/PoincareComposition.lean`: all-orders Poincaré expansions for
    sums, products, powers, formal power series substitution, reciprocals, logarithms, and
    de Bruijn's asymptotic compositional reversion theorem.
- **Paper modules (`Papers/arxiv_2506_06894/`)**:
  - `Defs.lean`: `realZeta`, `zetaProdConst` ($\mathcal{K}_\ell$), `starrMainTerm`
    ($\mathscr{S}_\ell$), constants $A_j, B_j, C_j, D_p, E_j, F_j, G_j, H_j$, $I_{1,\mathrm{log}},
    I_1$, $J_1, J_{2,\mathrm{log}}, J_2$, `starrCorrHigh`, `starrCorrTwo`, `starrCorrThree`,
    `multiZ`, `staircaseZ`, `multiZCoeff`, generating series, and saddle auxiliary functions.
  - `MellinZeta.lean`: absolute convergence, Taylor coefficients of `shiftedMulGamma` /
    `shiftedMulZeta`, Mellin--Barnes integral representation, vertical contour shift, and Theorem 1.5
    (`\label{mainthm4}`, `multiZ_asymptotic_expansion`).
  - `StaircaseZ.lean`: positivity and $e^{-t}$ decay of $Z_m^{[\ell]}(t)$, Proposition 2.1 coefficient evaluation and small-$t$ asymptotic expansion
    (`staircaseZ_asymptotic_expansion`), plus counterexample for line 578.
  - `LogConvexity.lean`: termwise derivative recurrence and real-analyticity of $Z_m^{[\ell]}$,
    Lemma 2.4 (`\label{convexlem}`, `staircaseZ_sq_lt`), monotonicity and diffeomorphism setup for
    $h_\ell$, contour maximum modulus $\mathscr{M}_\ell(t, \rho)$, and double Cauchy contour
    representation of $A(\ell, n, k)/n!$.
  - `StaircaseExpansions.lean`: specializations to $Z_\ell^{[\ell]}$, $Z_{\ell-1}^{[\ell]}$,
    $Z_{\ell+1}^{[\ell]}$, $Z_{\ell+2}^{[\ell]}$, and all-orders Poincaré expansions of $U_\ell$,
    $V_\ell$, and $h_\ell$ ($\ell \ge 4$).
  - `ReversionFormula.lean`: Lagrange--Bürmann reversion formula identifying
    $\bigl(\sum_{j\ge 1} C_j t^j\bigr)^{\langle -1 \rangle} = \sum_{p\ge 1} D_p v^p$
    (`coeff_substInvOfIsUnit_constC`, `substInvOfIsUnit_constC`).
  - `SaddleParams.lean`: inverse diffeomorphism $h_\ell^{-1} : (0, \ell - 1) \to (0, \infty)$,
    optimal saddle parameters $t_n, \rho_n, \lambda_n, \mu_n$, simplified $\ln\mathscr{M}_\ell$
    identity, and leading asymptotics.
  - `SaddlePatchBounds.lean`: major/minor patch decomposition, Section 3.1 positive-definite
    quadratic bound, Section 3.2 minor-patch bounds, minor-patch exponential decay,
    and counterexample `not_two_mul_minorSeriesW_le_re_saddleQ`.
  - `DeltaExpansions.lean`: saddle remainder $\Delta_n$, all-orders Poincaré expansion of $\Delta_n$
    for $\ell \ge 4$, and asymptotic iterations for $\ell = 2$ and $\ell = 3$.
  - `SaddlePoint.lean`: imaginary-axis cubic remainder bound, rescaled quadratic phase convergence
    (`bigQeq`), exact 2D Gaussian integral evaluation, dominated convergence on $\mathcal{D}_{\mathrm{maj}}$,
    and $\mathscr{I}_n \sim \frac{\sqrt{\ell - 1}}{2\pi n}$.
  - `MainTheorems.lean`: Theorems 1.1--1.3 (`tendsto_commutingOrbitCount_div_starrHigh`,
    `tendsto_commutingOrbitCount_div_starrTwo`, `tendsto_commutingOrbitCount_div_starrThree`,
    `IsEquivalent` and logarithmic forms) and unified $\ell \ge 2$ versions.
  - `FiniteDifferences.lean`: Section 6 second-difference bound $L(k) = O(k^{a-1}(\ln k)^d)$ for
    $k^{a+1}(\ln k)^d$ (`secondDiffPowLog_isBigO`) and error vanishing for Starr's formula.
  - `ContourLogConcavity.lean`: common-contour cosine/sine decomposition $\mathscr{I}_{n, k_n \mp 1} =
    C_n \mp S_n$, dominated convergence limits for $C_n$ and $S_n$, and exact ratio gap
    `tendsto_rpow_mul_saddleRatioGap`.
  - `LogConcavity.lean`: Corollary 1.4 (`\label{maincor}`,
    `commutingOrbitCount_logConcave_eventually`, `tendsto_rpow_mul_logConcavityDiff`), exact
    functional-equation identity for $\zeta'(-1)$ (`deriv_realZeta_neg_one`) and $J_2 < 0$, formal
    formalization notes counterexamples, and joint non-vacuity witnesses (`nonvacuity_mainTheorems_and_logConcavity`).
  - `## Formalization Notes`: statement discrepancies and formal counterexamples.

## Source Correspondence Summary

| Source Result (`BivariateAsymptoticsV1.tex`) | Primary Lean Declarations (`Papers.arxiv_2506_06894.*`) |
|:--- |:--- |
| Theorem 1.1 (`\label{mainthm1}`, $\ell \ge 4$) | `commutingOrbitCount_isEquivalent_starrHigh`, `tendsto_commutingOrbitCount_div_starrHigh` |
| Theorem 1.2 (`\label{mainthm2}`, $\ell = 2$) | `commutingOrbitCount_isEquivalent_starrTwo`, `tendsto_commutingOrbitCount_div_starrTwo` |
| Theorem 1.3 (`\label{mainthm3}`, $\ell = 3$, repaired) | `commutingOrbitCount_isEquivalent_starrThree`, `tendsto_commutingOrbitCount_div_starrThree` |
| Corollary 1.4 (`\label{maincor}`, log-concavity) | `commutingOrbitCount_logConcave_eventually`, `tendsto_rpow_mul_logConcavityDiff` |
| Theorem 1.5 (`\label{mainthm4}`, $Z$ expansion) | `multiZ_asymptotic_expansion`, `exists_multiZ_asymptotic_isBigO` |
| Proposition 2.1 (`\label{Zmprop}`, $Z_m^{[\ell]}$) | `staircaseZ_asymptotic_expansion`, `ofReal_staircaseZCoeff` |
| Lemma 2.4 (`\label{convexlem}`, log-convexity) | `staircaseZ_sq_lt`, `strictMonoOn_saddleRatio` |
| Contour integral & saddle asymptotics (Section 3) | `commutingOrbitCount_div_factorial_eq_mul_saddleIntegral`, `tendsto_n_mul_saddleIntegral` |
| Remainder & reversion formulas (Sections 4--5) | `coeff_substInvOfIsUnit_constC`, `tendsto_kn_mul_starrDelta_sub_starrCorr` |
| Joint non-vacuity ($s = 1/2$, $\ell \ge 2$) | `canonicalOrbitSeq`, `nonvacuity_mainTheorems_and_logConcavity` |
