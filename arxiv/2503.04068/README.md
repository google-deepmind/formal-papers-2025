# Quantitative Flow Approximation Properties of Narrow Neural ODEs (`arXiv:2503.04068`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karthik Elamvazhuthi, *Quantitative Flow Approximation Properties of Narrow Neural ODEs*, `arXiv:2503.04068` (`main.tex`).

## Formalization Notes

All items below refer to compiled LaTeX in `main.tex` (arXiv `2503.04068`, strictly before `\end{document}`). Every discrepancy is formally verified by compiling counterexamples on `L1Vec d`, `Matrix (Fin d) (Fin d) ℝ`, standard activations (`relu`, `id`), and canonical ODE flows in [ErrataCounterexamples.lean](Papers/arxiv_2503_04068/ErrataCounterexamples.lean), and repaired in [NodeDefs.lean](Papers/arxiv_2503_04068/NodeDefs.lean) and [FlowAveraging.lean](Papers/arxiv_2503_04068/FlowAveraging.lean).

### 1. Proposition 3, Eq. (10) (`main.tex`, lines 237–238): Mixed $\ell^2 / \ell^1$ Norm and Missing Width Factor `m`

#### Source statement

Proposition 3 states for all $x \in \mathbb{R}^d$ and $t \in [0, T]$:

$$|\tilde{Q}(x)|, |Q_t(x)| \le m \sup_{i \in \{1,\dots,m\}} \Vert A_i \Vert_2 |\Sigma(b_i)| + K \Vert A_i \Vert_1 \Vert W_i \Vert_1 |x|,$$

where $|\cdot|$ is the $\ell^1$ norm on $\mathbb{R}^d$ and $\Vert \cdot \Vert_1$ is the induced $\ell^1$ operator norm.

#### Discrepancies

1. **Euclidean vs. $\ell^1$ operator norm on $A_i \Sigma(b_i)$**: For $v \in \mathbb{R}^d$ measured in the $\ell^1$ norm, $|A_i v|_1 \le \Vert A_i \Vert_1 |v|_1$, whereas $\Vert A_i \Vert_2$ can be strictly smaller than $\Vert A_i \Vert_1$ (by up to a factor of $\sqrt{d}$). Setting $d = 2$, $m = 1$, $\sigma = \mathrm{relu}$ ($K = 1$), $A_0 = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, $W_0 = I_2$, and $b_0 = (1, 0)$ gives $\Vert A_0 \Vert_2 = \sqrt{2} < 2 = \Vert A_0 \Vert_1$, so at $x = 0$ both $|\tilde{Q}(0)|_1 = 2$ and $|Q_t(0)|_1 = 2$ strictly exceed $\sqrt{2}$ (`l2Growth_counterexample_at_zero`, `l2Growth_counterexample_at_unit`, `not_growthBound_with_l2OpNorm`).
2. **Omitted factor $m$ on the linear term**: Both $\tilde{Q}(x) = \sum_{i=1}^m A_i \Sigma(W_i x + b_i)$ and $Q_t(x) = m A_i \Sigma(W_i x + b_i)$ scale linearly in $m$, and additionally the linear term needs a supremum over $i \in \{1, \dots, m\}$. Taking $d = 1$, $m = 2$, $\sigma = \mathrm{relu}$ ($K = 1$), $A_i = W_i = (1)$, $b_i = (1)$, and $x = (1)$ gives $|\tilde{Q}(x)|_1 = |Q_t(x)|_1 = 4 > 3 = 2 \cdot 1 + 1 \cdot 1 \cdot 1 \cdot 1$ (`missingWidth_counterexample`, `not_growthBound_without_widthFactor`).

#### Repaired Lean formalization

In `NodeDefs.lean` (`norm_wideField_le`, `norm_switchingField_le`), both constants include the factor `m`, the supremum over `i : Fin m`, and the induced $\ell^1$ operator norm `Matrix.maxColL1Norm (A i)` (`‖toL1CLM (A i)‖`):

$$\mathrm{wideGrowthConst}(\sigma, A, b) = m \max_{i \in \mathrm{Fin}\, m} \Vert A_i \Vert_1 \Vert \Sigma(b_i) \Vert_1, \qquad \mathrm{wideLipConst}(K, A, W) = m \max_{i \in \mathrm{Fin}\, m} K \Vert A_i \Vert_1 \Vert W_i \Vert_1.$$

### 2. Proposition 3, Eq. (11) and Lemma 4 (`main.tex`, lines 243, 257–258): Supremum Index Set `N` vs. `m`

#### Source statement

Eq. (11) and the definitions of $\tilde{K}$ and $c$ in Lemma 4 write $\sup_{i \in \{1, \dots, N\}}$ instead of $\sup_{i \in \{1, \dots, m\}}$, conflating the number of switching periods $N$ with the network width $m$.

#### Discrepancy and counterexample

When $N < m$ (e.g. $d = 1$, $m = 2$, $N = 1$, $T = 1$, $\sigma = \mathrm{relu}$, $A_0 = W_0 = b_0 = 0$, $A_1 = W_1 = 1$, $b_1 = (1)$), the supremum restricted to `Fin N` evaluates to $0$, whereas `wideField` has both constant growth and Lipschitz slope equal to $1$ and `switchingField` at $t = 3/4$ has constant growth and Lipschitz slope equal to $2$ (`indexMismatch_badConsts_eq_zero`, `indexMismatch_lip_counterexample`, `indexMismatch_growth_counterexample`, `not_lipBound_sup_over_N`).

#### Repaired Lean formalization

In `NodeDefs.lean` (`wideGrowthConst`, `wideLipConst`, `lipschitzWith_wideField`, `lipschitzWith_switchingField`) and `FlowAveraging.lean`, the supremum runs over `i : Fin m`.

### 3. Lemma 4, Eq. (12) (`main.tex`, lines 249–261): Initial Condition Hypothesis and Missing Width Factor `m` in `L`

#### Source statement

Lemma 4 assumes $z(0), y(0) \in B_r(0)$ (without assuming $z(0) = y(0)$) and states for all $t \in [0, T]$:

$$|z(t) - y(t)| \le \left( 2 \frac{T}{N} X + \tilde{K} X \frac{T^2}{2N} \right) e^{\tilde{K} T}$$

with $X = c + L(r + ct) e^{Lt}$, $\tilde{K} = m \sup_{i \in \{1,\dots,N\}} K \Vert A_i \Vert_1 \Vert W_i \Vert_1$, $c = m \sup_{i \in \{1,\dots,N\}} \Vert A_i \Vert_1 |\Sigma(b_i)|$, and $L = K \Vert A_i \Vert_1 \Vert W_i \Vert_1$.

#### Discrepancies

1. **Missing $z(0) = y(0)$ (or $|z(0) - y(0)|$ initial-error term)**: Because $z(0)$ and $y(0)$ are only constrained to $B_r(0)$, $|z(0) - y(0)|$ can be up to $2r$, whereas the right-hand side is $O(1 / N)$ as $N \to \infty$. Taking $d = 1$, $m = 1$, $N = 100$, $T = 1$, $r = 2$, $\sigma = \mathrm{relu}$, $A_0 = \frac{1}{100} I_1$, $W_0 = I_1$, $b_0 = (1)$, $z(0) = (1) \in B_2(0)$, and $y(0) = (-1) \in B_2(0)$ yields $|z(0) - y(0)| = 2$ while the right-hand side at $t = 0$ is strictly less than $2$ (`distinctInit_counterexample`, `not_flowApprox_distinctInit`).
2. **Missing factor $m$ in $L$ (even when $z(0) = y(0) \in B_r(0)$)**: The linear-growth exponent $L$ in Lemma 2 applied to $\tilde{Q}$ and $Q_t$ must be $\tilde{K} = m \sup_i K \Vert A_i \Vert_1 \Vert W_i \Vert_1$, not $K \Vert A_i \Vert_1 \Vert W_i \Vert_1$ (missing a factor of $m$). Furthermore, $X$ in the uniform error bound must be evaluated at the horizon $T$ (since $\sup_{x \in B_R(0)} |Q_t(x)|, |\tilde{Q}(x)| \le c + \tilde{K} R = X_T$ with $R = (r + cT) e^{\tilde{K} T}$, whereas $X(t)$ at small $t$ can be smaller than $\sup_{s \in [0,T]} |\dot{z}(s)|$). Taking $d = 2$, $m = 100$, $N = 1$, $T = 1$, $r = \frac{1001}{1000}$, $\sigma = \mathrm{id}$ ($K = 1$), $W_i = I_2$, $A_i = \frac{1}{100} e_{0,1}$, $b_i = (0, 10^{-4})$ for $i < 50$ and $A_i = -\frac{1}{100} e_{1,0}$, $b_i = (10^{-4}, 0)$ for $i \ge 50$, and $z(0) = y(0) = (1, 0) \in B_r(0)$ gives $c = 10^{-4} > 0$, $L = 10^{-2} > 0$, $\tilde{K} = 1 > 0$ independent of $i$, an explicit piecewise-linear switching solution $z(1) = (1 + \frac{1}{20000}, -\frac{1}{2} - \frac{3}{40000})$, and an explicit trigonometric wide solution $y(1)$ such that the stated right-hand side at $t = 1$ is strictly less than $\frac{1}{10}$, whereas $|z(1) - y(1)|_1 > \frac{1}{10}$ (`sameInit_forwardSol_at_one`, `sameInit_nonautFlow_at_one`, `sameInit_counterexample`, `not_flowApprox_with_unscaled_L`).

#### Repaired Lean formalization

In `FlowAveraging.lean`, `integralSol_switchingField_sub_wideField_le` and `switchingFlow_sub_wideFlow_le` prove the bound with $|z(0) - y(0)|$ inside the prefactor of $e^{\tilde{K} T}$, using $c = \mathrm{wideGrowthConst}(\sigma, A, b)$, $\tilde{K} = \mathrm{wideLipConst}(K, A, W)$, and $X_T = c + \tilde{K}(r + cT)e^{\tilde{K} T}$; `switchingFlow_sub_wideFlow_le_of_eq_init` specializes to $z(0) = y(0) \in B_r(0)$, and `exists_numSwitches_switchingFlow_sub_wideFlow_lt` / `exists_numSwitches_switchingTimeOneMap_sub_wideTimeOneMap_lt` establish the resulting uniform convergence in $N$.

## Source & Attribution

- **Title**: *Quantitative Flow Approximation Properties of Narrow Neural ODEs*
- **Author(s)**: Karthik Elamvazhuthi
- **Copyright**: Copyright © 2025 Karthik Elamvazhuthi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04068 (`arXiv:2503.04068v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements in Section 2 of `main.tex` together with the narrow, wide, and oscillatory switching vector fields and time-one flow maps introduced in Section 1 (`Eqs. (1)–(4)`, Assumption 1 / `Eq. (5)`, `Eqs. (6)–(8)`, Lemma 2 / `Eq. (9)`, Proposition 3 / `Eqs. (10)–(11)`, and Lemma 4 / `Eqs. (12)–(13)`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Four inequalities in the source text (`Proposition 3` Eqs. (10)–(11) and `Lemma 4` Eq. (12)) exhibit exact mathematical discrepancies recorded and refuted with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2503_04068/ErrataCounterexamples.lean`, and proved in sharp amended form in `NodeDefs.lean` and `FlowAveraging.lean`.

## Module Overview & Source Correspondence

| Source item (`main.tex`) | Lean 4 module | Key declarations |
|:--- |:--- |:--- |
| State space $\mathbb{R}^d$ with $\ell^1$ norm and induced operator norm $\Vert A \Vert_1$ | [NodeDefs.lean](Papers/arxiv_2503_04068/NodeDefs.lean) | `L1Vec`, `toL1CLM`, `norm_toL1CLM_eq` |
| Coordinatewise activation $\Sigma$ (Eq. (2)), Assumption 1 (Eq. (5): `relu`, `Real.sigmoid`) | [NodeDefs.lean](Papers/arxiv_2503_04068/NodeDefs.lean) | `vecAct`, `lipschitzWith_vecAct`, `relu`, `lipschitzWith_relu`, `lipschitzWith_sigmoid` |
| Narrow, wide, and $(T/N)$-periodic switching vector fields (Eqs. (1), (3), (6)) | [NodeDefs.lean](Papers/arxiv_2503_04068/NodeDefs.lean) | `narrowField`, `wideField`, `switchIndex`, `switchingField`, `switchingField_periodic`, `integral_switchingField_period` |
| Amended Proposition 3 (`\label{prop:bndlip}`, Eqs. (10)–(11)) & Carathéodory admissibility | [NodeDefs.lean](Papers/arxiv_2503_04068/NodeDefs.lean) | `wideGrowthConst`, `wideLipConst`, `norm_wideField_le`, `norm_switchingField_le`, `lipschitzWith_wideField`, `lipschitzWith_switchingField`, `isCaratheodoryLipschitzOn_switchingField` |
| Lemma 2 (`\label{lem:derbnd}`, Eq. (9)): linear-growth trajectory & derivative bounds | [LinearGrowth.lean](Papers/arxiv_2503_04068/LinearGrowth.lean) | `norm_le_of_linear_growth_integral_ball`, `norm_forwardSol_le_of_linear_growth`, `ae_norm_deriv_forwardSol_le_of_linear_growth`, `classical_ode_linear_growth_bound`, `ae_norm_deriv_classical_ode_linear_growth_bound` |
| Canonical narrow/switching/wide flows & time-one maps (Eqs. (1), (3), (7)–(8)) | [FlowAveraging.lean](Papers/arxiv_2503_04068/FlowAveraging.lean) | `narrowFlow`, `narrowTimeOneMap`, `switchingFlow`, `switchingTimeOneMap`, `wideFlow`, `wideTimeOneMap`, `eqOn_switchingFlow_of_eq_integral`, `eqOn_wideFlow_of_hasDerivAt` |
| Amended Lemma 4 (Eqs. (12)–(13), lines 249–298), $O(1/N)$ switching convergence & non-vacuity witness | [FlowAveraging.lean](Papers/arxiv_2503_04068/FlowAveraging.lean) | `norm_integral_switchingField_sub_wideField_le`, `integralSol_switchingField_sub_wideField_le`, `switchingFlow_sub_wideFlow_le`, `switchingFlow_sub_wideFlow_le_of_eq_init`, `exists_numSwitches_switchingFlow_sub_wideFlow_lt`, `exists_numSwitches_switchingTimeOneMap_sub_wideTimeOneMap_lt`, `flowAveragingWitness_nonvacuous` |
| Compiling counterexamples to un-repaired source inequalities | [ErrataCounterexamples.lean](Papers/arxiv_2503_04068/ErrataCounterexamples.lean) | `not_growthBound_with_l2OpNorm`, `not_growthBound_without_widthFactor`, `not_lipBound_sup_over_N`, `not_flowApprox_distinctInit`, `not_flowApprox_with_unscaled_L` |

## Entrypoint

Import the full formalization via [Papers/arxiv_2503_04068.lean](Papers/arxiv_2503_04068/) (`Papers.arxiv_2503_04068`).
