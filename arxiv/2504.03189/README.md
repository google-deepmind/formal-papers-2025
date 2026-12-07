# Structure Learning via ADMM in Networks obeying Conservation Laws (`arXiv:2504.03189`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, maximum likelihood estimator properties,
unrestricted closed-form estimator (Proposition 2.1), ADMM algorithm with NARE Newton–Sylvester
linearization, and ICE comparison from Rohith Reddy Mada and Rajasekhar Anguluri, *Structure
Learning via ADMM in Networks obeying Conservation Laws* (`arXiv:2504.03189`; compiled source
`main.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor typographical and algebraic discrepancies were identified when formalizing
the compiled source `main.tex` (`arXiv:2504.03189`, submitted
2025-07-18). Each discrepancy is accompanied by a compiling concrete counterexample in
`Papers/arxiv_2504_03189/ErrataWitnesses.lean` and the exact amended formulation proved in
`Papers/arxiv_2504_03189/ADMM.lean` and `Papers/arxiv_2504_03189/Defs.lean`.

1. **Dual ADMM subproblem soft-thresholding on diagonal entries (`eq: dual step`,
   `main.tex:521–526`)**:
   - *Source text*: `Z^{k+1} = \rho^{-1} \operatorname{soft}(\rho L^{k+1} + \Lambda^k, \lambda)`
     is stated with `soft(., .)` applied elementwise, without exempting diagonal entries.
   - *Discrepancy*: The penalty `h(Z) = \lambda \|Z\|_{1,\mathrm{off}}` in `eq: second`
     (`main.tex:439, 505`) excludes diagonal entries `Z_{ii}`. Applying soft-thresholding to
     diagonal entries violates optimality in the dual subproblem and can leave the positive
     definite cone. For $p = 2$, $\rho = 1$, $\lambda = 1$, $L = I_2$, and $\Lambda = 0$,
     uniform elementwise thresholding yields $Z_{\mathrm{unif}} = 0 \notin \mathcal{S}_2^{++}$
     with dual objective $1$, whereas preserving the diagonal gives $Z_{\mathrm{true}} = I_2
     \in \mathcal{S}_2^{++}$ with objective $0$.
    - *Formalization*: `offDiagSoftThresholdMatrix` and `admmDualZUpdate` in `ADMM.lean` leave
      diagonal entries untouched (`admmDualZUpdate_apply_same`) and soft-threshold strictly
      off-diagonal entries (`admmDualZUpdate_apply_of_ne`), which is proved to be the unique
      global minimizer over all real $p \times p$ matrices in `admmDualZUpdate_unique_minimizer`.
      (Note also that while the subproblem in `eq: aug lagrangian` restricts $Z \in \mathcal{S}_p^{++}$,
      the unconstrained off-diagonal soft-thresholding matrix `admmDualZUpdate` need not remain
      positive definite for every $\lambda > 0$ and $L \in \mathcal{S}_p^{++}$.) The $2 \times 2$
      counterexample is verified in `erratum_dual_diag_threshold_counterexample`.

2. **Primal gradient symmetry and non-commuting matrix quadratic equation (`eq: MQE`,
   `eq: NARE`, `main.tex:531–540`)**:
   - *Source text*: Line 531 writes `2 \Theta_x L S - 2 L^{-1} + \Lambda^k + \rho(L - Z^k) = 0`,
     yielding `(2 L S L + \rho \Theta_x^{-1} L^2) + \Theta_x^{-1}(\Lambda^k - Z^k) L - 2 \Theta_x^{-1} = 0`
     (`eq: MQE`, line 536) and `L(2S + \rho I)L + (\Lambda^k - \rho Z^k)L - 2I = 0` (`eq: NARE`,
     line 540).
   - *Discrepancy*: (a) Because $S, \Theta_x, L$ need not commute, the matrix derivative of
     $\mathrm{Tr}(S L \Theta_x L)$ is $\Theta_x L S + S L \Theta_x$, which equals $2 \Theta_x L S$
     only when $\Theta_x L S$ is symmetric (e.g., when $\Theta_x = I$ and $S L = L S$); (b) in
     `eq: MQE` (`main.tex:536`), the scalar $\rho$ is omitted in front of $Z^k$ inside
     $\Theta_x^{-1}(\Lambda^k - \rho Z^k)L$ (which is restored in `eq: NARE` on line 540). For
     $\Theta_x = Z = I_2$, $\rho = 1$, $\Lambda = 0$, $S = \begin{pmatrix} 2 & 1 \\ 1 & 1
     \end{pmatrix} \succ 0$, and $L = \mathrm{diag}(1, 2) \succ 0$, we have $S L \ne L S$ and
     $\Theta_x L S + S L \Theta_x \ne 2 \Theta_x L S$, so the true stationarity equation
     $L(S + \rho I)L + S L^2 + (\Lambda - \rho Z)L - 2I = 0$ differs from `eq: NARE`.
   - *Formalization*: `primalGradResidual` uses the exact symmetric derivative
     $\Theta_x L S + S L \Theta_x$; `primal_quadratic_matrix_eq_iff` proves equivalence with
     the exact non-commuting quadratic matrix equation (with $\rho Z$ restored); and
     `primal_nare_of_eye_and_commute` derives `eq: NARE` under $\Theta_x = I$ and $S L = L S$.
     The counterexample is verified in `erratum_noncommuting_nare_gradient_counterexample`.

3. **Factor order and sign in the Newton–Sylvester equation (`eq: Sylvester`, `main.tex:579`)**:
   - *Source text*: `(( \Lambda^k - \rho Z^k ) + L_t \tilde{S}) H_t + H_t (L_t \tilde{S}) = F(L_t)`.
   - *Discrepancy*: Expanding $F(L_t + H_t)$ for $F(L) = L \tilde{S} L + (\Lambda^k - \rho Z^k) L - 2I$
     gives the Fréchet derivative $((\Lambda^k - \rho Z^k) + L_t \tilde{S}) H_t + H_t (\tilde{S} L_t)$
     (with $\tilde{S} L_t$, not $L_t \tilde{S}$, on the right) and Newton equation $F'(L_t) H_t = -F(L_t)$
     (with $-F(L_t)$ on the right-hand side, matching line 574). On $\tilde{S} = \begin{pmatrix} 2 & 1 \\
     1 & 1 \end{pmatrix}$, $L_t = \mathrm{diag}(1, 2)$, $M = 0$, $H = I_2$, the paper's left-hand
     side fails to preserve symmetry whereas the true Fréchet derivative is symmetric; at
     $L_t = \tilde{S} = I_2$, $M = 0$, using $+F(L_t)$ gives $L_{t+1} = \tfrac{1}{2} I_2$ with
     worse residual $F(\tfrac{1}{2} I_2) = -\tfrac{7}{4} I_2$ instead of $-F(L_t)$ giving
     $L_{t+1} = \tfrac{3}{2} I_2$ with $F(\tfrac{3}{2} I_2) = \tfrac{1}{4} I_2$.
   - *Formalization*: `nareFrechetDeriv`, `nareResidual_add_eq`, and `nareResidual_newton_step_eq`
     in `ADMM.lean` prove the exact second-order expansion and Newton–Sylvester cancellation; the
     concrete counterexample is verified in `erratum_sylvester_order_and_sign_counterexample`.

4. **Sign and multiplier scaling in the ICE primal quadratic equation (`eq: naive MQE`, `main.tex:587–589`)**:
   - *Source text*: `rem: ADMM comparision` writes $\rho \Theta_y^2 + \Theta_y M = 2 I$ with
     $M = \rho(\Lambda^k - Z^k) - S$.
   - *Discrepancy*: For the ICE subproblem $\min_{\Theta_y \succ 0} \mathrm{Tr}(S \Theta_y) -
     2 \log\det(\Theta_y) + \langle \Lambda^k, \Theta_y - Z^k \rangle + \frac{\rho}{2}
     \|\Theta_y - Z^k\|_F^2$ under the unscaled ADMM convention of `eq: aug lagrangian`
     (with gradient $S - 2\Theta_y^{-1} + \Lambda^k + \rho(\Theta_y - Z^k) = 0$), the linear
     coefficient in $\rho \Theta_y^2 + \Theta_y M = 2 I$ is $M_{\mathrm{unscaled}} = S + \Lambda^k -
     \rho Z^k$ (or $M_{\mathrm{scaled}} = S + \rho(\Lambda^k - Z^k)$ if scaled dual variables
     $\Lambda^k \mapsto \rho^{-1} \Lambda^k$ are used). In both conventions the sample covariance
     $S$ enters with coefficient $+S$ rather than $-S$, and in the unscaled convention of
     `eq: aug lagrangian` $\Lambda^k$ is not multiplied by $\rho$. For $p = 1$, $S = (1)$,
     $\rho = 1$, $Z = (1)$, $\Lambda = (1)$, `eq: naive MQE`'s formula $M_{\mathrm{src}} = (-1)$
     yields positive root $\Theta_y = \tfrac{1 + \sqrt{9}}{2} = (2)$ (which does not satisfy
     the unscaled stationarity equation $S - 2\Theta_y^{-1} + \Lambda + \rho(\Theta_y - Z) = 0$,
     since $1 - 1 + 1 + 1 = 2 \ne 0$), whereas $M_{\mathrm{true}} = S + \Lambda - \rho Z = (1)$
     yields $\Theta_y = (1)$, solving $1 - 2 + 1 + 0 = 0$.
   - *Formalization*: `icePrimalClosedForm` and `icePrimalClosedForm_spec` in `ADMM.lean` state
     and prove the closed-form positive definite solution to $\rho \Theta^2 + M \Theta = 2 I$
     for arbitrary symmetric $M$ and $\rho > 0$, while `erratum_ice_mqe_sign_counterexample` in
     `ErrataWitnesses.lean` verifies the sign/scaling counterexample.

5. **Off-diagonal worst-case $\ell_\infty$ error notation (`sec: simulations`, `main.tex:744`)**:
   - *Source text*: Line 744 defines $\|A\|_\infty = \sum_{j=1}^n \max_{i,j} |a_{i,j}|$ for the
     error metric $\|\hat{L} - L^*\|_\infty$, whereas Figures 2–4 (`main.tex:819, 825, 833`)
     specify the metric as the "Worst-case $\ell_\infty$ error across off-diagonal entries".
   - *Discrepancy*: Summing $\max_{i,j} |a_{ij}|$ over $j = 1, \dots, n$ yields $n \max_{i,j} |a_{ij}|$
     rather than either the elementwise off-diagonal $\ell_\infty$ norm $\max_{i \ne j} |a_{ij}|$
     or the induced matrix $\infty$-norm $\max_i \sum_j |a_{ij}|$. On $A = I_2$, the printed
     formula gives $2$ whereas $\max_{i \ne j} |A_{ij}| = 0$ and $\max_i \sum_j |A_{ij}| = 1$.
   - *Formalization*: `offDiagLInfNorm` in `Defs.lean` formalizes $\max_{i \ne j} |A_{ij}|$, and
     `erratum_linf_norm_formula_counterexample` in `ErrataWitnesses.lean` verifies the discrepancy
     on $I_2$.

## Source & Attribution

- **Title**: *Structure Learning via ADMM in Networks obeying Conservation Laws*
- **Author(s)**: Rohith Reddy Mada, Rajasekhar Anguluri
- **Copyright**: Copyright © 2025 Rohith Reddy Mada, Rajasekhar Anguluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03189 (`arXiv:2504.03189v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, model equation, proposition, algorithmic subproblem
  derivation, and structural recovery metric in `main.tex`
  (Sections 2–4) is formalized without `sorry` under standard Lean axioms.
- Empirical Python/CVXPY benchmark runs, execution times, and plots in Section 4 (Table 1 and
  Figures 2–4) are computational experiments outside formal theorem proving, while the
  benchmark construction $L^* = A + \varepsilon I_p$, F-score, worst-case entry error, rescaled
  sample complexity $\tau = N / (d^2 \log p)$, and ADMM primal/dual stopping residuals are
  formalized.
- Five minor typographical/algebraic discrepancies in the source equations (affecting
  diagonal soft-thresholding in the dual update, non-commuting gradient terms in the NARE
  reduction, factor order and sign in the Sylvester Newton step, the sign/scaling of $M$ in
  the ICE primal equation, and the $\ell_\infty$ norm formula) are documented with compiling
  counterexamples and exact amended statements in `## Formalization Notes` and `ErrataWitnesses.lean`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_03189.lean` | Umbrella module re-exporting all formalization submodules. |
| `Papers/arxiv_2504_03189/Defs.lean` | Full/reduced weighted Laplacians, bridges to `SimpleGraph.{weightedLapMatrix,groundedLapMatrix}`, positive definiteness under connectivity, precision law $\Theta_y = L^* \Theta_x L^*$, sample covariance $S$, regularized MLE objective, and Section 4 metrics. |
| `Papers/arxiv_2504_03189/UnrestrictedMLE.lean` | Closed-form unrestricted MLE $\hat{L} = S^{-1/2}(S^{1/2}\Theta_x^{-1}S^{1/2})^{1/2}S^{-1/2}$, Riccati equations, global optimality and uniqueness on $\mathcal{S}_p^{++}$ (Proposition 2.1), and $\Theta_x = I$ case. |
| `Papers/arxiv_2504_03189/GaussianMLE.lean` | Gaussian conservation pushforward, exact sample log-likelihood identity, almost-sure $S \succ 0$ and Proposition 2.1 for $N > p$ via Wishart laws, and strict convexity/uniqueness of the regularized MLE for all $S \succeq 0$. |
| `Papers/arxiv_2504_03189/ADMM.lean` | Augmented Lagrangian, off-diagonal soft-thresholding dual update and unique optimality, primal stationarity/MQE/whitening/NARE, Newton–Sylvester linearization, Algorithm 1 fixed-point feasibility, and Remark 3.1 ICE closed-form update. |
| `Papers/arxiv_2504_03189/ErrataWitnesses.lean` | Concrete $2 \times 2$ counterexamples for `## Formalization Notes` and a connected $3$-node intended-domain witness. |
