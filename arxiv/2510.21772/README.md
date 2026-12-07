# Chebyshev Moment Regularization (CMR): Condition-Number Control with Moment Shaping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Jinwoo Baek**, *Chebyshev Moment
Regularization (CMR): Condition-Number Control with Moment Shaping*, `arXiv:2510.21772v1` (2025),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

## Scope

All mathematical definitions, equations, algorithmic mixing rules, lemmas, propositions, theorems,
corollaries, and appendix derivations in Sections 2, 3, and 4 and Appendices A, B, and C of
`arXiv:2510.21772v1` are formalized inside `namespace Papers.arxiv_2510_21772`:

- **Section 2**: Layer Gram matrix $G = W^{\mathsf{T}} W$, extremal singular
  values $\sigma_{\max}(W)$ and $\sigma_{\min}(W)$ (`Matrix.minSingularValue`), condition number
  $\kappa(W)$ (`Matrix.pinvL2CondNumber`, `Matrix.l2CondNumber`), regularized Gram
  matrix $W^{\mathsf{T}} W + \epsilon I$, equivalence of the two forms of the log-condition proxy
  $\rho_{\mathrm{cond}}(W)$, affine-normalized Gram operator
  $\widehat{G} = (G - c I) / d$ with spectral enclosure $\sigma(\widehat{G}) \subseteq [-1, 1]$,
  Chebyshev moments $s_k(W) = \frac{1}{n}\mathrm{Tr}(T_k(\widehat{G}))$, exponential weights
  $w_k = \exp(\beta(k - 3))$, moment penalty $\rho_{\mathrm{moment}}(W) = \sum_{k=3}^K w_k s_k(W)^2$,
  full multi-layer training objective, and decoupled capped
  spectral gradient mixing (inline and Algorithm 1 with warmup and stabilizer $\delta > 0$).
- **Section 3 & Appendix B**:
  - **Lemma 2 (Appendix B.1)**: Fréchet differentiability and explicit
    Frobenius gradient of $\rho_{\mathrm{cond}}(W)$ at simple extremal singular values,
    $\nabla_W \rho_{\mathrm{cond}}(W) = \sigma_{\max}(W)^{-1} u_1 v_1^{\mathsf{T}} -
    \frac{\sigma_{\min}(W)}{\sigma_{\min}(W)^2 + \epsilon} u_r v_r^{\mathsf{T}}$, and its squared
    Frobenius norm $\sigma_{\max}(W)^{-2} + \left(\frac{\sigma_{\min}(W)}{\sigma_{\min}(W)^2 +
    \epsilon}\right)^2$.
  - **Theorem 1 (Section 3 & Appendix B.2)**: Exact gradient-flow energy
    dissipation identity $\frac{d}{dt}\rho_{\mathrm{cond}}(W(t)) =
    -\eta \|\nabla_W \rho_{\mathrm{cond}}(W(t))\|_F^2 \le 0$, strict descent when
    $\nabla_W \rho_{\mathrm{cond}}(W(t)) \ne 0$, and interval antitonicity.
  - **Corollary 1 (Section 3 & Appendix B.2)**: Exact identity
    $\log \kappa(W) = \rho_{\mathrm{cond}}(W) + \frac{1}{2}\log(1 + \epsilon / \sigma_{\min}^2(W))$,
    two-sided sandwich bounds, trajectory comparison, and convergence
    $\rho_{\mathrm{cond}}(W) \to \log \kappa(W)$ as $\epsilon \to 0^+$.
  - **Lemma 1, Remark 1, & Appendix B.3**:
    Frobenius gradient of $\mathrm{Tr}(p(\widehat{G}))$ (`aeval` polynomial derivative), Rivlin's
    Chebyshev derivative identity $T_k' = k U_{k-1}$ and uniform bounds $|U_{k-1}(x)| \le k$ and
    $|T_k'(x)| \le k^2$ on $[-1, 1]$, operator and Frobenius norm bounds on $T_k'(\widehat{G})$,
    and the $O(K / \|W\|_2)$ spectral-spread decay and $O(K \|W\|_2 / (\sqrt{n}\,\epsilon))$
    general bound for both the fixed-normalization (dominant) gradient and the full gradient
    (including $\nabla_W c$ and $\nabla_W d$).
  - **Proposition 1 (Section 3 & Appendix B.4)**: Two-sided
    orthogonal invariance $\rho_{\mathrm{cond}}(Q W R) = \rho_{\mathrm{cond}}(W)$,
    $s_k(Q W R) = s_k(W)$, and $\rho_{\mathrm{moment}}(Q W R) = \rho_{\mathrm{moment}}(W)$.
- **Section 4 (Why Well-Conditioned Layers Help)**:
  - **Proposition 2**: Multiplicative singular-value inequalities
    $\sigma_{\max}(A B) \le \sigma_{\max}(A)\sigma_{\max}(B)$ and
    $\sigma_{\min}(A B) \ge \sigma_{\min}(A)\sigma_{\min}(B)$, layerwise and full-network Jacobian
    singular-value bounds, and the multiplicative condition-number bound
    $\kappa(J(x)) \le \left(\prod_{\ell=1}^L \kappa(W_\ell)\right)\left(\prod_{\ell=1}^L
    \frac{L_\ell}{\mu_\ell}\right)$.
  - **Corollary 2**: Chain-rule backpropagation recurrence, transpose
    spectral-norm invariance, and backpropagated gradient norm bounds in terms of
    $\prod_{i > \ell} \sigma_{\max}(J_i(x))$, $\prod_{i > \ell} L_i \sigma_{\max}(W_i)$
    (`norm_adjointAt_le_prod_spectralNorm_mul`, `norm_preActAdjointAt_hiddenAct_le_prod_spectralNorm`),
    and $\prod_{i > \ell} L_i \sigma_{\min}(W_i)\kappa(W_i)$ (`norm_adjointAt_le_prod_pinvL2CondNumber`,
    `norm_preActAdjointAt_hiddenAct_le`).
- **Appendix A & Appendix C**:
  Low-order Chebyshev moment identities $s_0 \equiv 1$, $s_1 = (\overline{\lambda} - c) / d$,
  $s_2 = \frac{2}{n}\sum_i \widehat{\lambda}_i^2 - 1$, normalized spectral variance
  $\mathrm{Var}(\widehat{\lambda}) = \frac{s_2 + 1}{2} - s_1^2$, and Gram condition-number
  squaring $\kappa(W^{\mathsf{T}} W) = \kappa(W)^2$ (`pinvL2CondNumber_gramMatrix_eq_sq` and
  `l2CondNumber_gramMatrix_eq_sq` via `Matrix.l2CondNumber_transpose_mul_self`).

The empirical MNIST $\kappa$-stress training experiments in Section 5 and the
comparative baseline training plots in Appendix C are experimental observations and are not
formalized as mathematical theorems. Minor typographical and scaling clarifications in the source
manuscript are documented in `## Formalization Notes` below and verified alongside joint non-vacuity
witnesses in [`Witnesses.lean`](Papers/arxiv_2510_21772/Witnesses.lean) (Section 3 / Appendix B.1 & B.3 witnesses and Note
3a/3b counterexamples) and [`LayerwiseWitnesses.lean`](Papers/arxiv_2510_21772/LayerwiseWitnesses.lean) (Section 4
`annChain_layerwise_backprop_witness` and Notes 1, 2, and 4 counterexamples).

## Formalization Notes

All theoretical claims in Sections 2–4 and Appendices A–C of `arXiv:2510.21772v1` are formalized
in full generality under their sharp/repaired formulations; the following minor typographical,
hypothesis, and scaling clarifications from `main.tex` are resolved
and accompanied by explicit counterexamples in [`Witnesses.lean`](Papers/arxiv_2510_21772/Witnesses.lean) (Notes 3a–3b)
and [`LayerwiseWitnesses.lean`](Papers/arxiv_2510_21772/LayerwiseWitnesses.lean) (Notes 1, 2, and 4):

1. **Proposition 2 (`main.tex:181`, `arXiv:2510.21772v1`) — direction of the inequality for $\sigma_{\min}(J(x))$**:
   The displayed statement prints $\sigma_{\min}(J(x)) \le \prod_{\ell=1}^L \mu_\ell \sigma_{\min}(W_\ell)$,
   whereas Steps 1–3 of the paper's own proof (`main.tex:196, 211–213, 220, 224–231`) prove and
   divide by the lower bound $\sigma_{\min}(J(x)) \ge \prod_{\ell=1}^L \mu_\ell \sigma_{\min}(W_\ell)$
   to deduce the boxed condition-number upper bound.
   `Papers.arxiv_2510_21772.counterexample_prop_layerwise_printed_le_fin_two` exhibits a $2 \times 2$
   layer satisfying all standing hypotheses where $\mu_1 \sigma_{\min}(W_1) = 2 < 4 = \sigma_{\min}(J_1)$,
   while `Papers.arxiv_2510_21772.minSingularValue_layerJacobian_ge`,
   `Papers.arxiv_2510_21772.minSingularValue_networkJacobian_ge`,
   `Papers.arxiv_2510_21772.minSingularValue_annChainJacobian_ge`, and
   `Papers.arxiv_2510_21772.pinvL2CondNumber_annChainJacobian_le` formalize the intended lower bound
   and condition-number upper bound.

2. **Proposition 2 (`main.tex:172, 187, 202–213`, `arXiv:2510.21772v1`) — coordinatewise slope lower bound on $D_\ell(x)$**:
   Line 172 writes $0 \le \mu_\ell \le \|D_\ell(x)\|_2 \le L_\ell$, whereas Step 1 (`main.tex:212`)
   uses $\|D_\ell(x)^{-1}\|_2^{-1} \ge \mu_\ell$, which requires the coordinatewise slope lower bound
   $\mu_\ell \le |\phi_\ell'(h_\ell^{(i)}(x))| \le L_\ell$ (equivalently
   $\mu_\ell \le \sigma_{\min}(D_\ell(x))$ and $\|D_\ell(x)\|_2 \le L_\ell$, with $\mu_\ell > 0$ so
   the ratio $L_\ell / \mu_\ell$ in the boxed bound on line 187 is well-defined).
   `Papers.arxiv_2510_21772.counterexample_prop_layerwise_opNorm_lower_bound_fin_two` shows that
   $\mu_1 \le \|D_1\|_2 \le L_1$ alone fails for $D_1 = \mathrm{diag}(2, 0)$, while
   `Papers.arxiv_2510_21772.le_minSingularValue_diagonal` and
   `Papers.arxiv_2510_21772.pinvL2CondNumber_annChainJacobian_hiddenAct_le` formalize the sharp
   coordinatewise hypothesis.

3. **Lemma 1 (`main.tex:119, 123, 127, 440`, `arXiv:2510.21772v1`) — scaling of $(\nabla_W c, \nabla_W d)$ terms and dimension factor**:
   - *Spread-regime remainder order*: Because $\widehat{G} = d^{-1}(G - cI)$ has differential
     $d\widehat{G} = d^{-1}(dG - dc\,I - dd\,\widehat{G})$ with $\|\widehat{G}\|_2 \le 1$, one factor
     of $d$ cancels in $d^{-2}(G - cI)$, so the $(\nabla_W c, \nabla_W d)$ terms scale as
     $d^{-1}\|W\|_2 = \Theta(\|W\|_2^{-1})$ rather than $\mathcal{O}(\|W\|_2^{-3})$ (verified by
     `Papers.arxiv_2510_21772.counterexample_momentGrad_center_spread_scaling_fin_two`,
     `Papers.arxiv_2510_21772.not_exists_cubic_decay_center_spread_remainder`,
     `Papers.arxiv_2510_21772.counterexample_momentProxy_grad_center_spread_scaling_fin_two`, and
     `Papers.arxiv_2510_21772.not_exists_cubic_decay_momentProxy_remainder`).
     Because $\Theta(\|W\|_2^{-1})$ satisfies the same $\mathcal{O}(K / \|W\|_2)$ bound with an
     $n$-independent constant, the headline spread-regime inequality holds for both the dominant
     and full gradients (`Papers.arxiv_2510_21772.frobenius_norm_dominantMomentProxyGrad_le_of_spread`,
     `Papers.arxiv_2510_21772.frobenius_norm_gradient_momentProxy_le_of_spread`, and
     `Papers.arxiv_2510_21772.frobenius_norm_gradient_momentProxy_le_of_spread_indep`).
   - *General non-spread dimension factor*: Without the spread assumption (`main.tex:123`), the
     dominant gradient obeys $\|\nabla_W^{\mathrm{dom}}\rho_{\mathrm{moment}}(W)\|_F \le
     \frac{C'}{\sqrt{n}\,\epsilon} K \|W\|_2$ with $n$-independent $C' = 4 e^{|\beta| K} K^2$
     (`Papers.arxiv_2510_21772.frobenius_norm_dominantMomentProxyGrad_le_general`), whereas
     because $\|\nabla_W c\|_F, \|\nabla_W d\|_F \le \sqrt{2}\|W\|_2$ do not decay as $1/\sqrt{n}$,
     the full gradient obeys $\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le
     \frac{(1/\sqrt{n} + \sqrt{2}) C'}{\epsilon} K \|W\|_2$
     (`Papers.arxiv_2510_21772.frobenius_norm_gradient_momentProxy_le_general` and
     `Papers.arxiv_2510_21772.frobenius_norm_gradient_momentProxy_le_general_indep`;
     counterexample to an $n$-independent $1/\sqrt{n}$ factor for the full gradient when $d = \epsilon$:
     `Papers.arxiv_2510_21772.not_exists_inv_sqrt_card_general_moment_grad_bound`).

4. **Section 4 (`main.tex:155, 159, 244–274`, `arXiv:2510.21772v1`) — layerwise Jacobian factor ordering and preactivation pairing**:
   For heterogeneous layers $W_\ell \in \mathbb{R}^{d_\ell \times d_{\ell-1}}$ and
   $D_\ell(x) \in \mathbb{R}^{d_\ell \times d_\ell}$, the forward chain rule gives
   $J_\ell(x) = D_\ell(x) W_\ell$ (`main.tex:155`, `Papers.arxiv_2510_21772.annChainLayerJacobian`,
   verified via `Papers.arxiv_2510_21772.hasFDerivAt_annChain_realize`), whereas the right-multiplied
   pairing $W_{\ell+1} D_\ell(x)$ appears in preactivation backpropagation
   $\partial\mathcal{L}/\partial h_{\ell+1} = (W_{\ell+2} D_{\ell+1})^{\mathsf{T}}
   \partial\mathcal{L}/\partial h_{\ell+2}$ (`main.tex:244–274`,
   `Papers.arxiv_2510_21772.preActAdjointAt_lt`,
   `Papers.arxiv_2510_21772.norm_preActAdjointAt_hiddenAct_le`). Even on square layers,
   $D_\ell W_\ell \ne W_\ell D_\ell$ (`Papers.arxiv_2510_21772.counterexample_layerwise_order_fin_two`),
   and omitting $D_\ell$ from the preactivation factor fails
   (`Papers.arxiv_2510_21772.counterexample_cor_grad_preact_missing_D_ell_fin_two`). Both factor
   orderings (`networkJacobianChain` and `networkJacobian`) and both post-activation and
   preactivation backpropagation bounds are formalized in full generality.

## Module Structure

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2510_21772/Method.lean`](Papers/arxiv_2510_21772/Method.lean) | Section 2, Appendix A, Proposition 1 (Appendix B.4), Appendix C | Gram matrix, `Matrix.spectralNorm` / `Matrix.minSingularValue` (`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`) / `Matrix.pinvL2CondNumber` (`PaperLib.NumericalAnalysis.PseudoinverseConditioning`) / `Matrix.l2CondNumber`, $\rho_{\mathrm{cond}}$, $\widehat{G}$, Chebyshev moments $s_k$, $\rho_{\mathrm{moment}}$, heterogeneous & `ANN` objectives, capped mixing & Algorithm 1, $s_0, s_1, s_2$ & spectral variance, orthogonal invariance (`pinvL2CondNumber_orthogonal_invariance`), $\kappa(G) = \kappa(W)^2$ (`pinvL2CondNumber_gramMatrix_eq_sq`, `l2CondNumber_gramMatrix_eq_sq` via `Matrix.l2CondNumber_transpose_mul_self` from `PaperLib.Analysis.Matrix.UnitarySVD`) |
| [`Papers/arxiv_2510_21772/ConditionProxyFlow.lean`](Papers/arxiv_2510_21772/ConditionProxyFlow.lean) | Section 3 (Theorem 1, Corollary 1), Appendix B.1 (Lemma 2), Appendix B.2 | Fréchet differentiability and Frobenius gradient of simple Gram eigenvalues, singular values, and $\rho_{\mathrm{cond}}$, squared gradient norm, gradient-flow monotone descent & `TauCeti` bridges, $\log \kappa(W)$ control via `Matrix.pinvL2CondNumber` (`log_pinvL2CondNumber_eq_condProxy_add`, `condProxy_lt_log_pinvL2CondNumber`, `log_pinvL2CondNumber_gradientFlow_le`) and $\epsilon \to 0^+$ limit |
| [`Papers/arxiv_2510_21772/MomentGradient.lean`](Papers/arxiv_2510_21772/MomentGradient.lean) | Section 3 (Lemma 1, Remark 1), Appendix B.3 | Matrix polynomial trace gradient, Rivlin Chebyshev derivative identity $T_k' = k U_{k-1}$ and $[-1, 1]$ bounds, exact $\nabla c$ and $\nabla d$ gradients, dominant and full moment gradient formulas, $O(K / \|W\|_2)$ spread bound, and general non-spread bounds |
| [`Papers/arxiv_2510_21772/ChainAdjoints.lean`](Papers/arxiv_2510_21772/ChainAdjoints.lean) | Section 4 (Chain Rule & Backpropagation) | Layerwise realization, pre/post-activation traces, tail realization & loss functionals, `sqErrorLoss`, `dotCLM`, reverse-mode `adjointAt`, and `hasFDerivAt_tailLossFrom` on canonical `NeuralNetwork.ANNChain` |
| [`Papers/arxiv_2510_21772/LayerwiseJacobian.lean`](Papers/arxiv_2510_21772/LayerwiseJacobian.lean) | Section 4 (Proposition 2, Corollary 2) | Multiplicative singular-value bounds (reusing `Matrix.minSingularValue_mul_norm_le` from `PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching` and `Matrix.spectralNorm_one` from `PaperLib.Analysis.Matrix.OrthogonalPerturbation`), heterogeneous feedforward & `ANNChain` Fréchet derivatives, `Matrix.pinvL2CondNumber` product bound (`pinvL2CondNumber_annChainJacobian_le`, `pinvL2CondNumber_annChainJacobian_hiddenAct_le`), and post-activation / preactivation backpropagated gradient bounds (`norm_adjointAt_le_prod_pinvL2CondNumber`, `norm_preActAdjointAt_hiddenAct_le`) |
| [`Papers/arxiv_2510_21772/Witnesses.lean`](Papers/arxiv_2510_21772/Witnesses.lean) | Section 3 / Appendix B.1 & B.3 Witnesses & Note 3 Counterexamples | Explicit joint non-vacuity witnesses (`condProxy_simple_witness_fin_two`, `condProxy_gradientFlow_witness_fin_two`, `momentProxy_spread_witness_fin_two`) for Appendix B.1 (Lemma 2), Theorem 1, Corollary 1, and Lemma 1 / Appendix B.3, plus Note 3a/3b scaling counterexamples |
| [`Papers/arxiv_2510_21772/LayerwiseWitnesses.lean`](Papers/arxiv_2510_21772/LayerwiseWitnesses.lean) | Section 4 Witness & Notes 1, 2, 4 Counterexamples | Explicit joint non-vacuity witness (`annChain_layerwise_backprop_witness`) for Section 4 (`NeuralNetwork.ANNChain`, Proposition 2 & Corollary 2) and counterexamples for Notes 1, 2, and 4 (`counterexample_prop_layerwise_printed_le_fin_two`, `counterexample_prop_layerwise_opNorm_lower_bound_fin_two`, `counterexample_layerwise_order_fin_two`, `counterexample_cor_grad_preact_missing_D_ell_fin_two`) |
| [`Papers/arxiv_2510_21772.lean`](Papers/arxiv_2510_21772/) | Top-level entry point | Re-exports all modules of the formalization |

## Source & Attribution

- **Title**: *Chebyshev Moment Regularization (CMR): Condition-Number Control with Moment Shaping*
- **Author(s)**: Jinwoo Baek
- **Copyright**: Copyright © 2025 Jinwoo Baek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21772 (`arXiv:2510.21772v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
