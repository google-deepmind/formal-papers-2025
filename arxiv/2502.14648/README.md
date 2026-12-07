# Variance Reduction Methods Do Not Need to Compute Full Gradients: Improved Efficiency through Shuffling (`arXiv:2502.14648v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Daniil Medyakov, Gleb Molodtsov, Savelii Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov  
**Source:** `arXiv:2502.14648v2` (https://arxiv.org/abs/2502.14648)

## Overview and Scope

This directory contains a Lean 4 formalization of `arXiv:2502.14648v2` in `namespace Papers.arxiv_2502_14648`. Every mathematical definition, algorithm, lemma, theorem, and proof in Sections 1–6 and Appendices B–E of `arXiv:2502.14648v2` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or unproved `Prop` hypotheses:

- **Sections 1, 4, 5.1 & Appendix B (`Preliminaries.lean`):** Finite-sum optimization setup (`TauCeti.finiteSumObj`, `TauCeti.finiteSumGrad`, `TauCeti.HasLipschitzGrad`, `StrongConvexOn`, `TauCeti.IsPolyakLojasiewicz`), online moving-average full-gradient approximation without storing component gradients (`movingAvgStep`, `movingAvg`), inner-product and discrete Cauchy–Schwarz inequalities, telescoping/linear-rate lemmas, and canonical Krylov/span first-order component-gradient oracle transcripts (`IsFirstOrderTranscriptFrom`, `ValidFirstOrderQueries`).
- **Section 5.2 & Appendix C (`NoFullGradSVRG.lean`):** Algorithm 1 (`No Full Grad SVRG`), one-epoch smoothness descent (Appendix Lemma 5), variance-error recurrences (Lemmas 1–2, Appendix Lemmas 6–7), $\mathcal{O}(n L / \varepsilon^2)$ non-convex stationarity complexity (Theorem 1 / Appendix Theorem 7), and $\mathcal{O}((n L / \mu) \log(1 / \varepsilon))$ strongly convex linear convergence (Theorem 2 / Appendix Theorem 8).
- **Section 5.3 & Appendix D (`NoFullGradSARAH.lean`):** Algorithm 2 (`No Full Grad SARAH`), epoch smoothness descent (Appendix Lemma 8), recursive moving-average drift bounds (Lemmas 3–4, Appendix Lemmas 9–10), $\mathcal{O}(n L / \varepsilon^2)$ non-convex stationarity complexity (Theorem 3 / Appendix Theorem 9), and $\mathcal{O}((n L / \mu) \log(1 / \varepsilon))$ strongly convex linear convergence (Theorem 4 / Appendix Theorem 10).
- **Section 6 & Appendix E (`ZeroChainFunction.lean`, `LowerBound.lean`, `NonOptimality.lean`):** Complete construction and $152$-smoothness proof of the Arjevani–Carmon zero-chain hard instance and arbitrary component subset sums (Appendix Lemma 11), random-reshuffling hit-time combinatorics, deterministic and randomized $\Omega(L \Delta / \varepsilon^2)$ first-order oracle lower bounds (Theorem 5 / Appendix Theorem 11), attained infimal smoothness constants and RMS comparison $\hat{L} \le L_{\mathrm{eff}} \le L$ (Appendix Lemma 12), embedding of mini-batch SPIDER (`PaperLib.Optimization.FirstOrder.AverageSmoothSpider`) into `IsFirstOrderTranscriptFrom`, and impossibility of $\Omega(n^p L \Delta / \varepsilon^2)$ first-order oracle lower bounds for any $p > 1/2$ (Theorem 6 / Appendix Theorem 12).

Section 7 and Appendix A report empirical image-classification training curves (ResNet-18 on CIFAR-10/CIFAR-100 and Swin Transformer on Tiny ImageNet) and contain no mathematical theorems. Minor appendix proof/exponent discrepancies and their formal counterexamples are documented in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2502_14648/Preliminaries.lean) | Hilbert-space inequalities `(Scalar)`–`(PL)`, moving-average recursion (Eqs. (5)–(6)), complexity helpers, and `IsFirstOrderTranscriptFrom` / `ValidFirstOrderQueries`. |
| [`NoFullGradSVRG.lean`](Papers/arxiv_2502_14648/NoFullGradSVRG.lean) | `No Full Grad SVRG` (Algorithm 1), Appendix Lemma 5, Lemmas 1–2 (Appendix Lemmas 6–7), and Theorems 1–2 (Appendix Theorems 7–8). |
| [`NoFullGradSARAH.lean`](Papers/arxiv_2502_14648/NoFullGradSARAH.lean) | `No Full Grad SARAH` (Algorithm 2), Appendix Lemma 8, Lemmas 3–4 (Appendix Lemmas 9–10), and Theorems 3–4 (Appendix Theorems 9–10). |
| [`ZeroChainFunction.lean`](Papers/arxiv_2502_14648/ZeroChainFunction.lean) | Cutoff $\Psi$, antiderivative $\Phi$, zero-chain components $l_j$ and objective $l$, progress $\mathrm{prog}$, subset $152$-smoothness (Appendix Lemma 11), $\Delta_0 = 12$, $G_0 = 23$, and $\|\nabla l(x)\|_\infty \ge 1$. |
| [`LowerBound.lean`](Papers/arxiv_2502_14648/LowerBound.lean) | `IsZeroRespectingTranscript`, transcript embeddings for Algorithms 1 & 2, block-partitioned and uniform zero-chain instances, shuffling identities, and Theorem 5 (Appendix Theorem 11). |
| [`NonOptimality.lean`](Papers/arxiv_2502_14648/NonOptimality.lean) | Effective smoothness constants (Appendix Assumptions 3 and 4), Appendix Lemma 12, SPIDER transcript bridge, and Theorem 6 (Appendix Theorem 12). |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2502.14648v2`) | Lean Declaration(s) in `Papers.arxiv_2502_14648` |
|:--- |:--- |
| Eqs. (5)–(6) | `movingAvgStep`, `movingAvg`, `movingAvg_eq_inv_smul_sum`, `movingAvg_fin_eq_inv_smul_sum` |
| Appendix B (`(Scalar)`–`(PL)`) | `scalar_two_mul_inner_le`, `two_mul_inner_eq_norm_sq`, `norm_add_sq_le_quad`, `norm_sum_sq_le_card_mul_sum`, `strongConvexOn_finiteSumObj`, `isPolyakLojasiewicz_of_strongConvexOn` |
| Algorithm 1 | `nfgSvrgStepV`, `nfgSvrgInner`, `nfgSvrgState`, `nfgSvrgRef`, `nfgSvrgApprox`, `nfgSvrgPoint`, `nfgSvrgGradEst`, `nfgSvrgOracleCalls` |
| Appendix Lemma 5 | `nfgSvrg_one_epoch_descent` |
| Lemma 1 (Appendix Lemma 6) | `nfgSvrg_grad_avg_err_le` |
| Lemma 2 (Appendix Lemma 7) | `nfgSvrg_epoch_drift_le`, `nfgSvrg_approx_err_le`, `nfgSvrg_grad_err_le_step` |
| Theorem 1 (Appendix Theorem 7) | `nfgSvrg_nonconvex_avg_grad_sq_le`, `nfgSvrg_nonconvex_complexity` |
| Theorem 2 (Appendix Theorem 8) | `nfgSvrg_stronglyConvex_subopt_le`, `nfgSvrg_stronglyConvex_complexity` |
| Algorithm 2 | `NFGSarahInnerState`, `nfgSarahInnerStep`, `nfgSarahInnerIter`, `nfgSarahEpoch`, `nfgSarahEpochX`, `nfgSarahEpochV`, `nfgSarahInnerX`, `nfgSarahInnerV`, `nfgSarahInnerTildeV` |
| Appendix Lemma 8 | `nfgSarah_epoch_descent_le` |
| Lemma 3 (Appendix Lemma 9) | `nfgSarah_avg_grad_diff_sum_eq`, `nfgSarah_avg_grad_err_le_step` |
| Lemma 4 (Appendix Lemma 10) | `nfgSarah_avg_grad_err_le` |
| Theorem 3 (Appendix Theorem 9) | `nfgSarah_nonconvex_avg_grad_sq_le`, `nfgSarah_nonconvex_complexity` |
| Theorem 4 (Appendix Theorem 10) | `nfgSarah_stronglyConvex_subopt_le`, `nfgSarah_stronglyConvex_complexity` |
| Appendix Lemma 11 & zero-chain properties | `hasLipschitzGrad_sum_zeroChainComp`, `hasLipschitzGrad_zeroChainComp`, `hasLipschitzGrad_zeroChain`, `zeroChain_zero_sub_le`, `norm_zeroChainGrad_coord_le`, `one_le_norm_zeroChainGrad_of_last_eq_zero`, `zeroChainProg_zeroChainGrad_le` |
| Theorem 5 (Appendix Theorem 11) & shuffling combinatorics | `hasLipschitzGrad_lowerBoundComp`, `lowerBoundComp_suboptimality_le`, `shuffling_hit_prob_eq_inv`, `shuffling_expected_queries_eq`, `thm_lower_bound_deterministic`, `thm_lower_bound_randomized`, `nfgSvrg_lower_bound_oracle_calls`, `nfgSarah_lower_bound_oracle_calls` |
| Appendix Assumptions 3 & 4, Appendix Lemma 12 | `effectiveSmoothConst`, `effectiveMaxSmoothConst`, `effectiveWeightedAvgSmoothConst`, `effectiveUniformAvgSmoothConst`, `lemma_ineq_L`, `lemma_ineq_L_uniform` |
| Theorem 6 (Appendix Theorem 12) | `spiderOutput_exists_isFirstOrderTranscriptFrom`, `spider_firstOrder_upper_bound`, `thm_non_optimality_subpass`, `thm_non_optimality_subpass_randomized`, `thm_non_optimality_asymptotic`, `thm_non_optimality_asymptotic_randomized`, `thm_non_optimality_subpass_eventually`, `thm_non_optimality_asymptotic_eventually` |

## Formalization Notes

**Paper:** Daniil Medyakov, Gleb Molodtsov, Savelii Chezhegov, Alexey Rebrikov, and Aleksandr Beznosikov, *"Variance Reduction Methods Do Not Need to Compute Full Gradients: Improved Efficiency through Shuffling"*, `arXiv:2502.14648v2` (https://arxiv.org/abs/2502.14648).

Below we record minor mathematical discrepancies in compiled appendix statements and intermediate proof steps of `arXiv:2502.14648v2`, together with the genuine-carrier counterexamples and adjusted formulations formalized in `namespace Papers.arxiv_2502_14648`. None of these items affect the main-text complexity rates in Theorems 1–6.

1. **Contraction exponent $S$ vs. $S + 1$ in the proofs of Appendix Theorems 8 and 10 (`aistats2026.tex`, around lines 1126 and 1437 of `arXiv:2502.14648v2`).**
   In the unrolled contractions inside the proofs of Appendix Theorem 8 (`No Full Grad SVRG`, around line 1126) and Appendix Theorem 10 (`No Full Grad SARAH`, around line 1437) rather than in their theorem statements, the linear contraction factor is written with exponent $S + 1$:
   $$f(\omega_{S+1}) - f(x^*) \le \left(1 - \frac{\gamma \mu n}{2}\right)^{S+1} \Delta_0 \quad \text{and} \quad f(x_{S+1}^0) - f(x^*) \le \left(1 - \frac{\gamma \mu (n + 1)}{2}\right)^{S+1} \Delta_0.$$
   Because epoch $s = 0$ initializes $v_0 = 0$ and therefore leaves $\omega_1 = x_0$ in Algorithm 1 and $x_1^0 = x_0$ in Algorithm 2, there are $S$ contraction transitions from $\Delta_0$ to $\Delta_S$. At $S = 0$ on the $1$-smooth, $1$-strongly convex $n = 2$ finite sum $f_0(x) = (x - 1)^2 / 2$, $f_1(x) = (x + 1)^2 / 2$ with $x^* = 0$ and $x_0 \ne 0$, the literal $S + 1$ bound is strictly violated (`Papers.arxiv_2502_14648.nfgSvrg_nondegenerate_witness` and `Papers.arxiv_2502_14648.nfgSarah_theorem4_succ_exponent_counterexample`). The sharp exponent is $S$, proved in `Papers.arxiv_2502_14648.nfgSvrg_stronglyConvex_subopt_le` and `Papers.arxiv_2502_14648.nfgSarah_stronglyConvex_subopt_le`, yielding the $\mathcal{O}((n L / \mu) \log(1 / \varepsilon))$ oracle complexity of main-text Theorems 2 and 4 (`nfgSvrg_stronglyConvex_complexity` and `nfgSarah_stronglyConvex_complexity`).

2. **Appendix D update summary and intermediate proof steps in Appendix Lemmas 9 and 10 (`aistats2026.tex`, lines 1093, 1097, 1158–1160, and 1219 of `arXiv:2502.14648v2`).**
   - *Appendix D update summary (lines 1093 and 1097):* The appendix summary writes $x_s^0 = x_{s-1}^n$ instead of $x_{s-1}^{n+1}$ (Algorithm 2, line 12) and $\nabla f_{\pi_s^t}(\omega_s)$ instead of $\nabla f_{\pi_s^t}(x_s^{t-1})$ (Algorithm 2, line 9). Both Appendix Lemmas 9 and 10 and our formalization follow Algorithm 2.
   - *Step `(i)` in the proof of Appendix Lemma 9 (main-text Lemma 3, lines 1158–1160):* The intermediate step bounds $\left\|\frac{1}{n}\sum_{t=1}^n (n - t + 1) a_t\right\|^2 \le \left\|\sum_{t=1}^n a_t\right\|^2$ for $a_t = \nabla f_{\pi_s^t}(x_s^t) - \nabla f_{\pi_s^t}(x_s^{t-1})$. When consecutive inner gradient increments have opposite signs along a $1$-smooth bounded-below `No Full Grad SARAH` trajectory ($n = 2$, $f_0(x) = x^2 / 2$, $f_1(x) = \cos x$, $\gamma = 1 / 60 \le 1 / (20 L (n + 1))$, $x_0 = 1$, $s = 1$), this inequality fails strictly (`Papers.arxiv_2502_14648.nfgSarah_lemma5_step_i_counterexample`). Applying the discrete Cauchy–Schwarz inequality directly to the weighted sum establishes the exact statement of Lemma 3 / Appendix Lemma 9 without modification (`Papers.arxiv_2502_14648.nfgSarah_avg_grad_err_le_step`).
   - *Intermediate display in the proof of Appendix Lemma 10 (main-text Lemma 4, line 1219):* The intermediate inequality $\sum_{t=1}^n \|x_s^0 - x_{s-1}^0\|^2 \le \frac{9}{2}\gamma^2 n^3 \|v_{s-1}\|^2$ omits the initial inner step $x_{s-1}^0 \to x_{s-1}^1 = x_{s-1}^0 - \gamma v_{s-1}$ and fails at $n = 1$ on $f_0(x) = -\cos x$ with $\gamma = 1 / 3 \le 1 / (3 L)$ and $x_0 = 5\pi / 6$ (`Papers.arxiv_2502_14648.nfgSarah_lemma6_ineq12_counterexample`). Keeping balanced Young weights across $(x_s^t - x_s^0) + (x_s^0 - x_{s-1}^0)$ proves the exact statement of Lemma 4 / Appendix Lemma 10 for all $n \ge 1$ under $\gamma \le 1 / (3 L)$ (`Papers.arxiv_2502_14648.nfgSarah_avg_grad_err_le`).

3. **Intermediate coordinate-progress claims in the proof of Theorem 5 / Appendix Theorem 11 (`aistats2026.tex`, lines 1451 and 1459 of `arXiv:2502.14648v2`).**
   - *Line 1451:* On the modulo-$n$ block-partitioned zero-chain objective, the display writes $\mathrm{prog}(\nabla f_i(x)) = \mathrm{prog}(x) + 1$ whenever $i = \mathrm{prog}(x) \bmod n$. Because the cutoff $\Psi(z)$ vanishes for $|z| \le 1/2$, when the leading nonzero coordinate of $x$ has magnitude at most $C / 2$ (e.g., $n = d = 2$, $L = 152$, $C = 1$, $x = (1/4, 0)$), the active block gradient vanishes and $\mathrm{prog}(\nabla f_i(x)) = 0 < \mathrm{prog}(x) + 1$ (`Papers.arxiv_2502_14648.lowerBoundComp_prog_eq_counterexample`). In general $\mathrm{prog}(\nabla f_i(x)) \le \mathrm{prog}(x) + 1$ (`Papers.arxiv_2502_14648.zeroChainProg_lowerBoundCompGrad_le`), with exact equality at $x = 0$, $i = 0$ (`Papers.arxiv_2502_14648.zeroChainProg_lowerBoundCompGrad_zero_eq_one`).
   - *Line 1459:* After showing that the expected epoch query position of a target block under uniform random reshuffling is $(n + 1) / 2 \le n$, line 1459 states deterministically that after $T$ shuffling oracle calls an algorithm can change at most $T / n$ coordinates of $x$. Under the identity permutation $\pi_0 = \mathrm{id}$ on $n = d = 2$, $L = 152$, $C = 1$, a $2$-query zero-respecting trajectory reaches $\mathrm{prog}(\hat{x}) = 2 > 2 / 2$ (`Papers.arxiv_2502_14648.lowerBoundComp_shuffling_two_calls_prog_two`). Theorem 5 (Appendix Theorem 11) itself ($N_c = \Omega(L \Delta / \varepsilon^2)$) holds unconditionally for all deterministic and randomized zero-respecting and Krylov/span first-order algorithms via the scaled $n$-component zero-chain problem (`Papers.arxiv_2502_14648.thm_lower_bound_deterministic` and `Papers.arxiv_2502_14648.thm_lower_bound_randomized`).

## Source & Attribution

- **Title:** *Variance Reduction Methods Do Not Need to Compute Full Gradients: Improved Efficiency through Shuffling*
- **Authors:** Daniil Medyakov, Gleb Molodtsov, Savelii Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov
- **Copyright:** Copyright © 2026 Daniil Medyakov, Gleb Molodtsov, Savelii Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov
- **Source:** https://arxiv.org/abs/2502.14648 (`arXiv:2502.14648v2`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original work is licensed "as-is" without representations, warranties, or conditions of any kind, as set forth in `CC BY 4.0` Section 5 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice:** This directory and `Papers/arxiv_2502_14648.lean` constitute an adapted work (AI-generated Lean 4 formalization and accompanying documentation) translated and adapted from the `arXiv:2502.14648v2` LaTeX preprint source in the source archive.
- **Non-Endorsement:** Nothing in this adaptation constitutes or implies endorsement by, or affiliation with, the original authors or licensors.
