# Numerical Fragility in Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Jinwoo Baek
- **Title**: *Numerical Fragility in Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization*
- **Source**: `arXiv:2510.21770v2` (`https://arxiv.org/abs/2510.21770`)
- **Umbrella module**: `Papers.arxiv_2510_21770` (`Papers/arxiv_2510_21770.lean`)

## Formalization Notes

**Paper**: Jinwoo Baek, *"Numerical Fragility in Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization"*, `arXiv:2510.21770v2`.

The notes below record one mathematical discrepancy in `camera_ready.tex` (`arXiv:2510.21770v2`) where Lemma 6 in Appendix A.7 does not hold literally under the paper's standing assumptions, together with the compiling Lean counterexample and sharp corrected bound in `Papers/arxiv_2510_21770/SoftmaxAndDropout.lean`.

---

### 1. Missing Norm-Ratio Factor in Appendix A.7 Post-Softmax Attention Dropout Lemma (Lemma 6)

- **Source location**: `camera_ready.tex` (`arXiv:2510.21770v2`), Appendix A.7, Lemma 6 (*Attention dropout does not worsen $\kappa_{\mathrm{softmax}}$*, lines 2201–2204), accompanying Remark 1 (lines 2194–2199).
- **Description**: Under post-softmax inverted dropout $P' = \mathrm{Drop}_p(P) = (M / p) \odot P$ with keep probability $p \in (0, 1)$ and binary mask $M \in \{0, 1\}^{n \times n}$, Lemma 6 in Appendix A.7 states that if post-softmax dropout is applied with a fixed mask, then
  $$\kappa'_{\mathrm{softmax}} \le \kappa_{\mathrm{softmax}},$$
  with the sketch asserting that $J(P') = \mathrm{Diag}(M / p) J(P)$ and $\|P'\| = \|(M / p) \odot P\|$, so the $(1 / p)$ factors cancel in the ratio $\kappa'_{\mathrm{softmax}} = (\|S\| / \|P'\|) d'_{\mathrm{smx}}$.

  While the directional derivative differential norm satisfies
  $$d'_{\mathrm{smx}} = \max_{1 \le i \le n} \bigl\|\mathrm{Diag}(M_{i:} / p) J(P_{i:})\bigr\|_2 \le \frac{1}{p} d_{\mathrm{smx}}$$
  (formalized in `Papers.arxiv_2510_21770.l2OpNorm_diagonal_mask_mul_le`), masking zero entries reduces the Frobenius norm $\|P'\| = \|(M / p) \odot P\|$ below $\frac{1}{p} \|P\|$ whenever $M$ drops positive entries of $P$. Consequently, the $(1 / p)$ factors cancel only when $M$ is identically $1$ (no entries dropped); for sparse masks, $\|P'\|$ shrinks faster than $d'_{\mathrm{smx}}$ and $\kappa'_{\mathrm{softmax}}$ can strictly exceed $\kappa_{\mathrm{softmax}}$.
- **Lean counterexample** (`Papers/arxiv_2510_21770/SoftmaxAndDropout.lean`):
  - `Papers.arxiv_2510_21770.exists_post_softmax_dropout_kappa_increase`: takes the $2 \times 2$ constant score matrix $S = \mathbf{1}_{2 \times 2}$ (so $P = \mathrm{softmax}(S)$ has every entry equal to $1 / 2$, $\|S\| = 2$, $\|P\| = 1$, and $d_{\mathrm{smx}} = 1 / 2$), keep probability $p = 1 / 2 \in (0, 1)$, and binary mask $M = E_{00}$ (retaining entry $(0, 0)$ and zeroing the remaining three entries). Under these standing and local assumptions, $P' = E_{00}$ satisfies $\|P'\| = 1$ and $d'_{\mathrm{smx}} = 1 / \sqrt{2}$, yielding
    $$\kappa_{\mathrm{softmax}} = 1 < \sqrt{2} = \kappa'_{\mathrm{softmax}}.$$
- **Amended formulation** (`Papers/arxiv_2510_21770/SoftmaxAndDropout.lean`):
  - `Papers.arxiv_2510_21770.post_softmax_dropout_kappa_le`: proves the sharp corrected bound
    $$\kappa'_{\mathrm{softmax}} \le \frac{\|P\|}{p \|P'\|} \kappa_{\mathrm{softmax}}$$
    for every mask $M$ with $0 \le M_{ij} \le 1$ and rate $p > 0$ whenever $\|P'\| > 0$.
  - `Papers.arxiv_2510_21770.post_softmax_dropout_kappa_full_mask`: proves exact equality $\kappa'_{\mathrm{softmax}} = \kappa_{\mathrm{softmax}}$ when $M$ is the all-ones mask ($P' = \frac{1}{p} P$).

## Source & Attribution

- **Title**: *Numerical Fragility in Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization*
- **Author(s)**: Jinwoo Baek
- **Copyright**: Copyright © 2026 Jinwoo Baek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21770 (`arXiv:2510.21770v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundational Summary

All declarations in this formalization are verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional open-conjecture hypotheses. Every mathematical definition, lemma, proposition, theorem, corollary, remark, and algorithm in Sections 3–5 and Appendix A.1–A.7 of `camera_ready.tex` (`arXiv:2510.21770v2`) is formalized; Section 6 (Experiments) and Appendix A.8 (Experimental Details) report empirical experiments on synthetic sweeps and GPT-2 / WikiText benchmarks on NVIDIA H100 GPUs and are outside the mathematical formalization scope.

- **Self-attention, softmax Jacobian, and dropout sensitivity** (`SoftmaxAndDropout.lean`, `SelfAttentionError.lean`):
  - Row-wise softmax $\mathcal{S}(S)$ (`Papers.arxiv_2510_21770.rowSoftmax`), row Jacobian $J(p) = \mathrm{Diag}(p) - pp^\top$ (`Papers.arxiv_2510_21770.softmaxJac`), positive semidefiniteness (`Papers.arxiv_2510_21770.softmaxJac_psd`), spectral norm bound $0 \le \|J(p)\|_2 \le 1/2$ (`Papers.arxiv_2510_21770.l2OpNorm_softmaxJac_le_half`), and exact attainment at two-way ties (`Papers.arxiv_2510_21770.l2OpNorm_softmaxJac_twoWayTie`).
  - First-order score GEMM/scaling bound (`Papers.arxiv_2510_21770.score_forward_bound`, Lemma 1), row-wise softmax kernel forward-error transfer (`Papers.arxiv_2510_21770.softmax_kernel_forward_bound`, Lemma 3), row-backward-error GEMM output bound (`Papers.arxiv_2510_21770.gemm_output_forward_bound`, Lemma 2), and Theorem 1 (Self-Attention Forward Error) in both absolute (`Papers.arxiv_2510_21770.self_attention_forward_error_abs`) and relative (`Papers.arxiv_2510_21770.self_attention_forward_error_rel`) forms, plus an explicit $2 \times 2$ non-vacuity witness (`Papers.arxiv_2510_21770.exists_nontrivial_self_attention_error`).
  - Inverted dropout spectral scaling (`Papers.arxiv_2510_21770.l2OpNorm_diagonal_mask_mul_le`, Remark 1), together with a counterexample (`Papers.arxiv_2510_21770.exists_post_softmax_dropout_kappa_increase`) and adjusted formulation (`Papers.arxiv_2510_21770.post_softmax_dropout_kappa_le`) for Lemma 6 in Appendix A.7 (post-softmax dropout); see `## Formalization Notes`.
- **Residual stabilization and depth-wise relaxation** (`NormsAndResidual.lean`):
  - Mixed Frobenius/spectral submultiplicativity (`Papers.arxiv_2510_21770.frobenius_mul_l2OpNorm_le`, `Papers.arxiv_2510_21770.l2OpNorm_mul_frobenius_le`), small-gain invertibility and spectral condition-number (`Matrix.l2CondNumber`) bound $\kappa(I + J_f) \le (1 + \|J_f\|_2) / (1 - \|J_f\|_2)$ (`Papers.arxiv_2510_21770.residual_stabilization`, Theorem 2), depth-wise product bound across $L$ residual blocks (`Papers.arxiv_2510_21770.depthwise_relaxation`, Corollary 1), and first-order expansion $(1 + \rho)/(1 - \rho) = 1 + 2\rho + O(\rho^2)$ (`Papers.arxiv_2510_21770.isBigO_one_add_div_one_sub_sub_linear`).
- **LayerNorm normalization-path error and unified forward stability** (`LayerNormError.lean`, `UnifiedStability.lean`):
  - Five-stage floating-point LayerNorm normalization-path error assembly (`Papers.arxiv_2510_21770.layernorm_forward_error_of_stages`, Proposition 1) in absolute (`Papers.arxiv_2510_21770.layernorm_forward_error_abs`) and relative (`Papers.arxiv_2510_21770.layernorm_forward_error_rel`) forms, exact $\varepsilon$-derivative (`Papers.arxiv_2510_21770.hasDerivAt_lnFactor`), and strict antitonicity of $f_v(\varepsilon) = (\varepsilon + 2v)/(v + \varepsilon)^{3/2}$ on $(0, \infty)$ (`Papers.arxiv_2510_21770.strictAntiOn_lnFactor`).
  - Finite-sum closure of first-order kernel error bounds (`Papers.arxiv_2510_21770.effRemainderClosure`, Lemma 5), linearized multi-layer residual error recursion without small-gain assumptions (`Papers.arxiv_2510_21770.residual_error_recursion_bound`), and the unified forward stability theorem (`Papers.arxiv_2510_21770.unified_forward_stability`, Theorem 3).
- **Risk scores, frozen-scale monotonicity, and BGSS controller** (`SelectiveStabilization.lean`):
  - Layer-wise risk score $G_{\ell,t}$ (`Papers.arxiv_2510_21770.layerRiskScore`), combined predictor $\sum_{\ell=1}^L G_{\ell,t}$ (`Papers.arxiv_2510_21770.unified_relative_bound_in_risk_scores`), LayerNorm dominance ratio $\phi_{\ell,t}$ (`Papers.arxiv_2510_21770.lnDominanceRatio`), frozen-scale derivative, strict antitonicity, and exact reduction identity (`Papers.arxiv_2510_21770.hasDerivAt_frozenLnAbsMag`, `Papers.arxiv_2510_21770.strictAntiOn_frozenLayerRiskScore`, `Papers.arxiv_2510_21770.frozenLayerRiskScore_sub_eq`, Proposition 2).
  - Practical causal surrogates (`Papers.arxiv_2510_21770.surrogateRiskScore`, `Papers.arxiv_2510_21770.surrogateLnDominance`, `Papers.arxiv_2510_21770.surrogateRhoLN`), clipped monotone stabilizer update (`Papers.arxiv_2510_21770.bgssUpdateEps`) with box preservation, minimality, target-ratio achievement, and saturation optimality, top-$B$ cooldown-filtered BGSS step (`Papers.arxiv_2510_21770.bgssStepEps`, `Papers.arxiv_2510_21770.bgssStepCooldown`, Algorithm 1), minibatch median $\varepsilon$-bump policy (`Papers.arxiv_2510_21770.epsBumpUpdate`, Algorithm 2), and an end-to-end two-layer non-vacuity witness (`Papers.arxiv_2510_21770.exists_nontrivial_bgss_stabilization`).

## Section-to-Module Mapping

| Source location (`arXiv:2510.21770v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 3 (Problem Formulation), Section 4.1 (Setup and Notation), Section 4.3 (Residual Relaxation: Thm. 2, Cor. 1), Appendix A.3 | `Papers/arxiv_2510_21770/NormsAndResidual.lean` | `frobenius_mul_l2OpNorm_le`, `l2OpNorm_mul_frobenius_le`, `l2OpNorm_le_frobenius`, `residual_stabilization`, `depthwise_relaxation`, `isBigO_one_add_div_one_sub_sub_linear`, `exists_nontrivial_residual_stabilization` |
| Section 4.2 (Self-Attention Forward Error), Appendix A.1 (Lem. 3, Lem. 4), Appendix A.7 (Remark 1 & Lemma 6) | `Papers/arxiv_2510_21770/SoftmaxAndDropout.lean` | `rowSoftmax`, `softmaxJac`, `softmaxJac_psd`, `l2OpNorm_softmaxJac_le_half`, `l2OpNorm_softmaxJac_twoWayTie`, `softmaxDiffNorm`, `rowSoftmaxDeriv`, `frobenius_rowSoftmaxDeriv_le`, `softmax_kernel_forward_bound`, `invertedDropout`, `l2OpNorm_diagonal_mask_mul_le`, `exists_post_softmax_dropout_kappa_increase`, `post_softmax_dropout_kappa_le`, `post_softmax_dropout_kappa_full_mask` |
| Section 4.2 (Self-Attention Forward Error: Thm. 1), Appendix A.1 (Lem. 1, Lem. 2), Appendix A.2 | `Papers/arxiv_2510_21770/SelfAttentionError.lean` | `attnScores`, `attnProbs`, `attnOutput`, `kappaSoftmax`, `chiScore`, `kappaVal`, `score_forward_bound`, `gemm_output_forward_bound`, `gemm_output_forward_bound_varying`, `frobenius_rowSoftmax_taylor_rem_le`, `self_attention_stage2_softmax`, `self_attention_forward_error_abs`, `self_attention_forward_error_rel`, `exists_nontrivial_self_attention_error` |
| Section 4.4 (LayerNorm Forward Error and $\varepsilon$-Regime Structure: Prop. 1), Appendix A.4 | `Papers/arxiv_2510_21770/LayerNormError.lean` | `layerNormPath`, `layerNorm_eq_layerNormPath_add_bias`, `rhoLN`, `lnFactor`, `hasDerivAt_lnFactor`, `strictAntiOn_lnFactor`, `lnAbsMag`, `lnRelCoeff`, `layernorm_stage2_centering`, `layernorm_stage3_variance`, `layernorm_stage3_rsqrt`, `layernorm_stage4_core`, `layernorm_forward_error_abs`, `layernorm_forward_error_rel`, `layernorm_forward_error_of_stages`, `exists_nontrivial_layernorm_error` |
| Section 4.5 (Unified Forward Stability: Thm. 3), Appendix A.1 (Lem. 5), Appendix A.6 | `Papers/arxiv_2510_21770/UnifiedStability.lean` | `effRemainderClosure`, `attnFragilityCoeff`, `localFragilityMag`, `downstreamTransport`, `residual_error_recursion_bound`, `unified_forward_stability`, `exists_nontrivial_unified_stability` |
| Section 4.6 (From the Unified Bound to a Selective Controller: Prop. 2), Section 5 (Algorithm, Alg. 1), Appendix A.5, Appendix (Alg. 2), Appendix A.7 | `Papers/arxiv_2510_21770/SelectiveStabilization.lean` | `layerRiskScore`, `totalPredictor`, `unified_relative_bound_in_risk_scores`, `lnDominanceRatio`, `frozenLnAbsMag`, `hasDerivAt_frozenLnAbsMag`, `antitoneOn_frozenLnAbsMag`, `strictAntiOn_frozenLnAbsMag`, `frozenLayerRiskScore`, `antitoneOn_frozenLayerRiskScore`, `frozenLayerRiskScore_sub_eq`, `surrogateRiskScore`, `surrogateLnDominance`, `surrogateRhoLN`, `bgssUpdateEps`, `bgssSelectedSet`, `bgssStepEps`, `bgssStepCooldown`, `epsBumpUpdate`, `exists_nontrivial_bgss_stabilization` |
