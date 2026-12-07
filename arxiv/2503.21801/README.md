# Efficient Joint Prediction of Multiple Future Tokens (`arXiv:2503.21801`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, separation analysis, light-module
properties, and computational complexity theorem in Kwangjun Ahn, Alex Lamb, and John Langford,
*Efficient Joint Prediction of Multiple Future Tokens* (`arXiv:2503.21801`).

All definitions and theorems live inside `namespace Papers.arxiv_2503_21801` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Joint Prediction of Multiple Future Tokens*
- **Author(s)**: Kwangjun Ahn, Alex Lamb, John Langford
- **Copyright**: Copyright © 2025 Kwangjun Ahn, Alex Lamb, John Langford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21801 (`arXiv:2503.21801v1`); arXiv:2503.21801
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all compiled mathematical definitions, constructions, separation results,
and theorems in `main.tex` (`arXiv:2503.21801`):

- **Section 2.1 & Section 4.2 (`Objectives.lean`)**: Formalizes next-token prediction loss
  $\mathcal{L}_{\mathrm{NTP}}$, teacher-forced multi-token prediction loss
  $\mathcal{L}_{\mathrm{MTP}}$ (Eq. (1)), the combined training objective, naive joint support
  cardinality $|V|^D$, the chain-rule joint window distribution `jointWindowPMF`, and Gibbs
  optimality showing that minimizing the combined JTP objective for any $\lambda > 0$ recovers the
  exact $(D+1)$-token conditional joint distribution (short-horizon belief state).
- **Section 2.2 (`MarginalSeparation.lean`)**: Formalizes the 7-token binary sequence
  counterexample comparing independent-marginal multi-token prediction (Gloeckle et al., 2024)
  against JTP. Proves that all four conditional future marginals $x_4, x_5, x_6, x_7$ are uniform
  and have zero mutual information with $(x_1, x_2, x_3)$, so a constant encoder into `Unit`
  attains the global minimum $4\log 2$ of the marginal objective; by contrast, the joint future
  $(x_4, x_5, x_6, x_7)$ uniquely determines $(x_1, x_2, x_3)$ with $3$ bits of mutual information,
  forcing any optimal depth-3 JTP encoder to be injective on $\{0, 1\}^3$ (at least $8$ hidden
  states) and incurring a strict $3\log 2$ joint cross-entropy penalty for any prefix-independent
  predictor.
- **Section 2.3 (`LightModule.lean`)**: Formalizes the concrete single-layer scaled dot-product
  self-attention $\mathsf{Fetch}$ module (Eqs. (3)–(5)), proves causal prefix sharing across
  $j = 0, \dots, D$, and proves that single-vector self-attention in Eq. (5) reduces identically to
  the linear value projection independently of query/key weights and scaling.
- **Section 4.1 (`Complexity.lean`)**: Formalizes **Theorem 4.1** and its
  interpretation regime $D \in (1, c\sqrt{TL})$. Proves via Fréchet differentiation (`HasFDerivAt`)
  that the full NTP + depth-$D$ JTP gradient factors through a single evaluation of the main
  Transformer Jacobian composed with the summed bottleneck cotangent; builds a bottom-up operation
  counter over layers, sequence positions, and causal attention pairs; proves both explicit
  non-asymptotic two-sided bounds for all $T, L, D \ge 1$ and sharp `Asymptotics.IsTheta` /
  `Asymptotics.IsBigO` scaling (`O(T² L + T D²)`, `O(T D)`, and `O(T L / D + D)`); and proves the
  negligible-overhead bound, AM-GM optimality of $D = \sqrt{TL}$, and exact NTP improvement
  condition $D^2 < TL(D - 1)$.

Sections 3 (star-graph training experiments and Table 1) and 5 (FineWeb GPT-2 sanity-check
experiments and Table 2) report empirical measurements without mathematical theorems and are
outside the scope of theorem formalization; `%`-commented draft material in `main.tex:472-528` is
excluded from the compiled source. In Section 2.2 (`main.tex:244-250`), the informal phrasing
"sampled uniformly between $0$ and $1$" with cases $x_4 = 1$ and $x_4 = 0$ is formalized on the
binary token alphabet `Fin 2`.

## Module Structure

- `Papers/arxiv_2503_21801.lean`: Public umbrella re-exporting all submodules.
- `Papers/arxiv_2503_21801/Objectives.lean`: JTP objectives, chain-rule distribution, and Gibbs
  belief-state recovery.
- `Papers/arxiv_2503_21801/MarginalSeparation.lean`: Section 2.2 seven-token marginal-vs-joint
  separation theorems.
- `Papers/arxiv_2503_21801/LightModule.lean`: Section 2.3 single-layer self-attention `Fetch`
  instantiation.
- `Papers/arxiv_2503_21801/Complexity.lean`: Theorem 4.1, bottleneck
  backpropagation factorization, exact FLOP/gradient accounting, and regime analysis.

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2503_21801.*`) |
| :--- | :--- |
| §2 NTP & training loss (`main.tex:181-196`) | `ntpLoss`, `nextTokenLoss`, `trainingLoss` |
| §2.1 Naive support `\|V\|^D` (`main.tex:205`) | `card_jointWindow` |
| §2.1 Eq. (1) & `Fetch` loss (`main.tex:208-225`) | `JTPPredictor`, `mtpStepLoss`, `mtpLoss`, `jointWindowPMF`, `jointWindowPMF_apply`, `neg_log_jointWindowPMF_eq_ntp_add_mtp` |
| §2.2 Seven-token example (`main.tex:242-252`) | `sevenTokenDist`, `prefixFutureDist`, `condFutureDist`, `condFutureDist_marginal_eq_uniform`, `mutualInfo_prefix_futureToken_eq_zero`, `expectedMarginalMTPLoss_ge`, `expectedMarginalMTPLoss_constant_encoder`, `condFutureDist_injective`, `mutualInfo_prefixFutureDist_eq_three`, `jtp_optimal_requires_injective_encoder`, `exists_optimal_jtpPredictor_sevenToken`, `prefixIndependent_joint_nll_ge` |
| §2.3 Eqs. (3)–(5) light module (`main.tex:276-293`) | `SelfAttentionLayer`, `intermediateVec`, `fetchLight`, `ntpLossLight`, `SelfAttentionLayer.causalApply_eq_applyLast_prefix`, `SelfAttentionLayer.applyLast_single_eq_valueProj`, `fetchLight_zero_eq`, `ntpLossLight_eq_valueProj` |
| §4.1 Proof bottleneck gradient sharing (`main.tex:458`) | `jtpObjectiveFn`, `bottleneckCotangent`, `hasFDerivAt_jtpObjectiveFn_bottleneck` |
| §4.1 Theorem 4.1 (`\label{thm:comp}`, `main.tex:440-449`) | `TransformerDimensions`, `causalSelfAttnLayerFlops`, `mainTransformerFlops`, `jtpHeadFlops`, `jtpTotalFlops`, `jtpExtraGradientCount`, `jtpTotalGradientCount`, `jtpFlopsPerGradient`, `jtpTotalFlops_bounds`, `jtpFlopsPerGradient_bounds`, `theorem_comp_isTheta`, `theorem_comp` |
| §4.1 Interpretation regime (`main.tex:451-455`) | `totalComp_le_of_depth_le_sqrt`, `flopsPerGrad_ge_two_sqrt`, `flopsPerGrad_eq_two_sqrt_iff`, `flopsPerGrad_lt_ntp_iff` |
| §4.2 Joint distribution & belief state (`main.tex:466-468`) | `expectedWindowJTPLoss_ge_weightedEntropy`, `expectedWindowJTPLoss_eq_weightedEntropy_iff` |
