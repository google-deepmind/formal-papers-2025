# Initialization and training of matrix product state probabilistic models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training of matrix product state probabilistic models* (`arXiv:2505.06419v1`).

## Overview & Module Map

All declarations live strictly inside `namespace Papers.arxiv_2505_06419` on canonical `Mathlib` and `PaperLib` carriers (`TensorTrain.TTDecomposition`, `TensorTrain.ttSketchFromMoments`, `TensorTrain.ttSketchEstimator`, `QuantumInformation.QubitSpace`, `InformationTheory.discreteKLDiv`, `Matrix.pinv`, `ProbabilityTheory.empiricalMean`, `ProbabilityTheory.finTvDist`, `ProbabilityTheory.isingSpin`):

- [`Papers/arxiv-2505.06419.lean`](Papers/arxiv_2505_06419/): root module exporting all eight submodules below.
- [`BornMachine.lean`](Papers/arxiv_2505_06419/BornMachine.lean): MPS Born machine probabilistic ansatz (Eq. (3)), `O(n)` Kronecker transfer-matrix partition-function contraction (`bornTransferMat`, `bornNormConst_eq_transferContract`), empirical and population negative log-likelihoods (Eq. (1)), bridge to `ProbabilityTheory.empiricalMean`, and exact KL-divergence gap characterization (`bornMachinePopNLL_sub_eq_discreteKLDiv`).
- [`IsingCausalityTrap.lean`](Papers/arxiv_2505_06419/IsingCausalityTrap.lean): periodic (Eq. (4)) and causal (Eq. (5)) 1D Ising models, constructive `r_max ≤ 2` and `r_max ≤ 4` Born machine rank bounds, total variation separation (Fig. 4), and Appendix A KL chain-rule decomposition (`discreteKLDiv_eq_boundary_add_condKLDiv`), vanishing conditional divergence `D_{w|z}(p_causal) = 0`, uniform single-site boundary marginals, and mutual-information gap identity (Eq. (A2)).
- [`QuantumTomography.lean`](Papers/arxiv_2505_06419/QuantumTomography.lean): complex MPS quantum state tomography (Section III), local Pauli-basis measurement likelihoods (Section III.B), and exact MPS core-transformation invariance under local product unitaries (`mpsQuantumState_applyLocalUnitary`).
- [`SpinChainModels.lean`](Papers/arxiv_2505_06419/SpinChainModels.lean): periodic 1D transverse-field Ising (Eq. (6)) and antiferromagnetic Heisenberg (Eq. (9)) Hamiltonians, Hermiticity, ground-state existence on `QubitSpace n`, exact bond-rank-`(1, 3, 3, 1)` MPS ground state for critical 3-site periodic TFIM (`J = h = 1`) with unique non-degeneracy up to global phase, and 3-site periodic Heisenberg energy witness.
- [`NaturalGradient.lean`](Papers/arxiv_2505_06419/NaturalGradient.lean): natural gradient descent (Section IV, Eq. (7)), Algorithm 1 forward-and-backward site sweep with monotone line-search descent (`loss_ngdSweepUpdate_le`), Moore–Penrose tangent projection, Proposition 1 and Appendix C, and operator-splitting forward-Euler gradient flow (Eq. (8)).
- [`DMRGAndScaling.lean`](Papers/arxiv_2505_06419/DMRGAndScaling.lean): Appendix B multilinear scale invariance of NGD vs. GD, and Appendix D (Algorithm 2) mixed-canonical isometry, equivalence between NGD and 1-site DMRG, 2-site core merging, and non-variational Frobenius truncation counterexample.
- [`DirectMPSHierarchy.lean`](Papers/arxiv_2505_06419/DirectMPSHierarchy.lean): Section V (Eq. (10), Algorithm 3) and Appendix E (Lemma 3) direct MPS ansatz, rank-`r^2` embeddings of real/complex Born machines and locally purified states, and TT-cross warm-start initialization.
- [`TTNSSketch.lean`](Papers/arxiv_2505_06419/TTNSSketch.lean): Proposition 2 and Appendix E unconditional formalization built on `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.SketchEstimation` and `SketchStability`—proving `r^2` Born-machine and `2 * r^2` realified complex-LPS (`realifyCplxMPS`) prefix-unfolding rank bounds, finite-sample `B ≥ Õ((n^2 + ε n)/ε^2)` Bernstein `ℓ_∞` recovery (both for general bounded full-rank sketches and constructively via `{0, 1}` coordinate sketches), Algorithm 3 `√ε` amplitude warm-start consistency (`measureReal_ttCrossTarget_sup_lt_ge_of_bornMachine`), and joint non-vacuity on `periodicIsingDist 3 1`.

## Scope

- **Formalized Scope**: Covers all mathematical definitions, equations, propositions, lemmas, algorithms, and Appendices A–E analytical claims in `main.tex` (`arXiv:2505.06419v1`), including Proposition 2 via exact sketched tensor-train reconstruction, Wedin/pseudoinverse stability, and matrix/vector Bernstein concentration.
- **Numerical Figures**: Empirical training curves and benchmark plots (Figures 1–7) are outside the scope of theorem formalization, whereas the mathematical definitions and analytical claims accompanying them (such as TV separation at `n = 3, β = 1` and critical TFIM / Heisenberg ground-state properties) are formalized.
- **Source Discrepancies**: See [Formalization Notes](#formalization-notes) for the two sign/normalization discrepancies documented in `arXiv:2505.06419v1`, together with verified counterexamples and repairs.

## Source & Attribution

- **Title**: *Initialization and training of matrix product state probabilistic models*
- **Authors / Creators**: Xun Tang, Yuehaw Khoo, and Lexing Ying
- **Source**: `arXiv:2505.06419v1` (<https://arxiv.org/abs/2505.06419>), `arXiv:2505.06419`
- **Copyright Notice**: Copyright © 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modification Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `main.tex` (`arXiv:2505.06419v1`), translating definitions, theorem statements, and proofs into formal Lean 4 code and accompanying documentation.
- **Non-Endorsement**: No endorsement of this formalization by the original authors (Xun Tang, Yuehaw Khoo, Lexing Ying) or arXiv is implied.

## Formalization Notes

1. **Normalization factor in complex MPS quantum state definition (`main.tex`, lines 286–289)**:
   - **Original text**: Lines 286–289 of `arXiv:2505.06419v1` write
     $$|\psi_\theta\rangle_{x_1,\ldots,x_n} = \frac{1}{Z}\sum_{\alpha_1,\ldots,\alpha_{n-1}} G_1(x_1,\alpha_1) G_2(\alpha_1,x_2,\alpha_2)\cdots G_n(\alpha_{n-1},x_n)$$
     with $Z_\theta = \langle \tilde{\psi}_\theta | \tilde{\psi}_\theta \rangle$ (written $\langle \psi_\theta | \psi_\theta \rangle$ on line 289) as the squared-norm partition function, consistent with Eq. (3) (lines 221–224) where $p_\theta(x) = q_\theta(x)^2 / Z_\theta$ with $Z_\theta = \sum_z q_\theta(z)^2$.
   - **Statement discrepancy**: Dividing the unnormalized amplitude tensor $\tilde{\psi}_\theta$ by $Z_\theta = \|\tilde{\psi}_\theta\|^2$ instead of $\sqrt{Z_\theta} = \|\tilde{\psi}_\theta\|$ gives $\|\tilde{\psi}_\theta / Z_\theta\| = 1 / \sqrt{Z_\theta} \ne 1$ whenever $Z_\theta \ne 1$. As verified on a 1-site open-boundary MPS ($n = 1$, $r = (1, 1)$, $G_0(0, 0, 0) = 2$, $G_0(0, 1, 0) = 0$, $Z_\theta = 4$) in `not_isNormalizedState_div_mpsStateNormSq_counterexample` ([`QuantumTomography.lean`](Papers/arxiv_2505_06419/QuantumTomography.lean)), $(Z_\theta)^{-1}\tilde{\psi}_\theta$ has norm $1/2 \ne 1$, whereas $(Z_\theta)^{-1/2}\tilde{\psi}_\theta$ has unit norm.
   - **Formalization repair**: `mpsQuantumState` in [`QuantumTomography.lean`](Papers/arxiv_2505_06419/QuantumTomography.lean) normalizes by $\|\tilde{\psi}_\theta\|^{-1} = Z_\theta^{-1/2}$, yielding unit norm (`isNormalizedState_mpsQuantumState`) and Born-rule probabilities $|\langle b | \psi_\theta \rangle|^2 = |q_\theta(b)|^2 / Z_\theta$ (`bornProb_mpsQuantumState`).

2. **Sign and matrix inverse in intermediate NGD normal-equation displays (`main.tex`, lines 595–596 and 602)**:
   - **Original text**: In Appendix C of `arXiv:2505.06419v1`, lines 593–596 write
     $$\delta G_i^\star = \arg\min_{\delta G_i} L\,\delta G_i + \frac{1}{2}\eta\,\delta G_i^\top M^\top M\,\delta G_i = \eta^{-1}(M^\top M) L^\top = \eta^{-1}(M^\top M) M^\top F^\top,$$
     and line 602 writes $q_{\theta_t + \delta\theta} - q_{\theta_t} = M\delta G_i^\star = \eta^{-1} M(M^\top M)^{-1} M^\top F^\top$.
   - **Statement discrepancy**: Taking the stationary condition $L^\top + \eta (M^\top M)\,\delta G_i^\star = 0$ for $\eta > 0$ gives $\delta G_i^\star = -\eta^{-1}(M^\top M)^{-1} L^\top = -\eta^{-1}(M^\top M)^{-1} M^\top F^\top$ (requiring both the negative sign and $(M^\top M)^{-1}$; line 602 restores $(M^\top M)^{-1}$ while still omitting the negative sign that is written explicitly in Section IV.B, lines 369 and 382). As verified on a 1-site open-boundary MPS with invertible $M^\top M$ and $\eta = 1$ in `not_isMinOn_pos_sign_ngd_counterexample` ([`NaturalGradient.lean`](Papers/arxiv_2505_06419/NaturalGradient.lean)), both $+\eta^{-1}(M^\top M)M^\top g_F$ and $+\eta^{-1}(M^\top M)^{-1}M^\top g_F$ yield strictly larger `ngdSiteQuadObj` objective values than `ngdSiteMinimizer`.
   - **Formalization repair**: `ngdSiteMinimizer` in [`NaturalGradient.lean`](Papers/arxiv_2505_06419/NaturalGradient.lean) defines $\delta G_i^\star = -\eta^{-1} M^\dagger g_F$, proven globally optimal in `isMinOn_ngdSiteMinimizer`, equal to $-\eta^{-1}(M^\top M)^{-1} M^\top g_F$ when $\det(M^\top M)$ is a unit (`prop_projected_gradient_flow_of_isUnit`), and characterizing all global minimizers via `prop_projected_gradient_flow_of_isMin`.
