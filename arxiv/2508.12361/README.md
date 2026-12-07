# Navigating the Exploration–Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, and Hiroyuki Kasai, *"Navigating the Exploration–Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models"* (`arXiv:2508.12361v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, and Hiroyuki Kasai, *"Navigating the Exploration–Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models"* (`arXiv:2508.12361v1`, `arxiv1.0.tex`).

- **Resampling scheme restriction in Theorem 1 (`Convergence.lean`)**: Section 5 (`arxiv1.0.tex:507`) and Appendix 2 (`arxiv1.0.tex:627`) use systematic resampling in experiments, whereas Theorem 1 (`arxiv1.0.tex:406-417`) leaves the resampling policy unspecified. Unshuffled systematic resampling (`smcSelectionKernel .systematic`) is exact-mean unbiased (`integral_resampledMean_smcSelectionKernel`) yet fails uniform $L^2$-consistency across variable population sizes (`not_exists_uniform_consistent_smcSelectionKernel_systematic`). Accordingly, the unconditional convergence theorems in `Convergence.lean` (`fsmc_convergence_l2`, `fsmc_convergence_inProbability`, `fsmc_convergence_inExpectation`, and their Diff/Max/Tweedie specializations) restrict `scheme` to `.multinomial ∨ .stratified`.
- **Tweedie-evaluated vs. noisy-state potentials (`SequentialSearch.lean`, `Convergence.lean`)**: Table 1, Section 4.2, and Algorithm 1 (`arxiv1.0.tex:295, 355, 391-392`) evaluate stage rewards on the Tweedie denoised estimate $\vec{x}_{0|t}$ (`fsmcTweedieReward`), whereas the display equations in the proof of Theorem 1 (`arxiv1.0.tex:471, 479`) evaluate $r$ directly on noisy states $\vec{x}_t$ (with initial Diff normalization $G_T^{(i)} = 1/N_T$, yielding a constant $N_T^{-1}$ factor that cancels under Boltzmann–Gibbs normalization; Table 1 also writes $r_t - r_{t-1}$ instead of the forward-telescoping increment $r_{t-1} - r_t$ in the proof). Both the noisy-state formulations (`diffPotentialStep`, `diffPotentialStepNorm`, `maxPotentialStep`, `diffPathPotential`, `maxPathPotential`) and the Tweedie-evaluated formulations (`tweedieDiffPotentialStep`, `tweedieDiffPotentialStepNorm`, `tweedieMaxPotentialStep`, `tweedieDiffPathPotential`, `tweedieMaxPathPotential`) are formalized, with telescoping product identities, uniform exponential bounds, $\lambda$-smoothness/first-derivative bounds, and F-SMC-A convergence theorems.

## Source & Attribution

- **Title**: *Navigating the Exploration–Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models*
- **Author(s)**: Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, Hiroyuki Kasai
- **Copyright**: Copyright © 2025 Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, Hiroyuki Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12361 (`arXiv:2508.12361v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, algorithmic constructions, telescoping potential identities, and asymptotic convergence results in `arXiv:2508.12361v1` (`arxiv1.0.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Diffusion models, SDE samplers, and Tweedie denoising (Section 3.1, Eqs. (1)–(3); Section 4.2, Definition 1)**: discrete-time DDPM forward Markov chain, cumulative noise schedule $\bar{\alpha}(t) = \prod_{j=1}^t (1 - \beta_j)$, identification with Ornstein–Uhlenbeck smoothing laws and Gaussian Lebesgue densities, score-based reverse transition kernels and trajectory laws, deterministic SDE noise-sequence generation strategies matching the reverse marginal likelihood, and exact/almost-everywhere Tweedie posterior-mean denoising identities.
- **Unified sequential search, funnel schedule, and adaptive temperature (Sections 4.1–4.2, Eqs. (4)–(8), Table 1, Algorithm 1; Section 5.2; Appendices 2 and 4)**: budget-constrained strategy optimality, ancestor genealogy $\rho_t(i, s)$, DFS, BFS top-$K$, SVDD grouped top-$K$, and SMC resampling kernels (multinomial, stratified, and systematic resampling, including $L^2$-consistency, stratified variance dominance, and systematic count discrepancy), monotonically non-increasing funnel schedules with exact NFE budget accounting (`[12, 10, 6, 4, 4]` matching $240 = 8 \times 30$), and linear adaptive temperature $\lambda_t = \frac{T-t}{T}\lambda$.
- **Potential telescoping and convergence of F-SMC-A (Section 4.3, Theorem 1, Eqs. (8)–(13); Appendix 5)**: telescoping product identities $\prod_{t=T}^0 G_t = \exp(\lambda r(x_0, \mathbf{c}))$ and uniform boundedness/smoothness in $\lambda$ for both the Difference (Diff) and Maximum (Max) potentials, path-prefix Feynman–Kac trajectory tilting onto the reward-tilted target distribution $p_{\mathrm{tar}} \propto p_{\mathrm{pre}} \exp(\lambda r)$, non-asymptotic $L^2$ error bounds, and $L^2$, in-probability, and in-expectation convergence along diverging funnel particle schedules, together with a concrete end-to-end instantiation on $\mathbb{R}$.

Empirical image-generation benchmarks and qualitative visual comparisons in Section 5 and Appendices 1, 3, 4, and 6 are experimental evaluations rather than mathematical theorems and are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2508_12361/DiffusionModel.lean`: DDPM forward/reverse Markov chains, marginal likelihood, SDE sampling trajectories, and Tweedie denoising identities.
- `Papers/arxiv_2508_12361/SequentialSearch.lean`: sequential search operators, ancestor trees, funnel schedules, NFE accounting, adaptive temperature, noisy-state and Tweedie-evaluated Diff/Max potential telescoping and regularity, and F-SMC-A argmax readout.
- `Papers/arxiv_2508_12361/Convergence.lean`: reward-tilted target measure, path-prefix Feynman–Kac lifting, terminal marginal identity, $L^2$/in-probability/in-expectation convergence theorems for noisy-state and Tweedie-evaluated F-SMC-A(D) and F-SMC-A(M), and end-to-end Euclidean witnesses.
- `PaperLib/Probability/MonteCarlo/SequentialMonteCarlo/Resampling.lean`: reusable simplex inverse CDF, multinomial/stratified/systematic resampling kernels, $L^2$-consistency, stratified variance dominance, and systematic resampling properties/counterexamples.
- `PaperLib/Probability/MonteCarlo/SequentialMonteCarlo/ParticleFilter.lean`: reusable variable-population Feynman–Kac particle filter kernels, non-asymptotic $L^2$ error recursion, and asymptotic convergence theorems.
