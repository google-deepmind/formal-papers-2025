# Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods (`arXiv:2512.20588`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods*
- **Author(s)**: Demerson N. Gonçalves, Tharso D. Fernandes, Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias
- **Copyright**: Copyright © 2025 Demerson N. Gonçalves, Tharso D. Fernandes, Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20588 (`arXiv:2512.20588v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all theoretical definitions and results of *Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods* (`arXiv:2512.20588`) unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2512_20588`.

Specifically, it formalizes:

- Section 2 (`sec:generalized`): the generalized minimum accuracy metric $R_{\min}$ for arbitrary (possibly imbalanced or odd-sized) binary labeled datasets, its finite-threshold attainment, its equivalence $R_{\min} = \sup_{f \in \mathcal{F}_{\mathrm{axis}}} R(f)$, and the $n$-qubit orthonormal Pauli feature map $\Phi : \mathcal{X} \to \mathbb{R}^{4^n}$ together with completeness and the Hilbert–Schmidt kernel identity $K(x, x') = \mathrm{Tr}[\rho(x)\rho(x')] = \langle \Phi(x), \Phi(x') \rangle$.
- Section 3 (`sec:lower_bound`): **Theorem 1** (`thm:lower_bound`), proving $R_{\min} \le R^*$ for every feature map $\Phi : \mathcal{X} \to \mathbb{R}^d$ and binary dataset $D$.
- Section 4 (`sec:monte-carlo`): **Theorem 2** (`thm:mc-lower-bound`), **Theorem 3** (`thm:quantile-coverage`), **Remark 1** (Bernoulli trial interpretation), and **Corollary 1** (`cor:sample-size`), using uniform without-replacement subset sampling and the hypergeometric law.
- Section 5 (`sec:mc-methods`): the conservative fixed-sample guarantee for $t = \lceil \frac{1}{p}\log\frac{1}{\delta} \rceil$, subset monotonicity of $\widehat{R}_{\min}(T)$ for pilot/adaptive union strategies, and formal verification of the concrete sample sizes $t \in \{12, 20, 60\}$ at $\delta = 0.05$ and $p \in \{0.25, 0.15, 0.05\}$.
- Intended-domain witnesses: a strict separation example ($R_{\min} = 3/4 < 1 = R^*$) and an imbalanced 5-sample 1-qubit quantum density-matrix dataset jointly satisfying all hypotheses of Theorems 1–3 and Corollary 1.

Section 6 (`sec:experiments`) consists of synthetic `scikit-learn` simulations and plots, which are empirical benchmarks outside the scope of formal proof (aside from the exact conservative sample-size parameters verified in `MonteCarlo.lean`).

## Modules & Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_20588.*`) | Module |
| :--- | :--- | :--- |
| Threshold accuracy $R_i^\tau$ (`eq:axis-accuracy`, L136–143) | `axisThresholdAccuracy`, `axisThresholdAccuracy_eq_max_empiricalAccuracy` | `Defs.lean` |
| Axis optimum $r_i$ & finite scan (`eq:axis-opt`, L148–152) | `axisOptimalAccuracy`, `exists_threshold_axisOptimalAccuracy` | `Defs.lean` |
| Minimum accuracy $R_{\min}$ (`eq:Rmin-def`, `eq:Rmin-hypothesis-class`, L157–180) | `minAccuracy`, `minAccuracy_eq_sSup_axisClassifierClass` | `Defs.lean` |
| Empirical accuracy $R(f)$ (`empirical_acc`, L171–173) | `empiricalAccuracy` (via `Cslib.MachineLearning.empiricalRisk`) | `Defs.lean` |
| Optimal linear accuracy $R^*$ (`eq:R-star-def`, L195–197) | `optimalLinearAccuracy` | `Defs.lean` |
| **Theorem 1** (`thm:lower_bound`, L202–208) | `minAccuracy_le_optimalLinearAccuracy` | `LowerBound.lean` |
| **Theorem 2** (`thm:mc-lower-bound`, L234–241) | `mc_lower_bound_property`, `mcEstimator_le_minAccuracy_le_optimalLinearAccuracy`, `expect_mcEstimator_mono`, `expect_mcEstimator_mono_of_hasLaw`, `expect_mcEstimator_at_dim`, `tendsto_expect_mcEstimator_at_dim` | `MonteCarlo.lean` |
| Survival function $S(\eta)$ (L250–252) | `survivalFunction` | `MonteCarlo.lean` |
| **Theorem 3** (`thm:quantile-coverage`, L255–264) | `quantile_coverage`, `quantile_coverage_of_hasLaw`, `choose_sub_div_choose_le_pow` | `MonteCarlo.lean` |
| **Remark 1** (Bernoulli trials, L269–271) | `bernoulli_exists_success_prob` | `MonteCarlo.lean` |
| **Corollary 1** (`cor:sample-size`, L273–279) | `sample_size_quantile_coverage`, `sample_size_quantile_coverage_of_hasLaw` | `MonteCarlo.lean` |
| Conservative sample size & table values (L348–358, L472) | `conservativeSampleSize`, `conservative_sample_size_guarantee`, `conservativeSampleSize_quarter`, `conservativeSampleSize_fifteen_hundredths`, `conservativeSampleSize_five_hundredths` | `MonteCarlo.lean` |
| Quantum Pauli basis & feature map (L98–107, L218) | `pauliBasis`, `pauliBasis_isHermitian`, `trace_pauliBasis_mul`, `pauliBasis_decomposition`, `pauliFeatureMap`, `pauliFeatureMap_inner_eq_trace_of_isDensityMatrix`, `pauliFeatureMap_minAccuracy_le_optimalLinearAccuracy` | `QuantumPauli.lean` |
| Strict gap & quantum non-vacuity witnesses | `exists_strict_lower_bound_gap`, `quantum_imbalanced_witness` | `Witnesses.lean` |

## Upstream Reuse

- `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace ℝ (Fin d)` for real feature spaces and inner products).
- `Mathlib.Probability.UniformOn`, `Mathlib.Probability.HasLaw`, and `Mathlib.Probability.Distributions.Bernoulli` (uniform subset laws, random-variable laws, and product Bernoulli measures).
- `TauCeti.Probability.Distributions.Hypergeometric.Basic` and `TauCeti.Probability.Distributions.Hypergeometric.Sampling` (`hypergeometricMeasure` and `Finset.map_card_inter_uniformOn_powersetCard`).
- `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, Hermiticity, and trace identities).
- `CslibFrontier.MachineLearning.LossMinimization.Basic` (`Cslib.MachineLearning.empiricalRisk`).
- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`).

## Formalization Notes

All compiled theorems and corollaries of `arXiv:2512.20588` are proved faithfully as stated. A few standard formalization conventions are made explicit:

1. **Binary labels and threshold sign convention**: Binary labels $y_k \in \{-1, +1\}$ are typed as `ℤˣ`, and `thresholdSign z` returns `+1` for `z ≥ 0` and `-1` for `z < 0`, matching `main.tex:112` ("assigns all points with $a_i(x) \ge \tau$ to one side of the threshold and all points with $a_i(x) < \tau$ to the other side"). While the unflipped axis classifier $f_{i,\tau}$ equals the linear classifier $f_{e_i, -\tau}$ everywhere on $\mathcal{X}$, its negation $-f_{i,\tau}$ assigns $-1$ on the boundary $a_i(x) = \tau$ whereas $f_{-e_i, \tau}$ assigns $+1$. On any finite dataset $D$, shifting the threshold to $\max\{a_i(x_k) : a_i(x_k) < \tau\}$ (or using $w = 0, b = -1$ if no sample falls below $\tau$) yields a linear classifier $g \in \mathcal{F}$ agreeing with $-f_{i,\tau}$ on every sample in $D$, so Theorem 1 (`minAccuracy_le_optimalLinearAccuracy`) holds unconditionally with the paper's exact definition of $\mathcal{F}$.
2. **Without-replacement domain bounds**: Sampling a nonempty $t$-element subset without replacement from $d$ axes requires $1 \le t \le d$ (for Theorem 3) and $t \le d$ with $0 < p$ (for Corollary 1, where $t \ge \frac{1}{p}\log\frac{1}{\delta} > 0$ automatically implies $1 \le t$).
3. **Discrete endpoint convergence**: In Theorem 2, $\lim_{t \to d} \mathbb{E}[\widehat{R}_{\min}(T)] = R_{\min}$ is formalized both as exact equality at $t = d$ (`expect_mcEstimator_at_dim`, when $d > 0$) and as `Filter.Tendsto` along `nhds d` (`tendsto_expect_mcEstimator_at_dim`).
