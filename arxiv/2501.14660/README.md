# Mean-field limit from general mixtures of experts to quantum neural networks (`arXiv:2501.14660v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mean-field limit from general mixtures of experts to quantum neural networks*
- **Author(s)**: Anderson Melchor Hernandez, Davide Pastorello, Giacomo De Palma
- **Copyright**: Copyright © 2026 Anderson Melchor Hernandez, Davide Pastorello, Giacomo De Palma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14660 (`arXiv:2501.14660v1`); DOI: https://doi.org/10.1007/s11005-026-02065-9; *Letters in Mathematical Physics* 116, 42 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2501.14660v1` (*Mean-field limit from general mixtures of experts to quantum neural networks*, compiled source `campomedio.tex`), establishing well-posedness, propagation of chaos, and quantitative Wasserstein convergence rates for gradient-flow-trained uniform mixtures of experts and parametric quantum neural networks on the $d$-dimensional $2\pi$-periodic $\ell^1$ torus $\mathbb{T}^d$.

Every result in this formalization (including the empirical multiscale Wasserstein rate and quantization lower bound on compact $\ell^1$ tori in `PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate`) is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Two mathematical discrepancies in `arXiv:2501.14660v1` (the unsquared $\mathcal{W}_2$ rate display in Theorem 1.1 / eq. (1.4), and the missing periodicity hypothesis on general Hermitian generators in Lemma 4.1) are documented with compiling Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2501_14660.Defs` | Torus $\mathbb{T}^d$ (`PiLp 1 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))`), tangent space `TangentL1 d`, minimal-norm lifts, normalized Haar measure `uniformTorusMeasure`, `p`-Wasserstein distance and narrow-topology equivalence, empirical measures, `chaosRate`, and first-order torus derivatives. |
| `Papers.arxiv_2501_14660.MeanFieldDynamics` | Global $(\ell^1, \mathcal{W}_2)$ Lipschitz drift condition (`IsGloballyLipschitzDrift`), strong solutions to torus McKean–Vlasov and $N$-particle equations (`IsMcKeanStrongSolution`, `IsParticleSystemStrongSolution`), $2\pi$-periodic test functions, coordinate partials, and weak solutions to the nonlinear continuity equation (`IsNonlinearContinuitySolution`). |
| `Papers.arxiv_2501_14660.MixtureOfExperts` | Process-level propagation of chaos (`PathwisePropagationOfChaos`, `PointwisePropagationOfChaos`, `PropagationOfChaos`), single-expert regularity (`ExpertRegularity`), torus-lifted predictors/gradients, uniform MoE output (`moeOutput`), empirical quadratic loss (`empiricalLoss`), mean-field drift (`moeDrift`), and `labelBound`. |
| `Papers.arxiv_2501_14660.McKeanWellPosedness` | Theorem 2.1 and Corollary 2.1: Picard existence and uniqueness for strong McKean–Vlasov solutions, existence and characteristic-flow mollification uniqueness for weak nonlinear continuity-equation solutions, and permutation-equivariant strong $N$-particle flows. |
| `Papers.arxiv_2501_14660.ObjectiveDrift` | Rescaled gradient-flow equivalence (Section 3), Proposition 3.1, and Theorem 3.1 with explicit Lipschitz constant $\max\{d\beta n(A+1), \alpha^2 d n\}$. |
| `Papers.arxiv_2501_14660.QuantumCircuit` | Parametric $m$-qubit quantum circuits on `QuantumInformation.QubitSpace m`, unconditional Euclidean Lemma 4.1 derivative and $\ell^1$-Lipschitz bounds ($\alpha = \beta = 1$), projective $2\pi$-periodicity and involutory (Pauli-type) torus regularity, concrete Pauli rotation circuits, and the $1$-qubit non-periodicity counterexample. |
| `Papers.arxiv_2501_14660.PropagationOfChaos` | Initial empirical weak convergence ($L^2$, in probability, and almost-sure for infinite i.i.d. sequences), Theorem 2.2, Lemma 2.1, dimension-free $O(1/N)$ pathwise rate for `moeDrift`, and the Section 3 inter-$N$ exchangeable Cauchy bound and $L^2(\Omega, C([0,T], \mathbb{T}^d))$ limit. |
| `Papers.arxiv_2501_14660.RateSharpness` | Cauchy–Schwarz unsquared $\mathcal{W}_2$ rate (`unsquared_wassersteinDist_le_sqrt_chaosRate`) and the compiling $d > 4$ quantization counterexample refuting the unsquared $O(N^{-2/d} + N^{-1/2})$ display in Theorem 1.1 eq. (1.4). |
| `Papers.arxiv_2501_14660.MeanFieldLimit` | Theorem 3.2, Theorem 4.1, repaired Theorem 1.1, and joint intended-domain inhabitation on $d = 5 > 4$, $m = 1$. |

Supporting reusable empirical optimal-transport rates on compact $\ell^1$ tori (Fournier–Guillin multiscale upper bound for $d > 4$ and volume-packing Haar quantization lower bound for $d \ge 1$) live in `PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate`.

## Paper-to-Lean Result Index

| Paper Result (`arXiv:2501.14660v1`) | Lean Declaration (`namespace Papers.arxiv_2501_14660`) |
| --- | --- |
| Theorem 1.1 (repaired sharp squared & unsquared rates) | `meanFieldLimit_uniform_init` (counterexample to unsquared eq. (1.4): `not_unsquared_bound1_on_uniform_torus`, `exists_quantum_counterexample_not_unsquared_bound1`) |
| Theorem 2.1 | `exists_unique_isMcKeanStrongSolution`, `IsMcKeanStrongSolution.isNonlinearContinuitySolution`, `IsNonlinearContinuitySolution.unique`, `exists_unique_isNonlinearContinuitySolution` |
| Corollary 2.1 | `IsParticleSystemStrongSolution.unique`, `exists_particleSystemFlow`, `exists_unique_isParticleSystemStrongSolution` |
| Definition 2.1 | `PathwisePropagationOfChaos`, `PointwisePropagationOfChaos`, `PropagationOfChaos` |
| Theorem 2.2 | `tendsto_integral_empiricalTorusMeasure_L2`, `ae_tendsto_empiricalTorusMeasure_of_sequence`, `exists_pathwisePropagationOfChaos_of_isGloballyLipschitzDrift` |
| Lemma 2.1 | `integral_wassersteinDist_sq_empirical_le_of_pointwise`, `integral_wassersteinDist_sq_empirical_le` |
| Gradient flow identity (Section 3) | `ExpertRegularity.neg_mul_empiricalLossGrad_eq_moeDrift`, `ExpertRegularity.isParticleSystemStrongSolution_moeDrift_iff_gradFlow` |
| Proposition 3.1 | `ExpertRegularity.norm_torusExpertGrad_sub_le`, `ExpertRegularity.abs_torusExpert_sub_le` |
| Theorem 3.1 | `moeDriftLipschitzConst`, `ExpertRegularity.isGloballyLipschitzDrift_moeDrift` |
| Theorem 3.2 | `meanFieldLimit_moe`, `meanFieldLimit_moe_of_sequence`, `integral_sup_moe_particle_sub_particle_sq_le`, `tendsto_moe_particle_L2_sup_mcKean` |
| Lemma 4.1 | Unconditional Euclidean bounds: `ParametricQuantumCircuit.abs_coordPartial_circuitExpert_le_one`, `ParametricQuantumCircuit.abs_coordPartial2_circuitExpert_le_one`, `ParametricQuantumCircuit.abs_circuitExpert_sub_le_l1`, `ParametricQuantumCircuit.sum_abs_coordPartial_circuitExpert_sub_le_l1`; torus regularity under projective $2\pi$-periodicity / involutory generators: `ParametricQuantumCircuit.HasProjectivePeriodTwoPi.expertRegularity`, `ParametricQuantumCircuit.IsInvolutory.expertRegularity` (counterexample without periodicity: `exists_circuit_not_twoPiPeriodic`) |
| Theorem 4.1 | `quantumMoeDriftLipschitzConst_eq`, `ParametricQuantumCircuit.HasProjectivePeriodTwoPi.isGloballyLipschitzDrift_moeDrift`, `meanFieldLimit_quantum`, `meanFieldLimit_quantum_of_isInvolutory` |

## Verification

Build and audit the entry module and supporting empirical-rate leaf with:

```bash
lake build --no-ansi -q PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate Papers.arxiv_2501_14660
lake exe runLinter --no-build PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate Papers.arxiv_2501_14660
lake exe axioms --module Papers.arxiv_2501_14660
```

## Formalization Notes

This section records mathematical statements in the compiled source of `arXiv:2501.14660v1` (`campomedio.tex`, Anderson Melchor Hernandez, Davide Pastorello, Giacomo De Palma, *Mean-field limit from general mixtures of experts to quantum neural networks*) that do not hold as written under the paper's standing assumptions, together with compiling Lean 4 counterexamples and sharp repairs.

---

### 1. Theorem 1.1 (eq. (1.4), `campomedio.tex:339–359`): Unsquared $\mathcal{W}_2$ Rate Display and Omitted Dimension Hypothesis

### Source statement

In Section 1.1 (`campomedio.tex:339–359`), Theorem 1.1 displays the unsquared expectation bound
$$\mathbb{E}\,\mathcal{W}_2(\mu_{\Theta_t^N}, \mu_t) \le C\left(N^{-2/d} + N^{-1/2}\right)$$
for a generic dimension $d \in \mathbb{N}$ (omitting the restriction $d > 4$ assumed in Theorem 2.2, Lemma 2.1, Theorem 3.2, and Theorem 4.1). By contrast, Lemma 2.1 (`campomedio.tex:521`) and Theorem 3.2(III) (`campomedio.tex:708`) establish the **squared** bound
$$\mathbb{E}\,\mathcal{W}_2^2(\mu_{\Theta_t^N}, \mu_t) \le C_1\left(N^{-2/d} + N^{-1/2}\right)$$
for $d > 4$.

### Counterexample

For any dimension $d > 4$, the unsquared estimate $\mathbb{E}\,\mathcal{W}_2(\mu_{\Theta_t^N}, \mu_t) \le C(N^{-2/d} + N^{-1/2})$ cannot hold whenever $\mu_t$ is the uniform Haar measure on $\mathbb{T}^d$: by volume-packing quantization of $\ell^1$ balls on $\mathbb{T}^d$, **every** $N$-point empirical measure $\mu_N$ satisfies $\mathcal{W}_2(\mu_N, \mathrm{Unif}(\mathbb{T}^d)) \ge (\pi / 4)\,N^{-1/d}$ (`MeasureTheory.le_wassersteinEDist_empirical_haarAddCircle`). Taking the non-constant $1$-qubit involutory Pauli rotation circuit $f(\theta, x) = \cos(\sum_{j=1}^d \theta_j)$ (`pauliRotationCircuit 1 d Bool`) with the symmetric binary dataset `{(false, 1), (true, -1)}` (`symmetricBinaryDataset`) and i.i.d. uniform torus initialization on the infinite product space `UniformTorusSampleSpace d`, the mean-field drift vanishes identically at $\mathrm{Unif}(\mathbb{T}^d)$, so $\mu_t = \mathrm{Unif}(\mathbb{T}^d)$ is the unique stationary weak solution of the continuity equation for all $t \in [0, T]$. Since $N^{-2/d} + N^{-1/2} = o(N^{-1/d})$ as $N \to \infty$ for all $d > 4$, no constant $C > 0$ independent of $N$ satisfies eq. (1.4) at any $t \in [0, T]$ (including $t > 0$).

- **Formalized counterexamples**:
  - `Papers.arxiv_2501_14660.not_unsquared_bound1_on_uniform_torus` (`RateSharpness.lean`) — general refutation for every $d > 4$, $T > 0$, and $t \in [0, T]$.
  - `Papers.arxiv_2501_14660.exists_quantum_counterexample_not_unsquared_bound1` (`RateSharpness.lean`) — standalone realization at $d = 5 > 4$, $m = 1$, $T = 1$, $t = 1 > 0$.

### Sharp repair

For $d > 4$, the proved squared estimate is $\mathbb{E}\,\mathcal{W}_2^2(\mu_{\Theta_t^N}, \mu_t) \le C_1(N^{-2/d} + N^{-1/2})$, which by Cauchy–Schwarz / Jensen implies the sharp unsquared bound
$$\mathbb{E}\,\mathcal{W}_2(\mu_{\Theta_t^N}, \mu_t) \le \sqrt{C_1}\left(N^{-1/d} + N^{-1/4}\right)$$
(matching the $N^{-1/d}$ quantization lower bound up to constants for $d > 4$). Both bounds are proved in `Papers.arxiv_2501_14660.meanFieldLimit_uniform_init` (`MeanFieldLimit.lean`) and `Papers.arxiv_2501_14660.unsquared_wassersteinDist_le_sqrt_chaosRate` (`RateSharpness.lean`).

---

### 2. Lemma 4.1 (`campomedio.tex:782–792`): Missing Periodicity Hypothesis on General Hermitian Generators

### Source statement

In Section 4 (`campomedio.tex:743–753, 782–792`), the circuit unitary is defined by
$$U(\theta, x) = V_d(x) e^{-\frac{i \theta_d \mathcal{G}_d}{2}} V_{d-1}(x) \cdots V_1(x) e^{-\frac{i \theta_1 \mathcal{G}_1}{2}} V_0(x),$$
where $\mathcal{G}_1, \dots, \mathcal{G}_d$ are arbitrary Hermitian operators with $\|\mathcal{G}_i\| \le 1$, and Lemma 4.1 asserts that $f(\theta, x) = \langle 0^m | U^\dagger(\theta, x) \mathcal{O} U(\theta, x) | 0^m \rangle$ satisfies Assumption A1 (`campomedio.tex:587–596`). Assumption A1 includes coordinatewise $2\pi$-periodicity of $\theta \mapsto f(\theta, x)$ so that $f$ descends to the $2\pi$-periodic torus $\mathbb{T}^d$.

### Counterexample

While the uniform bound $|f(\theta, x)| \le 1$, the first and second partial derivative bounds $|\partial_{\theta_k} f(\theta, x)| \le 1$ and $|\partial_{\theta_j}\partial_{\theta_k} f(\theta, x)| \le 1$, and the Euclidean $\ell^1$-Lipschitz bounds ($\alpha = \beta = 1$) hold unconditionally on $\mathbb{R}^d$ for arbitrary Hermitian $\|\mathcal{G}_i\| \le 1$, coordinatewise $2\pi$-periodicity does not follow from $\|\mathcal{G}_i\| \le 1$ alone. On $m = 1$ qubit with $d = 1$, take the orthogonal projector $\mathcal{G}_1 = |0\rangle\langle 0| = \frac{1}{2}(I + Z)$ (Hermitian with $\|\mathcal{G}_1\| = 1$), $V_0 = e^{-i(\pi/4)Y}$ (so $V_0|0\rangle = |+\rangle$), $V_1 = I$, and $\mathcal{O} = X$. Then $e^{-i\pi \mathcal{G}_1} = -Z$, so $f(0) = \langle + | X | + \rangle = 1$ whereas $f(2\pi) = \langle + | (-Z) X (-Z) | + \rangle = \langle + | (-X) | + \rangle = -1 \ne 1$.

- **Formalized counterexample**:
  - `Papers.arxiv_2501_14660.exists_circuit_not_twoPiPeriodic` (`QuantumCircuit.lean`).

### Sharp repair

All Euclidean derivative and Lipschitz bounds of Lemma 4.1 are proved unconditionally for arbitrary Hermitian generators $\|\mathcal{G}_i\| \le 1$ in `ParametricQuantumCircuit.{abs_coordPartial_circuitExpert_le_one, abs_coordPartial2_circuitExpert_le_one, abs_circuitExpert_sub_le_l1, sum_abs_coordPartial_circuitExpert_sub_le_l1}` (`QuantumCircuit.lean`). Coordinatewise $2\pi$-periodicity and full torus `ExpertRegularity C.circuitExpert 1 1` hold whenever each single-parameter gate is projectively $2\pi$-periodic, $e^{-i\pi \mathcal{G}_j} = c_j I$ with $|c_j| = 1$ (`ParametricQuantumCircuit.HasProjectivePeriodTwoPi.expertRegularity`), and in particular for all involutory / Pauli-string generators satisfying $\mathcal{G}_j^2 = I$ (`ParametricQuantumCircuit.IsInvolutory.expertRegularity`), for which $e^{-i\pi \mathcal{G}_j} = -I$. Theorem 4.1 is proved under both `HasProjectivePeriodTwoPi` (`meanFieldLimit_quantum`) and `IsInvolutory` (`meanFieldLimit_quantum_of_isInvolutory`).
