# Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, regularity estimates, total-variation
consistency bounds, and zero-temperature diffusion limits from:

> Andreas Habring, Alexander Falk, and Thomas Pock,
> *Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes [conference paper]*,
> `arXiv:2502.01358v2` (2025-04-03), <https://arxiv.org/abs/2502.01358>.

All declarations live in `namespace Papers.arxiv_2502_01358` and are proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
extra axioms.

## Source & Attribution

- **Title**: *Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes [conference paper]*
- **Authors**: Andreas Habring, Alexander Falk, Thomas Pock
- **Source identifier**: `arXiv:2502.01358` (source snapshot dated 2025-04-03; <https://arxiv.org/abs/2502.01358>)
- **Original copyright**: Copyright (c) 2025 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation notice**: This Lean 4 formalization is an AI-generated derivative adaptation of the
  LaTeX source in the source archive, translating and proving the paper's
  mathematical statements in Lean 4. No endorsement by the original authors is implied.

## Formalized Results

| Source reference | Lean declaration (`Papers.arxiv_2502_01358.*`) | Summary |
|:--- |:--- |:--- |
| Section II / Eq. (4) | `moreauPotential`, `proxSet`, `proxPoint`, `proxPoint_space_continuous`, `moreauPotential_hasGradientAt` | Moreau envelope $M_G^t(x)$, proximal map $\mathrm{prox}_{t G}(x)$, spatial continuity, and Fréchet gradient $\nabla M_G^t(x) = \frac{1}{t}(x - \mathrm{prox}_{t G}(x))$ on $\mathbb{R}^d$ |
| Section II | `perturbedPotential`, `perturbedPartition`, `perturbedGibbs` | Moreau-perturbed potential $U^\tau = F + M_G^\tau$, partition function $Z_\tau$, and Gibbs measure $\pi^\tau$ |
| Assumption 1 | `eSubgradGrowth`, `subgradGrowth`, `DazAssumptions` | Standing lower-boundedness, integrability, coercivity, unique-proximal, radial contraction, and regular subgradient growth hypotheses |
| Lemma 1 | `proxPoint_time_continuousOn` | Continuity of $t \mapsto \mathrm{prox}_{t G}(x)$ on $(0, t_{\max})$ |
| Lemma 2 | `moreauPotential_time_hasDerivAt`, `moreauPotential_time_differentiableOn` | Time differentiability of $\tau \mapsto M_G^\tau(x)$ on $(0, t_{\max})$ with derivative $-\frac{1}{2 t^2}\|x - \mathrm{prox}_{t G}(x)\|^2$ |
| Remark 1 | `hamiltonJacobi_moreauPotential` | Hamilton–Jacobi equation $\partial_t M_G^t(x) + \frac{1}{2}\|\nabla M_G^t(x)\|^2 = 0$ |
| Proposition 1 | `moreauPotential_time_lipschitz_bound` | Time-Lipschitz bound $\lvert M_G^t(x) - M_G^s(x)\rvert \le \frac{\lvert s - t\rvert}{2}(\phi(\Vert x\Vert) + C)^2$ |
| Corollary 1 | `integrable_exp_neg_perturbedPotential_max`, `perturbedPartition_lipschitzOn` | Integrability of $e^{-U^{t_{\max}}}$ and Lipschitz continuity of $\tau \mapsto Z_\tau$ on $(0, t_{\max})$ |
| Proposition 2 | `perturbedGibbs_tvDist_lipschitzOn` | Total-variation Lipschitz continuity of $\tau \mapsto \pi^\tau$ on $(0, t_{\max})$ |
| Section II-B / Eq. (8) | `diffusionPotential` | Tempered soft-minimum potential $G_T^t(x) = -T \log \int_{\mathbb{R}^d} \exp((-G(y) - \frac{1}{2t}\Vert x - y\Vert^2)/T)\,dy$ |
| Lemma 3 | `diffusionPotential_tendsto_moreauPotential`, `diffusionPotential_tendstoUniformlyOn_moreauPotential` | Pointwise and compact-uniform convergence $G_T^t \to M_G^t$ as $T \to 0^+$ |
| Algorithm 1 | `dazDrift`, `dazStep`, `dazInnerChain`, `dazAnnealedChain`, `stdGaussian`, `dazStepKernel`, `dazScheduleKernel`, `dazMarkovLaw`, `dazProcess`, `hasLaw_dazProcess` | Backward-annealed ($n = N, \dots, 1$) Euler–Maruyama recursion and Gaussian-driven time-inhomogeneous Markov chain with standard normal noise $Z \sim \mathcal{N}(0, I_d)$ |
| Section IV-A1 (line 448) | `laplace_moreauPotential_eq_huber`, `laplace_moreauPotential_unit` | Closed-form Huber Moreau envelope for $G(x) = \lambda \lvert x\rvert$ |
| Assumption 1 non-vacuity | `quadratic_satisfies_dazAssumptions` | Verification that quadratic potentials on $\mathbb{R}^d$ satisfy all fields of `DazAssumptions` |

## Formalization Notes

- **Standing assumptions (`DazAssumptions`)**: Almost-everywhere measurability of $F$ (`DazAssumptions.aemeasurable_F`) is derived from `integrable_target` and `continuous_G` rather than assumed separately. Assumption 1(4) is stated using the extended-real regular subgradient growth function `eSubgradGrowth : ... → ℝ≥0∞` via the Lebesgue integral bound `lintegral_subgradGrowth_lt_top` (`< ⊤`), from which ball-wise finiteness (`DazAssumptions.bddAbove_subgrad`) and Bochner integrability follow directly.
- **Spatial differentiability and Hamilton–Jacobi remark (`moreauPotential_hasGradientAt`, `hamiltonJacobi_moreauPotential`)**: Under `DazAssumptions`, spatial continuity of the proximal map (`proxPoint_space_continuous`) and Fréchet differentiability of $M_G^t$ with $\nabla M_G^t(x) = \frac{1}{t}(x - \mathrm{prox}_{t G}(x))$ are proved directly, discharging `hamiltonJacobi_moreauPotential` without an external spatial-gradient hypothesis.
- **Algorithm 1 (`dazAnnealedChain`, `dazMarkovLaw`, `dazProcess`)**: Both the outer-loop recursion over decreasing stages $n = N, \dots, 1$ and the Gaussian-driven time-inhomogeneous Markov chain (`stdGaussian`, `dazStepKernel`, `dazMarkovLaw`) are formalized. The path-law theorem `hasLaw_dazProcess` assumes measurable drifts `dazDrift F G (tSched n)` and nonnegative step sizes $\tau_n \ge 0$.

