# A Law of Emergence: Maximum Causal Power at the Mesoscale (`arXiv:2508.12016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liang Chen, *"A Law of Emergence: Maximum Causal Power at the Mesoscale"*,
`arXiv:2508.12016v1` (https://arxiv.org/abs/2508.12016).

## Source & Attribution

- **Title**: A Law of Emergence: Maximum Causal Power at the Mesoscale
- **Author**: Liang Chen
- **Source**: `arXiv:2508.12016v1` — https://arxiv.org/abs/2508.12016
- **Copyright**: Copyright © 2025 the author(s), retained under the license.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: These Lean 4 modules (`Papers/arxiv_2508_12016/*.lean`)
  and companion documentation (`README.md`) constitute an AI-generated formalization adapted from
  the source preprint `arXiv:2508.12016v1`.
- **Non-Endorsement**: Nothing in this adaptation constitutes or implies permission to assert or
  imply that the original author or licensor endorses, sponsors, or is affiliated with this Lean 4
  formalization.

## Overview & Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and
analytical domain-model derivations in `arXiv:2508.12016v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with three repaired statement refinements documented together
with compiling standard-Lean-axioms counterexamples under `## Formalization Notes` below:

1. **Variational Principle & Interventional Framework (Section 1.3 Eq. 1 & Section 2 Definitions 1–3, Eq. 2)**:
   - The emergence Lagrangian $\mathcal{I}_{\mathrm{cause}}(m) - \lambda\,\mathcal{C}(m)$ and
     time-integrated action $\mathcal{S}[m] = \int (\mathcal{I}_{\mathrm{cause}}(m(t)) - \lambda\,\mathcal{C}(m(t)))\,d\mu(t)$,
     including linearity (`emergenceAction_eq_sub`) and equivalence between action maximization and
     causal-efficacy maximization on equal-complexity trajectories
     (`emergenceAction_le_iff_of_complexity_eq`).
   - Discrete-time Markov transition kernels $K : \mathrm{Kernel}\,X\,X$ and their $n$-step
     iterated composition $K^n$ (`iteratedKernel`, `isMarkovKernel_iteratedKernel`,
     `iteratedKernel_add`).
   - Spatial block coarse-graining on $d$-dimensional hypercubic blocks
     $\mathrm{LatticeBlock}\,d\,\ell = \mathrm{Fin}\,d \to \mathrm{Fin}\,\ell$ of volume $\ell^d$
     (`card_latticeBlock`) via the spatial block-average operator
     $\mathrm{blockMean}(x) = \ell^{-d} \sum_{i \in B} x_i$ (`blockMean`, `blockMean_const`,
     `blockMean_add`, `blockMean_smul`, `measurable_blockMean`).
   - Macro-consistent and maximum-entropy (MaxEnt) interventions $p$ satisfying $T_\# p = q$,
     together with the explicit fiber-uniform inverse pushforward distribution
     $p^*(x) = q(T(x)) / |T^{-1}(T(x))|$ (`maxEntPMF`), proved via Gibbs' inequality
     (`InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy` and
     `InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff`) to be the **unique**
     macro-consistent entropy maximizer (`pmfShannonEntropyReal_le_maxEntPMF`,
     `isMaxEntIntervention_maxEntPMF`, `isMaxEntIntervention_iff_eq_maxEntPMF`,
     `pmfShannonEntropyReal_maxEntPMF`), with entropy decomposition
     $H(p^*) = H(q) + \sum_m q(m)\log|T^{-1}(m)|$ and specialization to the uniform target
     distribution $q = \mathcal{U}(M)$ (`uniformMaxEntPMF`,
     `isMaxEntIntervention_uniformMaxEntPMF`).
   - The interventional macroscopic joint law
     $\mu_{K, \Delta t, T, \mu_{\mathrm{do}}} = (\mu_{\mathrm{do}} \otimes_{\mathrm{m}} K^{\Delta t}).\mathrm{map}(T \times T)$
     (`macroJointLaw`), its marginal projections (`fst_macroJointLaw`, `snd_macroJointLaw`), and
     effective information $\mathrm{EI}_\ell = I_{\mathrm{do}_\ell}(M_t; M_{t+\Delta t})$ in
     `ℝ≥0∞`, nats, bits, and per-block bits (`effectiveInfoENNReal`, `effectiveInfoNats`,
     `effectiveInfoBits`, `perBlockEffectiveInfoBits`, `perBlockEffectiveInfoBits_one`,
     `perBlockEffectiveInfoBits_le_iff_of_pos`), including the direct Definition 2–3 bridge wiring
     `uniformMaxEntPMF` into `macroJointLaw` and `effectiveInfo*`
     (`fst_macroJointLaw_uniformMaxEntPMF`, `effectiveInfoNats_uniformMaxEntPMF_eq`,
     `effectiveInfoBits_uniformMaxEntPMF_le`, `exists_uniformMaxEntPMF_effectiveInfo_pos`), data
     processing $\mathrm{EI}_\ell \le I(\mu_{\mathrm{do}}, K^{\Delta t})$
     (`effectiveInfoENNReal_le_channelMutualInfo`), the Shannon conditional-entropy identity
     $\mathrm{EI}_{\mathrm{nats}} = H(M_t) - H(M_t \mid M_{t+\Delta t})$
     (`effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal`), and the finite-alphabet bound
     $\mathrm{EI}_{\mathrm{bits}} \le \log_2|M|$ (`effectiveInfoBits_le_logb_two_card`).
2. **Noise Scaling & Reference-Gaussian KL Identities (Section 3.2 A1, A3; Section 3.3 Eqs. 3–4; Appendix A Lemma 1)**:
   - For $\ell^d$ pairwise independent site random variables $z_i : \Omega \to \mathbb{R}$ in
     $L^2(P)$ with common expectation $m$ and site variance $\sigma_0^2$, the block average
     $\bar{z} = \ell^{-d} \sum_i z_i$ (`blockAvgRV`) satisfies $\mathbb{E}[\bar{z}] = m$
     (`integral_blockAvgRV_eq_target`) and
     $\mathrm{Var}(\bar{z}) = \sigma_0^2 / \ell^d = \sigma_0^2 \ell^{-d}$
     (`variance_blockAvgRV_eq_div`, `variance_blockAvgRV_eq_mul_rpow_neg`,
     `variance_blockAvgRV_eq_noiseVariance`, `variance_blockAvgRV_of_iIndepFun`), with continuous
     noise variance $\sigma^2(\ell) = \sigma_0^2 \ell^{-d}$ strictly decreasing and converging to
     $0$ as $\ell \to \infty$ (`strictAntiOn_noiseVariance`, `tendsto_noiseVariance_atTop`).
   - Signal-to-noise proxy $f(\ell) = s_\ell^2 \ell^d$ (`snrProxy`), Gaussian channel expression
     $\frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$ (`gaussianChannelBound`), and mesoscale
     effective-information bound
     $\underline{\mathrm{EI}}_\ell = \frac{1}{2}\log_2(1 + C\,s_\ell^2 \ell^d)$
     (`mesoscaleEILowerBound`), including their exact algebraic equality when
     $N_\ell = \sigma^2 \ell^{-d}$ and $C = V_0 / \sigma^2$
     (`gaussianChannelBound_eq_mesoscaleEILowerBound`), measure-theoretic reference-Gaussian KL
     identities (`integral_toReal_klDiv_gaussianReal_channel_eq`,
     `gaussianChannelBound_eq_integral_klDiv_div_log_two`,
     `klDiv_gaussianReal_channel_le_of_moment_matched`,
     `gaussianChannelBound_le_integral_klDiv_of_moment_matched`), and strict monotone equivalence
     with `snrProxy` (`mesoscaleEILowerBound_le_iff_snrProxy_le`,
     `mesoscaleEILowerBound_lt_iff_snrProxy_lt`).
3. **Linear Gaussian Channel, AWGN Capacity, Worst-Case Noise Lower Bound & Continuous MaxEnt (Section 2.2 Def. 2, Section 2.3 Def. 3, Section 3.3 Eqs. 3–4)**:
   - Explicit Markov transition kernel `linearGaussianKernel s_l N_l` mapping $x \mapsto \mathcal{N}(s_\ell x, N_\ell)$
     and the one-step identity `effectiveInfoENNReal_one_id`.
   - AWGN channel capacity upper bound (`channelMutualInfo_linearGaussianKernel_le`,
     `effectiveInfoBits_linearGaussianKernel_le`,
     `channelMutualInfo_linearGaussianKernel_le_of_variance_le`,
     `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`): for any square-integrable input
     $\mu_M$ with second moment or variance at most $V_0 \ge 0$, $\mathrm{EI} \le \frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$.
   - Worst-case Gaussian additive noise lower bound proved via Donsker–Varadhan duality
     (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`) and multi-block superadditivity
     (`InformationTheory.sum_mutualInfo_eval_le_of_fst_eq_pi`): under the continuous
     variance-constrained MaxEnt input $M_t \sim \mathcal{N}(0, V_0)$ ($V_0 > 0$) and any
     uncorrelated residual $\eta = M_{t+1} - s_\ell M_t$ with $\mathbb{E}[\eta^2] \le N_\ell$
     (or $\le \sigma^2 \ell^{-d}$), the true mutual information satisfies Equations (3)–(4) for
     single blocks, spatially extended multi-block systems (`perBlockEffectiveInfoBits`), and
     arbitrary microscopic Markov kernels and coarse-graining maps `T`
     (`ofReal_gaussianChannel_le_mutualInfo`, `ofReal_gaussianChannel_le_mutualInfo_of_var`,
     `gaussianChannelBound_le_toReal_mutualInfo_div_log_two`,
     `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`,
     `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`,
     `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
     `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
     `gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`,
     `mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`,
     `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`,
     `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`).
   - Exact linear Gaussian effective information identities
     (`effectiveInfoENNReal_linearGaussianKernel_gaussianReal`,
     `effectiveInfoBits_linearGaussianKernel_gaussianReal`,
     `effectiveInfoBits_linearGaussianKernel_noiseVariance`,
     `effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean`,
     `effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`,
     `productLinearGaussianKernel`,
     `effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal`,
     `perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal`,
     `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`), the continuous MaxEnt
     characterization of $\mathcal{N}(m, V_0)$ (`diffEntropy_le_gaussianReal_of_variance_le`,
     `diffEntropy_eq_gaussianReal_iff_of_mean_zero`, `diffEntropy_eq_gaussianReal_iff_of_mean_eq`),
     and the continuous i.i.d. block MaxEnt measure (`gaussianBlockMeasure`,
     `integral_blockAvgRV_gaussianBlockMeasure`, `variance_blockAvgRV_gaussianBlockMeasure`,
     `map_blockAvgRV_gaussianBlockMeasure`).
4. **Middle-Scale Peak of Effective Information & Local-Response Model (Section 3.2 A2; Section 3.3 Theorem 1; Appendix A Lemma 2, Eq. 5, Proof of Theorem 1; Appendix C)**:
   - Derivative factorization $f'(\ell) = s(\ell) \ell^{d-1} (2\ell s'(\ell) + d\,s(\ell))$
     (`snrDerivFactor`, `hasDerivAt_snrProxy`, `snrProxy_deriv_eq_mul_snrDerivFactor`,
     `hasDerivAt_snrProxy_factored`), sign equivalences (`snrProxy_deriv_pos_iff`,
     `snrProxy_deriv_neg_iff`), first-order stationarity equivalence
     $f'(\ell^*) = 0 \iff 2\ell^* s'(\ell^*) + d\,s(\ell^*) = 0$ (`snrProxy_deriv_eq_zero_iff`),
     and normalized substitution $s(\ell) = h(\ell)\ell^{-d/2}$ (`hasDerivAt_of_normalizedResponse`,
     `snrDerivFactor_of_normalizedResponse`).
   - Power-law decay $\lim_{\ell \to \infty} (c \ell^{-\alpha})\ell^{d/2} = 0$ for $\alpha > d/2$
     (`tendsto_powerLaw_mul_rpow_half_atTop`) and asymptotic vanishing of $f(\ell)$ and
     $\underline{\mathrm{EI}}(\ell)$ (`tendsto_snrProxy_atTop_zero_of_decay`,
     `tendsto_mesoscaleEILowerBound_atTop_zero_of_decay`).
   - Repaired Theorem 1 (`middle_scale_peak_snrProxy`, `middle_scale_peak_mesoscaleEILowerBound`,
     `middle_scale_peak_of_snrDerivFactor_pos`, `middle_scale_peak_effectiveInfoBits`,
     `middle_scale_peak_perBlockEffectiveInfoBits`, `strict_global_max_of_snrDerivFactor_sign_change`,
     `strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change`,
     `strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change`): under small-scale
     coherence $2\ell_0 s'(\ell_0) + d\,s(\ell_0) > 0$ at $\ell_0 > 0$ and large-scale decay
     $\lim_{\ell \to \infty} s(\ell)\ell^{d/2} = 0$, there exists an interior mesoscale
     $\ell^* \in (\ell_0, \infty)$ that globally maximizes $f(\ell)$, $\underline{\mathrm{EI}}(\ell)$,
     the linear Gaussian channel's single-block `effectiveInfoBits`, and multi-block
     `perBlockEffectiveInfoBits` on $[\ell_0, \infty)$ and satisfies
     $2\ell^* s'(\ell^*) + d\,s(\ell^*) = 0$.
   - Complete analysis of the concrete local-interaction response profile
     $s(\ell) = (1 + (\ell/r)^2)^{-\alpha}$ for $4\alpha > d > 0$ and $r > 0$ (`localResponse` in
     `LocalResponseModel.lean`), proving joint satisfaction of all Theorem 1 hypotheses at
     $\ell_0 = r$ for $d / 4 < \alpha < d / 2$ (`localResponse_satisfies_middle_scale_peak_hypotheses`)
     and at every $\ell_0 \in (0, \ell^*)$ (`localResponse_satisfies_middle_scale_peak_hypotheses_of_lt`),
     Assumption A2 and $o(\ell^{-d/2})$ decay (`localResponse_mem_Ioo`,
     `strictAntiOn_localResponse`, `tendsto_localResponse_atTop_zero`,
     `tendsto_localResponse_mul_rpow_half_atTop`), and attainment of a unique strict global maximum
     on $(0, \infty)$ (for `mesoscaleEILowerBound`, `effectiveInfoBits`, and multi-block
     `perBlockEffectiveInfoBits`) at $\ell^* = r \sqrt{d / (4\alpha - d)}$ (`optimalMesoscale`,
     `localResponse_unique_mesoscale_peak`, `localResponse_unique_mesoscale_peak_effectiveInfoBits`,
     `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`), which satisfies $\ell^* > r$
     whenever $d / 4 < \alpha < d / 2$ (`optimalMesoscale_gt_range`) and scales strictly
     monotonically with the interaction range $r$ (`optimalMesoscale_strictMono_range`).
5. **Cross-Domain Validation Models & Counterexample Witnesses (Section 4, Appendix B, Appendix C)**:
   - 2D Ising model (`DomainModels.lean`): MaxEnt spin probabilities $p_\pm = (1 \pm m)/2$,
     canonical i.i.d. block measure `isingBlockMeasure` built on `ProbabilityTheory.bernoulliHomMeasure`
     and `ProbabilityTheory.isingSpin` with exact block-average mean $m$ and variance
     $(1 - m^2) / b^2$, discrete block MaxEnt optimality and uniqueness (`isingBlockMaxEntPMF`,
     `isMaxEnt_isingBlockMaxEntPMF`), periodic 2D nearest-neighbor coupling matrix `ising2DCoupling`
     wired into canonical `ProbabilityTheory.isingHamiltonian`, `ProbabilityTheory.flipConfig`, and
     `ProbabilityTheory.isingBoltzmannWeight`, canonical Metropolis Markov kernel
     (`singleSpinFlipKernel`, `isingMetropolisKernel`, `isReversible_isingMetropolisKernel`,
     `invariant_isingMetropolisKernel_pow`, `metropolisAcceptProb`, `metropolis_detailed_balance`,
     `metropolis_detailed_balance_ising`), Onsager critical temperature bounds
     (`ising2DCriticalTemp`, `ising2DCriticalTemp_unit_bounds`, `ising2DCriticalTemp_appendixC_bounds`
     proving $2.0 < 2.2 < T_c(1) < 2.5$ and $2.269 < T_c(1) < 2.270$), torus block readout
     discretization (`discretizeBlockMean`, `discretizeBlockMeanFin3`, `torusBlockEquiv`,
     `isingLatticeCoarseGrain`, `isingLatticeCoarseGrainFin3`, `isingLatticeCoarseGrain_flipConfig`,
     `effectiveInfoENNReal_isingLatticeCoarseGrain_eq_fin3`), and Appendix B.1 mixture/pooled
     effective-information bounds (`isingLatticeBlockMeasure`, `isingTargetMixtureMeasure`,
     `isingPooledBlockJointLaw`, `perBlockEffectiveInfoBits_isingMetropolis_le`,
     `appendixB1_ising_system_witness`).
   - Agent-based collective stigmergy model (`AgentBasedModel.lean`): Boltzmann neighbor selection
     (`abmNeighborPMF`, `abmPartitionFn`, `abmNeighborProb`, `sum_abmNeighborProb_eq_one`,
     `abmNeighborProb_const`, `abmNeighborProb_lt_iff`), periodic lattice transition kernel
     (`vonNeumannNeighbor`, `vonNeumannNeighbor_injective`, `abmAgentKernel`,
     `abmAgentKernel_const_block`), pheromone deposition/evaporation/Gaussian diffusion
     (`pheromoneUpdate`, `abmGaussianWeight`, `abmGaussianWeight_symm`, `abmGaussianKernelWeight`,
     `abmDiffuseStep`, `abmDiffuseStep_nonneg`, `abmDiffuseStep_const`, `sum_abmDiffuseStep`),
     coupled $N$-agent + pheromone Markov kernel (`ABMState`, `abmAgentCount`, `sum_abmAgentCount_eq`,
     `abmMultiAgentPMF`, `abmStepKernel`, `instIsMarkovKernel_abmStepKernel`,
     `abmStepKernel_ae_mass_eq`, `abmStepKernel_ae_nonneg`), block-constant interventions
     (`abmBlockConstPheromone`, `abmInterventionMeasure`, `abmTargetMixtureMeasure`), empirical
     tertile readout discretization and EI bridge (`abmTertileDiscretize`,
     `abmTertileDiscretizeFin3`, `monotone_abmTertileDiscretize`, `abmBlockCoarseGrain`,
     `abmBlockCoarseGrainFin3`, `abmStateCoarseGrain`, `abmBlockCoarseGrain_const_block`,
     `measurable_abmBlockCoarseGrainFin3`, `effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3`,
     `effectiveInfoBits_abmStepKernel_le`, `perBlockEffectiveInfoBits_abmStepKernel_le`,
     `appendixB2_abm_system_witness`).
   - Compiling standard-Lean-axioms counterexamples for all three statement refinements in
     `arXiv:2508.12016v1` (`ModelsAndErrata.lean`:
     `counterexample_thm1_without_small_scale_coherence`,
     `counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`,
     `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`,
     `counterexample_lemma2_diffusive_approx_not_decaying`,
     `counterexample_eq3_uniform_binary_maxent`, and `exists_counterexample_eq3_in_Ioo`; see
     `## Formalization Notes` below).
   - Empirical Monte Carlo simulation trajectories and numerical plots/tables in Section 4
     (Figures 1–2 and Tables 1–2) are computational experiments; all analytical equations,
     probability distributions, variance identities, and transition rules defining those models are
     formalized in `DomainModels.lean` and `AgentBasedModel.lean`.

## Formalization Notes

During formalization of Liang Chen, *"A Law of Emergence: Maximum Causal Power at the Mesoscale"*,
`arXiv:2508.12016v1` (`main.tex`), three source statements required
explicit hypotheses or corrected functional forms; each has a compiling standard-Lean-axioms
counterexample in `Papers/arxiv_2508_12016/ModelsAndErrata.lean` together with the sharp repaired
statement and all downstream proofs:

### 1. Small-Scale Coherence Hypothesis in Theorem 1 (`main.tex:144-156`, `main.tex:300-311`, `arXiv:2508.12016v1`)

- **Observation**: Theorem 1 (*Middle-Scale Peak*, `main.tex:144-146`) and Equations (3)–(4)
  (`main.tex:148-156`) assume A1–A3 (in particular $s_\ell \in (0, 1)$ strictly decreasing with
  $\lim_{\ell \to \infty} s_\ell = 0$) and $\lim_{\ell \to \infty} s_\ell \ell^{d/2} = 0$, while
  its proof in Appendix A (`main.tex:307`) additionally invokes small-scale coherence
  $g(\ell) = 2\ell s'(\ell) + d\,s(\ell) > 0$ just above the interaction range $r$: *"For small
  $\ell$ (just above $r$): The block is small enough to respond coherently, so the response is
  strong. $s_\ell \approx 1$ and its derivative $s'_\ell$ is close to zero. Thus, $g(\ell) \approx d
  > 0$, which implies $f'(\ell) > 0$. The function is increasing."* Without constraining the
  small-scale logarithmic derivative $\ell s'(\ell)/s(\ell)$, $g(\ell)$ can remain strictly
  negative on all of $(r, \infty)$, placing the maximum on $[r, \infty)$ at the boundary $\ell = r$
  rather than at an interior point $\ell^* > r$.
- **Counterexample**: For $d = 1$ and $r = 1$, `Papers.arxiv_2508_12016.boundaryPeakResponse`
  ($s(\ell) = (1 + \ell)^{-1}$) satisfies all conditions of Assumption A2 and
  $\lim_{\ell \to \infty} s(\ell)\ell^{1/2} = 0$, yet $f(\ell) = \ell / (1 + \ell)^2$ has
  derivative $f'(\ell) = (1 - \ell)/(1 + \ell)^3$, which vanishes at $\ell = 1$ and is strictly
  negative on $(1, \infty)$; accordingly,
  `Papers.arxiv_2508_12016.counterexample_thm1_without_small_scale_coherence`,
  `Papers.arxiv_2508_12016.counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`,
  and `Papers.arxiv_2508_12016.counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`
  prove that `snrProxy 1 s`, `mesoscaleEILowerBound C 1 s` ($C > 0$), single-block
  `effectiveInfoBits`, and multi-block `perBlockEffectiveInfoBits` ($\sigma \ne 0, V_0 > 0$) are
  strictly decreasing on $[1, \infty)$ with no local maximum on $(1, \infty)$.
- **Repaired statement & downstream results**: Making the Appendix A line 307 small-scale
  coherence condition explicit (`0 < snrDerivFactor d (s l₀) s'₀ l₀` or
  `∃ l₁ > l₀, snrProxy d s l₀ < snrProxy d s l₁`) yields the full interior global peak in
  `Papers.arxiv_2508_12016.middle_scale_peak_snrProxy`,
  `Papers.arxiv_2508_12016.middle_scale_peak_mesoscaleEILowerBound`,
  `Papers.arxiv_2508_12016.middle_scale_peak_of_snrDerivFactor_pos`,
  `Papers.arxiv_2508_12016.middle_scale_peak_effectiveInfoBits`, and
  `Papers.arxiv_2508_12016.middle_scale_peak_perBlockEffectiveInfoBits`, jointly inhabited by the
  smooth local-interaction profile `Papers.arxiv_2508_12016.localResponse` in
  `Papers/arxiv_2508_12016/LocalResponseModel.lean` (`localResponse_satisfies_middle_scale_peak_hypotheses`,
  `localResponse_unique_mesoscale_peak`, `localResponse_unique_mesoscale_peak_effectiveInfoBits`,
  `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`, and `optimalMesoscale_gt_range`
  showing $\ell^* = r \sqrt{d/(4\alpha - d)} > r$ for $d / 4 < \alpha < d / 2$). Note that for
  general non-Gaussian systems, Theorem 1 only establishes an interior peak of the EI lower bound
  (`mesoscaleEILowerBound`) rather than `perBlockEffectiveInfoBits` itself; an interior peak of
  `perBlockEffectiveInfoBits` (and `effectiveInfoBits`) itself is proved only in the exact linear
  Gaussian channel case under continuous Gaussian MaxEnt inputs
  (`middle_scale_peak_perBlockEffectiveInfoBits`, `middle_scale_peak_effectiveInfoBits`, and
  `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`). Note also that Appendix A
  (`main.tex:308`) argues that writing $s_\ell = h(\ell)\ell^{-d/2}$ with $h(\ell) \to 0$ forces
  $g(\ell) < 0$ for all large $\ell$; oscillatory $h(\ell)$ need not satisfy $h'(\ell) < 0$
  pointwise everywhere, so the repaired proof establishes interior global maximality via the
  Extreme Value Theorem on $[\ell_0, B]$ and proves strict global uniqueness under derivative-factor
  sign change (`strict_global_max_*`).

### 2. Diffusive Mode Expression in Appendix A Lemma 2 (`main.tex:296-298`, `arXiv:2508.12016v1`)

- **Observation**: Appendix A Lemma 2 (*Locality-Limited Response*, `main.tex:297`) writes: *"For
  diffusive dynamics, the relaxation time of a mode of wavelength $\ell$ is $\tau_\ell \propto
  \ell^2$, so the response after a small $\Delta t$ is $s_\ell \approx 1 - \Delta t/\tau_\ell
  \approx 1 - c/\ell^2$. For large $\ell$, this implies a power-law decay. The condition
  $s_\ell = o(\ell^{-d/2})$ is physically well-motivated for any local dynamics in $d \ge 1$."*
  Because $\ell^2$ sits in the denominator, $s_{\mathrm{diff}}(\ell) = 1 - c / \ell^2$ ($c > 0$) is
  strictly *increasing* on $(0, \infty)$ and converges to $1$ rather than $0$.
- **Counterexample**: `Papers.arxiv_2508_12016.diffusiveModeApprox` and
  `Papers.arxiv_2508_12016.counterexample_lemma2_diffusive_approx_not_decaying` prove for every
  $c > 0$ and $d > 0$ that $1 - c / \ell^2$ is `StrictMonoOn` on $(0, \infty)$, tends to $1$ as
  $\ell \to \infty$, and fails $\lim_{\ell \to \infty} s_{\mathrm{diff}}(c, \ell)\ell^{d/2} = 0$.
- **Repaired statement & downstream results**: Power-law decay for $c \ell^{-\alpha}$
  ($\alpha > d/2$) is proved in `Papers.arxiv_2508_12016.tendsto_powerLaw_mul_rpow_half_atTop`,
  and the smooth crossover profile $s(\ell) = (1 + (\ell / r)^2)^{-\alpha}$ ($\alpha > d/4 > 0$,
  $r > 0$) matching small-scale near-unit response $s(\ell) \approx 1 - \alpha(\ell/r)^2$
  ($\ell \ll r$) and large-scale power-law decay $s(\ell) \sim (\ell/r)^{-2\alpha}$ ($\ell \gg r$)
  is analyzed in `Papers.arxiv_2508_12016.localResponse`, `localResponse_mem_Ioo`,
  `strictAntiOn_localResponse`, `tendsto_localResponse_atTop_zero`, and
  `tendsto_localResponse_mul_rpow_half_atTop` (proving $s(\ell) \le r^{2\alpha} \ell^{-2\alpha}$
  and $\lim_{\ell \to \infty} s(\ell)\ell^{d/2} = 0$).

### 3. Gaussian-Input Condition in Equation (3) (`main.tex:148-151`, `arXiv:2508.12016v1`)

- **Observation**: Section 3.3 Equation (3) (`main.tex:148-151`) states
  $\bar{\mathrm{EI}}_\ell \ge \frac{1}{2}\log_2(1 + s_\ell^2 \mathrm{Var}(M_t) / \mathrm{Var}(\eta_\ell))$
  by appealing to the linear Gaussian channel capacity without specifying that the input $M_t$ is
  Gaussian. For fixed Gaussian additive noise and an arbitrary (e.g., discrete) input of variance
  $V_0$, $\frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$ is the AWGN *upper* bound; it becomes a
  *lower* bound (worst-case additive noise) when $M_t \sim \mathcal{N}(0, V_0)$ is the continuous
  variance-constrained MaxEnt distribution.
- **Counterexample**: `Papers.arxiv_2508_12016.uniformBinarySpinMeasure`,
  `Papers.arxiv_2508_12016.counterexample_eq3_uniform_binary_maxent`, and
  `Papers.arxiv_2508_12016.exists_counterexample_eq3_in_Ioo` prove that under the
  discrete uniform binary MaxEnt input on $\{-1, +1\}$ (mean $0$, variance $V_0 = 1$), for every
  $N_\ell > 0$ and $s_\ell \in \mathbb{R}$ with $3 N_\ell < s_\ell^2$ (explicitly witnessed in the
  Assumption A2 interval $(0, 1)$ by $s_\ell = 1/2, N_\ell = 1/16$), the linear Gaussian channel's
  `effectiveInfoBits` is at most $1$ bit, strictly smaller than
  `gaussianChannelBound s_l 1 N_l > 1`.
- **Repaired statement & downstream results**: `Papers/arxiv_2508_12016/GaussianChannel.lean`
  proves the continuous Gaussian MaxEnt uniqueness theorem
  (`diffEntropy_le_gaussianReal_of_variance_le`, `diffEntropy_eq_gaussianReal_iff_of_mean_zero`,
  `diffEntropy_eq_gaussianReal_iff_of_mean_eq`), the AWGN upper bound for general square-integrable
  inputs (`channelMutualInfo_linearGaussianKernel_le`, `effectiveInfoBits_linearGaussianKernel_le`,
  `channelMutualInfo_linearGaussianKernel_le_of_variance_le`,
  `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`),
  the Donsker–Varadhan worst-case additive noise lower bound under Gaussian input for single
  blocks (`ofReal_gaussianChannel_le_mutualInfo`,
  `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`,
  `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`), multi-block systems
  (`gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
  `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`), and arbitrary
  coarse-graining maps `T` (`*_of_macro_gaussian`), and exact equality for `linearGaussianKernel`
  and `productLinearGaussianKernel` (`effectiveInfoBits_linearGaussianKernel_gaussianReal`,
  `effectiveInfoBits_linearGaussianKernel_noiseVariance`,
  `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`).

## Architecture & Section-to-Module Mapping

| Source Section (`arXiv:2508.12016v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1.3 (Eq. 1, `main.tex:82-86`) | `Papers/arxiv_2508_12016/InterventionalFramework.lean` | `emergenceLagrangian`, `emergenceAction`, `emergenceAction_eq_sub`, `emergenceAction_le_iff_of_complexity_eq` |
| Section 2 (Definitions 1–3 & Eq. 2, `main.tex:100-121`) | `Papers/arxiv_2508_12016/InterventionalFramework.lean` | `iteratedKernel`, `isMarkovKernel_iteratedKernel`, `iteratedKernel_add`, `LatticeBlock`, `card_latticeBlock`, `blockMean`, `IsMacroConsistent`, `IsMaxEntIntervention`, `maxEntPMF`, `isMaxEntIntervention_iff_eq_maxEntPMF`, `uniformMaxEntPMF`, `macroJointLaw`, `effectiveInfoENNReal`, `effectiveInfoNats`, `effectiveInfoBits`, `perBlockEffectiveInfoBits`, `perBlockEffectiveInfoBits_one`, `perBlockEffectiveInfoBits_le_iff_of_pos`, `effectiveInfoENNReal_le_channelMutualInfo`, `effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal`, `effectiveInfoBits_le_logb_two_card`, `fst_macroJointLaw_uniformMaxEntPMF`, `effectiveInfoNats_uniformMaxEntPMF_eq`, `effectiveInfoBits_uniformMaxEntPMF_le`, `exists_uniformMaxEntPMF_effectiveInfo_pos` |
| Section 3.2 (A1, A3), Section 3.3 (Eqs. 3–4) & Appendix A (Lemma 1) (`main.tex:138-156, 292-294`) | `Papers/arxiv_2508_12016/NoiseAndChannel.lean` | `blockAvgRV`, `integral_blockAvgRV_eq_target`, `variance_blockAvgRV_eq_div`, `variance_blockAvgRV_eq_mul_rpow_neg`, `noiseVariance`, `variance_blockAvgRV_eq_noiseVariance`, `variance_blockAvgRV_of_iIndepFun`, `strictAntiOn_noiseVariance`, `tendsto_noiseVariance_atTop`, `snrProxy`, `gaussianChannelBound`, `mesoscaleEILowerBound`, `gaussianChannelBound_eq_mesoscaleEILowerBound`, `integral_toReal_klDiv_gaussianReal_channel_eq`, `gaussianChannelBound_le_integral_klDiv_of_moment_matched` |
| Section 2.2 (Def. 2, continuous MaxEnt), Section 2.3 (Def. 3) & Section 3.3 (Eqs. 3–4) (`main.tex:107-121, 148-156`) | `Papers/arxiv_2508_12016/GaussianChannel.lean` | `linearGaussianKernel`, `effectiveInfoENNReal_one_id`, `channelMutualInfo_linearGaussianKernel_le`, `effectiveInfoBits_linearGaussianKernel_le`, `channelMutualInfo_linearGaussianKernel_le_of_variance_le`, `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`, `ofReal_gaussianChannel_le_mutualInfo`, `ofReal_gaussianChannel_le_mutualInfo_of_var`, `gaussianChannelBound_le_toReal_mutualInfo_div_log_two`, `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`, `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`, `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`, `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`, `gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`, `mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`, `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`, `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`, `effectiveInfoENNReal_linearGaussianKernel_gaussianReal`, `effectiveInfoBits_linearGaussianKernel_gaussianReal`, `effectiveInfoBits_linearGaussianKernel_noiseVariance`, `effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`, `productLinearGaussianKernel`, `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`, `diffEntropy_le_gaussianReal_of_variance_le`, `diffEntropy_eq_gaussianReal_iff_of_mean_zero`, `diffEntropy_eq_gaussianReal_iff_of_mean_eq`, `gaussianBlockMeasure`, `integral_blockAvgRV_gaussianBlockMeasure`, `variance_blockAvgRV_gaussianBlockMeasure`, `map_blockAvgRV_gaussianBlockMeasure` |
| Section 3.2 (A2), Section 3.3 (Theorem 1) & Appendix A (Lemma 2, Eq. 5, Proof of Theorem 1) (`main.tex:139, 144-157, 296-311`) | `Papers/arxiv_2508_12016/MiddleScalePeak.lean` | `snrDerivFactor`, `hasDerivAt_snrProxy`, `snrProxy_deriv_eq_mul_snrDerivFactor`, `snrProxy_deriv_eq_zero_iff`, `tendsto_powerLaw_mul_rpow_half_atTop`, `tendsto_snrProxy_atTop_zero_of_decay`, `tendsto_mesoscaleEILowerBound_atTop_zero_of_decay`, `exists_interior_critical_point_snrProxy`, `middle_scale_peak_snrProxy`, `middle_scale_peak_mesoscaleEILowerBound`, `middle_scale_peak_of_snrDerivFactor_pos`, `middle_scale_peak_effectiveInfoBits`, `middle_scale_peak_perBlockEffectiveInfoBits`, `strict_global_max_of_snrDerivFactor_sign_change`, `strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change`, `strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change` |
| Section 3.2 (A2), Section 3.3 (Theorem 1), Appendix A (Lemma 2) & Appendix C (`main.tex:139, 144-157, 296-311, 359-370`) | `Papers/arxiv_2508_12016/LocalResponseModel.lean` | `localResponse`, `localResponse_mem_Ioo`, `strictAntiOn_localResponse`, `tendsto_localResponse_atTop_zero`, `tendsto_localResponse_mul_rpow_half_atTop`, `optimalMesoscale`, `optimalMesoscale_pos`, `optimalMesoscale_gt_range`, `hasDerivAt_localResponse`, `snrDerivFactor_localResponse`, `localResponse_satisfies_middle_scale_peak_hypotheses`, `localResponse_satisfies_middle_scale_peak_hypotheses_of_lt`, `localResponse_unique_mesoscale_peak`, `localResponse_unique_mesoscale_peak_effectiveInfoBits`, `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`, `optimalMesoscale_strictMono_range` |
| Section 4.1, Appendix B.1 & Appendix C (`main.tex:165-195, 316-348, 359-370`) | `Papers/arxiv_2508_12016/DomainModels.lean` | `isingSpinPosProb`, `isingSpinNegProb`, `isingSpinMean_eq_target`, `isingSpinVariance_eq`, `eq_isingSpinProb_iff`, `isingBlockMeasure`, `integral_blockAvgRV_isingBlockMeasure`, `variance_blockAvgRV_isingBlockMeasure`, `variance_isingBlockAvgRV_eq`, `isingBlockMaxEntPMF`, `isMaxEnt_isingBlockMaxEntPMF`, `ising2DCoupling`, `isingHamiltonian_ising2DCoupling`, `isingHamiltonian_ising2DCoupling_flipConfig`, `isingGibbsMeasure_eq_gibbsMeasure_count`, `singleSpinFlipKernel`, `isingMetropolisKernel`, `isReversible_isingMetropolisKernel`, `invariant_isingMetropolisKernel_pow`, `metropolisAcceptProb`, `metropolis_detailed_balance`, `metropolis_detailed_balance_ising`, `ising2DCriticalTemp`, `ising2DCriticalTemp_unit_bounds`, `ising2DCriticalTemp_appendixC_bounds`, `discretizeBlockMean`, `discretizeBlockMeanFin3`, `torusBlockEquiv`, `isingLatticeCoarseGrain`, `isingLatticeCoarseGrainFin3`, `isingLatticeCoarseGrain_flipConfig`, `effectiveInfoENNReal_isingLatticeCoarseGrain_eq_fin3`, `effectiveInfoBits_isingMetropolis_le`, `perBlockEffectiveInfoBits_isingMetropolis_le`, `isingLatticeBlockMeasure`, `isingTargetMixtureMeasure`, `isingPooledBlockJointLaw`, `appendixB1_ising_system_witness` |
| Section 4.2 & Appendix B.2 (`main.tex:198-230, 350-357`) | `Papers/arxiv_2508_12016/AgentBasedModel.lean` | `abmNeighborPMF`, `abmPartitionFn`, `abmNeighborProb`, `sum_abmNeighborProb_eq_one`, `abmNeighborProb_const`, `abmNeighborProb_lt_iff`, `vonNeumannNeighbor`, `vonNeumannNeighbor_injective`, `abmAgentKernel`, `abmAgentKernel_const_block`, `pheromoneUpdate`, `abmGaussianWeight`, `abmGaussianWeight_symm`, `abmGaussianKernelWeight`, `abmDiffuseStep`, `abmDiffuseStep_nonneg`, `abmDiffuseStep_const`, `sum_abmDiffuseStep`, `ABMState`, `abmAgentCount`, `sum_abmAgentCount_eq`, `abmMultiAgentPMF`, `abmStepKernel`, `abmStepKernel_ae_mass_eq`, `abmStepKernel_ae_nonneg`, `abmBlockConstPheromone`, `abmInterventionMeasure`, `abmTargetMixtureMeasure`, `abmTertileDiscretize`, `abmTertileDiscretizeFin3`, `monotone_abmTertileDiscretize`, `abmBlockCoarseGrain`, `abmBlockCoarseGrainFin3`, `abmStateCoarseGrain`, `abmBlockCoarseGrain_const_block`, `effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3`, `effectiveInfoBits_abmStepKernel_le`, `perBlockEffectiveInfoBits_abmStepKernel_le`, `appendixB2_abm_system_witness` |
| Formalization Notes Counterexamples (`main.tex:144-151, 297`) | `Papers/arxiv_2508_12016/ModelsAndErrata.lean` | `boundaryPeakResponse`, `counterexample_thm1_without_small_scale_coherence`, `counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`, `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`, `diffusiveModeApprox`, `counterexample_lemma2_diffusive_approx_not_decaying`, `uniformBinarySpinMeasure`, `counterexample_eq3_uniform_binary_maxent`, `exists_counterexample_eq3_in_Ioo` |

## Statement-Level Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1.3 Eq. 1 (`main.tex:82-86`) | `emergenceLagrangian`, `emergenceAction`, `emergenceAction_eq_sub`, `emergenceAction_le_iff_of_complexity_eq` | Source considers a macro-trajectory $m(t)$, causal efficacy $\mathcal{I}_{\mathrm{cause}}(m)$, descriptive complexity $\mathcal{C}(m)$, and weight $\lambda \in \mathbb{R}$; Lean takes `(I_cause C : M → ℝ) (lam : ℝ) (μ : Measure ℝ) (m : ℝ → M)` with explicit `Integrable (fun t ↦ I_cause (m t)) μ` and `Integrable (fun t ↦ C (m t)) μ` on integral identities | Source defines $\mathcal{S}[m] = \int (\mathcal{I}_{\mathrm{cause}}(m) - \lambda\,\mathcal{C}(m))\,dt$ and reduces equal-complexity optimization to maximizing $\mathcal{I}_{\mathrm{cause}}$; Lean defines `emergenceLagrangian` and `emergenceAction`, proves `emergenceAction_eq_sub`, and proves `emergenceAction_le_iff_of_complexity_eq` | Canonical Bochner integral `∫ t, ... ∂μ` on `MeasureTheory.Measure ℝ` | Non-vacuous on all integrable trajectories; Bochner integral linearity guarded by `Integrable` | `FAITHFUL` |
| Section 2.1 Def. 1 (`main.tex:100-102`) | `iteratedKernel`, `isMarkovKernel_iteratedKernel`, `iteratedKernel_add`, `LatticeBlock`, `card_latticeBlock`, `latticeBlock_nonempty`, `blockMean`, `blockMean_const`, `blockMean_add`, `blockMean_smul`, `measurable_blockMean` | Source takes microstates $x \in \mathcal{X}$ evolving under a discrete-time Markov transition kernel $K(x' \mid x)$, coarse-graining maps $T_\ell : \mathcal{X} \to \mathcal{M}_\ell$, and $d$-dimensional blocks of linear size $\ell$; Lean takes `K : ProbabilityTheory.Kernel X X` with `[IsMarkovKernel K]` and `LatticeBlock d l = (Fin d → Fin l)` with `0 < l` for `blockMean_const` | Source defines multi-step transitions and block-averaging coarse-graining over $\ell^d$ sites; Lean defines `iteratedKernel K n`, proves `IsMarkovKernel (iteratedKernel K n)` and `iteratedKernel_add`, proves `Fintype.card (LatticeBlock d l) = l ^ d`, and proves constant preservation, linearity, and measurability of `blockMean` | Canonical `ProbabilityTheory.Kernel`, `Kernel.comp`, `Fin d → Fin l`, and finite-sum arithmetic mean | Non-vacuous for all measurable spaces $X$, Markov kernels $K$, dimensions $d$, and block sizes $l > 0$; division by $l^d$ guarded by `0 < l` in `blockMean_const` | `FAITHFUL` |
| Section 2.2 Def. 2 (`main.tex:107-111`) | `IsMacroConsistent`, `fiberFinset`, `fiberCard`, `fiberCard_apply_pos`, `fiberCard_pos_of_surjective`, `IsMaxEntIntervention`, `maxEntPMF`, `map_maxEntPMF`, `pmfShannonEntropyReal_le_maxEntPMF`, `isMaxEntIntervention_maxEntPMF`, `isMaxEntIntervention_iff_eq_maxEntPMF`, `pmfShannonEntropyReal_maxEntPMF`, `uniformMaxEntPMF`, `isMaxEntIntervention_uniformMaxEntPMF`, `diffEntropy_le_gaussianReal_of_variance_le`, `diffEntropy_eq_gaussianReal_iff_of_mean_zero`, `diffEntropy_eq_gaussianReal_iff_of_mean_eq`, `gaussianBlockMeasure`, `isingBlockMaxEntPMF`, `isMaxEnt_isingBlockMaxEntPMF` | Source takes a coarse-graining map $T_\ell : \mathcal{X} \to \mathcal{M}_\ell$ and a target macrostate constraint; Lean formalizes the discrete finite-space case (`[Fintype X] [DecidableEq M]`, `T : X → M`, `q : PMF M`, with `hq : ∀ m ∈ q.support, 0 < fiberCard T m` or `hT : Function.Surjective T`), the Ising block mean-constrained case (`0 < b`, `m ∈ Icc (-1) 1`), and the continuous variance-constrained case on $\mathbb{R}$ (`MemLp id 2 P`, `0 < V₀`, `Var[id; P] ≤ V₀`) | Source defines $\mathrm{do}_\ell[X_t]$ as the microstate distribution maximizing entropy subject to a macrostate constraint; Lean proves `maxEntPMF` is the unique discrete MaxEnt intervention with $H(\mathrm{maxEntPMF}) = H(q) + \sum_m q(m)\log\lvert T^{-1}(m)\rvert$, specializes to `uniformMaxEntPMF`, proves `isingBlockMaxEntPMF` uniquely maximizes Ising block Shannon entropy at expected magnetization $m$, and proves $\mathcal{N}(m, V_0)$ uniquely maximizes continuous differential entropy at mean $m$ and variance $\le V_0$ | Canonical `PMF`, `PMF.map`, `PMF.uniformFintype`, `InformationTheory.boltzmannPMF`, `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.diffEntropy`, `ProbabilityTheory.gaussianReal` | Inhabited on every finite surjective map $T : X \to M$, every $m \in [-1, 1]$, and every $V_0 > 0$; fiber cardinality proved strictly positive before inversion | `FAITHFUL` |
| Section 2.3 Def. 3 & Eq. 2 (`main.tex:115-121, 152`) | `macroJointLaw`, `isProbabilityMeasure_macroJointLaw`, `fst_macroJointLaw`, `snd_macroJointLaw`, `effectiveInfoENNReal`, `effectiveInfoNats`, `effectiveInfoBits`, `perBlockEffectiveInfoBits`, `perBlockEffectiveInfoBits_one`, `perBlockEffectiveInfoBits_le_iff_of_pos`, `effectiveInfoENNReal_le_channelMutualInfo`, `effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal`, `effectiveInfoNats_le_shannonEntropyReal_map`, `effectiveInfoBits_le_logb_two_card`, `fst_macroJointLaw_uniformMaxEntPMF`, `effectiveInfoNats_uniformMaxEntPMF_eq`, `effectiveInfoBits_uniformMaxEntPMF_le`, `exists_uniformMaxEntPMF_effectiveInfo_pos` | Source takes Markov kernel $K$, time step $\Delta t$, coarse-graining $T_\ell$, and uniform MaxEnt intervention $\mu_{\mathrm{do}}$; Lean takes `(K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do]` and wires `uniformMaxEntPMF T hT_surj` directly into `macroJointLaw` and `effectiveInfo*` | Source defines $\mathrm{EI}_\ell = I_{\mathrm{do}_\ell}(M_t; M_{t+\Delta t})$ and per-block $\bar{\mathrm{EI}}_\ell$, and notes $\mathrm{EI}_\ell \le H(M_t)$ (line 152); Lean proves marginal laws, data processing, $I(M_t; M_{t+\Delta t}) = H(M_t) - H(M_t \mid M_{t+\Delta t}) \le H(M_t) \le \log_2\lvert M\rvert$, and the exact `uniformMaxEntPMF` bridge $I = \log\lvert M\rvert - H(M_t \mid M_{t+\Delta t})$ | Canonical `Measure.compProd` (`⊗ₘ`), `InformationTheory.mutualInfo`, `InformationTheory.channelMutualInfo`, `InformationTheory.shannonEntropyReal`, `InformationTheory.condEntropyReal` | Non-vacuous (`exists_uniformMaxEntPMF_effectiveInfo_pos`); base-2 conversion $\log_2 = \log / \log 2$ consistent throughout | `FAITHFUL` |
| Section 3.2 A1, A3 & Appendix A Lemma 1 (`main.tex:138, 140, 292-294`) | `blockAvgRV`, `integrable_blockAvgRV`, `memLp_blockAvgRV`, `integral_blockAvgRV_eq_target`, `variance_blockAvgRV_eq_div`, `variance_blockAvgRV_eq_mul_rpow_neg`, `noiseVariance`, `noiseVariance_natCast`, `variance_blockAvgRV_eq_noiseVariance`, `variance_blockAvgRV_of_iIndepFun`, `noiseVariance_pos`, `strictAntiOn_noiseVariance`, `tendsto_noiseVariance_atTop`, `integral_blockAvgRV_gaussianBlockMeasure`, `variance_blockAvgRV_gaussianBlockMeasure` | Source assumes $\ell^d$ i.i.d. (or uncorrelated) micro-variables $\{z_i\}$ in a block of linear size $\ell > 0$ with target mean $m$ and site variance $\sigma_0^2$; Lean takes `hl : 0 < l`, `hz : ∀ i : LatticeBlock d l, MemLp (z i) 2 P`, `hindep : Pairwise fun i j ↦ z i ⟂ᵢ[P] z j` (or `iIndepFun z P`), and `hvar : ∀ i, variance (z i) P = σ₀ ^ 2` | Source concludes $\mathbb{E}[\bar{z}_\ell] = m$ and $\mathrm{Var}(\eta_\ell) = \sigma_0^2 / \ell^d = \sigma^2 \ell^{-d}$; Lean proves `∫ ω, blockAvgRV z ω ∂P = m`, `variance (blockAvgRV z) P = σ₀ ^ 2 / (l : ℝ) ^ d = σ₀ ^ 2 * (l : ℝ) ^ (-(d : ℝ)) = noiseVariance σ₀ d l`, strict decrease on $(0, \infty)$, and convergence to $0$ as $\ell \to \infty$ | Canonical `ProbabilityTheory.variance`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, `MeasureTheory.MemLp`, `Real.rpow` | Non-vacuous for all $d, l \ge 1$ and $\sigma_0 \ne 0$ (witnessed by `gaussianBlockMeasure` and `isingBlockMeasure`); denominator $l^d \ne 0$ guarded by `0 < l` | `FAITHFUL` |
| Section 3.3 Eqs. 3–4 (`main.tex:148-156`) | `snrProxy`, `gaussianChannelBound`, `mesoscaleEILowerBound`, `gaussianChannelBound_eq_mesoscaleEILowerBound`, `integral_toReal_klDiv_gaussianReal_channel_eq`, `gaussianChannelBound_eq_integral_klDiv_div_log_two`, `klDiv_gaussianReal_channel_le_of_moment_matched`, `gaussianChannelBound_le_integral_klDiv_of_moment_matched`, `linearGaussianKernel`, `effectiveInfoENNReal_one_id`, `channelMutualInfo_linearGaussianKernel_le`, `effectiveInfoBits_linearGaussianKernel_le`, `channelMutualInfo_linearGaussianKernel_le_of_variance_le`, `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`, `ofReal_gaussianChannel_le_mutualInfo`, `ofReal_gaussianChannel_le_mutualInfo_of_var`, `gaussianChannelBound_le_toReal_mutualInfo_div_log_two`, `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`, `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`, `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`, `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`, `gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`, `mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`, `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`, `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`, `effectiveInfoENNReal_linearGaussianKernel_gaussianReal`, `effectiveInfoBits_linearGaussianKernel_gaussianReal`, `effectiveInfoBits_linearGaussianKernel_noiseVariance`, `effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`, `productLinearGaussianKernel`, `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`, `uniformBinarySpinMeasure`, `counterexample_eq3_uniform_binary_maxent`, `exists_counterexample_eq3_in_Ioo` | Source invokes Eq. (3) $\bar{\mathrm{EI}}_\ell \ge \frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$ without specifying that the input $M_t$ must be Gaussian; Lean disproves Eq. (3) for discrete uniform binary MaxEnt input (`counterexample_eq3_uniform_binary_maxent`, `exists_counterexample_eq3_in_Ioo`), proves the AWGN capacity upper bound for arbitrary inputs of second moment or variance $\le V_0$, proves the Donsker–Varadhan worst-case additive noise lower bound under continuous Gaussian MaxEnt input $M_t \sim \mathcal{N}(0, V_0)$ with uncorrelated residual $\mathbb{E}[\eta^2] \le N_\ell$ (for single blocks, multi-block systems via product superadditivity, and arbitrary coarse-graining maps `T`), and proves exact equality for `linearGaussianKernel` and `productLinearGaussianKernel` | Source concludes $\bar{\mathrm{EI}}_\ell \ge \frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell) = \frac{1}{2}\log_2(1 + C s_\ell^2 \ell^d)$ and reduces maximization to $f(\ell) = s_\ell^2 \ell^d$; Lean proves the disproof on discrete inputs, the exact lower bound under continuous Gaussian MaxEnt input, exact equality on the linear Gaussian channel, and strict monotone equivalence with `snrProxy` | Canonical `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.Kernel`, `InformationTheory.mutualInfo`, `InformationTheory.channelMutualInfo`, `InformationTheory.klDiv`, `InformationTheory.sum_mutualInfo_eval_le_of_fst_eq_pi`, `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv` | See `## Formalization Notes` Item 3; jointly inhabited (`exists_effectiveInfoBits_gaussian_input_witness`, `exists_perBlockEffectiveInfoBits_gaussian_input_witness`) | `REPAIRED (counterexample + repair in ## Formalization Notes)` |
| Section 3.2 A2 & Appendix A Lemma 2 (`main.tex:139, 296-298`) | `tendsto_powerLaw_mul_rpow_half_atTop`, `tendsto_snrProxy_atTop_zero_of_decay`, `tendsto_mesoscaleEILowerBound_atTop_zero_of_decay`, `localResponse`, `localResponse_mem_Ioo`, `strictAntiOn_localResponse`, `tendsto_localResponse_atTop_zero`, `tendsto_localResponse_mul_rpow_half_atTop`, `diffusiveModeApprox`, `counterexample_lemma2_diffusive_approx_not_decaying` | Source states that for finite interaction range $r > 0$, $s_\ell \in (0, 1)$ is strictly decreasing and decays as a power law satisfying $s_\ell = o(\ell^{-d/2})$, but writes $s_\ell \approx 1 - c/\ell^2$ on line 297; Lean formalizes both the disproof of $1 - c/\ell^2$ for $c, d > 0$ and the smooth finite-range power-law crossover profile $s(\ell) = (1 + (\ell/r)^2)^{-\alpha}$ for $r > 0, \alpha > d/4 > 0$ | Source concludes $s_\ell \in (0, 1)$ is strictly decreasing and $\lim_{\ell \to \infty} s_\ell \ell^{d/2} = 0$, forcing $f(\ell) \to 0$; Lean disproves decay of $1 - c/\ell^2$ (`counterexample_lemma2_diffusive_approx_not_decaying`), proves power-law decay `tendsto_powerLaw_mul_rpow_half_atTop` and `tendsto_snrProxy_atTop_zero_of_decay`, and proves `localResponse r α` satisfies A2 and $o(\ell^{-d/2})$ | Canonical `Filter.Tendsto`, `StrictAntiOn`, `StrictMonoOn`, `Real.rpow` | See `## Formalization Notes` Item 2; crossover profile `localResponse` verified on all $r > 0, \alpha > d/4 > 0$ | `REPAIRED (counterexample + repair in ## Formalization Notes)` |
| Section 3.3 Thm. 1 & Appendix A Eq. 5 and Proof of Thm. 1 (`main.tex:144-157, 300-311`) | `snrDerivFactor`, `hasDerivAt_snrProxy`, `snrProxy_deriv_eq_mul_snrDerivFactor`, `hasDerivAt_snrProxy_factored`, `snrProxy_deriv_pos_iff`, `snrProxy_deriv_neg_iff`, `snrProxy_deriv_eq_zero_iff`, `hasDerivAt_of_normalizedResponse`, `snrDerivFactor_of_normalizedResponse`, `exists_interior_critical_point_snrProxy`, `exists_gt_snrProxy_lt_of_snrDerivFactor_pos`, `middle_scale_peak_snrProxy`, `middle_scale_peak_mesoscaleEILowerBound`, `middle_scale_peak_of_snrDerivFactor_pos`, `middle_scale_peak_effectiveInfoBits`, `middle_scale_peak_perBlockEffectiveInfoBits`, `strict_global_max_of_snrDerivFactor_sign_change`, `strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change`, `strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change`, `optimalMesoscale`, `optimalMesoscale_gt_range`, `localResponse_satisfies_middle_scale_peak_hypotheses`, `localResponse_satisfies_middle_scale_peak_hypotheses_of_lt`, `localResponse_unique_mesoscale_peak`, `localResponse_unique_mesoscale_peak_effectiveInfoBits`, `localResponse_unique_mesoscale_peak_perBlockEffectiveInfoBits`, `boundaryPeakResponse`, `counterexample_thm1_without_small_scale_coherence`, `counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`, `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence` | Source Theorem 1 assumes A1–A3 and $s_\ell = o(\ell^{-d/2})$, while its proof (line 307) additionally uses small-scale coherence $g(\ell_0) = 2\ell_0 s'(\ell_0) + d s(\ell_0) > 0$; Lean proves counterexamples `boundaryPeakResponse` showing A1–A3 + $o(\ell^{-d/2})$ alone allow strictly decreasing `snrProxy`, `mesoscaleEILowerBound`, single-block `effectiveInfoBits`, and multi-block `perBlockEffectiveInfoBits` on $[r, \infty)$, and proves the repaired theorem under explicit small-scale coherence `0 < snrDerivFactor d (s l₀) s'₀ l₀` (or `snrProxy d s l₀ < snrProxy d s l₁`) as well as unconditionally on `localResponse r α` | Source derives $f'(\ell) = s_\ell \ell^{d-1}(2\ell s'_\ell + d s_\ell)$, the normalized substitution $s_\ell = h(\ell)\ell^{-d/2}$, and existence of an interior peak $\ell^* > r$ with $f'(\ell^*) = 0$; Lean proves all derivative identities, IVT critical-point existence, global maximality on $[\ell_0, \infty)$ at $\ell^* > \ell_0$ for `snrProxy`, `mesoscaleEILowerBound`, single-block `effectiveInfoBits`, and multi-block `perBlockEffectiveInfoBits`, and unique strict global maximality at $\ell^* = r\sqrt{d/(4\alpha - d)}$ for `localResponse r α` | Canonical `HasDerivAt`, `deriv`, `IsLocalMax`, `Filter.Tendsto`, `Real.rpow`, `effectiveInfoBits`, `perBlockEffectiveInfoBits`, `linearGaussianKernel`, `productLinearGaussianKernel` | See `## Formalization Notes` Item 1; jointly inhabited by `localResponse r α` for all $\sigma \ne 0, V_0 > 0, r > 0, d > 0$ and $d/4 < \alpha < d/2$ (`localResponse_satisfies_middle_scale_peak_hypotheses`) | `REPAIRED (counterexample + repair in ## Formalization Notes)` |
| Section 4.1 & Appendix B.1 (`main.tex:165-195, 316-348`) | `isingSpinPosProb`, `isingSpinNegProb`, `isingSpinPosProb_add_isingSpinNegProb`, `isingSpinProb_nonneg`, `isingSpinMean_eq_target`, `isingSpinVariance_eq`, `eq_isingSpinProb_iff`, `isingSpinPosProbUnit`, `isingBlockMeasure`, `integral_isingBlockSpinRV`, `variance_isingBlockSpinRV`, `variance_isingBlockAvgRV_eq`, `integral_blockAvgRV_isingBlockMeasure`, `variance_blockAvgRV_isingBlockMeasure`, `isingBlockMaxEntPMF`, `isingBlockMaxEntPMF_toMeasure`, `isMaxEnt_isingBlockMaxEntPMF`, `ising2DCoupling`, `ising2DCoupling_symm`, `isFerromagnetic_ising2DCoupling`, `isingHamiltonian_ising2DCoupling`, `isingHamiltonian_ising2DCoupling_flipConfig`, `isingGibbsMeasure_eq_gibbsMeasure_count`, `singleSpinFlipKernel`, `isReversible_singleSpinFlipKernel_count`, `isingMetropolisKernel`, `isReversible_isingMetropolisKernel`, `invariant_isingMetropolisKernel`, `invariant_isingMetropolisKernel_pow`, `metropolisAcceptProb`, `metropolisAcceptProb_mem_Ioc`, `metropolisAcceptProb_of_nonpos`, `metropolis_detailed_balance`, `metropolis_detailed_balance_ising`, `ising2DCriticalTemp`, `ising2DCriticalTemp_pos`, `exp_two_div_ising2DCriticalTemp_one`, `ising2DCriticalTemp_unit_bounds`, `discretizeBlockMean`, `discretizeBlockMeanFin3`, `discretizeBlockMean_zero`, `discretizeBlockMean_neg`, `monotone_discretizeBlockMean`, `torusBlockEquiv`, `isingLatticeCoarseGrain`, `isingLatticeCoarseGrainFin3`, `isingLatticeCoarseGrain_flipConfig`, `effectiveInfoENNReal_isingLatticeCoarseGrain_eq_fin3`, `effectiveInfoBits_isingMetropolis_le`, `perBlockEffectiveInfoBits_isingMetropolis_le`, `isingLatticeBlockMeasure`, `isingTargetMixtureMeasure`, `perBlockEffectiveInfoBits_isingTargetMixtureMeasure_mem_Icc`, `isingPooledBlockJointLaw`, `mutualInfoBits_isingPooledBlockJointLaw_mem_Icc`, `appendixB1_ising_system_witness` | Source specifies a periodic $L \times L$ 2D Ising lattice with Hamiltonian $H = -J \sum_{\langle i, j \rangle} \sigma_i \sigma_j$, $T_c \approx 2.269$, MaxEnt block spin distribution $p(\sigma = \pm 1) = (1 \pm m)/2$ for $m \in \{-0.8, 0, +0.8\} \subset [-1, 1]$, single-spin-flip Metropolis dynamics ($L^2$ steps per sweep), and threshold discretization at $\pm\theta$ ($\theta = 0.33$); Lean uses `ZMod L × ZMod L` (`[NeZero L]`), `LatticeBlock 2 b` (`0 < b`), `m ∈ Icc (-1) 1`, and `0 ≤ θ` on canonical `PaperLib` Ising and Gibbs carriers | Source uses spin probability normalization, mean $m$, single-spin variance $1 - m^2$, block variance $(1 - m^2)/b^2$, MaxEnt optimality, Hamiltonian $\mathbb{Z}_2$ symmetry, Metropolis reversibility/invariance/detailed balance, Onsager $T_c \approx 2.269$, symmetric 3-bin torus readout, and per-block / pooled $3\times 3$ effective information bounds $\in [0, \log_2 3]$; Lean proves all properties on canonical `isingBlockMeasure`, `isingHamiltonian`, `isingGibbsMeasure`, `Kernel.metropolis`, `isingTargetMixtureMeasure`, `isingPooledBlockJointLaw`, and `torusBlockEquiv` | Canonical `ProbabilityTheory.isingSpin`, `ProbabilityTheory.isingHamiltonian`, `ProbabilityTheory.isingBoltzmannWeight`, `ProbabilityTheory.isingGibbsMeasure`, `ProbabilityTheory.flipConfig`, `ProbabilityTheory.bernoulliHomMeasure`, `ProbabilityTheory.Kernel.metropolis`, `InformationTheory.boltzmannPMF`, `InformationTheory.mutualInfo`, `ZMod L × ZMod L`, `LatticeBlock 2 b` | Non-vacuous (`appendixB1_ising_system_witness` at $L = 64, b = 16, T = 2.2, \theta = 0.33, J = 1$ with targets $\{-0.8, 0, +0.8\}$) | `FAITHFUL` |
| Section 4.2 & Appendix B.2 (`main.tex:198-230, 350-357`) | `abmNeighborPMF`, `abmPartitionFn`, `abmPartitionFn_pos`, `abmNeighborProb`, `abmNeighborProb_pos`, `sum_abmNeighborProb_eq_one`, `abmNeighborProb_const`, `abmNeighborProb_lt_iff`, `vonNeumannNeighbor`, `vonNeumannNeighbor_injective`, `abmAgentKernel`, `abmAgentKernel_const_block`, `pheromoneUpdate`, `pheromoneUpdate_nonneg`, `abmGaussianWeight`, `abmGaussianWeight_symm`, `abmGaussianKernelWeight`, `abmDiffuseStep`, `abmDiffuseStep_nonneg`, `sum_abmDiffuseStep`, `abmDiffuseStep_const`, `ABMState`, `abmAgentCount`, `sum_abmAgentCount_eq`, `abmMultiAgentPMF`, `abmStepKernel`, `instIsMarkovKernel_abmStepKernel`, `abmStepKernel_ae_mass_eq`, `abmStepKernel_ae_nonneg`, `abmTertileDiscretize`, `abmTertileDiscretizeFin3`, `abmTertileDiscretize_eq_fin3ToSign`, `monotone_abmTertileDiscretize`, `abmBlockCoarseGrain`, `abmBlockCoarseGrain_const_block`, `abmBlockConstPheromone`, `abmInterventionMeasure`, `abmTargetMixtureMeasure`, `abmBlockCoarseGrainFin3`, `abmStateCoarseGrain`, `abmStateCoarseGrain_eq_comp_fin3`, `effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3`, `effectiveInfoBits_abmStepKernel_le`, `perBlockEffectiveInfoBits_abmStepKernel_le`, `appendixB2_abm_system_witness` | Source specifies a coupled $N$-agent chemotactic-pheromone system ($L = 64$, $N = 400$) with 4-neighbor movement probability $p_i = \exp(\kappa P_i)/\sum_{j=1}^4 \exp(\kappa P_j)$, pheromone deposition-evaporation-diffusion update, uniform agent-position and block-constant pheromone interventions, and global tertile block readout; Lean uses `ABMState L N_agents` on `ZMod L × ZMod L` (`[NeZero L]`, `3 ≤ L` for distinct neighbors), `(κ γ δ σ : ℝ)`, and `μ : Measure ℝ` | Source uses Boltzmann neighbor normalization, uniform $1/4$ transitions on constant-pheromone blocks, chemotactic preference when $\kappa > 0$, nonnegativity and mass balance of deposition-evaporation-diffusion, coupled $N$-agent Markov kernel `abmStepKernel`, and monotone tertile block discretization + EI bounds $\le \log_2 3$; Lean proves all properties on canonical `InformationTheory.boltzmannPMF`, `PMF.pi`, `ProbabilityTheory.Kernel.ofPMF`, `MeasureTheory.Measure.quantile`, and `effectiveInfoBits`/`perBlockEffectiveInfoBits` | Canonical `InformationTheory.boltzmannPMF`, `PMF.pi`, `PMF.uniformFintype`, `ProbabilityTheory.Kernel.ofPMF`, `MeasureTheory.Measure.quantile`, `ZMod L × ZMod L`, `Fin 4`, `Fin 3` | Non-vacuous (`appendixB2_abm_system_witness` at $L = 64, b = 8, K = 8, N = 400$); partition functions proved strictly positive before division | `FAITHFUL` |
| Appendix C (`main.tex:359-370`) | `optimalMesoscale_gt_range`, `optimalMesoscale_strictMono_range`, `ising2DCriticalTemp_unit_bounds`, `ising2DCriticalTemp_appendixC_bounds` | Source notes that the peak persists at $T = 2.0 < T_c$ and $T = 2.5 > T_c$ and shifts to a smaller block size when correlation length is smaller; Lean takes `hd : 0 < d` and `hα : d / 4 < α` (plus `hα₂ : α < d / 2` for $\ell^* > r$) | Source concludes $\ell^*$ lies above $r$ and increases with correlation length / interaction range $r$, with $2.0 < 2.2 < T_c < 2.5$; Lean proves `r < optimalMesoscale r d α`, `StrictMono fun r : ℝ ↦ optimalMesoscale r d α`, `2.269 < ising2DCriticalTemp 1 ∧ ising2DCriticalTemp 1 < 2.270`, and `(2.0 : ℝ) < 2.2 ∧ 2.2 < ising2DCriticalTemp 1 ∧ ising2DCriticalTemp 1 < 2.5` | Canonical `StrictMono`, `Real.sqrt`, `Real.log` | Non-vacuous for all $d > 0$ and $\alpha > d / 4$ | `FAITHFUL` |
