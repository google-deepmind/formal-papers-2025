# The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy (`arXiv:2512.01006v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Wilten Nicola's preprint on threshold power-law recurrent neural
network (RNN) reservoirs (`arXiv:2512.01006v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s. All definitions, Lemma 1, Theorem 1,
qualitative dynamical invariances, bifurcation contrasts, supervisor systems, and Recursive Least
Squares identities are proved in full; in addition, for the refractory-period weak-coupling limit
(`openwork.tex:135-143`, `openwork.tex:174`), where the prose omits the sublinear exponent
restriction $0 < k < 1$, we formalize both the supralinear ($k > 1$) counterexamples
(`Papers.arxiv_2512_01006.supralinear_refractory_weak_coupling_counterexample`,
`Papers.arxiv_2512_01006.not_forall_tendsto_rescaledRefractory_zero`) and the sharp repairs in
the sublinear ($0 < k < 1$ as $g_\tau \to 0^+$) and strong-coupling supralinear ($k > 1$ as
$g_\tau \to +\infty$) regimes (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy*
- **Author**: Wilten Nicola (Hotchkiss Brain Institute; Department of Physics and Astronomy and Department of Cell Biology and Anatomy, University of Calgary)
- **Copyright**: Copyright © 2025 Wilten Nicola (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.01006 (`arXiv:2512.01006v1`, `arXiv math.DS`, submitted 2025-11-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2512_01006.lean` and `Papers/arxiv_2512_01006/*.lean`, together with this `README.md` (`## Formalization Notes`) and `formalization.yaml`, are an AI-generated mathematical formalization adapted from `arXiv:2512.01006v1`, translating and mechanically verifying the paper's definitions, theorems, and proofs in Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Formalization Notes

1. **Sublinear vs. supralinear exponent regime in the refractory-period weak-coupling limit (`openwork.tex:135–143`, `openwork.tex:174`, Figure 2 caption `openwork.tex:231–232`, `arXiv:2512.01006v1`)**:
   - **Source passage**: For $f(z) = \max(z, 0)^k$ ($k > 0$, Eq. (2)) and
     $f_\tau(z) = f(z) / (\tau f(z) + 1)$ ($\tau > 0$, Eq. (10)), the prose states
     without restricting $k$ to $(0, 1)$ that as $g_\tau \to 0$, solutions of
     $\dot{\bm{z}} = -\bm{z} + g_\tau \bm{\omega} f_\tau(\bm{z})$ converge after rescaling
     ($\bm{y} = g_\tau^{1/(k-1)} \bm{z}$) to solutions of the unrefractory system
     $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f(\bm{y})$. (Note also that the saturation limit
     $f_\tau(z) \to 1 / \tau$ as $z \to +\infty$ on `openwork.tex:135` requires $\tau > 0$.)
   - **Mathematical analysis**: Under $\bm{y}(t) = g_\tau^{1/(k-1)} \bm{z}(t)$ ($g_\tau > 0$,
     $k \ne 1$), positive homogeneity of $f$ yields
     $$\frac{dy_i}{dt} = -y_i + \sum_{j=1}^N \omega_{ij}
       \frac{f(y_j)}{\tau g_\tau^{-k/(k-1)} f(y_j) + 1}.$$
     - When $0 < k < 1$ (the sublinear regime simulated numerically with $k = 1/2$ in Figure 2),
       $-k / (k - 1) = k / (1 - k) > 0$, so $g_\tau^{-k/(k-1)} \to 0$ as $g_\tau \to 0^+$ and the
       rescaled system converges to $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f(\bm{y})$.
     - When $k > 1$ (supralinear networks, also included in Eq. (2)),
       $-k / (k - 1) < 0$, so as $g_\tau \to 0^+$ the factor $g_\tau^{-k/(k-1)} \to +\infty$, the
       rescaled interaction term vanishes, and every rescaled trajectory with
       $\bm{y}_{g_\tau}(0) = \bm{y}_0$ converges uniformly on $[0, T]$ to passive decay
       $e^{-t} \bm{y}_0$
       (`Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_supralinear_passive_decay`).
   - **Formal counterexamples in Lean**:
     `Papers.arxiv_2512_01006.supralinear_refractory_weak_coupling_counterexample` and
     `Papers.arxiv_2512_01006.not_forall_tendsto_rescaledRefractory_zero` instantiate a
     two-neuron ($N = 2$) network with zero-mean, unit-variance recurrent weights
     $$\bm{\omega} = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix},$$
     supralinear exponent $k = 2$, and refractory period $\tau = 1$. The nonzero state
     $\bm{y}^* = (1, -1)^T$ is a constant equilibrium solution of
     $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_2(\bm{y})$, whereas for every $g > 0$ the unique global
     refractory trajectory $\bm{z}_g$ with $g \bm{z}_g(0) = \bm{y}^*$ satisfies
     $g \bm{z}_g(t) \to e^{-t} \bm{y}^* \ne \bm{y}^*$ as $g \to 0^+$ for all $t > 0$ (and for
     $0 < g < 2$, $\bm{0}$ is the unique equilibrium of the refractory network).
   - **Repaired statements in Lean**:
     - Sublinear weak-coupling limit ($0 < k < 1$, $\tau \ge 0$, $g_\tau \to 0^+$) in
       `Papers/arxiv_2512_01006/RefractoryLimits.lean`:
       `Papers.arxiv_2512_01006.tendstoUniformlyOn_rescaledRefractoryVecField_zero`,
       `Papers.arxiv_2512_01006.isReservoirEquilibrium_of_tendsto_refractory_zero`,
       `Papers.arxiv_2512_01006.isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero`,
       `Papers.arxiv_2512_01006.exists_subseq_tendstoUniformlyOn_refractory_zero`, and
       `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_of_pos_orthant`.
     - Supralinear strong-coupling limit ($k > 1$, $\tau \ge 0$, $g_\tau \to +\infty$) in
       `Papers/arxiv_2512_01006/SupralinearRefractory.lean`:
       `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_atTop_supralinear`.
2. **FORCE RLS matrix dimensions and typographical alignment (`openwork.tex:197`, `openwork.tex:199`, `openwork.tex:201–202`, `arXiv:2512.01006v1`)**:
   - In *Materials and Methods* (*FORCE Training*), the rank-$m$ low-rank perturbation is written as
     $g\bm{\omega} + \bm{\eta}\bm{\phi}^T$ in Eqs. (6) (`openwork.tex:94`) and
     (13) (`openwork.tex:148`, vs. $\bm{\eta}\bm{\phi}$ in Eq. (18) on line 197; the
     rescaling formulas for $\hat{\bm{\phi}}, \hat{\bm{\eta}}$ are Eq. (15) on
     line 156), the encoder $\bm{\eta}$ has dimension $N \times m$ (`openwork.tex:86`, vs.
     $N \times k$ on line 199), and the RLS covariance and decoder updates
     (`openwork.tex:201–202`) are formalized in their standard dimensionally conformable
     outer-product form
     $\bm{P} - (1 + \bm{r}^T \bm{P} \bm{r})^{-1} (\bm{P}\bm{r})(\bm{P}^T\bm{r})^T$ and
     $\bm{\phi} - (1 + \bm{r}^T \bm{P} \bm{r})^{-1} (\bm{P}\bm{r})\bm{e}^T$
     (`Papers.arxiv_2512_01006.rlsCovUpdate`, `Papers.arxiv_2512_01006.rlsDecoderUpdate`),
     preserving symmetry, positive semidefiniteness, and the Sherman–Morrison inverse identity
     (`Papers.arxiv_2512_01006.sherman_morrison_rlsCovUpdate`).

## Scope & Verification Summary

- **Analytical results covered**:
  1. Threshold power-law transfer functions $f_k(z) = \max(z, 0)^k$ ($k > 0$), positive homogeneity $f_k(c z) = c^k f_k(z)$, continuity, $C^1$ regularity ($k > 1$), local Lipschitz bounds, untrained and rank-$m$ trained reservoir ODEs, mean-squared test loss on $[0, T]$, unconditional `[0, T]` Cauchy–Peano trajectory existence for $0 < k \le 1$, and `[0, T]` uniqueness for $k \ge 1$.
  2. **Lemma 1** (`openwork.tex:111–128`): exact ODE conjugacy $\bm{y}(t) = g^{1/(k-1)} \bm{z}(t)$ mapping $\dot{\bm{z}} = -\bm{z} + g \bm{\omega} f_k(\bm{z})$ ($g > 0$, $k \ne 1$) onto $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_k(\bm{y})$, invariance of equilibria, periodic orbits, forward Lyapunov stability, origin instability, basin-of-attraction geometry, and exponential trajectory-separation rates, together with sharp equilibrium and Lyapunov-stability bifurcation contrasts at $k = 1$ (ReLU) and for sigmoidal $\tanh$ networks.
  3. **Theorem 1** (`openwork.tex:104–110`, `openwork.tex:146–159`): for any $k \ne 1$ and any positive coupling strengths $g^*, \bar{g} > 0$, explicit encoder/decoder/state rescaling $\hat{\bm{\phi}} = (\bar{g}/g^*)^{k/(k-1)} \bm{\phi}$, $\hat{\bm{\eta}} = (g^*/\bar{g})^{1/(k-1)} \bm{\eta}$, and $\bm{y} = (g^*/\bar{g})^{1/(k-1)} \bm{z}$ yields an equivalent trained reservoir trajectory with identical pointwise decoded output $\hat{\bm{x}}(t)$ and identical test loss $L^*$, preserving both global (`IsMinOn`) and local (`IsLocalMinOn`) optima and the infimal achievable test loss.
  4. **Refractory-period scaling limits** (`openwork.tex:131–143`, `openwork.tex:174`): saturation and small-input asymptotics of $f_\tau(z) = f(z) / (\tau f(z) + 1)$, global well-posedness for $k \ge 1, \tau > 0$ and `[0, T]` existence for $0 < k \le 1$, uniform vector-field, equilibrium, subsequential Arzelà–Ascoli, and positive-orthant Grönwall trajectory convergence as $g_\tau \to 0^+$ in the sublinear regime $0 < k < 1$, plus full counterexample and strong-coupling characterization in the supralinear regime $k > 1$ (see `## Formalization Notes`).
  5. **Supervisors, FORCE RLS updates, and multi-neuron benchmarks** (`openwork.tex:161–217`): multi-frequency oscillatory supervisors (including exact $120$-periodicity for $(1/6, 1/8, 1/10)$), coordinatewise $z$-score supervisor normalization (including sample mean-zero and unit-variance identities on $[0, T]$), local existence and uniqueness for the 3D Rössler chaotic ODE, Sherman–Morrison covariance/decoder updates in Recursive Least Squares (including covariance-scaling equivariance vs. unscaled mismatch from Discussion line 178), and concrete `N = 2` benchmarks at $k = 1/2$, $g^* = 1.1/\sqrt{N}$, and $\bar{g} = 1.9/\sqrt{N}$.
- **Empirical / contextual material outside formal theorem scope**: Numerical forward-Euler MATLAB simulation plots (Figures 1–5) and heuristic $N \to \infty$ dynamic mean-field summaries cited in the Introduction/Discussion from prior literature are empirical or contextual background rather than formal theorems of `arXiv:2512.01006v1`.

## Section-to-Module Mapping

| Source passage (`openwork.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Results: Eqs. (1)–(7) (lines 71–100) | `Papers/arxiv_2512_01006/Defs.lean` | `Papers.arxiv_2512_01006.thresholdPowerLaw`, `Papers.arxiv_2512_01006.reservoirVecField`, `Papers.arxiv_2512_01006.IsReservoirSolOn`, `Papers.arxiv_2512_01006.trainedReservoirVecField`, `Papers.arxiv_2512_01006.IsTrainedReservoirSolOn`, `Papers.arxiv_2512_01006.testLoss`, `Papers.arxiv_2512_01006.exists_isTrainedReservoirSolOn_Icc` |
| Results: Lemma 1, Eqs. (8)–(9) (lines 111–130); Discussion (lines 174–177); Fig. 1D | `Papers/arxiv_2512_01006/Scaling.lean` | `Papers.arxiv_2512_01006.lemma1_isReservoirSolOn_iff`, `Papers.arxiv_2512_01006.lemma1_isReservoirSol_iff`, `Papers.arxiv_2512_01006.reservoirSolOnEquiv`, `Papers.arxiv_2512_01006.isLyapunovStableReservoirEq_rescaled_iff`, `Papers.arxiv_2512_01006.not_isLyapunovStableReservoirEq_zero_iff`, `Papers.arxiv_2512_01006.reservoirBasinOfAttraction_rescaled` |
| Results: `k = 1` (ReLU) and sigmoidal `tanh` contrasts (lines 45, 76, 102, 129, 174) | `Papers/arxiv_2512_01006/BifurcationContrasts.lean` | `Papers.arxiv_2512_01006.exists_relu_stability_bifurcation`, `Papers.arxiv_2512_01006.tanhReservoirVecField`, `Papers.arxiv_2512_01006.exists_tanh_equilibrium_bifurcation`, `Papers.arxiv_2512_01006.exists_tanh_stability_bifurcation` |
| Results: Theorem 1 (lines 104–110) and Proof via Eq. (15) (lines 146–159) | `Papers/arxiv_2512_01006/TrainedReservoir.lean` | `Papers.arxiv_2512_01006.rescaledDecoder`, `Papers.arxiv_2512_01006.rescaledEncoder`, `Papers.arxiv_2512_01006.rescaledTrajectory`, `Papers.arxiv_2512_01006.theorem1_exists_rescaled_pair`, `Papers.arxiv_2512_01006.theorem1_exists_rescaled_encoder_decoder`, `Papers.arxiv_2512_01006.theorem1_exists_rescaled_of_continuousOn`, `Papers.arxiv_2512_01006.isMinOn_configTestLoss_iff`, `Papers.arxiv_2512_01006.isLocalMinOn_configTestLoss_iff`, `Papers.arxiv_2512_01006.optimalTestLoss_eq` |
| Results: Refractory-period transfer Eq. (10) & ODE Eq. (11) (lines 131–143); Fig. 2A | `Papers/arxiv_2512_01006/RefractoryPeriod.lean` | `Papers.arxiv_2512_01006.refractoryTransfer`, `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_atTop`, `Papers.arxiv_2512_01006.rescaledRefractoryVecField`, `Papers.arxiv_2512_01006.isRefractoryReservoirSolOn_iff_rescaled`, `Papers.arxiv_2512_01006.existsUnique_isRefractoryReservoirSol`, `Papers.arxiv_2512_01006.exists_isRefractoryReservoirSolOn_Icc` |
| Results: Sublinear refractory weak-coupling limit `0 < k < 1` (lines 139–143, 174); Fig. 2B–D | `Papers/arxiv_2512_01006/RefractoryLimits.lean` | `Papers.arxiv_2512_01006.tendstoUniformlyOn_rescaledRefractoryVecField_zero`, `Papers.arxiv_2512_01006.isReservoirEquilibrium_of_tendsto_refractory_zero`, `Papers.arxiv_2512_01006.isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero`, `Papers.arxiv_2512_01006.exists_subseq_tendstoUniformlyOn_refractory_zero`, `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_of_pos_orthant` |
| Results: Supralinear refractory regime `k > 1` (lines 135–143, 174) | `Papers/arxiv_2512_01006/SupralinearRefractory.lean` | `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_supralinear_passive_decay`, `Papers.arxiv_2512_01006.supralinear_refractory_weak_coupling_counterexample`, `Papers.arxiv_2512_01006.not_forall_tendsto_rescaledRefractory_zero`, `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_atTop_supralinear` |
| Results (lines 161–169); Discussion (line 178); Materials and Methods (lines 188–217) | `Papers/arxiv_2512_01006/Supervisors.lean` | `Papers.arxiv_2512_01006.oscillatorSupervisor`, `Papers.arxiv_2512_01006.periodic_oscillatorSupervisor_paperOscillatorFreqs`, `Papers.arxiv_2512_01006.zScoreSupervisor`, `Papers.arxiv_2512_01006.rosslerVecField`, `Papers.arxiv_2512_01006.exists_pos_isRosslerSolOn_Icc`, `Papers.arxiv_2512_01006.sherman_morrison_rlsCovUpdate`, `Papers.arxiv_2512_01006.rlsDecoderUpdate_smul_inv_sq`, `Papers.arxiv_2512_01006.rlsDecoderUpdate_unscaled_ne_of_posSemidef` |
| Concrete intended-domain benchmarks (Figures 2, 3, 5; lines 135–169, 206–216) | `Papers/arxiv_2512_01006/Benchmarks.lean` | `Papers.arxiv_2512_01006.paperCouplingStar`, `Papers.arxiv_2512_01006.paperCouplingBar`, `Papers.arxiv_2512_01006.benchmarkWeights`, `Papers.arxiv_2512_01006.benchmark_oscillator_rescaling`, `Papers.arxiv_2512_01006.benchmark_oscillator_fin2_rls`, `Papers.arxiv_2512_01006.benchmark_rossler_rescaling`, `Papers.arxiv_2512_01006.benchmark_sublinear_refractory_weak_coupling` |
