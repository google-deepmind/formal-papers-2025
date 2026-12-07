# Safe-EF: Error Feedback for Nonsmooth Constrained Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2505.06053v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Safe-EF: Error Feedback for Nonsmooth Constrained Optimization*
- **Author(s)**: Rustem Islamov, Yarden As, Ilyas Fatkhullin
- **Copyright**: Copyright © 2025 Rustem Islamov, Yarden As, Ilyas Fatkhullin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06053 (`arXiv:2505.06053v1`); International Conference on Machine Learning 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, non-vacuity witnesses, and source-discrepancy counterexamples live inside `namespace Papers.arxiv_2505_06053` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems or conditional conjecture hypotheses.

- **Formalized scope**: Every mathematical definition, example, lemma, theorem, and corollary across Sections 1–5 and Appendices B–F of `arXiv:2505.06053v1`, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Optimization.hilbertSubdiff`, `Optimization.metricProj`, `ConvexOn`, `MeasureTheory.Measure`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`, `ProbabilityTheory.iIndepFun`).
- **Non-theorem experimental sections**: Section 6 (*Experiments*) and Appendices G–I (*Primal-dual Methods*, *Additional Experiments*, and *Additional Details on the Experimental Setup*) present empirical plots, benchmark evaluations, and an unanalyzed heuristic primal-dual pseudocode (`Algorithm 2`, whose convergence analysis the paper explicitly notes remains open) with no mathematical theorems or proofs, and are outside formalization scope.
- **Statement discrepancies**: Where compiled claims or intermediate steps in `arXiv:2505.06053v1` require mathematical adjustments, [Formalization Notes](#formalization-notes) documents each item alongside compiling counterexamples in [`ErrataProjEF21.lean`](Papers/arxiv_2505_06053/ErrataProjEF21.lean), [`ErrataSafeEFAndLowerBound.lean`](Papers/arxiv_2505_06053/ErrataSafeEFAndLowerBound.lean), and [`ErrataStochastic.lean`](Papers/arxiv_2505_06053/ErrataStochastic.lean) and the corresponding repaired statements.

## Module Overview

- [`Papers/arxiv_2505_06053.lean`](Papers/arxiv_2505_06053/): Umbrella module re-exporting all 24 leaf modules.
- [`Defs.lean`](Papers/arxiv_2505_06053/Defs.lean): Distributed average objectives (`distAverage`), functional constraint feasible sets (`feasibleSet`), convex and $M$-bounded subgradient oracles (`IsConvexSubgradOracle`, `HasBoundedSubgradOracle`, `InProblemClassRM`), deterministic and randomized $\delta$-contractive compressors (`IsContractiveCompressor`, `IsRandContractiveCompressor`, bridged to `Optimization.IsDetContractiveCompressor` / `Optimization.IsContractiveCompressor`), coordinate-mask and greedy Top-$K$ sparsifiers (`coordMaskCompressor`, `topKCompressor`, `isContractiveCompressor_topKCompressor` via `Optimization.topKRankFin`), and core state/protocol structures (`EF21State`, `SafeEFState`, `CompressedProtocolTrace`, `IsLiteralZeroRespecting`, `IsBroadcastZeroRespecting`, `CausalSharedRandKProtocol`).
- [`AlgorithmDefs.lean`](Papers/arxiv_2505_06053/AlgorithmDefs.lean): Deterministic algorithm recursions of `CGD` (`cgdStep`, `cgdIter`), `EF21` (`ef21AvgEst`, `ef21Step`, `ef21Iter`), and bidirectional `Safe-EF` (`safeEFInit`, `safeEFDir`, `safeEFDirAvg`, `safeEFServerError`, `safeEFFeasibleSteps`, `safeEFInfeasibleSteps`, `safeEFStep`, `safeEFIter`, `safeEFWorkerErrorAvg`, `safeEFVirtualIter`, `safeEFAvgIter`) with Jensen and feasibility helper lemmas.
- [`Counterexamples.lean`](Papers/arxiv_2505_06053/Counterexamples.lean): Examples 1.1 and 1.2 and Appendix B — exact trajectories on $f_i(x) = \|x\|_1$ in $\mathbb{R}^2$ under `topKCompressor 1` establishing non-convergence of `CGD` (`exists_cgd_topK_one_nonconvergence`), linear divergence of `EF21` (`exists_ef21_topK_one_divergence`) for every constant stepsize $\gamma > 0$, and the Euclidean $\sqrt{2}$-Lipschitz vs. $\ell_1$ $1$-Lipschitz verification (`l1Fin2_sqrt_two_lipschitz`, `erratum_example1_l1Fin2_not_one_lipschitz_euclidean`).
- [`ProjectedEF21.lean`](Papers/arxiv_2505_06053/ProjectedEF21.lean): Appendix C — Euclidean projections (`IsEuclideanProjOn`, bridged to `Optimization.metricProj`), constrained $L_i$-smooth objectives (`IsLSmoothOn`, `IsLSmoothConvexOn`), quadratic-mean smoothness constant (`projEF21QuadMeanL`), `projEF21Step` / `projEF21Iter`, one-step descent under individual smoothness and average convexity, and worker-averaged distortion contraction.
- [`ProjectedEF21Rates.lean`](Papers/arxiv_2505_06053/ProjectedEF21Rates.lean): Appendix C Theorem C.1 (`\label{thm:Proj_EF21}`, deterministic setting) — Lyapunov potential (`projEF21Lyapunov`), one-step and unrolled Lyapunov recursions, and unconditional smooth average-convex convergence rates (`projEF21_smooth_convex_convergence`, `projEF21_smooth_convex_convergence_min`).
- [`ProjectedEF21Rand.lean`](Papers/arxiv_2505_06053/ProjectedEF21Rand.lean): Appendix C randomized `Projected-EF21` dynamics (`projEF21RandIter`), measurability, $L^2$ integrability, and adapted one-step expected descent and conditional distortion contraction.
- [`ProjectedEF21RandRates.lean`](Papers/arxiv_2505_06053/ProjectedEF21RandRates.lean): Appendix C Theorem C.1 and Remark C.2 (adapted randomized setting) — expected Lyapunov recursion (`projEF21Rand_lyapunov_step_le`, `projEF21Rand_lyapunov_iter_le`), unconditional expectation convergence rates (`projEF21Rand_smooth_convex_convergence`, `projEF21Rand_smooth_convex_convergence_min`, `projEF21Rand_smooth_convex_convergence_of_iIndepFun`), and nonconvex-worker Bernoulli non-vacuity witness via `Optimization.fairCoinMeasure` and `Optimization.bernoulliSparsifier` (`exists_projEF21Rand_bernoulli_convergence`).
- [`SafeEFErrorBounds.lean`](Papers/arxiv_2505_06053/SafeEFErrorBounds.lean): Appendix D Lemma D.1, Lemma F.2, and server compression error bounds — virtual-iterate inner-product expansion, split subgradient regret (`safeEF_lemma2_bi`), worker error memory bounds (`norm_safeEFIter_workerError_sq_le`), and downlink server error bounds (`norm_safeEFServerError_sq_le`).
- [`SafeEF.lean`](Papers/arxiv_2505_06053/SafeEF.lean): Section 4.3 Theorem 4.2 and Appendix D (Lemma D.2, Theorem D.3, Corollary D.4) — feasible-step nonemptiness dichotomy (`safeEF_lemma2_bidirectional_dichotomy`), general and explicit $\mathcal{O}(MR / \sqrt{\delta_s \delta T})$ convergence bounds (`safeEF_bidirectional_upper_bound`, `safeEF_stepsize_choice`, `safeEF_bidirectional_convergence`), and an intended-domain witness (`exists_safeEF_bidirectional_convergence`).
- [`CoordinateProgress.lean`](Papers/arxiv_2505_06053/CoordinateProgress.lean): Section 2 and Appendix E.1 — coordinate support progression (`coordSupportProg`, `coordSupportProgSet`) and uniform Rand-$K$ distribution wrapped around `Optimization.randKMeasure` (`randKMeasure`, `isRandContractiveCompressor_randK`).
- [`ZeroRespecting.lean`](Papers/arxiv_2505_06053/ZeroRespecting.lean): Appendix E.1 — coordinate-discovery bound (`traceProgBound`), broadcast progression, and proof that unidirectional `Safe-EF` (`safeEFRoundIter`, `safeEFTrace`) satisfies broadcast zero-respectingness (`safeEFTrace_isBroadcastZeroRespecting`).
- [`HuberConstruction.lean`](Papers/arxiv_2505_06053/HuberConstruction.lean): Appendix E.2 — lower-bound parameter schedule (`HardInstanceParams`) and smooth radial Huber-regularized max-coordinate construction (`huberMaxFun`, `huberMaxSubgrad`, `huberInstanceFun`, `huberInstanceSubgrad`, `huberInstanceConstr`) belonging to `InProblemClassRM`.
- [`LowerBound.lean`](Papers/arxiv_2505_06053/LowerBound.lean): Section 3.1 Theorem 3.1 and Appendix E.2–E.3 (Theorem E.2, Lemma E.3) — shared Rand-$K$ protocol coordinate bound, suboptimality gap (`lemma1_lower_bound_uni`), minimax $\Omega(MR / \sqrt{\delta T})$ lower bounds in the unconstrained and constrained settings (`lower_bound_deterministic`, `lower_bound_unidirectional`), and specialization to unidirectional `Safe-EF` (`safeEF_unidirectional_lower_bound`).
- [`SubGaussianMartingale.lean`](Papers/arxiv_2505_06053/SubGaussianMartingale.lean): Conditional product integrability, conditional inner-product orthogonality, Liu–Zhou–Orabona (2023) Lemma 2.2 with tight constant $3/2$ (`condExp_exp_inner_add_sq_le_three_halves`, `condExp_exp_inner_add_sq_le`), and scalar sub-Gaussian conditional MGF bridges.
- [`StochasticConcentration.lean`](Papers/arxiv_2505_06053/StochasticConcentration.lean): Appendix F Lemma F.1 — Pinelis hyperbolic-cosine inequality, $L^2$ martingale orthogonality, and Hilbert-space / scalar exponential concentration inequalities (`concentration_lemma`, `concentration_lemma_real`).
- [`StochasticSafeEFDynamics.lean`](Papers/arxiv_2505_06053/StochasticSafeEFDynamics.lean): Section 5 and Appendix F Lemma F.2 — stochastic `Safe-EF` recursion (`stochSafeEFIter`), virtual iterates (`stochSafeEFVirtualIter`), deterministic worker-error and drift bounds, and two-stage filtration measurability (`clampFiltration`, `stronglyMeasurable_stochSafeEFIter`).
- [`StochasticSafeEF.lean`](Papers/arxiv_2505_06053/StochasticSafeEF.lean): Appendix F repaired Theorem F.3 — potential terms (`stochSafeEFAtilde`, `stochSafeEFVOf` / `stochSafeEFV`, `stochSafeEFZOf` / `stochSafeEFZ`, `stochSafeEFSumOf` / `stochSafeEFSum`), noise expansion (`stochSafeEFAtilde_le_noise`), and backward conditional MGF supermartingale bounds (`stochSafeEF_theorem_stoch_of`, `stochSafeEF_theorem_stoch`).
- [`StochasticSafeEFWeights.lean`](Papers/arxiv_2505_06053/StochasticSafeEFWeights.lean): Section 5 expectation-oracle bridges (`hasBoundedSubgradOracle_integral`, `isConvexSubgradOracle_integral`) and Appendix F Corollary F.4 — backward weights (`stochSafeEFWeight`), weighted ergodic iterate (`stochSafeEFWeightedAvgIter`), parameterized and $k = 48$ high-probability weighted telescoping bounds (`stochSafeEF_cor_g5_of`, `stochSafeEF_cor_g5`), and unweighted specialization (`stochSafeEF_cor_g5_unweighted_of_nonneg`).
- [`StochasticSafeEFConcentration.lean`](Papers/arxiv_2505_06053/StochasticSafeEFConcentration.lean): Appendix F Stage-1 uniform constraint concentration (`stochSafeEF_gHat_step_concentration`, `stochSafeEF_gHat_uniform_concentration`), parameterized threshold dichotomy (`stochSafeEF_dichotomy_and_rate_of_bounds`), and explicit regret/sharpness algebraic bounds (`stochSafeEF_explicit_regret_le_tight`, `stochSafeEF_explicit_sharp_le_tight`).
- [`StochasticSafeEFRates.lean`](Papers/arxiv_2505_06053/StochasticSafeEFRates.lean): Section 5 Theorem 5.1, Remark 5.3, and Appendix F Lemma F.5, Theorem F.6, and final Corollary — feasible-step nonemptiness and constraint guarantees (`stochSafeEF_lem_g6`), general and explicit high-probability stochastic and semi-stochastic rates (`stochSafeEF_appx_theorem`, `stochSafeEF_explicit_corollary`, `stochSafeEF_stochastic_convergence`, `stochSafeEF_semi_stochastic_convergence`) establishing the unconditional $(48\log(1/\beta) + 128)$ bound for all $n \ge 1$.
- [`StochasticSafeEFWitness.lean`](Papers/arxiv_2505_06053/StochasticSafeEFWitness.lean): Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using `Optimization.fairCoinMeasure` and `Defs.measurable_topKCompressor` (`exists_stochSafeEF_stochastic_and_semi_stochastic_convergence`).
- [`ErrataProjEF21.lean`](Papers/arxiv_2505_06053/ErrataProjEF21.lean): Common counterexample helpers (`absSubgradReal`) and Appendix C Theorem C.1 counterexamples (`erratum_projEF21_1d_omitted_exp`, `erratum_projEF21_2d_avg_init`, `erratum_projEF21_omitted_exp_and_avg_init`, `erratum_projEF21_small_lambda0`).
- [`ErrataSafeEFAndLowerBound.lean`](Papers/arxiv_2505_06053/ErrataSafeEFAndLowerBound.lean): Appendix D Corollary D.4 (`erratum_cor_stepsize_choice_omits_delta_s`), randomized `Safe-EF` (`erratum_rand_safeEF_empty_feasible_steps` via `Optimization.bernoulliSparsifier` and `Optimization.fairCoinMeasure`), Section 3.1, and Appendix E lower-bound errata counterexamples.
- [`ErrataStochastic.lean`](Papers/arxiv_2505_06053/ErrataStochastic.lean): Appendix F Theorem F.3 (`erratum_theorem_stoch_t1_counterexample`), Corollary F.4 (`erratum_cor_g5_indexing_and_telescoping`, `erratum_cor_g5_weight_drop_sign`), and Lemma F.5 (`erratum_cor_g5_and_lem_g6_without_batch_bound`) counterexamples via `Optimization.fairCoinMeasure`.

## Formalization Notes

This document records mathematical discrepancies encountered while formalizing the compiled TeX source of Rustem Islamov, Yarden As, and Ilyas Fatkhullin, *"Safe-EF: Error Feedback for Nonsmooth Constrained Optimization"*, `arXiv:2505.06053v1` (`main.tex`). Every item below applies under the paper's standing assumptions, is accompanied by a compiling counterexample on genuine mathematical carriers in [`ErrataProjEF21.lean`](Papers/arxiv_2505_06053/ErrataProjEF21.lean), [`ErrataSafeEFAndLowerBound.lean`](Papers/arxiv_2505_06053/ErrataSafeEFAndLowerBound.lean), or [`ErrataStochastic.lean`](Papers/arxiv_2505_06053/ErrataStochastic.lean), and has a corresponding sharp repaired statement proved in the formalization.

---

### 1. Appendix C, Theorem C.1 (`\label{thm:Proj_EF21}`, `main.tex:683–689, 728–756`)

- **Compiled statement**: For $L_i$-smooth convex objectives on a closed convex set $\mathcal{X}$ with diameter bound $R_{\mathcal{X}}$ and stepsize $\gamma \le \frac{\delta}{2\sqrt{6}L}$, Theorem C.1 states
  \[
    \mathbb{E}[f(\bar{x}^T)] - f(x_*) = \mathcal{O}\left(\frac{R_{\mathcal{X}}^2}{\gamma T}\left(1 + \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)\right), \qquad \Lambda_0 = f(x^0) - f(x_*) + \frac{1}{\sqrt{6}L}\|g^0 - \nabla f(x^0)\|^2.
  \]
- **Discrepancy**:
  1. In `main.tex:751–756`, the tuning step substitutes $\min\left\{\frac{\delta}{4}, \frac{1}{T}\log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)\right\}$ into $\exp(-\alpha T)\Lambda_0$ (`Lemma C.3` of Stich, 2019), omitting the $\exp(-\delta T / 4)\Lambda_0$ branch when $\frac{\delta}{4} < \frac{1}{T}\log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)$.
  2. In `main.tex:688`, initial distortion is written as $\|g^0 - \nabla f(x^0)\|^2$ (the squared norm of the averaged estimator error) rather than the worker-averaged distortion $V_0 = \frac{1}{n}\sum_{i=1}^n \|v_i^0 - \nabla f_i(x^0)\|^2$ required by the distortion recursion in `main.tex:728–738`: opposing initial worker errors can cancel in the average $v^0 = \frac{1}{n}\sum_i v_i^0$ while still driving large compressed updates at $t = 1$.
  3. Theorem C.1 imposes no lower bound on $\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}$; when $\Lambda_0 = 0$ the logarithm $\log(0)$ is undefined, and when $0 < \frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2} < e^{-1}$ (even for non-zero initial distortion), $1 + \log\left(\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right) < 0$, making both the literal bound and the decay-corrected bound $\exp(-\delta T/4)\Lambda_0 + \frac{R_{\mathcal{X}}^2}{\gamma T}\left(1 + \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right)$ strictly negative while $f(x^T) - f(x_*) \ge 0$.
- **Counterexamples**: `erratum_projEF21_1d_omitted_exp` (1D instance on $[0, 1]$ with $T = 1, \delta = 1, 1 < \gamma \Lambda_0 T / R_{\mathcal{X}}^2$), `erratum_projEF21_2d_avg_init` (2D instance on $[-1, 1] \times [0, 1]$ with $n = 2$, `topKCompressor 1`, and $\|v^0 - \nabla f(x^0)\| = 0$), combined theorem `erratum_projEF21_omitted_exp_and_avg_init`, and `erratum_projEF21_small_lambda0` (1D instance on $[0, 1]$ with $x^0 = x_* = 0, v_0^0 = 1/10, \frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2} = \frac{1}{1200} < e^{-6}$).
- **Repair**: `projEF21_smooth_convex_convergence` / `projEF21_smooth_convex_convergence_min` (`ProjectedEF21Rates.lean`) and `projEF21Rand_smooth_convex_convergence*` (`ProjectedEF21RandRates.lean`) assume only per-worker $L_i$-smoothness `IsLSmoothOn` together with convexity of the distributed average `distAverage n f`, define $\Lambda_0$ using worker-averaged distortion `projEF21Distortion`, retain the $\exp(-\delta T / 4)\Lambda_0$ term, and use $\min\left\{\Lambda_0, \dots \left(1 + \max\left\{0, \log\frac{\gamma \Lambda_0 T}{R_{\mathcal{X}}^2}\right\}\right)\right\}$ unconditionally for all $\Lambda_0 \ge 0$.

---

### 2. Appendix D, Corollary D.4 (`\label{cor:stepsize_choice}`, `main.tex:1462–1468`)

- **Compiled statement**: With $\gamma = \frac{R\sqrt{\delta_s \delta}}{M\sqrt{T}}$ and $c = \frac{32 R M}{\sqrt{\delta_s \delta T}}$, Corollary D.4 displays the bound $\frac{32 M R}{\sqrt{\delta T}}$ (`main.tex:1465–1466`), omitting $\delta_s$ from the denominator.
- **Discrepancy**: As the proof calculation in `main.tex:1498–1502` and Theorem 4.2 (`\label{th:ef14_bidirectional}`, `main.tex:314–315`) show, the rate scales with $\frac{1}{\sqrt{\delta_s \delta T}}$; when $\delta_s \ll 1$, server compression slows iterate movement so $\frac{32 M R}{\sqrt{\delta T}}$ fails.
- **Counterexample**: `erratum_cor_stepsize_choice_omits_delta_s` ($n = 1, R = M = \delta = 1, \delta_s = 10^{-12}, T = 10000, f(x) = g(x) = |x|, x^0 = 1, x_* = 0$).
- **Repair**: `safeEF_stepsize_choice` and `safeEF_bidirectional_convergence` (`SafeEF.lean`) include $\delta_s$ in $\frac{32 M R}{\sqrt{\delta_s \delta T}}$.

---

### 3. Deterministic vs. Randomized Compressors in `Safe-EF` (`main.tex:309–317, 1298–1459`)

- **Compiled statement**: Definition 2.3 (`\label{def:contractive_comp}`, `main.tex:191–196`) allows randomized $\delta$-contractive compressors, whereas Theorem 4.2 (`main.tex:309–317`) and Appendix D (`main.tex:1298–1459`) assert deterministic pathwise nonemptiness $\mathcal{B} \ne \emptyset$ and deterministic ergodic guarantees for $\bar{x}^T = \frac{1}{|\mathcal{B}|}\sum_{t \in \mathcal{B}} x^t$ (while Section 5, `main.tex:421–422`, explicitly restricts compressors to be deterministic).
- **Discrepancy**: Under a randomized $\delta$-contractive compressor (such as a fair Bernoulli($1/2$) sparsifier with $\delta = 1/2$), all $T$ transmissions can output zero on an event of strictly positive probability $(1/2)^T > 0$, freezing $x^t = x^0$ outside the relaxed feasible set $\{x \mid g(x) \le c\}$ and leaving $\mathcal{B} = \emptyset$.
- **Counterexample**: `erratum_rand_safeEF_empty_feasible_steps` (fair Bernoulli($1/2$) compressor on `Fin 10000 → Bool`).
- **Repair**: Theorem 4.2 and Appendix D (`SafeEF.lean`) are stated with deterministic contractive compressors `IsContractiveCompressor`, matching Theorem 5.1 (`main.tex:422`).

---

### 4. Section 3.1 Hard-Instance Display (`main.tex:253`)

- **Compiled statement**: Equation (`main.tex:253`) motivates the lower-bound construction via $f(x) = C x_1 + \frac{\mu}{2}\|x\|_2 \max\{\|x\|_2, R/2\}$ (and its multi-coordinate counterpart) as an instance satisfying Assumption 2.2 ($M$-bounded subgradients on $\mathbb{R}^d$).
- **Discrepancy**: For $\|x\|_2 \ge R/2$, the radial term equals $\frac{\mu}{2}\|x\|_2^2$, whose subgradients grow unboundedly as $\|x\|_2 \to \infty$ rather than remaining $M$-bounded on $\mathbb{R}^d$ (a typographical swap of $\max$ for $\min$ in the Huber regularizer).
- **Counterexamples**: `erratum_eq253_unbounded_subgrad` and `erratum_eq253_max_unbounded_subgrad`.
- **Repair**: `HuberConstruction.lean` and `LowerBound.lean` use the globally Lipschitz, smooth $C^1$ radial Huber regularizer (`huberMaxFun`, $\frac{\mu}{2}\|x\|^2$ for $\|x\| \le R/2$ and $\frac{\mu R}{2}\|x\| - \frac{\mu R^2}{8}$ for $\|x\| > R/2$).

---

### 5. Appendix E Huber Formula and Parameter Choices (`main.tex:1615–1620, 1681`)

- **Compiled statement**: The proof of Theorem E.2 (`\label{thm:lower_bound_deterministic}`, `main.tex:1615–1620, 1681`) defines
  \[
    h(x) = C \max_{1 \le j \le T} x_j + \begin{cases} \frac{\mu}{2}\|x\|_2^2, & \|x\|_2 \le R/2, \\ \frac{\mu R}{4}\|x\|_2, & \|x\|_2 > R/2, \end{cases}
  \]
  with $C = \frac{M\sqrt{T}}{1 + \sqrt{\delta T}}$ and $d = \lfloor 5 T \delta \rfloor$.
- **Discrepancy**:
  1. Omitting the continuity offset $-\frac{\mu R^2}{8}$ (and halving the outer slope to $\frac{\mu R}{4}$) creates a downward jump from $\frac{\mu R^2}{8}$ at $\|x\|_2 = R/2$ toward $\frac{\mu R^2}{8}$ approached from outside with slope $\frac{\mu R}{4} < \frac{\mu R}{2}$, violating midpoint convexity between $(-R/4)e_1$ and $(-3R/4)e_1$.
  2. At $\delta = 0.1 \le 0.3$ and $T = 100 \ge \delta^{-2}$, $C = \frac{10 M}{1 + \sqrt{10}} > 2 M > M$ violates Assumption 2.2 ($M$-bounded subgradients), while $d = \lfloor 5 T \delta \rfloor = 50 < 100 = T$ leaves fewer ambient coordinates than the $T$ coordinates indexed in $\max_{1 \le j \le T} x_j$.
- **Counterexamples**: `erratum_appendixE_nonconvex_huber` and `erratum_appendixE_C_gt_M_and_d_lt_T`.
- **Repair**: `huberMaxFun` (`HuberConstruction.lean`) uses the $C^1$ convex Huber regularizer with $m = \lfloor 3 \delta T \rfloor$ active coordinates in ambient dimension $d = 10 T \ge m$, $C = M/2$, and $\mu = \frac{M}{R}$, satisfying `InProblemClassRM` and yielding the minimax $\Omega\left(\frac{MR}{\sqrt{\delta T}}\right)$ lower bounds in `lower_bound_deterministic` and `lower_bound_unidirectional` (`LowerBound.lean`).

---

### 6. Appendix E Zero-Respecting Algorithm Definition (`main.tex:1538–1579`)

- **Compiled statement**: The three numbered clauses of the zero-respecting definition (`main.tex:1538–1579`) allow worker $i$'s local query $y_i^t$ and iterate $x_i^t$ to acquire nonzero coordinates directly from worker $i$'s own past local subgradients $f_i'(y_i^s)$ without ever compressing or broadcasting them, and allow the final output to lie in $\mathrm{span}(\{x_i^t\}_{i,t})$.
- **Discrepancy**: Under identical worker objectives $f_1 = \dots = f_n = h$ (as constructed in Step 1 of Appendix E, `main.tex:1626`), zero-communication local subgradient descent on worker $1$ satisfies all three literal clauses while achieving suboptimality $\frac{MR}{\sqrt{T}}$, bypassing the $\Omega\left(\frac{MR}{\sqrt{\delta T}}\right)$ compressed lower bound when $\delta \ll 1$. Step 3 of the proof (`main.tex:1648–1659`) actually uses broadcast-synchronized updates where shared iterates only unlock coordinates transmitted through compressed worker messages and server broadcasts.
- **Counterexample**: `erratum_literal_zero_respecting_bypass`.
- **Repair**: `ZeroRespecting.lean` formalizes both `IsLiteralZeroRespecting` and the broadcast-synchronized class `IsBroadcastZeroRespecting` used in Step 3, proves `safeEFTrace_isBroadcastZeroRespecting` confirming that unidirectional `Safe-EF` belongs to `IsBroadcastZeroRespecting`, and `LowerBound.lean` proves both `lower_bound_unidirectional` and `safeEF_unidirectional_lower_bound`.

---

### 7. Appendix F, Theorem F.3 (`\label{th:theorem_stoch}`, `main.tex:1802–2091`)

- **Compiled statement**: Theorem F.3 defines $A_t$ (`main.tex:2000`) with the threshold term $2\gamma c \mathbf{1}(t \in \mathcal{N})$ in place of $2\gamma (g(x^t) - g(x^*))\mathbf{1}(t \in \mathcal{N})$ and claims the conditional MGF bound
  \[
    \mathbb{E}[\exp(w_t A_t - \dots) \mid x^t, e_1^t, \dots, e_n^t] \le \exp\left(48 M^2 \gamma^2 w_t + \frac{8\sigma_{\mathrm{fv}}^2}{n N_{\mathrm{fv}}} w_t^2 \gamma^2\right).
  \]
- **Discrepancy**: In `main.tex:1901–1909`, the proof replaces $g(x^t) = \hat{g}^t + (g(x^t) - \hat{g}^t)$ using $\hat{g}^t > c$ on $\{t \in \mathcal{N}\}$ and then applies sub-Gaussian centering to $(g_i(x^t) - g_i(x^t, \xi_i^t))\mathbf{1}(t \in \mathcal{N})$ conditioned on $\{t \in \mathcal{N}\}$ (`main.tex:2058–2069`). Because the event $\{t \in \mathcal{N}\} = \{\hat{g}^t > c\}$ depends on the same function-value mini-batch $\xi_i^t$, the conditional mean of $g_i(x^t, \xi_i^t) - g_i(x^t)$ given $\{t \in \mathcal{N}\}$ is nonzero, violating the stated conditional MGF inequality already at $T = 1$.
- **Counterexample**: `erratum_theorem_stoch_t1_counterexample`.
- **Repair**: Conditioning on the intermediate filtration $\mathcal{G}_t = \sigma(\mathcal{F}_t, \hat{g}^t)$ (under which $\mathbf{1}(t \in \mathcal{N})$ is measurable while the fresh subgradient mini-batch remains conditionally unbiased) keeps $2\gamma(g(x^t) - g(x^*))\mathbf{1}(t \in \mathcal{N})$ inside $\widetilde{A}_t$ (`stochSafeEFAtilde`) with zero $\sigma_{\mathrm{fv}}^2$ drift in `stochSafeEF_theorem_stoch` (`StochasticSafeEF.lean`); the relation $g(x^t) > \alpha c$ on $\{t \in \mathcal{N}\}$ is then supplied cleanly on a stage-1 uniform sub-Gaussian concentration event (`stochSafeEF_gHat_uniform_concentration` in `StochasticSafeEFConcentration.lean`) via a union bound at level $1 - 2\beta$.

---

### 8. Appendix F, Corollary F.4 (`\label{cor:g5}`, `main.tex:2094–2208`)

- **Compiled statement**: For the backward recurrence $w_{T-1} = \frac{1}{2C_1}$ and $w_{t-1} = w_t + \frac{C_1}{T} w_t^2$, the proof claims $w_0 \ge w_{-1}$ (`main.tex:2123`), writes the lower bound $w_t \ge \frac{1}{C_1 + \frac{C_1}{T} t}$ (`main.tex:2156`, dividing by $\frac{C_1}{T} t = 0$ at $t = 0$ in `main.tex:2166`), and drops $w_t \in \left[\frac{1}{2C_1}, \frac{1}{C_1}\right]$ from $\sum_{t \in \mathcal{B}} 2\gamma w_t (f(x^t) - f(x^*))$ to obtain $\frac{1}{C_1}\sum_{t \in \mathcal{B}} \gamma(f(x^t) - f(x^*))$ (`main.tex:2181–2183`).
- **Discrepancy**:
  1. Since $w_{t-1} - w_t = \frac{C_1}{T} w_t^2 > 0$, the sequence is strictly decreasing in $t$, so $w_{-1} > w_0$ (though $w_{-1} \le \frac{1}{C_1}$ still bounds $w_{-1}\|x^0 - x^*\|^2 \le \frac{1}{C_1}\|x^0 - x^*\|^2$), and in $0$-based indexing the denominator is $C_1 + \frac{C_1}{T}(t + 1)$.
  2. An iterate $x^t$ with $t \in \mathcal{B}$ satisfies $g(x^t) \le c$ (or $\hat{g}^t \le c$) rather than exact feasibility $g(x^t) \le 0$, so $f(x^t) - f(x^*)$ can be strictly negative; when $f(x^t) - f(x^*) < 0$ and $w_t > \frac{1}{2C_1}$, replacing $2 w_t$ by $\frac{1}{C_1}$ reverses the inequality.
- **Counterexamples**: `erratum_cor_g5_indexing_and_telescoping` and `erratum_cor_g5_weight_drop_sign`.
- **Repair**: `StochasticSafeEFWeights.lean` bounds $w_{-1} \le \frac{1}{C_1}$ directly, uses the well-defined $0$-indexed bound $w_t \ge \frac{1}{C_1 + \frac{C_1}{T}(t + 1)}$, retains the normalized weights $\widehat{w}_t = 2 C_1 w_t \in [1, 2]$ for the weighted ergodic iterate $\bar{x}_w^T = \left(\sum_{t \in \mathcal{B}} w_t\right)^{-1} \sum_{t \in \mathcal{B}} w_t x^t$ (`stochSafeEFWeightedAvgIter`, `stochSafeEF_cor_g5`), and also proves the unweighted specialization when $f(x^t) \ge f(x^*)$ (`stochSafeEF_cor_g5_unweighted_of_nonneg`).

---

### 9. Appendix F, Corollary F.4 & Lemma F.5 (`\label{lem:g6}`, `main.tex:2094–2104, 2210–2231`)

- **Compiled statement**: Corollary F.4 and Lemma F.5 state high-probability bounds at confidence $1 - \beta$ involving $\sum_{t \in \mathcal{N}} \gamma c$ without imposing the function-value mini-batch lower bound (`main.tex:2352`) that is only introduced later in the final Corollary (`main.tex:2287–2371`).
- **Discrepancy**: Without the mini-batch lower bound on $N_{\mathrm{fv}}$, large zero-mean sub-Gaussian noise on $\hat{g}^t$ can trigger $t \in \mathcal{N}$ ($\hat{g}^t > c$) on more than half the steps even when $f = g = 0$ and $x^t = x^* = 0$, making $\sum_{t \in \mathcal{N}} \gamma c$ exceed the stated RHS with probability $> 1/2 > \beta$.
- **Counterexample**: `erratum_cor_g5_and_lem_g6_without_batch_bound`.
- **Repair**: `stochSafeEF_lem_g6`, `stochSafeEF_appx_theorem`, `stochSafeEF_explicit_corollary`, `stochSafeEF_stochastic_convergence`, and `stochSafeEF_semi_stochastic_convergence` (`StochasticSafeEFRates.lean`) combine the stage-1 uniform constraint concentration event (`stochSafeEF_gHat_uniform_concentration` in `StochasticSafeEFConcentration.lean`, probability $\ge 1 - \beta$) with the stage-2 MGF telescoping event (`stochSafeEF_cor_g5` / `stochSafeEF_cor_g5_of` in `StochasticSafeEFWeights.lean`, probability $\ge 1 - \beta$) under the paper's mini-batch regime (`main.tex:2352`) to establish simultaneous nonemptiness of $\mathcal{B}$, objective suboptimality, and constraint satisfaction (for both $\bar{x}_w^T$ and $\bar{x}^T$) with probability at least $1 - 2\beta$ (and $1 - \beta$ in the semi-stochastic setting where $\hat{g}^t = g(x^t)$ is exact). In addition, although the intermediate calculation in `main.tex:2323` wrote $48 R^2 \delta \log(1/\beta)$ in place of $2 C_1 \log(1/\beta) = \frac{96}{n} R^2 \delta \log(1/\beta)$ for $C_1 = \frac{48 R^2 \delta}{n}$, tightening the Liu–Zhou–Orabona constant from $3$ to $3/2$ (`condExp_exp_inner_add_sq_le_three_halves` in `SubGaussianMartingale.lean`, giving $k = 24$ and $C_1^{(24)} = \frac{24 R^2 \delta}{n}$) proves the stated $\frac{M R}{\sqrt{\delta T}}(48 \log\frac{1}{\beta} + 128)$ bound unconditionally for all $n \ge 1$ in `stochSafeEF_explicit_corollary`.

---

### 10. Section 1, Example 1.1 (`\label{example:div_CGD}`, `main.tex:71–76, 166`)

- **Compiled statement**: Example 1.1 (`main.tex:72`) describes $f(x) = \|x\|_1$ on $\mathbb{R}^2$ as "$1$-Lipschitz continuous", whereas the paper's subgradient/norm convention (`main.tex:166`) and Top-$1$ / `Safe-EF` setup equip $\mathbb{R}^2$ with the Euclidean $\ell_2$-norm $\|\cdot\|_2$.
- **Discrepancy**: While `l1Fin2` is $1$-Lipschitz with respect to the $\ell_1$-norm (`abs_sub_l1Fin2_le_l1Fin2_sub`), under the Euclidean $\ell_2$-norm $|f(1, 1) - f(0, 0)| = 2 > \sqrt{2} = \|(1, 1) - (0, 0)\|_2$, so its sharp Euclidean Lipschitz and bounded-subgradient constant is $\sqrt{2}$ rather than $1$.
- **Counterexample**: `erratum_example1_l1Fin2_not_one_lipschitz_euclidean` (`Counterexamples.lean`).
- **Repair**: `l1Fin2_sqrt_two_lipschitz`, `hasBoundedSubgradOracle_l1Fin2`, `exists_cgd_topK_one_nonconvergence`, and `exists_ef21_topK_one_divergence` (`Counterexamples.lean`) establish the exact trajectories and divergence bounds on `EuclideanSpace ℝ (Fin 2)` with the sharp Euclidean constant $\sqrt{2}$.
