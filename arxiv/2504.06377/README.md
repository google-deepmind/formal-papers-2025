# Geometric Perspective of Linear Stability in Finite Networks of Nonlinear Oscillators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yashee Sinha, Priya B. Jain, Antonio Mihara, Rene O. Medrano-T, Ján Mináč,
Lyle E. Muller, and Roberto C. Budzinski, *Geometric perspective of linear stability in finite
networks of nonlinear oscillators* (`arXiv:2504.06377v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `arxiv.tex`
(`arXiv:2504.06377v1`).

### 1. Delayed Kuramoto Differential Equation (Eq. (7), line 207)

- **Source statement**: Display Eq. (7) (Section "Linear stability in networks
  with heterogeneous delay", line 207 of `arxiv.tex`) prints
  $$\theta_{j}(t) = \omega + \sum_{k=0}^{N-1} A_{jk}\sin\big(\theta_{k}(t - \tau_{jk}) - \theta_{j}(t)\big),$$
  omitting the time-derivative dot on $\dot{\theta}_j(t)$ and omitting the coupling strength
  prefactor $\epsilon$ that appears in Eqs. (1), (6),
  line 211 ($K_{jk} = \epsilon\exp(-\mathrm{i}\omega\tau_{jk})A_{jk}$), and Fig. 5
  ($\epsilon = 1$).
- **Discrepancy & resolution**: Read literally as an algebraic equation without a time derivative,
  a constant phase configuration $\theta_j(t) \equiv 0$ with natural frequency $\omega = 1$ fails
  ($0 \neq 1 + 0$). Formalized as a delay differential equation with explicit coupling prefactor
  `ε : ℝ` in `Papers.arxiv_2504_06377.IsDelayedKuramotoSolution`, which admits uniform rotating-wave
  solutions (`Papers.arxiv_2504_06377.uniform_rotation_delay_eq_phaseLag`).

### 2. Summation Upper Limit and Coupling Prefactor in Delayed Eigenvalues (lines 214, 335, 350)

- **Source statement**: Line 214 writes
  $$\gamma_j = \sum_{k=0}^{N} \epsilon A_{0k} \cos\bigg(\frac{-2\pi}{N} jk - \omega\tau_{0k}\bigg)$$
  with upper summation limit $k = N$ (whereas Appendix B Eq. (26) at line 350 writes $k = N - 1$),
  and Appendix lines 335 and 350 write
  $h_j = e^{(-\mathrm{i}\omega\tau_{0j})}A_{0j}$ without the coupling factor $\epsilon$ present in
  line 211 ($K_{jk} = \epsilon\exp(-\mathrm{i}\omega\tau_{jk})A_{jk}$).
- **Discrepancy & resolution**: For an $N$-node network indexed by $k \in \{0, \dots, N-1\}$, the
  index $k = N$ lies outside the matrix dimension $N$. Formalized over `k : Fin N` (i.e.
  $0 \le k \le N - 1$) with explicit coupling strength `ε : ℝ` in
  `Papers.arxiv_2504_06377.delayAggGen` and `Papers.arxiv_2504_06377.delayModeRealEigval`.

### 3. Matrix Index Order in Linearized System (Appendix A, line 260)

- **Source statement**: Line 260 defines $\bm{M} \in \mathbb{R}^{N \times N}$ by
  $M_{kj} = A_{jk}\cos(2\pi q N^{-1}(k - j))$ before writing Eq. (12) as
  $\dot{\bm{\eta}} = \epsilon(\bm{M}\bm{\eta} - \mathrm{diag}(\bm{\eta})\bm{M}\bm{1})$ and using
  $\sum_{j=0}^{N-1} M_{0j} e^{\mathrm{i}2\pi m j / N}$ at line 287.
- **Discrepancy & resolution**: For a general asymmetric circulant adjacency matrix ($A_{jk} \neq A_{kj}$),
  matching the row-sum form $\dot{\eta}_j = \epsilon\sum_{k=0}^{N-1} A_{jk}\cos(2\pi q N^{-1}(k-j))(\eta_k - \eta_j)$
  in Eq. (11) requires row-major entries $M_{jk} = A_{jk}\cos(2\pi q N^{-1}(k-j))$.
  Formalized with row-major indexing in `Papers.arxiv_2504_06377.kuramotoLinearizationMatrix`, so
  that `Papers.arxiv_2504_06377.kuramotoLinearization_eq_mulVec` holds for arbitrary matrices.

### 4. Non-Strict vs. Strict Inequality for Linear Stability (line 145 vs. lines 107 and 331)

- **Source statement**: Line 107 and Appendix line 331 define linear stability of $\bm{\theta}^{(q)}$
  by $\lambda_{m,q} < 0$ for all $m \in \{1, \dots, N-1\}$, whereas line 145 writes
  $\lambda_{m,q} \le 0$ for all $m \in [1, N-1]$.
- **Discrepancy & resolution**: At zero coupling $\varepsilon = 0$, every mode satisfies
  $\lambda_{m,q} = 0 \le 0$ even though perturbations are marginally neutral rather than
  asymptotically stable (`Papers.arxiv_2504_06377.not_isQStateLinearlyStable_zero_coupling`).
  Formalized with strict inequality $\lambda_{m,q} < 0$ for all nonzero modes `m ≠ 0` in
  `Papers.arxiv_2504_06377.IsQStateLinearlyStable` and
  `Papers.arxiv_2504_06377.IsCdtQStateLinearlyStable`.

### 5. Stable $q$-State Set for $N = 101, k = 10$ with Distance-Dependent Phase-Lag (line 191)

- **Source statement**: In Section "Linear stability in networks with heterogeneous phase-lag"
  (line 191 of `arxiv.tex`), for the $k$-ring network with $N = 101$, $k = 10$, and
  distance-dependent phase-lag $\phi_{jk} = \pi d_{jk} / k$, the text states that without phase-lag
  the linearly stable states are $q = 0, \pm 1, \pm 2, \pm 3$, whereas with distance-dependent
  phase-lag "the linearly stable $q$-states become $q = \pm 4, q = \pm 5, q = \pm 6, q = \pm 7,
  q = \pm 8$."
- **Discrepancy & resolution**: Evaluating $\lambda_{m,q} = (\gamma_{q+m} + \gamma_{q-m}) / 2 -
  \gamma_q$ with $\gamma_j = 2\varepsilon \sum_{d=1}^{10} \cos(2\pi j d / 101)\cos(\pi d / 10)$
  shows that $q \in \{0, \pm 1, \pm 2\}$ lose linear stability ($\lambda_{1,0} \approx
  0.958\,\varepsilon > 0$, $\lambda_{1,\pm 1} \approx 0.808\,\varepsilon > 0$,
  $\lambda_{1,\pm 2} \approx 0.404\,\varepsilon > 0$), whereas $q = \pm 3$ remains linearly
  stable ($\max_{m \neq 0} \lambda_{m,\pm 3} = \lambda_{1,\pm 3} \approx -0.1247\,\varepsilon < 0$)
  alongside $q \in \{\pm 4, \pm 5, \pm 6, \pm 7, \pm 8\}$
  (`Papers.arxiv_2504_06377.kring_101_10_distPhaseLag_q3_stable`). The sharp stability shift for
  $q \in \{0, \pm 1, \pm 2\}$ vs. $q \in \{\pm 3, \pm 4, \pm 5, \pm 6, \pm 7, \pm 8\}$ is proved in
  `Papers.arxiv_2504_06377.kring_101_10_distPhaseLag_stability`.

## Source & Attribution

- **Title**: *Geometric perspective of linear stability in finite networks of nonlinear oscillators*
- **Author(s)**: Yashee Sinha, Priya B. Jain, Antonio Mihara, Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski
- **Copyright**: Copyright © 2025 Yashee Sinha, Priya B. Jain, Antonio Mihara, Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06377 (`arXiv:2504.06377v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized mathematical definitions, spectral identities, analytical stability criteria, and
finite-network stability theorems are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

- **Covered**: All ODE systems (Kuramoto, Sakaguchi–Kuramoto, and delayed Kuramoto), $q$-state
  equilibria and uniform rotating waves, the similarity order parameter $\mathcal{S}^{(q)}$, the
  complex-valued operator step $\Lambda[e^{\varsigma \bm{K}}\bm{x}]$, exact Fréchet
  linearization at $q$-states, unitary circulant DFT diagonalization, the complex operator
  eigenvalue stability formula $\lambda_{m,q} = (\gamma_{q+m} + \gamma_{q-m})/2 - \gamma_q$,
  general $k$-ring stability and synchronization-uniqueness theorems, the finite vs. continuum
  stability contrast ($N = 21, k = 2$ at $q = 3$), distance-dependent power-law coupling,
  heterogeneous distance-dependent phase-lags ($N = 101, k = 10$ stability shift and universal
  $q = 0$ instability), and heterogeneous distance-dependent time delays (high-conduction-speed
  synchronization and wave selection).
- **Not formalized**: Numerical ODE time-stepping simulations and empirical trajectory plots shown
  in the figures (`figure_1.png`–`figure_5.png`).

## Module Map

| Source Section / Appendix (`arXiv:2504.06377v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Circulant DFT spectral calculus | `PaperLib.LinearAlgebra.Matrix.CirculantFourier` | `Matrix.CirculantFourier.circulantEigval`, `Matrix.CirculantFourier.rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose`, `Matrix.CirculantFourier.exp_smul_rowCirculant`, `Matrix.CirculantFourier.circulantEigval_real_eq_ofReal_sum_cos_of_symm` |
| Analytical cosine bounds for finite certificates | `Papers.arxiv_2504_06377.CosBounds` | `cos_le_taylor4`, `cos_ge_taylor6`, `cosTwoPiApprox`, `abs_cos_two_pi_div_sub_approx_le`, `sum_int_mul_neg_of_approx` |
| Models, $q$-states, $\mathcal{S}^{(q)}$, operator $\Lambda[e^{\varsigma \bm{K}}\bm{x}]$, $k$-rings | `Papers.arxiv_2504_06377.Defs` | `kuramotoRHS`, `sakaguchiKuramotoRHS`, `IsDelayedKuramotoSolution`, `qState`, `rotatingQState`, `kuramotoSimilarity`, `cvOperatorStep`, `kRingGraph`, `kRingVec` |
| Linear stability of $q$-states, operator description, Appendix A | `Papers.arxiv_2504_06377.LinearStability` | `hasFDerivAt_kuramotoRHS_qState`, `stabilityEigenvalue`, `jacobian_eigval_eq_stabilityEigenvalue_of_symm`, `cdtStabilityEigenvalue`, `cdtStabilityEigenvalue_eq_stabilityEigenvalue_of_zero_lag`, `isCdtQStateLinearlyStable_of_strictMax` |
| Linear stability in $k$-ring graphs & finite vs. continuum contrast | `Papers.arxiv_2504_06377.KRingStability` | `kRingHat_eq_two_sum_cos`, `isQStateLinearlyStable_kRingVec_zero`, `isQStateLinearlyStable_kRingVec_one`, `isOnlySyncLinearlyStable_kRingVec_of_half_le`, `kring_10_critical_connectivity`, `kring_21_2_finite_vs_continuum` |
| Linear stability with distance-dependent coupling | `Papers.arxiv_2504_06377.DistanceCoupling` | `distanceNormFactor`, `distanceDependentMatrix`, `sum_distanceDependentGen_eq_one`, `isOnlySyncLinearlyStable_distanceDependent_zero`, `isQStateLinearlyStable_distanceDependent_zero_mode`, `distanceDependentGen_ratio_strictMono` |
| Linear stability with heterogeneous phase-lag | `Papers.arxiv_2504_06377.HeterogeneousPhaseLag` | `distPhaseLagMatrix`, `cdtModeRealEigval_kRing_distPhaseLag`, `not_isCdtQStateLinearlyStable_kRing_distPhaseLag_zero`, `kring_101_10_distPhaseLag_stability`, `kring_101_10_distPhaseLag_q3_stable` |
| Linear stability with heterogeneous delay & Appendix B | `Papers.arxiv_2504_06377.HeterogeneousDelays` | `distDelayMatrix`, `delayAggMatrix`, `delayModeRealEigval_eq_sum_cos`, `exists_conductionSpeed_sync_unique_max_and_stable`, `delay_wave_selection_by_speed` |
| Umbrella module | `Papers.arxiv_2504_06377` | Re-exports all modules in `Papers.arxiv_2504_06377` |
