# Formalization of `arXiv:2504.16599`: *A Two-Dimensional Swarmalator Model with Higher-Order Interactions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
all analytical definitions, equilibria, spectral stability theorems, continuum Ott–Antonsen
reductions, bifurcation boundaries, and collective-regime classifications in:

> Md Sayeed Anwar, Gourab Kumar Sar, Timoteo Carletti, and Dibakar Ghosh,
> *A two-dimensional swarmalator model with higher-order interactions*,
> `arXiv:2504.16599v1` (submitted 2025-04-23, updated 2025-04-24; published in
> *SIAM Journal on Applied Mathematics*, 2025-07-29, DOI: https://doi.org/10.1137/24m1707912).

## Formalization Notes

The notes below record statement discrepancies, omitted domain or cardinality conditions, and
typographical notes identified while formalizing Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
Carletti, and Dibakar Ghosh, *A two-dimensional swarmalator model with higher-order interactions*
(`arXiv:2504.16599v1`, submitted 2025-04-23, updated 2025-04-24; published in *SIAM Journal on
Applied Mathematics*, 2025-07-29, DOI `10.1137/24m1707912`). Equation numbers below follow the
compiled SIAM section-equation numbering.

---

### 1. Thin Phase Wave Jacobian Eigenvalues at $N = 4$ (Triadic Mode Collision)

1. **Source location**: Section 3.2.3 (*Analysis of thin phase wave state*), Eq. (3.3).
2. **Discrepancy & counterexample**: The text states the thin phase wave Jacobian eigenvalues
   $\lambda_1 = 0$, $\lambda_2 = -J/4$, $\lambda_3 = -J/2$,
   $\lambda_4 = \frac{1}{2}(-J - 2 K_1 - 2 K_2)$, and
   $\lambda_{5,6} = \frac{1}{8}(-J - 2 K_1 - 4 K_2 \pm \sqrt{D})$ (with multiplicities
   $N, 2, N - 3, N - 3, 2, 2$, and lowercase `4k_1^2` for $4 K_1^2$) without excluding $N = 4$. At
   $N = 4$, the discrete Fourier mode $m = 2$ satisfies $2 m = 4 \equiv 0 \pmod 4$, so the triadic
   double-harmonic kernel evaluates to $1$ instead of $0$ on mode $m = 2$. Consequently, the
   mode-$2$ block yields eigenvalues $0$ and roots of $X^2 + 2 K_2 X - 2 J K_1$ rather than
   $\{-J/4, \lambda_5, \lambda_6\}$: at $N = 4$ and $(J, K_1, K_2) = (2, -1, 1)$, all four
   displayed stability inequalities hold, yet the Jacobian characteristic polynomial is
   $X^6 (X + 1)^4 (X^2 + 2 X + 4)$, so $-J/4 = -1/2$ is not an eigenvalue and $X^6$ divides the
   characteristic polynomial.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2504_16599.thinPhaseWave_fin4_erratum_counterexample` in
   `Papers/arxiv_2504_16599/ThinPhaseWave.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2504_16599.charpoly_fderiv_thinPhaseWave` and
   `Papers.arxiv_2504_16599.map_charpoly_fderiv_thinPhaseWave_eq_prod` in
   `Papers/arxiv_2504_16599/ThinPhaseWave.lean` prove the exact characteristic polynomial and
   complex linear factorization for all $N \ge 3$ with $N \neq 4$ (built on
   `Papers.arxiv_2504_16599.map_charpoly_thinWaveJacCLM` in `ThinPhaseWaveSpectrum.lean`, which
   holds for every $N \ge 3$ including the $N = 4$ mode-$2$ block).

---

### 2. Thin Phase Wave Spectral Stability Conditions Require $N \ge 5$ (Multiplicity Vanishing at $N = 3$)

1. **Source location**: Section 3.2.3 (*Analysis of thin phase wave state*), Eq. (3.4).
2. **Discrepancy & counterexample**: Transverse linear stability of the thin phase wave is stated
   as the four inequalities $J > 0$, $2(K_1 + K_2) > -J$, $2 K_1 + K_2 < 0$, and
   $2(K_1 + 2 K_2) > -J$. Because the eigenvalue $\lambda_4 = -\frac{1}{2}(J + 2 K_1 + 2 K_2)$ has
   multiplicity $N - 3$, that factor drops out at $N = 3$: at $N = 3$ with
   $(J, K_1, K_2) = (1, -3, 9/5)$, all nonzero transverse eigenvalues have strictly negative real
   parts even though $2(K_1 + K_2) = -12/5 < -1 = -J$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2504_16599.thinPhaseWave_fin3_erratum_counterexample` in
   `Papers/arxiv_2504_16599/ThinPhaseWave.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2504_16599.isThinWaveSpectrallyStable_iff` in
   `Papers/arxiv_2504_16599/ThinPhaseWave.lean` proves the exact equivalence between
   `IsThinWaveSpectrallyStable N J K₁ K₂` and
   $0 < J \wedge -J < 2(K_1 + K_2) \wedge 2 K_1 + K_2 < 0 \wedge -J < 2(K_1 + 2 K_2)$ for every
   $N \ge 5$.

---

### 3. Spatially Coherent Phase Equilibrium Condition When $Z_1 = 0$ or Phases Are Misaligned

1. **Source location**: Section 3.2.5 (*Analysis of spatially coherent state*), Eqs. (3.5)–(3.6).
2. **Discrepancy & counterexample**: For spatially synchronized positions $x_i = C_1, y_i = C_2$,
   the text reduces the phase fixed-point system
   $\frac{2 K_1}{N}\sum_j \sin(\theta_j - \theta_i) + \frac{2 K_2}{N^2}\sum_{j,k}
   \sin(2\theta_j - \theta_k - \theta_i) = 0$ (Eq. (3.5)) directly to $K_1 + K_2 R_2 = 0$
   (Eq. (3.6), where $R_2 = |Z_2|$, $Z_m = \frac{1}{N}\sum_j e^{i m \theta_j}$). In general, the
   phase velocity equals $2\,\mathrm{Im}\bigl((K_1 Z_1 + K_2 Z_2 \overline{Z_1}) e^{-i \theta_i}\bigr)$.
   Whenever $Z_1 = 0$, the phase velocity vanishes identically for all $(K_1, K_2) \in \mathbb{R}^2$
   independently of $K_1 + K_2 R_2$: on `Fin 4`, $\theta = (0, \pi/3, \pi, 4\pi/3)$ satisfies
   $0 < R_2 = 1/2 < 1$, $Z_1 = 0$, and `IsEquilibrium 1 1 1 0 0 0 0 0 θ` while
   $1 + 1 \cdot R_2 = 3/2 \neq 0$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2504_16599.exists_spatiallyCoherent_erratum_counterexample` in
   `Papers/arxiv_2504_16599/Identical.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2504_16599.spatiallyCoherent_equilibrium_iff_of_R2_lt_one` proves that when
   $R_2 < 1$, spatial-cluster phase equilibrium holds if and only if
   $K_1 Z_1 + K_2 Z_2 \overline{Z_1} = 0$, and `Papers.arxiv_2504_16599.spatiallyCoherent_aligned_iff`
   proves that this reduces to $K_1 + K_2 R_2 = 0$ under non-vanishing first moment $R_1 > 0$ and
   phase alignment $Z_2 \overline{Z_1} = R_2 Z_1$.

---

### 4. Lower Index $n = 1$ in the Poisson-Kernel Product Ansatz

1. **Source location**: Section 4, Eq. (4.4), and Appendix C, Eq. (C.2).
2. **Discrepancy & counterexample**: Both equations print each Poisson factor as
   $1 + \sum_{n=0}^\infty \alpha^n e^{i n \phi} + \mathrm{c.c.}$ Starting the sum at $n = 0$ adds
   $\alpha^0 + \overline{\alpha}^0 = 2$ to the constant term $1$, evaluating to $3$ instead of $1$
   at $\alpha = 0$ (and $3^4 = 81$ across the four-factor product, breaking unit normalization).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2504_16599.oaPoisson_zero_index_erratum_counterexample` in
   `Papers/arxiv_2504_16599/ContinuumOA.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2504_16599.hasSum_oaPoissonFactor` and
   `Papers.arxiv_2504_16599.integral_oaProductDensity_eq_one` in
   `Papers/arxiv_2504_16599/ContinuumOA.lean` prove the $n \ge 1$ geometric series expansion
   $1 + \sum_{n=1}^\infty (\alpha^n e^{i n \phi} + \overline{\alpha}^n e^{-i n \phi})$ for
   $\|\alpha\| < 1$ and unit probability normalization over $[0, 2\pi]^4$.

---

### 5. Drift Terms $v_\pm$ in the Appendix C $y$-Mode Ott–Antonsen Amplitude Equations

1. **Source location**: Appendix C, Eqs. (C.3c)–(C.3d).
2. **Discrepancy & counterexample**: Equations (C.3c) and (C.3d) print
   $-i u_+ \alpha_y$ and $-i u_- \beta_y$ for the linear drift terms of $\dot{\alpha}_y$ and
   $\dot{\beta}_y$, whereas the continuity velocity components $v_{y_+}$ and $v_{y_-}$ (Section 4,
   Eqs. (4.2c)–(4.2d)) carry drift $v_+ = v + w$ and $v_- = v - w$ (matching $v \pm w$ in Section 4,
   Eqs. (4.11c)–(4.11d)). Substituting $-i u_+ \alpha_y$ at zero coupling with $\alpha_y = 1$ and
   $u_+ \neq v_+$ leaves a non-vanishing continuity Fourier residual $-i(u_+ - v_+) \neq 0$ on
   harmonic $(0, 0, 1, 0)$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2504_16599.oaVelAlphaY_drift_erratum_counterexample` in
   `Papers/arxiv_2504_16599/ContinuumOA.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2504_16599.oaVelAlphaY` and `Papers.arxiv_2504_16599.oaVelBetaY` use $v_+$
   and $v_-$, and `continuityFourierResidual_unmixed_yPlus`,
   `continuityFourierResidual_unmixed_yMinus`, and
   `continuityFourierResidual_eq_zero_of_unit_torus` in `ContinuumOA.lean` prove vanishing of all
   unmixed and unit-torus continuity residuals.

---

### 6. Nonidentical Sync OA Profile $1/S$ Denominator Scaling and Locked-Submanifold Stationarity

1. **Source location**: Section 4 (*Sync state*), Eqs. (4.6)–(4.7).
2. **Discrepancy & counterexample**:
   - The displayed profile $\alpha_x(u, w) = \mathcal{H}\bigl[\frac{u}{J} +
     \frac{w}{2(K_1 + K_2 S^2)}\bigr]$ (Eq. (4.6)) and residue expression
     $S = \mathcal{H}^*\bigl[i\bigl(\frac{1}{J} + \frac{1}{2(K_1 + K_2 S^2)}\bigr)\bigr]$
     (Eq. (4.7)) omit the factor $S$ in the denominators needed to obtain Eq. (4.8).
     At $(J, K_1, K_2, S) = (20, 2, 0, 1/2)$ and $(u, v, w) = (1, 0, 0)$, the unscaled profile
     does not satisfy $\dot{\alpha}_x = 0$ on the locked core, and the unscaled Lorentzian map does
     not equal $S$.
   - With $1/S$ included, $\dot{\alpha}_x = \dot{\beta}_x = \dot{\alpha}_y = \dot{\beta}_y = 0$ in
     Eqs. (C.3a)–(C.3d) holds on the locked submanifold $|\xi_{x\pm}|, |\xi_{y\pm}| \le 1$ (where
     $\|\alpha_{x,y}\| = \|\beta_{x,y}\| = 1$), whereas when $y$-detunings are unlocked
     ($|\xi_{y\pm}| > 1$ with $w \neq 0$, e.g. $(J, K_1, K_2, S) = (1, 1, 0, 1)$ and
     $(u, v, w) = (0, 2, 1)$), $\dot{\alpha}_x \neq 0$ because unlocked oscillators drift in phase.
3. **Compiling Lean counterexamples**:
   `Papers.arxiv_2504_16599.syncOA_unscaled_erratum_counterexample` and
   `Papers.arxiv_2504_16599.syncOA_unlocked_wing_counterexample` in
   `Papers/arxiv_2504_16599/NonidenticalBranches.lean`.
4. **Sharp amended theorems**:
   `Papers.arxiv_2504_16599.isOAFixedPoint_syncOA`,
   `Papers.arxiv_2504_16599.continuityFourierResidual_syncOA_eq_zero`, and
   `Papers.arxiv_2504_16599.integral_star_syncOAAlphaX_standardLorentzian3DMeasure` in
   `Papers/arxiv_2504_16599/NonidenticalBranches.lean`.

---

### 7. Spatial Thresholds $J > 2$ (Sync) and $J > 4$ (Thin Wave) and Repulsive Thin-Wave Cauchy Width

1. **Source location**: Section 4 (*Sync state*, Eq. (4.8), and *Thin phase wave state*, Eq. (4.9)).
2. **Discrepancy & counterexamples**:
   - **Thresholds $J > 2$ (sync) and $J > 4$ (thin phase wave)**: For unit Lorentzian half-widths
     $\Delta_u = \Delta_v = \Delta_w = 1$, the text states that two sync branches coexist whenever
     $K_2 > K_2^c = J^2 / (J - 2)^2$ (with forward boundary $K_1 = J / (J - 2)$) and that two thin
     phase wave branches coexist whenever $K_2 > 2 J^2 / (J - 4)^2$. Sync self-consistency
     $S^2 = (1 - 2/J) - 1/(K_1 + K_2 S^2) > 0$ requires $J > 2$ (and for $0 < J < 2$ with
     $K_2 \ge J^2 / (J - 2)^2$, e.g. $J = 1, K_2 = 2$, even the cleared quadratic in $S^2$ admits
     no two positive roots for any $K_1 \in \mathbb{R}$); similarly, thin phase wave
     self-consistency $S^2 = (1 - 4/J) - 4/(J + 2 K_1 + 2 K_2 S^2) > 0$ requires $J > 4$ (e.g.
     $J = 2, K_2 = 3$).
   - **Thin-wave Cauchy width when $K_1 + K_2 S^2 < 0$**: The locked-core linear detuning
     $\xi_{x+}(u, v, w)$ has $v$-coefficient $\bigl(\frac{1}{J + 2 K_1 + 2 K_2 S^2} -
     \frac{1}{J}\bigr)\frac{1}{S}$, which is non-positive when $K_1 + K_2 S^2 \ge 0$ (giving Cauchy
     width $\frac{2}{J} + \frac{2}{J + 2 K_1 + 2 K_2 S^2}$), and strictly positive when
     $K_1 + K_2 S^2 < 0$ (giving Cauchy width $\frac{4}{J + 2 K_1 + 2 K_2 S^2}$, e.g. at
     $(J, K_1, K_2, S) = (20, -6, 0, 1)$). In particular, the Figure 4 Bistable-II witness
     $(J, K_1, K_2) = (20, -9, 12)$ (as well as the $J > 8$ forward thin-wave bifurcation) lies in
     the repulsive regime $K_1 + K_2 S^2 < 0$, so `Papers.arxiv_2504_16599.fig4_bistable_II` (in
     `Papers/arxiv_2504_16599/Nonidentical.lean`) verifies the paper's algebraic branch equation
     (Eq. (4.9), `IsNonidenticalThinWaveOrderParam`) rather than fixed points of the true 3D
     Lorentzian OA integral.
3. **Compiling Lean counterexamples**:
   `Papers.arxiv_2504_16599.not_isNonidenticalSyncOrderParam_of_le_two`,
   `Papers.arxiv_2504_16599.sync_branches_le_two_erratum_counterexample`,
   `Papers.arxiv_2504_16599.not_isNonidenticalThinWaveOrderParam_of_le_four`,
   `Papers.arxiv_2504_16599.thinWave_branches_le_four_erratum_counterexample`, and
   `Papers.arxiv_2504_16599.thinWaveOA_repulsive_integral_erratum_counterexample` in
   `Papers/arxiv_2504_16599/NonidenticalBranches.lean`.
4. **Sharp amended theorems**:
   `Papers.arxiv_2504_16599.syncBranch_two_coexist_iff` ($2 < J$),
   `Papers.arxiv_2504_16599.thinWaveBranch_two_coexist_iff` ($4 < J$),
   `Papers.arxiv_2504_16599.integral_star_thinWaveOAAlphaX_standardLorentzian3DMeasure`
   ($K_1 + K_2 S^2 \ge 0$), and `Papers.arxiv_2504_16599.integral_star_thinWaveOAAlphaX_repulsive`
   ($K_1 + K_2 S^2 < 0$) in `Papers/arxiv_2504_16599/NonidenticalBranches.lean`.

---

### 8. Notational & Boundary Conventions

- **Section 2 & Section 3.1**: The text following Eqs. (2.3)–(2.4) prints
  `(S_1^+, S_1^-, T_1^+, T_1^+)` for `(S_1^+, S_1^-, T_1^+, T_1^-)` and verbally redefines
  $S_m^+ := \max(S_m^+, S_m^-)$, $T_m^+ := \max(T_m^+, T_m^-)$. We retain the raw signed complex
  order parameters $W_m^\pm, Z_m^\pm$ and amplitudes $S_m^\pm, T_m^\pm$ required by
  Eqs. (2.2a)–(2.2c), and define `IsThinPhaseWaveOrderParams` and `IsThickPhaseWaveOrderParams`
  symmetrically across chiralities (`Model.lean`, `Bistability.lean`).
- **Appendix B**: The prose specifies $S_i$ distinct at the end of Mixed Type III while Section 4
  defines mixed states as having unequal nonzero order parameters; `IsMixedTypeIOrderParams` and
  `IsMixedTypeIIOrderParams` include $S_1 \neq S_2$ so all seven collective regimes are pairwise
  disjoint (`Model.lean`).
- **Section 4**: Equations (4.11a)–(4.11d) refer to the rotating unit-torus profiles
  $\alpha_{x,0}(t) = e^{-i(u+w)t}, \dots$ as steady-state solutions (`isOASolution_asyncOA` in
  `Nonidentical.lean`), and the strict forward-boundary ordering
  $K_1^{f,\mathrm{thick}} < K_1^{f,\mathrm{thin}} < K_1^{f,\mathrm{sync}}$ holds for $J \neq 8$
  (where the first two coincide, `thinWaveForwardK1_eight`) and $J > 4 + 2\sqrt{2}$ (where the
  second inequality holds, `thinWaveForwardK1_lt_syncForwardK1`, `forward_boundaries_strict_order`).

## Source & Attribution

- **Title**: *A Two-Dimensional Swarmalator Model with Higher-Order Interactions*
- **Author(s)**: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo Carletti, Dibakar Ghosh
- **Copyright**: Copyright © 2025 Md Sayeed Anwar, Gourab Kumar Sar, Timoteo Carletti, Dibakar Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16599 (`arXiv:2504.16599v1`, submitted 2025-04-23, updated 2025-04-24); published in *SIAM Journal on Applied Mathematics* (2025-07-29), DOI: https://doi.org/10.1137/24m1707912
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Mapping

Every formalizable definition, equilibrium construction, linearized spectral calculation,
continuum Ott–Antonsen reduction, Lorentzian self-consistency reduction, and bifurcation boundary
in Sections 1–5 and Appendices A–C of `arXiv:2504.16599v1` is proved under standard Lean axioms
(`0` `sorry`s, `0` open-conjecture assumptions). Purely numerical ODE simulation sweeps (e.g.,
empirically observed gas-like / active unsteady states in Section 3.1 and mixed regimes in
Appendix B where the source explicitly notes analytical stability/bifurcation analysis remains
open) are represented through their exact rainbow order-parameter regime predicates, mean-speed
diagnostic $V$, and mutual-exclusivity / separation theorems relative to all analytical stationary
branches.

| Module | LOC | Scope & Source Correspondence |
|:--- | ---: |:--- |
| `PaperLib/Dynamics/PhaseReduction/OttAntonsen.lean` | 1,365 | General Ott–Antonsen root branch `Dynamics.ottAntonsenRoot`, Cauchy/Lorentzian expectation `Dynamics.lorentzianOrderMap`, quadratic self-consistency, and rational higher-order saddle-node bifurcation calculus (`Dynamics.rationalSelfConsistentRootMinus`, `Dynamics.rationalSelfConsistentRootPlus`) |
| `Papers/arxiv_2504_16599/Model.lean` | 1,465 | Section 2 (Eqs. (2.1a)–(2.4)), Section 3.1 (Eq. (3.1), `meanSpeed`, collective taxonomy), Appendix B (mixed states): vector field, $C^\infty$ smoothness, Fréchet derivatives, torus quotient descent, translation/$\pi$-cluster symmetries, rainbow order-parameter equivalence, and 7 pairwise-disjoint collective state predicates |
| `Papers/arxiv_2504_16599/Identical.lean` | 1,478 | Section 3 intro, 3.2.1, 3.2.2, 3.2.5 (Eqs. (3.5)–(3.7)): co-moving frame reduction, continuum async $[0,2\pi]^3$ linear operator & $J + K_1 < 0$ stability, single/$\pi$-cluster sync Jacobian characteristic polynomial $X^3(X+J)^{2N-2}(X+2(K_1+K_2))^{N-1}$ & transverse stability, and spatially coherent equilibrium + source-discrepancy counterexample |
| `Papers/arxiv_2504_16599/ThinPhaseWaveEquilibria.lean` | 520 | Section 3.2.3 Eq. (3.2): positive/negative chirality thin phase wave equilibria, root-of-unity orthogonality, and exact $(0,1,0,1)$ / $(1,0,1,0)$ rainbow order parameters for $N \ge 3$ |
| `Papers/arxiv_2504_16599/ThinPhaseWaveSpectrum.lean` | 1,288 | Section 3.2.3 Eq. (3.3): Jacobian translation invariance and complex discrete Fourier $3 \times 3$ block diagonalization (`dftBlockDiagMatrix`, `map_charpoly_thinWaveJacCLM`) for $N \ge 3$ |
| `Papers/arxiv_2504_16599/ThinPhaseWave.lean` | 694 | Section 3.2.3 Eqs. (3.3)–(3.4): exact characteristic polynomial for $N \ge 3, N \neq 4$, mode-2 branches $\lambda_{5,6}$, transverse spectral stability equivalence for $N \ge 5$, and compiling $N = 4$ / $N = 3$ counterexamples |
| `Papers/arxiv_2504_16599/Bistability.lean` | 652 | Section 3.2.4 & Appendix A: $M \times M$ torus-grid thick phase wave equilibria, identical spectral bistability equivalences, Figures 5–9 benchmarks, pairwise ($K_2 = 0$) no-bistability theorem, and triple multistability witness |
| `Papers/arxiv_2504_16599/ContinuumOA.lean` | 1,007 | Section 4 intro (Eqs. (4.1)–(4.5)) & Appendix C (Eqs. (C.1)–(C.4)): sum-difference coordinates, Poisson-kernel product ansatz, unit-torus continuity closure, 3D Lorentzian product measure & Cauchy expectations, plus $n = 0$ and $u_+ / v_+$ counterexamples |
| `Papers/arxiv_2504_16599/NonidenticalBranches.lean` | 1,256 | Section 4 (Eqs. (4.6)–(4.10)) & Appendix B: sync ($J > 2$), thin phase wave ($J > 4$), and thick phase wave OA fixed points, 3D Lorentzian self-consistency, explicit branch formulas, coexistence/uniqueness theorems, and Eqs. (4.6)–(4.7) & $J \le 2, 4$ counterexamples |
| `Papers/arxiv_2504_16599/Nonidentical.lean` | 774 | Section 4 (Eqs. (4.11a)–(4.11d) async stability, Figure 4) & Appendix B (Figure 10): rotating async OA trajectories, $K_2$-independent first-order perturbation, Volterra mode decay $J + K_1 < 8$, forward-boundary ordering, Figure 4 Bistable-I/II/III theorem at $(J, K_2) = (20, 12)$, Figure 10 benchmarks at $(J, K_2) = (15, 10)$, and mixed-state separation |
| `Papers/arxiv_2504_16599.lean` | 115 | Top-level umbrella re-exporting all 9 paper modules |
