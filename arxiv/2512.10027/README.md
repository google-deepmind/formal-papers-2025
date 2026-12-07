# A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social Phenomena

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2512.10027v1` in `namespace Papers.arxiv_2512_10027`, verified
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement refinements, implicit regularity/non-vanishing hypotheses, and
typographical notes encountered while formalizing Yassin Bahid, Eduardo Corona, Nancy Rodriguez,
*"A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social Phenomena"*
(`arXiv:2512.10027v1`, `main.tex`). Each item cites the exact
compiled location in `arXiv:2512.10027v1` together with the corresponding Lean theorems and witness
constructions in `namespace Papers.arxiv_2512_10027`.

---

### 1. Nonsingularity of Dirac Transition Maps for $L^1$-Valued Solutions (`arXiv:2512.10027v1`, Section 2.3 Theorem 1 & Section 3)

- **Location**: Section 2.3, Theorem 1 (`main.tex` lines 202–217), Section 3
  (`main.tex` lines 219–222 and Proposition 1, lines 242–278), and
  Appendix A (`main.tex` lines 947–1050).
- **Observation**: Theorem 1 states existence and uniqueness of a non-negative unit-mass solution in
  $C^1([0, T]; (L^1(D_i))_{i=1}^n)$ assuming measurable non-negative transition kernels $T_{ij}^k$
  satisfying unit transition mass $\sum_{k=1}^n \int_{D_k} T_{ij}^k(x, y, u)\,du = 1$ and bounded
  non-negative encounter rates $\eta_{ij}$. Appendix A treats $T_{ij}^k(x, y, u)\,du$ as an unsigned
  Lebesgue density, whereas Section 3 specializes $T_{ij}^k(x, y, \cdot) = \delta_{\phi_{ij}^k(x, y)}$.
  For singular Dirac kernels, a deterministic transition map $\phi_{ij}^k : D_i \times D_j \to D_k$
  maps $L^1(D_i) \times L^1(D_j)$ into $L^1(D_k)$ (rather than into singular Borel measures with point
  atoms) only when $\phi_{ij}^k$ is nonsingular with respect to restricted Lebesgue measure, i.e.,
  preimages of Lebesgue-null subsets of $D_k$ have product Lebesgue measure zero
  (`MeasureTheory.QuasiMeasurePreserving`).
- **Formalization and witness**:
  - For genuine Lebesgue-density transition kernels $T_{ij}^k(x, y, u)$, Theorem 1 holds
    unconditionally as stated (`existsUnique_kinetic_solution_Icc` and
    `existsUnique_kinetic_solution_Ici` in `WellPosedness.lean`).
  - For routed Dirac-delta transition kernels, Theorem 1 holds whenever each transition map satisfies
    `QuasiMeasurePreserving` (`existsUnique_dirac_kinetic_solution_Icc` and
    `existsUnique_dirac_kinetic_solution_Ici` in `DiracEvolution.lean`). All four social transition
    families of Table 1 (`phiLeft`, `phiRight`, `phiAway`, `phiToward`) satisfy
    `QuasiMeasurePreserving` unconditionally across all $\gamma \in [0, 1]$
    (`quasiMeasurePreserving_phiLeft`, `quasiMeasurePreserving_phiRight`,
    `quasiMeasurePreserving_phiAway`, `quasiMeasurePreserving_phiToward` in `SocialPushforward.lean`).
  - Conversely, for the constant map $\phi(x, y) = 1/2$ on $D_0 = [0, 1]$, Proposition 1's unit-mass
    condition $\int_{[0, 1]} d\delta_{1/2}(u) = 1$ holds everywhere, yet `QuasiMeasurePreserving`
    fails (`not_quasiMeasurePreserving_const_half`) and no continuous $L^1([0, 1])$-valued weak
    solution exists on $[0, T]$ ($T > 0$) from smooth constant initial data $f_0 \equiv 1$
    (`unitConstInitialState`) under constant encounter rate $\eta \equiv 1$
    (`not_exists_L1_weak_solution_const_half_dirac` in `SocialPushforward.lean`).

---

### 2. Transition-Rate Labels, Boundary Expressions, and Two-Subsystem Pairing (`arXiv:2512.10027v1`, Section 3.1, Table 1, Section 5.1 & Section 5.3 Table 3)

- **Location**: Section 3.1 (`main.tex` lines 333–355), Table 1 (lines 363–382),
  Section 5.1 (Equation (9), line 677), and Section 5.3 Table 3 (lines 902 and 908).
- **Observation**:
  1. In the prose headings of Examples 3 and 4 in Section 3.1 (lines 333 and 344), the symbols
     $\phi_T$ and $\phi_A$ are interchanged relative to Table 1, Figures 3–4, Section 5, and
     Appendix B. In addition, line 354 writes $\phi_A(1, y) = \gamma(1 - a)(1 - y)$ at $x = 1 > a$:
     evaluating Example 4's displayed attractive branch $x - \gamma(x - a)y$ (printed under the
     transposed symbol $\phi_A$ at lines 347–351) at $x = 1 > a$ gives $1 - \gamma(1 - a)y$
     (`phiToward_one_of_lt` in `TransitionRates.lean`), while substituting $x = 1 > a$ into the
     repulsive formula $x + \gamma(1 - x)(1 - y)$ gives $1$ (`phiAway_one_left_of_lt`).
  2. In Section 5.1 (Equation (9), line 677), the second equation writes
     $\delta_{\phi_{21}^2(x, y) - u} f_1(t, x) f_2(t, y)\,dx\,dy$ in the $\partial_t f_2$ gain
     integral instead of $\delta_{\phi_{21}^2(x, y) - u} f_2(t, x) f_1(t, y)\,dx\,dy$ (the
     $(h, k, i) = (2, 1, 2)$ specialization of Equation (1), needed for positivity and
     the mirror reflection symmetry $f_2(t, u) = f_1(t, 1 - u)$ discussed on lines 682–683).
  3. In Section 5.3 Table 3, row 2 (line 902) writes
     $\phi_{34}^1(x, y) = x + 0.5(1 - x)(1 - y) - u$, including the $-u$ argument from
     $\delta(\phi_{34}^1(x, y) - u)$ inside the definition of $\phi_{34}^1$; row 5 (line 908)
     describes $\phi_{41}^4$ in prose as moving microstates "away from $0.5$" while displaying the
     attractive formula $\phi_T(0.3, 0.5)$ moving microstates toward $0.5$.
- **Formalization**: Following Table 1, Section 5, and Appendix B consistently, `phiAway` denotes the
  repulsive away-from-$a$ rule and `phiToward` denotes the attractive toward-$a$ rule
  (`TransitionRates.lean`). In `SubsystemModels.lean`, `twoDynamicPhi` pairs $(h, k) = (1, 0)$ (i.e.
  $(2, 1)$ in $1$-based indexing) with $f_2(t, x) f_1(t, y)$ (`twoDynamicSubsystem_mirror_symmetry`),
  and `fiveSubPhi` formalizes $\phi_{34}^1$ as `phiRight (1 / 2)` and $\phi_{41}^4$ as
  `phiToward (3 / 10) (1 / 2)`.

---

### 3. Non-Vanishing Outflow Denominator in MPCM Mass Conservation (`arXiv:2512.10027v1`, Section 4.2 Proposition 2)

- **Location**: Section 4.2, Equation (7) and Proposition 2 (`main.tex` lines 422–461).
- **Observation**: The MPCM rescaling factor $C(\{a_{ij}\}) = A / B$ divides the discrete gain sum
  $A$ (`mpcmNumerator`) by the weighted discrete loss sum
  $B = \sum_{i=1}^n \sum_{j=0}^N a_{ij} w_{ij} \sum_{l=1}^n \sum_{q=0}^N M_{ijlq} a_{lq}$
  (`mpcmDenominator`). Proposition 2's telescoping cancellation $B \cdot (A / B) = A$ requires
  $B \neq 0$. Because high-order Lagrange basis weights $w_{ij} = \int_{D_i} B_{ij}(u)\,du$ can be
  negative, non-constant positive encounter rates can produce $B = 0$ while $A > 0$ even on smooth
  non-negative unit-mass densities.
- **Formalization and witness**:
  - Proposition 2 (`sum_mpcmRHS_mul_weight_eq_zero`, `hasDerivAt_discreteMass_mpcm_eq_zero`,
    `discreteMass_mpcm_eq_initial`, and `integral_reconstructDensity_mpcm_eq_initial` in
    `CollocationScheme.lean`) includes the explicit hypothesis `mpcmDenominator ≠ 0`.
  - In `StochasticComparison.lean`, `mpcmDenominator_ne_zero_of_const_eta` proves $B \neq 0$
    unconditionally for spatially constant positive encounter rates and non-zero total mass, and
    `mpcmDenominator_pos_of_pos_weights` proves $B > 0$ whenever quadrature weights and active losses
    are positive.
  - Conversely, on $D_0 = [0, 1]$ with quadratic Lagrange nodes $\{0, 3/4, 1\}$ ($N = 2$, where
    $w_2 = -1/6$ by `collocWeight_denomCounter`), smooth non-negative unit-mass initial density
    $f_0(u) = 3u^2$ (`reconstructDensity_denomCounter`, `discreteMass_denomCounter`), and smooth
    strictly positive encounter rate $\eta(x, y) = 1 + 32(x - 3/4)^2 \in [1, 19]$
    (`denomCounterEta`), one has `mpcmDenominator = 0` (`mpcmDenominator_denomCounter_eq_zero`) while
    `mpcmNumerator = 11/5` (`mpcmNumerator_denomCounter_eq_eleven_fifths`), so no scalar factor
    $c \in \mathbb{R}$ preserves discrete mass at that state
    (`no_correctionFactor_preserves_mass_at_denomCounter` and `sum_mpcmRHS_denomCounter_ne_zero`).

---

### 4. Exact Coupled Moment and Variance ODEs vs. Intermediate Displays (`arXiv:2512.10027v1`, Appendix B)

- **Location**: Appendix B (Equations (12)–(15), `main.tex` lines 1052–1097).
- **Observation**: All qualitative large-time asymptotic conclusions of Appendix B hold unconditionally
  across $\gamma \in (0, 1]$, whereas the intermediate differential equations displayed in
  Equations (12)–(15) omit quadratic or cross-population coupling terms when
  passing from bilinear integrals over $(x, y)$ to moment expressions:
  1. For $\phi_L(\gamma)$ (Equation (12)), $m_1'(t) = -\gamma m_1(t)^2$ (`firstMoment_phiLeft_eq_Ici`
     gives $m_1(t) = \frac{m_1(0)}{1 + \gamma m_1(0) t}$), while the exact variance ODE on unit-mass
     solutions is $\frac{d}{dt}\mathrm{Var}(f) = -2\gamma m_1 \mathrm{Var}(f) + \gamma^2 m_2^2$ rather
     than $-2\gamma m_1 \mathrm{Var}(f)$.
  2. For $\phi_R(\gamma)$ (Equation (13)), $m_1'(t) = \gamma(1 - m_1(t))^2$ yields the Riccati
     trajectory $1 - m_1(t) = \frac{1 - m_1(0)}{1 + \gamma(1 - m_1(0))t}$, and the exact variance ODE
     at unit mass is
     $\frac{d}{dt}\mathrm{Var}(f) = -2\gamma(1 - m_1)\mathrm{Var}(f)
     + \gamma^2\bigl(\int_{[0, 1]} (1 - u)^2 f(u)\,du\bigr)^2$ rather than
     $-2\gamma m_1 \mathrm{Var}(f)$.
  3. For $\phi_T(\gamma, a)$ (Equation (14)), the upper and lower threshold deviations
     $d_+(t) = \int_{[0, 1]} \max(u - a, 0)f(t, u)\,du$ (`upperThresholdDev`) and
     $d_-(t) = \int_{[0, 1]} \max(a - u, 0)f(t, u)\,du$ (`lowerThresholdDev`) satisfy the coupled
     ODEs $d_+'(t) = -\gamma m_1(t) d_+(t)$ and $d_-'(t) = -\gamma(1 - m_1(t)) d_-(t)$ (with
     $d_+(t) d_-(t) = d_+(0) d_-(0) e^{-\gamma t}$, `thresholdDev_mul_phiToward_eq_Ici`), giving
     $m_1'(t) = -\gamma m_1(t) d_+(t) + \gamma(1 - m_1(t)) d_-(t)$ rather than
     $m_1' = -\gamma(m_1 - a)^2$.
  4. For $\phi_A(\gamma, a)$ (Equation (15)), subpopulation masses $m_0^L, m_0^R$ on $[0, a]$
     and $(a, 1]$ are conserved (`subpopMass_phiAway_eq_initial_Ici`), and the subpopulation first
     moments satisfy $(m_1^L)'(t) = -\gamma m_1^L(t) m_1(t)$ and
     $(m_1^R)'(t) = \gamma(m_0^R(t) - m_1^R(t))(1 - m_1(t))$ rather than the uncoupled pair
     $-\gamma(m_1^L)^2$ and $\gamma(1 - m_1^R)^2$.
- **Formalization and witnesses**: `AsymptoticMoments.lean` proves the exact moment/variance ODEs
  (`hasDerivWithinAt_kineticVariance_phiLeft`, `hasDerivWithinAt_kineticVariance_phiRight`,
  `hasDerivWithinAt_upperThresholdDev_phiToward`, `hasDerivWithinAt_lowerThresholdDev_phiToward`,
  `hasDerivWithinAt_firstMoment_phiToward`, `hasDerivWithinAt_leftSubpopMoment_one_phiAway`,
  `hasDerivWithinAt_rightSubpopMoment_one_phiAway`), the unconditional $t \to \infty$ limits
  (`tendsto_moments_phiLeft_atTop`, `tendsto_moments_phiRight_atTop`,
  `tendsto_moments_phiToward_atTop`, `tendsto_subpopMoments_phiAway_atTop`), and smooth-density
  initial-derivative witnesses on $f_0 \equiv 1$ (`phiLeft_variance_deriv_ne_truncated`,
  `phiRight_variance_deriv_ne_truncated`, `phiToward_firstMoment_deriv_ne_uncoupled`,
  `phiAway_subpopMoment_deriv_ne_uncoupled`).

---

### 5. Gradient Norm and Jacobian Weight $(1 - \gamma y)^{-1}$ in Collocation Coefficient Evaluation (`arXiv:2512.10027v1`, Appendix G)

- **Location**: Appendix G (`main.tex` lines 1524–1546).
- **Observation**: In the worked reduction of the two-dimensional Dirac gain coefficient for
  $\phi_L(x, y) = x - \gamma x y$, lines 1543–1544 write
  $|\nabla(x - \gamma x y - u)| = \sqrt{(x - \gamma)^2 + \gamma^2}$ instead of
  $\sqrt{(1 - \gamma y)^2 + (-\gamma x)^2}$, and lines 1543–1545 parameterize the level curve
  $x = x_j / (1 - \gamma y)$ by $y \in [0, \min(1, (1 - x_j)/\gamma)]$ without multiplying by the
  horizontal Jacobian factor $|\partial_x \phi_L(x, y)|^{-1} = (1 - \gamma y)^{-1}$ (which arises when
  converting arc-length weight $|\nabla \phi_L|^{-1}\,ds = |\nabla \phi_L|^{-1}\sqrt{1 + (dx/dy)^2}\,dy
  = (1 - \gamma y)^{-1}\,dy$).
- **Formalization and witness**:
  - In `TransitionRates.lean` and `SocialPushforward.lean`, `hasFDerivAt_phiLeft` and
    `phiLeftGradNormSq_ne_paperFormula` establish the exact Euclidean gradient norm, while
    `setIntegral_phiLeft_pullback`, `diracGain_phiLeft_ae_eq_repairedPhiLeftGainCoeff`, and
    `integral_repairedPhiLeftGainCoeff_const_one` prove the exact Jacobian-weighted reduction
    `repairedPhiLeftGainCoeff` carrying $(1 - \gamma y)^{-1}$ and verify unit mass preservation.
  - Conversely, integrating the unweighted line-1545 expression (`paperUnweightedPhiLeftGainCoeff`)
    for constant unit encounter rate $\eta \equiv 1$ and degree-$0$ Lagrange basis $B_0 \equiv 1$ on
    $[0, 1]$ yields total mass $1 - \gamma / 2 \neq 1$ for every $\gamma \in (0, 1)$
    (`integral_paperUnweightedPhiLeftGainCoeff_const_eq`,
    `integral_paperUnweightedPhiLeftGainCoeff_const_ne_one`, and $3/4 \neq 1$ at $\gamma = 1/2$ in
    `integral_paperUnweightedPhiLeftGainCoeff_half_eq`).

## Source & Attribution

- **Title**: *A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social Phenomena*
- **Author(s)**: Yassin Bahid, Eduardo Corona, Nancy Rodriguez
- **Copyright**: Copyright © 2025 Yassin Bahid, Eduardo Corona, Nancy Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10027 (`arXiv:2512.10027v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the continuous kinetic theory, Dirac-delta social transition kernels,
Mass-Preserving Collocation Method (MPCM), moment asymptotics, multi-subsystem social networks, and
stochastic/hybrid simulation algorithms of `arXiv:2512.10027v1`:

- **Continuous kinetic systems and global well-posedness (Section 2 & Appendix A)**: Multi-subsystem
  integro-differential kinetic systems on measurable microstate domains $D_i \subseteq \mathbb{R}$,
  modeled on `KineticSpace n D = PiLp 1 (fun i ↦ MeasureTheory.Lp ℝ 1 (volume.restrict (D i)))`.
  Theorem 1 is proved on both finite horizons $[0, T]$ and $[0, \infty)$ for
  Lebesgue-density transition kernels (`existsUnique_kinetic_solution_Icc`,
  `existsUnique_kinetic_solution_Ici`) and for nonsingular routed Dirac-delta transition kernels
  (`existsUnique_dirac_kinetic_solution_Icc`, `existsUnique_dirac_kinetic_solution_Ici`) via
  Banach fixed-point iteration on short intervals, positivity invariance of the non-negative unit-mass
  slice, $C^1$ mild-to-classical regularity, and global continuation.
- **Social transition rates and coarea coefficient reduction (Section 3, Table 1 & Appendix G)**:
  Measure-theoretic Dirac transition kernels $T_{ij}^k(x, y, \cdot) = \delta_{\phi(x, y)}$,
  Proposition 1 necessary and sufficient image-inclusion criteria
  for unit transition mass, all four parametric transition families (`phiLeft`, `phiRight`,
  `phiAway`, `phiToward`) with unconditional `MeasureTheory.QuasiMeasurePreserving` proofs across
  $\gamma \in [0, 1]$, and the exact Jacobian-weighted pullback integral for collocation tensor
  coefficients (`setIntegral_phiLeft_pullback`, `repairedPhiLeftGainCoeff`).
- **Mass-Preserving Collocation Method (Section 4, Algorithm 1, Proposition 2 & Appendix C)**:
  Lagrange nodal interpolation (`Lagrange.basis`, `Lagrange.interpolate`), standard collocation vs.
  MPCM rescaled outflow ODEs (`mpcmRHS`), Proposition 2 discrete and continuous mass conservation
  (`hasDerivAt_discreteMass_mpcm_eq_zero`, `discreteMass_mpcm_eq_initial`,
  `integral_reconstructDensity_mpcm_eq_initial`), local $C^1$ ODE existence via Picard–Lindelöf
  (`exists_local_mpcm_solution`), standard-collocation mass drift witnesses, $C(\{a_{ij}\}) \to 1$
  consistency bounds, outflow-denominator positivity theorems, and Chebyshev collocation nodes and
  spacetime $L^1$ error metrics.
- **Asymptotic moment and variance analysis (Appendix B)**: Exact weak differentiation and closed or
  comparison ODEs for moments, variances, threshold deviations, and subpopulation moments under
  `phiLeft`, `phiRight`, `phiToward`, and `phiAway`, establishing unconditional $t \to \infty$
  convergence to consensus, threshold concentration, or boundary polarization.
- **Multi-subsystem models and stochastic benchmarks (Section 5 & Appendices D–F)**: One-dynamic and
  two-dynamic subsystem models (Equations (8) and (9)), exact
  $\gamma$-proportional moment velocities, mirror reflection symmetry
  $f_2(t, u) = f_1(t, 1 - u)$ under $(\phi_L(\gamma), \phi_R(\gamma))$, the five-subsystem social
  network of Figure 11 and Table 3 with closed-form mass trajectories and $t \to \infty$ limits, and
  pathwise/expected mass conservation and Poisson mean/variance laws (`ProbabilityTheory.poissonMeasure`)
  for Tau-leaping (Algorithm 2) and the hybrid stochastic–deterministic method (Algorithm 3).

Empirical CPU runtime measurements and rasterized simulation plots in Section 5 and Appendix H are
numerical experiments rather than theorem statements; every mathematical model, numerical algorithm,
convergence metric, symmetry, and analytical mass/moment identity underlying those experiments is
formalized under standard Lean axioms. Statement refinements and typographical notes for
`arXiv:2512.10027v1` are recorded in `## Formalization Notes`.

## Module Guide

| Module | Source Coverage | Key Declarations (`namespace Papers.arxiv_2512_10027`) |
|:--- |:--- |:--- |
| `WellPosednessEngine.lean` | Section 2, Appendix A | `SubsystemL1`, `KineticSpace`, `IsNonnegState`, `subsystemMass`, `totalMass`, `kineticLoss`, `bilinearKineticField`, `existsUnique_bilinear_kinetic_solution_Icc`, `existsUnique_bilinear_kinetic_solution_Ici` |
| `WellPosedness.lean` | Section 2.3 Theorem 1, Appendix A | `kineticGain`, `kineticRHS`, `totalMass_kineticRHS_eq_zero`, `existsUnique_kinetic_solution_Icc`, `existsUnique_kinetic_solution_Ici`, `exists_two_subsystem_kinetic_witness` |
| `TransitionRates.lean` | Section 3 Prop. 1, Table 1, Appendix G | `diracTransitionMeasure`, `diracTransitionKernel`, `routedDiracMeasure`, `forall_integral_diracTransitionMeasure_eq_one_iff`, `forall_sum_integral_routedDiracMeasure_eq_one_iff`, `phiLeft`, `phiRight`, `phiAway`, `phiToward`, `setIntegral_phiLeft_pullback`, `repairedPhiLeftGainCoeff` |
| `CollocationScheme.lean` | Section 4 Prop. 2, Alg. 1, Appendix C, Section 5 | `collocBasis`, `reconstructDensity`, `collocWeight`, `discreteMass`, `standardCollocRHS`, `mpcmCorrectionFactor`, `mpcmRHS`, `hasDerivAt_discreteMass_mpcm_eq_zero`, `discreteMass_mpcm_eq_initial`, `integral_reconstructDensity_mpcm_eq_initial`, `exists_local_mpcm_solution`, `abs_mpcmCorrectionFactor_sub_one_le`, `chebyshevNode`, `selfConvergenceMetric`, `stochasticDiffMetric` |
| `DiracEvolution.lean` | Section 2.3 Theorem 1 (Dirac), Section 3 | `diracGain`, `diracKineticRHS`, `totalMass_diracGain`, `existsUnique_dirac_kinetic_solution_Icc`, `existsUnique_dirac_kinetic_solution_Ici`, `hasDerivWithinAt_testPair_dirac`, `hasDerivWithinAt_singleSub_test_dirac` |
| `SocialPushforward.lean` | Section 3.1, Appendix B, Appendix G | `quasiMeasurePreserving_phiLeft`, `quasiMeasurePreserving_phiRight`, `quasiMeasurePreserving_phiAway`, `quasiMeasurePreserving_phiToward`, `existsUnique_singleSub_phiLeft_Ici`, `diracGain_phiLeft_ae_eq_repairedPhiLeftGainCoeff`, `not_exists_L1_weak_solution_const_half_dirac` |
| `AsymptoticMoments.lean` | Appendix B | `firstMoment`, `secondMoment`, `kineticVariance`, `hasDerivWithinAt_kineticVariance_phiLeft`, `tendsto_moments_phiLeft_atTop`, `tendsto_moments_phiRight_atTop`, `tendsto_moments_phiToward_atTop`, `tendsto_subpopMoments_phiAway_atTop` |
| `SubsystemModels.lean` | Sections 5.1 & 5.3, Fig. 11, Table 3, Appendix D | `existsUnique_oneDynamicSubsystem_Ici`, `hasDerivWithinAt_oneDynamicSubsystem_firstMoment`, `existsUnique_twoDynamicSubsystem_Ici`, `twoDynamicSubsystem_mirror_symmetry`, `existsUnique_fiveSubsystemNetwork_Ici`, `fiveSubsystemNetwork_mass_trajectories`, `fiveSubsystemNetwork_mass_tendsto` |
| `StochasticComparison.lean` | Section 4.2, Section 5.2, Appendices E & F (Algs. 2–3) | `mpcmDenominator_ne_zero_of_const_eta`, `mpcmDenominator_pos_of_pos_weights`, `no_correctionFactor_preserves_mass_at_denomCounter`, `variance_ensembleMean_poissonMeasure_pi`, `totalBinParticles_tauLeapStep`, `integral_tauLeapChannelDelta_div_tau`, `sum_hybridStep_at_poissonMean_mul_du` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_10027'
lake exe axioms --root 'Papers'
```
