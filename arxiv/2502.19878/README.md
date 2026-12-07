# Nonlinear Dynamics in Pulse-Modulated Feedback Drug Dosing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexander Medvedev, Anton V. Proskurnikov, and Zhanybai T. Zhusubaliyev**, *"Nonlinear dynamics in pulse-modulated feedback drug dosing"*, `arXiv:2502.19878v1` (2025).

## Formalization Notes

Notes on mathematical statements and formulas in **Alexander Medvedev, Anton V. Proskurnikov, and Zhanybai T. Zhusubaliyev**, *"Nonlinear dynamics in pulse-modulated feedback drug dosing"*, `arXiv:2502.19878v1` (`EMBC25.tex`), identified during Lean 4 formalization. Each item is accompanied by a compiling genuine-carrier counterexample under the paper's standing assumptions together with the corresponding sharp theorem in `namespace Papers.arxiv_2502_19878`.

---

### 1. Hyperbolicity in the 1-Cycle Schur Stability Equivalence (Section III, eq. `(14)`, lines 229–233)

- **Statement in `arXiv:2502.19878v1`**: Section III states without a hyperbolicity exclusion that a 1-cycle $X$ of the firing map $Q$ is orbitally stable if and only if $Q'(X)$ is Schur-stable, $\rho(Q'(X)) < 1$.
- **Mathematical nuance**: While $\rho(Q'(X)) < 1$ is unconditionally necessary and sufficient for local asymptotic stability of the *linearized* map $\delta X \mapsto Q'(X)\,\delta X$ and sufficient for nonlinear local asymptotic and hybrid orbital stability, necessity for the nonlinear firing map requires hyperbolicity (absence of eigenvalues on the unit circle $|\mu| = 1$). At a supercritical flip boundary ($\mu = -1$, $\rho(Q'(X)) = 1$), stabilizing cubic terms render the nonlinear fixed point locally asymptotically stable even though $Q'(X)$ is not Schur-stable.
- **Formalized counterexample & sharp theorems**:
  - Counterexample under smooth **C1–C3** modulation on a 3D Wiener compartmental plant (`0 < a₁ < a₂ < a₃`, `0 < g₁, g₂`): `exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one` (`HyperbolicStability.lean`).
  - Linearized N&S theorem: `isDiscreteLocallyAsymptoticallyStable_linearized_firingMap_iff` (`JacobianAndStability.lean`).
  - Supercritical Lyapunov instability ($1 < \rho(Q'(X))$) and hyperbolic nonlinear N&S equivalence: `not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius`, `isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic`, and `isDiscreteLocallyAsymptoticallyStable_mCycle_iff_of_hyperbolic` (`HyperbolicStability.lean`).

---

### 2. Non-Strictness of `W K` When Both Modulation Slopes Vanish (Section III, eq. `(15)`, lines 239–242)

- **Statement in `arXiv:2502.19878v1`**: From $D < 0$, $J > 0$, and standing condition **C2** ($F$ non-increasing and $\Phi$ non-decreasing on $[0, \infty)$), equation `(15)` writes strict coordinatewise negativity $W K = J F'(\bar y_0) + D \Phi'(\bar y_0) < 0$.
- **Mathematical nuance**: Condition **C2** implies $F'(\bar y_0) \le 0$ and $\Phi'(\bar y_0) \ge 0$, which yields $W K \le 0$ in general. When $F'(\bar y_0) = \Phi'(\bar y_0) = 0$ (for instance for smooth constant modulation or inside a simultaneously saturated flat region of `(19)`–`(20)`), $W K = 0$. Strict coordinatewise negativity $W K < 0$ holds if and only if $(F'(\bar y_0), \Phi'(\bar y_0)) \ne (0, 0)$.
- **Formalized counterexample & sharp theorems**:
  - Smooth **C1–C3** counterexample on `nmbMatrix alphaBar`: `exists_c1_c2_c3_smooth_jacobianWK_eq_zero` (`JacobianAndStability.lean`).
  - General non-positivity and exact strictness characterization: `jacobianWK_nonpos`, `jacobianWK_neg_iff`, and `jacobianWK_neg` (`JacobianAndStability.lean`).

---

### 3. Global Continuity vs. Corner Non-Differentiability of Piecewise-Affine Modulation Laws (Section IV, eqs. `(19)`–`(20)`, line 286)

- **Statement in `arXiv:2502.19878v1`**: Introducing the saturated piecewise-affine modulation functions $\Phi$ and $F$ in `(19)`–`(20)`, Section IV remarks: *"Notice that modulation functions (19), (20) are not continuous, i.e. do not comply with **C1**"* (line 286).
- **Mathematical nuance**: Equations `(19)`–`(20)` coincide globally with the clamped affine functions $\max(\Phi_1, \min(\Phi_2, k_2 \xi + k_1))$ and $\max(F_1, \min(F_2, k_4 \xi + k_3))$, which are everywhere continuous and globally Lipschitz on $\mathbb{R}$ whenever $\Phi_1 \le \Phi_2$ and $F_1 \le F_2$ (so the composite modulations continue to satisfy standing condition **C1**, as well as **C2–C3** on the nominal controller parameters); the discontinuities introduced at the saturation thresholds $\xi = (\Phi_{1,2} - k_1)/k_2$ and $\xi = (F_{1,2} - k_3)/k_4$ occur in the *first derivatives* $\bar\Phi'$ and $\bar F'$ (failure of $C^1$ smoothness), not in $\Phi$ and $F$ themselves.
- **Formalized proofs**:
  - Continuity, global Lipschitz bounds, and **C1–C3** compliance on the nominal NMB controller: `continuous_pwaPhi`, `continuous_pwaF`, `lipschitzWith_pwaPhi`, `lipschitzWith_pwaF`, and `design_modulation_c1_c2_c3` (`ModulationAndSwitching.lean`).
  - Exact non-differentiability at all four saturation corners whenever $k_2 \ne 0$ / $k_4 \ne 0$ and $\Phi_1 < \Phi_2$ / $F_1 < F_2$: `not_differentiableAt_pwaPhi_left_corner`, `not_differentiableAt_pwaPhi_right_corner`, `not_differentiableAt_pwaF_left_corner`, and `not_differentiableAt_pwaF_right_corner` (`ModulationAndSwitching.lean`).

---

### 4. Composite Hill Switching Thresholds and Active Saturation Branches (Section V, lines 385–420)

- **Statement in `arXiv:2502.19878v1`**: Section V writes three-branch piecewise formulas for $\Phi(x_{3,n})$ and $F(x_{3,n})$ with switching concentrations
  $$c_{\mathcal{L},\mathcal{R}}^{\Phi} = c_{50} \left(\frac{100 k_2}{\Phi_{1,2} - k_1} - 1\right)^{1/\gamma}, \qquad c_{\mathcal{L},\mathcal{R}}^{F} = c_{50} \left(\frac{100 k_4}{F_{1,2} - k_3} - 1\right)^{1/\gamma},$$
  listing $F(x_{3,n}) = F_1$ on $0 < x_{3,n} < c_{\mathcal{L}}^F$ and $F(x_{3,n}) = F_2$ on $x_{3,n} > c_{\mathcal{R}}^\Phi$ (line 405, with superscript $\Phi$ instead of $F$ and reversed saturation order).
- **Mathematical nuance**:
  1. Because the Hill map $\varphi(x_3) = 100 C_{50}^\gamma / (C_{50}^\gamma + x_3^\gamma)$ is strictly decreasing on $[0, \infty)$ with range $(0, 100]$ and $k_4 > 0$, the composite amplitude law $F(x_3) = \bar F(\varphi(x_3))$ is *non-increasing* in $x_3$: when upper saturation occurs it equals $F_2$ on $[0, c_{\mathcal{R}}^F]$, transitions through the unsaturated Hill branch on $[c_{\mathcal{R}}^F, c_{\mathcal{L}}^F]$, and approaches $\max(F_1, k_3)$ for large $x_3$.
  2. Each threshold $c_{\mathcal{L},\mathcal{R}}^{\Phi,F}$ defines a positive real saturation root in $(0, \infty)$ only when its radicand is strictly positive. Under the Section V / Fig. 5 (lines 484–485) controller parameters ($\Phi_1 = 5, \Phi_2 = 50, F_1 = 150, F_2 = 400$, $k_1 = 40.87311, k_2 = -9.819844, k_3 = 294.7817, k_4 = 2.45496$), we have $k_1 < \Phi_2$ with $k_2 < 0$ and $k_3 > F_1$ with $k_4 > 0$, so both $c_{\mathcal{L}}^F$ and $c_{\mathcal{R}}^\Phi$ have strictly negative radicands ($(100 k_4)/(F_1 - k_3) - 1 < 0$ and $(100 k_2)/(\Phi_2 - k_1) - 1 < 0$) and neither switching root exists in $(0, \infty)$ (nor is $F_1$ or $\Phi_2$ ever reached on $[0, \infty)$); at $x_3 = 1 \in (0, c_{\mathcal{R}}^F)$, $F(1) = F_2 = 400 \ne F_1$ refutes $F = F_1$ on $0 < x_3 < c_{\mathcal{L}}^F$, and at $x_3 = 20 > c_{\mathcal{L}}^\Phi$, $F(20) \in (F_1, F_2)$ refutes $F = F_2$ on $x_3 > c_{\mathcal{R}}^\Phi$ even above $c_{\mathcal{L}}^\Phi < 20$.
- **Formalized counterexamples & sharp regime theorems**:
  - Exact radicand sign, strict unsaturated bounds, and point counterexamples on the Section V parameters: `switchingRadicand_bif_F_left_neg`, `switchingRadicand_bif_Phi_right_neg`, `bif_F_gt_bifK3_gt_bifF1`, `bif_Phi_lt_bifK1_lt_bifPhi2`, `bif_F_at_one_eq_bifF2`, and `bif_F_at_twenty_mem_Ioo` (`ModulationAndSwitching.lean`).
  - Complete regime characterizations across single-saturation and double-saturation parameter domains: `pwaPhi_hillOutput_single_sat`, `pwaPhi_hillOutput_double_sat`, `pwaF_hillOutput_upper_sat`, and `pwaF_hillOutput_double_sat` (`ModulationAndSwitching.lean`).

## Source & Attribution

- **Title**: *Nonlinear dynamics in pulse-modulated feedback drug dosing*
- **Author(s)**: Alexander Medvedev, Anton V. Proskurnikov, Zhanybai T. Zhusubaliyev
- **Copyright**: Copyright © 2025 Alexander Medvedev, Anton V. Proskurnikov, Zhanybai T. Zhusubaliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19878 (`arXiv:2502.19878v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2502_19878` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

- **Formalized analytical content**: Every mathematical model, standing assumption (**C1–C3**), hybrid/impulsive dynamical equation, closed-form matrix exponential and divided-difference representation, 1-cycle and $m$-cycle fixed-point characterization, Poincaré map Fréchet derivative, sensitivity and negative-feedback sign theorem, Schur and hyperbolic orbital stability criterion, inverse-design piecewise-affine controller synthesis formula, numerical parameter/multiplier enclosure for the nominal and aggressive atracurium neuromuscular blockade (NMB) controllers, and pharmacokinetic-mismatch global boundedness property across Sections II–VI and the Appendix of `arXiv:2502.19878v1`.
- **Empirical/numerical boundary**: Numerical continuation/bifurcation plots and simulated time-series illustrations (Figures 1–9 in Sections IV–VI, including multistability basins and chaotic attractors observed in numerical simulation) are numerical illustrations rather than analytical theorem statements; the exact closed-form switching equations, divided-difference firing map, aggressive controller synthesis, and uniform boundedness under patient PK mismatch underlying Sections V–VI are proved analytically.

## Module Map

| Module | Paper Sections | Principal Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.19878/PlantAndPKPD.lean` | Sec. II, II-A | `wienerMatrix`, Markov identities (`CB = CAB = 0`, `CA²B = g₁ g₂ ≠ 0`), jump $C^1$-smoothness of $y(t) = \varphi(C x(t))$, atracurium PK matrix `nmbMatrix`, Hill PD map `hillOutput` / `nmbHillOutput` and strict negativity of $\varphi'$ on $(0, \infty)$. |
| `Papers/arxiv-2502.19878/ModulationAndSwitching.lean` | Sec. II–V | Composite modulation `compositeModulation`, conditions **C1** (`IsContinuousMonotoneModulation`), **C2** (`IsNegativeFeedbackModulation`), **C3** (`IsBoundedPositiveModulation`), saturated piecewise-affine laws `pwaPhi` / `pwaF` (Lipschitz continuity and corner non-differentiability), and composite Hill switching thresholds `switchingThreshold`. |
| `Papers/arxiv-2502.19878/MatrixExpDividedDiff.lean` | Sec. V, Appendix | Divided-difference bridge lemmas (`dividedDiff_pair_eq`, `dividedDiff_step_recurrence`, `dividedDiff_triple_eq`, `dividedDiff_triple_exp_pos`) on canonical `Lagrange.dividedDiff`, closed-form `exp_smul_wienerMatrix_eq` and `exp_smul_wienerMatrix_dividedDiff`, and Appendix coordinate map `firingMapCoord`. |
| `Papers/arxiv-2502.19878/HybridDynamics.lean` | Sec. III | Discrete firing map `firingMap`, firing instants `firingTimes` ($t_n \to \infty$), hybrid state trajectory `hybridTrajectory` (inter-firing ODE and impulsive right-limit jump), positivity `firingMap_pos`, invariant box and uniform hybrid boundedness under **C3**, and absence of equilibria (`no_equilibrium_firingMap`, `no_continuous_equilibrium`). |
| `Papers/arxiv-2502.19878/PeriodicCycles.lean` | Sec. III | Closed-form 1-cycle state `oneCyclePoint` ($X = \lambda (\mathrm{e}^{-TA} - I)^{-1} B$), coordinate formulas, strict positivity `oneCyclePoint_pos`, existence and uniqueness of the nonnegative 1-cycle under **C1–C3** (`existsUnique_fixedPt_firingMap`), and $m$-cycle predicate `IsMCycle`. |
| `Papers/arxiv-2502.19878/JacobianAndStability.lean` | Sec. III | Sensitivities `jacobianJ` ($J > 0$) and `jacobianD` ($D < 0$ at fixed points), Fréchet derivative `hasFDerivAt_firingMap` ($Q'(X) = A_\Phi + W K C$), negative-feedback sign characterization `jacobianWK_nonpos` / `jacobianWK_neg_iff`, linearized N&S and nonlinear Schur local exponential stability (`isDiscreteLocallyAsymptoticallyStable_firingMap`), uniform inter-firing orbital convergence (`tendsto_hybridTrajectory_uniform_on_Icc`), and $m$-cycle chain-rule Jacobian `mCycleJacobian` (`hasFDerivAt_iterate_firingMap`, `isDiscreteLocallyAsymptoticallyStable_mCycle`). |
| `Papers/arxiv-2502.19878/HyperbolicStability.lean` | Sec. III | Chetaev quadratic Lyapunov instability for $1 < \rho(Q'(X))$ (`not_isDiscreteLyapunovStable_firingMap_of_one_lt_spectralRadius`), hyperbolic 1-cycle and $m$-cycle N&S equivalence (`isDiscreteLocallyAsymptoticallyStable_firingMap_iff_of_hyperbolic`, `isDiscreteLocallyAsymptoticallyStable_mCycle_iff_of_hyperbolic`), and smooth **C1–C3** critical flip counterexample (`exists_c1_c2_c3_smooth_oneCycle_stable_spectralRadius_eq_one`). |
| `Papers/arxiv-2502.19878/ControllerDesign.lean` | Sec. IV–VI | Inverse-design controller synthesis `inverse_design_pwa_oneCycle`, verified interval enclosures for the nominal (`nominalOneCyclePoint_enclosure`, `nominalExactK_enclosure`) and aggressive (`bifExactK_enclosure`) NMB controllers, nominal Schur stability (`nominal_oneCycle_isSchurStable`, `nominal_oneCycle_isDiscreteLocallyAsymptoticallyStable`), three positive real multipliers within $10^{-4}$ of $(0.0003, 0.1863, 0.2288)$ (`nominal_oneCycle_charpoly_pos_multipliers`), and global boundedness under patient PK mismatch (`pk_mismatch_uniform_boundedness`). |
