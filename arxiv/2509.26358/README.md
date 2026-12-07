# HANN: Homotopy Auxiliary Neural Network for Solving Nonlinear Algebraic Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, neural-network approximation guarantees, iterative refinement semantics, and algebraic/transcendental/time-varying benchmark systems from:

- **Authors**: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang
- **Title**: *HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations*
- **Preprint**: `arXiv:2509.26358v2` (arXiv `math.NA`, 2025)

## Formalization Notes

Two typographical discrepancies in the compiled source (`arXiv:2509.26358v2`) affect the stated formulas when taken verbatim; both are formalized with machine-checked counterexamples and adjusted formulations in `Papers/arxiv_2509_26358/`.

### 1. Sign of the Homotopy Perturbation Term in Section 2, Equation (2)

- **Location**: Section 2, Equation (2) vs. Subsection 3.1, Equation (5) (with $\gamma = 0.01$), and Subsection 3.2.1, unnumbered homotopy display equation following Equation (6).
- **Note**: Equation (2) defines
  $$H(\mathbf{x}, t) := t F(\mathbf{x}) + \gamma (t - 1)\bigl(F(\mathbf{x}) - F(\mathbf{x}_0)\bigr),$$
  whereas the benchmark instantiations in Section 3 (Equation (5) in Subsection 3.1 and the unnumbered homotopy display equation following Equation (6) in Subsection 3.2.1) write $+\gamma(1 - t)(F(\mathbf{x}) - F(\mathbf{x}_0))$ and select $\gamma = 0.01 > 0$. With $\gamma(t - 1)$ and any $\gamma > 0$, the scalar coefficient $t + \gamma(t - 1)$ vanishes at the interior parameter value
  $$t_* = \frac{\gamma}{1 + \gamma} \in (0, 1).$$
  At $t = t_*$, $H(\mathbf{x}, t_*) = t_* F(\mathbf{x}_0)$ is independent of $\mathbf{x}$, so $D_x H(\mathbf{x}, t_*) = 0$ (violating nonsingularity of $D_x H$ in Theorem 1) and $H(\mathbf{x}, t_*) = 0$ has no solution whenever $F(\mathbf{x}_0) \ne 0$.
- **Lean counterexamples and repair** (`Papers/arxiv_2509_26358/Methods.lean`):
  - `hannHomotopy_singular_at_crit`: proves that for any $\gamma > 0$, at $t_* = \gamma / (1 + \gamma) \in (0, 1)$, `jacobianX (hannHomotopy F x₀ γ) x t_* = 0` and `hannHomotopy F x₀ γ (x, t_*) = (γ / (1 + γ)) • F x₀`.
  - `singleEqSys_hannHomotopy_counterexample_at_point_zero_one`: concrete counterexample on the Section 3.1 benchmark at $x_0 = -15$ and $\gamma = 0.01$ (`t_* = 1/101`), proving `jacobianX ... = 0` and `∀ x, hannHomotopy singleEqSys (-15) 0.01 (x, 1/101) ≠ 0`.
  - **Formalization**: Replacing $\gamma(t - 1)$ by $\gamma(1 - t)$ (`hannPosHomotopy`, matching Section 3), or taking $\gamma < 0$ in `hannHomotopy`, keeps the scalar factor $t + \gamma(1 - t) > 0$ throughout $[0, 1]$ (`pos_add_mul_one_sub_of_pos`, `forall_mem_Icc_hannScale_ne_zero_iff`, `exists_contDiffOn_hannPosHomotopy_zero`).

### 2. Exponent of $x_4(t)$ in the Fourth Equation of Subsection 3.4, Equation (10)

- **Location**: Subsection 3.4, Equation (10) (fourth equation $f_4$) vs. Equation (11) and the subsequent discussion of $x^*(0)$.
- **Note**: Equation (10) prints the fourth equation of the four-variable time-varying system on $t \in [0, 10]$ as
  $$f_4 := x_1^2(t) - x_2^2(t) + x_3(t) + x_4^2(t) - t = 0,$$
  while Equation (11) states that the exact closed-form solution on $t \in [0, 10]$ is
  $$x_1^*(t) = \exp\!\left(\frac{1}{t+1}\right),\quad x_2^*(t) = \sin t,\quad x_3^*(t) = 2 - \exp\!\left(\frac{2}{t+1}\right) + \sin^2 t,\quad x_4^*(t) = t - 2,$$
  and that $x^*(0)$ is obtained by solving Equation (10) at $t = 0$. Substituting $(x_1^*, x_2^*, x_3^*, x_4^*)$ into Equation (10) gives $f_1 = f_2 = f_3 = 0$ identically, whereas
  $$f_4(x^*(t), t) = (t - 2)^2 + 2 - t = (t - 2)(t - 3),$$
  which is nonzero for all $t \in [0, 10] \setminus \{2, 3\}$ (in particular $f_4(x^*(0), 0) = 6 \ne 0$). Moreover, the first three equations force $x_1^2(t) - x_2^2(t) + x_3(t) = 2$, so $f_4 = 0$ requires $x_4^2(t) = t - 2$, which has no real solution for any $t \in [0, 2)$ (including $t = 0$).
- **Lean counterexamples and repairs** (`Papers/arxiv_2509_26358/HighDimAndTimeVarying.lean`):
  - `timeVaryingSysPaper_claimedSol_eq`, `timeVaryingSysPaper_claimedSol_ne_zero`, and `timeVaryingSysPaper_claimedSol_zero_ne_zero`: prove that `(timeVaryingSysPaper t (timeVaryingClaimedSol t)).ofLp 3 = (t - 2) * (t - 3)` and `timeVaryingSysPaper t (timeVaryingClaimedSol t) ≠ 0` for all $t \notin \{2, 3\}$ (including $t = 0$).
  - `not_exists_timeVaryingSysPaper_sol_of_lt_two` and `not_exists_timeVaryingSysPaper_sol_at_zero`: prove that for every $t < 2$ ($t \ne -1$), including $t = 0$, there is no real vector $x \in \mathbb{R}^4$ with $x_1 > 0$ satisfying `timeVaryingSysPaper t x = 0`.
  - **Repair A (linear $x_4(t)$ term, matching the cited benchmark literature)**: Replacing $x_4^2(t)$ with $x_4(t)$ in $f_4$ (`timeVaryingSysLinear`) makes `timeVaryingClaimedSol t` the unique solution with $x_1 > 0$ for every $t > -1$, hence for all $t \in [0, 10]$ (`timeVaryingSysLinear_eq_zero_iff`, `timeVaryingTotalLoss_linear_claimedSol_eq_zero`).
  - **Repair B (restricting $t \in [2, 10]$ with quadratic $x_4^2(t)$)**: Retaining $x_4^2(t)$ on $t \in [2, 10]$ yields the two real solution branches $x_4(t) = \pm\sqrt{t - 2}$ (`timeVaryingSysPaper_eq_zero_iff_of_two_le`).

## Source & Attribution

- **Title**: *HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations*
- **Author(s)**: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang
- **Copyright**: Copyright © 2025 Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26358 (`arXiv:2509.26358v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**: All definitions, equations, theoretical theorems, algorithms, and benchmark systems in Sections 2 and 3 of `arXiv:2509.26358v2` are formalized and proved, including:
  - the Krantz–Parks global implicit homotopy continuation theorem (`Theorem 1`) in Banach and Euclidean settings, specialized to the HANN homotopy models;
  - feedforward neural-network parameterization (`HANN-1`), initial-condition and collocation mean-squared losses, equivalence with PINN loss, and logistic-sigmoid universal approximation consistency;
  - the iterative refinement state machine (`HANN-2`), iteration count bounds, patience early stopping (`numL > 10`), and monotone residual dominance over `HANN-1`;
  - exact root-counting, isolation, simplicity, contraction, positive equilibrium existence, and closed-form solution characterizations for all six benchmark systems in Section 3.
- **Empirical training runs**: Numerical optimizer trajectories (L-BFGS / Adam floating-point training runs, wall-clock timings, and seed-dependent empirical residual tables in Tables 1–8) are empirical experiments rather than mathematical theorems and are outside the scope of deductive proof.
- **Source discrepancies**: Two sign/exponent discrepancies in `arXiv:2509.26358v2` (in Section 2, Equation (2) and Subsection 3.4, Equation (10)) are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2509_26358` and are re-exported by `Papers/arxiv_2509_26358.lean`:

- `Papers/arxiv_2509_26358/Methods.lean`:
  - Hyperrectangle search domains (`boxDomain`, `isCompact_boxDomain`, `nonempty_boxDomain_iff`) and $\ell^1$ system residual norm (`systemResidual`, `norm_le_systemResidual`, `systemResidual_le_sqrt_mul_norm`).
  - Auxiliary homotopy models (`hannHomotopy`, `hannPosHomotopy`, `hannScale`), sign-convention characterization (`forall_mem_Icc_hannScale_ne_zero_iff`), singularity witness (`hannHomotopy_singular_at_crit`, `singleEqSys_hannHomotopy_counterexample_at_point_zero_one`), global continuation (`exists_contDiffOn_homotopy_zero`, `exists_contDiffOn_hannPosHomotopy_zero`), and intended-domain non-vacuity witness (`exists_singleEq_hannHomotopy_th_im_witness`).
- `Papers/arxiv_2509_26358/NeuralSolver.lean`:
  - Feedforward network realization (`hannRealize`, `continuous_hannRealize`, `contDiff_hannRealize`, `hannRealize_two_layer`), initial/collocation losses (`hannInitialLoss`, `hannCollocationLoss`, `hannLoss`, `hannLoss_eq_pinnLoss`), and universal approximation theorems (`exists_hann_net_loss_and_residual_lt`, `exists_hann_net_of_homotopy_continuation`).
  - Iterative refinement state machine (`Hann2State`, `hann2InitState`, `hann2Step`, `hann2Run`), termination bounds (`hann2Run_numT_le`, `hann2Run_numT_lt_of_early_break`), and accuracy dominance (`hann2Run_spec_of_first_stage_le`).
- `Papers/arxiv_2509_26358/LowDimBenchmarks.lean`:
  - Subsection 3.1 scalar equation $1/x - \sin x + 1 = 0$ on $(-40, 0)$ (`singleEqF`, `ncard_singleEq_solutions_eq_thirteen`, `deriv_singleEqF_ne_zero_of_root`, `isolated_singleEqF_of_root`).
  - Subsection 3.2.1 two-variable absolute-value system (`absValueSys`, `ncard_absValueSys_solutions_eq_two`, `dist_absSolPos_eq_dist_absSolNeg_of_diag`, `not_differentiableAt_absValueSys_snd_of_diag`).
  - Subsection 3.2.2 two-variable inverse-kinematics trigonometric system (`trigKinematicsSys`, `trigKinematicsSys_periodic_diag`, `ncard_trigKinematicsSys_in_box_eq_five`, `infinite_trigKinematicsSys_solutions`).
- `Papers/arxiv_2509_26358/HighDimAndTimeVarying.lean`:
  - Subsection 3.3.1 ten-variable cubic interval arithmetic system (`intervalArithSys`, `contractingWith_intervalArithFixedMap_halfBox`, `exists_unique_intervalArithSys_in_halfBox`, `exists_intervalArithSys_in_domain`).
  - Subsection 3.3.2 ten-variable combustion chemistry system (`combustionSys`, `combustionScale`, `combustionScaledSys`, `exists_pos_combustionSys_solution`).
  - Subsection 3.4 four-variable time-varying nonlinear system (`timeVaryingSysPaper`, `timeVaryingClaimedSol`, `timeVaryingSysPaper_claimedSol_ne_zero`, `not_exists_timeVaryingSysPaper_sol_of_lt_two`, `timeVaryingSysLinear_eq_zero_iff`, `timeVaryingSysPaper_eq_zero_iff_of_two_le`, `timeVaryingTotalLoss_eq_zero_iff`).
- Reusable library dependency (`PaperLib/NumericalAnalysis/NonlinearEquations/HomotopyContinuation.lean`):
  - Banach-space and Euclidean Krantz–Parks global implicit homotopy continuation theorem, Davidenko differential identities, Newton homotopy continuation, and hypothesis-sharpness counterexamples.
