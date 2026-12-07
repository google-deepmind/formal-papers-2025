# Formalization of `arXiv:2503.01060v1` — Inexact Linearized ADMM for Nonsmooth Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lahcen El Bourkhissi and Ion Necoara, *"Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with nonlinear equality constraints"*, `arXiv:2503.01060v1` (2025-03-02, compiled source `revision1.tex`).

## Source & Attribution

- **Title**: *Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with nonlinear equality constraints*
- **Author(s)**: Lahcen El Bourkhissi, Ion Necoara
- **Copyright**: Copyright © 2025 Lahcen El Bourkhissi, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01060 (`arXiv:2503.01060v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope (Sections 1–4 of `arXiv:2503.01060v1`)**:
  - **Section 1 & Section 2 (`revision1.tex:186–460`)**: Structured two-block problem `min_{x ∈ ℝ^n, y ∈ Y ⊆ ℝ^p} f(x) + g(x) + h(y)` s.t. `F(x) + G y = 0` (`eq1`), linearizations `l_f, l_h, l_F`, KKT and `ε`-KKT points (Definition 1, `firstorder`), constraint qualification (Definition 2, `regularity_def`), KKT necessity for local minima (Lemma 1, `lemma_KKT`, with repaired Jacobian surjectivity), standing smoothness/rank assumption (Assumption 1, `assump2`), compact gradient bounds (`assump_conseq`), Lipschitz constant `L_ψ` of `∇ψ_ρ` (Remark 1, along segments / convex or compact sets), Hausdorff distance and truncated normal cones (Definition 3, `normal1`, `normal2`, Assumption 2 `assum_lips`), Lipschitz normal-cone criteria for smooth manifolds, `ℝ^p`, affine subspaces, and spheres (Lemma 2, `claim1`), Kurdyka–Łojasiewicz (KL) property (Definition 4, `def2`), augmented Lagrangian `L_ρ`, and linearized model `L̄_ρ`.
  - **Section 3 (`revision1.tex:463–550`)**: Inexact Linearized ADMM algorithm (Algorithm 1, `alg1`), bounded-iterate setup (Assumption 3, `assum:bounded_iter`), uniform bounds `β ≤ 2 L_ψ` and `θ ≤ 2 L_h` along segments (Remark 2, `strange_assum`, `bounds_beta_theta`), and relaxed descent variant (Remark 3, `optimal`).
  - **Section 4 (`revision1.tex:556–1285`)**: Asymptotic descent and stationarity (Lemmas 3–7, Theorem 1 `unused_lemma` repaired with continuity of `g` at cluster points, and Lemmas 5–6 repaired with uniform normal-cone transversality), first-order `O(ε⁻²)` iteration complexity (Theorem 2, `main_result`), KL finite-length convergence and improved rates (Lemmas 8–11, Theorem 3 `corollary` with repaired multiplicative constant and finite-termination guard), and finite termination of geometric penalty backtracking (Algorithm 2, `backtracking_alg`, repaired under `1 < ζ₂ ≤ ζ₁` and under `ζ₁ > ζ₂²` / `ζ₁ > ζ₂³` with warm starts and `O(ρ_t)` growth).
- **Out of formalization scope (non-theorem sections)**:
  - **Section 5 (`sec5`, `revision1.tex:1290–1646`)**: Empirical MATLAB simulations comparing iL-ADMM, DAM, and IPOPT on nonlinear model predictive control (SMIB, IPOC, 4T, LT, FFR; Tables 1–3 `tab20`/unlabelled/`tab1`, Figure `fig2` / `smib_results.PNG`) and nonnegative orthogonal matrix factorization on the `Salinas` hyperspectral dataset (Table 4 `tab2`).
  - **Section 6 (`sec6`, `revision1.tex:1654–1657`)**: Qualitative conclusions and future work.
- **Discrepancies & Joint Non-Vacuity**: Eight source statement discrepancies verified by compiling counterexamples are documented in [Formalization Notes](#formalization-notes). Simultaneous satisfiability of all standing, stationarity, asymptotic, and Łojasiewicz (`ν = 1/2`) convergence-rate hypotheses on a nonconvex, nonsmooth constrained problem (`ℝ¹ × ℝ²` with proper subspace `Y = {y | y 0 = 0}`) is verified in `NonVacuityWitness.lean` (`witnessProblem_joint_nonvacuity`).

## Module Map

| File | Mathematical Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2503_01060/Defs.lean) | Problem data `ConstrainedOptProblem`, `PrimalDualSpace`, `LyapunovSpace`, `psiRho`, `augLag`, `linAugLag`, `lyapunovFun`, Defs 1–2, Assumps 1–3, `HasUniformTransversality`, Alg. 1 `IsILADMMSeq`, rate constants |
| [SmoothMajorization.lean](Papers/arxiv_2503_01060/SmoothMajorization.lean) | Compact bounds (`assump_conseq`), gradients of `ψ_ρ`, `psiLipConst` / `lipschitz_gradPsiRho` (Remark 1), quadratic majorization along segments via `Optimization.descent_lemma_of_gradient_lipschitzOn_segment` (Remark 2) |
| [KKTNecessity.lean](Papers/arxiv_2503_01060/KKTNecessity.lean) | KKT necessity under CQ and Jacobian/G surjectivity (Lemma 1 `lemma_KKT`) |
| [LipschitzNormalCones.lean](Papers/arxiv_2503_01060/LipschitzNormalCones.lean) | Regular zero-level manifold normal cones, Lipschitz normal-cone lemmas for manifolds, `ℝ^p`, affine subspaces, spheres (Lemma 2 `claim1`), uniform transversality criteria |
| [AsymptoticConvergence.lean](Papers/arxiv_2503_01060/AsymptoticConvergence.lean) | Primal descent in `x` and `y` (Lemmas 3–4), Step 5 optimality, dual-step bounds (Lemma 5), and Lyapunov decrease (Lemma 6) |
| [SubdiffBounds.lean](Papers/arxiv_2503_01060/SubdiffBounds.lean) | Block decomposition of `∂L_ρ`, compact nonconvex Lipschitz bound for `∇_x ψ_ρ` (`exists_gradXPsiRho_lip_on_compact`), and `∂L_ρ` norm bounds (`subdiff_augLag_bound`, `subdiff_augLag_bound_of_compact`, Lemma 7) |
| [Stationarity.lean](Papers/arxiv_2503_01060/Stationarity.lean) | Relaxed descent (Remark 3), `crit L_ρ` vs. KKT equivalence, Lyapunov lower bound, step-sum bound, vanishing steps, and cluster-point stationarity (Theorem 1) |
| [ComplexityAndBacktracking.lean](Papers/arxiv_2503_01060/ComplexityAndBacktracking.lean) | Explicit `O(ε⁻²)` `ε`-KKT iteration complexity (Theorem 2), Step 4 warm-started backtracking spec `IsBacktrackingSeq`, and finite termination under `ζ₁ ≥ ζ₂` / `ζ₁ > ζ₂²` / `ζ₁ > ζ₂³` (Algorithm 2) |
| [KLFiniteLength.lean](Papers/arxiv_2503_01060/KLFiniteLength.lean) | `∂P` norm bound (Lemma 8), repaired eqs. (35), (37), (38), cluster-set properties via `Optimization.clusterSet*` (Lemma 9), and KL finite-length global convergence (Lemma 10) |
| [KLRates.lean](Papers/arxiv_2503_01060/KLRates.lean) | KL tail bounds (Lemma 11) and finite, linear, and polynomial Łojasiewicz convergence rates (Theorem 3) |
| [ErrataAsymptotic.lean](Papers/arxiv_2503_01060/ErrataAsymptotic.lean) | Compiling counterexamples `ce0Problem`, `ceRProblem`, `ce1Problem`, `ce2Problem` for Lemma 1, Remarks 1–2 (nonconvex compact), Lemmas 5–6, and Theorem 1 |
| [ErrataBacktracking.lean](Papers/arxiv_2503_01060/ErrataBacktracking.lean) | Compiling counterexample `ceBProblem` for Algorithm 2 geometric backtracking when `1 < ζ₁ < ζ₂` |
| [ErrataStepCoupling.lean](Papers/arxiv_2503_01060/ErrataStepCoupling.lean) | Compiling counterexample `ceLProblem` on `Y = S¹` for eq. (36) (`llambda`) |
| [ErrataLyapunovRate.lean](Papers/arxiv_2503_01060/ErrataLyapunovRate.lean) | Compiling counterexample `ceR26Problem` on `{c = 200 a b}` for eq. (35) (`rate`) |
| [ErrataConvergenceRate.lean](Papers/arxiv_2503_01060/ErrataConvergenceRate.lean) | Compiling counterexample `ce3Problem` for unscaled Theorem 3 |
| [NonVacuityWitness.lean](Papers/arxiv_2503_01060/NonVacuityWitness.lean) | Nonconvex, nonsmooth intended-domain joint witness `witnessProblem` (`witnessProblem_joint_nonvacuity`) |

## Source-to-Lean Correspondence

| Source Item (`revision1.tex`) | Primary Lean Declarations (`namespace Papers.arxiv_2503_01060`) |
| :--- | :--- |
| Problem (`eq1`, L189–196) | `ConstrainedOptProblem`, `IsFeasible`, `feasibleSet` |
| Linearizations (`l_f`, `l_h`, `l_F`, L252–256, 448) | `linearizeScalar`, `linearizeMap`, `ConstrainedOptProblem.linearizePsi` |
| Def. 1 (`firstorder`, L262–273) | `ConstrainedOptProblem.IsKKTWith`, `IsKKTPoint`, `IsEpsKKTPoint` |
| Def. 2 (`regularity_def`, L276–282) | `ConstrainedOptProblem.SatisfiesCQ` |
| Lemma 1 (`lemma_KKT`, L285–287) | `ConstrainedOptProblem.isKKTPoint_of_isLocalMinOn_of_cq`, `_of_surjG` |
| Assump. 1 (`assump2`, L309–317) & `assump_conseq` (L320–322) | `ConstrainedOptProblem.SatisfiesSmoothAssump`, `exists_grad_bounds_of_smoothAssump` |
| Coupling `ψ_ρ` & Remark 1 (L335–351) | `ConstrainedOptProblem.psiRho`, `hasGradientAt_psiRho_*`, `psiLipConst`, `lipschitz_gradPsiRho`, `exists_gradXPsiRho_lip_on_compact` |
| Def. 3 & Assump. 2 (`normal1`, `normal2`, `assum_lips`, L354–389) | `boundedNormalConeBall`, `boundedNormalConeManifold`, `HasLipschitzNormalCone` |
| Lemma 2 (`claim1`, L392–430) | `hasLipschitzNormalCone_{manifold,univ_ball,affineSubspace_ball,affineSubspace_manifold,sphere_manifold,sphere_ball}` |
| Def. 4 (`def2`, L433–444) | `VariationalAnalysis.SatisfiesSubdiffKLOn`, `HasLocalSubdiffKLAt`, `TauCeti.lojasiewiczProfile` |
| Lagrangians `L_ρ`, `L̄_ρ` (L450–459) | `ConstrainedOptProblem.augLag`, `augLagReal`, `linAugLag` |
| Alg. 1 & Assump. 3 (`alg1`, `assum:bounded_iter`, L468–510) | `ConstrainedOptProblem.IsILADMMSeq` (boundedness parameterized explicitly by `Sx, Sy, ∃ B, ∀ k, ‖lam k‖ ≤ B`) |
| Remark 2 (`strange_assum`, `bounds_beta_theta`, L524–530) | `h_sub_linearize_le`, `psiRho_sub_linearize_le`, `psiRho_sub_linearize_le_of_smoothAssump` |
| Remark 3 (`optimal`, L534–544) | `augLagReal_descent_x_of_relaxed_descent`, `lyapunov_decrease_of_relaxed_descent` |
| Lemma 3 (`lemma3`, L563–593) | `ConstrainedOptProblem.augLagReal_descent_x` |
| Lemma 4 (`lemma4`, L597–619) | `ConstrainedOptProblem.augLagReal_descent_y` |
| Lemma 5 (`lambda_bound`, `lambda_squared`, L631–695) | `ConstrainedOptProblem.dual_step_bound`, `dual_step_sq_bound`, `dual_step_bound_ball` |
| Lyapunov `P` & Lemma 6 (`P`, `decrease`, L700–738) | `ConstrainedOptProblem.lyapunovFun`, `lyapunovReal`, `rhoThreshold`, `lyapunov_decrease` |
| Lemma 7 (`bounded_gradient`, L744–799) | `ConstrainedOptProblem.subdiffBoundConst`, `subdiff_augLag_bound`, `subdiff_augLag_bound_components`, `subdiff_augLag_bound_of_compact` |
| Theorem 1 (`unused_lemma`, L804–834) | `ConstrainedOptProblem.isKKTPoint_of_mem_clusterSet_augLag`, `_of_continuousAt` |
| Theorem 2 (`main_result`, L850–870) | `ubarGamma`, `ConstrainedOptProblem.exists_isEpsKKTPoint_of_iter` |
| Lemma 8 (`bounded_grad`, eqs. 35, 37–38, L881–906, 963–972) | `ConstrainedOptProblem.lyapunov_subdiff_bound`, `dualCouplingFactor`, `step_norm_sq_le_coupling`, `lyapunov_decrease_step_norm_sq`, `lyapunov_decrease_subdiff_sq`, `lyapunov_decrease_subdiff_sq_of_psiLipConst` |
| Lemma 9 (`added_lemma`, L912–944) | `ConstrainedOptProblem.exists_lyapunovReal_limit_and_clusterSet`, `critLyapunov_isKKTPoint` |
| Lemma 10 (`finite_length`, L950–1036) | `ConstrainedOptProblem.tsum_steps_tail_le_of_uniform_subdiffKL`, `finite_length_of_uniform_subdiffKL`, `finite_length_of_hasLocalSubdiffKLAt` |
| Lemma 11 (`main_result2`, L1042–1138) | `ConstrainedOptProblem.kl_convergence_rate_of_uniform_subdiffKL`, `kl_convergence_rate_of_subdiffKLAt_limit` |
| Theorem 3 (`corollary`, L1146–1247) | `ConstrainedOptProblem.lojasiewiczRateConst`, `lojasiewiczRateConstExact`, `lojasiewicz_rates_of_uniform_subdiffKL`, `lojasiewicz_rates_of_bounds_at_limit`, `lojasiewicz_rates_exact_of_psiLipConst_at_limit`, `lojasiewicz_rates_of_subdiffKLAt_limit`, `lojasiewicz_rates_of_hasSubdiffLojasiewiczAt` |
| Alg. 2 (`backtracking_alg`, L1258–1284) | `trialRho`, `trialIters`, `ConstrainedOptProblem.IsBacktrackingSeq`, `backtracking_terminates_of_zeta_ge`, `backtracking_terminates_of_cubic_growth`, `backtracking_terminates_of_bounded_lyapunov_gap` |

## Verification

Verified under Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2503_01060'`
- `lake exe axioms --root Papers`

## Formalization Notes

All references below are to the compiled LaTeX source `revision1.tex` (`arXiv:2503.01060v1`, 2025-03-02). Each discrepancy listed here is backed by a compiling, zero-`sorry` counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying all standing and local assumptions of the corresponding source statement.

---

### 1. Lemma 1 (`lemma_KKT`, `revision1.tex:285–287`) and Definition 2 (`regularity_def`, `revision1.tex:276–282`): Omitted constraint Jacobian surjectivity in KKT necessity

- **Compiled source statement**: Definition 2 defines a feasible pair $(\bar{x}, \bar{y}) \in \mathrm{dom}\, g \times \mathcal{Y}$ to be regular if (i) $\partial^\infty g(\bar{x}) \cap \mathrm{range}(\nabla F(\bar{x})^T) = \{0\}$ and (ii) $N_{\mathcal{Y}}(\bar{y}) \cap \mathrm{range}(G^T) = \{0\}$. Lemma 1 (Kruger and Mehlitz 2022, Proposition 6.9) states that any local minimizer $(x^*, y^*)$ satisfying Definition 2 is a KKT point.
- **Discrepancy**: Because the equality constraint $F(x) + G y = 0$ is explicitly included alongside $(x, y) \in \mathrm{dom}\, g \times \mathcal{Y}$, the constraint qualification in Kruger and Mehlitz (2022, Proposition 6.9) also requires the joint constraint Jacobian $(x', y') \mapsto \nabla F(x^*) x' + G y'$ to be surjective (or equivalently, its transpose to be injective, which holds automatically whenever $G$ has full row rank as in Assumption 1, `assump2`, `revision1.tex:309–317`, though Assumption 1 is not assumed in Lemma 1). When $\nabla F(x^*) = 0$ and $G = 0$, Definition 2 holds vacuously because both ranges are $\{0\}$, yet KKT necessity can fail.
- **Counterexample (`Papers/arxiv_2503_01060/ErrataAsymptotic.lean`)**:
  - `ce0Problem` ($n = p = m = 1$): $f(x) = x_0$, $g = 0$, $h = 0$, $F(x) = x_0^2$, $G = [0]$, $\mathcal{Y} = \mathbb{R}$.
  - Every standing hypothesis holds (`ce0Problem_isFeasible_zero`, `ce0Problem_Y_nonempty`, `ce0Problem_Y_closed`, `ce0Problem_contDiff_f`, `ce0Problem_contDiff_h`, `ce0Problem_contDiff_F`, `ce0Problem_g_lowerSemicontinuous`, `ce0Problem_g_proxBounded`), $(0, 0)$ is a global (hence local) minimizer (`ce0Problem_isMinOn`, `ce0Problem_isLocalMinOn`), and Definition 2 holds (`ce0Problem_satisfiesCQ`), yet `counterexample_lemma1_kkt` proves `¬ ce0Problem.IsKKTPoint 0 0` (since $-\nabla f(0) - \nabla F(0)^T \lambda^* = -e_0 \notin \{0\} = \partial g(0)$).
- **Formal repair (`Papers/arxiv_2503_01060/KKTNecessity.lean`)**:
  - `ConstrainedOptProblem.isKKTPoint_of_isLocalMinOn_of_cq` adds joint constraint Jacobian surjectivity `Function.Surjective (fun w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ↦ fderiv ℝ P.F xStar (WithLp.ofLp w).1 + matrixCLM P.G (WithLp.ofLp w).2)`.
  - `ConstrainedOptProblem.isKKTPoint_of_isLocalMinOn_of_cq_of_surjG` deduces KKT necessity from `Function.Surjective (matrixCLM P.G)` (satisfied under Assumption 1).

---

### 2. Remarks 1 and 2 (`revision1.tex:335–351, 524–530`): Omitted segment/convexity hypothesis on compact sets `S_x, S_y`

- **Compiled source statement**: Assumption 1 (`assump2`, `revision1.tex:309–317`) assumes only that $\mathcal{S}_x \subseteq \mathrm{dom}\, g$ and $\mathcal{S}_y \subseteq \mathcal{Y}$ are compact and that $\nabla f$, $\nabla h$, and $D F$ are Lipschitz on $\mathcal{S}_x$ and $\mathcal{S}_y$. Remark 1 (`revision1.tex:341–351`) deduces that $\nabla \psi_\rho$ is Lipschitz on $\mathcal{S}_x \times \mathcal{S}_y \times B(0, r)$ with explicit constant `psiLipConst` depending on $L_f, L_F, M_F, M_w, \rho, \|G\|$ (obtained via Mean Value bounds $\|F(x) - F(x')\| \le M_F \|x - x'\|$), and Remark 2 (`strange_assum`, `bounds_beta_theta`, `revision1.tex:524–530`) asserts the descent majorization bounds $h(y') - l_h(y'; y) \le \frac{\theta}{4}\|y' - y\|^2$ for $\theta \le 2 L_h$ and $\psi_\rho(x', y, \lambda) - l_{\psi_\rho}(x', y, \lambda; x) \le \frac{\beta}{4}\|x' - x\|^2$ for $\beta \le 2 L_\psi$.
- **Discrepancy**: On a nonconvex compact set $\mathcal{S}_x$ or $\mathcal{S}_y$, Lipschitz continuity of $D F$, $\nabla h$, or $\nabla_x \psi_\rho$ restricted to $\mathcal{S}_x$ or $\mathcal{S}_y$ places no control along the line segment $[x, x']$ or $[y, y']$ outside the set. Consequently, $F$ need not be $M_F$-Lipschitz across disconnected points of $\mathcal{S}_x$ (invalidating Remark 1's `psiLipConst`), and the segment quadratic majorization bounds of Remark 2 can fail for all $\theta \le 2 L_h$ and $\beta \le 2 L_\psi$.
- **Counterexample (`Papers/arxiv_2503_01060/ErrataAsymptotic.lean`)**:
  - `ceRProblem` ($n = p = m = 1$): $f = 0$, $g = \delta_{\mathrm{ceRS}}$ (the $\{0, +\infty\}$ indicator of `ceRS`), $h(y) = 3y_0^2 - 2y_0^3$, $F(x) = (x_0 + 99(3x_0^2 - 2x_0^3))e_0$, $G = [1]$, $\mathcal{Y} = \mathbb{R}$, evaluated on the nonconvex compact set `ceRS = {0, e₀}`.
  - Every standing hypothesis and hypothesis of Assumption 1 holds on `ceRS × ceRS` (`ceRProblem_compact`, `ceRProblem_g_lowerSemicontinuous`, `ceRProblem_g_proxBounded`, `ceRProblem_feasible_nonempty`, `ceRProblem_optVal_bddBelow`, `ceRProblem_contDiff`, `ceRProblem_satisfiesSmoothAssump` with $L_f = L_h = L_F = 1/10$, `ceRProblem_fderiv_F_bound` with $M_F = 1$, and `ceRProblem_mw_bound` with $M_w = 102$).
  - `counterexample_remark1_psiLipConst` proves `ceRProblem.psiLipConst (1/10) (1/10) 1 102 1 = 183 / 10` while `‖∇_x ψ₁(e₀, 0, 0) - ∇_x ψ₁(0, 0, 0)‖ = 100 > 183 / 10`.
  - `counterexample_remark2_theta_bound` proves $h(e_0) - l_h(e_0; 0) = 1 > \frac{\theta}{4}\|e_0 - 0\|^2$ for all $\theta \le 2 L_h = 1/5$.
  - `counterexample_remark2_beta_bound` proves $\psi_1(e_0, 0, 0) - l_{\psi_1}(e_0, 0, 0; 0) = 5000 > \frac{\beta}{4}\|e_0 - 0\|^2$ for all $\beta \le 2 L_\psi = 183/5$.
- **Formal repair (`Papers/arxiv_2503_01060/SmoothMajorization.lean`, `SubdiffBounds.lean`)**:
  - `lipschitz_gradPsiRho` requires `‖P.F x - P.F x'‖ ≤ MF * ‖x - x'‖` on `Sx`; for arbitrary nonconvex compact sets `Sx, Sy`, `exists_gradXPsiRho_lip_on_compact` and `subdiff_augLag_bound_of_compact` prove a valid Lipschitz constant `L_ψ` without assuming convexity of `Sx`.
  - `h_sub_linearize_le`, `psiRho_sub_linearize_le`, and `psiRho_sub_linearize_le_of_smoothAssump` explicitly require the segment containment hypothesis `∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • (y' - y) ∈ Sy` (respectively `Sx`).

---

### 3. Lemma 5 (`lambda_bound` / eq. (11) `lambda_squared`, `revision1.tex:631–695`) and Lemma 6 (`decrease` / eq. (22) `decrease_Lyapunov`, `revision1.tex:709–738`): Unguarded Hausdorff-distance bound and omitted uniform normal-cone transversality

- **Compiled source statement**: Lemma 5 bounds $\|\Delta\lambda_{k+1}\|^2 \le 2\frac{(\theta_{k+1}+\kappa)^2}{\sigma^2}\|\Delta y_{k+1}\|^2 + 2\frac{(\theta_k+L_h)^2}{\sigma^2}\|\Delta y_k\|^2$ using Assumption 1 (`assump2`), Assumption 2 (`assum_lips`), and Assumption 3 (`assum:bounded_iter`). Lemma 6 deduces Lyapunov decrease $P_{k+1} - P_k \le -\frac{\beta_{k+1}}{4}\|\Delta x_{k+1}\|^2 - \frac{\theta_{k+1}}{16}\|\Delta y_{k+1}\|^2 - \frac{\theta_k}{16}\|\Delta y_k\|^2$ for $\rho \ge 32 \frac{(\theta + \max\{L_h,\kappa\})^2}{\theta_0 \sigma^2}$.
- **Discrepancy**: At `revision1.tex:672–676`, the proof sets $w_k := -\nabla h(y_{k-1}) - G^T \lambda_k - \theta_k \Delta y_k \in \bar{N}_{\mathcal{Y}}(y_k)$ and $w_{k+1} := -\nabla h(y_k) - G^T \lambda_{k+1} - \theta_{k+1} \Delta y_{k+1} \in \bar{N}_{\mathcal{Y}}(y_{k+1})$ and claims $\|w_k - w_{k+1}\| \le \mathrm{dist}_H(\bar{N}_{\mathcal{Y}}(y_k), \bar{N}_{\mathcal{Y}}(y_{k+1}))$. By definition of Hausdorff distance, $w_k \in \bar{N}_{\mathcal{Y}}(y_k)$ only guarantees the existence of some *possibly different* element $\tilde{w}_{k+1} \in \bar{N}_{\mathcal{Y}}(y_{k+1})$ with $\|w_k - \tilde{w}_{k+1}\| \le \mathrm{dist}_H(\bar{N}_{\mathcal{Y}}(y_k), \bar{N}_{\mathcal{Y}}(y_{k+1}))$. Subtracting gives $G^T \Delta\lambda_{k+1} + (w_{k+1} - \tilde{w}_{k+1})$ bounded by the right-hand side of `revision1.tex:679–686`, where $w_{k+1} - \tilde{w}_{k+1} \in N_{\mathcal{Y}}(y_{k+1}) - N_{\mathcal{Y}}(y_{k+1})$. Lower-bounding $\|G^T \Delta\lambda_{k+1} + (w_{k+1} - \tilde{w}_{k+1})\| \ge \sigma \|\Delta\lambda_{k+1}\|$ fails whenever $\mathrm{range}(G^T)$ and $N_{\mathcal{Y}}(y)$ have a nontrivial intersection (or are insufficiently transverse).
- **Counterexample (`Papers/arxiv_2503_01060/ErrataAsymptotic.lean`)**:
  - `ce1Problem` ($n = p = m = 1$): $f = g = h = 0$, $F(x) = x$, $G = [1]$, $\mathcal{Y} = \{0\}$, with $\beta_k = 2\rho$, $\theta_k = 1$, $\alpha = 1$, $\rho \ge 128$, $y_k \equiv 0$, and $x_k, \lambda_k$ generated by `ce1Pair` (`x_0 = 1`, `λ_0 = 0`, converging geometrically to $0$).
  - Verified in `ce1Problem_isILADMMSeq`, `ce1X_mem_closedBall`, `ce1_tendsto_zero`, `ce1_bounded`, `ce1Problem_satisfiesSmoothAssump` ($\sigma = L_f = L_h = L_F = 1$), `ce1Problem_hasLipschitzNormalCone` ($\kappa = 1$), and `ce1_rhoThreshold_le`.
  - `counterexample_lemma5_lambda_bound` proves that at $k = 1$, $\|\Delta\lambda_2\|^2 = \frac{4\rho^2}{81} > 0$ while $\Delta y_2 = \Delta y_1 = 0$, refuting Lemma 5 for every $\kappa, \sigma, L_h$.
  - `counterexample_lemma6_decrease` proves $P_4 = -\frac{504}{6561}\rho < 0 < \frac{3168}{59049}\rho = P_5$, directly refuting monotone decrease and Lemma 6.
- **Formal repair (`Papers/arxiv_2503_01060/Defs.lean`, `LipschitzNormalCones.lean`, `AsymptoticConvergence.lean`)**:
  - Introduce `ConstrainedOptProblem.HasUniformTransversality Sy σ`: $\forall y \in \mathcal{S}_y, \forall \lambda \in \mathbb{R}^m, \forall v_1, v_2 \in N_{\mathcal{Y}}(y)$, $\sigma \|\lambda\| \le \|G^T \lambda + (v_1 - v_2)\|$.
  - Prove `hasUniformTransversality_of_Y_eq_univ` (automatic whenever $\mathcal{Y} = \mathbb{R}^p$ with $\sigma \le \sigma_{\min}(G)$) and `hasUniformTransversality_of_affineSubspace` (for affine subspaces $\{y \mid A y = b\}$).
  - Require `HasUniformTransversality Sy σ` in `dual_step_bound`, `dual_step_sq_bound`, `dual_step_bound_ball`, `lyapunov_decrease`, and all downstream theorems.

---

### 4. Theorem 1 (`unused_lemma`, `revision1.tex:804–834`): Omitted continuity of `g` at cluster points

- **Compiled source statement**: Theorem 1 asserts under Assumptions 1–3 and the penalty threshold of Lemma 6 that any limit point $z^* = (x^*, y^*, \lambda^*)$ of $\{z_k\}_{k \ge 1}$ satisfies $0 \in \partial \mathcal{L}_\rho(z^*)$ (equivalently, $(x^*, y^*)$ is a KKT point), assuming only the standing condition from Section 1 (`revision1.tex:198`) that $g$ is proper, lower semicontinuous, and prox-bounded.
- **Discrepancy**: At `revision1.tex:833`, passing from $v_{k+1} \in \partial \mathcal{L}_\rho(z_{k+1})$ and $v_{k+1} \to 0$ along a subsequence $z_{k_j} \to z^*$ (with $z_{k_j+1} \to z^*$ because $\|z_{k+1}-z_k\| \to 0$) to $0 \in \partial \mathcal{L}_\rho(z^*)$ via outer semicontinuity / closedness of the limiting subdifferential requires attentive convergence $\mathcal{L}_\rho(z_{k_j+1}) \to \mathcal{L}_\rho(z^*)$, i.e., $g(x_{k_j+1}) \to g(x^*)$. Because Step 4 of Algorithm 1 only finds an inexact proximal stationary point $x_{k+1}$ rather than an exact minimizer with a global comparison value against $x^*$, lower semicontinuity of $g$ alone does not ensure $g(x_{k_j+1}) \to g(x^*)$. (Section 4.3 explicitly adds continuity of $g$ at `revision1.tex:880` and in Lemmas 9–10.)
- **Counterexample (`Papers/arxiv_2503_01060/ErrataAsymptotic.lean`)**:
  - `ce2Problem` ($n = p = m = 1$): $f(x) = \frac{1}{2}\|x\|^2$, $h = 0$, $F = 0$, $G = [1]$, $\mathcal{Y} = \mathbb{R}$, and $g(x) = x_0$ for $x_0 \le 0$ and $1$ for $x_0 > 0$, with $\rho = 200$, $\beta_k = 2$, $\theta_k = 1$, $\alpha = 1$, and $x_k = 2^{-k} e_0$, $y_k = 0$, $\lambda_k = 0$.
  - Verified in `ce2Problem_g_lowerSemicontinuous`, `ce2Problem_g_proxBounded`, `ce2Problem_g_isHighOrderProxBounded`, `ce2Problem_isILADMMSeq`, `ce2Problem_satisfiesSmoothAssump`, `ce2Problem_hasLipschitzNormalCone`, `ce2Problem_hasUniformTransversality`, `ce2_rhoThreshold_le`, `ce2_mem_closedBall`, and `ce2_tendsto_zero` ($z_k \to 0$).
  - `ce2Problem_limitingSubdiff_zero_ge_one` proves every $v \in \partial g(0)$ satisfies $v_0 \ge 1$, and `counterexample_theorem1_lsc_noncontinuous` proves `¬ ce2Problem.IsKKTPoint 0 0`.
- **Formal repair (`Papers/arxiv_2503_01060/Stationarity.lean`)**:
  - `ConstrainedOptProblem.isKKTPoint_of_mem_clusterSet_augLag` requires `ContinuousWithinAt P.g Sx (pdX zStar)` (and `isKKTPoint_of_mem_clusterSet_augLag_of_continuousAt` treats `ContinuousAt P.g (pdX zStar)`).

---

### 5. Equation (36) (`llambda`, `revision1.tex:958–961`): Omitted normal-cone Lipschitz constant `κ` on `Δy_{k+1}`

- **Compiled source statement**: In the proof of Lemma 10 (`finite_length`), eq. (36) (`llambda`, `revision1.tex:958–961`) writes:
  $$\|\Delta \lambda_{k+1}\|^2 \le 2\frac{\theta_{k+1}^2}{\sigma^2}\|\Delta y_{k+1}\|^2 + 2\frac{(\theta_k + L_h)^2}{\sigma^2}\|\Delta y_k\|^2 \le 2\frac{(\theta + L_h)^2}{\sigma^2}\left(\|\Delta y_{k+1}\|^2 + \|\Delta y_k\|^2\right),$$
  dropping the normal-cone Lipschitz constant $\kappa$ from Lemma 5's coefficient $(\theta_{k+1} + \kappa)^2 / \sigma^2$ (before eq. (37) at `revision1.tex:966` restores $\max\{L_h, \kappa\}$).
- **Discrepancy**: On a curved constraint manifold $\mathcal{Y}$ where the normal-cone variation $\kappa$ strictly exceeds $L_h$, dual multiplier steps $\Delta\lambda_{k+1}$ can absorb curvature $\kappa \|\Delta y_{k+1}\|$ even when $\theta$ and $L_h$ are small.
- **Counterexample (`Papers/arxiv_2503_01060/ErrataStepCoupling.lean`)**:
  - `ceLProblem` ($n = 1, p = 2, m = 1$): unit circle $\mathcal{Y} = S^1 \subseteq \mathbb{R}^2$, $f = 0$, $g = 0$, $h(y) = -24 y_1$, $F = 0$, $G = [1, 0]$ ($\sigma = 1/2$), with $\beta_k = \theta_k = 1$, $\alpha = 1$, $\rho = 250000$, $x_k \equiv 0$, $y_0 = y_1 = (5/13, 12/13)$, $\lambda_0 = (-10 - 250000 \cdot \frac{5}{13})$, $\lambda_1 = (-10)$ (on $\mathcal{S}_y = \{y \in S^1 \mid 12/13 \le y_1\}$ with $L_h = 1$ and $\kappa = 40 > L_h$).
  - Verified in `ceLProblem_isILADMMSeq`, `ceLProblem_satisfiesSmoothAssump`, `ceLProblem_hasLipschitzNormalCone`, `ceLProblem_hasUniformTransversality`, `ceL_rhoThreshold_le`, `ceL_mem_compact`, `ceL_lam_bounded`, and `ceL_hNBar_mem`.
  - `counterexample_eq25_llambda` (declaration name kept for historical continuity) proves that at $k = 1$, $\|\Delta\lambda_2\|^2 \ge 81$, strictly exceeding both lines of eq. (36) ($8\|\Delta y_2\|^2 + 18\|\Delta y_1\|^2 \le 2$ and $32(\|\Delta y_2\|^2 + \|\Delta y_1\|^2) \le 8$).
- **Formal repair (`Papers/arxiv_2503_01060/AsymptoticConvergence.lean`, `KLFiniteLength.lean`)**:
  - `dual_step_sq_bound` and `step_norm_sq_le_coupling` retain $\kappa$ in $(\theta_{k+1} + \kappa)^2 / \sigma^2$ and `dualCouplingFactor θ Lh κ σ := 2 * ((θ + max Lh κ) / σ) ^ 2 + 1`.

---

### 6. Equation (35) (`rate`, `revision1.tex:904–906`) and `u_k` typo (`revision1.tex:907`): Decoupled vs. Remark 1 `L_ψ` in primal-dual step coupling

- **Compiled source statement**: Equation (35) (`rate`, `revision1.tex:904–906`) claims $P_{k+1} - P_k \le -\frac{\underline{\gamma}}{4(2c+\theta+D_S)^2}\|p_{k+1}\|^2$ (with $c = \mathrm{subdiffBoundConst}$ from Lemma 7 and $D_S$ the diameter of $\mathcal{S}_y$), and Theorem 3 uses $\bar{c} = \frac{\underline{\gamma}}{4(2c+\theta+D_S)^2}$ (`revision1.tex:1157, 1178`). Additionally, `revision1.tex:907` writes $u_k = (z_k, x_{k-1}, \theta_k/4)$ instead of $u_k = (z_k, y_{k-1}, \theta_k/4)$.
- **Discrepancy vs. Remark 1 regime**:
  - If eq. (35) is deduced purely from Lemma 6 (`decrease_Lyapunov`, `revision1.tex:716`) and Lemma 8 (`bounded_grad`, `revision1.tex:883`) using an *arbitrary* Lipschitz constant $L_\psi$ for $\nabla_x \psi_\rho$ decoupled from Remark 1 (`psiLipConst`)—so that $L_\psi$ can be much smaller than $\rho \|G\|^2$, e.g., $L_\psi = 1$ when $f = F = 0$—then relating $\|\Delta z_{k+1}\|^2$ to $\|\Delta x_{k+1}\|^2 + \|\Delta y_{k+1}\|^2 + \|\Delta y_k\|^2$ requires dividing by `dualCouplingFactor θ Lh κ σ`.
  - Conversely, when $L_\psi$ satisfies Remark 1's explicit formula `psiLipConst Lf LF MF Mw ρ ≤ Lψ` (with $\|F(x_{k+1}) - F(x_k)\| \le M_F \|\Delta x_{k+1}\|$ and $\|\lambda_k + \rho(F(x_k) + G y_k)\| \le M_w$) together with Lemma 5 and $\rho \ge \mathrm{rhoThreshold}$, `psiLipConst` already absorbs the dual coupling terms $\rho\|G\|^2$, $\|G\|$, and $\rho^{-1}$, so eq. (35) **holds as written without `dualCouplingFactor`** (`lyapunov_decrease_subdiff_sq_of_psiLipConst`).
- **Counterexample for decoupled $L_\psi$ (`Papers/arxiv_2503_01060/ErrataLyapunovRate.lean`)**:
  - `ceR26Problem` ($n = 1, p = 3, m = 1$): curved quadratic manifold $\mathcal{Y} = \{y \in \mathbb{R}^3 \mid y_2 - 200 y_0 y_1 = 0\}$ on $\mathcal{S}_y = \mathcal{Y} \cap B(0, 4)$ ($\kappa = 400$, $\sigma = 1/801$, $D_S = 8$), $f = 0$, $g = 0$, $h(y) = \frac{1}{2}(y_1 + \frac{1}{2})^2 - y_2$, $F = 0$, $G = [1, 0, 0]$, with $\beta_k = 1$, $\theta_k = 2$, $\alpha = 1$, $\rho = 2 \cdot 10^{12}$, $y_0 = (0, 3/2, 0)$, $y_1 = (0, 1/2, 0)$, $\lambda_0 = \lambda_1 = (100)$.
  - Verified in `ceR26Problem_isILADMMSeq`, `ceR26Problem_satisfiesSmoothAssump`, `ceR26Problem_hasLipschitzNormalCone`, `ceR26Problem_hasUniformTransversality`, `ceR26_rhoThreshold_le`, `ceR26_mem_compact`, `ceR26_lam_bounded`, and `ceR26_hNBar_mem`.
  - `counterexample_eq26_rate` (declaration name kept for historical continuity) proves at $k = 1$ with decoupled $L_\psi = 1 < \mathrm{psiLipConst} \approx 2 \cdot 10^{12}$ (`f = 0, F = 0`, $M_F = \rho^{-1}$) that every $p \in \partial P(u_2)$ satisfies $\|p\|^2 \ge 3249$ while $P_2 - P_1 \ge -4/5 > -\frac{\underline{\gamma}}{4(2 c + \theta + D_S)^2}\|p\|^2$ (where $c = \mathrm{subdiffBoundConst} \le 8$, $\underline{\gamma} = 2$, $\theta = 2$, $D_S = 8$).
- **Formalization (`Papers/arxiv_2503_01060/Defs.lean`, `SubdiffBounds.lean`, `KLFiniteLength.lean`, `KLRates.lean`)**:
  - `lyapunov_decrease_subdiff_sq` and `lojasiewiczRateConst` divide by `dualCouplingFactor θ Lh κ σ` for general $L_\psi$; `lyapunov_decrease_subdiff_sq_of_psiLipConst` establishes eq. (35) with the exact paper constant under Remark 1's `psiLipConst`; and $u_k$ is defined with $y_{k-1}$.

---

### 7. Theorem 3 (`corollary`, `revision1.tex:1146–1247`): Dropped leading constant `C > 0`, quantifier on `μ`, `E_{k₁} = 0` boundary, and profile scaling

- **Compiled source statement**: Assuming the Łojasiewicz desingularizing function $\varphi(s) = s^{1-\nu}$ ($\nu \in [0, 1)$), Theorem 3 claims: (2) for $\nu \in (0, 1/2]$ and all $k \ge k_1$, $\|z_k - z^*\| \le \frac{\sqrt{\mathcal{E}_{k_1}}}{\sqrt{(1 + \bar{c}\mathcal{E}_{k_1}^{2\nu - 1})^{k - k_1}}}$; and (3) for $\nu \in (1/2, 1)$ and all $k > k_1$, $\|z_k - z^*\| \le \left(\frac{1}{\mu(k - k_1) + \mathcal{E}_{k_1}^{1-2\nu}}\right)^{\frac{1-\nu}{2\nu-1}}$.
- **Discrepancies in statement and proof**:
  1. **Dropped multiplicative constant $C > 0$**: Lemma 11 (`main_result2`, `revision1.tex:1044`) gives $\|z_k - z^*\| \le C \max\{\varphi(\mathcal{E}_k), \sqrt{\mathcal{E}_{k-1}}\}$. Both Theorem 3's statement (`revision1.tex:1155, 1160`) and its proof conclusions (`revision1.tex:1192, 1242`) omit the factor $C > 0$ when substituting into `rate_point1` (`revision1.tex:1168`).
  2. **Intermediate index shift absorbed by $C > 0$**: In the proof (`revision1.tex:1189, 1240`), reducing Lemma 11 to $C \sqrt{\mathcal{E}_{k-1}}$ or $C \mathcal{E}_{k-1}^{1-\nu}$ yields $k - 1 - k_1$ steps after $k_1$ for $k > k_1$ (and omits $k = k_1$ in branch (2)). Once the multiplicative constant $C > 0$ is restored, rescaling $C$ recovers the exact paper exponent $k - k_1$ in both branches and extends branch (2) to all $k \ge k_1$.
  3. **Quantifier on $\mu$ and $\mathcal{E}_{k_1} = 0$**: Branch (3) leaves $\mu > 0$ unquantified (`∃ μ > 0`), and when $\mathcal{E}_{k_1} = 0$ the algorithm terminates finitely in Case 1 before entering the positive-energy regime.
  4. **KL derivative scaling and `psiLipConst`**: For $\varphi(s) = s^{1-\nu}$ ($\nu \in [0, 1)$), `0 < c_kl = 1 - ν ≤ 1`, so $\mathcal{E}_k^\nu \le (1-\nu)\|\partial P(u_k)\| \le \|\partial P(u_k)\|$ (`revision1.tex:1171`) is valid as written; general `TauCeti.lojasiewiczProfile c_kl ν` with $c_{\mathrm{kl}} > 1$ scales $\bar{c}$ by $c_{\mathrm{kl}}^{-2}$, and decoupled $L_\psi$ divides by `dualCouplingFactor` (`ceR26Problem`), whereas under Remark 1's `psiLipConst` and $0 < c_{\mathrm{kl}} \le 1$, Theorem 3 holds with the exact $\bar{c} = \mathrm{lojasiewiczRateConstExact}$.
- **Counterexample (`Papers/arxiv_2503_01060/ErrataConvergenceRate.lean`)**:
  - `ce3Problem` ($n = 2, p = m = 1$): $f(x) = 2x_0^2$, $g = 0$, $h = 0$, $F = 0$, $G = [1]$, $\mathcal{Y} = \mathbb{R}$, with $\rho = 2500$, $L_f = 4$, $L_h = 16$, $L_F = 1$, $\beta_k = 12/101$, $\theta_k = 32 \le 2 L_h$, $\alpha = 1$, $y_k \equiv 0$, $\lambda_k \equiv 0$, and $x_k = (2^{-k}, 10 \cdot 2^{-k}) \to 0$.
  - Verified in `ce3Problem_isILADMMSeq`, `ce3Problem_satisfiesSmoothAssump`, `ce3Problem_hasLipschitzNormalCone`, `ce3Problem_hasUniformTransversality`, `ce3_rhoThreshold_le` (`rhoThreshold 32 16 1 32 1 = 2304 ≤ 2500`), `ce3_mem_compact`, `ce3_tendsto_zero`, `ce3Problem_satisfiesSubdiffKLOn` ($\nu = 1/2$, `s ↦ √s = TauCeti.lojasiewiczProfile (1/2) (1/2) s`), and `ce3_kl_mem_nhds`.
  - `counterexample_theorem3_dropped_const` proves that for every $k_1 \ge 1$ and every $\bar{c} > 0$, $\|z_k - z^*\| = \sqrt{101} \cdot 2^{-k}$ strictly exceeds $\sqrt{\mathcal{E}_{k_1}} / \sqrt{(1 + \bar{c}\mathcal{E}_{k_1}^0)^{k - k_1}}$ both at $k = k_1$ and at $k = k_1 + 1$.
- **Formal repair (`Papers/arxiv_2503_01060/KLRates.lean`)**:
  - `lojasiewicz_rates_of_uniform_subdiffKL`, `lojasiewicz_rates_of_bounds_at_limit`, `lojasiewicz_rates_of_subdiffKLAt_limit`, and `lojasiewicz_rates_of_hasSubdiffLojasiewiczAt` restore `∃ C > 0`, `∃ μ > 0`, `c_kl^2` and `dualCouplingFactor` inside `lojasiewiczRateConst`, and disjoin finite termination (`∃ K ≥ 1, ∀ k ≥ K, z_k = z*`) when $\mathcal{E}_K = 0$ from the positive-energy regime `0 < E k₁`, while preserving the exact paper index count `k - k₁` (`∀ k ≥ k₁` for `ν ∈ (0, 1/2]` and `∀ k > k₁` for `ν ∈ (1/2, 1)`); `lojasiewicz_rates_exact_of_psiLipConst_at_limit` proves the same repaired rates with the unscaled `lojasiewiczRateConstExact` under Remark 1's `psiLipConst` and `c_kl ≤ 1`.

---

### 8. Algorithm 2 (`backtracking_alg`, `revision1.tex:1258–1284`): Insufficient growth condition `ζ₁, ζ₂ > 1` when `1 < ζ₁ < ζ₂`

- **Compiled source statement**: Algorithm 2 increases the inner iteration budget and penalty parameter geometrically via $K_{t+1} = \zeta_1 K_t$ and $\rho_{t+1} = \zeta_2 \rho_t$, stating only $\zeta_1, \zeta_2 > 1$ (`revision1.tex:1266, 1278`) and claiming that Algorithm 2 terminates at an $\epsilon$-KKT point after finitely many outer trials.
- **Discrepancy**: As $\rho_t = \zeta_2^t \rho_0$ grows, the Lipschitz constant $L_\psi(\rho_t)$ of $\nabla_x \psi_{\rho_t}$ and proximal weights $\beta_{t,k} \le 2 L_\psi(\rho_t)$ grow linearly ($\Theta(\rho_t)$). When $\beta_{t,k}$ scales linearly with $\rho_t$ and $\zeta_1 < \zeta_2$, the geometric iteration budget $K_t \approx \zeta_1^t K_0$ grows strictly slower than $\rho_t = \zeta_2^t \rho_0$. Consequently, the aggregate proximal step contraction $\prod_{t=0}^\infty (1 - c / \rho_t)^{K_t}$ remains strictly bounded away from $0$, so iterates can remain bounded away from any $\epsilon$-KKT point for all $t \ge 0$ and $1 \le k \le K_t$.
- **Counterexample (`Papers/arxiv_2503_01060/ErrataBacktracking.lean`)**:
  - `ceBProblem` ($n = 2, p = 1, m = 1$): $f(x) = \frac{1}{2} x_0^2$, $g = 0$, $h = 0$, $F(x) = [x_1]$, $G = [1]$, $\mathcal{Y} = \mathbb{R}$, with $\rho_0 = 2$, $\zeta_1 = 2 < \zeta_2 = 4$, $K_0 = 1$, $\beta_{t,k} = 4 \cdot 4^t = 2 \rho_t$, $\theta_{t,k} = 2$, $y_{t,k} \equiv 0$, $\lambda_{t,k} \equiv 0$, and $x_{t,k} = (a_t (1 - 1/4^{t+1})^k, 0)$ warm-started via $a_{t+1} = a_t (1 - 1/4^{t+1})^{2^t}$.
  - Verified in `ceBProblem_isBacktrackingSeq`, `ceBProblem_satisfiesSmoothAssump`, `ceBProblem_hasLipschitzNormalCone`, `ceBProblem_hasUniformTransversality`, `ceB_mem_compact`, `ceB_lyapunov_nonneg` ($P \ge 0$), and `ceB_gradXPsiRho_lip_and_betaMax_le` ($\nabla_x \psi_{\rho_t}$ is $(2 + 2\rho_t)$-Lipschitz with `βMax t ≤ 2 (2 + 2 ρ_t)`).
  - `counterexample_alg2_zeta1_lt_zeta2` proves that for every outer trial $t$ and every inner step $k \in [1, K_t]$, `¬ ceBProblem.IsEpsKKTPoint (1 / 2) (ceBX t (k + 1)) (ceBY t (k + 1))`.
- **Formal repair (`Papers/arxiv_2503_01060/ComplexityAndBacktracking.lean`)**:
  - `ConstrainedOptProblem.backtracking_terminates_of_zeta_ge` proves finite termination for all $1 < \zeta_2 \le \zeta_1$ under Step 4 warm-starting (`IsBacktrackingSeq`), bounded iterates, differentiable $f, h, F$ with Lipschitz gradients/Jacobians on $\mathcal{S}_x, \mathcal{S}_y$ and a convex superset $C_x \supseteq \mathcal{S}_x$, uniform normal-cone transversality, uniform Lyapunov lower bound $\bar{P}$, and $\beta_{\max, t} = O(\rho_t)$ (via direct telescoping of the quadratic penalty term and $\sum_k \beta_{t,k} \|\Delta x_{t,k}\|^2 \le D_t$).
  - `ConstrainedOptProblem.backtracking_terminates_of_bounded_lyapunov_gap` ($\zeta_1 > \zeta_2^2$) and `ConstrainedOptProblem.backtracking_terminates_of_cubic_growth` ($\zeta_1 > \zeta_2^3$) handle Theorem-2-style fixed-$L_\psi$ bounds when $\bar{P}_t$ or the initial Lyapunov gap may vary with $t$.
