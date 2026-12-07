# Learning to Optimize with Guarantees: A Complete Characterization of Linearly Convergent Algorithms (`arXiv:2508.00775v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Martin, Ian R. Manchester, and Luca Furieri, *Learning to Optimize with Guarantees: A Complete Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Andrea Martin, Ian R. Manchester, and Luca Furieri, *Learning to Optimize with Guarantees: A Complete Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`, `main.tex`). Each item is verified by a compiling counterexample on Euclidean space under all standing assumptions of the preprint, together with a proved adjusted formulation.

---

### 1. Converse Uniformity Scaling in Theorem 2 and Corollaries 1–4

- **Source location**: `main.tex`, Theorem 2 (`line 188`), Corollary 1 (`line 213`), Corollary 2 (`line 267`), Corollary 3 (`line 298`), and Corollary 4 (`line 331`).
- **Preprint statement**: Theorem 2 states that for a Lipschitz baseline $\pi \in \mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$, the augmented algorithm $\bm{\nu}$ belongs to $\widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\gamma)$ (Definition 1, Eq. (4)) for any open-loop or causal sequence $\mathbf{v} \in \ell_{\mathrm{exp}}(m, \gamma)$.
- **Note**: Definition 1 (`line 133`, Eq. (4)) requires the uniform initial-distance-proportional bound
  $$\operatorname{dist}(\xi_t, \mathrm{Fix}_\pi) \le p(t)\,\gamma^t\,\operatorname{dist}(\xi_0, \mathrm{Fix}_\pi) \quad \forall \xi_0 \in \mathbb{R}^n.$$
  When $\xi_0 \in \mathrm{Fix}_\pi$, the right-hand side vanishes identically for all $t \ge 0$, whereas an unscaled perturbation $\mathbf{v} \in \ell_{\mathrm{exp}}(m, \gamma)$ with $v_0 \neq 0$ perturbs $\xi_1 = \pi(F, \xi_0) + v_0 = \xi_0 + v_0$ away from $\mathrm{Fix}_\pi$. By Theorem 1 (`line 167`, Eq. (7)) with $N = 1$, an unscaled perturbation $\mathbf{v} \in \ell_{\mathrm{exp}}(m, \gamma)$ yields trajectory-wise exponential decay $\operatorname{dist}(\bm{\xi}, \mathrm{Fix}_\pi) \in \ell_{\mathrm{exp}}(m + 1, \gamma)$ for every initial state $\xi_0$, while uniform membership $\bm{\nu} \in \widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\gamma)$ holds when $\|v_t(F, \xi_{t:0})\| \le p_v(t)\,\gamma^t\,\operatorname{dist}(\xi_0, \mathrm{Fix}_\pi)$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2508_00775.counterexample_theorem2_unscaled_not_memPExpHat` in [`Characterization.lean`](Papers/arxiv_2508_00775/Characterization.lean) ($F_0(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^d$, $\pi(F, x) = \frac{1}{2}x$, $v_t = 2^{-t} e_0$, $\xi_0 = 0 \in \mathrm{Fix}_\pi$).
  - Amended statements: `necessity_completeness` and `augmentedAlg_memPExpHat_of_memExp_of_scaled` in [`Characterization.lean`](Papers/arxiv_2508_00775/Characterization.lean), plus the corresponding converse clauses in `corollary1_rsi`, `corollary2_nag_periodic_memPExpHat`, `corollary3_nonsmooth_cpl`, and `corollary4_polyhedral_constrained`.

---

### 2. Restricted Secant Inequality Step Size and Rate Constant in Corollary 1

- **Source location**: `main.tex`, Corollary 1 (`lines 203–217`, Eqs. (8)–(9)).
- **Preprint statement**: With the RSI condition defined in Eq. (8) as
  $$\nabla F(x)^\top (x - x^\star) \ge \frac{\mu}{2}\operatorname{dist}(x, \mathcal{X}^\star)^2,$$
  Corollary 1 quotes Theorem 2.1 of Liao, Ding, and Zheng (2024) with step size $\eta = \mu / \beta^2$ and rate $\gamma = \sqrt{1 - \mu^2 / \beta^2}$.
- **Note**: Liao, Ding, and Zheng (2024) define the RSI constant without the factor $1/2$ ($\nabla F(x)^\top (x - x^\star) \ge \mu_{\mathrm{LDZ}} \operatorname{dist}(x, \mathcal{X}^\star)^2$). Substituting $\mu_{\mathrm{LDZ}} = \mu / 2$ gives the admissible step-size range $\eta \in (0, \mu / \beta^2)$, with optimal step size $\eta = \mu / (2\beta^2)$ and contraction rate $\gamma = \sqrt{1 - \mu^2 / (4\beta^2)}$ for $0 < \mu < 2\beta$. At the un-halved step size $\eta = \mu / \beta^2$, gradient descent can fail to achieve the rate $\sqrt{1 - \mu^2 / \beta^2}$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2508_00775.counterexample_corollary1_literal_rsi_rate` in [`SmoothCorollaries.lean`](Papers/arxiv_2508_00775/SmoothCorollaries.lean) ($F(x_0, x_1) = \frac{1}{5}x_0^2 + \frac{1}{2}x_1^2 \in \mathcal{F}_{\mathrm{RSI}}^{1, 4/5}$ on $\mathbb{R}^2$ with $\beta = 1$, $\mu = 4/5$, where $\eta = 4/5$ yields iterate decay $(17/25)^t > (3/5)^t = \sqrt{1 - \mu^2/\beta^2}^t$).
  - Amended statements: `corollary1_rsi_of_mem_Ioo`, `corollary1_rsi`, and `corollary1_rsi_two_mul` in [`SmoothCorollaries.lean`](Papers/arxiv_2508_00775/SmoothCorollaries.lean).

---

### 3. Subsampled Auxiliary Decay Rate in Corollary 2

- **Source location**: `main.tex`, Corollary 2 (`lines 246–271`, Eq. (12)).
- **Preprint statement**: For Nesterov's accelerated gradient (NAG) method with rate $\gamma = \sqrt{1 - \kappa^{-1/2}}$, target degradation factor $\tau \in (1, 1/\gamma)$, and injection period $N \in \mathbb{N}$ satisfying $p(N) < \tau^N$, Corollary 2 constructs $v_t$ via Eq. (6) from an auxiliary sequence $\mathbf{w} \in \ell_{\mathrm{exp}}(m, \tau\gamma)$ and concludes $\bm{\nu} \in \widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\tau\gamma)$.
- **Note**: In Eq. (6), the $k$-th nonzero entry $w_k$ is injected at iteration $t = N(k + 1) - 1$. In Theorem 1 (`line 157`), $\mathbf{w}$ is required to lie in $\ell_{\mathrm{exp}}(m, \rho)$ where $\rho = p(N)\gamma^N < (\tau\gamma)^N$ is the per-block ($N$-step) contraction factor rather than the per-iteration rate $\tau\gamma$. When $N \ge 2$ and $\|w_k\|$ decays only as $(\tau\gamma)^k$ rather than $(\tau\gamma)^{Nk}$, the injected perturbation at $t = N(k+1) - 1$ decays only at rate $(\tau\gamma)^{1/N} > \tau\gamma$ in $t$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2508_00775.counterexample_corollary2_unscaled_subsampled_rate` in [`SmoothCorollaries.lean`](Papers/arxiv_2508_00775/SmoothCorollaries.lean) ($F_0(x) = \frac{9}{2}\|x\|^2 \in \mathcal{F}_{\mathrm{SC}}^{16, 9}$ on $\mathbb{R}^d$, $\gamma = 1/2$, $\tau = 3/2$, $N = 5$, where $w_k$ decaying at rate $\tau\gamma = 3/4$ prevents $\operatorname{dist}(\xi_t, \mathrm{Fix}_\pi)$ from decaying at rate $3/4$).
  - Amended statements: `corollary2_nag_periodic_decay`, `corollary2_nag_periodic_memPExp`, and `corollary2_nag_periodic_memPExpHat` in [`SmoothCorollaries.lean`](Papers/arxiv_2508_00775/SmoothCorollaries.lean) (requiring $\mathbf{w} \in \ell_{\mathrm{exp}}(m, (\tau\gamma)^N)$).

---

### 4. Proximal Point Contraction Rate Formula in Corollary 3

- **Source location**: `main.tex`, Corollary 3 (`lines 287–307`, Eqs. (13)–(15)).
- **Preprint statement**: For $F \in \mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$ (without a smoothness parameter $\beta$) and proximal step size $c > 0$, Corollary 3 writes
  $$\gamma = \min\left\{\frac{1}{\sqrt{1 + c\mu}}, \frac{1}{\sqrt{1 + \frac{c^2}{\beta\mu}}}\right\}.$$
- **Note**: The smoothness parameter $\beta$ is not a parameter of $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$, and the second denominator has $c^2 / (\beta\mu)$ in place of $c^2\mu^2$. Theorem 4.2 of Liao, Ding, and Zheng (2024) establishes the rate $\max\{(1 + c\mu)^{-1/2}, (1 + c^2\mu^2)^{-1/2}\}$; in fact, `proxPointBaseline_memExp_combined` proves the sharper combined contraction rate $(1 + c\mu + c^2\mu^2)^{-1/2}$, which is strictly smaller than (and hence implies) both $\min\{(1 + c\mu)^{-1/2}, (1 + c^2\mu^2)^{-1/2}\}$ (proved in `proxPointBaseline_memExp`) and $\max\{(1 + c\mu)^{-1/2}, (1 + c^2\mu^2)^{-1/2}\}$. When $c\mu > 1$ and $\beta\mu$ is small, $(1 + c^2/(\beta\mu))^{-1/2}$ underestimates the true contraction factor $(1 + c\mu)^{-1/2}$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2508_00775.counterexample_corollary3_literal_rate` in [`Nonsmooth.lean`](Papers/arxiv_2508_00775/Nonsmooth.lean) ($f(x) = \frac{1}{4}\|x\|^2 \in \mathcal{F}_{\mathrm{SC}}^{1/2, 1/2}$ with $\mu = \beta = 1/2$ and $c = 4$, where $\operatorname{prox}_F^4(x) = \frac{1}{3}x$ has contraction factor $1/3 > 1/\sqrt{65}$).
  - Amended statements: `proxPointBaseline_memExp` and `corollary3_nonsmooth_cpl` in [`Nonsmooth.lean`](Papers/arxiv_2508_00775/Nonsmooth.lean) with $\gamma = \min\{(1 + c\mu)^{-1/2}, (1 + c^2\mu^2)^{-1/2}\}$.

---

### 5. Two-Sample PAC-Bayes Variance Denominator in Remark 2

- **Source location**: `main.tex`, Remark 2 (`lines 379–400`, Eq. (21)).
- **Preprint statement**: For the empirical risk $r(\theta) = \frac{1}{N_F N_0} \sum_{j=1}^{N_F} \sum_{k=1}^{N_0} \mathtt{AlgoCost}(F_j, \bm{\xi}(\theta, \xi_{0_k}))$ evaluated on $N_F$ i.i.d. draws $\{F_j\}_{j=1}^{N_F} \sim \mathcal{D}_{\mathcal{F}}$ and $N_0$ i.i.d. draws $\{\xi_{0_k}\}_{k=1}^{N_0} \sim \mathcal{D}_0$, Remark 2 states Eq. (21) with variance term
  $$\frac{\lambda C^2}{8\,(N_F + N_0)}.$$
- **Note**: In the two-sample Cartesian empirical average $r(\theta)$, changing a single objective draw $F_j$ perturbs $r(\theta)$ by at most $C / N_F$, and changing a single initial-state draw $\xi_{0_k}$ perturbs $r(\theta)$ by at most $C / N_0$. By McDiarmid's bounded-differences inequality across the $N_F + N_0$ independent random variables, the sum of squared bounded differences is
  $$N_F \left(\frac{C}{N_F}\right)^2 + N_0 \left(\frac{C}{N_0}\right)^2 = C^2 \left(\frac{1}{N_F} + \frac{1}{N_0}\right),$$
  which yields the Hoeffding/sub-Gaussian variance term $\frac{\lambda C^2}{8}\left(\frac{1}{N_F} + \frac{1}{N_0}\right)$ (whereas $\frac{\lambda C^2}{8N}$ applies when $N$ paired samples $(F_j, \xi_{0_j})$ are drawn jointly). When $N_F \ll N_0$, $\frac{1}{N_F + N_0}$ underestimates $\frac{1}{N_F} + \frac{1}{N_0}$ by a factor of order $N_0 / N_F$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2508_00775.counterexample_remark2_pacBayes_sum_denominator` in [`PacBayes.lean`](Papers/arxiv_2508_00775/PacBayes.lean) ($N_F = 1$, $N_0 = 100$, $C = 1$, $\lambda = 20$, $\delta = 1/4$ on a two-point quadratic family on $\mathbb{R}^1$, proving that every measurable event satisfying the literal $8(N_F + N_0)$ bound has probability at most $1/2 < 3/4 = 1 - \delta$).
  - Amended statements: `pacBayes_two_sample_algoCost` (with variance term $\frac{\lambda C^2}{8}(\frac{1}{N_F} + \frac{1}{N_0})$) and `pacBayes_paired_sample_algoCost` (with variance term $\frac{\lambda C^2}{8N}$) in [`PacBayes.lean`](Papers/arxiv_2508_00775/PacBayes.lean).

## Source & Attribution

- **Title**: *Learning to optimize with guarantees: a complete characterization of linearly convergent algorithms*
- **Author(s)**: Andrea Martin, Ian R. Manchester, Luca Furieri
- **Copyright**: Copyright © 2026 Andrea Martin, Ian R. Manchester, Luca Furieri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00775 (`arXiv:2508.00775v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, counterexamples, and concrete instantiations are formalized in Lean 4 inside `namespace Papers.arxiv_2508_00775` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Mathematical scope**: Covers all definitions, remarks, theorems, corollaries, and proofs in Sections 1–3 and the Appendix (`main.tex`, lines 93–356 and 510–582), together with the mathematical formulations, PAC-Bayes generalization bounds, neural decay parameterization, linear-system quadratic program, and condensed linear-quadratic Model Predictive Control (MPC) instantiations in Section 4 (`main.tex`, lines 361–490).
- **Empirical figures**: Figures 1–4 (`linear_regression.pdf`, `linear_regression_lstm-2.pdf`, `quadratic_objective_loss.pdf`, `closed_loop_cost_mpc.pdf`) display numerical simulation trajectories from Python experiments and contain no formal mathematical claims beyond the instantiated problems formalized in `SmoothCorollaries.lean` and `CondensedMPC.lean`.
- **Statement clarifications**: Five minor normalization and scaling discrepancies in the published preprint statements are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples on Euclidean spaces and sharp amended theorems.

## Module Map

Exported via [`Papers/arxiv-2508.00775.lean`](Papers/arxiv_2508_00775/):

- [`Papers/arxiv-2508.00775/Basic.lean`](Papers/arxiv_2508_00775/Basic.lean) — Polynomial growth classes $\mathcal{P}_m$ (`PolyClass`), exponentially decaying sequences $\ell_{\mathrm{exp}}(m, \gamma)$ (`ExpDecaySeq`), causal history-dependent algorithm dynamics (`Alg`, `iterates`, `augmentedAlg`, `periodicSignal`, `matchingAug`), linear convergence classes $\mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$ (`MemPExp`), $\widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\gamma)$ (`MemPExpHat`), and $\mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$ (`MemExp`), update regularity (`IsRegularAlg`), and the cycling non-regular counterexample (`negationAlg_memExp_and_not_isRegularAlg`).
- [`Papers/arxiv-2508.00775/Characterization.lean`](Papers/arxiv_2508_00775/Characterization.lean) — Periodic-injection linear convergence sufficiency (`sufficiency_polyexp_general`, `sufficiency_polyexp_memPExp_general`, Theorem 1), asymptotic rate recovery $\lim_{N \to \infty} p(N)^{1/N} = 1$ (`tendsto_rpow_poly_inv_atTop_one`, `exists_pos_nat_eval_lt_pow`), completeness and initial-distance-scaled sufficiency for monotonic Lipschitz baselines (`necessity_completeness`, `exists_matching_aug_of_isRegularAlg`, Theorem 2), the unscaled-converse counterexample (`counterexample_theorem2_unscaled_not_memPExpHat`), and the neural polynomial-exponential parameterization (`neuralDecayAug`, `neuralDecayAug_mem_expDecaySeq`, Eq. (22)).
- [`Papers/arxiv-2508.00775/SmoothClasses.lean`](Papers/arxiv_2508_00775/SmoothClasses.lean) — Hilbert-space smooth objective classes $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu}$ (`StronglyConvexSmoothClass`), $\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu}$ (`ConvexPLSmoothClass`), $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ (`RsiSmoothClass`), and $\mathcal{F}_{\mathrm{PL}}^{\beta,\mu}$ (`PLSmoothClass`), strict inclusions $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu} \subset \mathcal{F}_{\mathrm{cPL}}^{\beta,\mu} \subset \mathcal{F}_{\mathrm{RSI}}^{\beta,\mu} \subseteq \mathcal{F}_{\mathrm{PL}}^{\beta,\mu^2/(4\beta)}$ with nonconvex RSI witness (`nonconvexRsiWitness_mem_rsiSmoothClass_and_not_convexOn`), function-value PL descent (`gradDescent_sub_le_pow_of_mem_plSmoothClass`, Remark 1), gradient descent contraction on RSI (`gradDescentBaseline_memExp_rsi`), and Nesterov's accelerated gradient (NAG) convergence on strongly convex objectives (`nagBaseline_memPExp_zero`).
- [`Papers/arxiv-2508.00775/SmoothCorollaries.lean`](Papers/arxiv_2508_00775/SmoothCorollaries.lean) — Augmented gradient descent characterization on $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ (`corollary1_rsi_of_mem_Ioo`, `corollary1_rsi`, Corollary 1) and sharp RSI step-size counterexample (`counterexample_corollary1_literal_rsi_rate`), subsampled periodic perturbations of NAG (`corollary2_nag_periodic_decay`, `corollary2_nag_periodic_memPExpHat`, Corollary 2) and period-rate counterexample (`counterexample_corollary2_unscaled_subsampled_rate`), and the Section 4.2 linear-system quadratic program instantiation (`linearSystemQP`, `LinearSystemQPClass`, `linearSystemQP_augmented_nag_convergence`).
- [`Papers/arxiv-2508.00775/Nonsmooth.lean`](Papers/arxiv_2508_00775/Nonsmooth.lean) — Extended-real indicator functionals $\mathbb{I}_S$ (`indicatorEReal`), composite/constrained equivalence (`iSup_indicatorEReal_eq`, `mem_erealArgminSet_composite_indicator_iff`), nonsmooth convex Polyak–Łojasiewicz class $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$ (`ConvexPLNonsmoothClass`), Moreau–Yosida quadratic growth (`half_mul_infDist_sq_le_of_mem_convexPLNonsmoothClass`), proximal point algorithm characterization (`corollary3_nonsmooth_cpl`, Corollary 3) and literal-rate counterexample (`counterexample_corollary3_literal_rate`), and polyhedral projected gradient descent with guaranteed iterate feasibility (`corollary4_polyhedral_constrained`, Corollary 4).
- [`Papers/arxiv-2508.00775/PacBayes.lean`](Papers/arxiv_2508_00775/PacBayes.lean) — Section 4.1 stochastic meta-optimization risk (`populationAlgoRisk`, `populationMetaLoss`, Eq. (19)), empirical sample-average estimators (`empiricalTwoSampleRisk`, `sampleAverageMetaLoss`, `empiricalPairedRisk`, Eq. (20)), two-sample Cartesian and paired-sample PAC-Bayes generalization bounds (`pacBayes_two_sample_algoCost`, `pacBayes_paired_sample_algoCost`, Remark 2), denominator counterexample (`counterexample_remark2_pacBayes_sum_denominator`), and Euclidean witness (`exists_two_sample_pacBayes_euclidean_witness`).
- [`Papers/arxiv-2508.00775/CondensedMPC.lean`](Papers/arxiv_2508_00775/CondensedMPC.lean) — Section 4.3 discrete-time linear dynamics (`mpcRollout`), condensed quadratic program (`mpcCondensedObj`, `mpcCondensedObj_eq_quad_expansion`, `mpcCondensedObj_eq_unrolled_cost`, `mpcCondensedObj_mem_stronglyConvexSmoothClass`, Eqs. (24)–(26)), polyhedral box actuation constraints (`mpcBoxNormals`, `mpcBoxBounds`, `mem_polyhedralSet_mpcBox_iff`), and double-integrator instantiation (`doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegrator_mpc_instantiation`).

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Notation: $\mathcal{P}_m$, $\ell_{\mathrm{exp}}(m, \gamma)$, $\mathrm{Fix}_\pi$ (`lines 93–94`) | `PolyClass`, `ExpDecaySeq`, `fixedPointSet` | Generalized to seminormed groups / pseudometric spaces |
| Problem setup (`lines 98–118`, Eqs. (1)–(3)) | `Alg`, `ofBaseline`, `iterates`, `indicatorEReal`, `erealArgminSet`, `mem_erealArgminSet_composite_indicator_iff` | Unconstrained, composite, and constrained formulations |
| Definition 1 (`lines 128–136`, Eq. (4)) | `CertifiesPExp`, `MemPExp`, `MemPExpHat`, `MemExp`, `memExp_ofBaseline_iff` | Includes footnote monotonicity equivalence |
| Augmented recursion (`lines 138–143`, Eq. (5)) | `augmentedAlg`, `constAug`, `periodicSignal`, `matchingAug` | Causal history-dependent perturbations |
| Theorem 1 & Appendix A (`lines 151–169`, `510–562`, Eqs. (6)–(7)) | `sufficiency_polyexp_general`, `sufficiency_polyexp_of_lt_pow`, `sufficiency_polyexp_memPExp_general`, `sufficiency_polyexp_memPExp_of_lt_pow`, `tendsto_rpow_poly_inv_atTop_one` | Trajectory-level and initial-distance-scaled guarantees |
| Definition 2 & example (`lines 177–183`) | `updateSeq`, `IsRegularAlg`, `negationAlg_memExp_and_not_isRegularAlg` | Includes cycling non-regular example on $\mathbb{R}^d$ |
| Theorem 2 & Appendix B (`lines 186–189`, `563–582`, Eq. (28)) | `necessity_completeness`, `exists_matching_aug_of_isRegularAlg`, `augmentedAlg_memPExpHat_of_memExp_of_scaled` | Converse requires initial-distance scaling (`## Formalization Notes` §1) |
| Corollary 1 (`lines 201–217`, Eqs. (8)–(9)) | `RsiSmoothClass`, `corollary1_rsi_of_mem_Ioo`, `corollary1_rsi`, `corollary1_rsi_two_mul` | Sharp step size $\eta = \mu / (2\beta^2)$ (`## Formalization Notes` §2) |
| Smooth hierarchy & Remark 1 (`lines 224–241`, Eqs. (10)–(11)) | `StronglyConvexSmoothClass`, `ConvexPLSmoothClass`, `PLSmoothClass`, `nonconvexRsiWitness_mem_rsiSmoothClass_and_not_convexOn`, `gradDescent_sub_le_pow_of_mem_plSmoothClass` | Strict inclusion $\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu} \subset \mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ witnessed |
| Corollary 2 (`lines 246–274`, Eq. (12)) | `nagBaseline`, `nagBaseline_memPExp_zero`, `corollary2_nag_periodic_decay`, `corollary2_nag_periodic_memPExpHat`, `exists_nag_period_lt_pow` | Subsampled period decay $(\tau \gamma)^N$ (`## Formalization Notes` §3) |
| Corollary 3 (`lines 287–307`, Eqs. (13)–(15)) | `ConvexPLNonsmoothClass`, `proxPointBaseline`, `corollary3_nonsmooth_cpl` | Sharp rate $\min\{(1+c\mu)^{-1/2}, (1+c^2\mu^2)^{-1/2}\}$ (`## Formalization Notes` §4) |
| Corollary 4 (`lines 311–353`, Eqs. (16)–(18)) | `polyhedralSet`, `polyhedralProj`, `projGradBaseline`, `IsFeasiblePolyhedralAug`, `corollary4_polyhedral_constrained` | Feasibility-preserving polyhedral augmentations |
| Section 4.1 & Remark 2 (`lines 361–406`, Eqs. (19)–(22)) | `populationMetaLoss`, `sampleAverageMetaLoss`, `pacBayes_two_sample_algoCost`, `pacBayes_paired_sample_algoCost`, `neuralDecayAug_mem_expDecaySeq` | Two-sample variance factor $1/N_F + 1/N_0$ (`## Formalization Notes` §5) |
| Section 4.2 Linear-system QP (`lines 415–441`, Eq. (23)) | `linearSystemQP`, `linearSystemAlgoCost`, `LinearSystemQPClass`, `linearSystemQP_augmented_nag_convergence` | Uniform membership in $\mathcal{F}_{\mathrm{SC}}^{L_0, \mu_0}$ |
| Section 4.3 Condensed MPC (`lines 443–490`, Eqs. (24)–(26)) | `mpcRollout`, `mpcCondensedObj`, `mpcCondensedObj_eq_unrolled_cost`, `mpcBoxNormals`, `doubleIntegrator_mpc_instantiation` | Horizon $T = 20$, $\|u_t\|_\infty \le 0.25$ |
