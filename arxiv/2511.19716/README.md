# Design Criteria for SGD Preconditioners: Local Conditioning, Noise Floors, and Basin Stability

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in `arXiv:2511.19716` inside
`namespace Papers.arxiv_2511_19716`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`main.tex` of Mitchell Scott, Tianshi Xu, Ziyuan Tang, Alexandra
Pichette-Emmons, Qiang Ye, Yousef Saad, and Yuanzhe Xi, *"Design Criteria for SGD Preconditioners:
Local Conditioning, Noise Floors, and Basin Stability"* (`arXiv:2511.19716`; *Transactions on
Machine Learning Research*, 06/2026). Each item below corresponds to a compiled statement in
`main.tex`, includes a compiling counterexample on canonical `EuclideanSpace ℝ (Fin 1)` carriers
satisfying the paper's standing assumptions, and points to the sharpened statement proved under
standard Lean axioms in `namespace Papers.arxiv_2511_19716`.

---

### 1. One-Sided Eigenvalue Bound in Lemma 3.1 (i) and Appendix C.1 (Remark 1)

- **Source location**: Section 3.1, Lemma 3.1 (i) (`main.tex`
  lines 246–252) and Appendix C.1, Remark 1 (`main.tex` lines 1222–1250).
- **Note**: For a general twice-differentiable objective $F$ and symmetric
  positive-definite preconditioner $\mathbf{M}$ with $\mathbf{M}^{-1} = \mathbf{P}\mathbf{P}^\top$,
  Lemma 3.1 (i) states that $\nabla F$ is $\mathbf{M}$-Lipschitz with constant $\hat{L} > 0$ if and
  only if all eigenvalues of the preconditioned Hessian $\mathbf{P}^\top \nabla^2 F(\mathbf{w}) \mathbf{P}$
  satisfy the one-sided upper bound $\lambda_i \le \hat{L}$. Without convexity of $F$ (or a
  two-sided spectral bound $|\lambda_i| \le \hat{L}$), large negative eigenvalues violate the
  Lipschitz bound $\|\nabla F(\overline{\mathbf{w}}) - \nabla F(\mathbf{w})\|_{\mathbf{M}^{-1}} \le \hat{L} \|\overline{\mathbf{w}} - \mathbf{w}\|_{\mathbf{M}}$.
- **Counterexample**: `Papers.arxiv_2511_19716.not_hasMLipschitzGrad_neg_quad_counterexample`
  (`Papers/arxiv-2511.19716/GlobalCurvature.lean`) exhibits $F(w) = -\|w\|^2$ on
  `EuclideanSpace ℝ (Fin 1)` with $\mathbf{M} = \mathbf{P} = I$ and $\hat{L} = 1$: every eigenvalue
  of $\mathbf{P}^\top \nabla^2 F(w) \mathbf{P}$ equals $-2 \le 1$, whereas
  $\|\nabla F(e_0) - \nabla F(0)\|_{\mathbf{M}^{-1}} = 2 > 1 = \hat{L} \|e_0 - 0\|_{\mathbf{M}}$.
- **Formalized statements**: `Papers.arxiv_2511_19716.hasMLipschitzGrad_iff_abs_eigenvalues_le`
  proves the exact two-sided characterization $|\lambda_i| \le \hat{L}$ for general $C^2$
  functions, and `Papers.arxiv_2511_19716.hasMLipschitzGrad_iff_eigenvalues_le_of_convexOn`
  recovers the one-sided characterization $\lambda_i \le \hat{L}$ when $F$ is convex.

---

### 2. Omitted $\mathbf{M}^{-1}$ Weighting and Smoothness Citation in Appendix C.1, Lemma C.5

- **Source location**: Appendix C.1, Lemma C.5 (`main.tex` lines
  1280–1301).
- **Note**: Line 1281 states the lemma under Assumption 1
  ($\mathbf{M}$-strong convexity) alone rather than Assumption 2
  ($\mathbf{M}$-Lipschitz gradient smoothness, whose quadratic upper bound is applied on line 1289
  of the proof), and the display inequality on line 1283 writes the unweighted Euclidean inner
  product $-\alpha_k \nabla F(\mathbf{w}_k)^\top \mathbb{E}_{\boldsymbol{\xi}_k}[g(\mathbf{w}_k, \boldsymbol{\xi}_k)]$
  in place of the preconditioned term
  $-\alpha_k \nabla F(\mathbf{w}_k)^\top \mathbf{M}^{-1} \mathbb{E}_{\boldsymbol{\xi}_k}[g(\mathbf{w}_k, \boldsymbol{\xi}_k)]$
  derived on line 1299 of its proof.
- **Counterexamples**:
  - `Papers.arxiv_2511_19716.not_psgd_step_unweighted_inner_counterexample`
    (`Papers/arxiv-2511.19716/GlobalDescent.lean`) satisfies both `IsMStronglyConvex` and
    `HasMLipschitzGrad` (as well as `HasMMomentBounds`) on `EuclideanSpace ℝ (Fin 1)` with
    $\mathbf{M} = 4 I$ and refutes the unweighted display on line 1283.
  - `Papers.arxiv_2511_19716.not_psgd_step_without_lipschitz_counterexample`
    (`Papers/arxiv-2511.19716/GlobalDescent.lean`) satisfies `IsMStronglyConvex` with
    $\mathbf{M} = I$ on `EuclideanSpace ℝ (Fin 1)` ($F(w) = \frac{1}{2}\|w\|^2 + \frac{1}{4}\|w\|^4$)
    and refutes the bound for fixed $\hat{L}$ when `HasMLipschitzGrad` is omitted.
- **Formalized statement**: `Papers.arxiv_2511_19716.psgd_step_cond_descent`
  (`Papers/arxiv-2511.19716/GlobalDescent.lean`) proves the $\mathbf{M}^{-1}$-weighted conditional
  descent inequality matching line 1299 under `HasMLipschitzGrad`.

---

### 3. Omitted Moment-Alignment Assumption in Appendix C.1, Lemma C.6

- **Source location**: Appendix C.1, Lemma C.6 (`main.tex` lines
  1304–1320).
- **Note**: Line 1305 lists only Assumptions 1 and
  2, omitting Assumption 3 (`HasMMomentBounds`: stochastic
  gradient inner-product alignment $\mu$ and second-moment growth parameters $K_G, K$), which lines
  1313–1317 of the proof invoke to bound $\nabla F(\mathbf{w}_k)^\top \mathbf{M}^{-1} \mathbb{E}_{\boldsymbol{\xi}_k}[g(\mathbf{w}_k, \boldsymbol{\xi}_k)]$
  and $\mathbb{E}_{\boldsymbol{\xi}_k}[\|g(\mathbf{w}_k, \boldsymbol{\xi}_k)\|_{\mathbf{M}^{-1}}^2]$.
- **Counterexample**:
  `Papers.arxiv_2511_19716.not_psgd_step_moment_descent_without_alignment_counterexample`
  (`Papers/arxiv-2511.19716/GlobalDescent.lean`) constructs an adversarial direction $g(w, \xi) = -w$
  for $F(w) = \frac{1}{2}\|w\|^2$ with $\mathbf{M} = I$ on `EuclideanSpace ℝ (Fin 1)`, satisfying
  `IsMStronglyConvex` and `HasMLipschitzGrad` while violating both inequalities on lines 1307–1308.
- **Formalized statement**: `Papers.arxiv_2511_19716.psgd_step_moment_descent`
  (`Papers/arxiv-2511.19716/GlobalDescent.lean`) proves both inequalities on lines 1307–1308 under
  `HasMLipschitzGrad` and `HasMMomentBounds`.

---

### 4. Submaximal Stepsize Contraction Rate in the Appendix C.2.1 Corollary (Corollary 1)

- **Source location**: Appendix C.2.1, Corollary 1 following the proof of Theorem
  3.2 (`main.tex` lines 1373–1375).
- **Note**: Under unbiased stochastic gradients ($\mu = \mu_G = 1$) and uniform
  variance bound $K$ ($K_V = 0$, hence $K_G = 1$), lines 1374–1375 state that for a fixed learning
  rate $\overline{\alpha}$ bounded by $K_G / (\hat{L} K_G) = 1 / \hat{L}$, the expected optimality
  gap decreases toward the noise floor at the maximal-stepsize rate $\hat{c} / \hat{L}$ (and retain
  $\mu$ in the floor denominator $\overline{\alpha}\hat{L}K / (2\hat{c}\mu)$ after substituting
  $\mu = 1$ in the rate). For strictly smaller stepsizes $0 < \overline{\alpha} < 1 / \hat{L}$, the
  per-step contraction factor is $1 - \overline{\alpha}\hat{c} > 1 - \hat{c} / \hat{L}$.
- **Counterexample**:
  `Papers.arxiv_2511_19716.not_psgd_global_unbiased_submaximal_lr_max_rate_counterexample`
  (`Papers/arxiv-2511.19716/GlobalConvergence.lean`) satisfies `IsMStronglyConvex`,
  `HasMLipschitzGrad`, unbiasedness ($\mu = 1$), zero variance ($K = 0, K_G = 1$), and
  $0 < \overline{\alpha} = 1 / 4 < 1 / 2 = 1 / \hat{L}$ on `EuclideanSpace ℝ (Fin 1)` ($F(w) = \|w\|^2$,
  $\hat{c} = \hat{L} = 2$), where $\mathbb{E}[F(w_2) - F_\ast] = \frac{1}{4} > 0 = (1 - \hat{c}/\hat{L})(F(w_1) - F_\ast)$.
- **Formalized statements**: `Papers.arxiv_2511_19716.psgd_global_unbiased_const_var_gap_le`
  proves contraction with factor $1 - \overline{\alpha}\hat{c}$ to floor
  $\overline{\alpha}\hat{L}K / (2\hat{c})$ for all $0 < \overline{\alpha} \le 1 / \hat{L}$, and
  `Papers.arxiv_2511_19716.psgd_global_unbiased_max_lr_gap_le` proves contraction with factor
  $1 - \hat{c} / \hat{L}$ to floor $K / (2\hat{c})$ at the maximal stepsize
  $\overline{\alpha} = 1 / \hat{L}$.

---

### 5. Initial Contraction-Factor Cap in Local Harmonic-Stepsize Theorem 3.6

- **Source location**: Section 3.2, Theorem 3.6 (`main.tex`
  lines 544–594) and Appendix C.2.5 (`main.tex` lines 1610–1743).
- **Note**: For harmonic stepsizes $\alpha_k = \beta / (\gamma + k)$ with
  $\gamma > 0$, lines 564–566 assume $0 < \alpha_1 = \beta / (\gamma + 1) \le \mu / (\hat{L} K_G)$
  (if $K_G > 0$) and $\beta > 1 / (\mu \hat{\mu}_{\mathrm{PL}})$, omitting the upper cap
  $\alpha_1 = \beta / (\gamma + 1) \le 1 / (\mu \hat{\mu}_{\mathrm{PL}})$ needed to keep the
  inductive multiplier $1 - a / (\gamma + k) = 1 - \alpha_k \mu \hat{\mu}_{\mathrm{PL}} \ge 0$ in
  Appendix C.2.5 (lines 1668–1670). Unlike the global regime (where unbounded domain growth forces
  $K_G \ge \mu^2$ and $\hat{c} \le \hat{L}$, automatically implying
  $\mu / (\hat{L} K_G) \le 1 / (\mu \hat{c})$), the local noise condition
  (Assumption 6) holds on the bounded basin $\mathcal{N}_r$, permitting
  $0 \le K_G < \mu \hat{\mu}_{\mathrm{PL}} / \hat{L}$ even for unbiased exact gradients so that
  $\alpha_1 \mu \hat{\mu}_{\mathrm{PL}} > 1$ can occur under the stated hypotheses.
- **Counterexample**:
  `Papers.arxiv_2511_19716.not_psgd_local_diminishing_lr_without_step_cap_counterexample`
  (`Papers/arxiv-2511.19716/LocalConvergence.lean`) takes $\mathbf{M} = I$,
  $F(w) = \frac{1}{2}\|w\|^2$, exact gradient $g(w, \xi) = w$, $r = 1$, $r_+ = 10$, $T = 2$,
  $\mu = \hat{\mu}_{\mathrm{PL}} = \hat{L} = \alpha_{\mathrm{QG}} = 1$, $K_G = K = \frac{1}{2}$,
  $\gamma = 3$, $\beta = 8$, and $w_1 = e_0$ on `EuclideanSpace ℝ (Fin 1)`. Every hypothesis (i)–(v)
  of Theorem 3.6 holds (since $\|g(w, \xi)\|^2 = \|w\|^2 \le \frac{1}{2}\|w\|^2 + \frac{1}{2}$ on
  $\mathcal{N}_1 = \{\|w\| \le 1\}$, $\alpha_1 = 2 \le \mu / (\hat{L} K_G) = 2$,
  $\beta = 8 > 2 / (\mu \hat{\mu}_{\mathrm{PL}})$, and $w_2 = -e_0 \in \mathcal{N}_1$ so
  $\mathbb{P}(\tau > 2) = 1$), yet at $k = 2$ the conditional optimality gap equals
  $F(w_2) - F_\ast = \frac{1}{2} > \frac{16}{35} = \nu / (\gamma + 2)$.
- **Formalized statement**: `Papers.arxiv_2511_19716.psgd_local_diminishing_lr_convergence`
  (`Papers/arxiv-2511.19716/LocalConvergence.lean`) adds the contraction-factor cap
  $\beta / (\gamma + 1) \le 1 / (\mu \hat{\mu}_{\mathrm{PL}})$ while retaining line 566's threshold
  $\beta > 1 / (\mu \hat{\mu}_{\mathrm{PL}})$ (sharper than the constant $2 / (\mu \hat{\mu}_{\mathrm{PL}})$
  written on line 1660 of the appendix proof).

## Source & Attribution

- **Title**: *Design Criteria for SGD Preconditioners: Local Conditioning, Noise Floors, and Basin Stability*
- **Author(s)**: Mitchell Scott, Tianshi Xu, Ziyuan Tang, Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi
- **Copyright**: Copyright © 2026 Mitchell Scott, Tianshi Xu, Ziyuan Tang, Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19716 (`arXiv:2511.19716v3`); Trans. of Mach. Learning Research, 06/2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved mathematical scope**: Every mathematical definition, standing assumption, spectral and
  trace identity, diagnostic quadratic deflation comparison, auxiliary descent and containment
  lemma, corollary, and main convergence theorem in `main.tex`
  (Sections 1–3, Section 4.1, and Appendices A–C) is formalized and proved in Lean 4 under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
  and zero conditional open-conjecture hypotheses.
- **Empirical benchmark boundary**: Sections 4.2–4.5 and Appendix D report numerical regression and
  neural-network experiments (2D Franke function approximation, 1D multiscale function fitting, 2D
  Helmholtz physics-informed neural networks, and Green's function learning) and contain no
  additional theorem statements.
- **Intended-domain witnesses**: Both main stochastic regimes are instantiated on concrete
  infinite-horizon probability spaces (`MeasureTheory.Measure.infinitePi` of Bernoulli measures on
  `ℕ → Bool`) over `EuclideanSpace ℝ (Fin 2)` with anisotropic preconditioner
  $\mathbf{M} = \mathrm{diag}(1, 4)$: `psgd_global_anisotropic_infinitePi_witness_fin_two`
  (`GlobalConvergence.lean`) for the global $\mathbf{M}$-strongly convex setting and
  `psgd_local_nonconvex_infinitePi_witness_fin_two` (`LocalConvergence.lean`) for a globally
  nonconvex quartic objective in a local $\mathbf{M}$-Polyak–Łojasiewicz basin.

## Module Map

Umbrella entrypoint: `Papers/arxiv-2511.19716.lean` (`Papers.arxiv_2511_19716`).

| Module | Contents | Source sections / labels |
|:--- |:--- |:--- |
| `WeightedMetric.lean` | Weighted inner-product bridges (`Matrix.weightedInner`, `Matrix.weightedNorm`), condition-number and conjugate-gradient contraction identities (`Matrix.l2CondNumber`), left/right/split linear preconditioning, and SPD/PSD properties of diagonal adaptive, empirical Fisher, and Gauss–Newton preconditioners | Section 3.3, Appendices B.1–B.2 |
| `LocalBasin.lean` | Local minimizer sets `localMinSet`, common basin minimum value `localMinVal`, $\mathbf{M}$-weighted set distance `weightedSetDist`, closed tubular basins `metricBasin`, `HasLocalMPL`, `HasLocalMLipschitzGradOn`, `HasLocalQuadraticGrowth`, sub-barrier gradient bounds, and a `Fin 2` anisotropic basin witness | Section 3.2 (Assumptions 4, 5, 7) |
| `StochasticVariance.lean` | Preconditioned step map `psgdStep` and sequence predicate `IsPSGDSequence`, $\mathbf{M}^{-1}$-weighted variance `weightedVariance` and trace-covariance identities (`TauCeti.covMatrix`, `ProbabilityTheory.crossCovMatrix`), linear and harmonic scalar recurrences, conditional Markov bounds, and finite-horizon union bounds | Sections 1, 3, Appendices B–C |
| `GlobalCurvature.lean` | Global $\mathbf{M}$-strong convexity `IsMStronglyConvex`, global $\mathbf{M}$-Lipschitz gradient smoothness `HasMLipschitzGrad`, preconditioned Hessian `precondHessian`, spectral characterizations, condition-number comparisons, negative-quadratic counterexample, and `Fin 2` witness | Section 3.1 (Assumptions 1–2, Lemma 3.1), Appendix C.1 (Remark 1, Lemma C.3–C.4) |
| `PSGDProcess.lean` | Sample-path PSGD process `psgdIterates`, natural filtration `sampleFiltration`, adaptedness and sample-independence bridges, and global stochastic moment bounds `HasMMomentBounds` | Section 1, Section 3.1 (Assumption 3), Appendix C.1 |
| `SpectralDeflation.lean` | Rank-$k$ spectral deflation preconditioner `spectralDeflation`, inverse and square-root factorizations, exact trace and extreme-eigenvalue formulas, and strict vs. adverse trade-offs across top-eigenvalue, target-spectrum, and small-eigenvalue deflation regimes (with `Fin 3` witness) | Section 4.1 (Figure 1) |
| `QuadraticModel.lean` | Diagnostic quadratic objective `quadraticObj`, exact $\mathbf{M}$-strong convexity and $\mathbf{M}$-Lipschitz constants, synthesized mini-batch gradient noise variance and second-moment identities, and bridge to `spectralDeflation` | Section 4.1 |
| `GlobalDescent.lean` | Iterate $L^2$ regularity `memLp_psgdIterates`, optimality-gap integrability, conditional and total-expectation one-step descent lemmas (`psgd_step_cond_descent`, `psgd_step_moment_descent`, `psgd_expected_gap_step_le`), and three `Fin 1` step-level counterexamples | Appendix C.1 (Lemmas C.5, C.6, C.7) |
| `LocalStochasticAssumptions.lean` | First basin-exit stopping time `basinExitTime` (`MeasureTheory.hittingAfter`), survival event `survivalEvent`, local unconditional and conditional moment bounds (`HasLocalMMomentBounds`, `HasCondLocalMMomentBounds`), controlled one-step overshoot `HasControlledOneStepOvershoot`, and conditional containment bounds | Section 3.2 (Assumptions 6, 8, Lemma 3.4), Appendix C.2 |
| `GlobalConvergence.lean` | Global fixed-stepsize and harmonic diminishing-stepsize PSGD convergence theorems (`psgd_global_fixed_lr_gap_le`, `psgd_global_fixed_lr_tendsto_floor`, `psgd_global_diminishing_lr_gap_le`), condition-number floor factorization, unbiased constant-variance corollaries and counterexample, Euclidean SGD specializations, and `Fin 2` infinite-product stochastic witness | Section 1, Section 3.1 (Theorems 3.2–3.3), Appendix C.1 (Theorems C.1–C.2), Appendix C.2.1 (Corollary 1) |
| `LocalDescent.lean` | Finite-horizon basin survival-probability lower bound `psgd_local_basin_survival_prob_ge` (proved via adapted sub-barrier prefix stopping indicators) and conditional survival-event one-step contraction `psgd_local_cond_survival_gap_step_le` | Section 3.2, Appendices C.2.4–C.2.5 (Theorems 3.5–3.6) |
| `LocalConvergence.lean` | Finite-horizon local fixed-stepsize and diminishing-stepsize PSGD convergence and basin-stability theorems (`psgd_local_fixed_lr_convergence`, `psgd_local_diminishing_lr_convergence`), harmonic step-cap counterexample, and globally nonconvex `Fin 2` infinite-product stochastic witness | Section 3.2 (Theorems 3.5–3.6), Appendices C.2.4–C.2.5 |
