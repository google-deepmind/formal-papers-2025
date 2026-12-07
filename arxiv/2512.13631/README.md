# Formalization of *Torus Time-Spectral Method for Quasi-Periodic Problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sicheng He, Hang Li, and Kivanc Ekici, *Torus Time-Spectral Method for
Quasi-Periodic Problems* (`arXiv:2512.13631v1`).

## Formalization Notes

During formalization of Sicheng He, Hang Li, and Kivanc Ekici, *Torus Time-Spectral Method for
Quasi-Periodic Problems* (`arXiv:2512.13631v1`), four mathematical discrepancies were identified in
the literal statements of Section 3 and Section 5. Each discrepancy is locally repairable; in every
case we commit both a formal counterexample (proved strictly under standard Lean axioms) and the
sharp amended result.

### 1. Even Grid Sizes in the Spectral Differentiation Matrix (`eq:time-spectral-D`)

- **Source location**: `main.tex:266-274` (Eq. (9), `eq:time-spectral-D`),
  `main.tex:308-309`, `main.tex:430-441` (Lemma 5.1, `lem:consistency`), in `arXiv:2512.13631v1`.
- **Note**: Eq. (9) (`eq:time-spectral-D`) defines the Fourier spectral differentiation
  matrix by $\mathbf{D}[j, k] = \frac{(-1)^{j-k}}{2} \csc\!\bigl(\frac{(j-k)\pi}{n_{\mathrm{TS}}}\bigr)$
  for $j \ne k$ without restricting $n_{\mathrm{TS}}$ to be odd. For even $n_{\mathrm{TS}}$, the
  standard Fourier spectral differentiation matrix uses $\cot$ rather than $\csc$; the literal
  $\csc$ formula fails to annihilate constant vectors. For $n_{\mathrm{TS}} = 2$,
  $(\mathbf{D}_2 \mathbf{1})_0 = 1/2 \ne 0$, so $\omega_1 \mathcal{D}_1 + \omega_2 \mathcal{D}_2$
  is inconsistent even on constant functions.
- **Formal counterexample**: `Papers.arxiv_2512_13631.erratum_even_grid_inconsistent`
  (`Papers/arxiv_2512_13631/ErrataAlgebraic.lean`).
- **Formalization**: Restricting to odd grid sizes $n_{\mathrm{TS}, j} = 2K_j + 1$ (matching all
  numerical experiments $n_{\mathrm{TS}, j} \in \{3, 5, \dots, 31\}$ in Section 6) restores exact
  consistency on $(\mathbb{T}_{n_1, n_2})^n$ (`Papers.arxiv_2512_13631.lemma_5_1_consistency_odd`,
  `Papers.arxiv_2512_13631.torusTrigPoly_diff_exact_odd`,
  `Papers.arxiv_2512_13631.kTorusDiffOp_consistent_odd`).

### 2. Missing Logarithmic Factor in the $C^s$ Algebraic Truncation-Error Rate (`eq:algebraic-rate`)

- **Source location**: `main.tex:432, 449-454` (Lemma 5.1, `lem:consistency`; Eq. (23),
  `eq:algebraic-rate`), in `arXiv:2512.13631v1`.
- **Note**: Lemma 5.1 states that for $\mathbf{q}^\star \in C^s(\mathbb{T}^2)$ with $s > 1$,
  the nodal truncation error satisfies
  $\|\mathbf{t}_{n_1, n_2}\|_\infty \le C (n_1^{1-s} + n_2^{1-s})$.
  However, in the $\ell^\infty$ (uniform) norm, trigonometric collocation differentiation on
  equispaced grids incurs a logarithmic Lebesgue factor $\asymp \log n_j$. For $s = 2$, there
  exists a $2\pi$-periodic $C^2$ torus solution (constructed via a lacunary $C^2$ trigonometric
  series) whose odd-grid nodal truncation error exceeds $C(n_1^{-1} + n_2^{-1})$ for every
  constant $C$ and arbitrarily large odd grid sizes $n_1, n_2$.
- **Formal counterexample**: `Papers.arxiv_2512_13631.erratum_algebraic_rate_no_log_false`
  (`Papers/arxiv_2512_13631/ErrataAlgebraic.lean`).
- **Adjusted formulations**:
  1. On $C^s(\mathbb{T}^2)$ ($s \ge 2$), the sharp bound includes the logarithmic factor:
     $\|\mathbf{t}_{n_1, n_2}\|_\infty \le C (n_1^{1-s} \log n_1 + n_2^{1-s} \log n_2)$
     (`Papers.arxiv_2512_13631.lemma_5_1_algebraic_Cs_log`,
     `Papers.arxiv_2512_13631.theorem_5_2_algebraic_Cs_log`,
     `Papers.arxiv_2512_13631.theorem_5_2_linear_algebraic_Cs_log`).
  2. Under one additional order of regularity ($C^{s+1}(\mathbb{T}^2)$, $s \ge 2$), the exact
     logarithm-free rate $C (n_1^{1-s} + n_2^{1-s})$ holds
     (`Papers.arxiv_2512_13631.lemma_5_1_algebraic_Cs_succ`,
     `Papers.arxiv_2512_13631.theorem_5_2_algebraic_Cs_succ`,
     `Papers.arxiv_2512_13631.theorem_5_2_linear_algebraic_Cs_succ`).

### 3. Factor-of-2 Exponent in the Spectral Decay Rate (`eq:spectral-rate`, `eq:convergence-spectral`)

- **Source location**: `main.tex:456-463` (Lemma 5.1, `lem:consistency`; Eq. (24),
  `eq:spectral-rate`) and `main.tex:522-528` (Theorem 5.2, `thm:convergence`; Eq. (33),
  `eq:convergence-spectral`), in `arXiv:2512.13631v1`.
- **Note**: Lemma 5.1 and Theorem 5.2 assert that when $\mathbf{q}^\star$ is analytic on a
  complex strip $\{|\operatorname{Im} z| < \rho\}$ of half-width $\rho > 0$, both the nodal
  truncation error and the discrete solution error satisfy
  $O(e^{-\rho \min\{n_1, n_2\}})$.
  Because an $n_j$-point collocation grid resolves Fourier wavenumbers only up to
  $K_j = \lfloor (n_j - 1) / 2 \rfloor \approx n_j / 2$, Fourier coefficient decay
  $|\hat{q}_k| \lesssim e^{-\rho |k|}$ produces truncation and solution errors of order
  $O(e^{-\rho K_j}) \asymp O(e^{-(\rho / 2) n_j})$ rather than $O(e^{-\rho n_j})$. For any
  $\rho > 0$, the Poisson-kernel sine series
  $g(\theta) = \sum_{m \ge 1} e^{-(3\rho/2) m} \sin(m \theta)$ extends holomorphically to
  $|\operatorname{Im} z| < 3\rho/2$ and is uniformly bounded on $|\operatorname{Im} z| \le \rho$,
  yet both its truncation error and its unique discrete TTSM solution error (for the uniformly
  inf--sup stable system $\mathcal{J}^\star = \mathcal{D}_1 + I$) exceed
  $C e^{-\rho \min\{n_1, n_2\}}$ for every $C$ and arbitrarily large odd grids.
- **Formal counterexamples**:
  - Lemma 5.1: `Papers.arxiv_2512_13631.erratum_spectral_rate_literal_false`
    (`Papers/arxiv_2512_13631/ErrataSpectral.lean`).
  - Theorem 5.2: `Papers.arxiv_2512_13631.erratum_convergence_spectral_literal_false`
    (`Papers/arxiv_2512_13631/ErrataSpectral.lean`).
- **Adjusted formulations**:
  1. On a strip of half-width $\rho > 0$, both truncation error and solution error decay at rate
     $C (n_1 e^{-(\rho/2) n_1} + n_2 e^{-(\rho/2) n_2})$
     (`Papers.arxiv_2512_13631.lemma_5_1_spectral_half_rho`,
     `Papers.arxiv_2512_13631.theorem_5_2_spectral_half_rho`), and at the pure exponential rate
     $C e^{-\rho' \min\{n_1, n_2\}}$ for every $0 < \rho' < \rho / 2$
     (`Papers.arxiv_2512_13631.lemma_5_1_spectral_sub_half_rho`,
     `Papers.arxiv_2512_13631.theorem_5_2_spectral_sub_half_rho`,
     `Papers.arxiv_2512_13631.theorem_5_2_linear_spectral_sub_half_rho`).
  2. On any strictly wider strip of half-width $\rho_0 > \rho$, pure exponential decay
     $C e^{-(\rho/2) \min\{n_1, n_2\}}$ holds
     (`Papers.arxiv_2512_13631.lemma_5_1_spectral_wider_strip`,
     `Papers.arxiv_2512_13631.theorem_5_2_spectral_wider_strip`); taking $\rho_0 > 2\rho$
     recovers the literal exponent $\rho$.

### 4. Local vs. Global Uniqueness and Nonlinear Error Constant in Theorem 5.2 (`thm:convergence`)

- **Source location**: `main.tex:513-514, 534-540`
  (Theorem 5.2, `thm:convergence`), in `arXiv:2512.13631v1`.
- **Note**: Theorem 5.2 states that for sufficiently large $(n_1, n_2)$ there exists a unique
  discrete solution $\hat{\mathbf{q}}$ of $\mathbf{r}(\hat{\mathbf{q}}) = 0$, without restricting
  uniqueness to a neighborhood of $\hat{\mathbf{v}}$, and the proof estimates
  $\|\hat{\mathbf{q}} - \hat{\mathbf{v}}\|_\infty \le \frac{1}{c_0} \|\mathbf{t}\|_\infty$ by a
  purely linear argument. For nonlinear forcing, global uniqueness fails even when all hypotheses
  of Theorem 5.2 hold globally: for $f(q) = q(q - 1)$ with exact solution $q^\star \equiv 0$,
  $\mathcal{J}^\star = \mathcal{D}_1 + I$ is uniformly inf--sup stable, yet both constant vectors
  $\hat{\mathbf{q}} \equiv 0$ and $\hat{\mathbf{q}} \equiv 1$ solve $\mathbf{r}(\hat{\mathbf{q}}) = 0$
  on every odd grid.
- **Formal counterexample**: `Papers.arxiv_2512_13631.erratum_global_uniqueness_false`
  (`Papers/arxiv_2512_13631/ErrataSpectral.lean`).
- **Adjusted formulations**:
  1. For general nonlinear forcing that is uniformly $C^1$ near the exact torus, the Banach
     fixed-point theorem yields existence and **local uniqueness** in a grid-size-independent
     closed ball $\overline{B_\delta(\hat{\mathbf{v}})}$ with error bound
     $\|\hat{\mathbf{q}} - \hat{\mathbf{v}}\|_\infty \le \frac{2}{c_0} \|\mathbf{t}\|_\infty$
     (`Papers.arxiv_2512_13631.theorem_5_2_nonlinear_ball`,
     `Papers.arxiv_2512_13631.theorem_5_2_asymptotic`, and all nonlinear theorems in
     `Papers/arxiv_2512_13631/MainConvergence.lean`).
  2. For affine forcing $\mathbf{f}(\mathbf{y}, \theta_1, \theta_2) = A(\theta_1, \theta_2)\mathbf{y} + \mathbf{b}(\theta_1, \theta_2)$,
     **global uniqueness** and the exact constant $\frac{1}{c_0}$ hold
     (`Papers.arxiv_2512_13631.theorem_5_2_linear`,
     `Papers.arxiv_2512_13631.theorem_5_2_linear_asymptotic`, and the
     `theorem_5_2_linear_*` theorems in `Papers/arxiv_2512_13631/MainConvergence.lean`).

## Source & Attribution

- **Title**: *Torus Time-Spectral Method for Quasi-Periodic Problems*
- **Author(s)**: Sicheng He, Hang Li, Kivanc Ekici
- **Copyright**: Copyright © 2025 Sicheng He, Hang Li, Kivanc Ekici (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13631 (`arXiv:2512.13631v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, construction, lemma, theorem, and
analytical benchmark derivation in `main.tex` (`arXiv:2512.13631v1`).
All theorems and counterexamples are proved strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or external megatheorems.

During formalization, four mathematical discrepancies were identified in the literal statements of
Eq. (9) (`eq:time-spectral-D`), Lemma 5.1 (`lem:consistency`), and Theorem 5.2 (`thm:convergence`); see
`## Formalization Notes` for full details. For each discrepancy, we formally prove both a counterexample to the
literal statement and the sharp amended theorem, including end-to-end convergence rates combining
Lemma 5.1 and Theorem 5.2, together with an explicit uniform inf--sup stability witness and joint
non-vacuity verification on a genuinely nonlinear torus problem. Section 6 numerical simulation
plots/tables and Section 7 prose conclusions contain no further mathematical theorems beyond the
formalized analytical solutions, ODE liftings, anchored exactness, and frequency rational
independence.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2512_13631` across the following concrete
modules:

- `Papers/arxiv_2512_13631/Defs.lean` — Torus invariance equations (Section 2), 1D spectral
  differentiation matrix `spectralDiffMatrix` (`eq:time-spectral-D`) and classical TSM residual
  (Section 3), 2D nodal and Kronecker-stacked TTSM operators/residuals (`ttsmNodalResidual`,
  `stackedDiff₁`, `stackedDiff₂`, `ttsmResidual`), $k$-torus extension (`kTorusDiffOp`,
  `kTorusResidual`), trigonometric polynomial space `torusTrigPolySubspace`, sampling and
  truncation-error operators, linearized operator `linearizedOp`, and benchmark ODE liftings
  (forced linear oscillator, Duffing oscillator, nonlinear Klein--Gordon equation).
- `Papers/arxiv_2512_13631/SpectralDiff.lean` — 1D Fourier spectral differentiation properties on
  odd grids: zero row sums, exact action on resolved modes $|m| \le K$ (complex exponential, cosine,
  and sine), general aliasing formula (`centeredMod`), and the $\ell^1$ row-sum (Lebesgue) bound.
- `Papers/arxiv_2512_13631/TorusConsistency.lean` — Discrete Fourier orthogonality, unique
  bivariate trigonometric interpolation (`existsUnique_torusTrigInterpolant`), exact consistency of
  $\omega_1 \mathcal{D}_1 + \omega_2 \mathcal{D}_2$ on $(\mathbb{T}_{n_1,n_2})^n$ (Lemma 5.1, part
  1: `lemma_5_1_consistency_odd`) and on $k$-tori (`kTorusDiffOp_consistent_odd`), constant-shift
  rank deficiency (`ttsmResidual_shift_invariant_of_indep`), exactness and anchored uniqueness for
  the forced linear oscillator (`forcedOscillator_ttsm_exact_sol`,
  `forcedOscillator_ttsm_unique_with_anchor`), and rational independence of the benchmark frequency
  pairs `(1, √2)` and `(1, 0.97 + 0.03√2)`.
- `Papers/arxiv_2512_13631/TruncationError.lean` — Lemma 5.1 truncation-error bounds:
  de la Vallée Poussin / Jackson approximation on `AddCircle (2 * Real.pi)` yielding the sharp
  $C^s$ bound with $\log n_j$ (`lemma_5_1_algebraic_Cs_log`), the $C^{s+1}$ bound without $\log$
  (`lemma_5_1_algebraic_Cs_succ`), and Cauchy contour shifting on horizontal strips yielding the
  sharp half-width $\rho / 2$ spectral bounds (`lemma_5_1_spectral_half_rho`,
  `lemma_5_1_spectral_sub_half_rho`, `lemma_5_1_spectral_wider_strip`).
- `Papers/arxiv_2512_13631/Convergence.lean` — Theorem 5.2 convergence machinery: finite-dimensional
  inf--sup invertibility (`invertible_of_inf_sup`) and $\ell^\infty$ inverse bound
  (`norm_inv_mulVec_le_of_inf_sup`), global uniqueness and $1/c_0$ bound for affine forcing
  (`theorem_5_2_linear`, `theorem_5_2_linear_asymptotic`), uniform $C^1$ Jacobian continuity near
  the torus (`UniformC1NearTorus`, `uniformC1NearTorus_of_continuous`), and nonlinear Banach
  fixed-point local existence, uniqueness, and $2/c_0$ bound (`theorem_5_2_nonlinear_ball`,
  `theorem_5_2_asymptotic`).
- `Papers/arxiv_2512_13631/StabilityWitness.lean` — Explicit uniform $\ell^\infty$ inf--sup
  stability proof for $\mathcal{D}_1 + I$ via an exact trigonometric inverse kernel
  (`inf_sup_D1_add_one`) and joint non-vacuity witness (`theorem_5_2_hypotheses_nonvacuous`).
- `Papers/arxiv_2512_13631/MainConvergence.lean` — End-to-end Theorem 5.2 theorems combining
  Lemma 5.1 and Banach fixed-point stability (`theorem_5_2_algebraic_Cs_log`,
  `theorem_5_2_algebraic_Cs_succ`, `theorem_5_2_spectral_half_rho`,
  `theorem_5_2_spectral_sub_half_rho`, `theorem_5_2_spectral_wider_strip`, and affine
  `theorem_5_2_linear_*` counterparts), full joint non-vacuity on a genuinely nonlinear torus
  system (`theorem_5_2_end_to_end_nonlinear_nonvacuous`), and rational independence of the
  large-frequency-ratio pair `(2π/100, 1)` (`rationallyIndependent_large_ratio`).
- `Papers/arxiv_2512_13631/ErrataAlgebraic.lean` — Formal counterexamples for even-grid
  inconsistency (`erratum_even_grid_inconsistent`) and the missing $\log$ factor in
  `eq:algebraic-rate` on $C^2$ (`erratum_algebraic_rate_no_log_false`).
- `Papers/arxiv_2512_13631/ErrataSpectral.lean` — Formal counterexamples for the factor-of-2
  spectral decay exponent in `eq:spectral-rate` (`erratum_spectral_rate_literal_false`) and
  `eq:convergence-spectral` (`erratum_convergence_spectral_literal_false`), and for global
  uniqueness in nonlinear Theorem 5.2 (`erratum_global_uniqueness_false`).

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2512_13631.*`) |
| --- | --- |
| §2.1–2.2 Invariance equations (`eq:periodic_invariance`, `eq:torus_invariance`) | `SolvesPeriodicInvariance`, `SolvesTorusInvariance`, `periodic_invariance_to_ode`, `torus_invariance_to_ode` |
| §2.2 Rational independence (`eq:incommensurate`) | `RationallyIndependent` |
| §3 Classical TSM (`eq:time-spectral-D`) | `spectralDiffMatrix`, `spectralDiffMatrix_transpose`, `classicTsmResidual` |
| §4.1–4.2 Nodal & stacked TTSM (`eq:ts-collocation`, `eq:stacked-operators`, `eq:ts-residual`) | `ttsmNodalResidual`, `stackedDiff₁`, `stackedDiff₂`, `ttsmResidual`, `ttsmResidual_eq_ttsmNodalResidual` |
| §4.3 Rank deficiency & nodal anchor | `ttsmResidual_shift_invariant_of_indep`, `forcedOscillator_ttsm_unique_with_anchor` |
| §4.4 Extension to $k$-torus systems | `kTorusDiffOp`, `kTorusResidual`, `kTorusResidual_two_eq_ttsmNodalResidual`, `kTorusDiffOp_consistent_odd` |
| §5 Lemma 5.1 (`lem:consistency`): consistency | `existsUnique_torusTrigInterpolant`, `torusTrigPoly_diff_exact_odd`, `lemma_5_1_consistency_odd`; counterexample `erratum_even_grid_inconsistent` |
| §5 Lemma 5.1 (`eq:algebraic-rate`): algebraic rate | `lemma_5_1_algebraic_Cs_log` (sharp $C^s$), `lemma_5_1_algebraic_Cs_succ` ($C^{s+1}$); counterexample `erratum_algebraic_rate_no_log_false` |
| §5 Lemma 5.1 (`eq:spectral-rate`): spectral rate | `lemma_5_1_spectral_half_rho`, `lemma_5_1_spectral_sub_half_rho`, `lemma_5_1_spectral_wider_strip`; counterexample `erratum_spectral_rate_literal_false` |
| §5 Theorem 5.2 (`thm:convergence`, `eq:convergence-algebraic`, `eq:convergence-spectral`) | `theorem_5_2_algebraic_Cs_log`, `theorem_5_2_algebraic_Cs_succ`, `theorem_5_2_spectral_half_rho`, `theorem_5_2_spectral_sub_half_rho`, `theorem_5_2_spectral_wider_strip`, `theorem_5_2_linear_*`; counterexamples `erratum_convergence_spectral_literal_false`, `erratum_global_uniqueness_false` |
| §5 Remark 5.3 (`rem:stability`): stability witness & non-vacuity | `inf_sup_D1_add_one`, `theorem_5_2_hypotheses_nonvacuous`, `theorem_5_2_end_to_end_nonlinear_nonvacuous` |
| §6.1 Forced linear oscillator (`eq:examp_1`) | `forcedOscillatorTorusSol_solves_invariance`, `forcedOscillator_ttsm_exact_sol`, `forcedOscillator_ttsm_unique_with_anchor`, `rationallyIndependent_one_sqrt_two`, `rationallyIndependent_beat`, `rationallyIndependent_large_ratio` |
| §6.2–6.3 Duffing & Klein--Gordon liftings (`eq:duffing_torus_rhs`, `eq:kg_torus_rhs`) | `duffingForcing`, `duffing_invariance_to_ode`, `kleinGordonForcing`, `kleinGordon_invariance_to_ode` |
