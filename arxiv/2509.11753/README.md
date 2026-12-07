# Lean 4 Formalization of `arXiv:2509.11753`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Enrico Bernardi and Alberto Lanconelli, *"A note on Tricomi-type partial
differential equations with white noise initial condition"* (`arXiv:2509.11753v1` (2025),
*Journal of Differential Equations*, 2026).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Enrico Bernardi and Alberto Lanconelli, *"A note on Tricomi-type partial differential equations with
white noise initial condition"* (`arXiv:2509.11753v1`, DOI `10.1016/j.jde.2026.114176`, source file
`tricomiARXIV.tex`), together with the formal counterexamples
(proved strictly under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) and
amended formulations.

---

### 1. Missing Factor of `2` in `c_γ` (`tricomiARXIV.tex:195-209, 247-250`)

- **Affected locations (`tricomiARXIV.tex`, `arXiv:2509.11753v1`)**:
  - Eq. (1.7) and display definition of `c_γ` (`tricomiARXIV.tex:195-202`):
    $$p_Y(y) = c_\gamma (1 - y^2)^{-\gamma} \mathbf{1}_{(0, 1)}(y), \qquad
      c_\gamma := \frac{\Gamma(3/2 - \gamma)}{\sqrt{\pi}\,\Gamma(1 - \gamma)}.$$
  - Eq. (1.8) in Theorem 1.1 (`tricomiARXIV.tex:207-209`) and Eq. (1.11) in Theorem 1.3
    (`tricomiARXIV.tex:247-250`).
- **Note**:
  Because `Y` is supported on the positive unit interval `(0, 1)` rather than `(-1, 1)`,
  $$\int_0^1 (1 - y^2)^{-\gamma}\,dy = \frac{1}{2} B\!\left(\frac{1}{2}, 1 - \gamma\right)
    = \frac{\sqrt{\pi}\,\Gamma(1 - \gamma)}{2\,\Gamma(3/2 - \gamma)},$$
  so the literal constant `c_γ` gives $\int_0^1 p_Y(y)\,dy = 1/2 \neq 1$. At $\alpha = 0$
  ($\gamma = 0$), $c_0 = 1/2$, causing literal Eq. (1.8) to satisfy
  $u_t(0, x) = \frac{1}{2}\varphi(x)$ instead of $\varphi(x)$, and causing literal
  Eq. (1.11) to equal $\frac{1}{4}\int_{x-t}^{x+t} dB(y)$, half of the true wave
  solution Eq. (1.15) (`tricomiARXIV.tex:314-316`).
- **Formal counterexamples (standard Lean axioms only)**:
  - [`Papers.arxiv_2509_11753.tricomiBetaDensity_paper_integral_eq_half`](Papers/arxiv_2509_11753/DeterministicTricomi.lean)
    and [`Papers.arxiv_2509_11753.tricomiBetaDensity_paper_integral_ne_one`](Papers/arxiv_2509_11753/DeterministicTricomi.lean):
    for every `α ≥ 0`, the literal density `tricomiBetaDensity (cGammaPaper (gamma α)) (gamma α)`
    integrates to `1 / 2 ≠ 1` on `ℝ`.
  - [`Papers.arxiv_2509_11753.tricomi_integral_rep_paper_fails_ic`](Papers/arxiv_2509_11753/DeterministicTricomi.lean):
    for `α = 0` and `φ ≡ 1`, the literal Eq. (1.8) evaluates to `t / 2` for `t ≥ 0`,
    has `t`-derivative `1 / 2 ≠ 1` at `0`, and fails `IsClassicalTricomiSol 0 (fun _ ↦ 1)`.
  - [`Papers.arxiv_2509_11753.tricomiStochSolPaper_zero_eq_half_wave`](Papers/arxiv_2509_11753/WhiteNoiseSPDE.lean):
    at `α = 0`, the literal Eq. (1.11) equals `(1 / 2) * waveStochSol W`, has
    positive `L²(Ω)` distance squared `t / 8 > 0` from `waveStochSol W` for `t > 0`, and fails
    `SolvesTricomiStoch 0 W P B`.
- **Formalization**:
  Replace `c_γ` (`cGammaPaper`) by $c_\gamma^* = 2 c_\gamma = \frac{2\Gamma(3/2 - \gamma)}{\sqrt{\pi}\,\Gamma(1 - \gamma)}$ (`cGamma`). Under `cGamma`, `tricomiBetaMeasure α` is a probability measure on `ℝ` for every `α ≥ 0`, Theorem 1.1 holds as stated (`theorem_1_1_representation`), Theorem 1.3 satisfies Definition 1.2 (`tricomiStochSol_solves`), and at `α = 0` it agrees identically with Eq. (1.15) (`tricomiStochSol_zero_eq_waveStochSol`). Note that the Section 2 IBP step (`tricomiARXIV.tex:363-368`) cancels the `1/2` normalization internally when matching `c_γ` against `E[Y^2]`.

---

### 2. Section 2 Volterra Equation Nonuniqueness and Contraction Claim (`tricomiARXIV.tex:424-481`)

- **Affected locations (`tricomiARXIV.tex`, `arXiv:2509.11753v1`)**:
  - Eq. (2.4) (`tricomiARXIV.tex:424-427`) and restated uniqueness claim
    (`tricomiARXIV.tex:476-481`).
  - Fixed-point contraction argument for the operator
    $$\mathcal{T}(g)(t) := \sqrt{\frac{2L}{t}\int_0^t (t - s) s (g'(s))^2\,ds}, \qquad
      L = 3 - 2\gamma,$$
    on $X := \{g \in C^1([0, T]) \mid g(0) = 0\}$ with $\|g\| := \sup_{t \in [0,T]} |g'(t)|$
    (`tricomiARXIV.tex:428-475`).
- **Discrepancies**:
  1. **Nonuniqueness of Eq. (2.4)**:
     Both sides of $T g(T)^2 = 2L \int_0^T (T - s) s (g'(s))^2\,ds$ are homogeneous of degree `2`
     in `g`. For every `α ≥ 0`, `T > 0`, and scalar `c ∈ ℝ`, the function
     $g_c(t) = c\,\max(t, 0)^{\alpha/2 + 1}$ belongs to $C^1([0, T])$, satisfies $g_c(0) = 0$, and
     solves Eq. (2.4) identically on `[0, T]` (in particular `g₀ ≡ 0` and `g₁` are distinct
     solutions).
  2. **Failure of contraction for $\mathcal{T}$**:
     Since $\mathcal{T}$ is positively homogeneous of degree `1`, it cannot be a contraction on
     $X$ for small `T > 0` whenever a test ratio exceeds `1`. Explicitly, for any `α ≥ 0` and any
     `T > 0`, choosing an integer `p ≥ 1` with $(L - 2)(p + 1) > 1$ (which exists because
     $L = 3 - 2\gamma = \frac{2\alpha + 6}{\alpha + 2} > 2$) and taking $g_1(t) = t^{p+1}/(p + 1)$
     and $g_2 \equiv 0$ gives `‖g₁' - g₂'‖_{[0, T]} = T^p`, while
     $$|(\mathcal{T}(g_1))'(T) - (\mathcal{T}(g_2))'(T)|
       = \sqrt{\frac{L(p + 1)}{2p + 3}}\, T^p > T^p.$$
     In `tricomiARXIV.tex:466-469`, passing from $|\mathcal{T}(g_1)(t) - \mathcal{T}(g_2)(t)|$ to
     $\|\mathcal{T}(g_1) - \mathcal{T}(g_2)\| \leq K T^{1/2} \|g_1 - g_2\|$ does not hold as stated, since
     the denominator $\sqrt{I_1} + \sqrt{I_2}$ vanishes at zero functions or cancels the $t$-scaling
     of the numerator.
- **Formal counterexamples (standard Lean axioms only)**:
  - [`Papers.arxiv_2509_11753.section2_volterra_nonunique`](Papers/arxiv_2509_11753/DeterministicTricomi.lean):
    for every `α ≥ 0`, `T > 0`, and `c : ℝ`, `fun t ↦ c * (max t 0) ^ (α / 2 + 1)` solves
    Eq. (2.4) in `C^1([0, T])` with `g 0 = 0`, producing two distinct solutions (`c = 0` and
    `c = 1`).
  - [`Papers.arxiv_2509_11753.section2_volterra_operator_not_contraction`](Papers/arxiv_2509_11753/DeterministicTricomi.lean):
    for every `α ≥ 0` and `T > 0`, constructs `g₁, g₂ ∈ C^1(ℝ)` vanishing at `0` with
    `0 < |deriv (volterraOp α g₁) T - deriv (volterraOp α g₂) T|` strictly exceeding
    `sup_{t ∈ [0, T]} |deriv g₁ t - deriv g₂ t|`.
- **Formalization**:
  Because the first equation of the ODE system Eq. (2.3) (`tricomiARXIV.tex:391-397`) together
  with the second equation already implies $t\dot{\xi}(t)^2 = t^{\alpha+1}$ directly, the ODE
  solution satisfies $\xi = \pm \xi_\alpha$ (`solvesXiODE_unique_or_neg`, `solvesXiODE_unique`)
  without passing through Eq. (2.4) or a fixed-point argument for $\mathcal{T}$. Moreover, full
  PDE uniqueness of Eq. (1.5) for all classical solutions on `[0, ∞) × ℝ` holds
  unconditionally via the characteristic-cone energy $E(t) = \frac{1}{2}\int_{x_0 - (\xi(t_0) -
  \xi(t))}^{x_0 + (\xi(t_0) - \xi(t))} (t^{-\alpha} w_t^2 + w_x^2)\,dx$
  (`isClassicalTricomiSol_unique`), so Theorem 1.1 stands intact under the `c_γ` normalization
  repair in Item 1.

## Source & Attribution

- **Title**: *A note on Tricomi-type partial differential equations with white noise initial condition*
- **Author(s)**: Enrico Bernardi, Alberto Lanconelli
- **Copyright**: Copyright © 2026 Enrico Bernardi, Alberto Lanconelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11753v1 (`arXiv:2509.11753v1`); DOI: https://doi.org/10.1016/j.jde.2026.114176; *Journal of Differential Equations* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical results of `tricomiARXIV.tex` (Theorem 1.1,
Definition 1.2, Theorem 1.3, Theorem 1.5, Corollary 1.6, and the classical/perturbed wave
comparisons in Sections 1–3) are formalized in Lean 4 under **standard Lean axioms only**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Two repairable source discrepancies discovered during formalization (a missing factor of `2` in the
beta density constant `c_γ`, and a nonuniqueness/non-contraction gap in Section 2's Volterra proof
step) are formally disproved under standard Lean axioms and repaired with full downstream proofs; see
`## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2509_11753`, re-exported by
[`Papers/arxiv-2509.11753.lean`](Papers/arxiv_2509_11753/):

- [`DeterministicTricomi.lean`](Papers/arxiv_2509_11753/DeterministicTricomi.lean):
  - Probabilistic representation `tricomiSol` (Eq. (1.6)), repaired normalization
    `cGamma` (Eq. (1.7)), independent Rademacher–beta law `rademacherBetaMeasure`, kernel
    representation `tricomiSol_eq_integral` (Eq. (1.8)), `L^1`/`L^2` kernel
    integrability, Section 2 integration-by-parts identity `tricomi_expectation_ibp`, direct ODE
    uniqueness (`solvesXiODE_unique`), characteristic-cone PDE uniqueness
    (`isClassicalTricomiSol_unique`), and `theorem_1_1_representation` (Theorem 1.1).
  - Standard-Lean-axiom counterexamples for Note 1
    (`tricomiBetaDensity_paper_integral_eq_half`, `tricomi_integral_rep_paper_fails_ic`) and
    Note 2 (`section2_volterra_nonunique`, `section2_volterra_operator_not_contraction`).
- [`DeterministicComparison.lean`](Papers/arxiv_2509_11753/DeterministicComparison.lean):
  - Perturbed Tricomi Cauchy problem Eq. (3.1) (`tricomiPerturbedSol_isClassical`,
    `isClassicalTricomiPerturbedSol_unique`, singular kernel `tricomiPerturbedKernel` in `L^p(ℝ)`
    for `1 ≤ p < 2` and `∉ L^2(ℝ)` for `t > 0`).
  - Classical wave problem Eq. (1.14) (`waveSol_isClassical`, `isClassicalWaveSol_unique`,
    `waveKernel_memLp_two`) and Bessel-`J_0` perturbed wave problem Eq. (1.16)
    (`wavePerturbedSol_isClassical`, `isClassicalWavePerturbedSol_unique`,
    `wavePerturbedKernel_memLp_two`, `wavePerturbedKernel_l2_norm_sq`).
- [`MollifierNoise.lean`](Papers/arxiv_2509_11753/MollifierNoise.lean):
  - Smooth compactly supported mollifier sequences (`IsMollifierSeq`, `exists_isMollifierSeq`) and
    `L^p` approximate identity (`mollifyKernel_tendsto_eLpNorm`).
  - Gaussian white noise (`IsGaussianWhiteNoise`, `exists_isGaussianWhiteNoise`), continuous
    two-sided Brownian motion (`IsContinuousTwoSidedBM`, `exists_isContinuousTwoSidedBM`), Wiener
    integration by parts (`integral_neg_deriv_mul_B_ae_eq`), and Stochastic Fubini
    (`integral_mul_mollifiedWhiteNoise_ae_eq`).
- [`WhiteNoiseSPDE.lean`](Papers/arxiv_2509_11753/WhiteNoiseSPDE.lean):
  - Definition 1.2 (`SolvesTricomiStoch`), Theorem 1.3 (`theorem_1_3_tricomi_white_noise`,
    `tricomiStochSol_solves`, `solvesTricomiStoch_unique`), and Note 1 verification at `α = 0`
    (`tricomiStochSolPaper_zero_eq_half_wave`).
  - Theorem 1.5 ill-posedness for `V_{tt} = t^2 V_{xx} - V_x` via Fatou's lemma
    (`tricomiPerturbedStoch_no_measurable_limit`, `tricomiPerturbedStoch_not_exists`).
  - Classical wave and perturbed-wave white-noise well-posedness (`waveStochSol_solves`,
    `waveStochSol_eq_BM_diff`, `wavePerturbedStochSol_solves`, `wavePerturbedStochSol_integral_sq`)
    and joint non-vacuity (`white_noise_spde_nonvacuity`).
- [`FractionalNoiseSpace.lean`](Papers/arxiv_2509_11753/FractionalNoiseSpace.lean):
  - Fractional Hilbert space `FracSpace H` for `H ∈ (1/2, 1)`, Hardy–Littlewood–Sobolev embedding
    `L^{1/H}(ℝ) ↪ FracSpace H` (`exists_hls_bound_fracSpace`, `memFracSpace_of_memLp`),
    fractional Gaussian white noise (`IsFractionalWhiteNoise`, `exists_isFractionalWhiteNoise`),
    fractional Brownian covariance (`inner_fracIndicator`), and exact Euler Beta / Selberg-type
    evaluation (`tricomiPerturbedKernel_selberg_integral_eq`).
- [`FractionalWhiteNoiseSPDE.lean`](Papers/arxiv_2509_11753/FractionalWhiteNoiseSPDE.lean):
  - Continuous two-sided fractional Brownian motion (`IsContinuousTwoSidedFBM`,
    `exists_isContinuousTwoSidedFBM`), fractional Wiener integration by parts and Stochastic Fubini
    (`integral_neg_deriv_mul_BH_ae_eq`, `integral_mul_mollifiedFracWhiteNoise_ae_eq`), and
    Corollary 1.6 (`tricomiPerturbedFracSol_solves`, `solvesTricomiPerturbedFracSPDE_unique`,
    `tricomiPerturbedFracSol_variance`, `corollary_1_6_nonvacuity`).

## Verification

Build, lint, module-system, and axiom checks on the umbrella target:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2509_11753'
lake exe axioms --module 'Papers.arxiv_2509_11753'
```
