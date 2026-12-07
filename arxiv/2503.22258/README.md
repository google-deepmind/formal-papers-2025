# Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau Envelopes (`arXiv:2503.22258v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory of *Diffusion at Absolute Zero* (DAZ) from Habring, Falk, Zach, and Pock (`arXiv:2503.22258v3`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization conventions relative to the compiled text of Andreas Habring, Alexander Falk, Martin Zach, and Thomas Pock, *Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau Envelopes [journal paper]* (`arXiv:2503.22258v3`, `main.tex`), together with compiling Lean counterexamples in `Papers/arxiv_2503_22258/ErrataCounterexamples.lean` and the formalized statements in `Papers/arxiv_2503_22258/`.

---

### 1. Convex ULA Step-Size Bound & Finite-Valued Potential Setting (Theorem 4.5, `main.tex:464–472`)

- **Source location**: `main.tex:464–472` (§4.1, Theorem 4.5, `arXiv:2503.22258v3`).
- **Note**:
  1. **Step-size restriction & standing Gibbs integrability**: As stated, Theorem 4.5 asserts geometric ergodicity of the ULA chain `dazKernel F G t τ` without restricting the step size $\tau > 0$ (`"$\tau$ sufficiently small"`, namely $0 < \tau < 2 / (L_F + t^{-1})$, is omitted from the statement), and allows Lipschitz $G$ without repeating the §1 standing integrability condition $\int \exp(-(F+G))\,\mathrm{d}x < \infty$ (`main.tex:68`).
  2. **Finite-valued $G$ specialization**: While Theorem 4.5 recalls from Durmus–Moulines–Pereyra (2018) the hypothesis "$G$ proper, convex, and l.s.c." (`main.tex:465`), which in general permits extended-real values $(-\infty, +\infty]$, the paper's standing setting (`main.tex:68`) and §3 definitions (`main.tex:213–233`) work with finite-valued potentials $F, G : \mathbb{R}^d \to [0, \infty)$ (or $\mathbb{R}$). Accordingly, `thm_convex_ula_ergodic`, `thm_convex_ula_tendsto_tvDist`, and `thm_convex_ula` formalize Theorem 4.5 for finite-valued convex `G : Euc(d) → ℝ` (for which convexity on all of $\mathbb{R}^d$ automatically implies continuity, lower semicontinuity, and properness).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum1_oversized_step_no_invariant`: On $\mathbb{R}^1$, $F(x) = \frac{1}{2}\|x\|^2$ ($L_F = 1$) and $G = 0$ satisfy the §1 standing properness assumption (`StandingPotential F 0`), global convexity, and smoothness, yet for $t = 1$ and step size $\tau = 3 > 2 / (L_F + t^{-1}) = 1$, `dazKernel F 0 1 3` admits no invariant probability measure (supplemented by `erratum1_flat_potential_no_invariant` confirming sharpness of the §1 standing condition $\int \exp(-(F+G)) < \infty$ when $F = G = 0$).
- **Amended formalization**: `thm_convex_ula_ergodic` (`ConvexErgodicity.lean`), `thm_convex_ula_tendsto_tvDist`, and `thm_convex_ula` (`ErgodicitySmallT.lean`) impose $0 < \tau < 2 / (L_F + t^{-1})$ and explicit $\int \exp(-(F+G)) < \infty$ for finite-valued convex `G : Euc(d) → ℝ`.

---

### 2. Small-$t$ Convergence Quantifier Order & Complexity (Theorem 4.15, `main.tex:677–786`)

- **Source location**: `main.tex:677–682` (Theorem 4.15), `main.tex:775`, and `main.tex:785` (`arXiv:2503.22258v3`).
- **Discrepancies**:
  1. **Quantifier order (`main.tex:681`)**: The statement places $\exists N \in \mathbb{N}$ before $\forall \tau \in (0, \bar{\tau}(\varepsilon))$, asserting a $\tau$-independent iteration count $k > N$. Since $k$ discrete steps of step size $\tau$ evolve for physical time $k\tau$, any fixed $N$ fails to mix when $\tau \to 0^+$; in general the required threshold scales as $N(\varepsilon, \tau) = \lfloor T(\varepsilon)/\tau \rfloor = \mathcal{O}((-\log \varepsilon)/\tau)$.
  2. **Dimension factor (`main.tex:775`)**: The proof writes $\mathbb{E}_{Z \sim \mathcal{N}(0, I_d)}[\|Z\|^2] = 1$ instead of $d$.
  3. **Iteration complexity typo (`main.tex:785` vs. `main.tex:682`)**: While the theorem statement (`main.tex:682`) writes $\bar{\tau} = \mathcal{O}(-\log^{-1}(\varepsilon)\varepsilon^2)$ and $N = \mathcal{O}(\log^2(\varepsilon)\varepsilon^{-2})$, the proof conclusion (`main.tex:785`) contains a typo writing $k = \mathcal{O}(\log^2(\varepsilon)\varepsilon^2)$ (which tends to $0$ as $\varepsilon \to 0^+$, rather than $\mathcal{O}(\log^2(\varepsilon)\varepsilon^{-2})$ for $\tau \asymp \bar{\tau}(\varepsilon)$).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum2_quantifier_order_counterexample`, `erratum2_quantifier_order_event_counterexample`: On $\mathbb{R}^1$ with $F(x) = \frac{1}{2}\|x\|^2$, $G = 0$, $\rho_G = 1$, $M = 1$, $t_{\max} = \frac{1}{2}$, $t = \frac{1}{2} < 1/\rho_G$, and $x_0 = 1$, `StandingPotential`, `RegularAssumptions`, and `IsSuperexponential` all hold, yet for any $\bar{\tau} > 0$ and $N \in \mathbb{N}$, choosing $k = N + 1$ and sufficiently small $\tau \in (0, \bar{\tau})$ leaves $|\delta_{x_0} R_\tau^k(A) - \pi^{1/2}(A)| \ge \frac{3}{8}$ (and $\mathrm{tvDist} \ge \frac{3}{8} > \frac{1}{4}$).
  - `erratum2_gaussian_moment_and_log_order`: Establishes $\mathbb{E}_{Z \sim \mathcal{N}(0, I_2)}[\|Z\|^2] = 2 \ne 1$ and $\lim_{\varepsilon \to 0^+} (\log \varepsilon)^2 \varepsilon^2 = 0$.
- **Amended formalization**: `prop_erg_small_t` and `tendsto_tvDist_small_t` (`ErgodicitySmallT.lean`) formalize the step-dependent threshold $N(\varepsilon, \tau)$, the exact $d$-dimensional second moment $d$, $\bar{\tau}(\varepsilon) \asymp (-\log \varepsilon)^{-1}\varepsilon^2$, and $N(\varepsilon, \tau) \le c_N (\log \varepsilon)^2 \varepsilon^{-2}$ on the upper step-size window $\tau \in [\bar{\tau}(\varepsilon)/2, \bar{\tau}(\varepsilon))$ (representing $\tau \asymp \bar{\tau}(\varepsilon)$).

---

### 3. Gaussian Consistency Constants (Remark 4.23, `main.tex:926–934`)

- **Source location**: `main.tex:929–932` (Remark 4.23, `arXiv:2503.22258v3`).
- **Note**: For $F \equiv 0$ and $G(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^d$, Remark 4.23 gives $Z_t = (2\pi(1+t)^2)^{d/2}$, $K_{\mathrm{max}} = Z_{t_{\max}}$, and the displayed TV Lipschitz bound $\frac{K_{\mathrm{max}}}{2Z_0}(1 + \frac{Z_{t_{\max}}}{Z_0}) = \frac{1}{2}(1+t_{\max})^d(1+(1+t_{\max})^d) = \frac{1}{2}(1+t_{\max})^d + (1+t_{\max})^{2d}$ (whereas $M_G^t(x) = \frac{\|x\|^2}{2(1+t)}$ gives $Z_t = (2\pi(1+t))^{d/2}$, $\phi(s) = s$ for $d > 0$, $K_{\mathrm{max}} = \int \|x\|^2 \exp(-M_G^{t_{\max}}(x))\,\mathrm{d}x = d(1+t_{\max})Z_{t_{\max}}$, and $\frac{K_{\mathrm{max}}}{2 Z_0}(1 + \frac{Z_{t_{\max}}}{Z_0}) = \frac{d}{2}(1+t_{\max})^{d/2 + 1}(1 + (1+t_{\max})^{d/2})$).
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum3_remark422_exact_values` evaluates $d = 1, t_{\max} = 1$, proving $Z_1 = \sqrt{4\pi} \ne \sqrt{8\pi}$, $K_{\mathrm{max}} = 2\sqrt{4\pi} \ne Z_1$, and Lipschitz constant $\sqrt{2}(1 + \sqrt{2})$ differing from both displayed Remark 4.23 expressions $\frac{1}{2}(1+1)^1(1+(1+1)^1) = 3$ and $\frac{1}{2}(1+1)^1 + (1+1)^{2\cdot 1} = 5$.
- **Amended formalization**: `moreauEnv_half_norm_sq`, `gibbsNormalizer_half_norm_sq`, `phiBound_half_norm_sq`, `integral_phiBound_sq_half_norm_sq`, and `lipschitzConstant_half_norm_sq` (`Consistency.lean`).

---

### 4. Zero-Temperature Gradient Limit Without $\rho_G t < 1$ (Proposition 4.26, `main.tex:1132–1178`)

- **Source location**: `main.tex:1132–1178` (Proposition 4.26, `arXiv:2503.22258v3`).
- **Note**: Proposition 4.26 assumes only weak convexity of $G$ and arbitrary $t > 0$, asserting everywhere differentiability of $M_G^t$ and $\nabla G_T^t \to \nabla M_G^t$ as $T \to 0^+$. When $t \ge 1 / \rho_G$, $\mathrm{prox}_{tG}(x)$ can be multi-valued and $M_G^t$ need not be differentiable everywhere.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum4_non_differentiable_moreau_and_zero_score` constructs $G(x) = \frac{1}{4}(\|x\|^2 - 1)^2$ on $\mathbb{R}^1$ (satisfying `StandingPotential 0 G`, $1$-weak convexity, `ConvexOutsideBall 2 G`, `IsSuperexponential G`, and everywhere differentiable locally Lipschitz $\nabla G$) at $t = 2 > 1/\rho_G = 1$: both $\pm 2^{-1/2} \in \mathrm{prox}_{2G}(0)$, $M_G^2$ is not Fréchet differentiable at $0$, while $\nabla G_T^2(0) = 0$ for all $T > 0$ by odd symmetry.
- **Amended formalization**: `tendsto_gradient_diffusionPotential` and `tendstoUniformlyOn_gradient_diffusionPotential` (`ZeroTemperature.lean`) add the threshold $0 < t < 1 / \rho_G$, under which $\mathrm{prox}_{tG}(x)$ is a singleton and $M_G^t$ is everywhere differentiable.

---

### 5. Total-Variation Distance Normalization (`main.tex:245–247` vs. `main.tex:908`)

- **Source location**: `main.tex:245–247` (§3 Probability) and `main.tex:908` (Proof of Proposition 4.22).
- **Note**: Section 3 (`main.tex:245–247`) defines $\|\mu - \nu\|_{\mathrm{TV}} = \sup_{A \in \mathcal{B}(\mathbb{R}^d)} |\mu(A) - \nu(A)|$, whereas the proof of Proposition 4.22 (`main.tex:908`, `911–923`) uses the $L^1$ / signed-measure total-variation norm $\|\pi^s - \pi^t\|_{\mathrm{TV}} = \int |\pi^s(x) - \pi^t(x)|\,\mathrm{d}x = 2 \sup_{A \in \mathcal{B}(\mathbb{R}^d)} |\pi^s(A) - \pi^t(A)|$ to obtain the Lipschitz constant $\frac{K_{\mathrm{max}}}{2Z_0}(1 + \frac{Z_{t_{\max}}}{Z_0})$.
- **Formalization convention**: The Lean development uses Mathlib's canonical `MeasureTheory.tvDist`, which equals $2 \sup_A |\mu(A) - \nu(A)| = \int |\mathrm{d}(\mu - \nu)|$ (matching `main.tex:908`). Consequently, every proved upper bound (`thm_convex_ula_ergodic`, `thm_convex_ula`, `prop_ergodic1`, `prop_erg_small_t`, `gibbsMeasure_lipschitz_tvDist`) is strictly stronger by a factor of $2$ than the $\sup_A$ normalization (made explicit in `gibbsMeasure_lipschitz_event_tv` in `Consistency.lean`), convergence-to-$0$ limits (`thm_convex_ula_tendsto_tvDist`, `tendsto_tvDist_small_t`, `tendsto_tvDist_diffusionGibbsMeasure`) are unchanged, and `erratum2_quantifier_order_event_counterexample` establishes the eventwise lower bound $|\delta_{x_0} R_\tau^k(A) - \pi^{1/2}(A)| \ge \frac{3}{8}$ directly so it holds under both normalizations.

## Source & Attribution

- **Title**: *Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau Envelopes [journal paper]*
- **Author(s)**: Andreas Habring, Alexander Falk, Martin Zach, Thomas Pock
- **Copyright**: Copyright © 2025 Andreas Habring, Alexander Falk, Martin Zach, Thomas Pock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22258 (`arXiv:2503.22258v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article (`arXiv:2503.22258v3`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the compiled mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical remarks in §§1, 3, 4, and Appendix A of `main.tex` (excluding empirical numerical experiments in §5, algorithm pseudocode in Appendix B, and uncompiled commented or post-`\end{document}` source text). None of the formalized definitions, statements, or proofs depend on figure files.

- **Under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - All Moreau regularity, proximal coercivity, superexponentiality preservation, measurable selection, Foster–Lyapunov drift, and Doeblin minorization results (`Defs`, `MoreauRegularity`, `ProximalAsymptotics`, `ErgodicityDiscrete`, including arbitrary-$t$ geometric ergodicity `prop_ergodic1`).
  - Convex-case discrete ergodicity and uniform exponential Lyapunov moments (`ConvexErgodicity`: `thm_convex_ula_ergodic`, `thm_convex_ula_uniform_moment`).
  - Consistency of the regularized Gibbs curve (`Consistency`: `moreauEnv_hasDerivAt_time`, `moreauEnv_hamilton_jacobi`, `moreauEnv_lipschitz_time`, `gibbsNormalizer_lipschitz_time`, `gibbsMeasure_lipschitz_tvDist`, `gibbsMeasure_lipschitz_event_tv`, `gibbsMeasure_holder_generalWassersteinDist`, and the Gaussian identities in Remark 4.23).
  - Zero-temperature diffusion limits (`ZeroTemperature`: `tendsto_diffusionPotential`, `tendstoUniformlyOn_diffusionPotential`, `tendsto_tvDist_diffusionGibbsMeasure`, `hasGradientAt_diffusionPotential`, `tendsto_gradient_diffusionPotential`, and `tendstoUniformlyOn_gradient_diffusionPotential`).
  - Small-$t$ and convex stationary total-variation convergence (`ErgodicitySmallT`: `thm_convex_ula_tendsto_tvDist`, `thm_convex_ula`, `prop_erg_small_t`, `tendsto_tvDist_small_t`), proved via `PaperLib.Probability.MarkovProcess.LangevinErgodicity` (`ProbabilityTheory.robertsTweedie_langevin_quad_ergodic`, `ProbabilityTheory.robertsTweedie_langevin_exp_ergodic`, and `ProbabilityTheory.durmusMoulines_ula_langevin_tvDist`).
  - Nonconvex intended-domain witnesses (`Witnesses`: `witness_zeroTempTV_nonconvex`, `witness_doubleWell_instantiates_main_theorems`) and Notes #1–#4 counterexamples (`ErrataCounterexamples`).

## Section-to-Module Mapping

| Paper Section / Result | Source Location (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1 Standing potential ($F, G \ge 0$, properness) | `68` | `Defs.lean` | `StandingPotential`, `dazPotential`, `gibbsNormalizer`, `gibbsMeasure` |
| §3–§4 Subdifferential, Moreau envelope, prox inclusion, Lemma 4.1, Remark 4.2 | `209–385` | `Defs.lean`, `MoreauRegularity.lean`, `ErgodicityDiscrete.lean` | `regSubdiff`, `moreauEnv`, `proxSet`, `nonconvexity`, `nonconvexity_moreauEnv_le`, `nonconvexity_eq_zero_iff`, `eq_smul_sub_of_hasGradientAt_moreauEnv` |
| §4 & §4.1 Assumption 4.3, Remark 4.4, ULA kernel | `390–462` | `Defs.lean`, `MoreauRegularity.lean`, `ProximalAsymptotics.lean` | `phiBound`, `RegularAssumptions`, `ConvexOutsideBall`, `proxSel`, `dazDrift`, `dazKernel`, `measurable_proxSel`, `linear_growth_of_convexOutsideBall`, `integrable_exp_neg_dazPotential` |
| §4.1 Convex ULA convergence (Theorem 4.5, repaired) | `464–472` | `ConvexErgodicity.lean`, `ErgodicitySmallT.lean` | `thm_convex_ula_ergodic`, `thm_convex_ula_uniform_moment`, `thm_convex_ula_tendsto_tvDist`, `thm_convex_ula` |
| §4.1 & App. A Small-$t$ and exterior Moreau regularity (Lemmas 4.6–4.7, 4.9, 4.13, A.1–A.2; Corollaries 4.8, 4.10–4.11; Definition 4.12) | `481–545`, `1601–1858` | `MoreauRegularity.lean`, `ProximalAsymptotics.lean` | `continuousOn_proxSel_small_t`, `hasGradientAt_moreauEnv_small_t`, `lipschitzWith_gradient_moreauEnv_small_t`, `prox_coercive`, `moreau_diffble_outside`, `convexOutsideBall_dazPotential`, `isSuperexponential_dazPotential`, `prox_growth_bound`, `bddAbove_phiBound` |
| §4.1 Arbitrary-$t$ discrete ergodicity (Theorem 4.14) | `547–619` | `ErgodicityDiscrete.lean` | `isSmallSetDoeblinMinorized_ulaKernel`, `prop_ergodic1` |
| §4.1 Small-$t$ TV convergence & step sizes (Theorem 4.15, Remark 4.17) | `677–825` | `ErgodicitySmallT.lean` | `hasGradientAt_dazPotential_small_t`, `lipschitzWith_dazDrift_small_t`, `uniform_second_moment_dazKernel_small_t`, `prop_erg_small_t`, `tendsto_tvDist_small_t`, `rmk_step_size_large_t`, `rmk_step_size_small_t` |
| §4.2 & App. A Consistency of DAZ (Lemma 4.18, Remark 4.19, Proposition 4.20, Corollary 4.21, Proposition 4.22, Remark 4.23) | `853–934`, `1782–1811` | `Consistency.lean` | `moreauEnv_hasDerivAt_time`, `moreauEnv_hamilton_jacobi`, `moreauEnv_lipschitz_time`, `gibbsNormalizer_lipschitz_time`, `gibbsMeasure_lipschitz_tvDist`, `gibbsMeasure_lipschitz_event_tv`, `gibbsMeasure_holder_generalWassersteinDist`, `gibbsNormalizer_half_norm_sq`, `integral_phiBound_sq_half_norm_sq`, `lipschitzConstant_half_norm_sq` |
| §4.3 Zero-temperature diffusion limits (Propositions 4.24–4.26) | `957–1178` | `ZeroTemperature.lean` | `diffusionPotential`, `diffusionGibbsMeasure`, `tendsto_diffusionPotential`, `tendstoUniformlyOn_diffusionPotential`, `tendsto_tvDist_diffusionGibbsMeasure`, `hasGradientAt_diffusionPotential`, `tendsto_gradient_diffusionPotential`, `tendstoUniformlyOn_gradient_diffusionPotential` |
| Non-vacuity witnesses & formalization-note counterexamples | — | `Witnesses.lean`, `ErrataCounterexamples.lean` | `witness_doubleWell_instantiates_main_theorems`, `witness_zeroTempTV_nonconvex`, `erratum1_*`–`erratum4_*` |

## Main Source Repairs

Details, compiling counterexamples, and amended statements appear in `## Formalization Notes`:
1. **Convex ULA (Theorem 4.5, `main.tex:464–472`)**: Explicit step-size stability bound $0 < \tau < 2 / (L_F + t^{-1})$, explicit §1 properness $\int \exp(-(F+G))\,\mathrm{d}x < \infty$, and specialization to finite-valued convex $G : \mathbb{R}^d \to \mathbb{R}$ matching `main.tex:68`.
2. **Small-$t$ complexity (Theorem 4.15, `main.tex:677–786`)**: Step-dependent iteration threshold $N(\varepsilon, \tau)$ in the quantifier order $\forall \varepsilon > 0,\, \exists \bar{\tau}(\varepsilon) > 0,\, \forall \tau \in (0, \bar{\tau}(\varepsilon)),\, \exists N(\varepsilon, \tau)$, $d$-dimensional Gaussian second moment $\mathbb{E}\|Z\|^2 = d$, and $N = \mathcal{O}(\log^2(\varepsilon)\varepsilon^{-2})$ on the upper step-size window $\tau \in [\bar{\tau}(\varepsilon)/2, \bar{\tau}(\varepsilon))$.
3. **Gaussian consistency constants (Remark 4.23, `main.tex:929–932`)**: Exact $Z_t = (2\pi(1+t))^{d/2}$, $K_{\mathrm{max}} = d(1+t_{\max})Z_{t_{\max}}$, and TV Lipschitz constant $\frac{d}{2}(1+t_{\max})^{d/2+1}(1+(1+t_{\max})^{d/2})$.
4. **Zero-temperature score convergence (Proposition 4.26, `main.tex:1132–1178`)**: Additional small-time condition $0 < t < 1 / \rho_G$ ensuring $\mathrm{prox}_{tG}(x)$ is single-valued and $M_G^t$ is everywhere differentiable.
5. **Total-variation normalization (`main.tex:245–247` vs. `main.tex:908`)**: Mathlib's `tvDist` ($2 \sup_A |\mu(A) - \nu(A)| = \int |\mathrm{d}(\mu - \nu)|$) matches `main.tex:908`, strengthening all proved upper bounds by a factor of $2$ relative to $\sup_A |\mu(A) - \nu(A)|$.
