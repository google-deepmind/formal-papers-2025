# Formalization of `arXiv:2511.13554v1`: Affine Volterra Hawkes iVi Simulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Efficient Simulation of Hawkes Processes using their Affine Volterra Structure* (`arXiv:2511.13554v1`, `CC BY 4.0`).

## Source & Attribution

- **Title**: *Efficient Simulation of Hawkes Processes using their Affine Volterra Structure*
- **Author(s)**: Eduardo Abi Jaber, Elie Attal, Dimitri Sotnikov
- **Copyright**: Copyright © 2025 Eduardo Abi Jaber, Elie Attal, Dimitri Sotnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13554v1 (`arXiv:2511.13554v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All compiled mathematical definitions, constructions, algorithms, lemmas, propositions, theorems, and corollaries in `main.tex` (Sections 1–5 and Appendices A–B) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, strictly inside `namespace Papers.arxiv_2511_13554`.

- **General convergence without $n_0 = 1$ or $\int_0^T K < 1$**: For every $T > 0$ and nonnegative $g_0, K \in L^1([0, T])$, `exists_n0_kernelWeight_zero_lt_one` furnishes $n_0 \ge 1$ such that $k_0^n = \int_0^{T/n} K(s)\,ds < 1$ for all $n \ge n_0$. Uniform moment bounds (`UniformMomentBounds.lean`), tightness (`Tightness.lean`), limit characterization (`LimitCharacterization.lean`, `LimitMartingale.lean`), and the weak convergence theorem (`theorem_convergence` and `tendsto_canonicalHawkesIviScheme` in `Convergence.lean`, stated in the joint single-time-change Skorokhod space $D([0, T], \mathbb{R} \times \mathbb{R})$) hold for general $T > 0$ and $L^1([0, T], \mathbb{R}_+)$ kernels.
- **Unconditional finite-horizon Hawkes uniqueness and time change**: Existence and uniqueness in law on `[0, T]` (`hawkesProcessOnIcc_uniqueness_in_law` in `HawkesUniqueness.lean`) and Meyer's finite-horizon random time-change theorem (`random_time_change_on_Icc` in `FiniteHorizonTimeChange.lean`) are proved completely from canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Local source discrepancies (repaired)**: One discrepancy in the motivational increment identity at `main.tex:234` and Equation `(2.2)` (`main.tex:250`, writing $N_t - N_r$ where the exact Fubini identity has $N_r - N_s$) is formally disproved via [`not_volterra_increment_eq_hawkesIncrementG_add_sub_right`](Papers/arxiv_2511_13554/DeterministicLemmas.lean) and replaced by the sharp identities [`volterra_increment_eq_hawkesIncrementG_add`](Papers/arxiv_2511_13554/DeterministicLemmas.lean) and [`volterra_increment_eq_hawkesIncrementG_add_stieltjes`](Papers/arxiv_2511_13554/DeterministicLemmas.lean). Additionally, the upper integration limit $t^n_{j+1}$ in Lemma 5.4 (`main.tex:1018`) is formalized unconditionally both in its sharp $t^n_j$ form ([`schemeLambda_gridPt_sub_le`](Papers/arxiv_2511_13554/MomentEstimates.lean)) and in the literal $t^n_{j+1}$ form for the paper's zero-extended kernel $\widetilde{K} = K\mathbf{1}_{[0, T]}$ ([`schemeLambda_gridPt_sub_le_succ_indicator`](Papers/arxiv_2511_13554/MomentEstimates.lean)). All downstream discretizations and proofs are unaffected. See [Formalization Notes](#formalization-notes).
- **Non-theorem empirical content**: Subsections 4.2–4.4 (Figures 1–11) present Monte Carlo simulation plots rather than mathematical claims, and Algorithm 3 (Ogata's thinning algorithm in Subsection 4.1) is classical background included in the paper for empirical runtime comparison.

## Module Map

Modules live under [Papers/arxiv_2511_13554/](Papers/arxiv_2511_13554/) (no umbrella module; top-level convergence entry point: [Convergence.lean](Papers/arxiv_2511_13554/Convergence.lean)).

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [KernelsBase.lean](Papers/arxiv_2511_13554/KernelsBase.lean) | Volterra convolution `kernelConv`, resolvent relation `IsVolterraResolventOn`, finite-horizon existence & resolvent intensity equivalence (`resolventG0`), grid weights `stepGridPt`, `stepWeight`, `quadAlphaFun` | Appendix A, Subsection 4.3 (Proposition 4.2) |
| [AppendixAKernels.lean](Papers/arxiv_2511_13554/AppendixAKernels.lean) | Explicit kernels and verified Volterra resolvent theorems for Exponential, Fractional, Gamma, Mittag-Leffler, and Tempered Mittag-Leffler families | Appendix A |
| [MarkovianVariants.lean](Papers/arxiv_2511_13554/MarkovianVariants.lean) | $\mathcal{O}(1)$ exponential Markov recursion `expMarkovAlpha` and $\mathcal{O}(m)$ sum-of-exponentials recursion `sumExpMarkovAlpha` coinciding with `quadAlphaFun` | Subsection 4.4 (Remark 4.3) |
| [IGProperties.lean](Papers/arxiv_2511_13554/IGProperties.lean) | Inverse Gaussian density match, moment recursion (`integral_id_ig`, `integral_pow_ig_rec`, `integral_sq_ig`), complex MGF (`complexMGF_id_ig_eq`), Michael–Schucany–Haas sampler (`hasLaw_michaelSchucanyHaas`), Riccati Taylor bound (`riccatiF_taylor_bound`), quadratic root (`igQuadraticRoot_satisfies`) | Subsection 2.2, Appendix B |
| [ResolventScheme.lean](Papers/arxiv_2511_13554/ResolventScheme.lean) | Cubic Riccati remainder `norm_riccatiFR_sub_quadratic_le`, resolvent IG root match, `ResolventIviScheme`, canonical Ionescu–Tulcea realization `canonicalResolventIviScheme`, $L^2$ bounds and one-step conditional moments | Subsection 4.3 (Algorithm 4) |
| [DeterministicLemmas.lean](Papers/arxiv_2511_13554/DeterministicLemmas.lean) | $L^1$ translation continuity modulus (`tendsto_l1TranslationModulus_nhdsGT_zero`), Volterra increment Fubini identities (`volterra_increment_eq_hawkesIncrementG_add`), and counterexample (`not_volterra_increment_eq_hawkesIncrementG_add_sub_right`) | Subsection 2.1, Lemma 5.9 |
| [RandomTimeChangeBase.lean](Papers/arxiv_2511_13554/RandomTimeChangeBase.lean) | Right-continuous generalized inverse `timeChangeTau`, optional sampling for counting compensator martingales, flat-interval constancy, right-continuous filtration extension | Theorem 4.1 infrastructure |
| [RandomTimeChange.lean](Papers/arxiv_2511_13554/RandomTimeChange.lean) | Meyer's random time-change theorem on $[0, \infty)$ (`random_time_change_of_isStochasticIntensity`): unit-rate Poisson process with independent increments | Theorem 4.1 ($[0, \infty)$) |
| [FiniteHorizonTimeChange.lean](Papers/arxiv_2511_13554/FiniteHorizonTimeChange.lean) | Finite-horizon random time-change theorem on $[0, T]$ (`random_time_change_on_Icc`) via independent unit-rate exponential restart extension | Theorem 4.1, Algorithm 2 |
| [SchemeBase.lean](Papers/arxiv_2511_13554/SchemeBase.lean) | Grid weights, discrete kernel measure $K^n$, IG transition kernel `igSchemeKernel`, scheme filtrations, `HawkesIviScheme`, canonical Ionescu–Tulcea model `canonicalHawkesIviScheme`, `SkorokhodD01` embeddings | Algorithm 1, Section 3 |
| [Scheme.lean](Papers/arxiv_2511_13554/Scheme.lean) | Stepwise $L^2$ estimates & conditional moments, martingality of $Z^n = N^n - \Lambda^n$ and $[Z^n] - ((k_0^n)^2 + (1 - k_0^n)^2)\Lambda^n$, discrete stochastic Volterra equation | Lemmas 5.1, 5.2, 5.3 |
| [MomentEstimates.lean](Papers/arxiv_2511_13554/MomentEstimates.lean) | Small-step threshold $n_0$ (`exists_n0_kernelWeight_zero_lt_one`), pathwise supremum identities on `SkorokhodD01`, variation inequalities (`schemeLambda_gridPt_sub_le`, `schemeLambda_gridPt_sub_le_succ`, `schemeLambda_gridPt_sub_le_succ_indicator`), Doob $L^2$ maximal bound | Lemma 5.4, Remark 5.5 |
| [UniformMomentBounds.lean](Papers/arxiv_2511_13554/UniformMomentBounds.lean) | Uniform $L^1$ and $L^2$ moment bounds over all step counts $n \ge 1$ and arbitrary realizations `HawkesIviScheme` for $\Lambda^n$, $Z^n$, and $N^n$ | Lemma 5.4, Remark 5.5 |
| [JumpFunctional.lean](Papers/arxiv_2511_13554/JumpFunctional.lean) | Maximum jump functional `maxJumpFunctional`, $J_1$-Lipschitz continuity, closedness of regular subsets of `SkorokhodD01`, Poisson tail bound, and asymptotic jump vanishing $\mathbb{P}(\sup \Delta N^n > 1) \to 0$ | Lemmas 5.11, 5.6 |
| [Tightness.lean](Papers/arxiv_2511_13554/Tightness.lean) | Continuity modulus & C-tightness of $(\Lambda^n)$, discrete optional stopping & Aldous criterion for $(Z^n)$, tightness of $(N^n)$ and $(\Lambda^n, N^n)$ | Lemma 5.7 |
| [VolterraStability.lean](Papers/arxiv_2511_13554/VolterraStability.lean) | Deterministic stability lemma: $L^1$ convergence of càdlàg $f_k \to f \in BV$ and $F_k = f_k * K^{n_k} \to F$ continuous implies $F = K * f$ | Lemma 5.10 |
| [HawkesUniqueness.lean](Papers/arxiv_2511_13554/HawkesUniqueness.lean) | Finite-horizon counting paths `IsCountingPathOnIcc`, counting measure on $(0, T]$, continuous `volterraMap`, Hawkes process specification `IsHawkesProcessOnIcc`, uniqueness in law via stochastic intensity | Section 1, Section 3 (Theorem 3.1 uniqueness) |
| [LimitCharacterization.lean](Papers/arxiv_2511_13554/LimitCharacterization.lean) | Weak accumulation point path regularity of $\Lambda$, counting-process properties of $N$, and $L^1$ Volterra residual convergence $\Lambda = G_0 + K * N$ | Lemma 5.8 (i)–(iii) |
| [LimitMartingale.lean](Papers/arxiv_2511_13554/LimitMartingale.lean) | Uniform $L^2$ weak convergence criterion, square-integrability of $\sup |N - \Lambda|$, and martingale property of $N - \Lambda$ w.r.t. raw and null-augmented filtrations | Lemma 5.8 (iv) |
| [Convergence.lean](Papers/arxiv_2511_13554/Convergence.lean) | Joint Skorokhod space `SkorokhodIcc T (ℝ × ℝ)` bridge (`pairD01ToIcc`, `schemePairIccLaw`), accumulation points as Hawkes processes, finite-horizon Hawkes existence via Prokhorov compactness, and main weak convergence theorem | Theorem 3.1 (`main.tex:337–347`) |

## Main Source Correspondence

| Source Item | Location | Lean Declaration(s) in `Papers.arxiv_2511_13554` |
| :--- | :--- | :--- |
| Algorithm 1 (Hawkes iVi scheme) | `main.tex:138–168` | `HawkesIviScheme`, `canonicalHawkesIviScheme` |
| Increment decomposition (Subsection 2.1, Equations (2.1)–(2.2)) | `main.tex:228–251` | `volterra_increment_eq_hawkesIncrementG_add`, `volterra_increment_eq_hawkesIncrementG_add_stieltjes`, `not_volterra_increment_eq_hawkesIncrementG_add_sub_right` (see [Formalization Notes](#formalization-notes)) |
| Second-order Riccati root (Subsection 2.2) | `main.tex:254–308` | `riccatiF`, `riccatiF_taylor_bound`, `igQuadraticRoot`, `igQuadraticRoot_satisfies` |
| **Theorem 3.1 (Weak convergence)** | `main.tex:337–347` | `theorem_convergence`, `tendsto_canonicalHawkesIviScheme`, `tendsto_schemePairIccLaw_of_isHawkesProcessOnIcc`, `exists_isHawkesProcessOnIcc`, `tendsto_schemePairD01Law_of_isHawkesProcessOnIcc` |
| Theorem 4.1 (Random time change) & Algorithm 2 | `main.tex:365–388` | `random_time_change_on_Icc`, `random_time_change_of_isStochasticIntensity` |
| Proposition 4.2 (Resolvent representation) & Algorithm 4 (Resolvent iVi) | `main.tex:566–622` | `integratedIntensity_resolvent_iff`, `norm_riccatiFR_sub_quadratic_le`, `resIgQuadraticRoot_satisfies`, `ResolventIviScheme`, `canonicalResolventIviScheme` |
| Markovian & multi-exponential variants (Subsection 4.4, Remark 4.3) | `main.tex:715–783` | `expMarkovAlpha_eq_quadAlpha`, `sumExpMarkovAlpha_eq_quadAlpha` |
| Lemma 5.1 (Moment estimates) | `main.tex:873–936` | `HawkesIviScheme.estimates_random_variables`, `HawkesIviScheme.condExp_Nhat_eq`, `HawkesIviScheme.condExp_Zhat_sq_eq` |
| Lemma 5.2 (Scheme martingales) | `main.tex:940–971` | `HawkesIviScheme.martingale_schemeZ`, `HawkesIviScheme.martingale_schemeQuadVar_sub`, `HawkesIviScheme.integral_schemeQuadVar_eq` |
| Lemma 5.3 (Discrete Volterra equation) | `main.tex:974–1000` | `HawkesIviScheme.schemeLambda_eq_volterra` |
| Lemma 5.4 (Process moment & variation bounds) & Remark 5.5 | `main.tex:1004–1106` | `HawkesIviScheme.schemeLambda_gridPt_sub_le`, `HawkesIviScheme.schemeLambda_gridPt_sub_le_succ`, `HawkesIviScheme.schemeLambda_gridPt_sub_le_succ_indicator`, `exists_uniform_bound_schemeLambda`, `exists_uniform_bound_schemeLambda_sq`, `exists_uniform_bound_schemeZ_sq`, `exists_uniform_bound_schemeCount`, `exists_uniform_bound_schemeCount_sq` |
| Lemma 5.6 (Multiple-jump probability bound) | `main.tex:1109–1158` | `HawkesIviScheme.measureReal_maxJumpFunctional_schemeCountD01_gt_one_le`, `tendsto_measureReal_maxJumpFunctional_schemeCountD01_gt_one` |
| Lemma 5.7 (Tightness) | `main.tex:1163–1211` | `isTightMeasureSet_schemeLambdaD01`, `ae_continuous_of_tendsto_schemeLambdaD01`, `isTightMeasureSet_schemeZD01`, `isTightMeasureSet_schemeCountD01`, `isTightMeasureSet_schemePairD01`, `lemma_tightness` |
| Lemma 5.8 (Limit characterization) | `main.tex:1216–1298` | `ae_limit_Lambda_props`, `ae_limit_count_props`, `ae_limit_volterra`, `martingale_limit_compensated_volterra`, `martingale_limit_compensated` |
| Lemma 5.9 ($L^1$ translation continuity) | `main.tex:1306–1323` | `tendsto_l1TranslationModulus_nhdsGT_zero`, `tendsto_integral_abs_translate_sub_div_atTop` |
| Lemma 5.10 (Volterra stability) | `main.tex:1328–1378` | `volterra_stability_equation` |
| Lemma 5.11 (Max-jump continuity) | `main.tex:1382–1405` | `lipschitzWith_maxJumpFunctional`, `continuous_maxJumpFunctional` |
| Appendix A (Kernels and resolvents) | `main.tex:1410–1454` | `isVolterraResolventOn_expKernel`, `isVolterraResolventOn_fracKernel`, `isVolterraResolventOn_gammaKernel`, `isVolterraResolventOn_mittagLefflerKernel`, `isVolterraResolventOn_temperedMittagLefflerKernel` |
| Appendix B (Inverse Gaussian properties & sampling) | `main.tex:1455–1499` | `igDensity_eq_inverseGaussianPDFReal`, `integral_id_ig`, `integral_pow_ig_rec`, `integral_sq_ig`, `complexMGF_id_ig_eq`, `hasLaw_michaelSchucanyHaas` |

## Verification

Built cleanly under Lean 4 (`v4.36.0`, `module` system) with zero `sorry`s, passing `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms` (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Paper: *Efficient Simulation of Hawkes Processes using their Affine Volterra Structure* — Eduardo Abi Jaber, Elie Attal, Dimitri Sotnikov (`arXiv:2511.13554v1`, `CC BY 4.0`).

### Summary

One repairable formula discrepancy appears in the motivational derivation of Subsection 2.1 (`main.tex` lines 234 and 250), and one boundary-limit nuance appears in the grid variation inequality of Lemma 5.4 (`main.tex` line 1018). Every main algorithm, kernel identity, moment estimate, tightness bound, stability lemma, random time-change theorem, and the weak convergence theorem (Theorem 3.1) in the paper holds as intended under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Volterra Integrated-Intensity Increment Decomposition (`main.tex:234` & Equation (2.2) at `main.tex:250`)

- **Location in source**: `main.tex`, Subsection 2.1 (`Approximating the dynamics`), unnumbered display at line 234 and Equation (2.2) at line 250.
- **Literal source claim**: Under the integrated intensity $\Lambda_t = \int_0^t g_0(s)\,ds + \int_0^t K(t-s) N_s\,ds$ and the $\mathcal{F}_s$-measurable drift term
  $$G_s(t) := \int_s^t g_0(r)\,dr + \int_0^s \int_s^t K(u-r)\,du\,dN_r,$$
  lines 234 and 250 write the increment decomposition as
  $$\Lambda_t - \Lambda_s = G_s(t) + \int_s^t K(t-r)\,(N_t - N_r)\,dr \qquad (s \le t \le T),$$
  and apply this formula on $[t_i^n, t_{i+1}^n]$ in Equation (2.2).
- **Counterexample (`Papers.arxiv_2511_13554.not_volterra_increment_eq_hawkesIncrementG_add_sub_right`)**: On the valid non-degenerate specification $T = 2$, $g_0 \equiv 0$, $K \equiv 1$, counting measure $\nu = \delta_{1/2}$ (a single jump at $\tau = 1/2$, so $N_r = \nu((0, r]) = \mathbf{1}_{[1/2, \infty)}(r)$), $s = 0$, and $t = 2$:
  - The exact increment is $\Lambda_2 - \Lambda_0 - G_0(2) = \int_0^2 \mathbf{1}_{[1/2, \infty)}(r)\,dr = \frac{3}{2}$,
  - whereas the literal integral $\int_0^2 K(2-r)(N_2 - N_r)\,dr = \int_0^2 \mathbf{1}_{[0, 1/2)}(r)\,dr = \frac{1}{2} \neq \frac{3}{2}$.
- **Exact mathematical repair**: Applying Fubini's theorem to $\int_s^t \int_{(s, u]} K(u-r)\,dN_r\,du$ over $\{(u, r) : s < r \le u \le t\}$ gives $\int_{(s, t]} \bigl(\int_r^t K(u-r)\,du\bigr)\,dN_r$, or in integrated counting-path form (replacing $N_t - N_r$ by $N_r - N_s$):
  $$\Lambda_t - \Lambda_s = G_s(t) + \int_s^t K(t-r)\,(N_r - N_s)\,dr = G_s(t) + \int_{(s, t]} \left(\int_r^t K(u-r)\,du\right) dN_r.$$
- **Impact on the rest of the paper**: None. When $s = t_i^n$, $t = t_{i+1}^n$, and the inner kernel weight $\int_r^{t_{i+1}^n} K(u-r)\,du$ in the Stieltjes form is approximated at the left endpoint $r \approx t_i^n$, the resulting discrete proxy $\int_{(t_i^n, t_{i+1}^n]} k_0^n\,dN_r = k_0^n \widehat{N}_{i,i+1}^n$ yields the exact $\widehat{\Lambda}_{i,i+1}^n = \alpha_i^n + k_0^n \widehat{N}_{i,i+1}^n$ used in Algorithm 1 and all subsequent sections.
- **Formalization**:
  - Counterexample: [`not_volterra_increment_eq_hawkesIncrementG_add_sub_right`](Papers/arxiv_2511_13554/DeterministicLemmas.lean)
  - Sharp Lebesgue identity: [`volterra_increment_eq_hawkesIncrementG_add`](Papers/arxiv_2511_13554/DeterministicLemmas.lean)
  - Sharp Stieltjes identity: [`volterra_increment_eq_hawkesIncrementG_add_stieltjes`](Papers/arxiv_2511_13554/DeterministicLemmas.lean)

---

### 2. Grid Variation Bound in Lemma 5.4 (`main.tex:1018`)

- **Location in source**: `main.tex`, Subsection 5.2 (`Estimates`), Lemma 5.4, Equation `(5.8)` (`main.tex:1018`).
- **Literal source claim**: For any $0 \le j < i \le n$, Lemma 5.4 states
  $$\Lambda^n_{t^n_i} - \Lambda^n_{t^n_j} \le G_0(t^n_i) - G_0(t^n_j) + \|N^n\|_\infty \left(\int_0^{t^n_{j+1}} |K(s + t^n_i - t^n_j) - K(s)|\,ds + \int_0^{t^n_i - t^n_j} K(s)\,ds\right).$$
- **Boundary detail past $T$**: Although $j < i \le n$ gives $t^n_{j+1} \le t^n_i \le T$, when $i = n$ and $s \in (t^n_j, t^n_{j+1})$ the shifted argument satisfies $s + t^n_n - t^n_j > T$ (reaching up to $T + T/n \le 2T$). Under $K \in L^1([0, T])$ alone, the value of $K$ beyond $T$ is unconstrained unless $K$ is extended by zero outside $[0, T]$ (writing $\widetilde{K} = K\mathbf{1}_{[0, T]}$, consistent with `main.tex:222`) or assumed locally integrable on $[0, 2T]$.
- **Sharp form and literal variants formalized**: In the discrete Volterra sum for $\Lambda^n_{t^n_j}$, the $m = j$ summand vanishes because $N^n_0 = 0$, so splitting the sum at $m = j$ uses only $m \in \{0, \dots, j-1\}$ and gives the strictly sharper upper integration limit $t^n_j$ unconditionally for every $K \in L^1([0, T])$, where $s + t^n_i - t^n_j \in [0, T]$ throughout. Since the integral of a nonnegative integrand increases from $[0, t^n_j]$ to $[0, t^n_{j+1}]$, the literal $t^n_{j+1}$ inequality also holds unconditionally for the zero-extended kernel $\widetilde{K} = K\mathbf{1}_{[0, T]}$ and directly for $K$ under `IntegrableOn K (Icc 0 (2 * T))`. All downstream tightness arguments in Lemma 5.7 use the bound uniformly on $[0, T]$.
- **Formalization**:
  - Sharp unconditional `[0, t_j^n]` bound: [`HawkesIviScheme.schemeLambda_gridPt_sub_le`](Papers/arxiv_2511_13554/MomentEstimates.lean)
  - Literal `[0, t_{j+1}^n]` bound for zero-extended kernel $\widetilde{K} = K\mathbf{1}_{[0, T]}$: [`HawkesIviScheme.schemeLambda_gridPt_sub_le_succ_indicator`](Papers/arxiv_2511_13554/MomentEstimates.lean)
  - Literal `[0, t_{j+1}^n]` bound under `IntegrableOn K (Icc 0 (2 * T))`: [`HawkesIviScheme.schemeLambda_gridPt_sub_le_succ`](Papers/arxiv_2511_13554/MomentEstimates.lean)
