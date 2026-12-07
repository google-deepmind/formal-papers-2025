# Formalization of *Cutoff for non-negatively curved diffusions* (`arXiv:2501.01304v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Justin Salez, *Cutoff for non-negatively curved diffusions*, `arXiv:2501.01304v2` (`math.PR`, 2025), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Source work**: Justin Salez, *Cutoff for non-negatively curved diffusions*, `arXiv:2501.01304v2` (`https://arxiv.org/abs/2501.01304`).
- **Original copyright & license**: Copyright © 2025 Justin Salez, licensed under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`).
- **Disclaimer of warranties**: Provided without warranties of any kind, as specified in Section 5 of `CC BY 4.0` (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Adaptation notice**: This directory contains an AI-generated Lean 4 translation and formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and examples in `arXiv:2501.01304v2`; no endorsement by the original author is implied.

## Module Structure

- `Papers/arxiv_2501_01304.lean`: Root re-export module for `Papers.arxiv_2501_01304`.
- `Papers/arxiv_2501_01304/Defs.lean`: Information content $\mathcal{I}_X$, relative entropy $\mathrm{Ent}(X)$, varentropy $\mathrm{Varent}(X)$, total variation distance $\mathrm{tv}(X)$, mixing time $\mathrm{t}_{\mathrm{mix}}(\varepsilon)$, mixing window $\mathrm{w}_{\mathrm{mix}}(\varepsilon)$, worst-case mixing times, cutoff predicates, `IsNonnegCurvedDiffusion`, and `IsPositivelyCurvedDiffusion`.
- `Papers/arxiv_2501_01304/Lemmas.lean`: Lemma `lm:pinsker` (`lm_pinsker`), Lemma `lm:gap` (`lm_gap`), propagated mixing estimate (`tmix_le_propagated`), varentropy mixing window (`wmix_le_varentropy_window`), local and uniform Bakry–Émery Poincaré inequalities (`local_poincare`, `uniform_poincare`), Bakry–Émery $\lambda \ge \kappa$ spectral gap bound (`spectralGap_ge_curvature`, `IsPositivelyCurvedDiffusion.isSpectralGap`), and Lemma `lm:diff` (`limsup_slope_left_ent_le`, `hasDerivAt_ent`, `limsup_slope_left_ent_le_sq`, `limsup_slope_left_ent_le_sq_pos`).
- `Papers/arxiv_2501_01304/Main.lean`: Theorem `th:main` (`th_main`), Corollary `co:main` (`co_main`), Theorem `th:positive` (`th_positive`, `cutoff_positive`), and worst-case extensions (`worstCase_th_main`, `worstCase_th_positive`, `worstCase_co_main`, `worstCase_cutoff_positive`).
- `Papers/arxiv_2501_01304/Examples.lean`: Example `ex:1` (Langevin diffusion in a convex potential on $\mathbb{R}^d$ and 1D Ornstein–Uhlenbeck specialization) and Example `ex:2` (Langevin diffusion on compact and non-compact weighted Riemannian manifolds with $\mathrm{Ric} + \nabla^2 U \ge \kappa g$).
- `Papers/arxiv_2501_01304/OrnsteinUhlenbeck.lean`: Non-degenerate 1D Ornstein–Uhlenbeck realization on $L^2(\mathcal{N}(0, 1))$ witnessing `IsPositivelyCurvedDiffusion` (`isPositivelyCurvedDiffusion_ou`), strict positivity $\mathrm{t}_{\mathrm{mix}}(1 - \varepsilon) > 0$ (`tmix_ou_pos`), diverging mixing times (`tendsto_tmix_ou_atTop`), and total-variation cutoff (`hasCutoff_ou_seq`).

## Paper-to-Lean Correspondence

| Paper label / location | Lean declaration (`Papers.arxiv_2501_01304`) |
|---|---|
| Section 1, `eq:mu`–`def:L`, Example `ex:1` ($\mathbb{R}^d$ & 1D OU) | `langevinEuclideanGenerator`, `ex1_euclidean_carreDuChamp`, `ex1_euclidean_chain_rule`, `ex1_euclidean_ibp_weighted`, `ex1_euclidean_symmetric_weighted`, `ex1_euclidean_bochner`, `ex1_generator_formula`, `ex1_carreDuChamp_formula`, `ex1_chain_rule`, `ex1_cdPos_contraction`, `ex1_cdZero_contraction` |
| Section 1, Example `ex:2` (weighted Riemannian manifolds) | `ex2_generator_formula`, `ex2_symmetric_weighted_hasCompactSupport`, `ex2_symmetric_weighted`, `ex2_carreDuChamp_formula`, `ex2_chain_rule`, `ex2_bochner_cdPos` |
| Section 1, $\mathrm{t}_{\mathrm{mix}}(\varepsilon), \mathrm{w}_{\mathrm{mix}}(\varepsilon)$ | `tvDistProb`, `tvProfile`, `tmix`, `wmix` |
| Section 1, Theorem `th:main` | `th_main` |
| Section 1, Corollary `co:main` | `HasCutoff`, `co_main` |
| Section 1, Theorem `th:positive` & positive-curvature cutoff | `IsPositivelyCurvedDiffusion`, `th_positive`, `cutoff_positive` |
| Section 1, Worst-case mixing times & cutoff | `worstCaseTmix`, `worstCaseWmix`, `HasWorstCaseCutoff`, `worstCase_th_main`, `worstCase_th_positive`, `worstCase_co_main`, `worstCase_cutoff_positive` |
| Section 2, $\mathcal{I}_X, \mathrm{Ent}(X), \mathrm{Varent}(X)$ | `infoContent`, `ent`, `varent`, `varent_eq_variance_infoContent` |
| Section 2, Lemma `lm:pinsker` | `lm_pinsker` |
| Section 2, Lemma `lm:gap` & `(gap:t)` | `lm_gap`, `tmix_le_propagated`, `wmix_le_varentropy_window` |
| Section 2, `(local)` & `l. 327` | `local_poincare`, `uniform_poincare`, `spectralGap_ge_curvature`, `IsPositivelyCurvedDiffusion.isSpectralGap` |
| Section 2, Lemma `lm:diff` & `(diff)` | `limsup_slope_left_ent_le`, `hasDerivAt_ent`, `limsup_slope_left_ent_le_sq`, `limsup_slope_left_ent_le_sq_pos` |
| Non-degenerate 1D Ornstein–Uhlenbeck realization | `ouDensity`, `ouDensityLp`, `isPositivelyCurvedDiffusion_ou`, `tmix_ou_pos`, `tendsto_tmix_ou_atTop`, `hasCutoff_ou_seq` |

## Formalization & Regularity Notes

1. **Boundary case $t_0 := \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon) = 0$ in Theorem `th:main`**:
   In Section 2 (`draft.tex`, lines 308–322), the proof writes $\log(t / t_0)$ and optimizes at $t = t_0 + \sqrt{2 t_0 / (\lambda \varepsilon^3)}$, implicitly assuming $t_0 > 0$. `th_main` handles both $t_0 > 0$ and the boundary case $t_0 = 0$ explicitly (when $t_0 = 0$, the differential inequality implies $\mathrm{Ent}(X_t) \le 1/\varepsilon$ for all $t > 0$, and sending $t \to 0^+$ in `(gap:t)` gives $\mathrm{w}_{\mathrm{mix}}(\varepsilon) = \mathrm{t}_{\mathrm{mix}}(\varepsilon) \le 3 / (\lambda \varepsilon^3)$). In `OrnsteinUhlenbeck.lean`, `tmix_ou_pos` proves $t_0 > 0$ unconditionally for every $x_0 \in \mathbb{R}$, exercising the main $t_0 > 0$ branch.
2. **Upper left Dini derivative vs. classical two-sided derivative in Lemma `lm:diff`**:
   Because $t \mapsto \mathrm{Ent}(X_t)$ is antitone and right-continuous on $(0, \infty)$ under the minimal semigroup hypotheses of `IsNonnegCurvedDiffusion`, its upper left Dini derivative unconditionally satisfies $\limsup_{s \to t^-} \frac{\mathrm{Ent}(X_s) - \mathrm{Ent}(X_t)}{s - t} \le -\frac{\mathrm{Varent}(X_t)}{2t}$ (`limsup_slope_left_ent_le`), which suffices to integrate the inverse-logarithmic differential inequality. When $t \mapsto \log f_t$ is continuous in $L^2(\mu)$ at $t$, classical two-sided differentiability `HasDerivAt` also holds (`hasDerivAt_ent`).
3. **Dense ergodic core in `IsPositivelyCurvedDiffusion`**:
   To derive the global spectral gap $\lambda \ge \kappa$ (`IsPositivelyCurvedDiffusion.isSpectralGap`) used in Theorem `th:positive` (`th_positive`) and its cutoff consequence (`cutoff_positive`) without an extra `IsSpectralGap P κ` binder, `IsPositivelyCurvedDiffusion` includes `cdPos_core` witnessing $CD(\kappa, \infty)$ on a $P$-invariant dense ergodic core $C \subseteq \mathrm{Dom}(L)$ (instantiated in `OrnsteinUhlenbeck.lean` by `ProbabilityTheory.gaussianPolyCore`).
