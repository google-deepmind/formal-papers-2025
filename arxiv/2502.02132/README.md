# Formalization of *How Memory in Optimization Algorithms Implicitly Modifies the Loss* (`arXiv:2502.02132v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statements in Cattaneo and Shigida, *How Memory in Optimization Algorithms Implicitly Modifies the Loss* ([`arXiv:2502.02132v3`](https://arxiv.org/abs/2502.02132)), `momentum.tex`, whose literal phrasing requires refinement to hold under the stated hypotheses.

### 1. Diagonal Second-Partial Decay Exponent in Lemma H.1 (`lem:memory-dec`)

- **Source location**: `momentum.tex`, Appendix H, Lemma H.1 (`\label{lem:memory-dec}`, lines `1061-1086`, display `eq:kljlja` at line `1072`).
- **Literal source claim**: Under `ass:fn-as-a-func-of-mom-vars` (`HasMomentumVarForm`), there exists a constant $C_\gamma > 0$ such that the second-order lag partial derivatives satisfy
  $$\left|\frac{\partial^2 F_r^{(n)}}{\partial \theta_i^{(n - k_1)} \partial \theta_j^{(n - k_2)}}\right| \leq C_\gamma \left(\max_\ell \beta_\ell\right)^{k_1 + k_2}$$
  for all $n \geq 0$ and all $k_1, k_2 \in \{0, \ldots, n\}$.
- **Reason the literal bound fails along $k_1 = k_2$**: In the chain-rule expansion (`momentum.tex:1084`), differentiating $\boldsymbol{F}^{(n)} = \boldsymbol{\Phi}(\boldsymbol{m}_1^{(n+1)}, \ldots, \boldsymbol{m}_L^{(n+1)})$ twice with respect to $\boldsymbol{\theta}^{(n - k_1)}$ and $\boldsymbol{\theta}^{(n - k_2)}$ produces two terms:
  1. An off-diagonal/outer term involving second derivatives of $\boldsymbol{\Phi}$ multiplied by $\beta_{\ell_1}^{k_1} \beta_{\ell_2}^{k_2}$, which decays as $(\max_\ell \beta_\ell)^{k_1 + k_2}$.
  2. A diagonal inner term (present whenever $k_1 = k_2$) involving first derivatives of $\boldsymbol{\Phi}$ and second derivatives of $\boldsymbol{g}_\ell^{(n - k_1)}$, which carries only a **single** factor $\beta_\ell^{k_1}$ rather than $\beta_\ell^{2 k_1}$.
  When $k_1 = k_2 = n \to \infty$ and $\boldsymbol{\Phi}$ has nonzero first derivatives while $\boldsymbol{g}_\ell$ has nonzero second derivatives for some $\ell$ with $\beta_\ell > 0$, the ratio $\beta_\ell^n / (\max_m \beta_m)^{2 n}$ diverges to $+\infty$ when $\beta_\ell = \max_m \beta_m > 0$, so no finite constant $C_\gamma$ can dominate the diagonal second derivatives.
- **Compiling formal counterexample**: [`lem_memory_dec_literal_counterexample`](Papers/arxiv_2502_02132/MomentumVariables.lean#L721) in [`MomentumVariables.lean`](Papers/arxiv_2502_02132/MomentumVariables.lean) instantiates all standing assumptions of `HasMomentumVarForm` on $d = 1$, $L = 1$, $\mathcal{D} = (-1, 1)$, $\mathcal{M} = (-3, 3)$, $\beta = 1/2$, $b = 1$, $g(\theta) = \theta^2$, and $\Phi(m) = m$. At the origin $\theta = 0$ and diagonal lag $k_1 = k_2 = n$,
  $$\left|\frac{\partial^2 F^{(n)}}{\partial (\theta^{(0)})^2}(0, \ldots, 0)\right| = 2 \cdot \left(\frac{1}{2}\right)^n,$$
  which strictly exceeds $C_\gamma (1/2)^{2 n}$ for sufficiently large $n$ for every $C_\gamma > 0$.
- **Formalization**: Replacing $(\max_\ell \beta_\ell)^{k_1 + k_2}$ by
  $$\gamma_{k_1, k_2} := C_\gamma \left(\sqrt{\rho}\right)^{k_1 + k_2}$$
  for $\rho = \max_\ell \beta_\ell$ (when $\max_\ell \beta_\ell > 0$) or any $\rho \in [\max_\ell \beta_\ell, 1)$ absorbs the diagonal $\beta_\ell^{k_1} = (\sqrt{\beta_\ell})^{2 k_1}$ contribution while preserving the weighted summability condition $\sum_{k_1, k_2 \geq 1} \gamma_{k_1, k_2} k_1 k_2 < \infty$ (`eq:summability`). This amended bound and the resulting `IsMemoryDecaying` conclusion are proved under standard Lean axioms in [`momFun_hasMemoryDecayBounds`](Papers/arxiv_2502_02132/MomentumVariables.lean#L527), [`momFun_hasMemoryDecayBounds_max`](Papers/arxiv_2502_02132/MomentumVariables.lean#L673), and [`momFun_isMemoryDecaying`](Papers/arxiv_2502_02132/MomentumVariables.lean#L692).

## Source & Attribution

- **Title**: *How Memory in Optimization Algorithms Implicitly Modifies the Loss*
- **Author(s)**: Matias D. Cattaneo, Boris Shigida
- **Copyright**: Copyright © 2026 Matias D. Cattaneo, Boris Shigida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02132 (`arXiv:2502.02132v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, assumption, example, theorem, lemma, corollary, and proof argument in `momentum.tex` (`arXiv:2502.02132v3`, compiled lines `1-1654`) is formalized in `namespace Papers.arxiv_2502_02132` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatizations and no `sorry`.

The formalization reuses shared upstream mathematical carriers from `Mathlib`, `TauCeti`, and `PaperLib`, including `Convex.taylorRemainder_eq_integral_fderiv_fderiv_of_convex` (`PaperLib.Analysis.Convex.HessianTaylor`) for the second-order Lagrange/integral remainder, `Optimization.smoothedNorm` (`PaperLib.Optimization.FirstOrder.SmoothedNorm`) for the coordinate-smoothed $\ell_1$ norm `‖·‖_{1,ε}`, `Fin d → ℝ` (`ℓ_∞` norm) and `EuclideanSpace ℝ (Fin d)` (`ℓ_2` gradient norm), and `Equiv.Perm (Fin (n + 1))` for random mini-batch permutations.

Non-mathematical empirical sections in the appendix—namely the deep neural network training experiments and plots in Appendix J (`sec:empirical-evaluations`, Figures 1–6) and the software/hardware/dataset descriptions in Appendix K (`sec:exp-details-and-licenses`)—are outside the scope of mathematical theorem formalization, though the exact analytical memoryless AdamW, bias-corrected Lion-$\mathcal{K}$, and perturbed Lion equations stated in Appendix K (`momentum.tex:1390-1419`) are formally proved.

Two mathematical clarifications recorded during formalization:

1. **Lemma H.1 (`lem:memory-dec`)**: As detailed in `## Formalization Notes`, the literal second-partial bound $\gamma_{k_1, k_2} = C_\gamma (\max_\ell \beta_\ell)^{k_1 + k_2}$ (`momentum.tex:1072`) fails along the diagonal $k_1 = k_2$ due to second derivatives of $g_\ell^{(n - k_1)}$. We commit a formal counterexample (`lem_memory_dec_literal_counterexample`) and prove the adjusted formulation using $(\sqrt{\rho})^{k_1 + k_2}$ for $\rho \in [\max_\ell \beta_\ell, 1)$, which preserves weighted summability and all downstream corollaries.
2. **Example 1.5 vs. Example 1.1 step-size scaling**: With $\mathcal{K}(x) = \|x\|_2^2 / 2$, $\rho_1 = \rho_2 = \beta$, and $\lambda = 0$, the normalized-EMA factor $(1 - \rho_2)$ in `ex:lion-K` (`momentum.tex:526`) makes `lionKF` equal `(1 - β) • heavyBallF L β`, so the two trajectories coincide identically under the learning-rate rescaling $h \mapsto (1 - \beta) h$ (`memoryIter_lionKF_heavyBall_eq`).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [Papers/arxiv_2502_02132.lean](Papers/arxiv_2502_02132/) | Root module exporting the full `Papers.arxiv_2502_02132` formalization |
| [Defs.lean](Papers/arxiv_2502_02132/Defs.lean) | History vectors/domains, coordinate & lag derivatives, `memoryIter` (`eq:general-iteration`), `correctionTerm` (`eq:correction-function-general-def`), `memorylessIter` (`eq:memoryless-iteration`), `HasMemoryDecayBounds`, `IsMemoryDecaying` (`ass:form-of-fn`, `eq:summability`) |
| [LocalErrorBound.lean](Papers/arxiv_2502_02132/LocalErrorBound.lean) | Section 3 / Appendix F uniform $O(h^3)$ one-step approximation bound (`th:general-momentum-methods`, `memoryless_oneStep_error_bound`) |
| [GlobalErrorBound.lean](Papers/arxiv_2502_02132/GlobalErrorBound.lean) | Section 3 / Appendix G finite-horizon $O(h^2)$ global error induction (`cor:global-error`, `global_memoryless_error_bound`) |
| [MomentumVariables.lean](Papers/arxiv_2502_02132/MomentumVariables.lean) | Appendix C (`ass:fn-as-a-func-of-mom-vars`), amended Lemma H.1 + `lem_memory_dec_literal_counterexample`, Lemma H.2 (`lem:decaying-sums`), full-batch correction limit |
| [ModifiedEquationsAndMiniBatch.lean](Papers/arxiv_2502_02132/ModifiedEquationsAndMiniBatch.lean) | Section 5.1 modified ODEs and heavy-ball ODE recovery; Section 5.2 & Appendix E exact mini-batch permutation expectation (`miniBatch_perm_expectation_cov_eq`) and modified loss |
| [AdaptiveExamples.lean](Papers/arxiv_2502_02132/AdaptiveExamples.lean) | `smoothedL1Norm` (via `Optimization.smoothedNorm`), AdamW (`ex:adamw`, Lemma I.2, Appendix K), and NAdamW (`ex:nadamw`) |
| [FirstOrderExamples.lean](Papers/arxiv_2502_02132/FirstOrderExamples.lean) | Heavy-Ball (`ex:heavy-ball`, `eq:hb-mod-loss`, Lemma I.1) and Nesterov AGD (`ex:nesterov`) |
| [LionExample.lean](Papers/arxiv_2502_02132/LionExample.lean) | Lion-$\mathcal{K}$ (`ex:lion-K`), heavy-ball rescaling relation, Lemma I.3 (`lionK_global_error_bound`), and uniform asymptotic convergence (`lionK_correctionTerm_uniform_tendsto`) |
| [LionAndComparisons.lean](Papers/arxiv_2502_02132/LionAndComparisons.lean) | Section 4 AdamW $\varepsilon \to 0^+$ modified loss (`adamwModifiedLoss`), Xie–Li Lemma 3.8 box KKT equivalence (`isBoxKKT_iff_xie_li`), bias-corrected smoothed Lion (`lionKBiasCorrF`), and finite-$n$ / asymptotic AdamW vs. smoothed Lion/Signum coincidence (`adamw_eq_smoothedLion_finite`, `memorylessIter_adamw_eq_lionKBiasCorr_smoothedL1`) |
| [NonVacuity.lean](Papers/arxiv_2502_02132/NonVacuity.lean) | Concrete `d = 2` joint-satisfiability and non-degeneracy witnesses across Theorem 3.2, Corollary 3.3, Lemmas I.1–I.3, Section 4 KKT & coincidence, and Sections 5.1–5.2 |
