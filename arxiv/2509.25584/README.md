# Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in `arXiv:2509.25584v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models*
- **Author(s)**: Max Hartman, Vidhata Jayaraman, Moulik Choraria, Akhil Bhimaraju, Lav R. Varshney
- **Copyright**: Copyright © 2026 Max Hartman, Vidhata Jayaraman, Moulik Choraria, Akhil Bhimaraju, Lav R. Varshney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25584 (`arXiv:2509.25584v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom footprint**: Every declaration in `Papers.arxiv_2509_25584` depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or open-conjecture hypotheses.
- **Formalized mathematical content**: All compiled definitions, mathematical constructions, algorithms, lemmas, propositions, theorems, and corollaries in `example_paper.tex` (`arXiv:2509.25584v2`), including:
  - Cosine distance and the four redundancy notions: geometric (Definition 1), proximal (Definition 2), functional (Definition 3), and informational (Definition 4).
  - Optimal and finite-sample empirical geometric-to-functional redundancy bounds (Theorems 1 and 2, with Appendix A.2 proofs).
  - Distance-based Fano inequalities and informational redundancy bounds: Duchi–Wainwright continuum Fano inequality (Theorem 3), Braun–Pokutta mutual-information lower bound (Theorem 4), and conditional-entropy Fano inequality / proximal-to-informational redundancy (Corollary 4).
  - Tail-integration proximal-to-geometric redundancy (Proposition 1), Markov-chain relative-entropy identity (Lemma 4), and Pinsker informational-to-functional redundancy bounds for discrete random variables and Markov kernels with relative differential entropy lower bounds (Theorem 5, with Appendix A.2 proof).
  - Layered multimodal VLM dynamics (Section 4.1), empirical redundancy and visual-attention-ratio (VAR) definitions (Sections 4.2.1 and 4.2.4), label-free skippable-layer selection (Algorithm 1), Late Entry (Theorem 6) and Early Exit (Lemma 5) approximation error bounds, Hoeffding finite-sample concentration for empirical functional redundancy (Theorem 7), and partial information decomposition / BROJA unique-information definitions and identities (Lemma 6, Appendix A.3).
- **Empirical evaluation boundary & formalization conventions**:
  - Empirical VLM evaluations on LLaVA, DeepSeek-VL, and Qwen-2.5-VL across VQA/captioning benchmarks, spectral-norm scatter plots, and dataset protocols (Sections 4.2–4.3 and Appendices A.4, B–E) report experimental measurements rather than mathematical claims.
  - In the Late Entry (Theorem 6) and Early Exit (Lemma 5) error bounds, `LayerSkipping.lean` provides general truncated geometric-sum bounds (`lateEntry_error_le_sum`, `earlyExit_error_le_sum`) valid for all Lipschitz constants `lam`, unit-ratio specializations (`lam = 1`), and closed-form quotient bounds under the non-degeneracy guard `lam ≠ 1`. Standard measurability, integrability, and positive ball-measure hypotheses used implicitly in continuous/discrete information-theoretic manipulations are stated explicitly on Lean's measure-theoretic and Hilbert-space carriers.
  - Three boundary and totalization conditions in compiled theorem statements are documented under `## Formalization Notes` below.

## Formalization Notes

This section records three boundary and totalization conditions in compiled statements of Max Hartman, Vidhata Jayaraman, Moulik Choraria, Akhil Bhimaraju, and Lav R. Varshney, *"Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models"* (`arXiv:2509.25584v2`, `example_paper.tex`), together with their formalized repairs and compiling counterexamples in `Papers.arxiv_2509_25584`.

### 1. Upper threshold condition `t < 1` in Proposition 1

- **Compiled location**: Section 3.4, Proposition 1 (`example_paper.tex`, lines 225–228) and Appendix A.2 (`example_paper.tex`, lines 674–686) in `arXiv:2509.25584v2`.
- **Statement discrepancy**: Proposition 1 states that for any symmetric function $\rho : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ with $0 \le \rho \le 1$,
  $$\mathbb{P}[\rho(X, Y) > t] < \frac{\epsilon - t}{1 - t} \implies \mathbb{E}[\rho(X, Y)] < \epsilon,$$
  without restricting $t < 1$. In the proof (`example_paper.tex`, lines 680–684), the integral $\int_0^1 \mathbb{P}[D > s]\,\mathrm{d}s$ is split at $t \in [0, 1]$ and the strict inequality $\mathbb{P}[D > t] < (\epsilon - t)/(1 - t)$ is multiplied by $1 - t$, which preserves $<$ only when $1 - t > 0$ (i.e., $t < 1$). Even when $1 - t \neq 0$, for $t > 1$ (for example $t = 2$ and $\epsilon = 1/2$), the right-hand side is $(\epsilon - t)/(1 - t) = 3/2 > 0$, while $0 \le \rho \le 1$ forces $\mathbb{P}[\rho(X, Y) > 2] = 0 < 3/2$ even when $\mathbb{E}[\rho(X, Y)] = 1 \ge \epsilon$.
- **Counterexample & formalized repair**:
  - Counterexample on unit-norm vectors in `EuclideanSpace ℝ (Fin 2)` using normalized cosine distance $\rho = \frac{1}{2}\mathrm{cosineDist} \in [0, 1]$, $t = 2$, and $\epsilon = 1/2$: `Papers.arxiv_2509_25584.prop_probgeo_counterexample_of_gt_one` in [`ProximalAndCosine.lean`](Papers/arxiv_2509_25584/ProximalAndCosine.lean).
  - Repaired statements with $t < 1$: `Papers.arxiv_2509_25584.integral_lt_of_prob_gt_lt`, `Papers.arxiv_2509_25584.isGeometricRedundant_of_prob_gt_lt`, and `Papers.arxiv_2509_25584.isGeometricRedundant_of_isProximalRedundant` in [`ProximalAndCosine.lean`](Papers/arxiv_2509_25584/ProximalAndCosine.lean).

### 2. Non-strict `≤` vs. strict `<` when Lipschitz constants (and estimator errors) vanish in Theorems 1 and 2

- **Compiled location**: Section 3.2, Theorem 1 (`example_paper.tex`, lines 190–196) and Theorem 2 (`example_paper.tex`, lines 202–208), together with their Appendix A.2 restatements and proofs (Theorem 1 at lines 687–722 and Theorem 2 at lines 724–742 of `example_paper.tex`) in `arXiv:2509.25584v2`.
- **Statement discrepancy**: Theorems 1 and 2 state strict inequalities
  $$\mathbb{E}\!\left[\|\mathbb{E}[Z \mid X_\ell] - \mathbb{E}[Z \mid X_{\ell-1}]\|_2^2\right] < 2(\alpha^2 + \beta^2)\epsilon$$
  and
  $$\mathbb{E}\!\left[\|\hat{f}_\ell(X_\ell) - \hat{f}_{\ell-1}(X_{\ell-1})\|_2^2\right] < 3\eta_\ell + 3\eta_{\ell-1} + 6(\alpha^2 + \beta^2)\epsilon$$
  for arbitrary non-negative Lipschitz constants $\alpha, \beta \ge 0$ and $\epsilon > 0$ (whereas the final lines of the appendix proofs at `example_paper.tex` lines 721 and 740 write non-strict $\le$). In line 717 of `example_paper.tex`, multiplying $\mathbb{E}[\|X_{\ell-1} - X_\ell\|_2^2] < \epsilon$ by $\beta^2$ and $\alpha^2$ preserves strict inequality only when $\alpha^2 + \beta^2 > 0$. When $\alpha = \beta = 0$ (for example when $Z$ is constant or independent of $(X_\ell, X_{\ell-1})$, and $\eta_\ell = \eta_{\ell-1} = 0$ in Theorem 2), both sides vanish ($0 < 0$ fails) even when $\epsilon > 0$ and $\mathbb{E}[\rho(X_{\ell-1}, X_\ell)] < \epsilon / 2$.
- **Counterexamples & formalized repairs**:
  - Counterexamples on unit-norm vectors in `EuclideanSpace ℝ (Fin 2)` with $\epsilon = 1 > 0$: `Papers.arxiv_2509_25584.thm_copying_strict_counterexample_of_zero_lip` and `Papers.arxiv_2509_25584.thm_empcopy_strict_counterexample_of_zero_err_and_lip` in [`ProximalAndCosine.lean`](Papers/arxiv_2509_25584/ProximalAndCosine.lean).
  - Unconditional non-strict bounds ($\le$, matching `example_paper.tex` lines 721 and 740) and strict bounds ($<$ under $0 < \alpha^2 + \beta^2$, resp. $0 < \eta_\ell + \eta_{\ell-1} + \alpha^2 + \beta^2$): `Papers.arxiv_2509_25584.functionalRedundant_le_of_geometricRedundant`, `Papers.arxiv_2509_25584.functionalRedundant_of_geometricRedundant`, `Papers.arxiv_2509_25584.empiricalFunctionalRedundant_le_of_geometricRedundant`, and `Papers.arxiv_2509_25584.empiricalFunctionalRedundant_lt_of_geometricRedundant` in [`FunctionalRedundancy.lean`](Papers/arxiv_2509_25584/FunctionalRedundancy.lean).

### 3. Removable singularity `λ = 1` in Theorem 6 and Lemma 5

- **Compiled location**: Appendix A.2, Theorem 6 (`example_paper.tex`, lines 856–870; proof lines 872–897) and Lemma 5 (`example_paper.tex`, lines 899–904; proof lines 905–937) in `arXiv:2509.25584v2`.
- **Statement note**: Theorem 6 and Lemma 5 write closed-form geometric-series quotients $(\lambda^L - 1)/(\lambda - 1)$ and $(\lambda^{n-L-1} - 1)/(\lambda - 1)$ without explicitly excluding the removable singularity $\lambda = 1$ (which evaluates to $0$ under Lean's division-by-zero totalization).
- **Formalized statements**: [`LayerSkipping.lean`](Papers/arxiv_2509_25584/LayerSkipping.lean) proves the unguarded truncated geometric-sum bounds valid for all $\lambda \ge 0$ (`Papers.arxiv_2509_25584.lateEntry_error_le_sum`, `Papers.arxiv_2509_25584.earlyExit_error_le_sum`), the exact $\lambda = 1$ specializations (`Papers.arxiv_2509_25584.lateEntry_error_le_of_one`, `Papers.arxiv_2509_25584.earlyExit_error_le_of_one`), and the closed-form quotient bounds guarded by `lam ≠ 1` (`Papers.arxiv_2509_25584.lateEntry_error_le_of_ne_one`, `Papers.arxiv_2509_25584.earlyExit_error_le_of_ne_one`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Definitions.lean`](Papers/arxiv_2509_25584/Definitions.lean) | `cosineDist`, `IsGeometricRedundant`, `IsProximalRedundant`, `IsFunctionalRedundant`, `IsInformationalRedundant`, `VlmLayer`, Late Entry / Early Exit trajectories, empirical metrics (`avgAdjCosineDist`, `proximalProb`, `visualAttentionRatio`), `findLateEntryLayer` / `findEarlyExitLayer`, `PidDecomposition`, and `brojaUni`. |
| [`ProximalAndCosine.lean`](Papers/arxiv_2509_25584/ProximalAndCosine.lean) | Metric/Hilbert norm lemmas (Lemmas 1–3), proximal-to-geometric redundancy (Proposition 1), and boundary counterexamples for `## Formalization Notes`. |
| [`FunctionalRedundancy.lean`](Papers/arxiv_2509_25584/FunctionalRedundancy.lean) | Hilbert-space MMSE projection optimality of `MeasureTheory.condExp`, optimal and empirical geometric-to-functional redundancy bounds (Theorems 1 and 2), and unit-sphere non-vacuity witness. |
| [`InformationalRedundancy.lean`](Papers/arxiv_2509_25584/InformationalRedundancy.lean) | Duchi–Wainwright continuum Fano inequality (Theorem 3), Braun–Pokutta mutual-information lower bound (Theorem 4), and conditional-entropy Fano inequality (Corollary 4). |
| [`MarkovKLAndPinsker.lean`](Papers/arxiv_2509_25584/MarkovKLAndPinsker.lean) | Conditional probability laws, discrete and Markov-kernel relative-entropy chain rules (Lemma 4), and pointwise Pinsker–total-variation conditional expectation bound. |
| [`InfoToFunctional.lean`](Papers/arxiv_2509_25584/InfoToFunctional.lean) | Informational-to-functional redundancy bounds (Theorem 5) in discrete and continuous Markov-kernel settings via `condRelDiffEntropy`, plus intended-domain non-vacuity witnesses. |
| [`LayerSkipping.lean`](Papers/arxiv_2509_25584/LayerSkipping.lean) | Late Entry (Theorem 6) and Early Exit (Lemma 5) layer-skipping error bounds. |
| [`GeneralizationAndPID.lean`](Papers/arxiv_2509_25584/GeneralizationAndPID.lean) | Hoeffding finite-sample concentration bound (Theorem 7) and partial information decomposition / BROJA unique-information theorems (Lemma 6, Appendix A.3). |
