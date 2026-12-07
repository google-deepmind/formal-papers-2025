# New Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2505.20219v2` in namespace `Papers.arxiv_2505_20219`. All
definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks in the compiled
paper are formalized and proved from first principles under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

### Source Paper Notes and Statement Refinements (`arXiv:2505.20219v2`)

This document records five localized statement refinements encountered while formalizing Francesco
Orabona and Ryan D'Orazio, *"New Perspectives on the Polyak Stepsize: Surrogate Functions and
Negative Results"* (`arXiv:2505.20219v2`, `main.tex`). In every instance, the paper's underlying
surrogate-function argument is mathematically sound and carries through once the intended
subgradient qualification, constant factor, or recursion exponent is written out explicitly. Each
item below lists the compiled `main.tex` location, a constructive counterexample to the literal
wording proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), a
non-vacuity verification of the hypotheses, and the corresponding repaired theorem(s) in
`Papers.arxiv_2505_20219`.

---

### 1. Theorem 1 (`\label{thm:curv-polyak}`, Item 1, `main.tex:279, 962`) — Subgradient Qualification for Surrogate LSUC

- **Source location**: Section 4, Theorem 1, bullet 1 (`main.tex:279`), and Appendix B
  (`main.tex:962`, proof at `main.tex:972-984`).
- **Literal wording vs. proof**: Bullet 1 states that for convex $f$ with minimizer $\boldsymbol{x}^\star$,
  $\phi(\boldsymbol{x}) = \frac{1}{2}(f(\boldsymbol{x}) - f(\boldsymbol{x}^\star))^2$ is
  $\|\boldsymbol{g}_{\boldsymbol{y}}\|^2$-LSUC around $\boldsymbol{y}$ for any
  $\boldsymbol{g}_{\boldsymbol{y}} \in \partial f(\boldsymbol{y})$. Under Definition 3
  (`def:LSUC`, `main.tex:240`), $\lambda_{\boldsymbol{y}}$-LSUC quantifies universally over *all*
  $\boldsymbol{h} \in \partial \phi(\boldsymbol{y})$ and requires $\lambda_{\boldsymbol{y}} > 0$. At a
  nonsmooth point where $\partial f(\boldsymbol{y})$ contains subgradients of distinct norms
  $\|\boldsymbol{g}_1\| < \|\boldsymbol{g}_2\|$ and $f(\boldsymbol{y}) > f(\boldsymbol{x}^\star)$, the
  chain rule $\partial \phi(\boldsymbol{y}) = (f(\boldsymbol{y}) - f(\boldsymbol{x}^\star)) \partial f(\boldsymbol{y})$
  produces $\boldsymbol{h}_2 = (f(\boldsymbol{y}) - f(\boldsymbol{x}^\star)) \boldsymbol{g}_2 \in \partial \phi(\boldsymbol{y})$,
  for which dividing $\|\boldsymbol{h}_2\|^2$ by $2\|\boldsymbol{g}_1\|^2$ exceeds the subgradient
  upper bound; similarly $\boldsymbol{g}_{\boldsymbol{y}} = \boldsymbol{0}$ gives
  $\lambda_{\boldsymbol{y}} = 0$. The proof at `main.tex:972-984` actually establishes the LSUC
  inequality specifically for the induced surrogate subgradient
  $\boldsymbol{h} = (f(\boldsymbol{y}) - f(\boldsymbol{x}^\star)) \boldsymbol{g}_{\boldsymbol{y}}$ when
  $\boldsymbol{g}_{\boldsymbol{y}} \neq \boldsymbol{0}$.
- **Counterexample & non-vacuity**: `Papers.arxiv_2505_20219.not_hasLSUCAt_polyakSurrogate_nonsmooth`
  verifies on $f(x) = |x| + \max(0, x - 1)$ (`xStar = 0`, `y = 1`) that $f$ is convex and globally
  minimized at $0$, both $1 \in \partial f(1)$ and $2 \in \partial f(1)$, and $2 \in \partial \phi(1)$,
  while `Papers.arxiv_2505_20219.HasLSUCAt` fails at $y = 1$ with parameter $\|1\|^2 = 1$.
  Non-vacuity on smooth and Lipschitz objectives is witnessed by
  `Papers.arxiv_2505_20219.spsPlus_and_holder_nonvacuity` and
  `Papers.arxiv_2505_20219.fig1_example_witness`.
- **Repaired theorems**:
  - `Papers.arxiv_2505_20219.hasLSUCAtSubgrad_polyakSurrogate`: single-subgradient
    $\|\boldsymbol{g}\|^2$-LSUC at $(f(\boldsymbol{y}) - f(\boldsymbol{x}^\star)) \boldsymbol{g}$ for
    every $\boldsymbol{0} \neq \boldsymbol{g} \in \partial f(\boldsymbol{y})$ (the exact statement
    needed for Theorem 2 and all Polyak stepsize rates).
  - `Papers.arxiv_2505_20219.hasLSUCAt_polyakSurrogate_of_differentiableAt`: full `HasLSUCAt`
    around any differentiable point $\boldsymbol{y}$ with $\nabla f(\boldsymbol{y}) \neq \boldsymbol{0}$.
  - `Papers.arxiv_2505_20219.hasLSUCAt_polyakSurrogate_of_norm_sq_le` and
    `Papers.arxiv_2505_20219.hasLSUCAt_polyakSurrogate_of_zero_mem`: full `HasLSUCAt` under a
    subgradient norm bound $\|\boldsymbol{g}\|^2 \le M$ or at $\boldsymbol{0} \in \partial f(\boldsymbol{y})$.

---

### 2. Theorem 1 (`\label{thm:curv-polyak}`, Item 3, `main.tex:283, 966, 995`) — Factor of $1/2$ in Local Quadratic Growth

- **Source location**: Section 4, Theorem 1, bullet 3 (`main.tex:283`), and Appendix B
  (`main.tex:966`, proof display at `main.tex:995`).
- **Literal wording vs. proof**: Bullet 3 writes
  $\phi(\boldsymbol{x}) \ge \frac{1}{2} \frac{\mu \|\boldsymbol{g}\|^2}{2L} \|\boldsymbol{x} - \boldsymbol{x}^\star\|^2$
  when $f$ has $\mu$-quadratic growth ($f(\boldsymbol{x}) - f(\boldsymbol{x}^\star) \ge \frac{\mu}{2}\|\boldsymbol{x} - \boldsymbol{x}^\star\|^2$)
  and is $L$-self-bounded ($\|\boldsymbol{g}\|^2 \le 2L(f(\boldsymbol{x}) - f(\boldsymbol{x}^\star))$).
  In the proof display at `main.tex:995`, rewriting $\phi(\boldsymbol{x}) = \frac{1}{2}(f(\boldsymbol{x}) - f(\boldsymbol{x}^\star))^2$
  and bounding one factor via $f(\boldsymbol{x}) - f(\boldsymbol{x}^\star) \ge \frac{\|\boldsymbol{g}\|^2}{2L}$
  and the other via $f(\boldsymbol{x}) - f(\boldsymbol{x}^\star) \ge \frac{\mu}{2}\|\boldsymbol{x} - \boldsymbol{x}^\star\|^2$
  produces $\frac{1}{2} \cdot \frac{\|\boldsymbol{g}\|^2}{2L} \cdot \frac{\mu}{2}\|\boldsymbol{x} - \boldsymbol{x}^\star\|^2 = \frac{1}{2}\frac{\mu \|\boldsymbol{g}\|^2}{4L}\|\boldsymbol{x} - \boldsymbol{x}^\star\|^2$;
  the first inequality in `main.tex:995` omits the leading factor $\frac{1}{2}$ from $\phi(\boldsymbol{x})$.
- **Counterexample & non-vacuity**: `Papers.arxiv_2505_20219.not_polyakSurrogate_local_quad_growth_literal`
  shows that for $f(x) = \frac{1}{2}x^2$ on $\mathbb{R}$ (`xStar = 0`, $\mu = 1$, $L = 1$), $f$ is
  convex, $1$-smooth, $1$-self-bounded, and satisfies $1$-quadratic growth with $1 \in \partial f(1)$,
  yet $\phi(1) = \frac{1}{8} < \frac{1}{4} = \frac{1}{2}\frac{1 \cdot 1^2}{2 \cdot 1}|1 - 0|^2$.
- **Repaired theorem**: `Papers.arxiv_2505_20219.polyakSurrogate_local_quad_growth` establishes
  the sharp bound
  $\frac{1}{2}\frac{\mu \|\boldsymbol{g}\|^2}{4L}\|\boldsymbol{x} - \boldsymbol{x}^\star\|^2 \le \phi(\boldsymbol{x})$.

---

### 3. Lemma 1 (`\label{lemma:one_step}`, `main.tex:305-309`) — Offset $-\phi(\boldsymbol{x}^\star)$ and Weighted Average Numerator

- **Source location**: Section 4.1, Lemma 1 (`main.tex:305-309`, `eq:polyak_convergence_surrogates`).
- **Literal wording vs. proof**: The one-step proof (`main.tex:314-319`) telescops
  $\eta_t (\phi(\boldsymbol{x}_t) - \phi(\boldsymbol{x}^\star)) \le \frac{1}{2}\|\boldsymbol{x}_t - \boldsymbol{x}^\star\|^2 - \frac{1}{2}\|\boldsymbol{x}_{t+1} - \boldsymbol{x}^\star\|^2$,
  which sums to $\sum_{t=1}^T \eta_t (\phi(\boldsymbol{x}_t) - \phi(\boldsymbol{x}^\star)) \le \frac{1}{2}\|\boldsymbol{x}_1 - \boldsymbol{x}^\star\|^2$.
  In `eq:polyak_convergence_surrogates` (`main.tex:307`), $-\phi(\boldsymbol{x}^\star)$ is omitted
  (as holds for the Polyak surrogate where $\phi(\boldsymbol{x}^\star) = 0$, though Lemma 1 is stated
  for an arbitrary function $\phi$ minimized at $\boldsymbol{x}^\star$), and in `main.tex:309` the
  ergodic iterate is written $\bar{\boldsymbol{x}}_T = \frac{\eta_t \boldsymbol{x}_t}{\sum_{t=1}^T \eta_t}$
  without the $\sum_{t=1}^T$ summation sign in the numerator.
- **Counterexample & non-vacuity**: `Papers.arxiv_2505_20219.not_weighted_sum_le_without_sub_min`
  verifies on $\phi(x) = 10$ (`xStar = 0`, $\lambda_0 = 1$, $\eta_0 = 1$) that all hypotheses of
  Lemma 1 hold while $\eta_0 \phi(x_0) = 10 > 0 = \frac{1}{2}\|x_0 - 0\|^2$.
- **Repaired theorems**:
  - `Papers.arxiv_2505_20219.one_step_lsuc_descent`,
    `Papers.arxiv_2505_20219.sum_lsuc_descent_sub_min`,
    `Papers.arxiv_2505_20219.lsuc_weighted_avg_sub_min_le`, and
    `Papers.arxiv_2505_20219.exists_lt_lsuc_best_iterate_sub_min_le` (general $\phi(\boldsymbol{x}^\star)$
    and $\bar{\boldsymbol{x}}_T = (\sum_{t=0}^{T-1} \eta_t)^{-1} \sum_{t=0}^{T-1} \eta_t \boldsymbol{x}_t$).
  - `Papers.arxiv_2505_20219.lsuc_weighted_avg_le_of_eq_zero` (exact Equation (4) when
    $\phi(\boldsymbol{x}^\star) = 0$).

---

### 4. Lemma 2 (`main.tex:398`) — $\|\boldsymbol{g}\|^2$-Approximate LSUC vs. $\|\boldsymbol{g}\|$-Approximate LSUC

- **Source location**: Section 5, Lemma 2 (`main.tex:397-400`, proof at `main.tex:403-422`).
- **Literal wording vs. proof**: Lemma 2 states that $\psi(\boldsymbol{x}) = \frac{1}{2}h(\boldsymbol{x})^2$
  is $\|\boldsymbol{g}\|$-LSUC around $\boldsymbol{x}$ up to error
  $2\sqrt{\psi(\boldsymbol{x})\psi(\boldsymbol{x}^\star)} - \psi(\boldsymbol{x}^\star)$, whereas the
  derivation at `main.tex:414` divides $\|\tilde{\boldsymbol{g}}\|^2 = h(\boldsymbol{x})^2 \|\boldsymbol{g}\|^2$
  by $2\|\boldsymbol{g}\|^2$, proving approximate $\|\boldsymbol{g}\|^2$-LSUC (for the induced
  subgradient $\tilde{\boldsymbol{g}} = h(\boldsymbol{x})\boldsymbol{g}$ with $\boldsymbol{g} \neq \boldsymbol{0}$,
  matching Lemma 4 / `lemma:master` where $\lambda_t = \|\boldsymbol{g}_t\|^2$).
- **Counterexample & non-vacuity**: `Papers.arxiv_2505_20219.not_hasApproxLSUCAt_norm_grad`
  shows that $h(x) = 2|x|$ on $\mathbb{R}$ (`xStar = 0`, `x = 1`) is convex and nonnegative with
  $2 \in \partial h(1)$ and $4 \in \partial \psi(1)$, yet `HasApproxLSUCAt` with parameter
  $\|2\| = 2$ fails ($2 + (-4) + \frac{16}{4} = 2 > 0$). Non-vacuity on arbitrary nontrivial real
  inner product spaces is proved in `Papers.arxiv_2505_20219.exists_nontrivial_genSurrogate_approxLSUC`.
- **Repaired theorems**: `Papers.arxiv_2505_20219.hasApproxLSUCAtSubgrad_genSurrogate`,
  `Papers.arxiv_2505_20219.hasApproxLSUCAt_genSurrogate_of_differentiableAt`, and
  `Papers.arxiv_2505_20219.hasApproxLSUCAt_genSurrogate_of_norm_sq_le`.

---

### 5. Theorem 3 (`\label{thm:generalized_polyak}`, Bullet 3, `main.tex:495, 1097, 1227`) — Linear-Contraction Factor $(1 - a)^T$ and Geometric-Series Denominator $a$

- **Source location**: Section 5.1, Theorem 3, bullet 3 (`main.tex:492-498`), and Appendix C
  (`main.tex:1094-1100`, proof at `main.tex:1218-1228`).
- **Literal wording vs. proof**: At `main.tex:1221`, the proof establishes the one-step recursion
  $\mathbb{E}[\|\boldsymbol{x}_{t+1} - \boldsymbol{x}^\star\|^2] \le (1 - a)\mathbb{E}[\|\boldsymbol{x}_t - \boldsymbol{x}^\star\|^2] + b H(\boldsymbol{x}^\star)$
  with $a = \frac{\mu}{2}\min(\frac{1}{2L}, \gamma) \in (0, 1]$ and
  $b = 2\gamma - \min(\frac{1}{2L}, \gamma)$. Unrolling $u_{t+1} \le (1 - a)u_t + c$ over $T$ steps
  gives $u_T \le u_0 (1 - a)^T + c \sum_{k=0}^{T-1}(1 - a)^k = u_0 (1 - a)^T + c \frac{1 - (1 - a)^T}{a}$.
  In `main.tex:495, 1097, 1227`, the contraction factor $r = 1 - a$ was conflated with $a$, writing
  $\|\boldsymbol{x}_1 - \boldsymbol{x}^\star\|^2 a^{T+1} + b\frac{1 - a^{T+1}}{1 - a} H(\boldsymbol{x}^\star)$
  (note 1-based iterate indexing $\boldsymbol{x}_{T+1}$ in TeX corresponds to $T$ updates, i.e.,
  `x T` from `x 0` in 0-based indexing).
- **Counterexample & non-vacuity**: `Papers.arxiv_2505_20219.not_genPolyak_stoch_quadGrowth_literal`
  evaluates $h(x, \cdot) = \frac{1}{20}x^2$ (`L = 1`, $\mu = \frac{1}{10}$, $\gamma = 10$,
  $a = \frac{1}{40}$, `xStar = 0`, `x₀ = 2`, $T = 1$), verifying every hypothesis of Theorem 3
  bullet 3 and showing $\|x_1 - 0\|^2 = 1$, which exceeds both $\|x_0\|^2 a^2 = \frac{1}{400}$ and
  $\|x_0\|^2 a^1 = \frac{1}{10}$ (whereas $\|x_0\|^2 (1 - a)^1 = 4 \cdot \frac{39}{40} = \frac{39}{10} \ge 1$).
- **Repaired theorems**:
  - `Papers.arxiv_2505_20219.genPolyak_stoch_quadGrowth_one_step`: exact one-step expectation
    inequality (`main.tex:1221`).
  - `Papers.arxiv_2505_20219.mu_le_four_mul_of_expected_quadGrowth`: automatic proof that
    $\mu \le 4L$ (hence $0 < a \le 1$) on any nontrivial inner product space (`main.tex:1223`).
  - `Papers.arxiv_2505_20219.genPolyak_stoch_quadGrowth`: sharp unrolled $T$-step bound
    $\mathbb{E}[\|\boldsymbol{x}_T - \boldsymbol{x}^\star\|^2] \le \|\boldsymbol{x}_0 - \boldsymbol{x}^\star\|^2 (1 - a)^T + b \frac{1 - (1 - a)^T}{a} H(\boldsymbol{x}^\star)$.

## Source & Attribution

- **Title**: *New Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results*
- **Author(s)**: Francesco Orabona, Ryan D'Orazio
- **Copyright**: Copyright © 2026 Francesco Orabona, Ryan D'Orazio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20219 (`arXiv:2505.20219v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Carriers & Refinements

- **Canonical shared carriers**: Inner-product subdifferentials (`TauCeti.subdifferential`),
  $L$-smoothness (`TauCeti.HasLipschitzGrad`), deterministic and stochastic Polyak stepsizes
  (`TauCeti.polyakStepsize`, `TauCeti.polyakStep`, `TauCeti.polyakIter`, `TauCeti.spsStepsize`,
  `TauCeti.spsStep`), Fejér monotonicity (`Metric.IsFejerMonotone`), and measure-theoretic
  independence/laws (`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`,
  `MeasureTheory.Measure.infinitePi`, `MeasureTheory.volume`) reuse the shared `Mathlib`,
  `TauCeti`, and `PaperLib` libraries directly.
- **Statement refinements**: Five localized statement discrepancies in `arXiv:2505.20219v2`
  (Theorem 1 items 1 and 3, Lemma 1 Equation (4), Lemma 2, and Theorem 3 bullet 3) are documented
  with constructive counterexamples and sharp repaired theorems in `## Formalization Notes`. Note
  that 1-based iterate indexing $(\boldsymbol{x}_1, \dots, \boldsymbol{x}_T)$ in `main.tex`
  corresponds to 0-based indexing `(x 0, ..., x (T - 1))` over `Finset.range T` in Lean.

## Module Architecture

| Module | Focus |
| :--- | :--- |
| `Papers/arxiv_2505_20219.lean` | Umbrella module re-exporting all leaf formalization modules |
| `Papers/arxiv_2505_20219/Defs.lean` | Core curvature predicates (`HasSharpMin`, `IsSelfBounded`, `HasLSUCAt`, `HasApproxLSUCAt`, `IsHolderSelfBounded`), surrogates (`polyakSurrogate`, `genSurrogate`), generalized Polyak steps (`genPolyakStep`, `genPolyakIter`, `detPolyakMap`), `IsQuasiFirmlyNonexpansive`, and `SatisfiesLusinNInv` |
| `Papers/arxiv_2505_20219/CurvatureAndEquivalence.lean` | Section 3 & Section 4 curvature bridges, Figure 1 nonsmooth witness, and Appendix B equivalence between $L$-LSUC and $L$-$\mathrm{QG}^+$ |
| `Papers/arxiv_2505_20219/PolyakSurrogate.lean` | Section 4 & Appendix B: convexity and subdifferential chain rule of $\phi$, Theorem 1, Lemma 1, Theorem 2, deterministic Polyak convergence rates, and Fejér-monotone iterate convergence |
| `Papers/arxiv_2505_20219/GeneralizedSurrogate.lean` | Section 5 & Appendix C: generalized surrogate $\psi = \frac{1}{2}h^2$, Lemma 2 (approximate LSUC), Lemma 3, Lemma 4, and pathwise online-regret bounds |
| `Papers/arxiv_2505_20219/StochasticPolyak.lean` | Section 5.1 & Appendix C: prefix measurability and independence of Algorithm 1, Theorem 3 (`thm:generalized_polyak`), `SPS_max` / `SPS_max^ℓ` / `SPS_+` reductions, and Remarks 1 & 2 |
| `Papers/arxiv_2505_20219/NegativeResults.lean` | Section 6 & Appendix E: suboptimality-gap Lemma (`thm:unstable-gap`), local instability Propositions (`thm:local-unstable`, `thm:local-unstable-nonsmooth`), failure of quasi-firm non-expansiveness, and bounded-stepsize Proposition 3 (`thm:bounded-unstable`) |
| `Papers/arxiv_2505_20219/CyclingAndNullInit.lean` | Section 6 & Appendix E: Proposition 2 (`cot(π / 7)` period-3 cycle), Lemma 5 (`thm:null-convergence`), Lusin `(N⁻¹)` remark, Proposition 4 (`thm:null-example`), and Proposition 5 (stochastic 1-d quadratic non-convergence) |
| `Papers/arxiv_2505_20219/SPSPlusUncapped.lean` | Appendix D (`sec:more_results`): positive-part subdifferential trichotomy and Corollary 1 (uncapped `SPS_+` convergence) |
| `Papers/arxiv_2505_20219/HolderSelfBounded.lean` | Appendix D (`sec:more_results`): `(L_ν, ν)`-Hölder-self-bounded bridges and Theorem 4 (`thm:holder`) |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_20219` |
| :--- | :--- |
| §3 Smoothness upper bound & `L`-self-boundedness (`def:self-bounded`, lines 208–226) | `IsSelfBounded`, `isSelfBounded_of_hasLipschitzGrad`, `isSelfBounded_of_quad_upper_bound`, `hasLipschitzGrad_of_convexOn_quad_upper_bound` |
| §3 Sharp minimum (`HasSharpMin`) & remarks (lines 212–217) | `HasSharpMin`, `not_differentiableAt_of_hasSharpMin`, `sharpMin_le_lipschitz` |
| §4 Definition 3 (`def:LSUC`, line 239) & convexity/smoothness remarks (lines 242–258) | `HasLSUCAt`, `HasLSUCAtSubgrad`, `convexOn_of_forall_hasLSUCAtSubgrad`, `hasLSUCAt_of_convexOn_hasLipschitzGrad` |
| §4 Figure 1 nonsmooth `2`-LSUC, `9`-self-bounded example (`fig:ineq`, lines 260–271) | `fig1_example_witness` |
| §4 & App. B Equivalence between global $L$-LSUC and $L$-$\mathrm{QG}^+$ (`sec:equivalence`, lines 253, 1003–1055) | `IsQuadUpperBounded`, `hasLSUCAt_of_isQuadUpperBounded`, `sub_le_half_mul_norm_sub_sq_of_hasLSUCAt`, `isQuadUpperBounded_iff_forall_hasLSUCAt_of_convexOn` |
| §4 Polyak surrogate $\phi(\boldsymbol{x}) = \frac{1}{2}(f(\boldsymbol{x}) - f(\boldsymbol{x}^\star))^2$ & chain rule (lines 274, 968–971) | `polyakSurrogate`, `convexOn_polyakSurrogate`, `smul_mem_subdifferential_polyakSurrogate`, `mem_subdifferential_polyakSurrogate_iff` |
| §4 & App. B Theorem 1 (`thm:curv-polyak`, lines 275–285, 958–997) | `hasLSUCAtSubgrad_polyakSurrogate`, `hasLSUCAt_polyakSurrogate_of_differentiableAt`, `hasLSUCAt_polyakSurrogate_of_norm_sq_le`, `polyakSurrogate_quad_growth_of_hasSharpMin`, `polyakSurrogate_local_quad_growth` (counterexamples: `not_hasLSUCAt_polyakSurrogate_nonsmooth`, `not_polyakSurrogate_local_quad_growth_literal`) |
| §4.1 Lemma 1 (`lemma:one_step`, lines 303–320) | `one_step_lsuc_descent`, `sum_lsuc_descent_sub_min`, `lsuc_weighted_avg_sub_min_le`, `exists_lt_lsuc_best_iterate_sub_min_le`, `lsuc_weighted_avg_le_of_eq_zero` (counterexample: `not_weighted_sum_le_without_sub_min`) |
| §4.1 Theorem 2 (`main.tex:327-330`) & deterministic Polyak rates (lines 334–366) | `polyakStep_eq_surrogate_step`, `polyakStep_surrogate_lsuc_equivalence`, `polyak_rate_lipschitz`, `polyak_rate_lipschitz_best`, `polyak_rate_selfBounded_weighted`, `polyak_rate_selfBounded_best`, `polyak_rate_sharp_lipschitz` |
| §4.1 & App. B Asymptotic LSUC decay & Fejér last-iterate convergence (`remark:fejer`, lines 332, 999–1001) | `tendsto_lsuc_of_not_summable_stepsize`, `tendsto_polyakSurrogate_zero_of_bdd_subgrad`, `tendsto_of_isFejerMonotone_of_tendsto_surrogate`, `tendsto_polyakIter_of_bdd_subgrad`, `tendsto_polyakIter_of_convexOn` |
| §5 Generalized surrogate $\psi(\boldsymbol{x}) = \frac{1}{2}h(\boldsymbol{x})^2$ & Definition 5 (`HasApproxLSUCAt`, lines 379–395) | `genSurrogate`, `convexOn_genSurrogate`, `mem_subdifferential_genSurrogate_iff`, `HasApproxLSUCAt`, `HasApproxLSUCAtSubgrad` |
| §5 Lemma 2 (approximate LSUC of $\psi$, lines 397–422) | `hasApproxLSUCAtSubgrad_genSurrogate`, `hasApproxLSUCAt_genSurrogate_of_differentiableAt`, `hasApproxLSUCAt_genSurrogate_of_norm_sq_le` (counterexample: `not_hasApproxLSUCAt_norm_grad`) |
| §5 Lemma 3 (`lemma:master_revised` in §5, lines 426–435) & App. C Lemma (`lemma:master` / `lemma:master_revised`, lines 1104–1160) | `one_step_approxLSUC_descent`, `one_step_approxLSUC_descent_of_hasApproxLSUCAt`, `genPolyak_pathwise_master_step`, `genPolyak_pathwise_step_sq_le` |
| §5.1 Algorithm 1 (`alg:generalized_polyak`, lines 455–465) & Remark 3 online bounds (lines 527–529) | `genPolyakStepsize`, `genPolyakStep`, `genPolyakStep_eq_spsStep`, `genPolyakIter`, `genPolyak_pathwise_selfBounded_sum_one`, `genPolyak_pathwise_selfBounded_sum_two`, `genPolyak_pathwise_lipschitz_avg` |
| §5.1 & App. C Theorem 3 (`thm:generalized_polyak`, lines 473–499, 1082–1229) | `expectedObj`, `genPolyakIter_measurable`, `genPolyakIter_indepFun`, `genPolyakIter_expectation_eq_of_quad_domination`, `genPolyak_stoch_selfBounded_avg`, `genPolyak_stoch_selfBounded_sum_var`, `genPolyak_stoch_lipschitz_avg`, `genPolyak_stoch_quadGrowth_one_step`, `mu_le_four_mul_of_expected_quadGrowth`, `genPolyak_stoch_quadGrowth` (counterexample: `not_genPolyak_stoch_quadGrowth_literal`) |
| §5.1 `SPS_max`, `SPS_max^ℓ`, `SPS_+` reductions & Remarks 1–2 (lines 501–525) | `spsMaxTransform`, `spsMaxLowerTransform`, `genPolyakStep_spsMaxLowerTransform_eq_spsStep`, `spsPlusTransform`, `expectedObj_spsPlusTransform_bounds`, `norm_genPolyakStep_sub_le_of_eq_zero`, `norm_genPolyakIter_sub_le_of_forall_eq_zero`, `expectedObj_posPart_sub_eq_zero_of_le`, `remark2_nonconvex_component_witness` |
| §6 & App. E Gap equivalence (`thm:unstable-gap`, lines 1379–1392) & local instability Propositions (`thm:local-unstable`, `thm:local-unstable-nonsmooth`, lines 580–602, 1396–1456) | `detPolyakMap`, `detPolyakMap_eq_polyakStep`, `sub_lt_mul_iff_sub_lt_div_add_one_mul`, `detPolyakMap_eq_self_iff_of_quadGrowth`, `norm_detPolyakMap_sub_gt_of_quadGrowth`, `nonempty_unstableRegion_quadGrowth`, `detPolyakMap_eq_self_iff_of_sharpMin`, `norm_detPolyakMap_sub_gt_of_sharpMin`, `nonempty_unstableRegion_sharpMin`, `not_isQuasiFirmlyNonexpansive_of_quadGrowth`, `not_isQuasiFirmlyNonexpansive_of_sharpMin` |
| §6 & App. E Proposition 2 (`thm:cycle` / `prop:cycle`, lines 608–610, 1459–1493) | `prop_cycle_cot_pi_div_seven`, `exists_smooth_strongConvex_cycle_nonconvergent` |
| §6 & App. E Proposition 3 (`thm:bounded-unstable`, lines 614–619, 1495–1520) | `detPolyakStepsize_lt_of_sharpMin`, `detPolyakStepsize_le_of_quadGrowth_subregion`, `nonempty_subregion_quadGrowth`, `exists_bounded_subregion_of_sharpMin`, `exists_bounded_subregion_of_quadGrowth` |
| §6 & App. E Definition 6 (`def:lusin`), Lemma 5 (`thm:null-convergence`, lines 1536–1565), Lusin remark (lines 635–637), & Proposition 4 (`thm:null-example`, lines 624–634) | `SatisfiesMeasureLusinNInv`, `SatisfiesLusinNInv`, `convergentInitSet_eq_iUnion_preimage`, `measure_convergentInitSet_eq_zero`, `volume_convergentInitSet_eq_zero`, `prob_convergentInit_eq_zero`, `volume_convergentInitSet_eq_zero_of_lusinNInv`, `null_init_quadratic_example` |
| §6.2 Proposition 5 (stochastic 1-d quadratic non-convergence, lines 654–665) | `stoch_quadratic_sps_nonconvergence_loizou`, `stoch_quadratic_sps_nonconvergence_unit` |
| App. D Corollary 1 (`sec:more_results`, uncapped `SPS_+`, lines 1235–1289) | `subdifferential_posPart_sub_trichotomy`, `spsPlusTransform_subgrad_norm_sq_le`, `uncappedGenPolyakIter`, `spsPlus_uncapped_pathwise_bound`, `spsPlus_uncapped_convergence` |
| App. D `(L_ν, ν)`-Hölder-self-boundedness & Theorem 4 (`thm:holder`, lines 1293–1374) | `IsHolderSelfBounded`, `isHolderSelfBounded_zero_iff`, `isHolderSelfBounded_of_lipschitz`, `isHolderSelfBounded_one_iff`, `isHolderSelfBounded_of_hasLipschitzGrad`, `holderConstK`, `holderAuxB`, `holderRateQ`, `convexOn_holderAuxB`, `genPolyak_pathwise_holder_avg`, `genPolyak_stoch_holder_avg`, `spsPlus_and_holder_nonvacuity` |
