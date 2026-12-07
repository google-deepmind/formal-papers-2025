# Simply Connected Wandering Domains of Small Order Entire Functions (`arXiv:2511.23343v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simply Connected Wandering Domains of Small Order Entire Functions*
- **Author(s)**: Adi Glücksam, Leticia Pardo-Simón
- **Copyright**: Copyright © 2025 Adi Glücksam, Leticia Pardo-Simón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23343 (`arXiv:2511.23343v1`, compiled source `Boundaries_of_WD_v16.tex`); arXiv `math.CV`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled theorem, proposition, lemma, and corollary in Adi Glücksam and Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire Functions* (`arXiv:2511.23343v1`, `Boundaries_of_WD_v16.tex`).

All results—including both the paper's main Theorem 1.1, Corollary 1.2 (covering every order $\rho \in [0, \infty]$), and all foundational prerequisites in `PaperLib/` (Hörmander's planar $L^2$ $\bar{\partial}$-theorem, subharmonic gluing and puncturing, Warschawski's conformal approximation lemma, conformal extension across regular analytic Jordan curves, entire growth order, and Fatou/wandering-domain theory)—are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

All declarations in `Papers/arxiv_2511_23343/` live inside `namespace Papers.arxiv_2511_23343` and are re-exported by [`Papers/arxiv_2511_23343.lean`](Papers/arxiv_2511_23343/). Local source discrepancies and parameter adjustments discovered during formalization, together with formalized counterexamples and sharp repairs used downstream, are documented under `## Formalization Notes` below.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2511.23343v1`) | Lean Module | Key Declaration(s) |
| --- | --- | --- |
| Theorem 1.1 | `MainTheorem.lean` | `theorem_1_1`, `theorem_1_1_normalized` |
| Corollary 1.2 ($\rho \in [0, \infty]$) | `MainTheorem.lean`, `OrderExtremes.lean` | `corollary_all_orders`, `exists_wandering_domain_of_non_unit_order` |
| Theorem 2.1 (Hörmander) | `ApproxMethod.lean` | `hormander_dbar_l2`, `hormander_dbar_l2_ereal` |
| Proposition 2.2 | `ApproxMethod.lean` | `exists_smooth_cutoff_separated` |
| Proposition 2.3 | `ApproxMethod.lean` | `dbar_approx_method`, `dbar_approx_method_ereal` |
| Theorem 2.4 (Ransford) & Corollary 2.5 | `ApproxMethod.lean` | `ransford_gluing_subset`, `subharmonic_gluing_union` |
| Lemma 2.6 (The Puncture Lemma) | `ApproxMethod.lean` | `puncture_lemma`, `puncture_lemma_fin`, `puncture_lemma_real_codomain_disproof` |
| Lemma 2.7 (Warschawski's Lemma) | `ApproxMethod.lean` | `warschawski_near_circle`, `warschawski_arg_pos_disproof` |
| Lemma 2.8 | `ApproxMethod.lean` | `riemann_inverse_approx`, `riemann_inverse_approx_rotated` |
| Lemma 3.1 | `LocalLemma.lean` | `exists_entire_local_construction`, `exists_entire_local_construction_of_err_le_one`, `local_lemma_unconjugated_deriv_disproof`, `local_lemma_unconditional_growth_disproof` |
| Section 4.1, Remark 4.1, Proposition 4.2 | `Parameters.lean` | `IsAdmissibleScaleSeq`, `doubleExpScaleSeq`, `exists_iteratedExp_alpha_div_seven_admissible`, `iteratedExp_alpha_violates_C1_disproof`, `tau_pow_growth`, `tau_inv_tsum_bounds`, `tau_inv_sq_tsum_bounds`, `tau_three_pow_mul_log_lt_collarRadius`, `collarRadius_zero_lt_riemannExtRadius`, `injOn_closure_collarDomain_of_approx`, `tau1_a_strict_lt_j_eq_one_disproof`, `IsNormalizedAnalyticDomain` |
| Proposition 4.4 | `SmoothPowWeight.lean`, `BaseCollar.lean`, `BaseWeight.lean`, `BaseStepWeight.lean` | `smoothPowWeight`, `prop_sh_u1_superharmonic_disproof`, `base_u1_tau1_growth_disproof`, `prop_sh_u1`, `exists_repaired_base_weight` |
| Theorem 4.3 (base step $k = 1$) | `BaseStep.lean` | `exists_base_step_function` |
| Proposition 4.5 | `PropGk.lean`, `SmoothPowWeight.lean` | `exists_prop_gk`, `exists_prop_gk_tight`, `exists_prop_gk_log_sq`, `prop_gk_tauk_growth_disproof`, `prop_gk_tauk_growth_disproof_witness` |
| Section 4.3 (model map, weights, $L^2$ integral) | `InductiveMap.lean` | `exists_inductive_step_map`, `exists_inductive_step_map_tight`, `exists_inductive_step_map_log_sq` |
| Proposition 4.6 & Theorem 4.3 ($k \ge 2$ & Remark 5.1) | `InductiveStepAux.lean`, `InductiveStep.lean` | `prop_4_6_core`, `proposition_4_6`, `exists_sequence_of_entire_functions`, `exists_sequence_of_entire_functions_log_sq`, `exists_sequence_of_entire_functions_doubleExp` |
| Extreme orders ($\rho = 0$, $1 \le \rho < \infty$, $\rho = \infty$) | `OrderExtremesAux.lean`, `OrderExtremesStage.lean`, `OrderExtremesEngine.lean`, `OrderExtremesScale.lean`, `OrderExtremes.lean` | `exists_order_zero_wandering_domain`, `exists_order_ge_one_wandering_domain`, `exists_order_top_wandering_domain` |

## Module Structure

- [`ApproxMethod.lean`](Papers/arxiv_2511_23343/ApproxMethod.lean): Section 2 preliminaries (Hörmander $L^2$ $\bar{\partial}$-approximation, Ransford gluing, Puncture Lemma, Warschawski's lemma, quantitative Riemann inverse estimate).
- [`LocalLemma.lean`](Papers/arxiv_2511_23343/LocalLemma.lean): Section 3 local straightening-and-separating entire construction (Lemma 3.1).
- [`Parameters.lean`](Papers/arxiv_2511_23343/Parameters.lean): Section 4.1 scale sequences, Proposition 4.2, normalized analytic domains, conformal boundary extension, collars, and boundary nets.
- [`SmoothPowWeight.lean`](Papers/arxiv_2511_23343/SmoothPowWeight.lean), [`BaseCollar.lean`](Papers/arxiv_2511_23343/BaseCollar.lean), [`BaseWeight.lean`](Papers/arxiv_2511_23343/BaseWeight.lean), [`BaseStepWeight.lean`](Papers/arxiv_2511_23343/BaseStepWeight.lean), [`BaseStep.lean`](Papers/arxiv_2511_23343/BaseStep.lean): Section 4.2 base weight (Proposition 4.4) and $k = 1$ step of Theorem 4.3.
- [`PropGk.lean`](Papers/arxiv_2511_23343/PropGk.lean), [`InductiveMap.lean`](Papers/arxiv_2511_23343/InductiveMap.lean), [`InductiveStepAux.lean`](Papers/arxiv_2511_23343/InductiveStepAux.lean), [`InductiveStep.lean`](Papers/arxiv_2511_23343/InductiveStep.lean): Section 4.3 Proposition 4.5, inductive $L^2$ step, Proposition 4.6, and full Theorem 4.3.
- [`OrderExtremesAux.lean`](Papers/arxiv_2511_23343/OrderExtremesAux.lean), [`OrderExtremesStage.lean`](Papers/arxiv_2511_23343/OrderExtremesStage.lean), [`OrderExtremesEngine.lean`](Papers/arxiv_2511_23343/OrderExtremesEngine.lean), [`OrderExtremesScale.lean`](Papers/arxiv_2511_23343/OrderExtremesScale.lean), [`OrderExtremes.lean`](Papers/arxiv_2511_23343/OrderExtremes.lean): Self-contained unit-disc wandering domain constructions for orders $\rho = 0$, $1 \le \rho < \infty$, and $\rho = \infty$.
- [`MainTheorem.lean`](Papers/arxiv_2511_23343/MainTheorem.lean): Section 5 limit passage, exact growth order $\alpha$, translation invariance, Theorem 1.1, and Corollary 1.2.

## Supporting `PaperLib` Modules

Paper-independent prerequisites formalized in `PaperLib/` under standard Lean axioms:

- `PaperLib.Analysis.Complex.PlanarHormander.{Mollification,HormanderL2,DbarApprox,SingularWeight,Witnesses}`
- `PaperLib.Analysis.Complex.SubharmonicGluing.{Basic,Radial,Puncture}`
- `PaperLib.Analysis.Complex.WarschawskiApprox`
- `PaperLib.Analysis.Complex.AnalyticBoundaryExtension.{JordanCurve,Extension}`
- `PaperLib.Analysis.Complex.EntireGrowthOrder`
- `PaperLib.Dynamics.Complex.WanderingDomain`

## Formalization Notes

All items below concern local compiled statements in `Boundaries_of_WD_v16.tex` (`arXiv:2511.23343v1`, Adi Glücksam & Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire Functions*). Each item is a locally repairable issue or parameter clarification (none affects Theorem 1.1 or Corollary 1.2); where applicable, a counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired statement used downstream are formalized in `Papers/arxiv_2511_23343/`.

1. **Lemma 2.6 (The Puncture Lemma), real-valued codomain** (`Boundaries_of_WD_v16.tex:238`, `arXiv:2511.23343v1`):
   - **Note**: The printed lemma takes the punctured function as real-valued $v \colon \mathbb{C} \to \mathbb{R}$ while requiring $v(w) \le \sup_{\partial B(z,r)} u - c r^2 m \log(1/\delta)$ for every $\delta \in (0, 1)$ and $w \in B(z, \delta r)$, which forces $v(z) = -\infty$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.puncture_lemma_real_codomain_disproof` (`Papers/arxiv_2511_23343/ApproxMethod.lean`).
   - **Sharp repair**: State the punctured weight with extended-real codomain `v : ℂ → EReal` (so `v z = ⊥` at the puncture center, matching singular-weight Hörmander theory), proved in `PaperLib.Analysis.Complex.SubharmonicGluing.Puncture` and `Papers.arxiv_2511_23343.puncture_lemma`.

2. **Lemma 2.7 (Warschawski's Lemma), angular normalization** (`Boundaries_of_WD_v16.tex:255`, `arXiv:2511.23343v1`):
   - **Note**: The text writes $\arg(h'(0)) > 0$ (missing zero equality) rather than the standard normalization $h'(0) > 0$. For $h(z) = i z$ on $\mathbb{D}$, $\arg(h'(0)) = \pi/2 > 0$ yet the near-identity bound fails.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.warschawski_arg_pos_disproof` (`Papers/arxiv_2511_23343/ApproxMethod.lean`).
   - **Sharp repair**: Normalize $h'(0) > 0$ (`(deriv h 0).im = 0` and `0 < (deriv h 0).re`) for the direct estimate (`Papers.arxiv_2511_23343.warschawski_near_circle`) and absorb arbitrary phase via `(deriv h 0)⁻¹ * ‖deriv h 0‖` in the inverse estimate (`Papers.arxiv_2511_23343.riemann_inverse_approx_rotated`).

3. **Lemma 3.1, item $(L_2)$(b): unconjugated phase factor** (`Boundaries_of_WD_v16.tex:352`, `arXiv:2511.23343v1`):
   - **Note**: Item $(L_2)$(b) writes $|g'(z) - \varphi'(0)/|\varphi'(0)||$ instead of the inverse phase $\overline{\varphi'(0)}/|\varphi'(0)| = (\varphi'(0))^{-1}|\varphi'(0)|$ matching $(\varphi^{-1})'(\varphi(0)) = 1/\varphi'(0)$; for $\varphi(z) = i z$, $i$ and $-i$ are at distance $2$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.local_lemma_unconjugated_deriv_disproof` (`Papers/arxiv_2511_23343/LocalLemma.lean`).
   - **Sharp repair**: Replace $\varphi'(0)/|\varphi'(0)|$ by `(deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)` in `Papers.arxiv_2511_23343.exists_entire_local_construction`.

4. **Lemma 3.1, item $(L_3)$: omitted $E_1$ factor for large $\tau$** (`Boundaries_of_WD_v16.tex:354`, `arXiv:2511.23343v1`):
   - **Note**: Item $(L_3)$ writes $M_g(R) \le \tau + R^{(D/\eta)e^{1/\eta}}$ without the linear factor $E_1$ (or `E₁ * E₂`), whereas when $\tau \gg 3^{(D/\eta)e^{1/\eta}}$ and $\varphi = \mathrm{id}$, $|g(0)| \approx \tau$ and $|g(a_0)| \approx A$ on a disc of radius $3$ violate Schwarz-type bounds unless $M_g(3) > (101/100)\tau$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.local_lemma_unconditional_growth_disproof` (`Papers/arxiv_2511_23343/LocalLemma.lean`).
   - **Sharp repair**: Retain the explicit `E₁ * E₂` factor in the maximum-modulus bound of `Papers.arxiv_2511_23343.exists_entire_local_construction` (with the unprefactored bound recovered whenever `E₁ * E₂ ≤ 1` in `exists_entire_local_construction_of_err_le_one`), which suffices for every Section 4 application.

5. **Remark 4.1, second example sequence ($\tau_k = \exp(\iota \tau_{k-1}^\alpha)$)** (`Boundaries_of_WD_v16.tex:605`, `arXiv:2511.23343v1`):
   - **Note**: The second example $\tau_k = \exp(\iota \tau_{k-1}^\alpha)$ for $0 < \iota \le 1/11$ violates admissibility condition `(C1)` ($\tau_{k+1}^{11} \le \exp(\tau_k^{\alpha/7})$) once $\tau_k > (1/(11\iota))^{7/(6\alpha)}$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.iteratedExp_alpha_violates_C1_disproof` (`Papers/arxiv_2511_23343/Parameters.lean`).
   - **Sharp repair**: Both the doubly exponential example `doubleExpScaleSeq` ($\tau_k = \exp(\exp(2^{k + k_1}))$) and the rescaled iterated exponential $\tau_{k+1} = \exp(\iota \tau_k^{\alpha/7})$ (`exists_iteratedExp_alpha_div_seven_admissible`) satisfy all admissibility conditions `IsAdmissibleScaleSeq α τ`.

6. **Proposition 4.2(a): strict inequality at $j = 1$** (`Boundaries_of_WD_v16.tex:649`, `arXiv:2511.23343v1`):
   - **Note**: The inequality chain writes $\frac{\log^2(\tau_j)}{\tau_j} < \frac{\log^2(\tau_1)}{\tau_1}$ for all $j \ge 1$, which is false at $j = 1$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.tau1_a_strict_lt_j_eq_one_disproof` (`Papers/arxiv_2511_23343/Parameters.lean`).
   - **Sharp repair**: Use `≤` for $j \ge 1$ and strict `<` for $j \ge 2$ (`Papers.arxiv_2511_23343.tau_inv_tsum_bounds`).

7. **Theorem 4.3, item $(S_d)$(ii): $\log^3(\tau_\nu)/(2\tau_\nu)$ vs. $\log^2(\tau_\nu)/(2\tau_\nu)$ for general admissible sequences** (`Boundaries_of_WD_v16.tex:728`, `arXiv:2511.23343v1`):
   - **Note**: Item $(S_d)$(ii) of Theorem 4.3 states the derivative-closeness bound $|f_k'(w) - 1| < \frac{\log^2(\tau_\nu)}{2\tau_\nu} + \sum_{\ell=\nu}^k \frac{1}{\tau_{\ell+1}}$, while Proposition 4.5(ii$_k$)(b) proves the local derivative bound with $\frac{\log^3(\tau_k)}{2\tau_k}$ for general admissible sequences satisfying `(C1)`–`(C2)` (using only $\log\log(\tau_{k+1}) \le \log(\tau_k)$).
   - **Formalization**: `Papers.arxiv_2511_23343.exists_sequence_of_entire_functions` (`Papers/arxiv_2511_23343/InductiveStep.lean`) proves Theorem 4.3 for general admissible scale sequences `IsAdmissibleScaleSeq α τ` with `Real.log (τ ν) ^ 3 / (2 * τ ν)` in $(S_d)$(ii) (matching Proposition 4.5 and sufficient for Theorem 1.1). Under the fast-growth condition `∀ k ≥ 1, 8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)`, `Papers.arxiv_2511_23343.exists_sequence_of_entire_functions_log_sq` recovers the printed quadratic-logarithm bound `Real.log (τ ν) ^ 2 / (2 * τ ν)`, and `Papers.arxiv_2511_23343.exists_sequence_of_entire_functions_doubleExp` instantiates this printed bound unconditionally on `doubleExpScaleSeq` (with `proposition_4_6` parameterized uniformly over `p ≤ 3`).

8. **Proposition 4.4: outer radial gluing formula for $u_1$** (`Boundaries_of_WD_v16.tex:810`, `arXiv:2511.23343v1`):
   - **Note**: For $\alpha \in (0, 1)$, the outer radial expression $\tau_1(|z| - A_U)^\alpha$ has strictly negative Laplacian $\Delta(\tau_1(|z|-A_U)^\alpha) < 0$ on $\{A_U < |z| < A_U/\alpha\}$, so whenever $A_U + 1 < A_U/\alpha$ no globally subharmonic function can match it outside $B(-\tau_1, \tau_1/4) \cup B(0, A_U+1) \cup B(\tau_1, \tau_1/4)$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.prop_sh_u1_superharmonic_disproof` (`Papers/arxiv_2511_23343/BaseWeight.lean`).
   - **Sharp repair**: Glue at radius $\tau_1/2 > A_U/\alpha$ (or use the globally subharmonic smooth weight `(1 + ‖z‖ ^ 2) ^ (α / 2)`), formalized in `Papers.arxiv_2511_23343.prop_sh_u1` and `exists_repaired_base_weight` (`BaseWeight.lean`, `BaseStepWeight.lean`).

9. **Section 4.2 growth estimate for $f_1$ ($\tau_1$-scaled weight $u_1$)** (`Boundaries_of_WD_v16.tex:921`, `arXiv:2511.23343v1`):
   - **Note**: A $\tau_1$-scaled outer weight $\tau_1(|z| - A_U)^\alpha$ causes $e^{u_1(z)}$ to grow like $\exp(\tau_1 |z|^\alpha)$ rather than $\exp(|z|^\alpha)$, violating $|f_1(z)|^2 e^{-|z|^\alpha} < 15|z|^4 \tau_1^6$ for large $|z|$.
   - **Formalized counterexample**: `Papers.arxiv_2511_23343.base_u1_tau1_growth_disproof` (`Papers/arxiv_2511_23343/BaseWeight.lean`).
   - **Sharp repair**: Use an unscaled outer weight asymptotic to $|z|^\alpha$ (`prop_sh_u1`), achieving the exact `(S_b)` growth bound in `Papers.arxiv_2511_23343.exists_base_step_function` (`Papers/arxiv_2511_23343/BaseStep.lean`).

10. **Proposition 4.5, item $(\mathrm{iii}_k)$: $\tau_k$ vs. $\tau_{k+1}$ in $M_{g_k}$** (`Boundaries_of_WD_v16.tex:994`, `arXiv:2511.23343v1`):
    - **Note**: Item $(\mathrm{iii}_k)$ writes $M_{g_k}(\tau_k / 3) < \exp(\log^7(\tau_k)) / r_k$ with $\tau_k$ in place of $\tau_{k+1}$, whereas item $(\mathrm{ii}_k)$(a) forces $|r_k g_k(w)| \ge \tau_{k+1} - 1$ at $w = (F(0) - \tau_k)/r_k$ inside $|w| \le \tau_k / 3$ whenever $\exp(\log^7(\tau_k)) + 1 \le \tau_{k+1}$.
    - **Formalized counterexample and non-vacuity witness**: `Papers.arxiv_2511_23343.prop_gk_tauk_growth_disproof` and `Papers.arxiv_2511_23343.prop_gk_tauk_growth_disproof_witness` (`Papers/arxiv_2511_23343/SmoothPowWeight.lean`).
    - **Sharp repair**: Replace $\tau_k$ by $\tau_{k+1}$ in the numerator, i.e. `Complex.maxModulus g_k (τ k / 3) < Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k`, proved in `Papers.arxiv_2511_23343.exists_prop_gk` (`Papers/arxiv_2511_23343/PropGk.lean`) and sufficient for the Section 4.3 `∂̄`-estimate.
