# Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space (`arXiv:2506.19582v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Maheux and Vittoria Pierfelice, *Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space* (`arXiv:2506.19582v1`, `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`), published in *Nonlinear Analysis* (DOI: `https://doi.org/10.1016/j.na.2025.114035`).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Patrick Maheux and Vittoria Pierfelice, *Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space* (`arXiv:2506.19582v1`, `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`), together with Lean 4 counterexamples and sharp amended forms proved under standard Lean axioms.

### 1. Non-strict vs. strict inequality in Remark 2.3 ((2.14))

- **Source location**: `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`, lines 801–815 (`arXiv:2506.19582v1`, Remark 2.3, equation (2.14)).
- **Source statement**: States that the blow-up criterion $V_2(n_0) < \gamma^*(\alpha, M)$ in (2.8) is equivalent to the non-strict second-moment inequality
  $$I(0) = \int_{\mathbb{R}^2} |x|^2 n_0(x)\,dx \le \frac{M}{2\alpha}(g_1^{-1})^2(8\pi / M) + M |B_0|^2.$$
- **Note**: Because $V_2(n_0) = I(0)/M - |B_0|^2$ whenever $n_0 \ge 0$, $n_0 \in L^1(\mathbb{R}^2)$ with $M > 0$, and $I(0) < \infty$, the strict inequality $V_2(n_0) < \gamma^*(\alpha, M)$ is equivalent to the **strict** inequality
  $$I(0) < M\,\gamma^*(\alpha, M) + M |B_0|^2 = \frac{M}{2\alpha}(g_1^{-1})^2(8\pi / M) + M |B_0|^2.$$
  At equality $I(0) = M\,\gamma^*(\alpha, M) + M |B_0|^2$, the printed non-strict inequality (2.14) holds while $V_2(n_0) = \gamma^*(\alpha, M)$ violates $V_2(n_0) < \gamma^*(\alpha, M)$.
- **Formalization & counterexample**:
  - Sharp equivalence: `Papers.arxiv_2506_19582.variance2D_lt_gammaStar_iff` in `Papers/arxiv-2506.19582/MainTheorem.lean`.
  - Compiling counterexample under all standing assumptions: `Papers.arxiv_2506_19582.remark_secondMoment_le_gammaStar_counterexample` in `Papers/arxiv-2506.19582/MainTheorem.lean` constructs, for every $\alpha > 0$ and $M > 8\pi$, the uniform ball density $n_0 = \frac{M}{\pi R^2}\mathbf{1}_{B_R(0)}$ with $R = \sqrt{2\gamma^*(\alpha, M)}$, verifying $n_0 \ge 0$, $n_0 \in L^1(\mathbb{R}^2)$, $I(0) < \infty$, $\int n_0 = M$, $I(0) \le M\gamma^*(\alpha, M) + M\|B_0\|^2$, and $\neg(V_2(n_0) < \gamma^*(\alpha, M))$.

### 2. Factor of 4 in the $\alpha \to 0^+$ limit of $T^*_{ks}$ in Remark 2.5

- **Source location**: `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`, lines 865–876 (`arXiv:2506.19582v1`, Remark 2.5, citing (1.12), (1.15), (2.9), (2.16)).
- **Source statement**: States that all three upper bounds $T^*_{cc}$, $T^*_{ks}$, and $T^*_\alpha$ lead formally as $\alpha \to 0^+$ to the $\alpha = 0$ bound $T^*_m = \frac{2\pi I(0)}{M(M - 8\pi)}$ in (2.16) when $B_0 = 0 \in \mathbb{R}^2$.
- **Note**: In (1.15) (line 424 of `Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`), the Kozono–Sugiyama bound is defined independently of $\alpha$ by
  $$T^*_{ks}(M, I(0)) = \frac{I(0)}{M\left(\frac{M}{8\pi} - 1\right)} = \frac{8\pi I(0)}{M(M - 8\pi)}.$$
  Comparing with $T^*_m(M, I(0)) = \frac{2\pi I(0)}{M(M - 8\pi)}$, one has $T^*_{ks}(M, I(0)) = 4\,T^*_m(M, I(0))$ for all $M > 8\pi$. Consequently, whenever $I(0) > 0$ (even with $B_0 = 0$), $\lim_{\alpha \to 0^+} T^*_{ks}(M, I(0)) = 4\,T^*_m(M, I(0)) \ne T^*_m(M, I(0))$. By contrast, $T^*_{cc}(C, \alpha, M, I(0)) \to T^*_m(M, I(0))$ and $T^*_\alpha(n_0) \to T^*_v(M, V_2(n_0)) = T^*_m(M, I(0))$ (when $B_0 = 0$) as $\alpha \to 0^+$.
- **Formalization & counterexample**:
  - Exact identity and separation: `Papers.arxiv_2506_19582.tStarKS_eq_four_mul_tStarM` in `Papers/arxiv-2506.19582/MainTheorem.lean` proves $T^*_{ks}(M, I_0) = 4\,T^*_m(M, I_0)$ and $T^*_{ks}(M, I_0) \ne T^*_m(M, I_0)$ for all $M > 8\pi$ and $I_0 > 0$.
  - Smooth centered datum counterexample: `Papers.arxiv_2506_19582.remark_tStarKS_zero_limit_counterexample` in `Papers/arxiv-2506.19582/PKSNonvacuity.lean` exhibits, for every $M > 8\pi$ and $v > 0$, a smooth compactly supported nonnegative datum $n_0$ with total mass $M$, center of mass $B_0 = 0$, $I(0) > 0$, $T^*_{ks}(M, I(0)) = 4\,T^*_m(M, I(0)) \ne T^*_m(M, I(0))$, and $\neg\bigl(\lim_{\alpha \to 0^+} T^*_{ks}(M, I(0)) = T^*_m(M, I(0))\bigr)$.
  - Verified $\alpha \to 0^+$ limits for $T^*_{cc}$ and $T^*_\alpha$: `Papers.arxiv_2506_19582.tendsto_tStarCC_zero_right`, `Papers.arxiv_2506_19582.tendsto_tStarAlpha_zero_right` (`MainTheorem.lean`), and `Papers.arxiv_2506_19582.tendsto_tStarAlpha_zero_right_of_barycenter_zero` (`PKSNonvacuity.lean`).

## Source & Attribution

- **Title**: *Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space*
- **Author(s)**: Patrick Maheux, Vittoria Pierfelice
- **Copyright**: Copyright © 2025–2026 Patrick Maheux, Vittoria Pierfelice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19582 (`arXiv:2506.19582v1`); DOI: https://doi.org/10.1016/j.na.2025.114035; *Nonlinear Analysis*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0 (adapted from the CC BY 4.0 source paper).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are placed inside `namespace Papers.arxiv_2506_19582`.
- **Mathematical scope**:
  - Formalizes all mathematical definitions, propositions, lemmas, theorems, corollaries, and quantitative remarks from `arXiv:2506.19582v1`, including the 2D Bessel resolvent kernel $B_\alpha = (-\Delta + \alpha)^{-1}$, the radial profile $g_\alpha$ and Macdonald identity $g_1(r) = r K_1(r)$, the virial identity and Jensen variance inequality, the general exit-time differential inequality (`Proposition 2.15`) with its sharpness, the main blow-up criterion and maximal existence time bounds (`Theorem 2.1`), the scaling decay and blow-up creation results (`Corollaries 3.1–3.2`), the explicit logarithmic and dilogarithmic bounds (`Corollaries 3.4–3.6`), and the asymptotic and near-critical threshold comparisons (`Lemma 3.7`, `Propositions 3.8–3.9`).
  - **Local existence & joint non-vacuity**: Whereas the source paper takes local-in-time existence of solutions to the 2D Patlak–Keller–Segel system as background input, `LocalExistence.lean` proves local existence of classical nonnegative decaying solutions `IsPKSSolution` (`pksMaximalTime α n₀ > 0`) for every $\alpha > 0$ and smooth compactly supported nonnegative initial datum via a weighted Japanese-bracket parabolic Schauder fixed-point theorem, and `PKSNonvacuity.lean` exhibits genuine classical solution witnesses satisfying all main theorems and corollaries jointly.
  - **Exclusions & discrepancies**: Informal numerical decimal approximations in the *Two mass examples* paragraph ($M = 16\pi, 24\pi$) and open literature questions (such as whether the condition $V_2(n_0) < \gamma^*(\alpha, M)$ itself is sharp in Remark 2.14) are not proved as theorems, though the exact algebraic bounds $B_1(M) < Y_2(M) < B_2(M)$, strict monotonicity, and $C^\infty$ smoothness (`ContDiffOn ℝ ⊤`) of $Y_2$ are proved in `PolylogEstimates.lean` and `Corollaries.lean`. Two minor statement discrepancies in Remarks 2.3 and 2.5 are documented with counterexamples and sharp statements in `## Formalization Notes`.

## Module Map

| Module | File | Contents & Source Correspondence |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv-2506.19582.lean`](Papers/arxiv_2506_19582/) | Re-exports all 13 modules of `Papers.arxiv_2506_19582`. |
| `BesselProfile` | [`BesselProfile.lean`](Papers/arxiv_2506_19582/BesselProfile.lean) | 2D Bessel kernel `besselKernel2D` (via `ProbabilityTheory.shiftedBesselKernel`), profile `gProfile` (`g_1(r) = r K_1(r)`), concave `psiProfile`, inverse `gProfileInv`, gradient formula `∇ B_α(z) = -(g_α(‖z‖)/(2π‖z‖²)) z`, and `L¹(ℝ²)` integrability of `B_α` and `∇ B_α` (Section 1.1, Section 2.2). |
| `BesselConv` | [`BesselConv.lean`](Papers/arxiv_2506_19582/BesselConv.lean) | Bessel convolution `besselConv`, gradient convolution `besselGradConv`, `C²` regularity, `∇(B_α * f) = (∇ B_α) * f`, Laplace-transform representation, and resolvent PDE `(-Δ + α)(B_α * f) = f` (Section 1.1). |
| `BesselHolderOps` | [`BesselHolderOps.lean`](Papers/arxiv_2506_19582/BesselHolderOps.lean) | Exponential Japanese-bracket weights `expNegBracketHolder` / `expNegBracketSlab`, parabolic `1/2`-Hölder derivative and convolution operators `partialDerivHolderL`, `besselConvHolderL`, `besselGradConvHolderL`, and zero-trace interpolation bounds. |
| `PKSModel` | [`PKSModel.lean`](Papers/arxiv_2506_19582/PKSModel.lean) | Moments `totalMass`, `secondMoment`, `barycenter`, `variance2D`, moment–variance identities, classical decaying PDE solution predicate `IsPKSSolution`, maximal existence time `pksMaximalTime`, and time continuity of moments (Sections 1.1, 2.1–2.2). |
| `PKSMoments` | [`PKSMoments.lean`](Papers/arxiv_2506_19582/PKSMoments.lean) | Green/divergence integration by parts, weighted moment differentiation `IsPKSSolution.hasDerivAt_weighted_integral`, conservation of mass (`totalMass_eq`) and center of mass (`barycenter_eq`), and continuity of `V(t)` (Section 2.2 Step 1). |
| `PKSVirial` | [`PKSVirial.lean`](Papers/arxiv_2506_19582/PKSVirial.lean) | Exact virial identity `IsPKSSolution.hasDerivAt_secondMoment` ((2.20)), Jensen inequality on `Ψ_α`, variance differential inequality `deriv_variance2D_le` ((2.25)), universal bound `V'(t) ≤ 4`, and limiting `α = 0` bounds (Section 2.2 Steps 1–3, Remarks 2.2, 2.4, 2.6). |
| `ExitTimeODI` | [`ExitTimeODI.lean`](Papers/arxiv_2506_19582/ExitTimeODI.lean) | Root existence/uniqueness, exit-time map `thetaMap` and inverse `thetaInv`, `proposition_diffineq` / `proposition_diffineq_of_continuousOn_Ici` (`Proposition 2.15`), and exact equality sharpness `remark_diffineq_sharpness` (Section 2.3, Remarks 2.16–2.19). |
| `PolylogEstimates` | [`PolylogEstimates.lean`](Papers/arxiv_2506_19582/PolylogEstimates.lean) | Explicit bounds `tStarDoubleVal`, `lBoundVal`, `kBoundVal`, dilogarithmic remainder `uRemainderVal`, series representation, `rootY0`, `rootY2`, `rootY1`, `K ≤ L` equivalence, `lowerB1 < rootY2 < upperB2`, monotonicity, and `ContDiffOn ℝ ⊤` smoothness of `rootY2` (Section 3.2). |
| `GEstimates` | [`GEstimates.lean`](Papers/arxiv_2506_19582/GEstimates.lean) | Uniform lower bounds (`Lemma 3.7`), `v_c` comparison inverse, asymptotic inverse analysis and failure of `log(1/ρ)` (`Proposition 3.8`), quantitative near-critical ratio divergence (`Proposition 3.9`), and `γ*`, `γ*_{cc}`, `γ*_{ks}`, `γ**`, `Γ*_ε` near-critical (`M → 8π⁺`) and large-mass (`M → +∞`) comparisons (Sections 1.2, 2.1, 3.3). |
| `MainTheorem` | [`MainTheorem.lean`](Papers/arxiv_2506_19582/MainTheorem.lean) | `pks_blowup_theorem` (`Theorem 2.1`), `tStarAlpha`, `pksMaximalTime_le_tStarAlpha`, Section 1.2 thresholds/time bounds, uniform ball moment/variance API, Remarks 2.2–2.7 and 2.11, and the Remark 2.3 counterexample. |
| `Corollaries` | [`Corollaries.lean`](Papers/arxiv_2506_19582/Corollaries.lean) | Scaling decay `corollary_timedecay` (`Corollary 3.1`) and `α = 0` limits, invariant class `classE`, `corollary_blowcreation` (`Corollary 3.2`), `Remark 3.3`, `corollary_firstcoro` (`Corollary 3.4`), `corollary_secondcoro` (`Corollary 3.5`), post-corollary `Y₂` bounds/smoothness, and `corollary_explicitbup` (`Corollary 3.6`). |
| `LocalExistence` | [`LocalExistence.lean`](Papers/arxiv_2506_19582/LocalExistence.lean) | `pointwiseDiv_gradient_eq_laplacian`, parabolic weighted Hölder contraction fixed-point theorem `exists_local_isPKSSolution`, and strict positivity `pksMaximalTime_pos`. |
| `PKSNonvacuity` | [`PKSNonvacuity.lean`](Papers/arxiv_2506_19582/PKSNonvacuity.lean) | Smooth compactly supported radial initial data `smoothBumpDatum`, literal ball indicator `remark_ball_indicator_blowup_data` (Remark 2.10), small-variance vanishing `tendsto_tStarAlpha_small_variance` (Remark 2.7), Remark 2.5 zero-barycenter limit and centered `T*_{ks}` witness, fixed-variance divergence of `K` and `L`, joint classical solution witnesses for Theorem 2.1 and Corollaries 3.2, 3.4–3.6, and probabilistic variance identities (Remark 2.13). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_19582'
lake exe axioms --module 'Papers.arxiv_2506_19582'
```
