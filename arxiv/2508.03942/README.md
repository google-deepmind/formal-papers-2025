# Dynamics of singularly perturbed sliding flow in Filippov systems (`arXiv:2508.03942`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Kowalczyk and Jan Sieber, *"Dynamics of singularly perturbed sliding
flow in Filippov systems"* (`arXiv:2508.03942v1`, `2025-08-05`), compiled from
`main.tex`.

## Source & Attribution

- **Title**: *Dynamics of singularly perturbed sliding flow in Filippov systems*
- **Author(s)**: Piotr Kowalczyk, Jan Sieber
- **Copyright**: Copyright © 2025 Piotr Kowalczyk, Jan Sieber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03942 (`arXiv:2508.03942v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical assumption, definition, classification result, lemma, corollary, and theorem of
Sections 2–7 of `arXiv:2508.03942` is formalized `sorry`-free on finite-dimensional real Hilbert
spaces `(E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`
(reusing `PaperLib.Analysis.ODE.Filippov`, `PaperLib.Analysis.ODE.HyperbolicLinear`,
`TauCeti.Analysis.Normed.Operator.Exponential`, and `TauCeti.MeasureTheory.Integral.Exp.Decay`).
All minor statement/formula discrepancies in the source preprint (Theorem 2.1 quantifier order and
fast-drift sign in Eq. (11), Lemma 4's proof formula in Eq. (55), Corollary 2 and Theorem 5.1's
`|y|`-only uniformity off `ℋ₀`, Theorem 6.1's endpoint derivative limit, and Example 2's boundary
degeneracy) are formally analyzed via explicit counterexamples and repaired in full; see
`## Formalization Notes` below. For Section 7's numerical simulations (`figures/fig1_phase_sp.png`,
`figures/fig_ex2.png`), we formalize the exact parameter realizations, reduced sliding ratios `2/5`
and `5/13`, and existence/uniqueness of stable period-1 cycles; floating-point trajectory plots and
numerical integration times (`1.4857`, `2.2285`, `0.0263`, `0.0421`) are omitted as non-symbolic
numerical illustrations.

## Module Structure

- `Papers/arxiv_2508_03942/Defs.lean`: `SlowFastFilippovSystem`, `LinearizedSlowFast`, Hurwitz
  inversion `gyInvEquiv`, reduced sliding vector field `frds₀` (`α_{rd}^0`), levels `T_±, S_±`,
  switching functional `switchFun`, phase subsets `H0`, `HPlus`, `HMinus`, `H0Plus`, `H0yPlus`,
  `H0su`, explicit affine flows `F_±`, and Section 3 origin shifts.
- `Papers/arxiv_2508_03942/Classification.lean`: moving fast coordinate transform `toMovingFast` /
  `fromMovingFast`, truncated affine sliding vector field `fullSlidingVec`, six-case
  classification `SwitchingSignature` (Table 1 / Figure 1), uniqueness and `+`/`-` duality, and
  concrete planar-slow / scalar-fast witnesses for all six cases.
- `Papers/arxiv_2508_03942/ReturnMap.lean`: sign discrepancy check
  `switchAlongMinus_deriv_zero_ne_printed`, first return times `tMinus` / `tPlus`, skew-product
  Poincaré map `returnMap = (returnMapX, returnMapY)`, invariance of `ℋ₀⁺` (**Lemma 4**), and
  explicit exponential formula `returnMapY_eq_formula`.
- `Papers/arxiv_2508_03942/ReturnMapBounds.lean`: operator exponential bounds, Lyapunov quadratic
  norm contraction, absorbing closed bounded set `ℋ_{∞,y}⁺`, and uniform travel-time bounds
  (**Corollary 1**).
- `Papers/arxiv_2508_03942/DriftReachability.lean`: iterated travel times, `O(1/ℓ)` slow-drift
  convergence `exists_drift_bound` (**Lemma 5**), finite-time reachability `exists_reach_H0Plus`
  (**Corollary 2**), `ℋ₀` and `ℋ_{0,su}` specializations (`exists_reach_H0Plus_on_H0`,
  `exists_reach_H0Plus_on_H0su`), and disproof of the `‖y‖`-only uniform reachability claim
  (`exists_reach_time_gt_of_normY`, `not_exists_uniform_reach_time_of_normY`).
- `Papers/arxiv_2508_03942/Convergence.lean`: piecewise non-sliding truncated trajectories
  `NonSlidingTruncatedTraj` (allowing consecutive same-side segments at tangential grazing hits),
  global `O(1)` / `O(1/t)` sliding approximation `thm_convergence` (**Theorem 5.1**), `ℋ₀`
  specialization `thm_convergence_on_H0`, disproof of the `‖y₀‖`-only bound off `ℋ₀`
  (`not_thm_convergence_normY_only`), and non-vacuity witness `nonSlidingTruncatedTraj_exists`.
- `Papers/arxiv_2508_03942/NonlinearTaylor.lean`: implicit slow-manifold derivative `fderiv_yc_eq`,
  reduced switching differential `fderiv_h_reduced_eq`, uniform `C^2` Taylor/Lipschitz ball bounds,
  and full-system trajectory definition `NonSlidingFullTraj`.
- `Papers/arxiv_2508_03942/OneDimFast.lean`: normalized 1D-fast (`m = 1`) setup `OneDimFastData`,
  period-1 cycle equivalence `isPeriodOneCycle_iff_equations`, time-ratio identity
  `periodOne_time_ratio_eq_alphaRd`, return map `returnMap1D`, and `mapsTo_returnMap1D`.
- `Papers/arxiv_2508_03942/OneDimStableCycle.lean`: exact derivative `deriv_returnMap1D_eq_formula`,
  monotonicity, asymptotic derivative decay, one-sided endpoint derivatives
  (`hasDerivWithinAt_returnMap1D_Ici_TMinus`, `hasDerivWithinAt_returnMap1D_Iic_yslPlus`),
  endpoint-derivative limit `ψ(t₂(T_-)) < 1` and disproof `not_tendsto_deriv_returnMap1D_one`,
  **Theorem 6.1** (`thm_stable_fixed_point`, `existsUnique_stable_fixed_point`), and Section 7
  Examples 1–2.
- `Papers/arxiv_2508_03942/PerturbationDuhamel.lean`: rescaled moving-frame coordinates
  `rescaledX`, `rescaledY`, `rescaledH`, exact Duhamel formula `duhamel_movingFast_eq`, and
  `ρ_t`-independent `O(1)` bounds `duhamel_movingFast_norm_le` and `rescaledH_abs_le`.
- `Papers/arxiv_2508_03942/Perturbation.lean`: `counterexampleSystem` disproving the literal
  `main.tex:300` quantifier order both with the printed `+` sign (`thm_main_approx_literal_false`)
  and with the repaired `-` sign (`thm_main_approx_quantifier_order_false`), and repaired
  **Theorem 2.1** (`SlowFastFilippovSystem.thm_main_approx`).
- `Papers/arxiv_2508_03942/PerturbationSignDisproof.lean`: `LinearizedSlowFast.toSlowFastSystem`,
  exact trajectory lifting `NonSlidingTruncatedTraj.toFullTraj`, and disproof
  `thm_main_approx_printed_sign_false` of the printed `+` fast-drift sign (`main.tex:313, 342`).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Status | Lean declaration(s) |
| :--- | :--- | :--- |
| Assumptions 1–3 | Formalized | `SlowFastFilippovSystem`, `LinearizedSlowFast`, `hrdx₀_ne_zero` (`Defs.lean`) |
| Theorem 2.1 (Eq. (11)) | Disproved & repaired | `thm_main_approx_literal_false`, `thm_main_approx_quantifier_order_false` (`Perturbation.lean`), `thm_main_approx_printed_sign_false` (`PerturbationSignDisproof.lean`), `SlowFastFilippovSystem.thm_main_approx` (`Perturbation.lean`) |
| Sec. 3 rescaling, shift, `F_±`, `F_s`, `T_±, S_±` | Formalized | `shiftX`, `shiftY`, `shift_eliminates_*` (`Defs.lean`), `toMovingFast`, `fullSlidingVec_eq_affine`, `isFilippovAttracting_truncated_iff`, `isFilippovEscaping_truncated_iff` (`Classification.lean`) |
| Sec. 4 six-case Table 1 & Fig. 1 (`slidecases.pdf`) | Formalized | `SwitchingSignature`, `existsUnique_switchingSignature`, `swapPlusMinus`, `witness*` (`Classification.lean`) |
| Lemma 4 & Eq. (55) (`main.tex:837`) note | Repaired & formalized | `returnMap_mem_H0Plus`, `returnMapY_eq_formula`, `switchAlongMinus_deriv_zero_ne_printed` (`ReturnMap.lean`) |
| Corollary 1 | Formalized | `exists_absorbing_ball_returnMapY`, `exists_uniform_travelTime_bounds` (`ReturnMapBounds.lean`) |
| Lemma 5 & Corollary 2 | Disproved off `ℋ₀` & formalized | `exists_drift_bound`, `exists_reach_H0Plus`, `exists_reach_H0Plus_on_H0`, `exists_reach_H0Plus_on_H0su`, `not_exists_uniform_reach_time_of_normY` (`DriftReachability.lean`) |
| Theorem 5.1 | Disproved off `ℋ₀` & formalized | `NonSlidingTruncatedTraj`, `thm_convergence`, `thm_convergence_on_H0`, `not_thm_convergence_normY_only`, `nonSlidingTruncatedTraj_exists` (`Convergence.lean`) |
| Sec. 6.1 (`m = 1`, period-1 equations) | Formalized | `OneDimFastData`, `isPeriodOneCycle_iff_equations`, `periodOne_time_ratio_eq_alphaRd`, `periodOne_drift_eq_frds₀`, `returnMap1D_eq_exp_formula` (`OneDimFast.lean`) |
| Theorem 6.1 | Endpoint note; rest proved | `thm_stable_fixed_point`, `existsUnique_stable_fixed_point`, `hasDerivWithinAt_returnMap1D_Ici_TMinus`, `hasDerivWithinAt_returnMap1D_Iic_yslPlus`, `not_tendsto_deriv_returnMap1D_one`, `counterexample_endpoint_deriv_limit` (`OneDimStableCycle.lean`) |
| Sec. 7 Examples 1–2 (`fig1_phase_sp.png`, `fig_ex2.png`) | Formalized | `example1Linearized`, `example1Data`, `example1Data_alphaRd`, `example1Data_existsUnique_stable_fixed_point`, `example2Linearized`, `example2PerturbedData`, `example2Data`, `example2Data_alphaRd`, `example2Data_existsUnique_stable_fixed_point` (`OneDimStableCycle.lean`) |

## Formalization Notes

During formal verification of `main.tex` (`arXiv:2508.03942v1`,
`2025-08-05`), the following locally repairable statement and formula discrepancies were identified.
In each case, the printed variant is formally disproved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using an explicit witness satisfying all standing hypotheses, and
the sharp repaired statement together with all downstream results of the paper is formally proved.

1. **Theorem 2.1 (`main.tex:300`) — Quantifier order of $\rho_f$ and $(\rho_x, \rho_y)$**:
   The printed statement quantifies $\exists \rho_f > 0$ before $\forall \rho_x, \rho_y, \rho_t > 0$
   requiring $(x(\varepsilon t) - x(0), y(\varepsilon t) - y(0)) = \varepsilon t \, v_{\mathrm{drift}} + \varepsilon \, r(t, \delta_x, \delta_y, \varepsilon)$
   with $|r| \le \rho_f$. Because $r(0, \delta_x, \delta_y, \varepsilon) = 0$ while the initial offset
   $y(0) - y_c(x_0) = \varepsilon \delta_y$ (up to norm $\varepsilon \rho_y$) induces an $O(\rho_y)$
   fast transient excursion over rescaled time $t = 1$, no $\rho_f$ can be uniform in $(\rho_x, \rho_y)$.
   - *Formal disproofs*: `Papers.arxiv_2508_03942.thm_main_approx_literal_false` (printed `+` drift
     sign) and `Papers.arxiv_2508_03942.thm_main_approx_quantifier_order_false` (repaired `-` drift
     sign) in `Papers/arxiv_2508_03942/Perturbation.lean`, constructed via the explicit $C^2$ system
     `Papers.arxiv_2508_03942.counterexampleSystem` (`f_+ = 1`, `f_- = -3/2`, `g(x,y,\varepsilon) = -x - y`,
     `h(x,y,\varepsilon) = x + 2y`, `y_c(x) = -x`, `x_0 = 0`, satisfying all global Section 2
     standing assumptions) and trajectory `Papers.arxiv_2508_03942.counterexampleSystem_nonSlidingFullTraj`.
   - *Formal repair*: `Papers.arxiv_2508_03942.SlowFastFilippovSystem.thm_main_approx` proves the
     intended statement with quantifier order $\forall \rho_x, \rho_y > 0,\; \exists \rho_f > 0,\; \forall \rho_t > 0,\; \exists \varepsilon_{\max} > 0,\dots$,
     keeping $\rho_f$ independent of the rescaled time horizon $\rho_t$.

2. **Theorem 2.1 (Eq. (11), `main.tex:313, 342`) — Sign of the slow-manifold fast drift term**:
   The printed display writes `+[g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)` for the fast component of the
   secular drift. Since $g(x, y_c(x), 0) = 0$ gives $D y_c(x_0) = -[g_y^0]^{-1} g_x^0$ (matching
   the truncated slow-manifold relation at `main.tex:461` and proved in
   `SlowFastFilippovSystem.fderiv_yc_eq`), motion along $y \approx y_c(x)$ drifts in $y$ at rate
   `-[g_y^0]^{-1} g_x^0 f_{rd,s}(x_0)`.
   - *Formal disproof*: `Papers.arxiv_2508_03942.thm_main_approx_printed_sign_false` in
     `Papers/arxiv_2508_03942/PerturbationSignDisproof.lean` refutes the printed `+` sign under all
     global Section 2 standing assumptions even under the repaired quantifier order, using
     `example1Linearized.toSlowFastSystem` (where `[g_y^0]^{-1} g_x^0 f_{rd,s}^0 = -3/20 ≠ 0`) and
     trajectory lifting `NonSlidingTruncatedTraj.toFullTraj`.
   - *Formal repair*: `Papers.arxiv_2508_03942.SlowFastFilippovSystem.thm_main_approx` establishes
     Eq. (11) with drift vector `(f_{rd,s}^0, -[g_y^0]^{-1} g_x^0 f_{rd,s}^0)`.

3. **Theorem 2.1 (`SlowFastFilippovSystem.thm_main_approx`) — Per-trajectory quantifier placement for $r$**:
   In `Papers.arxiv_2508_03942.SlowFastFilippovSystem.thm_main_approx`, the existential quantifier
   `∃ r` for the continuous remainder function `r(t, δ_x, δ_y, ε')` is placed inside the universal
   quantifiers `∀ ε x y` over the parameter and non-sliding trajectory (so `r` is constructed per
   trajectory and is constant in `(δ_x, δ_y, ε')`). This avoids assuming uniqueness or continuous
   dependence of non-sliding Filippov trajectories (which can fail in the repelling sliding
   region), while still proving the uniform $O(\varepsilon)$ error bound
   `‖r(t, δ_x, δ_y, ε')‖ ≤ ρ_f` (giving deviation `≤ ε * ρ_f` on `[0, ρ_t]`) with `ρ_f`
   independent of `ρ_t`.

4. **Lemma 4 proof (Eq. (55), `main.tex:837`) — Sign in switching functional $h_\pm(t; y)$**:
   The display prints `h_±(t; y) = h_{rd,x}^0 f_±^0 t + h_y^0 [g_y^0]^{-1} [e^{t g_y^0} - I][y - y_{sl,±}]`.
   Since $\mathcal{H}_0 = \{h_{\mathrm{rd},x}^0 x - h_y^0 [g_y^0]^{-1} y = 0\}$ (`main.tex:535`),
   substituting $(X_\pm^t(x), Y_\pm^t(y))$ gives a minus sign, matching Eq. (56) at `main.tex:841`.
   - *Formal disproof & repair*: `Papers.arxiv_2508_03942.LinearizedSlowFast.switchAlongMinus_deriv_zero_ne_printed`
     separates the printed derivative at $t = 0$ from the true derivative whenever `h_y^0 y ≠ S_-`;
     `switchAlongPlus_eq` and `switchAlongMinus_eq` establish the exact formulas with `-`.

5. **Corollary 2 (`main.tex:986`) and Theorem 5.1 (`main.tex:995`) — Dependence on $|H(x_0, y_0)|$ off $\mathcal{H}_0$**:
   Corollary 2 states that $t_{\mathrm{ini}}(y)$ has a uniform upper bound on $\{|y| \le y_{\mathrm{bd}}\}$,
   and Theorem 5.1 states that the $O(1/t)$ bound depends only on $|y|$. Outside $\mathcal{H}_0$,
   initial states $(x_0, 0)$ with large $H(x_0, 0) > 0$ undergo an $O(|H(x_0, 0)|)$ pre-segment
   under $F_+$ before reaching $\mathcal{H}_0^+$, so uniformity requires bounding $|H(x_0, y_0)|$
   or restricting to $\mathcal{H}_0$.
   - *Formal disproofs & repairs*: `Papers.arxiv_2508_03942.LinearizedSlowFast.exists_reach_time_gt_of_normY`
     and `not_exists_uniform_reach_time_of_normY` (`DriftReachability.lean`), and
     `not_thm_convergence_normY_only` (`Convergence.lean`), disprove the `‖y‖`-only uniform bounds
     off $\mathcal{H}_0$; `exists_reach_H0Plus` and `thm_convergence` prove the uniform bounds under
     `max ‖y‖ |H(x, y)| ≤ R`, while `exists_reach_H0Plus_on_H0` and `thm_convergence_on_H0` recover
     strictly `‖y‖`-only bounds on $\mathcal{H}_0$.

6. **Theorem 6.1 (`main.tex:1122, 1149`) — Endpoint derivative limit as $y_0 \downarrow T_-$**:
   For a fixed 1D-fast system with repelling sliding ($T_- < T_+$), sending $y_0 \downarrow T_-$ makes
   $t_1(y_0) \to 0^+$ and $y_1(y_0) \to T_- < T_+$, so $t_2(y_1(y_0)) \to t_2(T_-) > 0$ rather than
   $0$; hence $dy_2/dy_0 \to \psi(t_2(T_-)) < 1$ rather than $1$.
   - *Formal disproof & repair*: `Papers.arxiv_2508_03942.OneDimFastData.not_tendsto_deriv_returnMap1D_one`
     and `counterexample_endpoint_deriv_limit` (`OneDimStableCycle.lean`) disprove the limit $1$ for
     every `OneDimFastData E`; `tendsto_deriv_returnMap1D_nhdsGT_TMinus`,
     `hasDerivWithinAt_returnMap1D_Ici_TMinus`, and `hasDerivWithinAt_returnMap1D_Iic_yslPlus` prove
     the exact endpoint limit and one-sided derivatives, and `thm_stable_fixed_point` /
     `existsUnique_stable_fixed_point` prove all remaining assertions of Theorem 6.1 unconditionally.

7. **Section 7 Example 2 (`main.tex:1178–1187`) — Boundary degeneracy $T_- = T_+ = 0$**:
   The printed coefficients `h_{rd,x}^0 = [1, 0.5]`, `[g_y^0]^{-1} g_x^0 = [-1, -0.5]`, `-g_y^0 = 2`,
   `h_y^0 = 1` yield `h_x^0 = h_{rd,x}^0 + h_y^0 [g_y^0]^{-1} g_x^0 = [0, 0]` and hence
   $T_- = T_+ = 0$ (`Papers.arxiv_2508_03942.example2Linearized_levels`), on the boundary of
   repelling sliding while matching $\alpha_{\mathrm{rd}}^0 = 5/13$ (`example2Linearized_alphaRd`).
   Any perturbation `example2PerturbedData δ` (`δ > 0`, instantiated at `δ = 1/10` in `example2Data`)
   restores strict repelling sliding $T_- < T_+$ with $\alpha_{\mathrm{rd}}^0 = 5/13$ and a unique
   stable period-1 cycle (`example2Data_existsUnique_stable_fixed_point`).

8. **Minor typographical notes in `main.tex`**:
   `main.tex:653` (`f+^0` for `f_+^0`); `main.tex:736` (`p_2 = h_y^0 f_\pm^0` for `h_x^0 f_\pm^0 = T_\pm`);
   `main.tex:850` (omits `> 0`); `main.tex:924` (`h_y^0 y ≥ 0` for `T_+`); `main.tex:1009, 1022, 1037`
   (`n-2` for `n-1`, `x_2^2` for `x_2^1`, `0 = a x_0^1 + y_0 = 0`, equation cross-reference citing
   the periodicity time-ratio equation instead of the first-hit switching equation); `main.tex:1072`
   (`e^{-a t_2}` after `a = 1` scaling); `main.tex:1120, 1122` (omitted `x` after `h_{rd,x}^0`,
   `i = ±2` for `i = 1, 2`); `main.tex:1170` (`fig1` caption `f_+^0 = [-1, -1.5]^T` vs.
   `main.tex:1167` `[-1, -0.5]^T` matching `α = 0.4`).

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_03942
```
