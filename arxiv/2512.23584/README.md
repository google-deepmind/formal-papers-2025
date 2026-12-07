# Set-Valued Riemann–Liouville Integral and Some Regular Selections

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhash Chandra and Syed Abbas, *Set-Valued Riemann-Liouville integral
and some Regular Selections* (`arXiv:2512.23584v2`, compiled from `New_Arxiv_Version.tex`).

## Scope & Verification

All definitions, propositions, theorems, remarks, examples, right-sided analogues, sharpness
witnesses, and the Caputo and Riemann–Liouville fractional differential inclusion applications from
`New_Arxiv_Version.tex` are formalized and proved in `namespace Papers.arxiv_2512_23584` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero additional axioms.

In `arXiv:2512.23584v2` (`New_Arxiv_Version.tex`), the literal statements of Theorems 3.2, 3.4,
and 3.9(a) hold under the stated boundedness hypothesis on $F$, while `Counterexamples.lean` and
`RegularSelections.lean` additionally retain sharpness witnesses at $\rho = 1/2$ showing that
dropping boundedness to mere integrable boundedness breaks pointwise nonemptiness, compactness,
Hausdorff continuity, and extremal-selection continuity. For the $\alpha \in (1, 2]$
Riemann–Liouville differential inclusion application (`New_Arxiv_Version.tex:930-931`), a mismatch
between the stated weighted-limit initial conditions
$\lim_{t \to t_0^+} (t - t_0)^{1 - \alpha} u(t) = c_0$ and
$\lim_{t \to t_0^+} (t - t_0)^{2 - \alpha} u'(t) = c_1$ and the accompanying Volterra integral
representation is documented with counterexamples and resolved under canonical Riemann–Liouville
initial conditions (and classical Cauchy conditions at $\alpha = 2$) in `RLApplication.lean`; see
`## Formalization Notes`. Section 4 (*Conclusion and future remarks*,
`New_Arxiv_Version.tex:934-941`) is expository prose containing no mathematical claims.

## Module Structure

- `Papers/arxiv_2512_23584.lean`: Umbrella entry point re-exporting all nine submodules.
- `Papers/arxiv_2512_23584/Preliminaries.lean`: Section 2 preliminaries (Definitions 2.1–2.8,
  Note 2.9, Remark 2.10, Definition 2.11) built on canonical `Mathlib` and `PaperLib` carriers
  (`MeasureTheory.riemannLiouvilleIntegral`, `TopologicalSpace.NonemptyCompacts`,
  `Metric.hausdorffDist`, `Metric.hausdorffEDist`, `eVariationOn`, `BoundedVariationOn`).
- `Papers/arxiv_2512_23584/MeasurableSelections.lean`: Borel measurability, integrable boundedness
  with Remark 2.14 witness `remark_unbounded_of_inv_sqrt`, analytic set-valued maps, Aumann's
  measurable selection theorem (Proposition 2.16 via
  `MeasureTheory.AnalyticSet.exists_measurable_uniformization`), lower/upper envelope measurability
  and Hausdorff stability, Definition 2.18 (`setValuedRLIntegral` over a.e. integrable selections
  `IsIntegrableAESelectionOn`, proved equal to pointwise integrable selections
  `IsIntegrableSelectionOn` via `setValuedRLIntegral_eq_pointwise`), and the exact closed-interval
  representation ${}_a\mathfrak{J}^\rho F(u) = [{}_a J^\rho \underline{f}(u), {}_a J^\rho \overline{f}(u)]$.
- `Papers/arxiv_2512_23584/BasicProperties.lean`: Theorem 3.1 (convexity), Theorem 3.2
  (nonemptiness for bounded maps for all $\rho > 0$, plus $\rho \ge 1$ and a.e.-$u$ variants),
  Theorem 3.3 (boundedness and explicit bound), scalar continuity and $\rho$-Hölder bounds, and
  Theorem 3.4 (compactness and Hausdorff continuity for bounded maps for all $\rho > 0$, plus
  $\rho \ge 1$).
- `Papers/arxiv_2512_23584/Counterexamples.lean`: Sharpness witnesses on $[0, 1]$ at $\rho = 1/2$
  showing that the boundedness hypothesis of Theorems 3.2, 3.4, and 3.9(a) cannot be weakened to
  mere integrable boundedness, together with `exists_integrablyBoundedOn_not_isBoundedSetValuedOn`
  for Remark 2.14.
- `Papers/arxiv_2512_23584/IntervalAndExamples.lean`: Definition 2.17 (Lupulescu left-sided
  interval-valued Riemann–Liouville integral `intervalRLIntegral` via canonical
  `BoxIntegral.Integrable` / `TauCeti.BoxIntegral.intervalBox` and embedding into
  `setValuedRLIntegral`), Example 2.19 ($F(t) = [0, t]$), Example 2.20 ($F(t) = \{1/t\}$), and
  Remark 2.21.
- `Papers/arxiv_2512_23584/VariationAndLipschitz.lean`: Boundedness of scalar BV functions, sharp
  scalar Lipschitz constant $L_0 = \frac{M}{\Gamma(\rho)}(b - a)^{\rho - 1}$ for $\rho \ge 1$,
  Theorem 3.5 and its convexity-free version supporting Remark 3.8, and Theorem 3.6.
- `Papers/arxiv_2512_23584/RegularSelections.lean`: Theorem 3.7 via Belov–Chistyakov
  (`PaperLib.Analysis.BoundedVariation.BelovChistyakov`), Remark 3.8, Theorem 3.9 (extremal
  selections $g_-, g_+$ and `sharpness_extremal_selections_discontinuous_half`), the Caputo
  $\alpha \in (1, 2)$ differential/integral inclusion application via canonical
  `MeasureTheory.caputoDerivOrder 2` (`PaperLib.Analysis.SpecialFunctions.CaputoLimit`,
  `New_Arxiv_Version.tex:899-929`), and the joint non-vacuity witness `nonvacuity_main_theorems` on
  $F(t) = [t, t + 1]$ over $[0, 1]$ with $\rho = 3/2$.
- `Papers/arxiv_2512_23584/RightSided.lean`: Remark 3.10 (`New_Arxiv_Version.tex:883-896`),
  defining the right-sided set-valued Riemann–Liouville integral $\mathfrak{J}_b^\rho F$
  (`setValuedRightRLIntegral`) over `rightRLIntegral` / `RightRLIntegrable` (with `PaperLib`
  left-sided bridge via `PaperLib.Analysis.SpecialFunctions.RiemannLiouville`) and proving
  right-sided analogues of Theorems 3.1–3.7, Remark 3.8, and Theorem 3.9(a)–(c) via reflection
  $s \mapsto a + b - s$, plus joint witness `nonvacuity_right_sided`.
- `Papers/arxiv_2512_23584/RLApplication.lean`: Riemann–Liouville $\alpha \in (1, 2]$ differential
  inclusion application (`New_Arxiv_Version.tex:930-931`) using canonical
  `MeasureTheory.riemannLiouvilleDerivOrder 2` (`PaperLib.Analysis.FractionalCalculus.DirichletLyapunov`):
  counterexamples to the literal weighted-limit initial conditions, sharp equivalence under
  canonical RL initial conditions (and $\alpha = 2$ classical boundary equivalence), regular and
  Lipschitz selection existence via Theorem 3.7, and the joint non-vacuity witness
  `nonvacuity_rl_application`.

## Result Correspondence

| Source item (`New_Arxiv_Version.tex`) | Lean declaration(s) in `Papers.arxiv_2512_23584` |
|:--- |:--- |
| Defs 2.1–2.8, Note 2.9, Rem 2.10, Def 2.11 (`124–236`) | `riemannLiouvilleIntegral_eq_intervalIntegral`, `setValuedGraphOn`, `hausdorffDist_eq_max_sSup_infDist`, `IsHausdorffContinuousOn`, `IsHausdorffLipschitzOn`, `setValuedEVariationOn`, `IsHausdorffBoundedVariationOn`, `IsNonnegSetValuedOn`, `IsBoundedSetValuedOn`, `IsBoundedSetValuedOn.nonempty_of_mem`, `hausdorffDist_singleton_zero_eq_sSup_abs`, `not_isBoundedSetValuedOn_const_Ici`, `IsSelectionOn`, `IsMeasurableSelectionOn`, `IsIntegrableAESelectionOn` |
| Def 2.12, Ex 2.13, Rem 2.14 (`237–265`) | `IsBorelSetValuedOn`, `IsIntegrablyBoundedOn`, `isIntegrablyBoundedOn_Icc_neg_id`, `IsBoundedSetValuedOn.isIntegrablyBoundedOn`, `remark_unbounded_of_inv_sqrt`, `exists_integrablyBoundedOn_not_isBoundedSetValuedOn` |
| Def 2.15, Prop 2.16 (`266–273`) | `IsAnalyticSetValuedOn`, `exists_measurable_selection_of_isAnalyticSetValuedOn` |
| Def 2.17 (`274–293`) | `IsIntervalValuedOn`, `IsBoxRiemannIntegrableOn`, `IsIntervalRiemannIntegrableOn`, `intervalRLIntegral`, `setValuedRLIntegral_eq_intervalRLIntegral` |
| Def 2.18 (`294–299`) | `setValuedRLIntegral`, `setValuedRLIntegral_eq_pointwise`, `setValuedRLIntegral_eq_Icc_of_isBoundedSetValuedOn` |
| Ex 2.19 (`300–317`) | `linearIntervalMap`, `riemannLiouvilleIntegral_mul_id`, `setValuedRLIntegral_linearIntervalMap` |
| Ex 2.20 (`318–333`) & Rem 2.21 (`334–342`) | `invZeroMap`, `not_integrableOn_inv_Icc`, `not_exists_isIntegrableAESelectionOn_invZeroMap`, `setValuedRLIntegral_invZeroMap`, `remark_nonempty_compact_without_integrable_selection` |
| Theorem 3.1 (`346–371`) | `convex_setValuedRLIntegral` |
| Theorem 3.2 (`372–407`) | `nonempty_setValuedRLIntegral_of_isBoundedSetValuedOn`, `nonempty_setValuedRLIntegral_of_one_le`, `ae_nonempty_setValuedRLIntegral`, `sharpness_nonempty_and_conti_half` |
| Theorem 3.3 (`408–441`) | `hausdorffDist_setValuedRLIntegral_singleton_zero_le`, `isBoundedSetValuedOn_setValuedRLIntegral` |
| Theorem 3.4 (`442–593`) | `theorem_conti_of_isBoundedSetValuedOn`, `theorem_conti_of_one_le`, `sharpness_nonempty_and_conti_half`, `sharpness_jump_discontinuity_half`, `sharpness_noncompact_half` |
| Theorem 3.5 (`594–716`) | `setValuedEVariationOn_setValuedRLIntegral_le`, `theorem_BV`, `theorem_BV_without_convexity` |
| Theorem 3.6 (`717–812`) | `exists_abs_le_of_isHausdorffLipschitzWithOn`, `isHausdorffLipschitzWithOn_setValuedRLIntegral_of_abs_le`, `theorem_LP` |
| Theorem 3.7 (`813–845`) & Rem 3.8 (`846–849`) | `theorem_maintheorem_bv`, `theorem_maintheorem_bv_without_convexity`, `theorem_maintheorem_lipschitz` |
| Theorem 3.9 (`850–882`) | `extremalLowerSelection`, `extremalUpperSelection`, `extremal_selections_continuous_of_isBoundedSetValuedOn`, `extremal_selections_continuous_of_one_le`, `sharpness_extremal_selections_discontinuous_half`, `extremal_selections_bv`, `extremal_selections_lipschitz` |
| Remark 3.10 (`883–896`) | `setValuedRightRLIntegral`, `setValuedRightRLIntegral_eq_left_comp_sub`, `convex_setValuedRightRLIntegral`, `nonempty_setValuedRightRLIntegral_of_isBoundedSetValuedOn`, `isBoundedSetValuedOn_setValuedRightRLIntegral`, `theorem_conti_right_of_isBoundedSetValuedOn`, `theorem_BV_right`, `theorem_LP_right`, `theorem_maintheorem_right_bv`, `theorem_maintheorem_right_lipschitz`, `extremalRightLowerSelection`, `extremalRightUpperSelection`, `extremal_right_selections_*`, `nonvacuity_right_sided` |
| Application — Caputo, Equations (3.5) and (3.6) (`899–929`) | `MeasureTheory.caputoDerivOrder 2`, `riemannLiouvilleIntegral_caputoDerivOrder_two`, `caputoDerivOrder_two_iff_riemannLiouvilleIntegral`, `caputo_diff_inclusion_iff_integral_inclusion`, `application_integral_operator_regular_selection`, `application_integral_operator_lipschitz_selection` |
| Application — Riemann–Liouville $\alpha \in (1, 2]$ (`930–931`) | `counterexample_literal_rl_weighted_initial_conditions`, `counterexample_literal_rl_weighted_initial_conditions_c1_zero`, `counterexample_literal_rl_weighted_initial_conditions_alpha_two`, `MeasureTheory.riemannLiouvilleDerivOrder 2`, `rlDerivOrder_two_iff_riemannLiouvilleIntegral`, `rl_diff_inclusion_iff_integral_inclusion`, `secondDeriv_iff_riemannLiouvilleIntegral_two`, `secondDeriv_diff_inclusion_iff_integral_inclusion`, `rl_application_integral_operator_*`, `nonvacuity_rl_application` |

## Formalization Notes

All references below cite the compiled LaTeX source `New_Arxiv_Version.tex` of Subhash Chandra and
Syed Abbas, *Set-Valued Riemann-Liouville integral and some Regular Selections* (`arXiv:2512.23584v2`).
All counterexamples and repaired formulations below are verified in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Application — Initial Conditions for the $\alpha \in (1, 2]$ Riemann–Liouville Inclusion (`New_Arxiv_Version.tex:930-931`)

- **Compiled claim**: For the Riemann–Liouville fractional differential inclusion
  $${}^{RL}D_{t_0}^\alpha u(t) \in F(t, u(t)) \quad \text{a.e. } t \in [t_0, T]$$
  with $\alpha \in (1, 2]$, the paper writes initial conditions
  $$\lim_{t \to t_0^+} (t - t_0)^{1 - \alpha} u(t) = c_0, \qquad \lim_{t \to t_0^+} (t - t_0)^{2 - \alpha} u'(t) = c_1,$$
  and pairs them with the Volterra integral form
  $$u(t) \in c_0 \frac{(t - t_0)^{\alpha - 1}}{\Gamma(\alpha)} + c_1 \frac{(t - t_0)^{\alpha - 2}}{\Gamma(\alpha - 1)} + \frac{1}{\Gamma(\alpha)} \int_{t_0}^t (t - s)^{\alpha - 1} v(s)\,ds.$$
- **Mathematical note**: The weighted pointwise initial limits do not match the stated integral
  representation:
  1. When $c_1 \ne 0$ and $\alpha \in (1, 2)$, $(t - t_0)^{\alpha - 2}$ dominates near $t_0^+$, so
     $(t - t_0)^{1 - \alpha} u(t) \sim \frac{c_1}{\Gamma(\alpha - 1)} (t - t_0)^{-1}$ diverges as
     $t \to t_0^+$, and $(t - t_0)^{2 - \alpha} u'(t)$ diverges like $(t - t_0)^{-1}$ as well.
  2. Even when $c_1 = 0$ and $c_0 \ne 0$, $(t - t_0)^{1 - \alpha} u(t) \to \frac{c_0}{\Gamma(\alpha)} \ne c_0$
     (since $\Gamma(\alpha) < 1$ on $(1, 2)$) and $(t - t_0)^{2 - \alpha} u'(t) \to \frac{(\alpha - 1) c_0}{\Gamma(\alpha)} \ne 0 = c_1$.
  3. At the classical endpoint $\alpha = 2$, the integral formula reduces to
     $c_1 + c_0 (t - t_0) + \int_{t_0}^t (t - s) v(s)\,ds$, whose Cauchy data are $u(t_0) = c_1$
     and $u'(t_0) = c_0$ rather than $(t - t_0)^{-1} u(t) \to c_0$ and $u'(t) \to c_1$.
- **Counterexamples (`Papers/arxiv_2512_23584/RLApplication.lean`)**:
  - `Papers.arxiv_2512_23584.counterexample_literal_rl_weighted_initial_conditions` exhibits
    $\alpha = 3/2$, $t_0 = 0$, $T = 1$, $c_0 = 0$, $c_1 = 1$, $v = 0$, and $u(t) = t^{-1/2}/\Gamma(1/2)$,
    proving ${}^{RL} D_0^{3/2} u(t) = 0$ on $(0, 1)$ and exact membership in the stated integral
    form while $(t - 0)^{1 - 3/2} u(t) \to +\infty$ and $(t - 0)^{2 - 3/2} u'(t) \to -\infty$.
  - `Papers.arxiv_2512_23584.counterexample_literal_rl_weighted_initial_conditions_c1_zero`
    witnesses the $\Gamma(\alpha)$ and $(t - t_0)^{2 - \alpha} u'$ discrepancy for $c_1 = 0, c_0 = 1$ at $\alpha = 3/2$.
  - `Papers.arxiv_2512_23584.counterexample_literal_rl_weighted_initial_conditions_alpha_two`
    witnesses the discrepancy at $\alpha = 2$ with $u(t) = t$ ($c_0 = 1, c_1 = 0$).
- **Sharp repaired formulation (`Papers/arxiv_2512_23584/RLApplication.lean`)**:
  - For $\alpha \in (1, 2)$, `rlDerivOrder_two_iff_riemannLiouvilleIntegral` and
    `rl_diff_inclusion_iff_integral_inclusion` establish exact equivalence between
    ${}^{RL}D_{t_0}^\alpha u(t) \in F(t, u(t))$ and the stated integral inclusion under the canonical
    Riemann–Liouville initial conditions
    $$\lim_{t \to t_0^+} ({}_{t_0} J^{2 - \alpha} u)(t) = c_1, \qquad \lim_{t \to t_0^+} \frac{d}{dt} ({}_{t_0} J^{2 - \alpha} u)(t) = c_0.$$
  - At $\alpha = 2$, `secondDeriv_iff_riemannLiouvilleIntegral_two` and
    `secondDeriv_diff_inclusion_iff_integral_inclusion` establish exact equivalence for
    $u''(t) \in F(t, u(t))$ with $u(t_0) = c_1$ and $u'(t_0) = c_0$.
  - Regular bounded-variation and Lipschitz selection theorems (`rl_application_integral_operator_*`)
    and joint non-vacuity witness `nonvacuity_rl_application` hold directly on $[t_1, T]$ ($t_0 < t_1$)
    in general and on $[t_0, T]$ when $c_1 = 0$ or $\alpha = 2$.

## Source & Attribution

- **Title**: *Set-Valued Riemann-Liouville integral and some Regular Selections*
- **Author(s)**: Subhash Chandra, Syed Abbas
- **Copyright**: Copyright © 2025 Subhash Chandra, Syed Abbas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23584 (`arXiv:2512.23584v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
