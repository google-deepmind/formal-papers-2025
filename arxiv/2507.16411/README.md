# The Fujita Exponent for a Mixed Local–Nonlocal Heat Equation on the Heisenberg Group

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **arXiv:2507.16411** (*The Fujita exponent for a heat equation with
mixed local and nonlocal nonlinearities on the Heisenberg group*, by Zineb Sabbagh, Ahmad Z. Fino,
and Mokhtar Kirane, 2025).

## Source & Attribution

- **Title**: *The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities on the Heisenberg group*
- **Author(s)**: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar Kirane
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.16411 (`arXiv:2507.16411v3`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live strictly inside `namespace Papers.arxiv_2507_16411` and build directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` infrastructure (`HeisenbergGroupN n`, Korányi
metric, Haar volume, horizontal vector fields and sub-Laplacian, Gaveau–Hulanicki heat kernel,
$C_0$/$L^p$ heat semigroups, and `MeasureTheory.riemannLiouvilleIntegral`). Every definition,
proposition, lemma, and theorem in the source paper is proved without `sorry` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms,
incorporating the corrected right-convolution order in Propositions 2.1–2.2 and the sharp
nonnegativity/monotonicity conditions in Theorem 2.5 documented with explicit counterexamples on
$\mathbf{H}_1$ in [Formalization Notes](#formalization-notes). Remarks 1.2 and 1.3 note open parameter ranges left
unresolved in the source paper and state no theorems.

## Module Map

| Module | Contents & Source Correspondence |
|---|---|
| `Exponents.lean` | Horizontal gradient (2.1) (`heisenbergGrad`); critical, balanced, scaled, and lifespan exponents (1.7), (3.1)–(3.4), Remark 1.1(a) (`pGamma`, `p1Star`, `p1StarENNReal`, `p2Star`, `p2StarStar`, `p2Tilde`, `p1Tilde`, `pSc1`, `qScaled`, `lifespanExpNonlocal`, `lifespanExpLocal`, `lifespanExpDecay`); Beta kernels (3.11)–(3.12); `signedPower` and `IsPowerLipschitz` (2.7). |
| `HorizontalIntegration.lean` | Horizontal integration by parts for the left-invariant vector fields $X_j, Y_j$, the Kohn sub-Laplacian $\Delta_{\mathbf{H}}$, and weighted cutoff identities (`integral_leftFieldX_mul_eq`, `integral_leftFieldY_mul_eq`, `integral_subLaplacian_mul_eq`). |
| `HeatRegularity.lean` | $C^2(\mathbf{H}_n)$ spatial smoothness, rapid decay and integrability of $X_j h_t, Y_j h_t, \Delta_{\mathbf{H}} h_t$, and pointwise time differentiation $\partial_t (S_{\mathbf{H}}(t) v) = \Delta_{\mathbf{H}} (S_{\mathbf{H}}(t) v)$ (`contDiff_heisenbergHeatSemigroup_space`, `hasDerivAt_heisenbergHeatSemigroup`). |
| `HeatGenerator.lean` | Cocompact $C_0$ mapping of $\Delta_{\mathbf{H}} S_{\mathbf{H}}(t) v$, uniqueness of $C([0, T], C_0(\mathbf{H}_n))$ solutions of the free heat equation (`c0_uniqueness_of_heatEq`), $\Delta_{\mathbf{H}}$ generator limit on $D(\Delta_{\mathbf{H}}) \cap C_0$, and semigroup uniqueness (`heisenbergHeatSemigroupZeroAtInfty_unique`). |
| `HeatSemigroup.lean` | Left-sided Riemann–Liouville fractional integral Definition 2.1 (Equation (2.6)) on canonical `MeasureTheory.riemannLiouvilleIntegral`; full Proposition 2.1 (`heisenbergFreeHeat_properties`); full Proposition 2.2 (`heisenbergHeatSemigroup_properties`); $L^p$–$L^q$ estimate Lemma 2.3 (`heisenbergHeatSemigroup_lp_lq`); small-time vanishing Lemma 2.4 (`tendsto_heisenbergHeatSemigroup_small_time_zero`); convolution-order counterexample (`exists_heisenbergConv_heatKernel_comm_ne`). |
| `MildSolution.lean` | Memory and generalized/power Duhamel operators (2.8), (1.6) linked directly to `MeasureTheory.riemannLiouvilleIntegral` (`memoryTerm_eq_gamma_smul_riemannLiouvilleIntegral`); mild solution and supersolution predicates Definition 1.1 (`IsGeneralMildSolutionOn`, `IsMildSolutionOn`, `IsGlobalMildSolution`, `IsMildSupersolutionOn`); $C_0([0,T])$ continuity, monotonicity, ball estimates, and Volterra uniqueness (`eq_on_of_isGeneralMildSolutionOn`). |
| `LocalExistenceCore.lean` | Small-time contraction existence and uniqueness, uniform restart continuation, and nonnegativity propagation (`existsUnique_isGeneralMildSolutionOn_small_time`, `exists_extension_isGeneralMildSolutionOn`, `nonneg_of_isGeneralMildSolutionOn`). |
| `ComparisonPrinciple.lean` | Picard iteration (`picardSeq`), unconditional supersolution nonnegativity (`nonneg_of_isMildSupersolutionOn`), Theorem 2.5(i)–(ii) (`comparison_principle_solutions`, `comparison_principle_supersolution`, `power_comparison_principle_solutions`, `power_comparison_principle_supersolution`), and Theorem 2.5 counterexamples on $\mathbf{H}_1$ (`comparison_counterexample_neg`, `comparison_supersolution_counterexample_nonmono`). |
| `LocalExistence.lean` | Maximal existence time $T_{\max} > 0$, canonical maximal solution on $[0, T_{\max})$, blow-up alternative, strict positivity, and $L^r$ persistence for Theorem 1.1 and Remark 1.1(c) (`general_local_existence_theorem`, `local_existence_theorem`). |
| `KatoSpace.lean` | Polynomial Korányi decay embedding into $L^{q_{\mathrm{sc}}}$ for Remark 1.1(b) (`memLp_qScaled_of_koranyi_decay`) and complete weighted Kato spaces $\Xi$, $\Xi_T$ ((3.7)–(3.8) and Section 3; `KatoFiber`, `KatoSpaceOn`, `katoBallOn`). |
| `KatoParameters.lean` | Dispersive $L^q \to L^r$ semigroup maps, $L^p$ Nemytskii operators, fractional time-memory bounds, and Kato parameter selection (`KatoParams`, `exists_katoParams`). |
| `KatoOperator.lean` | Self-mapping and strict contraction of the Kato Duhamel operator $\Phi$ on $\Xi$ and $\Xi_T$ ((3.9)–(3.14); `katoDuhamelMapGeneral`, `mapsTo_katoDuhamelMapGeneral`, `contractingWith_katoDuhamelMapGeneral`). |
| `KatoBootstrap.lean` | Global mild predicate (`IsGlobalGeneralMildSolution`), $L^p \cap C_0 \hookrightarrow L^r$ embeddings and interpolation, and finite-step $L^q \to C([0, T], C_0)$ bootstrap (`exists_c0_mildSolution_of_kato_bound`). |
| `GlobalExistenceBootstrap.lean` | Balanced-line ($p_2 = \tilde{p}_2$) global existence, uniqueness, and $C([0, \infty); L^{q_{\mathrm{sc}}})$ persistence requiring only small $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ for Section 3 and Remark 1.1(a), (c) (`global_existence_balanced_general`, `global_existence_balanced`). |
| `GlobalExistenceAmplitude.lean` | Uniform-in-time $L^\infty$ amplitude control $\|u(t)\|_{C_0} \le 1$ on $p_2 = \tilde{p}_2$ ((3.18)–(3.19); `global_existence_balanced_bounded_general`). |
| `GlobalExistence.lean` | Comparison reduction in regimes $p_2 > \tilde{p}_2$ (`global_existence_super_balanced`) and $p_2^{**} < p_2 < \tilde{p}_2$ (`global_existence_sub_balanced`), Theorem 1.2 and Remark 1.1(c) (`global_existence_general`, `global_existence_theorem`), and Remark 1.1(b) Korányi-decay global existence (`global_existence_of_decay_general`, `global_existence_of_decay_theorem`). |
| `WeakFormulation.lean` | Admissible $C^{1,2}$ space-time test functions and mild-to-weak equivalence on $[0, T] \times \mathbf{H}_n$ (`IsSpaceTimeTestFunOn`, `IsWeakSolutionOn`, `weak_formulation_of_isMildSolutionOn`). |
| `TestFunctions.lean` | Smooth rescaled Korányi spatial and space-time cutoff functions (`rescaledKoranyiCutoff`, `rescaledSpaceTimeCutoff`) with sub-Laplacian and time-derivative power-absorption bounds. |
| `BlowUpAndLifespan.lean` | Nonnegativity of pure-power mild solutions (`nonneg_of_isMildSolutionOn`) and master local/nonlocal nonlinear capacity inequalities (`nonlinear_capacity_inequality_local`, `nonlinear_capacity_inequality_nonlocal`). |
| `BlowUpTheorem.lean` | Iterated heat-kernel lower bounds `(b1)` and `(b2)` on Korányi balls and Theorem 1.3 finite-time blow-up for $p_1 \le p_1^*$ or $p_2 \le p_2^*$ (`blowup_theorem`). |
| `LifespanEstimates.lean` | Scaled lifespan $T_\varepsilon$ (`scaledLifespan`), Theorem 1.4 algebraic and critical exponential upper bounds (`lifespan_estimate_theorem`), and Theorem 1.5 slow-decay lifespan bound (`lifespan_decay_estimate_theorem`). |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_16411
lake exe axioms --module Papers.arxiv_2507_16411
```

## Formalization Notes

Source: Zineb Sabbagh, Ahmad Z. Fino, and Mokhtar Kirane, *The Fujita exponent for a heat equation
with mixed local and nonlocal nonlinearities on the Heisenberg group*, `arXiv:2507.16411`.

1. **Convolution order for the free Heisenberg heat flow (Section 2.2, Proposition 2.1 and Proposition 2.2(iv))**
   - *Source statement*: Section 2.1 defines the Heisenberg convolution by
     $$(f \ast_{\mathbb{H}} g)(\eta) = \int_{\mathbb{H}^n} f(\eta \circ \xi^{-1}) g(\xi)\,d\xi = \int_{\mathbb{H}^n} f(\xi) g(\xi^{-1} \circ \eta)\,d\xi.$$
     Propositions 2.1 and 2.2(iv) then write $u(\cdot, t) = h_t \ast_{\mathbb{H}} u_0$ and $S_{\mathbb{H}}(t) f = h_t \ast_{\mathbb{H}} f$.
   - *Mathematical discrepancy*: Because $\mathbb{H}^n$ ($n \ge 1$) is non-abelian and $\Delta_{\mathbb{H}}$ is left-invariant, the free heat flow generated by $\Delta_{\mathbb{H}}$ is the right convolution $u_0 \ast_{\mathbb{H}} h_t$, which differs in general from $h_t \ast_{\mathbb{H}} u_0$.
   - *Counterexample & repair*: `Papers.arxiv_2507_16411.exists_heisenbergConv_heatKernel_comm_ne` (`Papers/arxiv_2507_16411/HeatSemigroup.lean`) constructs an explicit nonnegative compactly supported $f \in C_0(\mathbf{H}_1) \cap \bigcap_{p \ge 1} L^p(\mathbf{H}_1)$ and $\eta \in \mathbf{H}_1$ satisfying `heisenbergConv (heisenbergHeatKernel 1 1) f η < heisenbergConv f (heisenbergHeatKernel 1 1) η`. Propositions 2.1 and 2.2(iv) are proved with the corrected order `heisenbergConv u₀ (heisenbergHeatKernel n t)` and `heisenbergConv f (heisenbergHeatKernel n t)` in `heisenbergFreeHeat_properties` and `heisenbergHeatSemigroup_properties`.

2. **Missing nonnegativity and monotonicity hypotheses in Theorem 2.5 (Section 2.3)**
   - *Source statement*: Theorem 2.5 assumes only the power-Lipschitz growth bound (2.7), $0 \le u_0 \le v_0$, and (in part (i)) $f(\mu) \le \tilde{f}(\nu)$, $g(\mu) \le \tilde{g}(\nu)$ for all $0 \le \mu \le \nu$, omitting $f(0) = g(0) = \tilde{f}(0) = \tilde{g}(0) = 0$ (required for $C_0(\mathbb{H}^n)$ preservation), nonnegativity $f, g \ge 0$ on $[0, \infty)$ (invoked tacitly in the proof of part (ii)), and monotonicity of general $(f, g)$ on $[0, \infty)$ in part (ii).
   - *Mathematical discrepancy*:
     - Without $f \ge 0$ on $[0, \infty)$, a smooth power-Lipschitz nonlinearity with $f(0) = 0$ and $f \le 0 = \tilde{f}$ (such as $f(x) = -A x^2 / (1 + x^2)$) can satisfy $0 \le u_0 \le v_0$ and drive the mild solution $u(t; u_0, f, 0)$ strictly negative while $v(t) = S_{\mathbb{H}}(t) u_0 \ge 0$ is both a mild solution for $(0, 0)$ and a mild supersolution for $(f, 0)$.
     - In part (ii) for general $(f, g)$ satisfying (2.7) with $f, g \ge 0$ and $f(0) = g(0) = 0$, without monotonicity of $f, g$ on $[0, \infty)$ a mild solution $u$ can exceed a nonnegative mild supersolution $v$ starting from $v_0 = 6 u_0$ (whereas the pure-power equation (1.1) automatically satisfies monotonicity on $[0, \infty)$).
   - *Counterexamples & repairs*:
     - `Papers.arxiv_2507_16411.comparison_counterexample_neg` (`Papers/arxiv_2507_16411/ComparisonPrinciple.lean`) exhibits explicit $c_1, T > 0$, nonpositive $f$ with `f 0 = 0` and `IsPowerLipschitz c₁ 2 f`, $g = 0$, $u_0 \ge 0$ in $C_0(\mathbf{H}_1)$, mild solution $u$, and mild supersolution $v$ satisfying $u(T, 1) < 0$.
     - `Papers.arxiv_2507_16411.comparison_supersolution_counterexample_nonmono` (`Papers/arxiv_2507_16411/ComparisonPrinciple.lean`) exhibits explicit $c_1, T > 0$, nonnegative `IsPowerLipschitz c₁ 2 f` with `f 0 = 0`, $g = 0$, $u_0 \ge 0$ in $C_0(\mathbf{H}_1)$, mild solution $u$, and nonnegative mild supersolution $v \ge 0$ satisfying $v(T, 1) < u(T, 1)$.
     - `comparison_principle_solutions` adds only the sharp conditions `f 0 = 0`, `g 0 = 0`, `f' 0 = 0`, `g' 0 = 0`, and nonnegativity `0 ≤ f`, `0 ≤ g` on $[0, \infty)$; `comparison_principle_supersolution` includes `f 0 = 0`, `g 0 = 0`, and monotonicity on $[0, \infty)$ (automatically implying $f, g \ge 0$ on $[0, \infty)$ and $v \ge 0$ via `nonneg_of_isMildSupersolutionOn`); and the pure-power specializations `power_comparison_principle_solutions` and `power_comparison_principle_supersolution` require no hypotheses beyond Theorem 2.5.
