# Formalization of `arXiv:2512.00703v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies identified in the compiled LaTeX
source `The-concentration-of-measure-2025-Nov.tex` of Xinyue Cheng
and Yalu Feng, *Concentration and relevant properties of Finsler metric measure manifolds*
(`arXiv:2512.00703v1`, 2025), together with compiling Lean 4 counterexamples and sharp repaired
formulations.

---

### 1. Constant-Threshold Regimes in Eqs. (4.4)–(4.5)

#### Source Location

- **Paper version**: `arXiv:2512.00703v1` (2025)
- **Compiled TeX**: Section 4 ("Observable diameter and concentration"), equations (4.4)
  and (4.5) (`The-concentration-of-measure-2025-Nov.tex`, lines 604–611, p. 11).

#### Compiled Source Statement

Lines 604–611 state:

> According to Theorem 4.1, if $(X, d, \mu)$ has normal concentration (3.2),
> then for $0 < \varepsilon < 1$,
> $${\rm ObsDiam}_{\mu}(X; \varepsilon) \leq 2\sqrt{\frac{1}{c}\log\frac{2C}{\varepsilon}}. \qquad (4.4)$$
> If $(X, d, \mu)$ has exponential concentration (3.3), then for $0 < \varepsilon < 1$,
> $${\rm ObsDiam}_{\mu}(X; \varepsilon) \leq \frac{2}{c}\log\frac{2C}{\varepsilon}. \qquad (4.5)$$

#### Note

In (3.2)–(3.3), normal and exponential concentration assert only
that $\alpha_\mu(r) \le C e^{-c r^2}$ (resp. $\le C e^{-c r}$) for some $C, c > 0$. Since
$\alpha_\mu(r) \le \frac{1}{2}$ holds universally, any space satisfying $\alpha_\mu(r) \le C e^{-c r^2}$
for some $0 < C < \frac{1}{2}$ (for example, any concentrated or point-mass space) satisfies (3.2) and
(3.3) with $0 < C < \frac{1}{2}$. For any $\varepsilon$ in the interval $2C < \varepsilon < 1$,
one has $0 < \frac{2C}{\varepsilon} < 1$ and hence $\log\frac{2C}{\varepsilon} < 0$, so the
radicand $\frac{1}{c}\log\frac{2C}{\varepsilon}$ in (4.4) is strictly negative (undefined in $\mathbb{R}$)
and the right-hand side $\frac{2}{c}\log\frac{2C}{\varepsilon}$ in (4.5) is strictly negative, whereas
${\rm ObsDiam}_\mu(X; \varepsilon) \ge 0$ always.

#### Compiling Lean 4 Counterexample

In `Papers/arxiv_2512_00703/Counterexamples.lean`,
`Papers.arxiv_2512_00703.eq_4_4_4_5_unguarded_counterexample` verifies that on the genuinely
irreversible metric probability space $(\mathbb{R}, \mathrm{asymmetricLineDist}\;1\;2, \delta_0)$
with $C = \frac{1}{4}$, $c = 1$, and $\varepsilon = \frac{3}{4} \in (0, 1)$:

- `IsIrreversibleMetricMeasureSpace d μ`, `¬ IsReversibleMetric d`,
  `HasNormalConcentrationWith d μ (1/4) 1`, and `HasExponentialConcentrationWith d μ (1/4) 1` all hold;
- yet $(1/c)\log(2C/\varepsilon) = \log(2/3) < 0$ and $(2/c)\log(2C/\varepsilon) = 2\log(2/3) < 0 \le \mathrm{ObsDiam}_\mu(\mathbb{R}; 3/4)$.

#### Sharp Amended Statement

In `Papers/arxiv_2512_00703/ObservableDiameter.lean`:

- When $2C \le \varepsilon$, `observableEDiam_eq_zero_of_hasNormalConcentrationWith_of_le` and
  `observableEDiam_eq_zero_of_hasExponentialConcentrationWith_of_le` show $\mathrm{ObsDiam}_\mu(X; \varepsilon) = 0$.
- When $0 < \varepsilon \le 2C$ (or under $C \ge \frac{1}{2}$ and $0 < \varepsilon < 1$, which
  includes Theorem 5.4 where $C = \frac{1}{2}$ and Theorem 6.1 where $C = 1$),
  `observableEDiam_le_of_hasNormalConcentrationWith`,
  `observableDiam_le_of_hasNormalConcentrationWith`,
  `observableDiam_le_of_hasNormalConcentrationWith_of_le`,
  `observableDiam_le_of_hasNormalConcentrationWith_of_half_le`,
  `observableEDiam_le_of_hasExponentialConcentrationWith`,
  `observableDiam_le_of_hasExponentialConcentrationWith`, and
  `observableDiam_le_of_hasExponentialConcentrationWith_of_half_le` (plus existential forms
  `exists_observableDiam_le_of_hasNormalConcentration` and
  `exists_observableEDiam_le_of_hasExponentialConcentration` with $C \ge \frac{1}{2}$)
  guarantee nonnegativity of $\log(2C/\varepsilon)$ together with the exact upper bounds (4.4)–(4.5).

---

### 2. Boundary and Saturation Hypotheses in Lemma 5.1

#### Source Location

- **Paper version**: `arXiv:2512.00703v1` (2025)
- **Compiled TeX**: Section 5 ("Isoperimetric inequality and concentration"),
  Lemma 5.1 (`The-concentration-of-measure-2025-Nov.tex`, lines 627–641, p. 11).

#### Compiled Source Statement

Lemma 5.1 states:

> Let $(M, F, \mathfrak{m})$ be an $n$-dimensional Finsler metric measure manifold. Assume that
> $I_{\mathfrak{m}} \geq \varphi' \circ \varphi^{-1}$ for some strictly increasing differentiable
> function $\varphi: I \subset \mathbb{R} \rightarrow [0, \mathfrak{m}(M)]$. Then, for every
> $r > 0$,
> $$\min\left\{\varphi^{-1}\left(\mathfrak{m}(B^{+}(E, r))\right), \varphi^{-1}\left(\mathfrak{m}(B^{-}(E, r))\right)\right\} \geq \varphi^{-1}\left(\mathfrak{m}(E)\right) + r.$$

In the proof (lines 634–638), the authors set $h(r) = \varphi^{-1}(\mathfrak{m}(B^+(E, r)))$ and
differentiate via the inverse function rule:
$$h'(r) = \frac{\mathfrak{m}^{+}(B^{+}(E, r))}{\varphi' \circ \varphi^{-1}(\mathfrak{m}(B^{+}(E, r)))} \geq 1.$$

#### Note

Without restricting $I$ to an open interval (with $\varphi' > 0$ on $I$) and guarding against the
boundary values $\mathfrak{m}(E) = 0$ and $\mathfrak{m}(B^{\pm}(E, r)) = \mathfrak{m}(M)$, the
inequality as stated does not hold for all subsets $E \subseteq M$ and all $r > 0$:

1. **Endpoint vanishing of $\varphi'$ on compact intervals**: When $I = [-L, L]$ is compact and
   $\varphi : [-L, L] \to [0, \mathfrak{m}(M)]$ is strictly increasing and differentiable with
   $\varphi(\pm L)$ hitting the boundary values $0$ and $\mathfrak{m}(M)$, the derivative $\varphi'$
   can vanish at $\pm L$ while still satisfying $I_{\mathfrak{m}}(u) \geq \varphi'(\varphi^{-1}(u))$
   for all $u \in [0, \mathfrak{m}(M)]$ (because $I_{\mathfrak{m}}(0) = I_{\mathfrak{m}}(\mathfrak{m}(M)) = 0$).
   At $E = \emptyset$ (where $B^{\pm}(\emptyset, r) = \emptyset$ and $\mathfrak{m}(\emptyset) = 0$) or
   whenever $\mathfrak{m}(B^{\pm}(E, r)) = \mathfrak{m}(M)$, the denominator
   $(\varphi' \circ \varphi^{-1})(\mathfrak{m}(B^{\pm}(E, r)))$ vanishes and $\varphi^{-1}$ is not
   differentiable at the boundary endpoints.
2. **Full-manifold saturation for large radii**: On any compact manifold $M$ of finite diameter $D$,
   for any nonempty subset $E \subseteq M$ and any $r > D$, $B^{\pm}(E, r) = M$ has measure
   $\mathfrak{m}(M)$. Even if $\varphi^{-1}(\mathfrak{m}(M)) = L < \infty$ is finite, the left-hand
   side is bounded above by $L$, whereas $\varphi^{-1}(\mathfrak{m}(E)) + r \to +\infty$ as
   $r \to +\infty$.

#### Compiling Lean 4 Counterexample

In `Papers/arxiv_2512_00703/Counterexamples.lean`,
`Papers.arxiv_2512_00703.lemma_5_1_unguarded_counterexample_unitCircle` constructs an explicit
counterexample on the genuine $1$-dimensional compact connected smooth Riemannian/Finsler probability
manifold $(S^1, g, \mathfrak{m})$ (`unitCircleSphere`, `riemannianFinsler 1`,
`normalizedRiemannianVolume 1 unitCircleSphere`, for which $I_{\mathfrak{m}}(u) \geq \frac{1}{10\pi}$
on $(0, 1)$ and $I_{\mathfrak{m}}(0) = I_{\mathfrak{m}}(1) = 0$):

- Take $L = 10\pi^2$ (`unitCircleCounterexampleLen`), $I = [-L, L]$,
  $$\varphi(t) = \frac{1}{2}\left(\sin\left(\frac{\pi t}{2L}\right) + 1\right), \qquad \varphi^{-1}(u) = \frac{2L}{\pi}\arcsin(2u - 1).$$
- Then $\varphi \in C^\infty(\mathbb{R})$ is strictly increasing on $[-L, L]$ onto $[0, 1]$ with
  inverse $\varphi^{-1} : [0, 1] \to [-L, L]$, and
  $\varphi'(\varphi^{-1}(u)) \leq \frac{\pi}{4L} = \frac{1}{40\pi} \leq I_{\mathfrak{m}}(u)$ for
  all $u \in [0, 1]$ (with equality $0 \leq 0$ at $u = 0, 1$).
- Yet the unguarded conclusion fails both at the empty set and at a half-measure semicircle:
  - For $E = \emptyset$ and $r = 1$:
    $$\min\left\{\varphi^{-1}(\mathfrak{m}(B^{+}(\emptyset, 1))), \varphi^{-1}(\mathfrak{m}(B^{-}(\emptyset, 1)))\right\} = -L < -L + 1 = \varphi^{-1}(\mathfrak{m}(\emptyset)) + 1.$$
  - For the measurable upper semicircle $E$ (`unitCircleUpperSemicircle`, $\mathfrak{m}(E) = 1/2$)
    and $r = 2L + 4 > \pi$:
    $$\min\left\{\varphi^{-1}(\mathfrak{m}(B^{+}(E, 2L + 4))), \varphi^{-1}(\mathfrak{m}(B^{-}(E, 2L + 4)))\right\} = L < 2L + 4 = \varphi^{-1}(\mathfrak{m}(E)) + (2L + 4).$$

#### Sharp Amended Statement

In `Papers/arxiv_2512_00703/FinslerIsoperimetricProfile.lean`,
`Papers.arxiv_2512_00703.finsler_forward_isoperimetric_comparison`,
`Papers.arxiv_2512_00703.finsler_backward_isoperimetric_comparison`,
`Papers.arxiv_2512_00703.finsler_min_isoperimetric_comparison`, and their finite-reversibility
counterparts (`*_of_reversibility`) prove the sharp amended version without compactness assumptions:

- Assume $I \subseteq \mathbb{R}$ is open, $\varphi$ is differentiable and strictly increasing on $I$
  with $\varphi'(t) > 0$ for all $t \in I$, $\varphi^{-1} : (0, \mathfrak{m}(M)) \to I$ satisfies
  $\varphi(\varphi^{-1}(u)) = u$ and $\mathfrak{m}^+(A), \mathfrak{m}^-(A) \geq \varphi'(\varphi^{-1}(u))$
  for Borel $A$ of measure $u \in (0, \mathfrak{m}(M))$ (or $I_{\mathfrak{m}}(u) \geq \varphi'(\varphi^{-1}(u))$
  under finite reversibility), and let $E \subseteq M$ be measurable with $\mathfrak{m}(E) > 0$ and
  $r > 0$ satisfy $\mathfrak{m}(B^{+}(E, r)) < \mathfrak{m}(M)$ and
  $\mathfrak{m}(B^{-}(E, r)) < \mathfrak{m}(M)$. Then
  $$\min\left\{\varphi^{-1}\left(\mathfrak{m}(B^{+}(E, r))\right), \varphi^{-1}\left(\mathfrak{m}(B^{-}(E, r))\right)\right\} \geq \varphi^{-1}\left(\mathfrak{m}(E)\right) + r.$$
- Rather than assuming differentiability of $s \mapsto \mathfrak{m}(B^{\pm}(E, s))$ or replacing
  $\liminf$ by a limit (cf. the remark preceding Lemma 5.1 on line 626), the Lean proof works
  directly from the raw $\liminf$ definition via a monotone step-increment lemma, so it holds for
  every measurable subset $E$ in the non-saturated regime.
- In Lemma 5.2 (`finsler_concentrationFunction_le_of_isoperimetricProfile_on` and
  `finsler_concentrationFunction_le_of_isoperimetricProfile`), this interior form applies directly:
  every competing set $E$ satisfies $\mathfrak{m}(E) \geq 1/2 > 0$, while if
  $\mathfrak{m}(B^{\pm}(E, r)) = 1$ then $1 - \mathfrak{m}(B^{\pm}(E, r)) = 0 \leq 1 - \varphi(\varphi^{-1}(1/2) + r)$ holds trivially.

---

### 3. Implicit Lower Dimension Restrictions in Section 6 (Corollary 6.2 and Theorem 6.3)

#### Source Location

- **Paper version**: `arXiv:2512.00703v1` (2025)
- **Compiled TeX**: Section 6 ("Spectrum and concentration"), Corollary 6.2
  (lines 749–754) and Theorem 6.3 (lines 759–800, pp. 13–14).

#### Compiled Source Statements

1. Corollary 6.2 (lines 749–754) states:
   > Let $(M, F, \mathfrak{m})$ be a closed Finsler metric measure manifold with $\mathfrak{m}(M) = 1$.
   > Then for $0 < \varepsilon < 1$,
   > $${\rm ObsDiam}_{\mathfrak{m}}(M; \varepsilon) \leq \frac{2\sqrt{2}}{\log 2} \log\frac{2}{\varepsilon} \cdot \frac{1}{\sqrt{\lambda_1(M)}}.$$
2. Theorem 6.3 (lines 759–765) states:
   > Let $(M, F, \mathfrak{m})$ be an $n$-dimensional closed Finsler metric measure manifold with
   > $\mathfrak{m}(M) = 1$. Assume that ${\rm Ric}_\infty \geq K$ and $|\tau| \leq a$ for some
   > $K \in \mathbb{R}$ and $a \geq 0$. Let $D$ be the diameter of $M$. Then
   > $\lambda_1(M) \leq C(n, a, K, D) / D^2$,
   with explicit expressions (lines 789 and 799) containing $\sqrt{|K|} / (\sqrt{n - 1} \log 2)$ and
   invoking Cheng–Feng relative ball-volume comparison ($n \geq 2$).

#### Note

1. **Dimension $n = 0$ in Corollary 6.2**: When $n = 0$, every connected closed $0$-dimensional
   smooth manifold is a singleton. Every scalar function on $M$ is constant with variance $0$, so
   the variational infimum defining $\lambda_1(M)$ is taken over an empty set ($\lambda_1(M) = 0$)
   and the diameter is $D = 0$, making $\frac{1}{\sqrt{\lambda_1(M)}}$ in Corollary 6.2 (and
   $\frac{1}{D^2}$ in Theorem 6.3) involve division by zero. Note that the qualitative exponential
   concentration statement of Theorem 6.1 holds even for $n = 0$, whereas $\lambda_1(M) > 0$ and
   Corollary 6.2 require $n \geq 1$.
2. **Dimension $n = 1$ in Theorem 6.3**: For $n = 1$ (for instance, the unit circle $S^1$), a closed
   connected $1$-dimensional Finsler manifold satisfies $D > 0$, $\lambda_1(M) > 0$, and
   $\mathrm{Ric}_\infty \geq 0$ (hence $\mathrm{Ric}_\infty \geq K$ for any $K \leq 0$), yet the
   factor $\sqrt{n - 1}$ in the denominator of $\sqrt{|K| / (n - 1)}$ in lines 774, 779, 783, 789,
   793, and 799 vanishes, so the stated formula for $C(n, a, K, D)$ divides by zero when $K \neq 0$
   and loses dependence on $K < 0$ (and the Cheng–Feng volume comparison cited from Cheng–Feng (2024),
   *J. Geom. Anal.* 34, 127, Propositions 3.2–3.3, requires $n \geq 2$).

#### Compiling Lean 4 Witnesses

In `Papers/arxiv_2512_00703/Counterexamples.lean`:

- `Papers.arxiv_2512_00703.cor_6_2_zero_dim_degeneracy` verifies on the $0$-dimensional closed
  connected Finsler probability space $(\mathbb{R}^0, \|\cdot\|, \delta_0)$ that
  `IsFinslerStructure 0 F`, `IsProbabilityMeasure 𝔪`, and `HasWeightedRicciInftyLowerBound 0 F 𝔪 1`
  hold, while `firstClosedEigenvalue 0 F 𝔪 = 0` and `finslerManifoldDiam 0 F = 0`, causing the
  Corollary 6.2 denominator `√(λ₁(M))` to vanish.
- `Papers.arxiv_2512_00703.thm_6_3_circle_dim_one_degeneracy` verifies on the $1$-dimensional closed
  connected Finsler probability manifold $(S^1, g, \overline{\mathrm{vol}}_g)$ that all standing
  hypotheses of Theorem 6.3 hold for $K = 0$ and $K = -1$ (including $D > 0$ and
  $\lambda_1(S^1) > 0$), yet $\sqrt{1 - 1} = 0$, causing the denominator of $\sqrt{|K|/(n-1)}$ to
  vanish and collapsing `chengEigenvalueConst 1 a (-1) D = chengEigenvalueConst 1 a 0 D`.

#### Sharp Amended Statements

- In `Papers/arxiv_2512_00703/FirstEigenvalue.lean`,
  `hasExponentialConcentration_finslerDist_of_closed` holds for all $n \ge 0$, while
  `firstClosedEigenvalue_pos`, `hasExponentialConcentrationWith_finslerDist_of_closed`, and
  Corollary 6.2 (`observableDiam_finslerDist_le_of_closed`) explicitly assume `(hn : 1 ≤ n)`.
- In `Papers/arxiv_2512_00703/ChengEigenvalueBound.lean`, `finslerManifoldDiam_pos` explicitly
  assumes `(hn : 1 ≤ n)`, while Theorem 6.3 (`firstClosedEigenvalue_le_chengEigenvalueConst` and
  `firstClosedEigenvalue_le_chengNonnegEigenvalueConst`) explicitly assumes `(hn : 2 ≤ n)`.

## Source & Attribution

- **Title**: *Concentration and relevant properties of Finsler metric measure manifolds*
- **Author(s)**: Xinyue Cheng, Yalu Feng
- **Copyright**: Copyright © 2025 Xinyue Cheng, Yalu Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00703 (`arXiv:2512.00703v1`, version `v1`, submitted 2025-11-30); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Scope

This directory contains a Lean 4 formalization of Xinyue Cheng and Yalu Feng, *Concentration and relevant properties of Finsler metric measure manifolds* (`arXiv:2512.00703v1`), inside `namespace Papers.arxiv_2512_00703` across the eight modules under `Papers/arxiv_2512_00703/`. All definitions and theorems are formulated on shared canonical carriers for smooth manifolds, tangent bundles, Minkowski norms, Finsler structures, Riemannian metrics, and Borel measures from `Mathlib`, `TauCeti`, and `PaperLib.Geometry.Finsler`.

### Explicit Hypotheses and Regularity Conventions

- `IsIrreversibleMetricMeasureSpace d μ` makes explicit joint continuity of `d` (`continuous_dist : Continuous (Function.uncurry d)`), `OpensMeasurableSpace X`, and `IsProbabilityMeasure μ` so open balls and open thickenings $B^\pm(A, r)$ are Borel measurable and every one-sided $L$-Lipschitz map is measurable.
- Smooth Finsler manifold results make explicit `[T2Space M]`, `[PreconnectedSpace M]` (or `[ConnectedSpace M]`), `[SecondCountableTopology M]` (where measure/Riemannian density constructions apply), `IsManifold (𝓡 n) ∞ M`, and `[BorelSpace M]`. Lemmas 5.1–5.2 (`finsler_min_isoperimetric_comparison`, `finsler_concentrationFunction_le_of_isoperimetricProfile`, and their `*_of_reversibility` variants) are proved without `[CompactSpace M]`.
- Section 6 quantitative exponential concentration (`hasExponentialConcentrationWith_finslerDist_of_closed`) and Corollary 6.2 (`observableDiam_finslerDist_le_of_closed`) require $1 \le n$ (since $\lambda_1(M) = 0$ on connected $0$-manifolds, whereas qualitative `hasExponentialConcentration_finslerDist_of_closed` holds for all $n \ge 0$). Theorem 6.3 (`firstClosedEigenvalue_le_chengEigenvalueConst` and `firstClosedEigenvalue_le_chengNonnegEigenvalueConst`) requires $2 \le n$ (since $D = 0$ when $n = 0$ and $\sqrt{n - 1} = 0$ in the Cheng–Feng volume comparison when $n = 1$).
- Equations (4.4)–(4.5) in Section 4 require $\varepsilon \le 2C$ (or $\frac{1}{2} \le C$) when $0 < C < \frac{1}{2}$, with `observableEDiam = 0` established when $2C \le \varepsilon$.

---

## Module Map

### Paper Formalization Modules (`namespace Papers.arxiv_2512_00703`)

| Paper Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Def. 2.1; §3 eqs. (3.1)–(3.6), Def. 3.1 | `Papers/arxiv_2512_00703/IrreversibleMetric.lean` | `IsIrreversibleMetric`, `IsReversibleMetric`, `asymmetricLineDist`, `forwardBall`, `backwardBall`, `IsIrreversibleMetricMeasureSpace`, `forwardThickening`, `backwardThickening`, `concentrationFunction`, `HasNormalConcentrationWith`, `HasExponentialConcentrationWith`, `IsIrrevLipschitz`, `IsMedian`, `exists_isMedian`, `measureReal_abs_sub_median_ge_le` |
| §3 Prop. 3.2, Thms. 3.3–3.4, Defs. 3.5–3.6, Thms. 3.7–3.11 | `Papers/arxiv_2512_00703/MeanAndMomentConcentration.lean` | `one_sub_measureReal_thickening_le_of_lipschitz_mean_tail`, `measureReal_abs_sub_integral_ge_le_weibull`, `hasNormalConcentration_iff_lipschitz_mean_tail`, `hasExponentialConcentration_iff_lipschitz_mean_tail`, `HasMomentConcentrationWith`, `HasLinearTailDecayWith`, `hasMomentConcentration_two_of_hasNormalConcentration`, `hasNormalConcentration_of_forall_hasMomentConcentrationWith_two`, `hasLinearTailDecayWith_of_hasMomentConcentrationWith_one`, `hasMomentConcentration_one_of_hasExponentialConcentration`, `hasExponentialConcentration_of_forall_hasMomentConcentrationWith_one` |
| §4 eqs. (4.1)–(4.5), Thm. 4.1 | `Papers/arxiv_2512_00703/ObservableDiameter.lean` | `irrevEDiam`, `partialEDiam`, `observableEDiam`, `observableDiam`, `observableEDiam_eq_iSup_iInf_ediam`, `concentrationEInv`, `concentrationInv`, `observableEDiam_le_two_mul_concentrationEInv`, `observableDiam_le_two_mul_concentrationInv`, `observableDiam_le_of_hasNormalConcentrationWith`, `observableDiam_le_of_hasExponentialConcentrationWith` |
| §3 Thms. 3.12–3.15; §5 eqs. (5.1)–(5.2), Lemmas 5.1–5.2 | `Papers/arxiv_2512_00703/FinslerIsoperimetricProfile.lean` | `finsler_hasNormalConcentration_iff_lipschitz_mean_tail`, `finsler_hasExponentialConcentration_iff_lipschitz_mean_tail`, `finsler_hasMomentConcentration_two_of_hasNormalConcentration`, `finsler_hasMomentConcentration_one_of_hasExponentialConcentration`, `finslerIsoperimetricProfile`, `finsler_forward_isoperimetric_comparison`, `finsler_backward_isoperimetric_comparison`, `finsler_min_isoperimetric_comparison`, `finsler_concentrationFunction_le_of_isoperimetricProfile`, `finsler_concentrationFunction_le_of_isoperimetricProfile_of_reversibility` |
| §5 Lemma 5.3, Thm. 5.4, Cor. 5.5 | `Papers/arxiv_2512_00703/BakryLedouxConcentration.lean` | `scaledGaussianQuantile`, `finslerIsoperimetricProfile_ge_sqrt_mul_gaussian`, `finsler_concentrationFunction_le_one_sub_scaledGaussianCDF`, `finsler_hasNormalConcentrationWith_of_ricciInfty_pos`, `finsler_observableDiam_le_of_ricciInfty_pos`, `unitTwoSphere_hasNormalConcentrationWith`, `unitTwoSphere_observableDiam_le` |
| §6 $\lambda_1(M)$, Thm. 6.1, Cor. 6.2 | `Papers/arxiv_2512_00703/FirstEigenvalue.lean` | `finslerVariance`, `finslerDirichletEnergy`, `firstClosedEigenvalue`, `firstClosedEigenvalue_pos`, `firstClosedEigenvalue_reverseFinsler`, `concentrationFunction_finslerDist_le_exp_firstClosedEigenvalue`, `hasExponentialConcentrationWith_finslerDist_of_closed`, `observableDiam_finslerDist_le_of_closed` |
| §6 Diameter & Thm. 6.3 | `Papers/arxiv_2512_00703/ChengEigenvalueBound.lean` | `finslerManifoldDiam`, `exists_finslerDist_eq_finslerManifoldDiam`, `finslerManifoldDiam_pos`, `chengCaseOneConst`, `chengEigenvalueConst`, `chengNonnegEigenvalueConst`, `firstClosedEigenvalue_le_chengEigenvalueConst`, `firstClosedEigenvalue_le_chengNonnegEigenvalueConst`, `unitTwoSphere_section6_joint_witness` |
| Statement counterexamples & degeneracy witnesses | `Papers/arxiv_2512_00703/Counterexamples.lean` | `eq_4_4_4_5_unguarded_counterexample`, `lemma_5_1_unguarded_counterexample_unitCircle`, `cor_6_2_zero_dim_degeneracy`, `thm_6_3_circle_dim_one_degeneracy` |

### Supporting Library Modules (`namespace FinslerGeometry`)

| Library Module | Role in Formalization |
|:--- |:--- |
| `PaperLib/Geometry/Finsler/ManifoldMetric.lean` | Smooth Finsler structures `IsFinslerStructure`, reverse Finsler metrics, dual co-metrics `finslerCoMetric`, asymmetric Finsler distance `finslerDist`, forward/backward balls and thickenings, Minkowski boundary contents, and Riemannian Finsler structures `riemannianFinsler` |
| `PaperLib/Geometry/Finsler/SprayCurvature.lean` | Spray Riemann curvature `sprayRiemann`, flag curvature `finslerFlagCurvature`, Finsler Ricci curvature `finslerRicci`, and density-dependent distortion, S-curvature, and $\dot{\mathbf{S}}$-curvature |
| `PaperLib/Geometry/Finsler/SmoothMeasure.lean` | Smooth positive measures `IsSmoothPositiveMeasure` on smooth manifolds, chart density transformation laws, normalized Riemannian volume, and standard Gaussian CDF/quantile/isoperimetric profile |
| `PaperLib/Geometry/Finsler/WeightedRicci.lean` | Manifold distortion $\tau$, S-curvature $\mathbf{S}$, $\dot{\mathbf{S}}$, weighted Ricci curvatures $\mathrm{Ric}_N$ and $\mathrm{Ric}_\infty$, curvature lower-bound predicates, and explicit computations on round spheres $S^n$ |
| `PaperLib/Geometry/Finsler/ComparisonPillars.lean` | Forward/backward metric completeness interfaces, Ohta's Finsler Bakry–Ledoux isoperimetric pillar, Wei–Wylie / Cheng–Feng relative ball-volume comparison pillar, compact-manifold corollaries, and base-case/sharpness theorems on Euclidean space and $1$-dimensional Gaussian space |

---
