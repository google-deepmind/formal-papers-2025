# Remarks on Fixed Point Assertions in Digital Topology, 11 (`arXiv:2512.15975v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurence Boxer, *"Remarks on Fixed Point Assertions in Digital Topology,
11"* (`arXiv:2512.15975v1`, 2025-12-17), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement-level discrepancies identified while formalizing Laurence Boxer,
*"Remarks on Fixed Point Assertions in Digital Topology, 11"* (`arXiv:2512.15975v1`,
`main-12-17-25.tex`, 2025-12-17), together with Lean 4 counterexamples on digital metric spaces and
the corresponding repaired declarations.

---

### 1. Exponent Bound $1 \le p$ for the $\ell_p$ Metric on $\mathbb{Z}^n$

- **Source location**: Subsection 2.2 (`\label{DigMetSp}`, `main-12-17-25.tex`,
  lines 230–237, `arXiv:2512.15975v1`).
- **Source statement**: For $x, y \in \mathbb{Z}^n$ and $p > 0$, $d(x, y) = (\sum_{i=1}^n |x_i -
  y_i|^p)^{1/p}$ is described as the $\ell_p$ metric.
- **Mathematical note**: When $0 < p < 1$ and $n \ge 2$, the $\ell_p$ expression is only a
  quasimetric and fails the triangle inequality on subsets of $\mathbb{Z}^n$ containing a unit
  square corner configuration. Specifically, for $p = 1/2 > 0$ on $\{0, 1\}^2 \subseteq
  \mathbb{Z}^2$,
  $$d((0, 0), (1, 1)) = (1^{1/2} + 1^{1/2})^2 = 4 > 1 + 1 = d((0, 0), (1, 0)) + d((1, 0), (1, 1)).$$
- **Lean counterexample**: `Papers.arxiv_2512_15975.not_intLpDist_triangle_half_dim_two` (with
  evaluations in `Papers.arxiv_2512_15975.intLpDist_half_dim_two_eval`) in
  `Papers/arxiv_2512_15975/Preliminaries.lean`.
- **Formalized statement**: `Papers.arxiv_2512_15975.lpDigitalMetricSpace` requires `[Fact (1 ≤ p)]`
  so that $(X, d, \kappa)$ forms a `MetricSpace` in all dimensions $n > 0$, while
  `Papers.arxiv_2512_15975.intLpDist` and `Papers.arxiv_2512_15975.one_le_intLpDist_of_ne`
  retain the formula and unit lower bound for arbitrary $p > 0$.

---

### 2. Explicit Uniform Discreteness in Amended Theorem 3.2

- **Source location**: Subsection 3.3, Theorem 3.2 (`\label{DineshEtal3.2corrected}`,
  `main-12-17-25.tex`, lines 615–627, `arXiv:2512.15975v1`).
- **Source statement**: The preceding list of modifications (lines 603–604) states that uniform
  discreteness of the metric $d$ is added, and the proof (line 661) applies Proposition 2.7, which requires uniform discreteness. In the formal theorem text on
  line 617, however, $(X, d, \kappa)$ is written as "Let $(X, d, \kappa)$ be a digital image"
  without stating that $(X, d, \kappa)$ is a uniformly discrete digital metric space.
- **Mathematical note**: Without uniform discreteness (or completeness of $(X, d)$), the fixed
  point conclusion does not hold. On the $c_1$-connected digital metric space
  $X = \mathbb{N} \subseteq \mathbb{Z}^1$ with metric $d(x, y) = |10^{-x} - 10^{-y}|$
  (`nonUniformlyDiscreteRay`), the successor shift $f(x) = x + 1$ (`raySuccMap`) is both
  $c_1$-continuous and metrically continuous, and satisfies inequality `(3.2)` for all $x, y \in X$ with $a = 1/5 \ge 0$ and $b = 0 \ge 0$
  ($a + b = 1/5 < 1/2$), since
  $$d(fx, fy) = \frac{1}{10}|10^{-x} - 10^{-y}| \le \frac{1}{10}(10^{-x} + 10^{-y})
    \le \frac{9}{50}(10^{-x} + 10^{-y}) = \frac{1}{5}[d(x, fx) + d(y, fy)],$$
  yet $f$ has no fixed point in $X$.
- **Lean counterexample**:
  `Papers.arxiv_2512_15975.raySuccMap_counterexample_without_uniformDiscreteness` in
  `Papers/arxiv_2512_15975/DineshEtal.lean`.
- **Amended statements**: `Papers.arxiv_2512_15975.exists_fixedPt_of_kannanChatterjea` and
  `Papers.arxiv_2512_15975.existsUnique_fixedPt_of_kannanChatterjea` make
  `(X : DigitalMetricSpace n)` and `(hd : IsUniformlyDiscrete X)` explicit (deduced from the
  complete-metric-space theorem
  `Papers.arxiv_2512_15975.existsUnique_fixedPt_of_kannanChatterjea_complete`).

---

### 3. Non-Strict Inequality in the Definition of a Digital Contraction Map

- **Source location**: Subsection 4.1, Definition 4.1 and Theorem 4.2
  (`\label{BanachPrinc}`, `main-12-17-25.tex`, lines 788–806, `arXiv:2512.15975v1`).
- **Source statement**: Definition 4.1 writes that $f : X \to X$ is a digital contraction map if
  for some $\alpha \in [0, 1)$ and all $x, y \in X$, $d(fx, fy) < \alpha \, d(x, y)$.
- **Mathematical note**: Evaluating the strict inequality at $x = y$ gives $0 = d(fx, fx) <
  \alpha \, d(x, x) = 0$, so no self-map on any nonempty digital metric space satisfies the strict
  inequality for all $x, y \in X$ (even a constant map on $[0, 1]_{\mathbb{Z}}$ with standard
  metric $|x - y|$, which satisfies $d(fx, fy) \le 0 \cdot d(x, y)$). Both the cited definition in
  Ege and Karaca (`[EgeKaraca-Ban]`) and the proof of Proposition 4.4 on line 873 (which concludes
  from $(G_1): d(Gx, Gy) \le a \, d(x, y)$ with $0 \le a < 1$ that $G$ is a digital contraction
  map) use the non-strict inequality $d(fx, fy) \le \alpha \, d(x, y)$.
- **Lean counterexamples**:
  `Papers.arxiv_2512_15975.not_exists_strict_digitalContraction_digitalMetricSpace` and
  `Papers.arxiv_2512_15975.const_satisfies_linear_le_not_strict_digitalContraction` in
  `Papers/arxiv_2512_15975/OAASalJah.lean`.
- **Amended definition and theorem**: `Papers.arxiv_2512_15975.IsDigitalContraction` uses
  $d(fx, fy) \le \alpha \, d(x, y)$ for all $x, y \in X$ with $0 \le \alpha < 1$, under which
  Theorem 4.2 (`Papers.arxiv_2512_15975.existsUnique_fixedPt_of_isDigitalContraction`) and
  Proposition 4.4 (`Papers.arxiv_2512_15975.oaa31_finite_triviality`) hold non-vacuously.

## Source & Attribution

- **Title**: *Remarks on Fixed Point Assertions in Digital Topology, 11*
- **Author(s)**: Laurence Boxer
- **Copyright**: Copyright © 2025 Laurence Boxer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15975 (`arXiv:2512.15975v1`, submitted 2025-12-17); arXiv
  math.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, theorem, proposition, remark, and counterexample in Sections 2–5 of
`arXiv:2512.15975v1` (`main-12-17-25.tex`) is formalized in `namespace Papers.arxiv_2512_15975`
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
imports or unproved assumptions:

- **Digital images and digital metric spaces**: modeled on integer lattices `Fin n → ℤ` ($n > 0$),
  simple graphs `SimpleGraph`, `SimpleGraph.DigitalImage n`, real `PiLp` spaces, and Mathlib
  `MetricSpace` structures.
- **Routine domain guard**: Proposition 4.4 (`oaa31_finite_triviality`) includes `[Nontrivial X]`
  alongside `[Finite X]` so that the minimum distinct-point separation
  $\min \{d(u, v) \mid u, v \in X,\, u \neq v\}$ (`minDistinctDist X`) is taken over a nonempty set
  and the finite diameter `finiteDiam X` is strictly positive. In Theorems 3.1, 3.2, and
  Proposition 3.4, Cauchy convergence of Picard iterates is deduced from the one-step geometric
  decay $d(x_i, x_{i+1}) \le r^i d(x_0, x_1)$ ($0 \le r < 1$) via the standard geometric series
  bound.
- **Statement discrepancies**: three minor statement-level discrepancies in `arXiv:2512.15975v1`
  ($1 \le p$ vs. $p > 0$ for the $\ell_p$ triangle inequality, making uniform discreteness explicit
  in Theorem 3.2 as noted in the preceding text, and using $\le$ rather than strict $<$ on the
  diagonal $x = y$ in Definition 4.1) are documented with Lean counterexamples in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
|Umbrella | `Papers/arxiv_2512_15975.lean` | Public re-export of all paper modules |
| Section 2 & §3.1 ($c_u$ note) | `Papers/arxiv_2512_15975/Preliminaries.lean` | $c_u$-adjacencies (`cuAdj_iff_coords`, `exists_nonadjacent_satisfying_dinesh_cu_clause`), $\kappa$-paths (`IsKappaPath`), $\kappa$-connectedness and maximal $\kappa$-components (`IsKappaConnected`, `kappaComponent`, `maximal_isKappaConnected_kappaComponent`), Rosenfeld–Boxer continuity equivalence (`isKappaContinuous_iff_adjOrEq`), `DigitalMetricSpace`, $\ell_p$ / Manhattan / Euclidean / shortest-path metrics (`lpDigitalMetricSpace`, `shortestPathDigitalMetricSpace`), uniform discreteness and completeness (`IsUniformlyDiscrete`, `isUniformlyDiscrete_of_finite`, `isUniformlyDiscrete_lpDigitalMetricSpace`, `isUniformlyDiscrete_shortestPathDigitalMetricSpace`, `nonUniformlyDiscreteRay`, `IsUniformlyDiscrete.isEventuallyConstant_of_cauchySeq`, `IsUniformlyDiscrete.completeSpace`), and the singleton characterization of the digital fixed point property (`hasDigitalFixedPointProperty_iff_encard_eq_one`, `hasImageFixedPointProperty_iff_encard_eq_one`) |
| Section 3 | `Papers/arxiv_2512_15975/DineshEtal.lean` | Reduction of parametric metrics at fixed $t > 0$ (`IsParametricMetric`, `metricSpaceOfParametricMetric`, `digitalMetricSpaceOfParametricMetric`), metric $\varepsilon$-$\delta$ continuity without digital continuity (`boxerStaecker_continuous_not_digitalContinuous`, `intervalJumpMap_continuous_not_digitalContinuous`), failure of $\delta / (1 - \delta) < 1$ on $[1/2, 1)$ (`one_le_div_one_sub_of_half_le`) and Ćirić quasi-contraction fixed point theorem for $0 \le c < 1/2$ (`existsUnique_fixedPt_of_quasiContraction_lt_half`), Kannan–Chatterjea fixed point theorems (`exists_fixedPt_of_kannanChatterjea`, `existsUnique_fixedPt_of_kannanChatterjea`) and non-uniformly-discrete counterexample (`raySuccMap_counterexample_without_uniformDiscreteness`), $\{2^k \mid k \in \mathbb{N}\}$ doubling counterexample (`powTwoDoubleMap_counterexample`), rational contraction fixed point proposition (`existsUnique_fixedPt_of_rationalContraction`), and non-constant 2D example (`jointWitness_satisfies_all_section3_theorems`) |
| Sections 4 & 5 | `Papers/arxiv_2512_15975/OAASalJah.lean` | Digital contractions and the digital Banach contraction principle (`IsDigitalContraction`, `existsUnique_fixedPt_of_isDigitalContraction`), finite diameter and minimum distinct-point separation (`finiteDiam`, `minDistinctDist`), finite-space triviality reduction (`oaa31_finite_triviality`) and 2D non-constant sharpness example (`threePointContraction_nonconstant_witness`), universal-quantifier and strict-inequality analysis of `[OAA]`'s first assertion (`oaa31_universal_triviality`, `not_oaa31_full_hypotheses`), ratio refutation $r = (e + f + h) / (1 - g - h) > 1$ and existential counterexample for `[OAA]`'s second assertion (`oaa32_ratio_lt_one_iff`, `exists_oaa32_params_ratio_ge_one`, `exists_counterexample_oaa32_existential`), and $[0, 1]_{\mathbb{Z}}$ involution counterexample refuting Saluja–Jhade's assertion (`IsSalJahContraction`, `unitIntervalFlip`, `exists_counterexample_salJah_assertion`, `not_forall_salJah_assertion`) |
