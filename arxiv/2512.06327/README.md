# Curves in Hyperspaces Obtained by Intersection of $r$-Neighborhoods with a Fixed Subset

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arsen Galstyan and Alexey Tuzhilin, *Curves in hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset* (`arXiv:2512.06327`, dated `2025-12-06`; compiled source `sn-article.tex`).

## Source & Attribution

- **Title**: *Curves in hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset*
- **Author(s)**: Arsen Galstyan, Alexey Tuzhilin
- **Copyright**: Copyright © 2025 Arsen Galstyan, Alexey Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06327 (`arXiv:2512.06327v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $X$ be a metric (or real normed) space and let $A, B \subseteq X$ be nonempty subsets. For every radius $r > |A\, B| := \mathrm{setDist}(A, B)$, the paper studies the parameterized family
$$F_r(A, B) := B_r(A) \cap B \in \mathcal{P}_0(X)$$
inside the Hausdorff hyperspace $\mathcal{P}_0(X)$ endowed with the Hausdorff extended distance $d_H$.

This formalization establishes every definition, lemma, proposition, theorem, corollary, example, remark, and figure from `sn-article.tex` inside `namespace Papers.arxiv_2512_06327` with zero `sorry`s:

1. **Metric right continuity**: When $B$ is compact in a metric space $X$, $r \mapsto F_r(A, B)$ is right-continuous at every $r_0 > |A\, B|$. Compactness of $B$ is essential (shown both in $\mathbb{R} \setminus \{1\}$ and in infinite-dimensional normed spaces such as $\ell^2(\mathbb{N}, \mathbb{R})$ and $c_{00}$), and compactness alone does not yield left continuity in $\mathbb{R}^2$ without convexity of $B$.
2. **Normed continuity criterion**: When $A, B$ are nonempty convex subsets of a real normed space $X$, the point-to-set distance $r \mapsto |x\, F_r(A, B)|$ is convex on $(|A\, B|, \infty)$. Consequently, $r \mapsto F_r(A, B)$ is locally Lipschitz on compact subintervals $[q, t] \subset (Q, T)$—and continuous on $(Q, T)$, $(Q, \infty)$, or $(|A\, B|, \infty)$—if and only if $d_H(F_{s_1}(A, B), F_{s_2}(A, B)) < \infty$ for all $s_1, s_2$ in that interval.
3. **Dimension $\ge 3$ counterexample and dimension $\le 2$ finiteness**: In $\mathbb{R}^3$—and, by embedding into a $3$-dimensional subspace, in every real normed space $X$ with $\dim X \ge 3$ (`3 ≤ Module.rank ℝ X`)—a closed lower half-space and a closed convex elliptic cone with parabolic horizontal sections yield $d_H(F_{r_1}, F_{r_2}) = \infty$ for every $0 \le r_1 < r_2$, making $r \mapsto F_r$ discontinuous everywhere on $(0, \infty)$ and right-discontinuous at $0$. In contrast, whenever $X$ is a real normed space with $\dim X \le 2$ (`Module.rank ℝ X ≤ 2`, without any separate `[FiniteDimensional]` assumption, as well as the `Module.finrank ℝ X ≤ 2` form) and $A, B \subseteq X$ are nonempty convex sets, $d_H(F_r, F_s) < \infty$ for all $r, s > |A\, B|$, so $r \mapsto F_r(A, B)$ is automatically continuous on $(|A\, B|, \infty)$ and locally Lipschitz on every compact subinterval.

For the five statement and proof-step discrepancies found during formalization—each backed by a compiling Lean counterexample on genuine spaces and a complete repaired theorem—see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
| :--- | :--- | :--- |
| §2.1 Segments & Accessibility | [`Preliminaries.lean`](Papers/arxiv_2512_06327/Preliminaries.lean) | `halfOpenSegmentLeft`, `halfOpenSegmentRight`, `halfOpenSegmentRight_subset_interior` |
| §2.1 Frontiers | [`Preliminaries.lean`](Papers/arxiv_2512_06327/Preliminaries.lean) | `frontier_nonempty_of_nonempty_ne_univ`, `segment_inter_frontier_nonempty` |
| §2.1 $r$-Neighborhoods (`\label{dfn:one}`–`\label{sum_1}`) | [`Preliminaries.lean`](Papers/arxiv_2512_06327/Preliminaries.lean) | `cthickening_eq_setOf_infDist_le`, `InvNatWithNegOne`, `thickening_eq_interior_cthickening`, `cthickening_cthickening_eq_add` |
| §2.1 Rays in Convex Sets (`\label{as:ray}`–`\label{two_abz}`) | [`Preliminaries.lean`](Papers/arxiv_2512_06327/Preliminaries.lean) | `closedRay`, `not_closedRay_subset_cthickening`, `tendsto_norm_sub_and_unit_of_tendsto`, `closedRay_subset_of_isClosed` |
| §2.1 Hyperspace & `\label{Select}`, `\label{Main}` | [`Preliminaries.lean`](Papers/arxiv_2512_06327/Preliminaries.lean) | `Hyperspace`, `hausdorffEDist_eq_sInf_cthickening`, `tendsto_hyperspace_iInter_closure`, `thickeningInter`, `thickeningInterHyperspace` |
| §1 Figure 1 | [`MetricContinuity.lean`](Papers/arxiv_2512_06327/MetricContinuity.lean) | `fig1Rect`, `fig1Tri`, `not_subset_cthickening_fig1`, `lt_hausdorffDist_fig1`, `fig1_witness_lt_hausdorffDist` |
| §2.2.1 Metric Continuity | [`MetricContinuity.lean`](Papers/arxiv_2512_06327/MetricContinuity.lean) | `tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici`, `continuousWithinAt_thickeningInterHyperspace_Ici` |
| §2.2.1 Non-Compact Examples | [`MetricContinuity.lean`](Papers/arxiv_2512_06327/MetricContinuity.lean) | `Ex1Space`, `ex1B_not_isCompact`, `not_continuousWithinAt_ex1Hyperspace_Ici`, `ex1NormedGenB`, `ex1NormedB`, `ex1C00Basis`, `ex1ScaledB_isCompact`, `not_isClosed_ex1UnitConvB` |
| §2.2.1 Left Discontinuity | [`MetricContinuity.lean`](Papers/arxiv_2512_06327/MetricContinuity.lean) | `ex2Rect`, `ex2SetB`, `ex2SetB_isConnected`, `not_isPreconnected_thickeningInter_ex2_two`, `not_continuousAt_ex2Hyperspace_two` |
| §2.2.2 Normed Criterion (`\label{conv_func}`–`\label{cont_criterion}`) | [`NormedContinuity.lean`](Papers/arxiv_2512_06327/NormedContinuity.lean) | `convexOn_infDist_thickeningInter`, `lipschitz_thickeningInter_Icc_of_Ioo`, `continuousOn_thickeningInterHyperspace_Ioo_iff`, `continuous_thickeningInterHyperspace_iff`, `lipschitz_paper_const_zero_counterexample` |
| Abstract & §2.2.3 Dimension $\ge 3$ Example | [`InfiniteDistExample.lean`](Papers/arxiv_2512_06327/InfiniteDistExample.lean) | `infDistHalfspace`, `infDistCone`, `hausdorffEDist_thickeningInter_infDistExample_eq_top`, `not_continuous_infDistExampleHyperspace`, `exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank`, `infDistCone_rotated_halfspace_counterexample` |
| §2.2.3 Dimension $\le 2$ (`\label{lem:out_of_ray}`–`\label{thm_lem_2}`) | [`LowDimFiniteDist.lean`](Papers/arxiv_2512_06327/LowDimFiniteDist.lean) | `eventually_notMem_closedRay_of_cthickening`, `closedRay_subset_cthickening_of_tendsto`, `hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two`, `nonvacuity_halfPlane_quadrant_thickeningInter`, `norm_equiv_coord_step_counterexample`, `property_corner_chord_slope_counterexample` |
| §2.2.3 Dimension $\le 2$ Continuity & Rank Forms | [`LowDimContinuity.lean`](Papers/arxiv_2512_06327/LowDimContinuity.lean) | `hausdorffEDist_thickeningInter_ne_top_of_rank_le_two`, `continuous_thickeningInterHyperspace_of_rank_le_two`, `continuous_thickeningInterHyperspace_of_finrank_le_two`, `lipschitz_thickeningInter_Icc_of_rank_le_two`, `tendsto_hausdorffDist_thickeningInter_of_rank_le_two`, `continuous_halfPlane_quadrant_thickeningInter` |

## Umbrella Module

All modules above are re-exported by [`../arxiv-2512.06327.lean`](Papers/arxiv_2512_06327/).

## Formalization Notes

This file documents the statement and proof-step discrepancies encountered while formalizing Arsen Galstyan and Alexey Tuzhilin, *Curves in hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset* (`arXiv:2512.06327`, dated `2025-12-06`; compiled source `sn-article.tex`).

All main theorems of the preprint (`\label{thm:rightSemicont}`, and `\label{cor:without_fin_dist}`) hold and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The items below record exact hypotheses or intermediate proof steps that require refinement beyond the wording in the compiled LaTeX source, together with Lean counterexamples on genuine spaces and the corresponding repaired formalizations.

---

### 1. Missing normalization and separation hypotheses in Example `\label{ex:first_normed}`

- **Source location**: `sn-article.tex`, Example `\label{ex:first_normed}`, lines 359–361 (`arXiv:2512.06327`, `2025-12-06`).
- **Discrepancy**: The example lets $X$ be an infinite-dimensional real normed space with a countable basis $e_1, e_2, \ldots$, puts $A = \{0\}$ and $B = \{0\} \cup \{(1 + 1/n)e_n\}_{n=1}^\infty$, and claims that $B$ is closed and bounded (but not compact) and that $F_r(A, B)$ is right-discontinuous at $r = 1$. Without normalization ($\|e_n\| = 1$) and uniform pairwise separation ($\inf_{m \ne n} \|e_m - e_n\| > 0$), both claims fail for genuine countable Hamel bases of infinite-dimensional real normed spaces:
  1. If the basis elements shrink to $0$ (e.g., $w_n = \frac{1}{2(n+1)} e_n$ in the infinite-dimensional pre-Hilbert space $c_{00} \subset \ell^2$), then $\|(1 + 1/n) w_n\| \to 0$, so $B$ is **compact** and $F_r(A, B) = B$ is constant (hence right-continuous) for all $r \ge 1$.
  2. Even when $\|e_n\| = 1$ for every $n$, if the basis vectors converge in $X$ (e.g., $e_0 = v_0$ and $e_k = (1 + k^{-2})^{-1/2}(v_0 + k^{-1} v_k)$ for $k \ge 1$ in $c_{00}$), then $(1 + 1/(n+1)) e_n \to v_0 \notin B$, so $B$ is **not closed**.
  (Note also that complete infinite-dimensional normed spaces such as $\ell^2(\mathbb{N}, \mathbb{R})$ do not admit countable Hamel bases, so the construction uses either an orthonormal Schauder basis in $\ell^2$ or an orthonormal Hamel basis in $c_{00}$.)
- **Lean counterexamples** (`Papers/arxiv_2512_06327/MetricContinuity.lean`):
  - `not_finiteDimensional_ex1C00Subspace` verifies that `ex1C00Subspace` ($c_{00} \subset \ell^2(\mathbb{N}, \mathbb{R})$) is an infinite-dimensional real normed space.
  - `ex1ScaledBasis` is a genuine countable Hamel basis of `ex1C00Subspace`, for which `ex1ScaledB_isCompact` proves `IsCompact (ex1NormedGenB (fun n ↦ ex1ScaledBasis n))` and `continuousWithinAt_ex1ScaledHyperspace_Ici` proves right continuity at $r = 1$.
  - `ex1UnitConvBasis` is a genuine unit-norm countable Hamel basis of `ex1C00Subspace` (`ex1UnitConvBasis_norm`), for which `not_isClosed_ex1UnitConvB` proves `¬ IsClosed (ex1NormedGenB (fun n ↦ ex1UnitConvBasis n))`.
- **Repaired formulation**: Adding the hypotheses `∀ n, ‖e n‖ = 1` and `∃ c > 0, ∀ m n, m ≠ n → c ≤ ‖e m - e n‖` yields `ex1NormedGenB_isClosed`, `ex1NormedGenB_isBounded`, `ex1NormedGenB_not_isCompact`, `not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici`, and `not_continuousWithinAt_ex1NormedGenHyperspace_Ici` in `MetricContinuity.lean`, realized both by the standard orthonormal Schauder basis in $\ell^2(\mathbb{N}, \mathbb{R})$ (`ex1Normed_properties`, `not_continuousWithinAt_ex1NormedHyperspace_Ici`) and by the orthonormal Hamel basis in $c_{00}$ (`ex1C00_properties`, `not_continuousWithinAt_ex1C00Hyperspace_Ici`).

---

### 2. Zero Lipschitz constant when $d = 0$ in the proof of Theorem `\label{Lipschitz}`

- **Source location**: `sn-article.tex`, proof of Theorem `\label{Lipschitz}`, lines 410 and 414 (`arXiv:2512.06327`, `2025-12-06`).
- **Discrepancy**: Theorem `\label{Lipschitz}` concludes that for any $q, t \in (Q, T)$, there exists $M > 0$ such that $F_r(A, B)$ is $M$-Lipschitz in $r$ on $[q, t]$. Its proof puts $d := d_H(F_{q'}, F_t)$ and $M = d / (q - q')$ (line 410) and writes the strict bound $|x\, F_r| < \frac{d}{q - q'}(r' - r) = M(r' - r)$ (line 414). Whenever $d = 0$ (for example when $A = B$), this yields $M = 0 \not> 0$ and the strict inequality in line 414 evaluates to $0 < 0$.
- **Lean counterexample** (`Papers/arxiv_2512_06327/NormedContinuity.lean`):
  - `lipschitz_paper_const_zero_counterexample` exhibits the nonempty convex sets $A = B = \{0\} \subset \mathbb{R}$ (`Metric.setDist A B = 0`) with $Q = 0 < q' = 1 < q = 2 < r' = 3 \le t = 3 < T = 4$, proving $F_\rho = \{0\}$ for all $\rho > 0$, $d = 0$, $M = d / (2 - 1) = 0$, `¬ (0 < M)`, and `¬ (Metric.infDist 0 (thickeningInter A B 2) < M * (3 - 2))`.
- **Repaired proof**: `lipschitz_thickeningInter_Icc_of_lt` and `lipschitz_thickeningInter_Icc_of_Ioo` (`NormedContinuity.lean`) set $M = d / (q - q') + 1$, guaranteeing $0 < M$ unconditionally and restoring the Lipschitz bound.

---

### 3. Unscaled norm-equivalence step in the proof of Theorem `\label{thm_lem_2}`

- **Source location**: `sn-article.tex`, proof of Theorem `\label{thm_lem_2}`, lines 538 and 572 (`arXiv:2512.06327`, `2025-12-06`).
- **Discrepancy**: While the statement of Theorem `\label{thm_lem_2}` holds as written, its proof introduces an auxiliary inner product with orthonormal basis $(e_1, e_2)$ on the $2$-dimensional real normed space $X$, requires $x_i^1 - x_{i-1}^1 > r - s + \varepsilon =: \delta$ (line 538), and deduces $p_i^1 > 0$ from $|x_i\, p_i| < \delta$ measured in the ambient normed-space metric (line 572). Without scaling $\delta$ by the operator norm relating the first coordinate functional to the ambient norm of $X$, $|x_i\, p_i| < \delta$ does not force $p_i^1 > 0$.
- **Lean counterexample** (`Papers/arxiv_2512_06327/LowDimFiniteDist.lean`):
  - `norm_equiv_coord_step_counterexample` exhibits `ℝ × ℝ` with its standard product norm $\|(u_1, u_2)\| = \max(|u_1|, |u_2|)$ and the positive-definite inner product $b(u, v) = 4 u_1 v_1 + u_2 v_2$ with $b$-orthonormal basis $e_1 = (1/2, 0)$, $e_2 = (0, 1)$, proving $b(x_1 - 0, e_1) = 3/2 > 1 = \delta$ and `dist x₁ p₁ < δ`, yet $b(p_1, e_1) = -1/4 < 0$.
- **Repaired proof**: `hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two_zero` (`LowDimFiniteDist.lean`) lets $C = \|\Phi\|$ be the operator norm of the linear homeomorphism $\Phi : X \xrightarrow{\sim} \mathbb{R} \times \mathbb{R}$ and enforces $c_1(\varphi(i+1)) > c_1(\varphi(i)) + C \delta$.

---

### 4. Chord-angle convergence along Property `\label{corner}` in the proof of Theorem `\label{thm_lem_2}`

- **Source location**: `sn-article.tex`, Property `\label{corner}` and proof of Theorem `\label{thm_lem_2}`, lines 532–539 and 580 (`arXiv:2512.06327`, `2025-12-06`).
- **Discrepancy**: Property `\label{corner}` extracts a subsequence with $x_0 = a$, oriented ray angles $\alpha_i \in (0, \pi/2)$ strictly decreasing to $0$, first coordinates $x_i^1$ and norms $\|x_i\|$ and $\sqrt{(x_i^1)^2 + (x_i^2)^2}$ strictly increasing to $\infty$, and $x_i^1 - x_{i-1}^1 > \delta$. Line 580 asserts that Property `\label{corner}` implies the angle between each chord $[x_i, x_{i+1}]$ and $l_a$ tends to $0$ (and hence $|p_i\, t_i|$ stays bounded). Those conditions alone permit pairs $(x_{2k+1}, x_{2k+2})$ with bounded horizontal gap and steep downward vertical drops, so the chord angles need not converge to $0$.
- **Lean counterexample** (`Papers/arxiv_2512_06327/LowDimFiniteDist.lean`):
  - `property_corner_chord_slope_counterexample` constructs `cornerSeq` in `EuclideanSpace ℝ (Fin 2)` satisfying $x_0 = 0$, $x_i^1, x_i^2 > 0$ for all $i \ge 1$, $x_{i+1}^1 - x_i^1 > 1$ for all $i$, $x_i^1 \to \infty$, $\arctan(x_i^2 / x_i^1) \in (0, \pi/2)$ strictly decreasing to $0$, and $\|x_i\|$ strictly increasing to $\infty$, while for every $k \in \mathbb{N}$ the chord slope from `cornerSeq (2 * k + 1)` to `cornerSeq (2 * k + 2)` is at most $-1/4$, so the chord angles do not tend to $0$.
- **Repaired proof**: `hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two_zero` (`LowDimFiniteDist.lean`) enforces $u_1(i+1) \ge 2 u_1(i)$ and $0 < u_2(i) < u_1(i+1)$ in addition to $u_1(i+1) > u_1(i) + C\delta$, yielding the uniform Lipschitz chord-slope estimate $|u_2(i+1) - u_2(i)| \le 2 (u_1(i+1) - u_1(i))$ and bounding $|p_i\, t_i|$ explicitly by `M_inv * (3 * C * δ)`.

---

### 5. Rotated double-cone intersection with the half-space $z' \ge y'$ in Example `\label{ex:infinity_distance}`

- **Source location**: `sn-article.tex`, Example `\label{ex:infinity_distance}`, line 467 (`arXiv:2512.06327`, `2025-12-06`).
- **Discrepancy**: To prove convexity of $B = \{(x,y,z) : y \ge x^2/z,\, z > 0\} \cup \{(0,y,0) : y \ge 0\}$, the source rotates $(e_2, e_3)$ by $-\pi/4$ (sending $x^2 - yz \le 0$ to $x^2 + (y')^2/2 - (z')^2/2 \le 0$ and $z \ge 0$ to $z' \ge y'$) and asserts that intersecting the double cone $x^2 + (y')^2/2 - (z')^2/2 \le 0$ with the single half-space $z' \ge y'$ yields the upper cone $z' \ge 0$. In fact, that intersection also contains the negative ray $\{(0, t, t) : t < 0\}$ in the lower cone (which maps back to $\{(0, y, 0) : y < 0\} \not\subset B$), and is not convex: both $(0, -1, -1)$ and $(0, 0, 1)$ lie in the intersection while their midpoint $(0, -1/2, 0)$ violates $x^2 + (y')^2/2 - (z')^2/2 \le 0$. Isolating the upper cone requires the additional condition $y \ge 0$ (equivalently $z' \ge 0$).
- **Lean counterexample** (`Papers/arxiv_2512_06327/InfiniteDistExample.lean`):
  - `infDistCone_rotated_halfspace_counterexample` proves that $q_1 = (0, -1, -1)$ lies in $S = \{q : q_0^2 + q_1^2/2 - q_2^2/2 \le 0 \wedge q_1 \le q_2\}$ with $q_{1,2} = -1 < 0$, its inverse-rotated image $(0, -\sqrt{2}, 0)$ lies outside `infDistCone`, and `¬ Convex ℝ S`.
- **Repaired proof**: `mem_infDistCone_iff_rotated` (`InfiniteDistExample.lean`) uses the exact condition $0 \le z' = (y + z)/\sqrt{2}$, and `convex_infDistCone` proves convexity of $B$ directly from the polynomial characterization `0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (p 0) ^ 2 ≤ p 1 * p 2` (`infDistCone_eq`).
