# Separating Balls with Partly Random Hyperplanes (`arXiv:2505.10470`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olov Schavemaker, *"Separating balls with partly random hyperplanes with a view to partly random neural networks"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Olov Schavemaker, *"Separating balls with partly random hyperplanes with a view to partly random neural networks"* (`arXiv:2505.10470`, submitted `2025-05-15`; source file `sampta2025arxiv.tex`), together with compiling Lean counterexamples on canonical Euclidean and projective spaces and the amended theorems proved in `Papers.arxiv_2505_10470`.

---

### 1. Theorem 3 (`thm:random_biases`): Existential Weight vs. Fixed Orientation

- **Source location**: Section 3, Theorem 3 (`thm:random_biases`, `sampta2025arxiv.tex`, lines 176–198), and its subsequent invocation in Section 6 (line 381).
- **Source statement**:
  $$\mathbb{P}_{\b}\{\exists w \in \mathbb{S}^{n-1} : \mathsf{H}[w; \b]\text{ separates}\} = \mathbb{P}_{\b}\{\mathsf{H}[\omega\mathbb{R}, \omega\b]\text{ separates}\} = \frac{\delta}{2k},$$
  where $\omega \in \mathbb{S}^{n-1}$ is parallel to $c - x$.
- **Note**: The second equality $\mathbb{P}_{\b}\{\mathsf{H}[\omega\mathbb{R}, \omega\b]\text{ separates}\} = \frac{\delta}{2k}$ and the inequality $\frac{\delta}{2k} \le \mathbb{P}_{\b}\{\exists w \in \mathbb{S}^{n-1} : \mathsf{H}[w; \b]\text{ separates}\}$ hold, whereas the first equality fails whenever the two balls are not symmetrically positioned about the origin along $x - c$. Two geometric effects increase the existential separation probability:
  1. The parameterization $\mathsf{H}[w; b]$ is double-covered via $\mathsf{H}[-w; -b] = \mathsf{H}[w; b]$ (`hyperplane_neg_neg`). While $\mathsf{H}[\omega\mathbb{R}, \omega b]$ fixes the representative unit normal $\omega$ so that $b$ ranges over the interval $[t, y]$ of length $\delta$, existential quantification over $w \in \mathbb{S}^{n-1}$ includes $-\omega$, contributing the reflected interval $[-y, -t]$ alongside oblique directions.
  2. For oblique unit directions $w \in \mathbb{S}^{n-1}$ with $\langle w, x - c \rangle \ge p + r$, the separating bias interval $[\langle w, c \rangle + r, \langle w, x \rangle - p]$ shifts continuously with $w$. Unless $c = -(r + \frac{\delta}{2})\omega$ and $x = (p + \frac{\delta}{2})\omega$, the union over all $w \in \mathbb{S}^{n-1}$ of separating bias intervals has Lebesgue measure strictly greater than $\delta$.

  The same equality $\frac{\delta}{2k} = \mathbb{P}\{\exists w : \mathsf{H}[w, \b]\text{ separates}\}$ is cited in Section 6 (line 381), where only the upper bound $\le$ holds in general.
- **Lean counterexample**: In [RandomBiases.lean](Papers/arxiv_2505_10470/RandomBiases.lean), take $n = 2$, $c = (1, 0)$, $x = (4, 0)$, $r = p = \delta = 1$, and $k = 4$ (`ceCenter₁`, `ceCenter₂`, `ceRadius₁`, `ceRadius₂`, `ceDelta`, `ceK`).
  - `ce_standing_assumptions` verifies all standing assumptions of Section 2 (`2 ≤ 2`, $0 < r, p, \delta$, $\|c - x\| = 3 = p + r + \delta$, $\max\{\|c\|, \|x\|\} = 4 \le k$).
  - `ce_exists_separates_iff` shows that $\{b \in \mathbb{R} : \exists w \in \mathbb{S}^1,\, \mathsf{H}[w; b]\text{ separates}\} = [-3, -\frac{5}{3}] \cup [\frac{5}{3}, 3]$, so `ce_prob_exists_separates` gives probability $\frac{1}{3}$.
  - `ce_prob_projHyperplane_separates` shows that $\mathsf{H}[\omega\mathbb{R}, \omega b]$ separates iff $b \in [2, 3]$, giving probability $\frac{1}{8}$.
  - `ce_prob_exists_separates_ne` and `ce_prob_projHyperplane_separates_lt` establish $\frac{1}{3} \ne \frac{1}{8}$ and $\frac{1}{8} < \frac{1}{3}$.
- **Amended theorems in Lean**: In [RandomBiases.lean](Papers/arxiv_2505_10470/RandomBiases.lean):
  - `prob_hyperplane_separates_eq`, `prob_projHyperplane_separates_eq`, `prob_hasLaw_projHyperplane_separates_eq`, and `prob_isUniform_projHyperplane_separates_eq` prove the second equality $\mathbb{P}_{\b}\{\mathsf{H}[\omega\mathbb{R}, \omega\b]\text{ separates}\} = \frac{\delta}{2k}$.
  - `div_le_prob_exists_separates` proves the universal lower bound $\frac{\delta}{2k} \le \mathbb{P}_{\b}\{\exists w \in \mathbb{S}^{n-1} : \mathsf{H}[w; \b]\text{ separates}\}$.
  - `exists_unit_separates_iff` and `prob_exists_separates_eq` establish the exact closed-form bias interval and probability in every dimension $n \ge 2$ via `coneSupport`, `minSeparatingBias`, and `maxSeparatingBias`.
  - `prob_exists_separates_eq_div_iff` proves that $\mathbb{P}_{\b}\{\exists w \in \mathbb{S}^{n-1} : \mathsf{H}[w; \b]\text{ separates}\} = \frac{\delta}{2k}$ holds if and only if $c = -(r + \frac{\delta}{2})\omega$ and $x = (p + \frac{\delta}{2})\omega$ with $\omega = \|x - c\|^{-1}(x - c)$.

---

### 2. Section 4: Boundary of the Dual Projective Double Cone

- **Source location**: Section 4, proof of Theorem 4 (`thm:random_weights`, `sampta2025arxiv.tex`, lines 242–257).
- **Source statement**: For $\alpha \in (0, \frac{\pi}{2})$ and $a \in \mathbb{P}^{n-1}$,
  $$\{\omega \in \mathbb{P}^{n-1} : \measuredangle(\ell, \omega) < \tfrac{\pi}{2}\text{ for all }\ell \in \mathsf{C}[a, \alpha]\} = \mathsf{C}[a, \tfrac{\pi}{2} - \alpha],$$
  where $\mathsf{C}[a, \theta] = \{\ell \in \mathbb{P}^{n-1} : \measuredangle(\ell, a) \le \theta\}$ is the closed projective double cone.
- **Note**: In the triangle-inequality estimate (line 249), $\measuredangle(\ell, a) \le \alpha$ and $\measuredangle(a, \omega) \le \frac{\pi}{2} - \alpha$ yield only $\measuredangle(\ell, \omega) \le \frac{\pi}{2}$. If $\omega$ lies on the boundary $\measuredangle(\omega, a) = \frac{\pi}{2} - \alpha$, then rotating $a$ past itself in the plane spanned by $a$ and $\omega$ produces a line $\ell \in \mathsf{C}[a, \alpha]$ at angle $\measuredangle(\ell, \omega) = \frac{\pi}{2}$. Consequently, the strict-angle dual set on the left-hand side is the open double cone $\{\omega \in \mathbb{P}^{n-1} : \measuredangle(\omega, a) < \frac{\pi}{2} - \alpha\}$ rather than the closed double cone $\mathsf{C}[a, \frac{\pi}{2} - \alpha]$.

  Because the boundary $\{w \in \mathbb{S}^{n-1} : \measuredangle(w\mathbb{R}, a) = \frac{\pi}{2} - \alpha\}$ has zero probability under the uniform measure on $\mathbb{S}^{n-1}$ for $n \ge 2$, the probability identity in Theorem 4 (`prob_forall_mem_doubleCone_projAngle_lt_uniformSphere`) remains valid.
- **Lean counterexample**: In [Setting.lean](Papers/arxiv_2505_10470/Setting.lean), `not_forall_mem_doubleCone_projAngle_lt_boundary` constructs an explicit boundary pair in $\mathbb{P}^1(\mathbb{R}^2)$ with $a = [(1, 0)]$, $\alpha = \frac{\pi}{2} - \arccos(\frac{3}{5}) \in (0, \frac{\pi}{2})$, and $\omega = [(\frac{3}{5}, \frac{4}{5})]$, proving that $\omega \in \mathsf{C}[a, \frac{\pi}{2} - \alpha]$ while $\neg(\forall \ell \in \mathsf{C}[a, \alpha],\, \measuredangle(\ell, \omega) < \frac{\pi}{2})$.
- **Amended theorems in Lean**:
  - `forall_mem_doubleCone_projAngle_lt_iff` in [Setting.lean](Papers/arxiv_2505_10470/Setting.lean) proves the exact equivalence $(\forall \ell \in \mathsf{C}[a, \alpha],\, \measuredangle(\ell, \omega) < \frac{\pi}{2}) \leftrightarrow \measuredangle(\omega, a) < \frac{\pi}{2} - \alpha$.
  - `forall_mem_doubleCone_projAngle_le` in [Setting.lean](Papers/arxiv_2505_10470/Setting.lean) proves the non-strict inequality $\measuredangle(\ell, \omega) \le \frac{\pi}{2}$ on the closed double cone $\mathsf{C}[a, \frac{\pi}{2} - \alpha]$.
  - `prob_projAngle_lt_uniformSphere`, `prob_mem_doubleCone_uniformSphere`, and `prob_forall_mem_doubleCone_projAngle_lt_uniformSphere` in [RandomWeights.lean](Papers/arxiv_2505_10470/RandomWeights.lean) establish that both the open and closed dual double cones have probability $I(\cos^2 \alpha; \frac{n-1}{2}, \frac{1}{2})$.

---

### 3. Section 6: Bias Sign in the RVFL Hyperplane Tessellation Correspondence

- **Source location**: Section 6, equation (4) (`eq:rvfl`) and following paragraph (`sampta2025arxiv.tex`, lines 388–393).
- **Source statement**: For an RVFL feature map $\varrho(x) = \{\rho((w_j \mid x) + b_j)\}_{j=1}^m$, the text states that *"in which cell of the hyperplane tessellation induced by the $\mathsf{H}[w_j; b_j]$'s $x$ lies determines in which octant $\varrho$ lies whenever $\rho$ is positive for positive inputs and nonpositive for nonpositive inputs."*
- **Note**: In Section 2 (line 128), $\mathsf{H}[w; b]$ is defined as the zero locus of $u \mapsto (w \mid u) - b$. Under this convention, the vanishing locus of the pre-activation $x \mapsto (w_j \mid x) + b_j$ is $\mathsf{H}[w_j; -b_j]$ rather than $\mathsf{H}[w_j; b_j]$. When $b_j \ne 0$, two inputs can lie on the same side of $\mathsf{H}[w_j; b_j]$ while lying on opposite sides of $\mathsf{H}[w_j; -b_j]$ and therefore mapping to different orthants under $\varrho$.
- **Lean counterexample**: In [FullyRandomAndDiscussion.lean](Papers/arxiv_2505_10470/FullyRandomAndDiscussion.lean), `rvflFeature_relu_pos_bias_tessellation_counterexample` takes $m = 1$, $n = 2$, $w_0 = (1, 0)$, $b_0 = 1$, $x = (-2, 0)$, and $y = (0, 0)$: both $x$ and $y$ lie in the same strict half-space of $\mathsf{H}[w_0; b_0] = \{u : u_1 = 1\}$ (`sameTessellationCell w b x y`), yet $\mathrm{ReLU}(\langle w_0, x \rangle + b_0) = 0 \le 0$ while $\mathrm{ReLU}(\langle w_0, y \rangle + b_0) = 1 > 0$.
- **Amended theorems in Lean**: In [FullyRandomAndDiscussion.lean](Papers/arxiv_2505_10470/FullyRandomAndDiscussion.lean), `rvflFeature_same_orthant`, `rvflFeature_same_strict_orthant`, `rvflFeature_relu_same_orthant`, and `rvflFeature_hardtanh_same_orthant` formalize the hyperplane tessellation `sameTessellationCell` and prove orthant invariance for `sameTessellationCell w (-b)`.

## Source & Attribution

- **Title**: *Separating balls with partly random hyperplanes with a view to partly random neural networks*
- **Author(s)**: Olov Schavemaker (Utrecht University, the Netherlands)
- **Copyright**: Copyright © 2025 Olov Schavemaker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10470 (`arXiv:2505.10470v1`, submitted `2025-05-15`; source file `sampta2025arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0 (see `formalization.yaml` and the repository `LICENSE` file).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, and theorems across Sections 1–6 of the main paper (`sampta2025arxiv.tex`), together with amended statements and compiling counterexamples for three statement discrepancies documented in `## Formalization Notes`. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or extra axioms. The Appendix describes single-realization numerical Adam SGD training experiments on 2-dimensional circular point octads; those heuristic empirical plots are omitted.

## Mathematical Overview

Given two disjoint open Euclidean balls $B[c, r], B[x, p] \subset \mathbb{R}^n$ ($n \ge 2$) at center distance $\|c - x\| = p + r + \delta$ ($\delta > 0$) and a bias bound $k \ge \max\{\|c\|, \|x\|\}$, the paper studies the probability that a random hyperplane $H[w; b] = \{u \in \mathbb{R}^n : \langle w, u \rangle = b\}$ strictly separates $B[c, r]$ and $B[x, p]$ under three sampling regimes:

1. **Random biases ($w$ deterministic unit vector, $b \sim \mathrm{Unif}([-k, k])$)**:
   - When $w = \omega$ is parallel to $c - x$, the separation probability for $H[\omega\mathbb{R}, \omega b]$ equals $\frac{\delta}{2k}$ (`prob_projHyperplane_separates_eq`).
   - For existential unit weights $\exists w \in \mathbb{S}^{n-1}$, only the lower bound $\frac{\delta}{2k} \le \mathbb{P}_b\{\exists w \in \mathbb{S}^{n-1} : H[w; b]\text{ separates}\}$ holds in general (`div_le_prob_exists_separates`). In `RandomBiases.lean`, we compute the exact envelope interval and closed-form probability (`exists_unit_separates_iff`, `prob_exists_separates_eq`) and prove that equality with $\frac{\delta}{2k}$ holds if and only if $B[c, r]$ and $B[x, p]$ are symmetrically positioned around the origin along $x - c$ (`prob_exists_separates_eq_div_iff`), alongside an explicit 2-dimensional counterexample (`ce_prob_exists_separates_ne`).

2. **Random weights ($w \sim \mathrm{Unif}(\mathbb{S}^{n-1})$, $b$ chosen optimally)**:
   - Separation for some bias $b \in [-k, k]$ (or $b \in \mathbb{R}$) is equivalent to separation by the projective hyperplane passing through the tangent double-cone vertex $v = \frac{p}{p+r} c + \frac{r}{p+r} x$, which holds if and only if $\langle w, \omega \rangle$ exceeds $\frac{p+r}{p+r+\delta}$ in absolute value (`exists_separates_iff_separates_coneVertex`, `separates_inner_coneVertex_iff`).
   - The resulting separation probability equals the regularized incomplete beta value
     $$I\!\left(Q;\, \frac{n-1}{2},\, \frac{1}{2}\right), \qquad Q = 1 - \left(\frac{p+r}{p+r+\delta}\right)^2$$
     (`prob_exists_bias_separates_eq`, `prob_projHyperplane_coneVertex_separates_eq`, `prob_random_weights_chain`).

3. **Fully random hyperplanes ($w \sim \mathrm{Unif}(\mathbb{S}^{n-1})$ and $b \sim \mathrm{Unif}([-k, k])$ independent)**:
   - Conditional on $w \in \mathbb{S}^{n-1}$, the separation probability under $b$ is $\frac{\|c - x\|}{2k} \max\!\left(|\langle w, \omega \rangle| - \frac{p+r}{p+r+\delta},\, 0\right)$ (`prob_bias_separates_given_weight_eq`).
   - Integrating over $w \sim \mathrm{Unif}(\mathbb{S}^{n-1})$ yields the joint separation probability
     $$\mathbb{P}_{w,b}\{H[w; b]\text{ separates}\} = \frac{\|c - x\|}{2k} \left( \frac{Q^{(n-1)/2}}{\frac{n-1}{2} B\!\left(\frac{n-1}{2}, \frac{1}{2}\right)} - \frac{p+r}{p+r+\delta} I\!\left(Q;\, \frac{n-1}{2},\, \frac{1}{2}\right) \right)$$
     (`prob_fully_random_separates_eq`), which lies in $[0, 1]$ (`fullyRandomFormula_mem_Icc`) via the two-sided beta integral estimate (`regularizedIncompleteBeta_cos_sq_mul_sin_le`).

4. **Asymptotic and architectural comparison**:
   - The fully random separation probability is bounded above by both the random-weight separation probability (`prob_fully_random_le_random_weights`) and the parallel-weight random-bias probability $\frac{\delta}{2k}$ (`prob_fully_random_le_random_biases_chain`).
   - Via Gautschi's inequality, the fully random probability satisfies the uniform upper bound $\sqrt{\frac{2}{(n-1)\pi}}$ for every $n \ge 2$ (`prob_fully_random_separates_lt_gautschi`) and decays as $O(1/\sqrt{n})$ regardless of $c, x, r, p, \delta, k$ (`prob_fully_random_separates_isBigO`), whereas the random-weight probability converges to $1$ as $\frac{p+r}{p+r+\delta} \to 0^+$ (`tendsto_random_weights_prob_one`) and positive constant random-bias probabilities $\frac{\delta}{2k}$ do not decay (`not_isBigO_div_two_mul_one_div_sqrt`).
   - For Random Vector Functional Link (RVFL) neural networks $x \mapsto \langle a, \varrho(x) \rangle$ with $\varrho(x)_j = \rho(\langle w_j, x \rangle + b_j)$, points lying in the same cell of the hyperplane tessellation $\{H[w_j; -b_j]\}_{j=1}^m$ map into the same orthant whenever $\rho$ preserves positive and nonpositive signs, including ReLU and hardtanh (`rvflFeature_same_orthant`, `rvflFeature_relu_same_orthant`, `rvflFeature_hardtanh_same_orthant`).

## Module Structure

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level export | [../arxiv-2505.10470.lean](Papers/arxiv_2505_10470/) | Re-exports all modules in `Papers.arxiv_2505_10470` |
| §§2–5 (Geometry, projective space, measures) | [Setting.lean](Papers/arxiv_2505_10470/Setting.lean) | `hyperplane`, `Separates`, `tangent_separates_unique`, `projHyperplane`, `ProjSeparates`, `projAngle`, `doubleCone`, `coneVertex`, `coneParamQ`, `weightMeasure`, `biasMeasure`, `jointMeasure` |
| §3 (Random biases & sharp envelope) | [RandomBiases.lean](Papers/arxiv_2505_10470/RandomBiases.lean) | `prob_hyperplane_separates_eq`, `prob_projHyperplane_separates_eq`, `div_le_prob_exists_separates`, `ce_prob_exists_separates_ne`, `coneSupport`, `exists_unit_separates_iff`, `prob_exists_separates_eq`, `prob_exists_separates_eq_div_iff` |
| §4 (Random weights) | [RandomWeights.lean](Papers/arxiv_2505_10470/RandomWeights.lean) | `prob_abs_inner_ge_uniformSphere`, `prob_mem_doubleCone_uniformSphere`, `prob_forall_mem_doubleCone_projAngle_lt_uniformSphere`, `prob_exists_bias_separates_eq`, `prob_projHyperplane_coneVertex_separates_eq`, `prob_random_weights_chain` |
| §§5–6 (Fully random, asymptotics, RVFL, 3D witness) | [FullyRandomAndDiscussion.lean](Papers/arxiv_2505_10470/FullyRandomAndDiscussion.lean) | `prob_bias_separates_given_weight_eq`, `prob_fully_random_separates_eq`, `regularizedIncompleteBeta_cos_sq_mul_sin_le`, `prob_fully_random_le_random_weights`, `gamma_ratio_isEquivalent`, `prob_fully_random_separates_le_gautschi`, `prob_fully_random_separates_isBigO`, `tendsto_random_weights_prob_one`, `rvflNetwork`, `rvflFeature_same_orthant`, `witness_standing_assumptions` |
| Formalization notes | `## Formalization Notes` | Statement discrepancies, amended theorems, and counterexamples |

## Building

```bash
lake build
```
