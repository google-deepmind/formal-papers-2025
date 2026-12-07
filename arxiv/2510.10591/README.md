# Reweighting Metric Measure Spaces and Onsager–Machlup (`arXiv:2510.10591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zachary Selk's preprint *Reweighting metric measure spaces and Onsager–Machlup* (`arXiv:2510.10591`, version `arXiv:2510.10591v1`, submitted 2025-10-12).

## Formalization Notes

- **Paper**: Zachary Selk, *Reweighting metric measure spaces and Onsager–Machlup*, `arXiv:2510.10591` (`arXiv:2510.10591v1`, submitted 2025-10-12), https://arxiv.org/abs/2510.10591

During the Lean 4 formalization of `main.tex` (`arXiv:2510.10591v1`), four minor statement and proof-step discrepancies were identified and resolved with explicit formal witnesses and sharp amended statements.

---

### 1. Nonconstancy of $U$ on $Z$ (rather than $X$) and Directional Sign in Theorem 1.3(c)

- **Source location**: `main.tex`, lines 55–63 (Theorem 1.3, part (c)) and lines 128–144 (proof of part (c)), in `arXiv:2510.10591v1`.
- **Observation**: Theorem 1.3(c) assumes that $U : X \to \mathbb{R}$ is nonconstant and concludes that the Onsager–Machlup functional of $M = (X, e^{-U} d_0, e^{-V} \mu_0)$ is not well defined on $Z \subseteq X$, and that for every $x \in Z$ there exists $y \in Z$ whose small-ball measure ratio tends to $0$ or $\infty$. At line 128, the proof selects $y$ with $U(x) > U(y)$ and then applies Theorem 1.2 at $x, y \in Z$ (line 131), implicitly requiring $U|_Z$ to be nonconstant on $Z$. When $Z \subsetneq X$, a locally uniformly continuous potential $U : X \to \mathbb{R}$ can be globally nonconstant on $X$ while vanishing on a neighborhood of $Z$, leaving all small conformal balls centered in $Z$ unchanged so that the Onsager–Machlup functional remains well defined on $Z$. In addition, in lines 140–143 of the proof display, when $U(x) > U(y)$ and $\omega(R)$ is small one has $(e^{U(y)-\omega(R)})^{-\alpha} - (e^{U(x)+\omega(R)})^{-\alpha} > 0$ rather than $< 0$, so $\mu(B(r, x)) / \mu(B(r, y)) \to \infty$ when $U(x) > U(y)$ and $\to 0$ when $U(x) < U(y)$ (preserving the $\{0, \infty\}$ disjunction in the statement).
- **Lean witness**: In `Papers/arxiv_2510_10591/Counterexamples.lean`, on the geodesic metric space $(\mathbb{R}, |\cdot|)$ with Borel measure `twoWellMeasure` ($d\mu_0(t) = e^{-1/\min(|t|, |t-4|)} \, dt$) and `twoWellSet` ($Z = \{0, 4\}$), `isOnsagerMachlupOn_twoWellMeasure` and `tendsto_twoWellMeasure_smallBall` verify that $0$ is an Onsager–Machlup functional on $Z$ and $\lim_{r \to 0^+} r^1 \log \mu_0(B_0(r, 0)) = -1$ ($C = 1$, $\alpha = 1$). For `bumpPotential` ($U(t) = \max(0, |t| - 6)$) and $V = 0$, `isLocallyUniformContinuous_bumpPotential`, `bumpPotential_nonconst`, and `isOnsagerMachlupWith_twoWell_bumpPotential` show that $U$ is locally uniformly continuous and nonconstant on $\mathbb{R}$, yet $0$ remains a well-defined Onsager–Machlup functional of $(\mathbb{R}, e^{-U} d_0, \mu_0)$ on $Z$.
- **Amended statements**: In `Papers/arxiv_2510_10591/MainTheorem.lean`, `conformal_ball_ratio_zero_or_atTop_of_expSmallBall` and `conformal_not_onsagerMachlup_of_expSmallBall` prove both conclusions under nonconstancy of $U$ on $Z$ ($\exists z_1 \in Z,\, \exists z_2 \in Z,\, U(z_1) \neq U(z_2)$), `tendsto_conformalBall_real_ratio_zero_of_expSmallBall` and `tendsto_conformalBall_real_ratio_atTop_of_expSmallBall` establish the directional $0$ and $\infty$ limits for $U(x) < U(y)$ and $U(y) < U(x)$, and `conformal_not_onsagerMachlup_of_expSmallBall_of_dense` recovers the global nonconstancy hypothesis on $U$ whenever $Z$ is dense in $X$.

---

### 2. Interior-of-Closure Condition ($Z \subseteq \mathrm{interior}(\overline{Z})$) in Conformal Rigidity (Corollary 3.2)

- **Source location**: `main.tex`, lines 156–158 (second corollary in Section 3, Corollary 3.2), in `arXiv:2510.10591v1`.
- **Observation**: Corollary 3.2 states that if $M_0 = (X, d_0, \mu_0)$ satisfies the hypotheses of Theorem 1.3(c) and $d = e^{-U} d_0$ has a locally uniformly continuous conformal potential $U$ for which $\mathrm{OM}(X, d, \mu_0)$ is well defined on $Z$, then $\mathrm{OM}(X, d, \mu_0) = \mathrm{OM}(X, d_0, \mu_0)$ (up to an additive constant on $Z$). Existence of $\mathrm{OM}(X, d, \mu_0)$ on $Z$ forces $U$ to be constant on $Z$, hence on $\overline{Z}$ by continuity; however, when $Z \not\subseteq \mathrm{interior}(\overline{Z})$, first-order variation of $U$ normal to $Z$ perturbs the conformal ball radius at order $r^2$, which interacts with the $e^{-C/r}$ small-ball factor ($\alpha = 1$) to shift $\log \mu_0(B(r, z))$ by a nonconstant $O(1)$ term across $Z$. Conversely, whenever $Z \subseteq \mathrm{interior}(\overline{Z})$ (for instance when $Z$ is open or dense in $X$), constancy of $U$ on $\overline{Z}$ implies $U$ is locally constant around every point of $Z$, yielding full conformal rigidity.
- **Lean witness**: In `Papers/arxiv_2510_10591/Counterexamples.lean`, on $(\mathbb{R}, |\cdot|, \text{twoWellMeasure})$ with $Z = \{0, 4\}$ (satisfying all hypotheses of Theorem 1.3(c) with $\mathrm{OM}_0 = 0$, $\alpha = 1$, $C = 1$, and $Z \not\subseteq \mathrm{interior}(\overline{Z}) = \emptyset$), `asymPotential` satisfies `isLocallyUniformContinuous_asymPotential` and vanishes on $Z$ ($U(0) = U(4) = 0$) while $e^{-U(t)} = 1 - |t - 4|/2$ near $4$ and $e^{-U(t)} = 1$ near $0$. Theorems `isOnsagerMachlupWith_twoWell_asymPotential`, `not_exists_add_const_asymOM_zero`, and `not_isOnsagerMachlupWith_twoWell_asymPotential_zero` prove that $\mathrm{OM}(X, d, \mu_0)$ is well defined on $Z$ (given by `asymOM`, with $\mathrm{OM}(0) = 1/4$ and $\mathrm{OM}(4) = 0$), yet does not agree with $\mathrm{OM}_0 = 0$ up to any additive constant on $Z$.
- **Amended statements**: In `Papers/arxiv_2510_10591/Corollaries.lean`, `eqOn_of_isOnsagerMachlupWith_conformal_of_expSmallBall` proves unconditionally that $U$ is constant on $Z$, `conformal_onsagerMachlup_eq_of_expSmallBall_of_subset_interior_closure` proves under the sharp topological condition $Z \subseteq \mathrm{interior}(\overline{Z})$ that $U$ is constant on $\overline{Z}$ and $\mathrm{OM}(X, d, \mu_0)$ agrees with $\mathrm{OM}_0$ on $Z$ up to an additive constant, `conformal_onsagerMachlup_eq_of_expSmallBall_of_dense` specializes this to `Dense Z` (where $U$ is globally constant on $X$, covering dense Cameron–Martin subspaces of full-support infinite-dimensional measures), and `conformal_onsagerMachlup_eq_of_expSmallBall_univ` specializes to $Z = X$.

---

### 3. Continuity of $f$ in the Euclidean Normed-Space Approximation Corollary (Section 3, First Corollary)

- **Source location**: `main.tex`, lines 150–155 (first corollary in Section 3, Corollary 3.1), in `arXiv:2510.10591v1`.
- **Observation**: Unlike the third corollary six lines later (`main.tex`, line 163, which explicitly states that $f$ is continuous), the first corollary in Section 3 writes $M_0 = (\mathbb{R}^n, d_0, e^{-f}\lambda)$ without specifying regularity of $f : \mathbb{R}^n \to \mathbb{R}$. Without continuity (or local integrability of $e^{-f}$), $e^{-f}\lambda$ can assign infinite mass to every Euclidean neighborhood of a point, preventing any topologically compatible or conformal metric on $\mathbb{R}^n$ from admitting an Onsager–Machlup functional on $\mathbb{R}^n$.
- **Lean witness**: In `Papers/arxiv_2510_10591/Counterexamples.lean`, for `singularPotential` ($f(x) = -|x_0|^{-1}$ for $x_0 \neq 0$ and $f(0) = 0$) on $\mathbb{R}^1$, `reweightMeasure_singularPotential_ball_zero_eq_top`, `not_onsagerMachlupWith_singularPotential`, and `not_onsagerMachlupWith_conformal_singularPotential` prove that $(e^{-f}\lambda)(B_0(\delta, 0)) = \infty$ for every $\delta > 0$, so no metric inducing the Euclidean topology (and in particular no conformal metric $e^{-U} d_0$ with locally uniformly continuous $U$) admits an Onsager–Machlup functional on $\mathbb{R}^1$.
- **Amended statements**: In `Papers/arxiv_2510_10591/Corollaries.lean`, `exists_conformal_onsagerMachlup_approx_euclidean`, `exists_metric_onsagerMachlup_approx_euclidean`, and `exists_conformal_onsagerMachlup_approx_euclidean_seminorm` prove the approximation result across all dimensions $n \in \mathbb{N}$ under `Continuous f` (matching line 163).

---

### 4. Sign of the Conformal Exponent in the Proof of Corollary 3.3

- **Source location**: `main.tex`, line 168 (proof of Corollary 3.3), in `arXiv:2510.10591v1`.
- **Observation**: The statement of Corollary 3.3 (lines 162–166) is true as stated; in its one-line proof on line 168, the conformal metric is written as $d_{\text{uniform}} = e^{f/d} d_0$ rather than $d_{\text{uniform}} = e^{-f/d} d_0$. Under the paper's convention $d = e^{-U} d_0$ (Eq. (5), line 74) and formula $\mathrm{OM} = \mathrm{OM}_0 - p U + V$ (line 54) with $\mathrm{OM}_0 = f$, $p = d$, and $V = 0$, setting $d_{\text{uniform}} = e^{-f/d} d_0$ ($U = f/d$) gives $\mathrm{OM} = f - d(f/d) = 0$, whereas $e^{+f/d} d_0$ ($U = -f/d$) gives $\mathrm{OM} = 2f$.
- **Lean witness and proof**: In `Papers/arxiv_2510_10591/Corollaries.lean`, `isOnsagerMachlupWith_flipped_uniformization_linearPotential` and `not_isOnsagerMachlupWith_flipped_uniformization_linearPotential_zero` verify on $\mathbb{R}^1$ with $f(x) = x_0$ that $e^{+f} d_0$ has Onsager–Machlup functional $x \mapsto 2 x_0$ and does not admit $0$ as an Onsager–Machlup functional, while `isOnsagerMachlupWith_uniformization_euclidean`, `exists_conformal_uniformization_euclidean`, and `exists_uniformization_metric_euclidean` prove Corollary 3.3 across all dimensions $d \in \mathbb{N}$ using $d_{\text{uniform}} = e^{-f/d} d_0$ for $d \ge 1$ (and $d_0$ for $d = 0$).

## Source & Attribution

- **Title**: *Reweighting metric measure spaces and Onsager-Machlup*
- **Author(s)**: Zachary Selk
- **Copyright**: Copyright © 2025 Zachary Selk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10591 (`arXiv:2510.10591`, `arXiv:2510.10591v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, corollary, and motivating example in `main.tex` (Sections 1–3) is formalized on genuine metric, geodesic, and measure-theoretic carriers:

- **Onsager–Machlup functionals and fixed-metric measure reweighting (Section 1, Definition 1.1 & Theorem 1.2)**: small-ball measure ratio characterization on metric measure spaces, automatic positivity and finiteness of small balls around points of $Z$, equivalence with $\mathbb{R}_{\ge 0,\infty}$ ball-ratio convergence, uniqueness on $Z$ up to an additive constant, canonical atomic and Euclidean Lebesgue examples (both for continuous potentials on $\mathbb{R}^n$ and almost everywhere via Lebesgue's differentiation theorem for locally integrable $e^{-f}$), and transformation $\mathrm{OM} = \mathrm{OM}_0 + V$ under $e^{-V} \mu_0$ for locally uniformly continuous $V$.
- **Conformal metrics on geodesic spaces (Section 1, Eq. (5))**: conformal path length $\int_0^1 e^{-U(\gamma(t))} |\dot{\gamma}(t)| \, dt$ over absolutely continuous curves (`AbsolutelyContinuousOnInterval`, `TauCeti.metricDerivative`), recovery of $d_0$ at $U = 0$, metric axioms and topological equivalence of $d = e^{-U} d_0$ via `MetricSpace.ofDistTopology`, bi-Lipschitz equivalence for bounded $U$, small-ball sandwich inclusions, and the one-dimensional integral identity $d(a, b) = \lvert \int_a^b e^{-U(t)} \, dt \rvert$.
- **Main joint metric-measure reweighting theorem (Section 1, Theorem 1.3 & Section 2 proof)**:
  - Part (a): $\mathrm{OM} = \mathrm{OM}_0 + V$ when $U$ is constant.
  - Part (b): $\mathrm{OM} = \mathrm{OM}_0 - p U + V$ under polynomial small-ball scaling $\lim_{r \to 0^+} \mu_0(B_0(Cr, q)) / \mu_0(B_0(r, q)) = C^p$.
  - Part (c): directional $\{0, \infty\}$ small-ball ratio divergence and non-existence of an Onsager–Machlup functional under stretched-exponential small-ball asymptotics $\lim_{r \to 0^+} r^\alpha \log \mu_0(B_0(r, q)) = -C$ ($C > 0$, $\alpha > 0$) whenever $U$ is nonconstant on $Z$ (and whenever $U$ is nonconstant on $X$ with $Z$ dense).
- **Euclidean uniformization, approximation, conformal rigidity, and concrete benchmarks (Section 3, Corollaries 3.1–3.3)**:
  - Normed-space density of conformal Onsager–Machlup functionals on $(\mathbb{R}^n, e^{-U} d_0, e^{-f}\lambda)$ for continuous $f$ across all dimensions $n \in \mathbb{N}$, instantiated on $\mathbb{R}^2$ with the Gaussian potential $\lVert x \rVert^2 / 2$ and the infinite-dimensional Banach space $\mathbb{R}^2 \to_b \mathbb{R}$.
  - Conformal rigidity of $\mathrm{OM}(X, e^{-U} d_0, \mu_0)$ under stretched-exponential small-ball scaling when $Z \subseteq \mathrm{interior}(\overline{Z})$ (and in particular when $Z$ is dense in $X$), instantiated on an infinite-dimensional geodesic Borel probability space (the Hilbert cube $[0, 1]^{\mathbb{N}}$ with product uniform probability measure and dense finitely-supported core).
  - Euclidean uniformization metric $d_{\text{uniform}} = e^{-f/d} d_0$ making $\mathrm{OM} = 0$ on all of $\mathbb{R}^d$ (Figure 1 in `main.tex` is an illustrative world-population cartogram analogy for Corollary 3.3).

Four minor statement and proof-step discrepancies in `arXiv:2510.10591v1` (nonconstancy of $U$ on $Z$ vs. $X$ in Theorem 1.3(c), $Z \subseteq \mathrm{interior}(\overline{Z})$ in Corollary 3.2, continuity of $f$ in Corollary 3.1, and the sign $e^{-f/d} d_0$ vs. $e^{f/d} d_0$ in the proof of Corollary 3.3) are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_10591/ConformalMetric.lean` | Local uniform continuity, absolutely continuous curves, conformal metric $d = e^{-U} d_0$ (Eq. (5)), topological and bi-Lipschitz equivalence, small-ball sandwich, 1D integral formula |
| `Papers/arxiv_2510_10591/MeasureReweighting.lean` | Onsager–Machlup functional (Eq. (1)), additive-constant uniqueness, measure reweighting $e^{-V} \mu_0$, fixed-metric transformation (Theorem 1.2), small-ball transfer lemmas, atomic and Euclidean examples |
| `Papers/arxiv_2510_10591/MainTheorem.lean` | Polynomial (Eq. (2)) and stretched-exponential (Eq. (3)) small-ball predicates and proof of Theorem 1.3(a)–(c) |
| `Papers/arxiv_2510_10591/Corollaries.lean` | Section 3 corollaries (normed-space density on $\mathbb{R}^n$, conformal rigidity under $Z \subseteq \mathrm{interior}(\overline{Z})$ and `Dense Z`, Euclidean uniformization Corollary 3.3), sign-sharpness witness, and 2D Gaussian / $\mathbb{R}^2 \to_b \mathbb{R}$ benchmarks |
| `Papers/arxiv_2510_10591/Counterexamples.lean` | Two-well stretched-exponential model on $\mathbb{R}$ and formal sharpness witnesses for `## Formalization Notes` |
| `Papers/arxiv_2510_10591/InfiniteDimBenchmark.lean` | Infinite-dimensional geodesic Borel probability benchmark on $[0, 1]^{\mathbb{N}}$ with dense core for stretched-exponential small-ball scaling and conformal rigidity |
| `## Formalization Notes` | Statement and proof-step notes with Lean witnesses and amended theorems |
