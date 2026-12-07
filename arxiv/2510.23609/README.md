# Formalization of `arXiv:2510.23609v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, bounds,
constructions, and theorems in Rami Luisto, *A short survey on almost orthogonal vectors in a few
specific large dimensions* (`arXiv:2510.23609v1`).

## Source & Attribution

- **Title**: *A short survey on almost orthogonal vectors in a few specific large dimensions*
- **Author(s)**: Rami Luisto
- **Copyright**: Copyright © 2025 Rami Luisto (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2510.23609> (`arXiv:2510.23609v1`; arXiv `math.MG`, 2025-09-25
  in staged source metadata)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_23609.lean` and
  `Papers/arxiv_2510_23609/*.lean`) and companion `README.md` (`## Formalization Notes`) are an
  AI-generated mathematical formalization adapted from the source preprint, including documented
  repairs where statements in `arXiv:2510.23609v1` contain discrepancies (see
  `## Formalization Notes` below). No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Scope

All declarations in this formalization reside in `namespace Papers.arxiv_2510_23609` and are
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s.

The source preprint is an interdisciplinary survey combining:

1. **Mathematical theory, constructions, and bounds** (Sections 1, 3, 4, 5.1.3, and 5.2): cosine
   similarity, $\varepsilon$-almost orthogonality and its spherical angle characterization,
   orthogonal decompositions of unit vectors, Gamma and incomplete Beta special functions, scaled
   and centered cube volumes and diameters, cube-vertex ambient orthant fractions $(1/2)^n$,
   closed-ball volumes $V_n(r)$ (including unique maximization of $V_n(1)$ at $n = 5$), inverse
   radius $R_n(V)$ with two-sided Stirling bounds, high-dimensional ball-boundary and
   sphere-equator concentration, spherical-cap and whole-sphere Hausdorff areas, volume-based
   antipodal packing upper bounds, random unit-vector cosine-similarity moments (both for a fixed
   direction and for two independent uniform random unit vectors), the Johnson–Lindenstrauss Lemma
   with constant $8$ over the full range $0 < \varepsilon < 1$, its application to exponential
   families of almost orthogonal vectors, the explicit $(n + 2)$-vector construction in even
   dimensions (including $770$ pairwise $0.04$-almost orthogonal unit vectors in
   $\mathbb{R}^{768}$), the antipodal Riesz $p$-energy functional with its pairwise cosine
   similarity bound, and the graph-clique characterization of subset pruning.
2. **Empirical LLM embedding measurements, survey context, and numerical simulations**: empirical
   statistics of transformer token embeddings (Section 2, Figures 1–2, Tables 1–5), passing survey
   remarks citing classical topology, algebra, physics, and sphere-packing literature without
   proof (Section 3.3 items 2–5 and Section 4.3), and gradient-descent simulation experiments
   (Sections 5.1.1–5.1.2 and 5.2–5.4, Figures 8–17, Table 7) are outside the scope of formal
   proof.

Every formalizable mathematical definition, identity, bound, construction, and theorem in Sections
1, 3, 4, 5.1.3, and 5.2 is formalized on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin n)`),
general real inner product spaces (`InnerProductSpace ℝ V`), Lebesgue and normalized Hausdorff
measures (`volume`, `μHE[n - 1]`), the uniform spherical probability measure
(`TauCeti.Probability.uniformSphereMeasure`), and simple graphs (`SimpleGraph`).

## Module Structure

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_23609.lean` | Umbrella | Re-exports all six modules of the formalization. |
| `Papers/arxiv_2510_23609/Basic.lean` | Sections 1, 3.1, 4.1 | `cosineSimilarity`, scalar-scaling laws and negative-scalar counterexample, orthogonal decompositions (`0.1 / 0.9` unnormalized and normalized `√(1 - ⟪v, w⟫^2)`), `IsAlmostOrthogonal`, spherical angle equivalence, `PairwiseAlmostOrthogonal`, orthogonal dimension bound (`≤ finrank`), Gamma `(Γ1)`–`(Γ4)` & Stirling bounds, `incompleteBeta`. |
| `Papers/arxiv_2510_23609/BallVolume.lean` | Sections 3.2, 3.3 | `scaledUnitCube`, `centeredScaledCube` (volume `a^n`, diameter `a√n`, face centers, vertex orthant ball fraction `(1/2)^n` and `n = 768` `< 10^{-200}` bound), `euclideanBallVolume`, unique maximum of `V_n(1)` at `n = 5`, `ballRadiusOfVolume` with two-sided inverses and Stirling bounds, `V_{768}(1) < 10^{-300}`, `R_{768}(1) ∈ (6.7, 6.8)`, `V_n(1) → 0`, boundary volume concentration. |
| `Papers/arxiv_2510_23609/SphericalCaps.lean` | Sections 3.2, 4.1 | Uniform-sphere closed/open cap probabilities, `(n - 1)`-dimensional Hausdorff spherical-cap area and whole unit-sphere area `2 π^(n/2) / Γ(n/2)`, half-angle height identities, antipodal open-cap disjointness, packing upper bound `|ι| ≤ (I_{(1 - ε) / 2}((n - 1) / 2, 1 / 2))⁻¹`, closed forms at `n = 2` and `n = 3`, and all-dimension (`n ≥ 2`) closed/open-cap counterexamples to `ϑ = ε / 2`. |
| `Papers/arxiv_2510_23609/RandomVectors.lean` | Sections 3.3, 4, 5.1.1 | Exact signed (`0`), mean-square (`1 / d`, RMS `1 / √d`), and absolute (`Γ(d / 2) / (√π Γ((d + 1) / 2)) < 1 / √d`) cosine-similarity moments both against a fixed unit vector and for two independent uniform random unit vectors (`μ.prod μ`), counterexamples to `1 / √d`, and high-dimensional equatorial concentration (`≤ 1 / (d δ^2) → 0`). |
| `Papers/arxiv_2510_23609/JohnsonLindenstrauss.lean` | Section 4.2 | Balanced chi-squared concentration and full-range (`0 < ε < 1`) proof of Lemma 4.1 with constant `8`, sharp orthonormal cosine-similarity distortion (`|cs(Lv, Lw)| ≤ 2ε / (1 - ε)`), counterexamples in `ℝ^n` and `ℝ^{768}` to `-2ε / (1 + ε)` in `\label{eq:t_eps_relationship}`, repaired exponential bound `N < exp((n / 8) * (t / (2 + t)) ^ 2) - 1`, asymptotic crossover `N = n + 1`, concrete `n = 768` bounds (`13` vectors at `t = 2 / 5` and `6` vectors at `t = 1 / 3`), and `ℝ^{768}` counterexample to `\label{eq:JL-dimension_bound}`. |
| `Papers/arxiv_2510_23609/RieszEnergy.lean` | Sections 4.2, 5.1.3, 5.2 | Explicit `(n + 2)`-vector construction in even dimensions and `770` pairwise `0.04`-almost orthogonal unit vectors in `ℝ^{768}`, `antipodalSequence`, `antipodalFamily`, `antipodalRieszEnergy`, equivalence to `∑_{i < j} 1 / d(w_i, w_j)^p`, linear-isometry invariance, positivity, pairwise lower bound, intrinsic cosine-similarity bound `|cs(v_i, v_j)| ≤ 1 - E^(-2/p) / 2`, and `almostOrthogonalityGraph` clique equivalence. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_23609'
```

## Formalization Notes

This section records mathematically substantive statement discrepancies identified while formalizing
the compiled source `main.tex` (`arXiv:2510.23609v1`), along with
the corresponding compiling counterexamples and repaired statements. Routine typographical slips in
formulas that do not affect the mathematical argument (such as `e^{-x}` for `e^{-t}` in Definition
3.2 at `main.tex:408`, `f^n` for `r^n` at `main.tex:480`, `=` for `\approx` in the unit-ball
Stirling display at `main.tex:499–500`, and `"unit cube"` for `"unit sphere"` at `main.tex:549`) are
handled directly in the module docstrings. Likewise, Section 1 (`main.tex:134`) remarks that if
unit vectors $\mathbf{v}$ and $\mathbf{w}$ have inner product $0.1$, then
$\mathbf{v} = 0.1\,\mathbf{w} + 0.9\,\mathbf{u}$ with $\mathbf{u} \perp \mathbf{w}$: literally as
written (without requiring $\|\mathbf{u}\| = 1$), this holds with unique unnormalized orthogonal
component $\|\mathbf{u}\| = \sqrt{99}/9$
(`Papers.arxiv_2510_23609.exists_orthogonal_decomp_point_one_point_nine`), whereas normalizing
$\|\mathbf{u}\| = 1$ gives coefficient $\sqrt{1 - 0.1^2} = \sqrt{0.99}$ rather than $0.9$
(`Papers.arxiv_2510_23609.unit_decomp_orthogonal_of_inner` and
`Papers.arxiv_2510_23609.not_exists_unit_orthogonal_decomp_point_one_point_nine`).

### 1. Scalar scaling of cosine similarity under negative scalars (`arXiv:2510.23609v1`, Section 3.1)

- **Source statement (`main.tex:386`, `arXiv:2510.23609v1`)**: Immediately following Definition
  3.1, Section 3.1 states that scaling either vector by a non-zero scalar has no effect on the
  vectors' cosine similarity.
- **Discrepancy**: Because $\|\lambda \mathbf{v}\| = |\lambda|\,\|\mathbf{v}\|$, scaling by a
  non-zero scalar $\lambda \ne 0$ multiplies $\mathrm{cs}(\mathbf{v}, \mathbf{w})$ by
  $\mathrm{sgn}(\lambda)$: positive scalars ($\lambda > 0$) preserve $\mathrm{cs}$, all non-zero
  scalars ($\lambda \ne 0$) preserve $|\mathrm{cs}|$ (and hence $\varepsilon$-almost orthogonality),
  while negative scalars ($\lambda < 0$) negate $\mathrm{cs}$ whenever
  $\langle \mathbf{v}, \mathbf{w}\rangle \ne 0$.
- **Lean counterexample**: `Papers.arxiv_2510_23609.exists_counterexample_cosineSimilarity_smul_neg`
  in `Papers/arxiv_2510_23609/Basic.lean` proves for every ambient dimension $n \ge 1$ that taking
  $c = -1 \ne 0$ and $\mathbf{v} = \mathbf{w} = e_0 \in \mathbb{R}^n \setminus \{0\}$ gives
  $\mathrm{cs}(c\mathbf{v}, \mathbf{w}) = -1 \ne 1 = \mathrm{cs}(\mathbf{v}, \mathbf{w})$.
- **Repaired formalization**: `Papers.arxiv_2510_23609.cosineSimilarity_smul_left_pos` and
  `Papers.arxiv_2510_23609.cosineSimilarity_smul_right_pos` prove signed invariance for $c > 0$,
  `Papers.arxiv_2510_23609.cosineSimilarity_smul_left_neg` and
  `Papers.arxiv_2510_23609.cosineSimilarity_smul_right_neg` prove sign negation for $c < 0$, and
  `Papers.arxiv_2510_23609.abs_cosineSimilarity_smul_left` and
  `Papers.arxiv_2510_23609.abs_cosineSimilarity_smul_right` prove absolute invariance for all
  $c \ne 0$.

### 2. Angular radius of disjoint spherical caps (`arXiv:2510.23609v1`, Section 3.2)

- **Source statement (`main.tex:533`, `arXiv:2510.23609v1`)**: Section 3.2 states that two unit
  vectors $\mathbf{v}$ and $\mathbf{w}$ are $\varepsilon$-almost orthonormal exactly when on the
  unit sphere the spherical caps with $\vartheta = \varepsilon / 2$ around them are disjoint.
- **Discrepancy**: Disjointness of caps of angular radius $\vartheta$ corresponds to angular
  separation $\theta \ge 2\vartheta$, i.e. $\langle \mathbf{v}, \mathbf{w}\rangle \le \cos(2\vartheta)$
  (or $<\cos(2\vartheta)$ for closed caps), whereas $|\langle \mathbf{v}, \mathbf{w}\rangle| \le \varepsilon$
  requires angular separation in $[\arccos\varepsilon, \pi - \arccos\varepsilon]$, corresponding to
  antipodal caps of half-angle $\vartheta = \frac{1}{2}\arccos\varepsilon$ (which Section 4.1
  subsequently uses).
- **Lean counterexample**:
  `Papers.arxiv_2510_23609.exists_counterexample_half_eps_cap_characterization_of_le` (and its
  $n = 2$ specialization `Papers.arxiv_2510_23609.exists_counterexample_half_eps_cap_characterization`)
  in `Papers/arxiv_2510_23609/SphericalCaps.lean` constructs for every dimension $n \ge 2$ unit
  vectors $v = e_0$ and $w = \frac{3}{4} e_0 + \frac{\sqrt{7}}{4} e_1$ in $\mathbb{R}^n$ that are
  not $(1/2)$-almost orthogonal ($\langle v, w\rangle = 3/4 > 1/2$), yet whose closed (and hence
  open) spherical caps of angular radius $\vartheta = \varepsilon/2 = 1/4$ are disjoint since
  $\cos(1/2) > 7/8 > 3/4$.
- **Repaired formalization**:
  `Papers.arxiv_2510_23609.disjoint_openSphericalCap_antipodal_of_pairwiseAlmostOrthogonal` and
  `Papers.arxiv_2510_23609.card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal` in
  `Papers/arxiv_2510_23609/SphericalCaps.lean` establish the antipodal disjointness and area-based
  packing bound using the half-angle $\frac{1}{2}\arccos\varepsilon$.

### 3. Expected cosine similarity of random unit vectors (`arXiv:2510.23609v1`, Section 4)

- **Source statement (`main.tex:598`, `arXiv:2510.23609v1`; cf. Section 5.1.1, `main.tex:804`)**:
  Section 4 states that the expected value of the cosine similarity of two random $n$-dimensional
  unit vectors is $1/\sqrt{n}$.
- **Discrepancy**: By antipodal symmetry of the uniform probability measure on $\mathbb{S}^{n-1}$
  ($n \ge 2$), the expected signed cosine similarity of two independent uniform random unit vectors
  is $0 \ne 1/\sqrt{n}$, whereas $1/\sqrt{n}$ is the root-mean-square value
  $\sqrt{\mathbb{E}[\mathrm{cs}(X, Y)^2]}$, and the expected absolute cosine similarity is
  $\mathbb{E}[|\mathrm{cs}(X, Y)|] = \frac{\Gamma(n/2)}{\sqrt{\pi}\,\Gamma((n+1)/2)} < \frac{1}{\sqrt{n}}$.
- **Lean counterexample**:
  `Papers.arxiv_2510_23609.integral_cosineSimilarity_prod_uniformSphereMeasure_ne_inv_sqrt_dim`
  and `Papers.arxiv_2510_23609.integral_abs_cosineSimilarity_prod_uniformSphereMeasure_lt_inv_sqrt_dim`
  (together with their fixed-direction counterparts
  `Papers.arxiv_2510_23609.integral_inner_uniformSphereMeasure_ne_inv_sqrt_dim` and
  `Papers.arxiv_2510_23609.integral_abs_inner_uniformSphereMeasure_lt_inv_sqrt_dim`) in
  `Papers/arxiv_2510_23609/RandomVectors.lean` prove for every finite-dimensional real inner
  product space of dimension $d \ge 2$ that both the signed expectation and the absolute
  expectation under `(uniformSphereMeasure E).prod (uniformSphereMeasure E)` differ from (and lie
  strictly below) $1/\sqrt{d}$.
- **Repaired formalization**:
  `Papers.arxiv_2510_23609.integral_cosineSimilarity_prod_uniformSphereMeasure_eq_zero`,
  `Papers.arxiv_2510_23609.integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim`,
  `Papers.arxiv_2510_23609.sqrt_integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq`, and
  `Papers.arxiv_2510_23609.integral_abs_cosineSimilarity_prod_uniformSphereMeasure_eq` in
  `Papers/arxiv_2510_23609/RandomVectors.lean` establish all three exact moment identities.

### 4. Lower-bound denominator in Johnson–Lindenstrauss cosine similarity distortion (`arXiv:2510.23609v1`, Section 4.2)

- **Source statement (`main.tex:737–741`, `arXiv:2510.23609v1`)**: For orthonormal vectors
  $\mathbf{v}, \mathbf{w}$ and a linear map $L$ preserving squared distances on
  $\{0, \mathbf{v}, \mathbf{w}\}$ up to $1 \pm \varepsilon$ ($0 < \varepsilon < 1$), Equation
  `(eq:t_eps_relationship)` states
  $$-\frac{2\varepsilon}{1+\varepsilon} \le \frac{\langle L\mathbf{v}, L\mathbf{w}\rangle}{\|L\mathbf{v}\|\|L\mathbf{w}\|} \le \frac{2\varepsilon}{1-\varepsilon}.$$
- **Discrepancy**: From the polarization identity,
  $\langle L\mathbf{v}, L\mathbf{w}\rangle = \frac{1}{2}(\|L\mathbf{v}\|^2 + \|L\mathbf{w}\|^2 - \|L\mathbf{v} - L\mathbf{w}\|^2) \ge -2\varepsilon$.
  Because the numerator $-2\varepsilon$ is negative, dividing by the smaller norm product
  $\|L\mathbf{v}\|\|L\mathbf{w}\| \ge 1 - \varepsilon$ produces a more negative ratio than dividing
  by $1 + \varepsilon$. Hence the sharp lower bound is $-\frac{2\varepsilon}{1-\varepsilon}$, not
  $-\frac{2\varepsilon}{1+\varepsilon}$.
- **Lean counterexample**: `Papers.arxiv_2510_23609.exists_counterexample_jl_lower_bound_fin768`
  (and `Papers.arxiv_2510_23609.exists_counterexample_jl_lower_bound_one_add_eps` for every target
  dimension $n \ge 1$) in `Papers/arxiv_2510_23609/JohnsonLindenstrauss.lean` constructs for
  $\varepsilon = 1/2$ a linear map $L \colon \mathbb{R}^2 \to \mathbb{R}^{768}$ satisfying both the
  target-dimension inequality $8\log 3 / \varepsilon^2 < 768$ and
  $(1 - \varepsilon)\|x - y\|^2 \le \|Lx - Ly\|^2 \le (1 + \varepsilon)\|x - y\|^2$ for all
  $x, y \in \{0, e_0, e_1\}$, while $\mathrm{cs}(L e_0, L e_1) = -1 < -\frac{2}{3} = -\frac{2\varepsilon}{1 + \varepsilon}$.
- **Repaired formalization**: `Papers.arxiv_2510_23609.cosineSimilarity_image_orthonormal_bounds`
  in `Papers/arxiv_2510_23609/JohnsonLindenstrauss.lean` proves the sharp symmetric bound
  $|\mathrm{cs}(L\mathbf{v}, L\mathbf{w})| \le \frac{2\varepsilon}{1-\varepsilon}$.

### 5. Inverted threshold substitution in the Johnson–Lindenstrauss dimension bound (`arXiv:2510.23609v1`, Section 4.2)

- **Source statement (`main.tex:745–761`, `arXiv:2510.23609v1`)**: Equation
  `(eq:JL-dimension_bound)` writes
  $$N < \exp\!\left(\frac{n}{8}\left(\frac{2t}{1-t}\right)^2\right) - 1$$
  for the number of $t$-almost orthogonal vectors guaranteed in $\mathbb{R}^n$, and `main.tex:746–755`
  chooses $\varepsilon = 1/6$ for threshold $t = 1/3$.
- **Discrepancy**: Solving the distortion threshold $t = \frac{2\varepsilon}{1-\varepsilon}$ for
  $\varepsilon$ gives $\varepsilon = \frac{t}{2 + t}$ (for instance, $t = 1/3$ uses
  $\varepsilon = 1/7$, whereas $\varepsilon = 1/6$ gives $t = 2/5$). Equation
  `(eq:JL-dimension_bound)` instead substitutes $\frac{2t}{1 - t}$ in place of $\varepsilon$, which
  diverges as $t \to 1^-$ beyond the geometric packing capacity of $\mathbb{R}^n$.
- **Lean counterexample**:
  `Papers.arxiv_2510_23609.exists_counterexample_jl_dimension_bound_unrepaired` in
  `Papers/arxiv_2510_23609/JohnsonLindenstrauss.lean` proves in dimension $n = 768$ at
  $t = 9/10 \in (0, 1)$ that $N = 2^{2000}$ satisfies
  $N < \exp\bigl(\frac{768}{8}\bigl(\frac{2t}{1-t}\bigr)^2\bigr) - 1 = e^{31104} - 1$, yet no family
  of $N$ pairwise $(9/10)$-almost orthogonal vectors exists in $\mathbb{R}^{768}$.
- **Repaired formalization**: `Papers.arxiv_2510_23609.exists_pairwiseAlmostOrthogonal_of_jl` in
  `Papers/arxiv_2510_23609/JohnsonLindenstrauss.lean` proves that for every $t > 0$,
  $N < \exp\bigl(\frac{n}{8}\bigl(\frac{t}{2+t}\bigr)^2\bigr) - 1$ guarantees $N$ pairwise
  $t$-almost orthogonal vectors in $\mathbb{R}^n$, together with the concrete $n = 768$
  specializations `Papers.arxiv_2510_23609.exists_thirteen_almostOrthogonal_fin768`
  ($\varepsilon = 1/6$, $t = 2/5$) and `Papers.arxiv_2510_23609.exists_six_almostOrthogonal_fin768`
  ($t = 1/3$, $\varepsilon = 1/7$).
