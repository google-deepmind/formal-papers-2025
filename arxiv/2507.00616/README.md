# Geometric Gaussian Approximations of Probability Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Geometric Gaussian Approximations of Probability Distributions* by Nathaël Da Costa, Bálint Mucsányi, and Philipp Hennig (`arXiv:2507.00616v1`, submitted 2025-07-01).

All theorems, definitions, constructions, and counterexamples are proved strictly inside `namespace Papers.arxiv_2507_00616` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Geometric Gaussian Approximations of Probability Distributions*
- **Author(s)**: Nathaël Da Costa, Bálint Mucsányi, Philipp Hennig
- **Copyright**: Copyright © 2025 Nathaël Da Costa, Bálint Mucsányi, Philipp Hennig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00616 (`arXiv:2507.00616v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_00616.lean` | Root umbrella importing all submodules |
| `Papers/arxiv_2507_00616/Defs.lean` | Section 2: Gaussian Approximations (Definition 1), Laplace approximation and exactness on Gaussians, ReparamGAs, RiemannGAs, flat and geodesically complete metrics on `EuclideanSpace ℝ (Fin d)` via `TauCeti.WithMetric` |
| `Papers/arxiv_2507_00616/Relationship.lean` | Section 3: pullback metric $\boldsymbol{\varphi}^{-1*} g_e$, commutative diagram of isometries, Theorem 3.1, Cartan–Hadamard global diffeomorphism property for complete flat metrics on $\mathbb{R}^d$, Theorem 3.2 |
| `Papers/arxiv_2507_00616/Rosenblatt.lean` | Section 4 (constructive proof): unconditional 1D smooth and $C^k \to C^{k+1}$ CDF/quantile diffeomorphisms, $d$-dimensional Rosenblatt conditional-CDF transformation, telescoping integral identity, uniform pushforward on $(0, 1)^d$, standard Gaussian Rosenblatt chart |
| `Papers/arxiv_2507_00616/MoserDiv.lean` | Compactly-supported Euclidean divergence solvers on open boxes and cubical shells ($d \ge 2$) |
| `Papers/arxiv_2507_00616/MoserGlobal.lean` | Noncompact Moser / Greene–Shiohama back-and-forth diffeomorphism theorem on $\mathbb{R}^d$ ($d \ge 2$) for arbitrary smooth strictly positive probability densities |
| `Papers/arxiv_2507_00616/Universality.lean` | Section 4 unconditional Lemma 1 and Theorem 4.1, finite-regularity remarks, orthogonal non-uniqueness, arbitrary nondegenerate Gaussian base; Section 5 Fisher information metric invariance under diffeomorphisms and pointwise intersection / Dirac expected-divergence optimality |
| `Papers/arxiv_2507_00616/Errata.lean` | Formal counterexamples documenting three mathematical gaps in `arXiv:2507.00616v1` (see `README.md#formalization-notes`) |

## Main Results Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_00616`) | Notes |
| :--- | :--- | :--- |
| Definition 1 (L71–73) | `gaussianApprox`, `IsGaussianApprox` | Multivariate Gaussian $\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ |
| Laplace exactness (L80–85) | `laplaceApprox`, `negLogGaussianPDF_eq_quadratic_add_const`, `laplaceApprox_gaussian_exact` | Exactness for positive-definite Gaussian posteriors |
| Definition 2 (L87–89) | `reparamGA`, `IsReparamGA` | Pushforward $\boldsymbol{\varphi}_* \mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ by a smooth diffeomorphism |
| Definition 3 (L97–99) | `riemannianExpAt`, `riemannGA`, `IsRiemannGA` | Exponential-map pushforward $\boldsymbol{\exp}_{\boldsymbol{\mu}*} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ under a geodesically complete metric |
| Theorem 3.1 (L106–127) | `reparamGA_eq_riemannGA`, `IsReparamGA.isRiemannGA` | Exact match via pullback metric $\boldsymbol{\varphi}^{-1*} g_e$ and commutative diagram of isometries |
| Theorem 3.2 (L132–134) | `flatExpDiffeomorph`, `riemannGA_eq_reparamGA_of_flat`, `isReparamGA_of_flat_riemannGA` | Proved under geodesic completeness + flatness (see `README.md#formalization-notes` §1) |
| Lemma 1 (L144–171) | `exists_diffeomorph_map_eq` (unconditional), `map_rosenblattBetweenDiffeomorph` (Rosenblatt) | Unconditional for all $d \in \mathbb{N}$ via 1D CDF ($d=1$) and noncompact Moser ($d \ge 2$); paper's Rosenblatt proof also formalized under `IsRosenblattRegular` (see `README.md#formalization-notes` §2) |
| Theorem 4.1 (L174–179) | `universality_reparamGA`, `universality_isReparamGA`, `universality_isRiemannGA`, `universality_reparamGA_and_riemannGA` | Exact ReparamGA and RiemannGA universality for all smooth strictly positive densities |
| $C^k$ regularity remark (L181) | `universality_contDiff_dim_one` ($d=1$, $C^k \to C^{k+1}$), `universality_contDiff_of_rosenblattRegular` ($d \ge 1$, $C^k \to C^k$) | $C^{k+1}$ holds unconditionally in $d = 1$ and fails for the Rosenblatt map in $d \ge 2$ (see `README.md#formalization-notes` §3) |
| Orthogonal non-uniqueness (L183) | `reparamGA_orthogonal_trans`, `universality_nonunique` | Pre-composition by $Q \in O(d)$ preserves $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$; distinct for $d \ge 1$ |
| Arbitrary base distribution (L185) | `exists_diffeomorph_map_eq`, `exists_diffeomorph_map_nondegenerateGaussian` | Any smooth positive base density (including nondegenerate Gaussians) works |
| Section 5 Fisher metric invariance & intersection (L187–208) | `fisherInfoMatrix_pushforwardDensity_eq`, `exists_diffeomorph_intersect_gaussianFamily`, `exists_diffeomorph_dirac_divergence_eq_zero` | Exact invariance of the Fisher information matrix under diffeomorphisms; Dirac expected divergence attains $0$ |

## Scope and Limitations

- All formal results in the paper (Definitions 1–3, Lemma 1, Theorems 3.1, 3.2, and 4.1, and the mathematical claims in Sections 2–5) are formalized and proved under standard Lean axioms.
- Qualitative illustrations (Figures 1 and 2) and informal open research questions on defining optimal approximate statistical-manifold closeness in Section 5 are not formal theorem statements and are outside theorem scope.
- Three concrete mathematical gaps in `arXiv:2507.00616v1` (completeness in Theorem 3.2, marginal integrability in the $d \ge 2$ Rosenblatt proof of Lemma 1, and $C^{k+1}$ regularity of the Rosenblatt map for $d \ge 2$) are documented with formal counterexamples and sharp repairs in `README.md#formalization-notes` and `Papers/arxiv_2507_00616/Errata.lean`.

## Formalization Notes

This section records mathematical gaps identified during the formalization of Nathaël Da Costa, Bálint Mucsányi, and Philipp Hennig, *Geometric Gaussian Approximations of Probability Distributions* (`arXiv:2507.00616v1`, `main.tex`). Each item below is accompanied by a compiling formal counterexample in `Papers/arxiv_2507_00616/Errata.lean` and a proved repair.

### 1. Missing Completeness Hypothesis in Theorem 3.2 (`main.tex:131-134`)

- **Compiled statement**: Immediately preceding Theorem 3.2, `main.tex:131` states: *"In the proof of Theorem 3.1, we see that when a Riemannian metric $g$ on $\mathbb{R}^d$ is flat, the exponential map $\boldsymbol{\exp}_{\boldsymbol{\mu}}$ is a diffeomorphism from $T_{\boldsymbol{\mu}}\mathbb{R}^d$ to $\mathbb{R}^d$."* Theorem 3.2 (`main.tex:132-134`) then asserts that a RiemannGA under a flat Riemannian metric $g$ on $\mathbb{R}^d$ is a ReparamGA with $\boldsymbol{\varphi} = \boldsymbol{\exp}_{\boldsymbol{\mu}}$.
- **Issue**: Flatness alone does not imply that $\boldsymbol{\exp}_{\boldsymbol{\mu}}$ is defined on all of $T_{\boldsymbol{\mu}}\mathbb{R}^d$ or is a global diffeomorphism onto $\mathbb{R}^d$; geodesic completeness of $(\mathbb{R}^d, g)$ (required by the cited Cartan–Hadamard / constant-curvature theorem, do Carmo [4, Theorem 2.1]) is also needed. Note that for the pullback metric $\boldsymbol{\varphi}^{-1*} g_e$ of Theorem 3.1, completeness holds automatically because $\boldsymbol{\varphi}$ is an isometry from complete Euclidean space, whereas an arbitrary flat metric on $\mathbb{R}^d$ need not be complete.
- **Formal counterexample** (`Papers/arxiv_2507_00616/Errata.lean`): Pulling back the standard Euclidean metric on $\mathbb{R}^1$ along $\arctan\colon \mathbb{R} \to (-\pi/2, \pi/2)$ produces a smooth Riemannian metric `arctanMetric` on $\mathbb{R}^1$ that is flat (`isFlatMetric_arctanMetric`), yet fails geodesic completeness (`not_isGeodesicallyCompleteMetric_arctanMetric`): its exponential domain at $0$ is a proper subset of $T_0 \mathbb{R}^1$ (`expDomain_arctanMetric_ne_univ`), so $\boldsymbol{\exp}_0$ is not globally defined on $T_0 \mathbb{R}^1$.
- **Repair** (`Papers/arxiv_2507_00616/Relationship.lean`): Adding geodesic completeness (`IsGeodesicallyCompleteMetric g`) recovers the global diffeomorphism property (`flatExpDiffeomorph`) and Theorem 3.2 (`riemannGA_eq_reparamGA_of_flat`, `isReparamGA_of_flat_riemannGA`).

### 2. Unjustified Marginal Integrability and Smoothness in the Proof of Lemma 1 for $d \ge 2$ (`main.tex:150-154`)

- **Compiled statement**: In the proof of Lemma 1, `main.tex:150-154` defines the Rosenblatt conditional c.d.f.
  $$F_{X_i \mid X_1 = x_1, \dots, X_{i-1} = x_{i-1}}(x_i) := \frac{\int_{-\infty}^{x_i} \int_{\mathbb{R}^{d-i}} f^1(x_1, \dots, x_{i-1}, y_i, \dots, y_d)\,dy_d \cdots dy_i}{\int_{\mathbb{R}^{d-i+1}} f^1(x_1, \dots, x_{i-1}, y_i, \dots, y_d)\,dy_d \cdots dy_i}$$
  and asserts that $f^1$ being smooth and non-vanishing implies that these conditional c.d.f.s are well-defined diffeomorphisms $\mathbb{R} \to (0, 1)$ assembling into a diffeomorphism $\boldsymbol{\varphi}^1 \colon \mathbb{R}^d \to (0, 1)^d$.
- **Issue**: For $d \ge 2$, smoothness, strict positivity, and global integrability $\int_{\mathbb{R}^d} f^1 = 1$ only guarantee finiteness of the slice integrals $\int_{\mathbb{R}^{d-i+1}} f^1(x_1, \dots, x_{i-1}, y)\,dy$ for *almost every* prefix $(x_1, \dots, x_{i-1})$, not for *every* prefix, and do not guarantee smoothness (or continuity) of the marginals under the integral sign.
- **Formal counterexample** (`Papers/arxiv_2507_00616/Errata.lean`): `spikeDensity` is a $C^\infty$ strictly positive probability density on $\mathbb{R}^2$ (`contDiff_spikeDensity`, `spikeDensity_pos`, `integral_spikeDensity`, `isProbabilityMeasure_spikeMeasure`) formed by normalizing $e^{-\|x\|^2} + \sum_{n=0}^\infty \beta(2^n x_0)\beta(x_1 - 2(n+1))$ for a smooth compactly supported bump $\beta$ with $\beta(0) = 1$. Its vertical slice at $x_0 = 0$ is not integrable (`not_integrable_spikeDensity_slice_zero`), so the denominator of $F_{X_2 \mid X_1 = 0}$ in `main.tex:152` diverges to $+\infty$ and `¬ IsRosenblattRegular ∞ spikeDensity`.
- **Repairs**:
  1. **Constructive Rosenblatt repair** (`Papers/arxiv_2507_00616/Rosenblatt.lean`): Adding the regularity condition `IsRosenblattRegular` (all prefix marginals integrable, positive, and smooth, with smooth partial integrals — which holds automatically for $d = 1$ and for all product / standard Gaussian densities) makes the paper's exact Rosenblatt construction and telescoping integral proof valid (`rosenblatt_map_eq_uniformCube`, `map_rosenblattBetweenDiffeomorph`).
  2. **Unconditional statement of Lemma 1 and Theorem 4.1** (`Papers/arxiv_2507_00616/MoserGlobal.lean`, `Papers/arxiv_2507_00616/Universality.lean`): The statements of Lemma 1 and Theorem 4.1 remain true as written without any additional decay or marginal-integrability hypotheses, and are proved unconditionally in all dimensions $d \in \mathbb{N}$ via the 1D c.d.f. for $d = 1$ and a noncompact Moser / Greene–Shiohama cubical-shell back-and-forth construction for $d \ge 2$ (`exists_diffeomorph_map_eq`, `universality_reparamGA_and_riemannGA`).

### 3. Failure of $C^k \to C^{k+1}$ Regularity of the Rosenblatt Map for $d \ge 2$ (`main.tex:181`)

- **Compiled statement**: `main.tex:181` remarks: *"Note that, from the proof of Lemma 1, if we only require the probability density function to be $C^k$, then we still get Lemma 1 and hence Theorem 4.1 with a $C^{k+1}$ diffeomorphism $\boldsymbol{\varphi}$."*
- **Issue**: While integrating a $C^k$ density once in $d = 1$ gains a derivative and produces a $C^{k+1}$ diffeomorphism, for $d \ge 2$ the $i$-th Rosenblatt coordinate ($i \ge 2$) integrates only in the variables $(y_i, \dots, y_d)$ and does not smooth the dependence on the conditioning variables $(x_1, \dots, x_{i-1})$. Consequently, the Rosenblatt transformation of a $C^k$ density on $\mathbb{R}^d$ ($d \ge 2$) is in general only $C^k$, not $C^{k+1}$.
- **Formal counterexample** (`Papers/arxiv_2507_00616/Errata.lean`): On $\mathbb{R}^2$ with $k = 1$, `shiftedGaussianDensity` is the $C^1$ strictly positive probability density $(2\pi)^{-1} e^{-x_0^2/2} e^{-(x_1 - x_0 |x_0|)^2/2}$ (`contDiff_one_shiftedGaussianDensity`, `shiftedGaussianDensity_pos`, `integral_shiftedGaussianDensity`), which has Gaussian decay in all directions. Its second Rosenblatt coordinate equals $\Phi(x_1 - x_0 |x_0|)$ (`rosenblattCoord_one_shiftedGaussianDensity`), where $\Phi$ is the standard normal c.d.f., so the Rosenblatt map is not $C^2$ (`not_contDiff_two_rosenblattMap_shiftedGaussianDensity`).
- **Repair** (`Papers/arxiv_2507_00616/Rosenblatt.lean`, `Papers/arxiv_2507_00616/Universality.lean`): For $d = 1$, any $C^k$ strictly positive probability density unconditionally admits a $C^{k+1}$ diffeomorphism (`exists_contDiffDiffeomorph_map_eq_one`, `universality_contDiff_dim_one`). For general $d \ge 1$ and $k \ge 1$, the Rosenblatt construction yields a $C^k$ diffeomorphism under `IsRosenblattRegular k` (`rosenblattBetweenContDiffDiffeomorph`, `universality_contDiff_of_rosenblattRegular`).
