# Boundary Schwarz Lemmas for Holomorphic and Conformal Minimal Disks (`arXiv:2509.09471v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Kalaj, *The Schwarz lemma for holomorphic and minimal disks at the boundary* (compiled manuscript title: *Boundary Schwarz lemmas for holomorphic and conformal minimal disks*), `arXiv:2509.09471v4` (`main.tex`; `SOURCE_LICENSE.txt` omits the `vN` suffix).

## Source & Attribution

- **Title**: *The Schwarz lemma for holomorphic and minimal disks at the boundary*
- **Author(s)**: David Kalaj
- **Copyright**: Copyright © 2026 David Kalaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09471 (`arXiv:2509.09471`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every numbered theorem, proposition, lemma, and corollary (12 items) as well as Remark 2.5 in `main.tex` (`arXiv:2509.09471v4`) is formalized in `Papers/arxiv_2509_09471/` inside `namespace Papers.arxiv_2509_09471` (the `Funding`, `Data availability`, and `Ethics declarations` statements contain no mathematical claims).
- **Canonical carriers**: Complex balls use `EuclideanSpace ℂ (Fin m)`, `Metric.ball (0 : ℂ) 1`, and `Complex.unitBallMobius`; vector-valued angular derivatives build on `Complex.stolzRegion` and `Complex.HasAngularDerivAt`; minimal surfaces use `EuclideanSpace ℝ (Fin n)`, `InnerProductSpace.HarmonicOnNhd`, `ConformalAt`, `Complex.scaledDiskAut`, `TauCeti.KleinBall`, `TauCeti.kleinBallMetric`, `TauCeti.hyperbolicDist`, and `TauCeti.densityLength`.
- **Statement discrepancies**: Two localized discrepancies in the source text (the final all-pairs equality clause of Theorem 3.1 and the third-component sign of the Enneper–Weierstrass unit-normal display at `main.tex:909-911`) are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples and exact sharp formulations.

## Module Map

| Module | Contents | Source items |
| :--- | :--- | :--- |
| [`BallAutomorphism.lean`](Papers/arxiv_2509_09471/BallAutomorphism.lean) | Vector nontangential limits and angular derivatives, Blaschke extremals `B_t`, Fréchet derivatives and exact norm formulas for `Complex.unitBallMobius` (`φ_a`) | Eq. (7), Eq. (8), Lemma 2.3, Proposition 2.4 |
| [`ScalarEquality.lean`](Papers/arxiv_2509_09471/ScalarEquality.lean) | Julia's horocycle inequality, equality rigidity for disk automorphisms, scalar centered boundary Schwarz rigidity | Proposition 2.6, Theorem 1.2 |
| [`HolomorphicBoundary.lean`](Papers/arxiv_2509_09471/HolomorphicBoundary.lean) | Centered and noncentered holomorphic boundary Schwarz lemmas, Blaschke-type extremal classification, center-only bounds, `ℂ²` witness | Theorem 2.1, Corollary 2.2, Theorem 1.1, Remark 2.5 |
| [`MinimalImmersion.lean`](Papers/arxiv_2509_09471/MinimalImmersion.lean) | Conformal minimal immersions `IsConformalMinimalImmersion`, `Complex.scaledDiskAut 1` bridges, Cayley–Klein ball metric `cayleyKleinDist` | Eq. (20), Section 3 |
| [`MinimalInfinitesimal.lean`](Papers/arxiv_2509_09471/MinimalInfinitesimal.lean) | Infinitesimal Beltrami–Klein metric (`TauCeti.kleinBallMetric`), Poisson-kernel `L²` identity, infinitesimal bound and rigidity at `0` | Internal core of Theorem 3.1 |
| [`MinimalSchwarzPick.lean`](Papers/arxiv_2509_09471/MinimalSchwarzPick.lean) | Forstnerič–Kalaj distance-decreasing theorem, affine-disk rigidity, equatorial flat-disk counterexample, Euclidean growth bound | Theorem 3.1, Lemma 3.2 |
| [`MinimalBoundary.lean`](Papers/arxiv_2509_09471/MinimalBoundary.lean) | Boundary Schwarz lemma for conformal minimal disks, planar linear-disk rigidity, converse via disk automorphisms, centered case, `ℝ³` witness | Theorem 1.3, Corollary 1.4 |
| [`HemisphereLipschitz.lean`](Papers/arxiv_2509_09471/HemisphereLipschitz.lean) | Unit normal, open-hemisphere alignment, Enneper–Weierstrass data `(p, q)`, normal sign counterexample, interior differential lower bound, inverse Lipschitz theorem | Eq. (29), Eq. (30), Corollary 3.3 |

## Source-to-Lean Result Table

| Source item | Primary Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 | `holomorphic_boundary_schwarz`, `holomorphicExtremal`, `holomorphic_boundary_schwarz_sharp`, `holomorphic_boundary_schwarz_eq_iff`, `witness_holomorphic_main_dim_two` |
| Theorem 1.2 | `scalar_boundary_schwarz_equality`, `scalar_boundary_schwarz_converse_id`, `scalar_boundary_schwarz_converse_blaschke`, `scalar_boundary_schwarz_equality_iff` |
| Theorem 1.3 | `minimal_boundary_schwarz`, `minimal_boundary_schwarz_equality`, `minimalExtremal`, `minimal_boundary_schwarz_converse`, `minimal_boundary_schwarz_converse_of_subspace`, `witness_minimal_main_dim_three` |
| Corollary 1.4 | `centered_minimal_boundary_ge_one`, `centered_minimal_boundary_eq_one_iff` |
| Theorem 2.1 | `centered_holomorphic_interior_bound`, `centered_holomorphic_boundary_bound` |
| Corollary 2.2 | `centered_holomorphic_boundary_ge_one`, `centered_holomorphic_eq_linear_of_norm_eq_one` |
| Lemma 2.3 | `norm_fderiv_unitBallMobius_self`, `norm_fderiv_unitBallMobius_zero_le`, `norm_fderiv_unitBallMobius_zero_eq_of_two_le`, `norm_fderiv_unitBallMobius_zero_eq_of_eq_one`, `norm_fderiv_unitBallMobius_le` |
| Proposition 2.4 | `norm_fderiv_unitBallMobius_eq` |
| Remark 2.5 | `norm_deriv_zero_le_sqrt_one_sub`, `norm_deriv_zero_le_one_sub_sq_dim_one`, `holomorphic_boundary_explicit_bound`, `holomorphic_boundary_explicit_bound_dim_one`, `holomorphic_boundary_explicit_bound_scalar` |
| Proposition 2.6 | `julia_inequality`, `julia_inequality_zero`, `eq_mobius_of_julia_eq`, `julia_inequality_eq_iff_disk_automorphism` |
| Theorem 3.1 | `conformalMinimal_cayleyKleinDist_le_poincareDist`, `conformalMinimal_eq_affine_disk_of_dist_eq`, `flatDisk_dist_eq_and_strict_lt` |
| Lemma 3.2 | `conformalMinimal_norm_le`, `conformalMinimal_norm_le_of_map_zero` |
| Corollary 3.3 | `hemisphere_interior_norm_fderiv_ge`, `isEmbedding_of_injOn_continuousOn_closedBall`, `hemisphere_inverse_lipschitz`, `witness_hemisphere_lipschitz` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2509_09471
lake exe axioms --module Papers.arxiv_2509_09471
```

## Formalization Notes

This section records localized mathematical discrepancies found during the formalization of David Kalaj, *The Schwarz lemma for holomorphic and minimal disks at the boundary* (`arXiv:2509.09471v4`, `main.tex`), together with compiled counterexamples and sharp repaired formulations.

### 1. All-pairs equality clause in Theorem 3.1 (`main.tex:687`)

- **Compiled statement (`main.tex:681-688`, citing Forstnerič–Kalaj, *Anal. PDE* 17 (2024), no. 3, Theorem 1.4)**:
  For a conformal minimal immersion $F : \mathbb{D} \to \mathbb{B}^n$ ($n \ge 3$), $\operatorname{dist}(F(z), F(w)) \le \operatorname{dist}_{\mathcal{P}}(z, w)$ for all $z, w \in \mathbb{D}$, followed by:
  > *If equality holds for one pair of distinct points, then $F(\mathbb{D})$ is a totally geodesic affine disk, that is, the intersection of $\mathbb{B}^n$ with a two-dimensional affine plane; in this case equality holds for all pairs of points.*
- **Mathematical discrepancy**:
  In Eq. (20) (`main.tex:672`), $\operatorname{dist}(x, y) = \operatorname{arcosh}\!\bigl(|1 - \langle x, y\rangle| / \sqrt{(1 - \|x\|^2)(1 - \|y\|^2)}\bigr)$ is the **Cayley–Klein** (Klein–Beltrami) metric on $\mathbb{B}^n$, whose geodesics are Euclidean straight segments, whereas $\operatorname{dist}_{\mathcal{P}}$ on $\mathbb{D}$ is the **Poincaré** disk metric. When $F(\mathbb{D}) = A \cap \mathbb{B}^n$ for a two-dimensional affine plane $A \subset \mathbb{R}^n$, $F$ is an isometry from $(\mathbb{D}, \operatorname{dist}_{\mathcal{P}})$ onto $A \cap \mathbb{B}^n$ equipped with the Poincaré metric of that slice, not with the ambient Cayley–Klein metric of $\mathbb{B}^n$. The two metrics agree for pairs $(z_c, w)$ anchored at the unique point $z_c \in \mathbb{D}$ mapping to the point of $A$ closest to $0$ (in particular, along straight diameters through the origin when $0 \in A$), but strictly differ for generic non-collinear pairs $(z, w)$.
- **Compiled counterexample**:
  [`flatDisk_dist_eq_and_strict_lt`](Papers/arxiv_2509_09471/MinimalSchwarzPick.lean) exhibits the flat equatorial conformal minimal immersion $F(z) = (\operatorname{Re} z, \operatorname{Im} z, 0) : \mathbb{D} \to \mathbb{B}^3$ ($n = 3$), which satisfies every hypothesis of Theorem 3.1:
  - at the distinct pair $(z_0, w_0) = (0, 1/2)$, equality holds: $\operatorname{dist}(F(0), F(1/2)) = \operatorname{artanh}(1/2) = \operatorname{dist}_{\mathcal{P}}(0, 1/2)$;
  - at the pair $(z_1, w_1) = (1/2, i/2)$, strict inequality holds: $\cosh \operatorname{dist}(F(1/2), F(i/2)) = 4/3 < \sqrt{17}/3 = \cosh \operatorname{dist}_{\mathcal{P}}(1/2, i/2)$.
- **Repaired formulation**:
  [`conformalMinimal_eq_affine_disk_of_dist_eq`](Papers/arxiv_2509_09471/MinimalSchwarzPick.lean) proves the contraction inequality in full (`conformalMinimal_cayleyKleinDist_le_poincareDist`) and proves that equality at any distinct pair $z_0 \ne w_0$ implies $F(\mathbb{D}) = A \cap \mathbb{B}^n$ for a two-dimensional affine subspace $A \subset \mathbb{R}^n$, with $\operatorname{dist}(F(z_c), F(w)) = \operatorname{dist}_{\mathcal{P}}(z_c, w)$ for all $w \in \mathbb{D}$ where $F(z_c)$ is the point of $A$ closest to $0$. The downstream proof of Theorem 1.3 (`main.tex:868-878`) uses only these pairs $(0, s)$ with $p = F(0)$ aligned with $0$, so all downstream results remain valid.

### 2. Third-component sign in the Enneper–Weierstrass unit-normal display (`main.tex:909-911`)

- **Compiled statement (`main.tex:900-912`)**:
  Under the Enneper–Weierstrass representation
  $$F(z) = \operatorname{Re} \int^z \left(\tfrac{1}{2}(1 - q^2)p,\, \tfrac{i}{2}(1 + q^2)p,\, qp\right)$$
  (Eq. (29)), `main.tex:909-912` writes:
  $$\mathbf{n}(z) = \frac{1}{1 + |q(z)|^2}\bigl(2\operatorname{Re} q(z),\, 2\operatorname{Im} q(z),\, 1 - |q(z)|^2\bigr),$$
  and notes that $n_3 > 0$ is equivalent to $|q| < 1$.
- **Mathematical discrepancy**:
  Differentiating Eq. (29) directly yields
  $$\partial_x F(z) \times \partial_y F(z) = \frac{1}{4}|p(z)|^2(1 + |q(z)|^2)\bigl(2\operatorname{Re} q(z),\, 2\operatorname{Im} q(z),\, |q(z)|^2 - 1\bigr).$$
  Thus, using stereographic projection from the south pole ($n_3 > 0 \iff |q| < 1$), the correctly oriented unit normal $-\frac{\partial_x F \times \partial_y F}{\|\partial_x F \times \partial_y F\|}$ is $\frac{1}{1 + |q|^2}(-2\operatorname{Re} q, -2\operatorname{Im} q, 1 - |q|^2)$, whereas $+\frac{\partial_x F \times \partial_y F}{\|\partial_x F \times \partial_y F\|}$ (north-pole projection, $n_3 < 0 \iff |q| < 1$) is $\frac{1}{1 + |q|^2}(2\operatorname{Re} q, 2\operatorname{Im} q, |q|^2 - 1)$. The display at `main.tex:910-911` mixes signs from the two conventions and is generally not orthogonal to the tangent plane of $F$.
- **Compiled counterexample**:
  [`enneper_weierstrass_normal_sign_counterexample`](Papers/arxiv_2509_09471/HemisphereLipschitz.lean) constructs the linear conformal minimal immersion
  $$F_{\mathrm{ex}}(z) = \bigl(\operatorname{Re}(\tfrac{3}{8}z),\, \operatorname{Re}(\tfrac{5i}{8}z),\, \operatorname{Re}(\tfrac{1}{2}z)\bigr) : \mathbb{D} \to \mathbb{B}^3$$
  with Weierstrass data $p(z) = 1$ and $q(z) = 1/2$ ($|q| = 1/2 < 1$). Its positively oriented unit normal at $0$ is `unitNormal3 F_ex 0 = (4/5, 0, -3/5)`, whereas the display vector $n_{\mathrm{display}} = (4/5, 0, 3/5)$ satisfies $\langle \partial_x F_{\mathrm{ex}}(0), n_{\mathrm{display}}\rangle = 3/5 \ne 0$.
- **Repaired formulation**:
  [`unitNormal3_eq_weierstrass`](Papers/arxiv_2509_09471/HemisphereLipschitz.lean) proves the exact identity
  $$\frac{\partial_x F \times \partial_y F}{\|\partial_x F \times \partial_y F\|} = \frac{1}{1 + |q(z)|^2}\bigl(2\operatorname{Re} q(z),\, 2\operatorname{Im} q(z),\, |q(z)|^2 - 1\bigr)$$
  when `(unitNormal3 F z) 2 < 0`. In `hemisphere_interior_norm_fderiv_ge` and `hemisphere_inverse_lipschitz`, `hemisphereAlign ν₀` maps the hemisphere pole `ν₀` to $-e_2$, placing the aligned unit normals in $\{n_3 < 0\}$ so $|q| < 1$ holds throughout `𝔻`, and Corollary 3.3 holds as stated.
