# A Remark on Isolated Removable Singularity of Harmonic Maps in Dimension Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Changyou Wang's note on isolated removable singularities and
punctured-plane rigidity for smooth harmonic maps in dimension two (`arXiv:2503.12804v1`).

## Source & Attribution

- **Title**: *A remark on isolated removable singularity of harmonic maps in dimension two*
- **Author(s)**: Changyou Wang
- **Copyright**: Copyright © 2025 Changyou Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12804 (`arXiv:2503.12804v1`, submitted 2025-03-17); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, remark, theorem, corollary, and benchmark
example in `arXiv:2503.12804v1` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture hypotheses.
Question 1.1 in Section 1 of the paper asks whether a small self-similar gradient bound
$|\nabla d(x)| \le \varepsilon_0(2) / |x|$ on $\mathbb{R}^2 \setminus \{0\}$ alone forces a smooth
harmonic map into a compact Riemannian manifold $N \subset \mathbb{R}^L$ to be constant; the paper
poses Question 1.1 as open motivation and proves Theorem 1.2 and Corollary 1.3 unconditionally
under the additional vanishing asymptotic Pohozaev radial-angular flux condition.

Target manifolds $(N, I_N)$ are modeled genuinely as compact boundaryless smooth Riemannian
manifolds equipped with a smooth Riemannian isometric embedding
`hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι`, harmonicity is modeled
via the intrinsic tension-field predicate `TauCeti.Manifold.IsHarmonicMapAt` (proved equivalent to
the extrinsic system $\Delta(\iota \circ u) + A(u)(\nabla u, \nabla u) = 0$), and circle integrals
over $\partial B_r(0) \subset \mathbb{R}^2$ are taken with respect to one-dimensional Euclidean
Hausdorff measure `μHE[1]`.

## Mathematical Overview & Module Mapping

| Source item (`arXiv:2503.12804v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1 setup: polar derivatives, Hilbert-Schmidt gradient norm, Pohozaev flux, spherical means, extrinsic harmonic map PDE (Eq. (1.3)), and smooth tubular retraction | `Papers/arxiv-2503.12804/Defs.lean` | `radialDeriv`, `angularDeriv`, `gradSq`, `gradNorm`, `intrinsicGradNorm` (`RemovabilityRigidity.lean`), `pohozaevFlux`, `circleAverage`, `vecLaplacian`, `extrinsicSecondFundForm`, `isHarmonicMapAt_iff_extrinsic_pde`, `exists_smooth_retraction_and_ambientSecondFundForm` |
| Lemma 2.1 (Eq. (2.1)), spherical $L^2$ equipartition (Eq. (2.3)), benchmark map $d(x) = x / \lvert x \rvert$, and Remark 2.2 ($\phi(r) = -2\pi$) | `Papers/arxiv-2503.12804/PohozaevFlux.lean` | `pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall`, `exists_const_pohozaevFlux_of_isHarmonicMapOn_puncturedBall`, `pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall`, `setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq`, `unitRadialMap`, `isHarmonicMapAt_unitRadialMap`, `pohozaevFlux_unitRadialMap` |
| Section 2 proof of Theorem 1.2 (Eqs. (2.4)–(2.12)): sharp periodic Wirtinger inequality, radial-harmonic annular interpolants $h_m(r) = a_m + b_m \ln r$, finite Dirichlet energy, radial differential inequality, initial decay ($\alpha = 1/4$), and boosted decay ($\alpha = 5/6$) | `Papers/arxiv-2503.12804/EnergyDecay.lean` | `intervalIntegral_norm_sub_average_sq_le_deriv`, `abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le`, `radialHarmonicInterp`, `norm_sub_radialHarmonicInterp_le`, `integrableOn_gradSq_of_small_selfSimilar`, `setIntegral_ball_gradSq_le_two_mul_radius_sphere`, `dirichletEnergy_bound_and_initial_decay`, `exists_subcritical_energy_decay_of_continuous_extension` |
| Section 2 proof of Theorem 1.2 (lines 460–465): Morrey Dirichlet energy decay to sharp pointwise gradient decay $\lVert D U(x) \rVert \le C_1 \lVert x \rVert^{\alpha - 1}$ and continuous extension across $0$ | `Papers/arxiv-2503.12804/PointwiseDecay.lean` | `exists_continuous_extension_and_fderiv_rpow_bound` |
| Section 2 proof of Theorem 1.2 (lines 465–466): distributional Poisson extension across an isolated subcritical puncture and iterative $C^{k, 1/2}$ Newtonian potential Schauder bootstrap to $C^\infty(B_R(0))$ | `Papers/arxiv-2503.12804/PlanarPotential.lean`, `Papers/arxiv-2503.12804/EllipticBootstrap.lean` | `integral_laplacian_mul_eq_across_puncture`, `c1_half_holder_planarPotential_of_bounded`, `planarPotential_gain_two_of_ckHolder`, `contDiffOn_of_subcritical_puncturedBall_semilinear_poisson` |
| Theorem 1.2, Corollary 1.3, intrinsic-extrinsic gradient norm bridge, non-constant geodesic witness on $\mathbb{S}^1$, and benchmark sharpness summary | `Papers/arxiv-2503.12804/RemovabilityRigidity.lean` | `gradNorm_comp_isometricEmbedding`, `exists_eps_removable_singularity`, `exists_eps_removable_singularity_intrinsic`, `exists_eps_punctured_plane_rigidity`, `exists_eps_punctured_plane_rigidity_intrinsic`, `geodesicCircleMap`, `nonvacuity_removable_singularity_geodesicCircleMap`, `unitRadialMap_sharpness` |

## Main Formalized Statements

- **Lemma 2.1 (`pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall`)**: For any smooth harmonic map
  $u : B_R(0) \setminus \{0\} \to N$, the Pohozaev radial-angular flux
  $$\phi(r) = r \int_{\partial B_r(0)} \left( \left\lvert \frac{\partial(\iota \circ u)}{\partial r} \right\rvert^2 - \frac{1}{r^2} \left\lvert \frac{\partial(\iota \circ u)}{\partial \theta} \right\rvert^2 \right) d\mathcal{H}^1$$
  is constant for $r \in (0, R)$. For the unit radial map $d(x) = x / \lVert x \rVert$ into
  $\mathbb{S}^1 \subset \mathbb{R}^2$, $\phi(r) = -2\pi$ for all $r > 0$
  (`pohozaevFlux_unitRadialMap`).
- **Theorem 1.2 (`exists_eps_removable_singularity`, `exists_eps_removable_singularity_intrinsic`)**:
  For every compact boundaryless smooth Riemannian manifold $(N, I_N)$ isometrically embedded into
  $\mathbb{R}^L$ via $\iota$, there exists $\varepsilon_0 > 0$ (depending only on $(N, \iota)$) such
  that every smooth harmonic map $u$ on $B_R(0) \setminus \{0\}$ satisfying
  $\lvert \nabla u(x) \rvert \le \varepsilon_0 / \lVert x \rVert$ on $B_R(0) \setminus \{0\}$ and
  $\lim_{i \to \infty} \phi(r_i) = 0$ along a sequence $r_i \to 0^+$ agrees on
  $B_R(0) \setminus \{0\}$ with a smooth harmonic map $u_{\mathrm{ext}} : B_R(0) \to N$.
- **Corollary 1.3 (`exists_eps_punctured_plane_rigidity`,
  `exists_eps_punctured_plane_rigidity_intrinsic`)**: Under the same threshold $\varepsilon_0 > 0$,
  every smooth harmonic map $u$ on $\mathbb{R}^2 \setminus \{0\}$ satisfying
  $\lvert \nabla u(x) \rvert \le \varepsilon_0 / \lVert x \rVert$ for all $x \ne 0$ and
  $\lim_{i \to \infty} \phi(r_i) = 0$ along a sequence $r_i \to 0^+$ is constant on
  $\mathbb{R}^2 \setminus \{0\}$.
