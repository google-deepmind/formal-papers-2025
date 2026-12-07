# An Isoperimetric Inequality for Lower Order Neumann Eigenvalues in Gauss Space

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yi Gao** and **Kui Wang**, *"An isoperimetric inequality for lower order Neumann eigenvalues in Gauss space"*, `arXiv:2503.15813` (`2026-01-22`, `arXiv math.SP (2026)`).

## Scope

Every definition, lemma, theorem, corollary, and counterexample in `Papers.arxiv_2503_15813` is verified solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no unproved conjecture hypotheses.

In Section 1 (`main.tex`, lines 206–210) and Theorem 1.1 (`\label{thm 1}`, lines 215–225), the preprint allows possibly unbounded Lipschitz domains without assuming compact Sobolev embedding $H^1(\Omega, d\gamma_m) \hookrightarrow L^2(\Omega, d\gamma_m)$. As documented in `## Formalization Notes` and proved in `UnboundedCounterexample.lean`, there exist unbounded connected origin-symmetric Lipschitz domains $\Omega \subset \mathbb{R}^2$ with $0 < \gamma_2(\Omega) < 1$ on which the embedding fails to be compact and every variational Neumann eigenvalue vanishes. Accordingly, spectral discreteness and Theorem 1.1 are proved both:

1. for general (possibly unbounded) connected origin-symmetric Lipschitz domains under compact Gaussian Sobolev embedding `IsCompactOperator (GaussianH1.valueL m Ω)` (`neumannEigenvalue_isoperimetric_gauss`), and
2. unconditionally for all bounded connected origin-symmetric Lipschitz domains (`neumannEigenvalue_isoperimetric_gauss_of_isBounded`), via the Gaussian Rellich–Kondrachov compactness theorem `isCompactOperator_valueL_of_isBounded`.

Note that equation `(1.1)` (`main.tex`, lines 177–181 and 232–233) and equation `(1.2)` (`main.tex`, lines 185–190) are background prose discussing Ashbaugh–Benguria's conjecture and prior Euclidean/hyperbolic results rather than claims proved in this paper.

## Mathematical Overview and Module Map

All declarations reside in `namespace Papers.arxiv_2503_15813` and are re-exported by `Papers/arxiv_2503_15813.lean`:

| Module | Contents and Key Declarations |
|:--- |:--- |
| `GaussianSobolev.lean` | Standard Gaussian measure `gaussianMeasure m` on `EuclideanSpace ℝ (Fin m)`, weighted Sobolev space `GaussianH1 m Ω`, constancy of zero-weak-gradient functions on connected domains (`GaussianH1.exists_value_ae_eq_const_of_gradient_eq_zero`), Gaussian Rellich–Kondrachov compactness (`isCompactOperator_valueL_of_isBounded`), and topological regularity $\mathrm{interior}(\overline{\Omega}) = \Omega$ on Lipschitz domains (`interior_closure_eq_of_isLipschitzDomain`). |
| `RadialBallODE.lean` | Radial ball ODE `(2.2)`, Rayleigh identity `(2.3)` (`integral_radialBallEigenfun_energy_eq`, `radialBallEig_eq_rayleigh`), variational characterization `(2.4)` (`radialBallEig_eq_sInf_rayleigh`, `radialBallEig_mul_le_rayleigh`), Lemma 2.1 (`radialBallEig_strictAntiOn`), Lemma 2.2 (`one_lt_radialBallEig`), normalized profile bounds (`deriv_radialBallEigenfun_pos`, `deriv_radialBallEigenfun_sub_div_neg`), and extended radial profiles `radialExtension`, `radialExtensionDeriv`, and `radialDivExtension`. |
| `NeumannSpectrum.lean` | Weak Ornstein–Uhlenbeck Neumann eigenproblem `(1.3)` (`IsNeumannEigenpair`), Courant–Fischer eigenvalues `neumannEigenvalue m Ω k`, complete orthonormal eigenbases (`exists_neumannEigenbasis_of_isCompactOperator`, `exists_neumannEigenbasis_of_isBounded`), strict positivity $\mu_1(\Omega) > 0$ (`neumannEigenvalue_one_pos_of_isCompactOperator`, `neumannEigenvalue_one_pos_of_isBounded`), and variational characterizations `(1.4)` / `(3.1)` (`neumannEigenvalue_eq_sInf_ortho`, `neumannEigenvalue_one_eq_sInf_meanZero`). |
| `TrialFunctions.lean` | Density of smooth global test functions in `GaussianH1 m Ω` on bounded Lipschitz domains (`denseRange_restrictTestFunction_of_isBounded`), trial functions $v_a(x) = G(\|x\|)\,\langle a, x \rangle / \|x\|$ (`trialGaussianH1`), orthogonal gradient norm identity `norm_sq_trialGradVal_eq`, and Gaussian orthogonal symmetry helpers. |
| `GaussianSymmetrization.lean` | Polar formula for `gaussianMeasure m (ball 0 R)`, unique equal-Gaussian-volume ball radius (`existsUnique_ball_radius_gaussianMeasure_eq`), Lemma 3.1 (`gaussian_symmetrization_antitone`, `gaussian_symmetrization_monotone`), directional radial-derivative bound `(3.5)` (`setIntegral_radialExtensionDeriv_sq_inner_le`), null-difference characterization (`gaussianMeasure_ball_diff_eq_zero_of_orthonormalBasis_sum_eq`), and Lipschitz equality rigidity (`eq_ball_of_gaussianMeasure_eq_of_diff_eq_zero`). |
| `UnboundedCounterexample.lean` | Explicit planar unbounded connected origin-symmetric Lipschitz domain `beadedStripDomain` with $0 < \gamma_2(\Omega) < 1$, non-compact `GaussianH1.valueL 2 beadedStripDomain`, and `neumannEigenvalue 2 beadedStripDomain k = 0` for all $k \in \mathbb{N}$ (`exists_unbounded_lipschitz_counterexample`). |
| `BallRadialGap.lean` | Trial-subspace upper bound $\mu_m(B_R) \le \mu_1^{\mathrm{ODE}}(B_R)$ (`neumannEigenvalue_ball_le_radialBallEig`), trial Rayleigh identity `trial_ball_energy_and_norm_pos`, and Wronskian/Sturm–Picone second radial eigenvalue gap (`exists_second_radial_robin_gaussian_gap`). |
| `BallSpectrum.lean` | Spherical-harmonic lower bound $\mu_1^{\mathrm{ODE}}(B_R) \le \mu_1(B_R)$ (`radialBallEig_le_neumannEigenvalue_ball_one`), multiplicity-$m$ identification $\mu_1(B_R) = \dots = \mu_m(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$ (`neumannEigenvalue_ball_eq_radialBallEig`), radial variational characterization `(2.4)` (`neumannEigenvalue_ball_one_eq_sInf_radial`), weak Neumann eigenpairs (`isNeumannEigenpair_neumannEigenvalue_trialGaussianH1_ball`), and Lemmas 2.1, 2.2, and 2.3 directly on $\mu_1(B_R)$ (`neumannEigenvalue_ball_strictAntiOn`, `one_lt_neumannEigenvalue_ball`, `exists_pos_mul_radialBallEigenfun_of_isWeightedRadialSol_ball`, `deriv_pos_and_sub_div_nonpos_of_isWeightedRadialSol_ball`). |
| `MainTheorem.lean` | Paper display norm `gaussianH1PaperNorm` and Hilbert-norm equivalence, origin-symmetric mean-zero property `inner_value_trial_const_one_eq_zero_of_symm`, QR / triangular orthogonalization `(3.2)` (`exists_orthonormalBasis_trial_orthogonal`), inequalities `(3.3)`–`(3.10)`, Theorem 1.1 (`neumannEigenvalue_isoperimetric_gauss`, `neumannEigenvalue_isoperimetric_gauss_of_isBounded`), Gaussian Szegő–Weinberger corollary (`neumannEigenvalue_one_le_ball`, `neumannEigenvalue_one_le_ball_of_isBounded`), and strict-inequality witness on `openUnitHypercube m` (`exists_strict_isoperimetric_hypercube`). |

## Formalization Notes

Source paper: Yi Gao and Kui Wang, *"An isoperimetric inequality for lower order Neumann eigenvalues in Gauss space"*, `arXiv:2503.15813` (`2026-01-22`, `main.tex`).

### 1. Compactness of the Gaussian Sobolev Embedding on Unbounded Lipschitz Domains

- **Source location**: `main.tex` (`arXiv:2503.15813`), Section 1, lines 206–213 (discrete spectrum $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \mu_2(\Omega) \le \cdots \to +\infty$ via compact self-adjoint spectral theory) and Theorem 1.1 (`\label{thm 1}`, lines 215–225, *"Let $\Omega \subset \mathbb{R}^m$ be a Lipschitz domain (possibly unbounded) symmetric about the origin..."*).
- **Mathematical analysis**: While the Gaussian Sobolev embedding $H^1(\mathbb{R}^m, d\gamma_m) \hookrightarrow L^2(\mathbb{R}^m, d\gamma_m)$ is compact on $\mathbb{R}^m$, compactness of $H^1(\Omega, d\gamma_m) \hookrightarrow L^2(\Omega, d\gamma_m)$ does not hold automatically on every unbounded connected origin-symmetric Lipschitz domain $\Omega \subset \mathbb{R}^m$ with $0 < \gamma_m(\Omega) < 1$ (see e.g. F. Chiacchio and G. Di Blasio, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* **29** (2012), no. 2, 199–216, `[CB12]`, where compact-embedding / regularity hypotheses are imposed for unbounded Gaussian domains). When narrow necks pinch exponentially faster than the Gaussian density decays along an unbounded axis, a sequence of unit-norm $H^1(\Omega, d\gamma_m)$ functions supported in distant chambers can have arbitrarily small Dirichlet energy, so the embedding fails to be compact and the Courant–Fischer variational eigenvalues collapse to zero.
- **Formalized counterexample**: In `Papers/arxiv_2503_15813/UnboundedCounterexample.lean` (under standard Lean axioms), `beadedStripDomain` defines an explicit planar open domain
  $$\Omega = \{(x, y) \in \mathbb{R}^2 : |y| < w(x)\} \subset \mathbb{R}^2$$
  and `exists_unbounded_lipschitz_counterexample` proves that $\Omega$ is nonempty, connected (`IsPreconnected`), origin-symmetric (`∀ x ∈ Ω, -x ∈ Ω`), a Lipschitz domain (`Set.IsLipschitzDomain`), and unbounded, with $0 < \gamma_2(\Omega) < 1$, yet:
  1. `¬ IsCompactOperator (GaussianH1.valueL 2 beadedStripDomain)`, and
  2. `neumannEigenvalue 2 beadedStripDomain k = 0` for all $k \in \mathbb{N}$ (in particular $\mu_1(\Omega) = 0$, violating $0 < \mu_1(\Omega)$ and $\mu_k(\Omega) \to +\infty$).
- **Sharp formalized statements**:
  1. `exists_neumannEigenbasis_of_isCompactOperator`, `neumannEigenvalue_one_pos_of_isCompactOperator` (`NeumannSpectrum.lean`), and `neumannEigenvalue_isoperimetric_gauss` (`MainTheorem.lean`) establish discrete spectrum, $\mu_1(\Omega) > 0$, inequality `(1.5)`, and equality rigidity $\Omega = B_R$ for all (bounded or unbounded) connected origin-symmetric Lipschitz domains satisfying `IsCompactOperator (GaussianH1.valueL m Ω)`.
  2. `isCompactOperator_valueL_of_isBounded` (`GaussianSobolev.lean`), `exists_neumannEigenbasis_of_isBounded` (`NeumannSpectrum.lean`), and `neumannEigenvalue_isoperimetric_gauss_of_isBounded` (`MainTheorem.lean`) establish the same conclusions unconditionally for all bounded connected origin-symmetric Lipschitz domains in $\mathbb{R}^m$.

## Source & Attribution

- **Title**: *An isoperimetric inequality for lower order Neumann eigenvalues in Gauss space*
- **Author(s)**: Yi Gao, Kui Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.15813 (`arXiv:2503.15813v5`); arXiv math.SP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
