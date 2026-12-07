# Formalization of `arXiv:2508.20079`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> **On the Maximal Gaussian Perimeter of Convex Sets, Revisited**
> Shivam Nadimpalli and Caleb Pascale (`arXiv:2508.20079`, 2025-08-27)

## Formalization Notes

1. **Subsection 3.2, uniform shell-ratio equation for $G$ (`nazarov-revisited.tex`, lines 379–382)**
   - **Original claim**: With $r = n^{1/4}$, $t = n^{1/4}$, $A := \{x \in \mathbb{R}^n : \sqrt{n} - t \le \|x\| \le \sqrt{n} + t\}$, and
     $$G(x) := \frac{\tau_n \|x\|}{r(n-3)} \exp\left(-\frac{r^2 (n-3)}{2 \|x\|^2}\right),$$
     the text claims that for $x \in A$,
     $$\frac{G(x)}{\inf_{y \in A} G(y)} = 1 + o(1)\,.$$
   - **Mathematical issue**: On the shell $A$ of radius width $t = n^{1/4}$ (and likewise for any $t = \omega(1)$), the exponent $\frac{r^2 (n - 3)}{2 \|x\|^2} = \frac{\sqrt{n}(n - 3)}{2 \|x\|^2}$ varies by $\Theta(n^{1/4})$ across $A$. Comparing the outer and inner spheres $\|x_+\| = \sqrt{n} + n^{1/4}$ and $\|x_-\| = \sqrt{n} - n^{1/4}$ gives
     $$\frac{G(x_+)}{G(x_-)} = \frac{\sqrt{n} + n^{1/4}}{\sqrt{n} - n^{1/4}} \exp\left(\frac{2 n^{5/4}(n - 3)}{(n - \sqrt{n})^2}\right) \ge \exp\left(\Omega(n^{1/4})\right) \xrightarrow{n \to \infty} +\infty\,.$$
     Consequently, neither `G(x) / inf_{y ∈ A} G(y) = 1 + o(1)` nor boundedness of `G(x) / inf_{y ∈ A} G(y)` holds uniformly on $A$ (and substituting $s \cdot \inf_{y \in A} F(y) = c_1$ with that uniform-ratio step in the shell integral lower bound does not hold as written on $A$).
   - **Lean counterexample**: Proved in [NazarovAsymptotics.lean](Papers/arxiv_2508_20079/NazarovAsymptotics.lean):
     - `Papers.arxiv_2508_20079.tendsto_nazarovG_shell_ratio_atTop`: the boundary ratio $G(x_+) / G(x_-)$ diverges to $+\infty$ as $n \to \infty$.
     - `Papers.arxiv_2508_20079.not_eventually_nazarovG_le_mul_sInf_nazarovG`: for every constant $C > 0$, it is false that eventually $G(x) \le C \inf_{y \in A} G(y)$ for all $x \in A$.
   - **Formalization**: Both the expected-influence lower bound $\mathbb{E}[\mathbf{TInf}[\mathrm{Naz}(r_n, s_n)]] \ge e^{-5/4}\sqrt{n}$ and Nazarov's theorem remain completely true and are proved unconditionally under standard Lean axioms by avoiding the supremum-over-$A$ decoupling:
     1. Restricting to constant-width shells `nazarovThinShell n δ = {x | √n - δ ≤ ‖x‖ ∧ ‖x‖ ≤ √n + δ}` gives uniform control `eventually_nazarovG_thinShell_le` and a positive constant lower bound `eventually_nazarovExpectedInfluenceRHS_pos_const_ge` ([NazarovAsymptotics.lean](Papers/arxiv_2508_20079/NazarovAsymptotics.lean)).
     2. Analyzing the integrand point-by-point as a function of the standardized radial statistic $z = (\|x\|^2 - n) / \sqrt{2n}$ via an FTC cap lower bound (`uniformSphereMeasure_inner_le_ge_sharp`), the standardized chi-squared CLT (`ProbabilityTheory.tendsto_chiSquaredMeasure_standardized`), and concave-exponent midpoint integration yields the full sharp constant $e^{-5/4}$ in `eventually_nazarovExpectedInfluenceRHS_sharp_ge` ([NazarovSharpAsymptotics.lean](Papers/arxiv_2508_20079/NazarovSharpAsymptotics.lean)) and `nazarov_theorem` ([NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean)).

## Source & Attribution

- **Title**: *On the Maximal Gaussian Perimeter of Convex Sets, Revisited*
- **Author(s)**: Shivam Nadimpalli, Caleb Pascale
- **Copyright**: Copyright © 2025 Shivam Nadimpalli, Caleb Pascale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20079v1 (`arXiv:2508.20079v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, propositions, lemmas, and main theorems of the paper—including Keith Ball's upper bound $\Gamma(n) \le 4 n^{1/4}$, Nazarov's lower bound $\liminf_{n \to \infty} \Gamma(n)/n^{1/4} \ge e^{-5/4}$, the Gaussian polytope warmup (expected convex influence, exponential bad-event decay, good-event surface-area upper bound, and $\Omega(n^{1/4})$ good polytope existence), total convex influence and Hermite bounds, and the inradius upper bounds and thin-slab counterexample—are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

One intermediate asymptotic ratio claim (`nazarov-revisited.tex`, lines 379–382) does not hold on the paper's $n^{1/4}$-wide shell; this is documented with a compiling counterexample and its unconditional adjusted formulation in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2508_20079.lean](Papers/arxiv_2508_20079/): top-level umbrella importing all nine modules.
- [GaussianTails.lean](Papers/arxiv_2508_20079/GaussianTails.lean): standard Gaussian density `stdGaussianDensity`, volume `gaussianVol`, two-sided univariate Mills-ratio bounds (`gaussianTail1D_le`, `gaussianTail1D_ge`), and sub-Gaussian norm concentration (`stdGaussian_norm_sub_sqrt_ge_le`).
- [SphericalCap.lean](Papers/arxiv_2508_20079/SphericalCap.lean): normalization constant $\tau_n$ (`sphereCapNormConst`), exact spherical cap integral (`uniformSphereMeasure_inner_le_eq`), radial derivative formula, Gautschi bounds (`sphereCapNormConst_le`, `sqrt_sub_two_div_two_pi_le_sphereCapNormConst`), and cap tail estimate (`uniformSphereMeasure_inner_le_ge`).
- [HermiteAnalysis.lean](Papers/arxiv_2508_20079/HermiteAnalysis.lean): multivariate Hermite orthonormal basis (`hermitePoly`, `gaussianHermiteHilbertBasis`), degree-2 formula (`hermitePoly1D_two`, `hermitePoly_single`), Parseval identity (`hermite_parseval`), and expectation/variance formulas (`integral_eq_hermiteCoeff_zero`, `variance_eq_tsum_hermiteCoeff_sq`).
- [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean): Gaussian surface area `gaussianSurfaceArea`, extremal quantity $\Gamma(n)$ (`maxConvexGSA`), total convex influence `totalConvexInfluence`, volume and surface integral identities (`totalConvexInfluence_convex_eq_setIntegral`, `totalConvexInfluence_eq_surfaceIntegral`), Hermite/Parseval bounds (`totalConvexInfluence_le_sqrt_two_mul_sum_sq`, `totalConvexInfluence_le_sqrt_two_mul_dim`), inradius bounds (`inradius_mul_gaussianSurfaceArea_le_totalConvexInfluence`, `gaussianSurfaceArea_le_deg2_hermite`, `gaussianSurfaceArea_le_variance`), and the 1D thin-slab counterexample (`thinSlab_variance_ratio_tendsto_atTop`).
- [NazarovAsymptotics.lean](Papers/arxiv_2508_20079/NazarovAsymptotics.lean): shell $A_n$ (`nazarovShell`), ratio estimate (`eventually_nazarovF_div_nazarovG_ge`), divergence refuting the $n^{1/4}$-wide shell ratio claim (`tendsto_nazarovG_shell_ratio_atTop`, `not_eventually_nazarovG_le_mul_sInf_nazarovG`), and constant-width shell repair (`nazarovThinShell`, `eventually_nazarovExpectedInfluenceRHS_pos_const_ge`).
- [NazarovConstruction.lean](Papers/arxiv_2508_20079/NazarovConstruction.lean): Gaussian polytope $\mathrm{Naz}'(w, s)$ (`gaussianPolytope`, `integral_totalConvexInfluence_gaussianPolytope`, `gaussianPolytope_good_event_ge`, `totalConvexInfluence_gaussianPolytope_le`), spherical polytope $\mathrm{Naz}(r, s)$ (`nazarovPolytope`, `totalConvexInfluence_nazarovPolytope_eq`, `integral_totalConvexInfluence_nazarovPolytope_eq_expectation`), and probabilistic extraction (`exists_nazarovPolytope_gaussianSurfaceArea_ge_of_expectation_ge`).
- [BallBound.lean](Papers/arxiv_2508_20079/BallBound.lean): complete proof of Ball's theorem (`convex_gaussianSurfaceArea_le_four_mul`, `maxConvexGSA_le_four_mul`) via mollified distance functions, convex signed-distance Laplacian positivity, and the divergence theorem.
- [NazarovSharpAsymptotics.lean](Papers/arxiv_2508_20079/NazarovSharpAsymptotics.lean): sharp FTC spherical cap tail bound (`uniformSphereMeasure_inner_le_ge_sharp`), standardized chi-squared CLT convergence, and certified 14-interval lower bound proving `eventually_nazarovExpectedInfluenceRHS_sharp_ge`.
- [NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean): capstone statements `ball_theorem`, `nazarov_theorem`, `nazarov_theorem_ereal`, `maxConvexGSA_pos_const_liminf`, `liminf_maxConvexGSA_div_le_four`, `abs_totalConvexInfluence_le_sqrt_two_mul_dim`, and the full Gaussian polytope warmup (`gaussianPolytope_integral_good_bad_le`, `gaussianPolytope_expected_influence_ge`, `gaussianPolytope_bad_event_exp_decay`, `gaussianPolytope_good_event_gsa_bound`, `exists_good_gaussianPolytope_gaussianSurfaceArea_ge`).

## Paper-to-Lean Correspondence

| Paper Reference | Formalized Declaration | Module |
| --- | --- | --- |
| Definition of $\mathrm{GSA}(K)$ and $\Gamma(n)$ (Section 1) | `gaussianSurfaceArea`, `maxConvexGSA` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean) |
| Keith Ball's upper bound $\Gamma(n) \le 4 n^{1/4}$ (Section 1) | `ball_theorem`, `maxConvexGSA_le_four_mul` | [BallBound.lean](Papers/arxiv_2508_20079/BallBound.lean), [NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean) |
| Nazarov's lower bound $\liminf \Gamma(n)/n^{1/4} \ge e^{-5/4}$ (Section 1) | `nazarov_theorem`, `nazarov_theorem_ereal` | [NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean) |
| Univariate standard Gaussian tail bounds (Section 2.1) | `gaussianTail1D_ge`, `gaussianTail1D_le` | [GaussianTails.lean](Papers/arxiv_2508_20079/GaussianTails.lean) |
| Sub-Gaussian norm concentration (Section 2.1) | `stdGaussian_norm_sub_sqrt_ge_le` | [GaussianTails.lean](Papers/arxiv_2508_20079/GaussianTails.lean) |
| Exact spherical cap integral formula (Section 2.1) | `uniformSphereMeasure_inner_le_eq` | [SphericalCap.lean](Papers/arxiv_2508_20079/SphericalCap.lean) |
| Normalization constant $\tau_n$ asymptotics (Section 2.1) | `sphereCapNormConst_le`, `sqrt_sub_two_div_two_pi_le_sphereCapNormConst` | [SphericalCap.lean](Papers/arxiv_2508_20079/SphericalCap.lean) |
| Gaussian-type spherical cap upper tail bound (Section 2.1) | `uniformSphereMeasure_inner_le_ge` | [SphericalCap.lean](Papers/arxiv_2508_20079/SphericalCap.lean) |
| Total convex influence $\mathbf{TInf}[K]$ (Section 2.2) | `totalConvexInfluence` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean) |
| Spectral / Gaussian volume-integral formula (Section 2.2) | `totalConvexInfluence_eq_setIntegral`, `totalConvexInfluence_convex_eq_setIntegral` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean) |
| Surface integral identity for $\mathbf{TInf}[K]$ (Section 2.2) | `totalConvexInfluence_eq_surfaceIntegral` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean) |
| Hermite degree-2 and $\sqrt{2n}$ upper bounds (Section 2.2) | `totalConvexInfluence_le_sqrt_two_mul_sum_sq`, `abs_totalConvexInfluence_le_sqrt_two_mul_dim` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean), [NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean) |
| Gaussian polytope warmup $\mathrm{Naz}'(w_n, s_n)$ (Section 3.1) | `gaussianPolytope`, `integral_totalConvexInfluence_gaussianPolytope`, `gaussianPolytope_good_event_ge`, `totalConvexInfluence_gaussianPolytope_le`, `gaussianPolytope_integral_good_bad_le`, `gaussianPolytope_expected_influence_ge`, `gaussianPolytope_bad_event_exp_decay`, `gaussianPolytope_good_event_gsa_bound`, `exists_good_gaussianPolytope_gaussianSurfaceArea_ge` | [NazarovConstruction.lean](Papers/arxiv_2508_20079/NazarovConstruction.lean), [NazarovMain.lean](Papers/arxiv_2508_20079/NazarovMain.lean) |
| Spherical polytope $\mathrm{Naz}(r, s)$ and $\mathbf{TInf} = r \cdot \mathrm{GSA}$ (Section 3.2) | `nazarovPolytope`, `totalConvexInfluence_nazarovPolytope_eq` | [NazarovConstruction.lean](Papers/arxiv_2508_20079/NazarovConstruction.lean) |
| Dilation-expectation influence identity (Section 3.2) | `integral_totalConvexInfluence_nazarovPolytope_eq_expectation` | [NazarovConstruction.lean](Papers/arxiv_2508_20079/NazarovConstruction.lean) |
| Shell ratio and sharp expected-influence lower bound (Section 3.2) | `eventually_nazarovF_div_nazarovG_ge`, `eventually_nazarovExpectedInfluenceRHS_sharp_ge` | [NazarovAsymptotics.lean](Papers/arxiv_2508_20079/NazarovAsymptotics.lean), [NazarovSharpAsymptotics.lean](Papers/arxiv_2508_20079/NazarovSharpAsymptotics.lean) |
| Inradius degree-2/variance bounds and 1D thin-slab example (Section 3.3) | `gaussianSurfaceArea_le_deg2_hermite`, `gaussianSurfaceArea_le_variance`, `thinSlab_variance_ratio_tendsto_atTop` | [ConvexInfluence.lean](Papers/arxiv_2508_20079/ConvexInfluence.lean) |
| Hermite orthonormal basis, $h_2$, Parseval, variance (Appendix A) | `hermitePoly`, `hermitePoly1D_two`, `hermite_parseval`, `variance_eq_tsum_hermiteCoeff_sq` | [HermiteAnalysis.lean](Papers/arxiv_2508_20079/HermiteAnalysis.lean) |
