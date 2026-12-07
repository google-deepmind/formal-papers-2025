# A Riemannian Viewpoint on the Amari–Čencov $\alpha$-Connections and Proudman–Johnson Equations (`arXiv:2508.00371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Bauer, Alice Le Brigant, and Cy Maor, *A Riemannian viewpoint on the Amari–Čencov $\alpha$-connections and Proudman–Johnson equations* (`arXiv:2508.00371v1`, `alpha_v2.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

This file records discrepancies identified during formalization of Martin Bauer, Alice Le Brigant, and Cy Maor, *A Riemannian viewpoint on the Amari–Čencov $\alpha$-connections and Proudman–Johnson equations* (`arXiv:2508.00371v1`, `alpha_v2.tex`), together with compiling Lean 4 counterexamples and amended statements proved under standard Lean axioms.

1. **Missing $(1-\alpha)/2$ prefactor in explicit $\mathrm{Dens}_+(M)$ geodesic formula (Section 2.3, Lemma 2.3(f), lines 305–311, and Section 3.1, Corollary 3.6, lines 532–534).**
   - *Compiled statement*: For $\alpha \neq 1$, the geodesic with $\mu(0) = \mu_0$ and $\dot{\mu}(0) = a$ is written as
     $$\mu(t) = \left(\left(\frac{\mu_0}{\lambda}\right)^{\frac{1-\alpha}{2}} + t \left(\frac{\mu_0}{\lambda}\right)^{-\frac{1+\alpha}{2}} \frac{a}{\lambda}\right)^{\frac{2}{1-\alpha}} \lambda$$
     (with $\mu$ in place of $\mu_0$ inside the second term in Lemma 2.3(f)).
   - *Discrepancy*: Differentiating at $t = 0$ brings down the exponent $\frac{2}{1-\alpha}$, giving initial velocity $\frac{2}{1-\alpha} a$ instead of $a$ unless $\alpha = -1$. In `PositiveDensitiesGeodesics.lean`, `erratum_lemma2_3f_cor3_6_missing_prefactor_addCircle` exhibits a counterexample on `AddCircle (1 : ℝ)` at $\alpha = 0$ with $\lambda = \mu_0 = a = \mathrm{d}t$, where the unscaled curve has initial velocity $2a \neq a$.
   - *Repair*: Pulling back the straight line $\Phi_\alpha(\mu_0) + t\, T_{\mu_0}\Phi_\alpha(a)$ via $\Phi_\alpha^{-1}$ inserts the factor $\frac{1-\alpha}{2}$:
     $$\mu(t) = \left(\left(\frac{\mu_0}{\lambda}\right)^{\frac{1-\alpha}{2}} + t \frac{1-\alpha}{2} \left(\frac{\mu_0}{\lambda}\right)^{-\frac{1+\alpha}{2}} \frac{a}{\lambda}\right)^{\frac{2}{1-\alpha}} \lambda,$$
     formalized as `densAlphaGeodesicNeOne` and verified in `isDensAlphaGeodesic_densAlphaGeodesicNeOne` and `eq_densAlphaGeodesicNeOne_of_isDensAlphaGeodesic`.

2. **Missing $\log(\mu_0/\lambda)$ term in the $\alpha = 1$ geodesic formula (Section 3.1, Corollary 3.6, lines 527–531).**
   - *Compiled statement*: For $\alpha = 1$, the displayed formula reads
     $$\mu(t) = \exp\!\left(t \left(\frac{\mu_0}{\lambda}\right)^{-1} \frac{a}{\lambda}\right) \lambda.$$
   - *Discrepancy*: At $t = 0$ this evaluates to $\lambda$ rather than $\mu_0$ whenever $\mu_0 \neq \lambda$ (the initial-point term was commented out in `alpha_v2.tex`, line 528). In `PositiveDensitiesGeodesics.lean`, `erratum_cor3_6_alpha_one_missing_log_addCircle` verifies this on `AddCircle (1 : ℝ)` with $\mu_0 = 2\lambda$.
   - *Repair*: Including $\log(\mu_0/\lambda)$ yields $\mu(t) = \exp\!\bigl(\log(\mu_0/\lambda) + t\,a/\mu_0\bigr)\lambda = \exp(t\,a/\mu_0)\mu_0$, formalized as `densAlphaGeodesicOne` (`isDensAlphaGeodesic_densAlphaGeodesicOne`, `eq_densAlphaGeodesicOne_of_isDensAlphaGeodesic`).

3. **Sign reversal in the forward-time completeness criterion for $\alpha > 1$ (Section 3.1, Corollary 3.6, line 536).**
   - *Compiled statement*: "For $\alpha \neq 1$ the geodesic $\mu(t)$ exists for all time $t$, i.e., $T = \infty$, if and only if $\frac{a}{\lambda}(x) \geq 0$ for all $x \in M$."
   - *Discrepancy*: Because the linear term in the repaired geodesic carries the factor $\frac{1-\alpha}{2}$, positivity for all $t \geq 0$ holds if and only if $(1 - \alpha)\frac{a}{\lambda}(x) \geq 0$ for all $x \in M$. For $\alpha > 1$, this condition is $\frac{a}{\lambda}(x) \leq 0$ rather than $\geq 0$. In `PositiveDensitiesGeodesics.lean`, `erratum_cor3_6_gt_one_blowup_addCircle` shows on `AddCircle (1 : ℝ)` at $\alpha = 2 > 1$ with $\lambda = \mu_0 = \mathrm{d}t$ that $a = \mathrm{d}t$ ($a/\lambda = 1 \geq 0$) blows up before $t = 2$, whereas $a' = -\mathrm{d}t$ ($a'/\lambda = -1 \leq 0$) exists on $[0, \infty)$.
   - *Repair*: `Ici_subset_densAlphaGeoDom_iff` proves $[0, \infty) \subseteq \mathrm{dom}(\mu) \iff \forall x \in M,\; 0 \leq (1-\alpha)\frac{a}{\lambda}(x)$, specializing to $\frac{a}{\lambda} \geq 0$ for $\alpha < 1$ (`Ici_subset_densAlphaGeoDom_iff_of_lt_one`) and $\frac{a}{\lambda} \leq 0$ for $\alpha > 1$ (`Ici_subset_densAlphaGeoDom_iff_of_one_lt`). Geodesic incompleteness for all $\alpha \neq 1$ remains valid (`not_geodesic_complete_densAlphaConn_of_ne_one`).

4. **Pushforward vs. pullback density map in the $\dot{H}^1$ pullback lemma (Section 3.2, lines 584 and 593–605).**
   - *Compiled statement*: The map $\Theta : \widetilde{\mathrm{Diff}}(\mathbb{R}) \to \widetilde{\mathrm{Dens}}_+(\mathbb{R})$ is written as $\varphi \mapsto \varphi_* \mathrm{d}x$ with $\Theta^* G^\alpha = G^{\alpha\dot{H}^1}$.
   - *Discrepancy*: Under the measure pushforward $\varphi_* \mathrm{d}x = (\varphi_x \circ \varphi^{-1})^{-1} \mathrm{d}x$ (`thetaPushforward`), the variation along $u \circ \varphi$ carries an extra advection derivative of the base density and fails to match $G^{\alpha\dot{H}^1}_\varphi$ even at $\alpha = 0$, as verified by `exists_pushforward_pullback_alphaZero_ne` in `ProudmanJohnson.lean`.
   - *Repair*: Using the pullback density $\Theta(\varphi) = \varphi^* \mathrm{d}x = \varphi_x\,\mathrm{d}x$ (`thetaPullback`), $\Theta$ is a bijection onto $\widetilde{\mathrm{Dens}}_+(\mathbb{R})$ whose pullback of $G^\alpha$ equals $G^{\alpha\dot{H}^1}$ for all $\alpha \in \mathbb{R}$ (`alphaDotH1Metric_eq_pullback`).

5. **Uncancelled footpoint prefactor in the pullback connection formula (Section 4.2, Proposition 4.8, lines 898–903).**
   - *Compiled statement*: The proposition displays
     $$\Phi_\alpha^* \tilde{\nabla}^\alpha|_\mu = \mathrm{sgn}(1-\alpha)\left(\frac{\mu}{\lambda}\right)^{-\frac{1+\alpha}{2}} \overline{\nabla}^{(\alpha)}|_\mu.$$
   - *Discrepancy*: For smooth tangent vector fields $a, b$ on $\mathrm{Prob}(M)$, pushing forward via $d\Phi_\alpha$ yields $(\tilde{\nabla}^\alpha_{d\Phi_\alpha(a)} d\Phi_\alpha(b))_{\Phi_\alpha(\mu)} = (d\Phi_\alpha)_\mu(\overline{\nabla}^{(\alpha)}_a b|_\mu)$ (`probSphereConn_pushforward`), where $(d\Phi_\alpha)_\mu$ multiplies by $\mathrm{sgn}(1-\alpha)(\mu/\lambda)^{-(1+\alpha)/2}$. Applying $(d\Phi_\alpha)_\mu^{-1}$ to obtain the pullback connection on $\mathrm{Prob}(M)$ cancels this factor, giving $\Phi_\alpha^* \tilde{\nabla}^\alpha = \overline{\nabla}^{(\alpha)}$ identically. Keeping the uncancelled factor produces a form that need not integrate to zero and differs from $\Phi_\alpha^* \tilde{\nabla}^\alpha$ for non-constant $\mu$, as verified on `AddCircle (1 : ℝ)` at $\alpha = 0$ in `probPullbackSphereConn_ne_prefactor_addCircle` (`ProbGeodesicsEquiv.lean`).
   - *Repair*: `probSphereConn_pushforward` and `probPullbackSphereConn_eq_probAlphaConn` (`ProbGeodesics.lean`) establish the exact pushforward and pullback identities; the geodesic equivalence conclusion holds unchanged (`isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex`).

## Source & Attribution

- **Title**: *A Riemannian viewpoint on the Amari-Čencov $\alpha$-connections and Proudman-Johnson equations*
- **Author(s)**: Martin Bauer, Alice Le Brigant, Cy Maor
- **Copyright**: Copyright © 2025 Martin Bauer, Alice Le Brigant, Cy Maor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00371 (`arXiv:2508.00371v1`, `alpha_v2.tex`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every compiled definition, lemma, proposition, theorem, corollary, example, and mathematical remark in `alpha_v2.tex` (`arXiv:2508.00371v1`, Sections 2–4) is formalized inside `namespace Papers.arxiv_2508_00371` and exported via `Papers/arxiv_2508_00371.lean` under standard Lean axioms. Paper-independent smooth positive-density and Fisher–Rao manifold carriers live in `PaperLib.Geometry.Manifold.PositiveDensity` and `PaperLib.Geometry.Manifold.FisherRao`.

All verified formalization notes (with compiling `AddCircle (1 : ℝ)` or $\mathbb{R}$-diffeomorphism counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

### Shared Geometry Carriers (`PaperLib/Geometry/Manifold/`)
- `PositiveDensity.lean`: smooth positive top-form densities `PositiveDensity`, probability densities `ProbabilityDensity`, tangent hyperplane `IsProbTangent`, smooth real power/log/exp, Radon–Nikodym ratio `smoothTopFormRatio`, parametric differentiation under `integralTopForm`, disjoint smooth bumps, and canonical Haar density on `AddCircle (1 : ℝ)`.
- `FisherRao.lean`: diffeomorphism pushforward `mpushforward`, volume-preserving predicate `IsVolumePreserving`, radial chart diffeomorphism perturbation `exists_radial_chart_diffeomorph`, and classical Fisher–Rao metric `fisherRaoMetric`.

### Paper Formalization (`Papers/arxiv_2508_00371/`)
- `Calculus.lean`: intrinsic directional calculus on $\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$ (`densRay`, `probRay`, `densPlane`, `probPlane`, `HasSmoothFormDerivAt`, `densDirDeriv`, `probDirDeriv`, `mixed_partial_eq_of_contDiffAt`, `densLieBracket`, `probLieBracket`).
- `Defs.lean`: Definitions 2.1, 2.2, 2.4, and 3.1 (`densAlphaConn`, `probAlphaConn`, `alphaDivergence`, `lpFisherRaoFinsler`, `alphaFisherRaoMetric`), curve jets, geodesic predicates, Riemannian metric / Levi-Civita predicates, and curvature tensors.
- `AlphaConnections.lean`: Section 2.3 Lemma 2.3(a)–(e) (`densAlphaConn_mpushforward`, `isDensTorsionFree_densAlphaConn`, `hasDerivAt_fisherRaoMetric_densAlphaConn_dual`, `hasDerivAt_alphaDivVarMuNu_diag`, `lpFisherRaoFinsler_*`, `densPsiMap`).
- `PositiveDensities.lean`: Section 3.1 Remark 3.2 (`alphaFisherRaoMetric_mpushforward_iff`), Theorem 3.3 (`isDensLeviCivita_alphaFisherRao_densAlphaConn`, `eq_densAlphaConn_of_isDensLeviCivita`), Corollary 3.4 (`alphaFisherRaoMetric_energy_const_of_isDensAlphaGeodesic`), and Theorem 3.5 (`densPhiAlpha`, `l2Metric_densPhiAlphaDeriv_eq_alphaFisherRaoMetric`, `range_densPhiAlpha_*`, `densCurvature_alphaFisherRao_eq_zero`).
- `PositiveDensitiesGeodesics.lean`: Section 2.3 Lemma 2.3(f) & Section 3.1 Corollary 3.6 (`densAlphaGeodesicOne`, `densAlphaGeodesicNeOne`, `Ici_subset_densAlphaGeoDom_iff`, `not_geodesic_complete_densAlphaConn_of_ne_one`, and three `AddCircle (1 : ℝ)` formalization notes counterexamples).
- `ProbAlphaConnections.lean`: Section 2.4 Lemma 2.5(a)–(e) (`probAlphaConn_mpushforward`, `probAlphaConn_torsionFree`, `hasDerivAt_fisherRaoMetric_probAlphaConn_dual`, `eguchi_probAlphaConn_of_alphaDivergence`, `probOrthProjZero_densAlphaConn_eq_probAlphaConn`) and Remark 2.6 (`lpFisherRaoFinsler_zero_const_of_isProbAlphaGeodesic`, `not_const_lpFisherRaoFinsler_probAlphaGeodesic_addCircle`).
- `ProudmanJohnsonDefs.lean` & `ProudmanJohnson.lean`: Section 3.2 (`MemSobolevInftyOne`, `ShiftedDiffeomorphR`, `ShiftedDiffLieAlgebra`, `ShiftedDensityR`, Definition 3.7 `alphaDotH1Metric` & `alphaDotH1Metric_rightInvariant_iff`, Lemma 3.8 `thetaPullback` & `alphaDotH1Metric_eq_pullback` + pushforward counterexample `exists_pushforward_pullback_alphaZero_ne`, Theorem 3.9 `isAlphaDotH1Geodesic_iff_isGenProudmanJohnsonSol` & `isGloballyWellPosedGPJ_iff_eq_one`).
- `ProbCurvatureBase.lean`, `ProbCurvatureVecFields.lean`, & `ProbCurvature.lean`: Section 4.1 Lemma 4.1 (`probInducedAlphaFRConn`, `probInducedAlphaFRConn_eq_probAlphaConn_iff`), Lemma 4.4 (`probCurvature_probAlphaConn`), and Remark 4.5 (`probCurvature_probAlphaConn_pm_one`, `probCurvature_probAlphaConn_neg`, `fisherRaoMetric_probCurvature_zero_eq_quarter`).
- `ProbMetricity.lean`, `ProbMetricityOne.lean`, & `ProbMetricityNonmetric.lean`: Section 4.1 existence of densities (`exists_positiveDensity`, `exists_probabilityDensity`), adapted metric $\tilde{G}^1$ (`isProbLeviCivita_probTildeG1Metric_probAlphaConn_one`), Remark 4.3 (`probTildePhi1`, `probTildePhi1Equiv`, `l2Metric_probTildePhi1Deriv_eq_probTildeG1Metric`, `probExpGeodesicOne`, `existsUnique_probAlphaGeodesic_one_ivp`, `existsUnique_probAlphaGeodesic_one_bvp`), and Theorem 4.2 (`alpha_nonmetric_compatible_iff`, `alpha_nonmetric_iff`, `alpha_metric_witnesses`).
- `ProbGeodesics.lean`, `ProbGeodesicsEquiv.lean`, `ProbGeodesicsComplete.lean`, `ProbGeodesicsBlowup.lean`, & `ProbGeodesicsConvex.lean`: Section 4.2 Lemma 4.6 (`ProbSphereAlpha`, `probPhiAlphaEquiv`, `probPhiAlphaTangentEquiv`), Definition 4.7 (`probRadialProj`, `probSphereConn`), Proposition 4.8 (`probSphereConn_pushforward`, `probPullbackSphereConn_eq_probAlphaConn`, `probPullbackSphereConn_ne_prefactor_addCircle`, `isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex`), Theorem 4.9 (`IsTauODE`, `isProbSphereGeodesic_of_isTauODE`, `existsUnique_probSphereGeodesic_ivp`, `existsUnique_probSphereGeodesic_bvp`), Corollary 4.10 (`existsUnique_probAlphaGeodesic_ivp`, `existsUnique_probAlphaGeodesic_bvp`, `addCircle_joint_main_witness`), and Remark 4.11 (`tauODE_alt`, `tauODE_holder_lower_bound`, `tau_gt_id_and_finite_time_blowup_prob`).
- `FiniteDimensional.lean`, `ExponentialFamily.lean`, & `GaussianFamily.lean`: Section 4.3 parametric Fisher–Rao metric and $\alpha$-connections (Definition 4.12), Example 4.13 (`locationDensity`, `isLeviCivitaCoord_locationAlphaMetric`, `gumbelDensity`), Definition 4.14 & Lemma 4.15 (`expFamilyDensity`, `paramFisherRao_expFamily`, `paramAlphaChristoffelFirst_expFamily`, `coordCurvature_expFamily`), Proposition 4.16 (`exists_isLeviCivitaCoord_expFamily_two_iff`), and the unconditional 1D normal exponential family witness (`exists_isLeviCivitaCoord_gaussianNat_iff`).

## Building

```bash
lake build
```
