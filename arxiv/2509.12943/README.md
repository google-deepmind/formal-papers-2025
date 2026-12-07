# Doubling Bifurcations of Invariant Closed Curves in 3D Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies encountered while formalizing Sayanho Biswas, Soumitro
Banerjee, Viktor Avrutin, and Iryna Sushko, *Doubling bifurcations of invariant closed curves in
3D maps*, `arXiv:2509.12943v1`, against `main.tex`.

### 1. Section 3.3 (`lines 372–385`): Even-Period Cycle Obstruction Under Loop Doubling

* **Source claim (`main.tex`, lines 372–385, Fig. 5(a))**:
  Section 3.3 ("A note on cycles of even period") asserts that for a resonant invariant closed
  curve containing a cycle of even period $p$, the doubling tangent eigenspace cannot have
  cylindrical topology and must be a Möbius strip, arguing that if the second iterate $f^2$ after
  a loop-doubling bifurcation had two disjoint ICCs each carrying an attracting $p$-cycle forming
  a $2p$-cycle for $f$, then iterates jumping between the two ICCs at each step would have to
  return to $x_0$ after $p$ steps ($x_0 = f^p(x_0)$) rather than $2p$.
* **Note**:
  When $p$ is even, alternating between two disjoint closed curves $\Gamma_0$ and $\Gamma_1$ at
  each application of $f$ places $f^p(x_0)$ back on the same curve $\Gamma_0$ as $x_0$
  (`isLoopDoubledPair_iterate_parity`), rather than forcing $f^p(x_0) = x_0$. Along $\Gamma_0$,
  $f^p$ can rotate by a half-turn (or generally return to another iterate in the $2p$-cycle on
  $\Gamma_0$), yielding a minimal-period-$2p$ cycle for $f$ and minimal-period-$p$ cycle for
  $f^2$ that alternates between $\Gamma_0$ and $\Gamma_1$.
* **Compiled counterexample**:
  * Abstract topological model (`EvenPeriod/CircleModel.lean`): `evenCycleCircleModel p` on
    `(AddCircle (1 : ℝ) × Fin 2)` swaps sheets while advancing the circle angle by $1/(2p)$,
    with `evenCycleCircleModel_minimalPeriod` ($= 2p$),
    `evenCycleCircleModel_iterate_two_minimalPeriod` ($= p$), and
    `evenCycleCircleModel_iterate_p_ne_self` ($f^p(\theta, 0) \neq (\theta, 0)$ for even $p \ge 2$).
  * Global $C^\infty$ 3D diffeomorphism (`EvenPeriod/SmoothDiffeo.lean`,
    `EvenPeriod/SmoothCounterexample.lean`): `loopDoubledEvenCycleMap` (for $p = 4$, $2p = 8$)
    is a globally bijective $C^\infty$ diffeomorphism of $\mathbb{R}^3$ (`contDiff_loopDoubledEvenCycleMap`,
    `bijective_loopDoubledEvenCycleMap`, `exists_smooth_inverse_loopDoubledEvenCycleMap`) with
    loop-doubled horizontal unit circles at $z = \pm 1$
    (`loopDoubledEvenCycleMap_isLoopDoubledPair`) and an attracting period-$8$ orbit at
    $(1, 0, 1)$ (`isDiscreteAttractingPt_loopDoubledEvenCycleMap_iterate_eight`,
    `loopDoubledEvenCycleMap_minimalPeriod`, `loopDoubledEvenCycleMap_iterate_two_minimalPeriod`,
    `loopDoubledEvenCycleMap_iterate_four`) satisfying $f^4(1, 0, 1) = (-1, 0, 1) \neq (1, 0, 1)$,
    refuting `PrintedEvenPeriodClaim` via `not_printedEvenPeriodClaim`.
* **Amended pre-bifurcation formulation (`EvenPeriod/LineBundleMonodromy.lean`)**:
  For an even-period cycle of period $p$ along a pre-bifurcation invariant circle with a
  *cylindrical* rank-1 doubling line bundle (`IsCylindricalDoubling c`), every continuous
  invertible-fiber linear bundle map covering a base map with $g^p(u_0) = u_0$ has strictly
  positive $p$-step fiber monodromy multiplier (`even_period_cylindrical_pos_monodromy`, hence
  $\neq -1$ by `even_period_cylindrical_monodromy_ne_neg_one`), whereas over the Möbius bundle
  `mobiusShiftBundleMap p` realizes exact $p$-step monodromy $-1$ (`even_period_mobius_neg_monodromy`).

### 2. Section 4.1 (`lines 422–429`, Eq. (1)): Printed Nonlinear Term in the 3D Mira Map

* **Source claim (`main.tex`, Eq. (1))**:
  The third equation of the Mira map is printed as
  $$z_{n+1} = b x_n + c y_n + a z_n - x_n^2.$$
* **Note**:
  The quadratic term $-x_n^2$ breaks invertibility for every parameter triple $(a, b, c)$, making
  the map non-injective with a singular Jacobian plane at $x_n = b/2$, whereas the Mira map used
  in Section 5.1–5.2 and the cited source Mira–Gardini–Barugola–Cathala (1996) uses $-y_n^2$:
  $$z_{n+1} = b x_n + c y_n + a z_n - y_n^2$$
  (`miraMap`, invertible with explicit smooth inverse `miraMapInv` for $b \neq 0$).
* **Compiled counterexample (`MiraMap.lean`)**:
  * `not_injective_miraMapPrinted`: for all $a, b, c \in \mathbb{R}$, `miraMapPrinted a b c` is
    not injective (`miraMapPrinted a 0 c ![1, 0, 0] = miraMapPrinted a 0 c ![-1, 0, 0]`, and
    for $b \neq 0$, `miraMapPrinted a b c ![0, 0, 0] = miraMapPrinted a b c ![b, 0, 0]`).
  * `det_jacobianMatrix_miraMapPrinted_singular`:
    $\det J_{\text{printed}}(b/2, y, z) = 0$ identically.
  * `miraMapPrinted_no_P5_near_miraA_P5`: at the Point A parameters
    $(a, b, c) = (-2.5, -0.85578, -2.45869)$, the fifth iterate of `miraMapPrinted` has no fixed
    point inside the radius-$10^{-3}$ ball around the certified period-$5$ node `miraA_P5X0`,
    whereas `miraMap` exhibits the certified period-$5$ node `miraA_P5` matching the paper's
    reported multipliers $(-0.99767964, 0.53415424, 0.86129688)$ (`miraA_P5_reported_multipliers`).

### 3. Section 4.2 (`lines 489–497`, Eq. (3)): Printed Sign in the Möbius Kamiyama Map

* **Source claim (`main.tex`, Eq. (3))**:
  The $y_{n+1}$ equation of the first Kamiyama map is printed as
  $$y_{n+1} = R \sin\theta \cdot x_n - R \cos\theta \cdot y_n - (R - 0.9)(x_n^2 + y_n^2).$$
* **Note**:
  The sign on $R \cos\theta \cdot y_n$ is printed as $-$ instead of $+$. With $-R \cos\theta \cdot y_n$,
  the planar $(x, y)$-linearization at the origin has trace $0$ and determinant $-R^2 \cos(2\theta)$
  (an improper reflection/saddle rather than a rotation dilation by angle $\theta$ generating a
  Neimark–Sacker torus at $R = 1, E = 0$), whereas the positive sign $+R \cos\theta \cdot y_n$
  (`kamiyamaMobiusMap`, matching Kamiyama et al. 2014) yields determinant $R^2$, trace $2R\cos\theta$,
  the Section 5.3 resonant length-doubling orbits, and the Section 5.4 quasiperiodic Möbius chain.
* **Compiled counterexample (`KamiyamaMobius/Map.lean`, `KamiyamaMobius/Orbits.lean`)**:
  * `trace_xyBlock_kamiyamaMobiusMapPrinted_zero` and
    `det_xyBlock_kamiyamaMobiusMapPrinted_zero`: the planar $(x, y)$ block at the origin has
    trace $0$ and determinant $-R^2 \cos(2\theta)$ (versus $2R\cos\theta$ and $R^2$ in
    `trace_xyBlock_kamiyamaMobiusMap_zero` and `det_xyBlock_kamiyamaMobiusMap_zero`).
  * `im_or_re_eq_zero_of_mem_spectrum_kamiyamaMobiusMapPrinted_zero_E_zero`: at $E = 0$, every
    eigenvalue at $0$ is purely real or purely imaginary (never $e^{\pm i\theta}$ for generic
    $\theta$), whereas `isDiscreteNonhyperbolicPt_kamiyamaMobiusMap_zero_one` has unit-modulus
    eigenvalue $\cos\theta + i\sin\theta$ at $(R, E) = (1, 0)$.
  * `kamiyamaMobiusMapPrinted_no_P5_near_kamiyamaMobA_P5`: at the Section 5.3 Point A parameters
    $(R, \theta, E) = (1.038, 76.12, -0.3)$, the fifth iterate of `kamiyamaMobiusMapPrinted` has
    no fixed point inside the radius-$10^{-2}$ ball around the certified period-$5$ stable node
    `kamiyamaMobA_P5X0`, whereas `kamiyamaMobiusMap` yields `kamiyamaMobA_P5` matching all three
    multipliers reported in Section 5.3 ($-0.95979$, $3.58612 \times 10^{-6}$, $0.85489$).

## Source & Attribution

- **Title**: *Doubling bifurcations of invariant closed curves in 3D maps*
- **Author(s)**: Sayanho Biswas, Soumitro Banerjee, Viktor Avrutin, Iryna Sushko
- **Copyright**: Copyright © 2025 Sayanho Biswas, Soumitro Banerjee, Viktor Avrutin, Iryna Sushko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12943 (`arXiv:2509.12943v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, topological line-bundle classification, bifurcation scenario theory, counterexamples, and certified numerical periodic-orbit / doubling-chain analyses of Sayanho Biswas, Soumitro Banerjee, Viktor Avrutin, and Iryna Sushko, *Doubling bifurcations of invariant closed curves in 3D maps* (`arXiv:2509.12943v1`), strictly inside `namespace Papers.arxiv_2509_12943`.

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Dynamics.DiscreteStability.Basic`, `PaperLib.AlgebraicTopology.CharacteristicClass.OrthogonalCocycle`, `PaperLib.Topology.Covering.{DoubleCover,Section}`, `TauCeti.Geometry.Euclidean.Circle`, `TauCeti.Analysis.SpecialFunctions.Hyperbolic`).

### Scope Notes

* All theoretical results (Sections 1–3, 4.6, and the repaired Section 3.3 monodromy obstruction) and all concrete 3D dynamical systems and parameter points (Section 4.1–4.2 and Sections 5.1–5.5: Mira resonant/quasiperiodic, Kamiyama cylindrical resonant/saddle-focus, and Kamiyama Möbius resonant/quasiperiodic) are proved under standard Lean axioms. For the resonant sections (Sections 5.1, 5.3, and 5.5), all reported parameter regimes (Points A, B, and C) are certified; for the quasiperiodic sections (Sections 5.2 and 5.4), the pre-bifurcation Point A sample chains (`miraQA_*`, `kamiyamaMobQ_*`) are certified, whereas the post-doubling quasiperiodic Point C panels (`Fig. 9(c)`, `Fig. 12(c)`) are purely graphical attractor plots.
* Purely graphical numerical-continuation figure renderings (`fig_Mira_2Da`, `fig_Mira_2Db`, `fig_Mira_1Da.png`, `fig_Kamiyama_2Da`, etc., whose figure files are absent from the preprint source archive) and informal prose motivations are captured via exact algebraic loci (e.g. `neimarkSackerLocus`) and certified Krawczyk/spectral/chain theorems at the paper's named parameter points A, B, C, and Q.

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| [`Papers.arxiv_2509_12943`](Papers/arxiv_2509_12943/) | Root umbrella re-exporting all formalization modules. |
| [`CertifiedOrbits`](Papers/arxiv_2509_12943/CertifiedOrbits.lean) | Umbrella re-exporting `CertifiedOrbits.Basic` and `CertifiedOrbits.Spectral`. |
| [`CertifiedOrbits.Basic`](Papers/arxiv_2509_12943/CertifiedOrbits/Basic.lean) | Fixed-scale (`10^22`) interval helpers on `PaperLib.Data.Rat.Interval.ScaledInterval`, degree-8 trigonometric enclosures, `ScaledVec3`, `ScaledMat3`, Krawczyk existence/uniqueness, MVT exclusion, and shared `Fin`/period/chain helpers. |
| [`CertifiedOrbits.Spectral`](Papers/arxiv_2509_12943/CertifiedOrbits/Spectral.lean) | Cubic `charpoly`, Cayley–Routh–Hurwitz 3D attraction, 4- and 6-node real multiplier isolation, and block-focus certifiers. |
| [`InvariantCurves`](Papers/arxiv_2509_12943/InvariantCurves.lean) | Umbrella for Sections 1–3 and 4.6 (submodules below). |
| [`InvariantCurves.PoincareModels`](Papers/arxiv_2509_12943/InvariantCurves/PoincareModels.lean) | Sections 1 & 2.1: `IsInvariantClosedCurve`, `IsLoopDoubledPair`, explicit $C^\infty$ 3D models (`poincareLoopModel`, `poincareMobiusModel`), and `secondPoincareSection_indistinguishability`. |
| [`InvariantCurves.DoublingBundle`](Papers/arxiv_2509_12943/InvariantCurves/DoublingBundle.lean) | Sections 2.2, 2.3, 3.1, 3.2 & 3.4: Čech $w_1$ dichotomy (`IsCylindricalDoubling`, `IsMobiusDoubling`), strip boundary `IsDoubleCover`, `chainHolonomySign`, `cumulativeAngleSum_mod_twoPi_eq_zero_or_pi`, `GardiniSushkoPrediction`, and `dominantLyapunovBundle_resonant_obstruction`. |
| [`InvariantCurves.ResonantScenarios`](Papers/arxiv_2509_12943/InvariantCurves/ResonantScenarios.lean) | Sections 3.2 & 4.6: `HasThreeRealMultipliers`, `IsPSSSPt`/`IsPUSSPt`/`IsQUSSPt`/`IsQUUSPt`, `ResonantICCHypotheses`, saddle/node-first transition scenarios + `resonantScenarioMap` witnesses, and `IsSaddleFocusJacobian` tangency obstruction (`not_exists_smooth_invariant_curve_of_saddleFocus_neg_real`). |
| [`InvariantCurves.RotationAndPerturbation`](Papers/arxiv_2509_12943/InvariantCurves/RotationAndPerturbation.lean) | Section 3.1: Dirichlet rational approximation (`quasiperiodic_rational_approx`, `quasiperiodic_uniform_return_of_pos`) on `Dynamics.circleRotation`, chain/angle-sum perturbation stability, and pre-bifurcation $w_1$ persistence (`firstCechSW_constant_of_eigenspace_family`). |
| [`InvariantCurves.DoublingStripManifold`](Papers/arxiv_2509_12943/InvariantCurves/DoublingStripManifold.lean) | Section 3.2: rank-1 doubling line bundle `DoublingLineBundle`, 2D strip manifold `DoublingStrip` $\mathcal{M}_\varepsilon$, boundary connectedness/splitting, and emergent period-$2p$ cycles. |
| [`EvenPeriod`](Papers/arxiv_2509_12943/EvenPeriod.lean) | Umbrella for Section 3.3 (submodules below). |
| [`EvenPeriod.CircleModel`](Papers/arxiv_2509_12943/EvenPeriod/CircleModel.lean) | Section 3.3: `isLoopDoubledPair_iterate_parity`, `PrintedEvenPeriodClaim`, and abstract circle-pair counterexample `evenCycleCircleModel`. |
| [`EvenPeriod.SmoothDiffeo`](Papers/arxiv_2509_12943/EvenPeriod/SmoothDiffeo.lean) | Section 3.3: global $C^\infty$ 3D diffeomorphism `loopDoubledEvenCycleMap` (`contDiff_loopDoubledEvenCycleMap`, `exists_smooth_inverse_loopDoubledEvenCycleMap`). |
| [`EvenPeriod.SmoothCounterexample`](Papers/arxiv_2509_12943/EvenPeriod/SmoothCounterexample.lean) | Section 3.3: attracting period-8 / period-4 loop-doubled counterexample `not_printedEvenPeriodClaim`. |
| [`EvenPeriod.LineBundleMonodromy`](Papers/arxiv_2509_12943/EvenPeriod/LineBundleMonodromy.lean) | Section 3.3 repaired obstruction: `even_period_cylindrical_pos_monodromy` and Möbius `-1` monodromy sharpness (`even_period_mobius_neg_monodromy`). |
| [`MiraMap`](Papers/arxiv_2509_12943/MiraMap.lean) | Sections 4.1, 5.1 & 5.2: `miraMap`, smooth invertibility, `neimarkSackerLocus`, certified orbits `miraA_P5`..`miraC_Q10`, `miraQA_sample`, and Note 2 on `miraMapPrinted`. |
| [`MiraDoubling`](Papers/arxiv_2509_12943/MiraDoubling.lean) | Sections 5.1 & 5.2: tight Point A multipliers (`miraA_P5_reported_multipliers`), 10-point cylindrical doubling chain (`miraA_cylindricalDoublingChain`), and 12-point quasiperiodic sample chain (`miraQA_cylindricalSampleChain`). |
| [`KamiyamaCylinder`](Papers/arxiv_2509_12943/KamiyamaCylinder.lean) | Umbrella for Section 4.2 Eq. (4), Section 5.1, and Section 5.5 (submodules below). |
| [`KamiyamaCylinder.Map`](Papers/arxiv_2509_12943/KamiyamaCylinder/Map.lean) | Section 4.2 Eq. (4): `kamiyamaCylinderMap`, smoothness, Jacobian, $z = 0$ invariance, half-space alternation, and $2 \times 2$ Cramer eigenvectors. |
| [`KamiyamaCylinder.IntervalFunctions`](Papers/arxiv_2509_12943/KamiyamaCylinder/IntervalFunctions.lean) | Balanced-tree interval enclosures (`exp`, `tanh`) built on `ScaledInterval`. |
| [`KamiyamaCylinder.Certifiers`](Papers/arxiv_2509_12943/KamiyamaCylinder/Certifiers.lean) | Checkpointed Krawczyk, non-periodicity, 6-node charpoly, focus-node/saddle, and chain certifiers on `ScaledVec3` / `ScaledMat3`. |
| [`KamiyamaCylinder.ResonantOrbits`](Papers/arxiv_2509_12943/KamiyamaCylinder/ResonantOrbits.lean) | Section 5.1 (Fig. 8): `kamiyamaCylA_P5`, `kamiyamaCylA_Q5`, `kamiyamaCylA_gardiniSushko_counterexample`, `kamiyamaCylC_P5`, `kamiyamaCylC_Q5`, `kamiyamaCylC_P10`, `kamiyamaCylC_Q10` (with half-space alternation). |
| [`KamiyamaCylinder.SaddleFocusOrbits`](Papers/arxiv_2509_12943/KamiyamaCylinder/SaddleFocusOrbits.lean) | Section 5.5 (Fig. 14): `kamiyamaCylSF_A_P5`, `kamiyamaCylSF_A_P5_no_smooth_invariant_curve`, `kamiyamaCylSF_A_Q5`, `kamiyamaCylSF_A_orbitChain5`, `kamiyamaCylSF_A_eigChain10`, `kamiyamaCylSF_C_P5`, `kamiyamaCylSF_C_Q5`, `kamiyamaCylSF_C_P10`, `kamiyamaCylSF_C_Q10`. |
| [`KamiyamaMobius`](Papers/arxiv_2509_12943/KamiyamaMobius.lean) | Umbrella for Section 4.2 Eq. (3), Section 5.3, and Section 5.4 (submodules below). |
| [`KamiyamaMobius.Map`](Papers/arxiv_2509_12943/KamiyamaMobius/Map.lean) | Section 4.2 Eq. (3): `kamiyamaMobiusMap`, `kamiyamaMobiusMapPrinted` Note 3 origin spectral obstruction, `cofactorVec01`, and `interleavedOrbit10`. |
| [`KamiyamaMobius.Engine`](Papers/arxiv_2509_12943/KamiyamaMobius/Engine.lean) | Memoized `KamiyamaMobIvCoeffs` and stepwise propagators on `ScaledInterval`, `ScaledVec3`, and `ScaledMat3`. |
| [`KamiyamaMobius.Certifiers`](Papers/arxiv_2509_12943/KamiyamaMobius/Certifiers.lean) | Checkpointed 5- and 10-step Krawczyk and 6-node multiplier certifiers. |
| [`KamiyamaMobius.ChainCertifiers`](Papers/arxiv_2509_12943/KamiyamaMobius/ChainCertifiers.lean) | 10-point resonant, 12-point sample, and MVT exclusion certifiers. |
| [`KamiyamaMobius.Orbits`](Papers/arxiv_2509_12943/KamiyamaMobius/Orbits.lean) | Section 5.3 Point A (`kamiyamaMobA_P5`, `kamiyamaMobA_Q5`, `kamiyamaMobA_gardiniSushko_counterexample`) and Note 3 nonlinear exclusion (`kamiyamaMobiusMapPrinted_no_P5_near_kamiyamaMobA_P5`). |
| [`KamiyamaMobius.TransitionOrbits`](Papers/arxiv_2509_12943/KamiyamaMobius/TransitionOrbits.lean) | Section 5.3 Point B saddle-doubles-first stage (`kamiyamaMobB_P5`, `kamiyamaMobB_Q5`, `kamiyamaMobB_Q10`). |
| [`KamiyamaMobius.PostDoublingOrbits`](Papers/arxiv_2509_12943/KamiyamaMobius/PostDoublingOrbits.lean) | Section 5.3 Point C post-doubling stage (`kamiyamaMobC_P5`, `kamiyamaMobC_Q5`, `kamiyamaMobC_P10`, `kamiyamaMobC_Q10`). |
| [`KamiyamaMobius.QuasiperiodicOrbits`](Papers/arxiv_2509_12943/KamiyamaMobius/QuasiperiodicOrbits.lean) | Section 5.4 quasiperiodic Möbius sample chain (`kamiyamaMobQ_chainX0`, `kamiyamaMobQ_mobiusSampleChain`). |

## Source Correspondence

* **Section 1 & Section 2.1 (Second Poincaré section)**: `InvariantCurves.PoincareModels` (`secondPoincareSection_indistinguishability`).
* **Section 2.2 (Sign of the 3rd eigenvalue / Gardini–Sushko conjecture)**: `InvariantCurves.DoublingBundle`, refuted on genuine 3D systems in `KamiyamaCylinder.ResonantOrbits` (`kamiyamaCylA_gardiniSushko_counterexample`, negative 3rd multiplier with cylindrical holonomy) and `KamiyamaMobius.Orbits` (`kamiyamaMobA_gardiniSushko_counterexample`, positive 3rd multiplier with Möbius holonomy), while confirmed in `MiraDoubling` (`miraA_cylindricalDoublingChain`).
* **Section 2.3 (Dominant Lyapunov bundle)**: `InvariantCurves.DoublingBundle` (`omegaLimitSet_subset_periodicOrbitSet`, `dominantLyapunovBundle_resonant_obstruction`).
* **Section 3.1 (Quasiperiodic ICCs)**: `InvariantCurves.RotationAndPerturbation` (`quasiperiodic_rational_approx`, `firstCechSW_constant_of_eigenspace_family`), instantiated in `MiraDoubling` (`miraQA_cylindricalSampleChain`) and `KamiyamaMobius.QuasiperiodicOrbits` (`kamiyamaMobQ_mobiusSampleChain`).
* **Section 3.2 (Resonant ICCs, Assumptions A1–A4, $\mathcal{M}$, scenarios)**: `InvariantCurves.ResonantScenarios` & `InvariantCurves.DoublingStripManifold` (`resonantICC_saddleDoublesFirst_stage_*`, `resonantICC_nodeDoublesFirst_stage_*`, `doublingStrip_cylindrical_split`, `doublingStrip_mobius_connected_boundary`).
* **Section 3.3 (Even-period cycles)**: see `## Formalization Notes` §1 (`EvenPeriod`).
* **Section 3.4 (Angle sum $\bmod\; 2\pi$)**: `InvariantCurves.DoublingBundle` (`cumulativeAngleSum_mod_twoPi_eq_zero_or_pi`) and `InvariantCurves.RotationAndPerturbation` (`cumulativeAngleSum_mod_twoPi_eq_of_norm_sub_lt`).
* **Section 4.1 & Sections 5.1–5.2 (Mira map)**: `MiraMap` and `MiraDoubling`; see `## Formalization Notes` §2 for Eq. (1).
* **Section 4.2, Sections 5.1, 5.3, 5.4, 5.5 & Section 4.6 (Kamiyama maps & saddle-focus ICCs)**: `KamiyamaCylinder` and `KamiyamaMobius`; see `## Formalization Notes` §3 for Eq. (3).
