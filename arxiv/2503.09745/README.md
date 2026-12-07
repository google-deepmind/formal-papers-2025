# Formalization of *Shadowing property on hyperspace of continua induced by Morse gradient system* (`arXiv:2503.09745`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Shadowing property on hyperspace of continua induced by Morse gradient system*
- **Author(s)**: Jelena Katić, Darko Milinković
- **Copyright**: Copyright © 2026 Jelena Katić, Darko Milinković (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09745v3 (`arXiv:2503.09745v3`); DOI: https://doi.org/10.1016/j.topol.2025.109693; *Topology and its Applications*, Volume 380, 2026, 109693, ISSN 0166-8641
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes **all definitions, lemmas, and the main theorem** of `katic-milinkovic-2nd-revision.tex` (`arXiv:2503.09745`, 2026) completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `axiom`/`megatheorem` declarations.

Key scope and generalization notes:

- **Main theorem (`not_hasTwoSidedShadowing_negGradientFlow_timeOne`)**: Proved for every closed connected smooth Riemannian manifold $M$ of positive dimension (`1 ≤ Module.finrank ℝ E`) and every smooth Morse function $F : M \to \mathbb{R}$. This strictly **generalizes** Theorem 1 (restated as Theorem 5) of the paper by omitting the Morse–Smale condition (`IsRiemannianMorseSmale`), which is not needed in the formal proof.
- **Dimension $1$ (`DimOneNonShadowing`)**: Rather than appealing to Arbieto–Bohorquez (2023) as an unproved citation, we give a complete direct proof under standard Lean axioms covering every closed connected $1$-manifold (with arbitrary even number of critical points) via circle classification and invariant Morse neighborhoods.
- **Dimension $\ge 2$ (`HigherDimTrajectories`)**: Instead of Morse gluing and unparametrized trajectory manifold theory, Lemma 6 (Eq. (5), two disjoint connecting trajectories $p \to q$) is proved directly under standard Lean axioms via coordinate linearization of $-\nabla_g F$, local stable-manifold graph meagerness (`m_F(q) ≥ 1`) using Lyapunov–Perron theory, Baire category on the open unstable basin of a global maximum, and Hausdorff dimension avoidance.
- **Joint non-vacuity**: `MainTheorem` verifies on round unit spheres $S^n$ ($n \ge 1$) with height function `TauCeti.sphereHeight`—and concretely on $S^1$ and $S^2$—that all paper hypotheses (closed connected smooth Riemannian manifold of dimension $\ge 1$, Morse function, and `IsRiemannianMorseSmale`) hold jointly while $C(\phi^1)$ lacks two-sided shadowing.
- **Positive dimension & connectedness**: Connectedness of $M$ is an explicit standing assumption in Section 2.3 of the source (`katic-milinkovic-2nd-revision.tex:165`), and positive dimension ($\dim M \ge 1$, excluding a trivial $0$-dimensional point manifold where $C(M)$ is a singleton) matches Section 3's split into $M = \mathbb{S}^1$ and $\dim M \ge 2$.

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| `SubcontinuumMetric.lean` | §2.1–2.2 (Definitions 2–4, Eq. (1)–(2)) | `coe_subcontinuum_mapHomeomorph_zpow`, `subcontinuumUnion`, `hausdorffDist_lt_iff_subset_thickening`, `dist_subcontinuum_lt_iff`, `dist_subcontinuumUnion_le_max` (`Metric.thickening`) |
| `TrajectorySubcontinua.lean` | §3 Step 3 (Eq. (8)) | `trajectoryForwardTailSubcontinuum`, `trajectoryBackwardTailSubcontinuum`, `trajectoryClosureSubcontinuum`, `tendsto_trajectoryBackwardTailSubcontinuum_nhds_singleton`, `tendsto_trajectoryForwardTailSubcontinuum_nhds_singleton`, `tendsto_trajectoryBackwardTailSubcontinuum_nhds_full`, `tendsto_trajectoryForwardTailSubcontinuum_nhds_full` |
| `TwoTrajectoryNonShadowing.lean` | §3 Steps 2–4 (Eq. (6)–(8)) | `not_hasTwoSidedShadowing_of_two_connecting_trajectories` |
| `MorseFlow.lean` | §2.3 (Eq. (4)) | `negGradientFlow`, `negGradientFlow_timeOne`, `IsRiemannianMorseSmale`, `isOpen_stableSet_of_manifoldMorseIndex_eq_zero`, `isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank`, `isRiemannianMorseSmale_of_extremal_indices` |
| `DimOneNonShadowing.lean` | §3 ($\dim M = 1$, $M = \mathbb{S}^1$ case) | `not_hasTwoSidedShadowing_negGradientFlow_timeOne_of_finrank_eq_one` |
| `HigherDimTrajectories.lean` | §3 Step 1, Lemma 6 (Eq. (5)) | `exists_two_connecting_trajectories_of_isMorse` |
| `MainTheorem.lean` | §1 (Theorem 1), §3 (Theorem 5) | `not_hasTwoSidedShadowing_negGradientFlow_timeOne`, `sphere_sphereHeight_morseSmale_and_not_hasTwoSidedShadowing`, `sphereOne_sphereHeight_witness`, `sphereTwo_sphereHeight_witness` |
| `Papers/arxiv_2503_09745.lean` | Package root export | Re-exports all seven modules |

## Canonical Upstream Carriers Used

- **Two-sided shadowing**: `Dynamics.IsTwoSidedPseudoOrbit`, `Dynamics.TwoSidedShadows`, `Dynamics.HasTwoSidedShadowing` (`PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters`)
- **Hyperspace of subcontinua**: `TopologicalSpace.Subcontinuum`, `TopologicalSpace.Subcontinuum.mapHomeomorph`, `TopologicalSpace.IsContinuum` (`PaperLib.Topology.Connected.Suslinian`)
- **Circle classification**: `TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover` (`PaperLib.Topology.Circle.Classification`)
- **Riemannian & Morse geometry**: `TauCeti.Manifold.mgradient`, `TauCeti.globalFlow`, `TauCeti.IsMorse`, `TauCeti.criticalPoints`, `TauCeti.manifoldMorseIndex`, `TauCeti.criticalHessian`, `TauCeti.sphereHeight`, `TauCeti.sphereRoundMetric` (`TauCeti`)
- **Linearization & invariant manifolds**: `ContinuousLinearMap.exists_localStableGraph_of_contDiffAt`, `LinearMap.IsSymmetric.exists_exponential_bounds_spectralSubspaces` (`TauCeti`)
