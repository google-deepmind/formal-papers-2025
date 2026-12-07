# Uniqueness for Some Mixed Problems of Nonlinear Elastostatics (`arXiv:2504.09600v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Phoebus Rosakis, *Uniqueness for Some Mixed Problems of Nonlinear Elastostatics* (`arXiv:2504.09600v1`).

## Source & Attribution

- **Title**: *Uniqueness for Some Mixed Problems of Nonlinear Elastostatics*
- **Author(s)**: Phoebus Rosakis
- **Copyright**: Copyright © 2025 Phoebus Rosakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09600 (`arXiv:2504.09600v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2504_09600` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers every compiled definition, lemma, proposition, theorem, constitutive example, and nonuniqueness counterexample in `UniquenessMixed.tex`:

- **Section 2 (Preliminaries)**: $\mathrm{Lin}_+$, $\mathrm{Orth}_+$, $C^2$ stored-energy functions $W$, the first Piola--Kirchhoff stress $S(F) = DW(F)$, subgradient rank-one convexity, points of convexity and strict convexity, quasiconvexity and strict quasiconvexity at $F_0$, classical elastostatic equilibria ($\mathrm{div}\,S(\nabla y) = 0$), the Eshelby tensor $P = W(\nabla y)I - (\nabla y)^{\mathsf{T}} S(\nabla y)$, and Green's identity on piecewise-$C^1$ Gauss--Green admissible domains.
- **Section 3 (Mixed Displacement/Dead-Load Problem — Problem A)**: homogeneous equilibrium solutions $y(x) = F_0 x$, the Knops--Stuart pure-displacement uniqueness theorem on star-shaped regions ($\mathcal{L} = \emptyset$), the origin Partition Condition ($x \cdot n(x) \ge 0$ on $\mathcal{D}$ and $x \cdot n(x) \le 0$ on $\mathcal{L}$), energy constancy $W(\nabla y) = W(F_0)$ on $\Omega$ and Dirichlet gradient agreement $\nabla y = F_0$ on $\mathcal{D}$ at energy minimizers, uniqueness $y(x) = x$ at the natural state $F_0 = I$ for energies strictly minimized on $\mathrm{Orth}_+$, and uniqueness $y(x) = F_0 x$ when $F_0$ is a point of strict convexity of $W$.
- **Section 4 (Isotropic Materials)**: symmetric principal-stretch representations $W(F) = \Phi(\lambda(F))$ on $\mathbb{R}_+^N$, simultaneous $\mathrm{Orth}_+$ singular-value diagonalization of $F$ and $S(F)$, Šilhavý's necessary and sufficient conditions for $F_0 \in \mathrm{Lin}_+$ to be a point of convexity of $W$ ($\lambda(F_0)$ a point of convexity of $\Phi$ together with the pairwise nondecreasing stress inequality $\partial_i \Phi(\lambda(F_0)) + \partial_j \Phi(\lambda(F_0)) \ge 0$ for $i \ne j$), and global uniqueness for Problem A in dimensions $N = 2, 3$ when $\lambda(F_0)$ is an isolated point of convexity of $\Phi$ and $\Phi$ is pairwise nondecreasing at $\lambda(F_0)$.
- **Section 5 (Mixed Displacement/Cauchy-Pressure Problem — Problem B)**: strict Baker--Ericksen inequalities, Mizel's strict minimization $W(F) > \varphi(J) = W(J^{1/N} I)$ on $\mathcal{A}_J \setminus \mathcal{C}$ for $C^2$ isotropic strictly rank-one convex stored energies, the Cauchy stress relation $S(F) = T(F)\,\mathrm{Cof}(F)$, hydrostatic stress $T(J_0^{1/N} I) = \varphi'(J_0) I$ at uniform dilatations, Piola cofactor identity $\mathrm{div}\,\mathrm{Cof}(\nabla y) = 0$, conformal Liouville rigidity from Dirichlet boundary agreement, and global uniqueness $y(x) = J_0^{1/N} x$ for Problem B when $J_0 > 0$ is a point of convexity of $\varphi$.
- **Section 6 (Remarks and Examples)**: Gauss--Green admissibility and Partition Condition verification for pure-displacement balls and inward/outward concentric spherical shells, convexity classification of the 2D compressible Neo-Hookean energy across $\det F_0 > 1$ (including uniaxial tension) vs. $\det F_0 < 1$ (including uniaxial compression), failure of matrix convexity at dilatations under hydrostatic pressure $\varphi'(J_0) < 0$, uniqueness on the outward 2D annulus, and an explicit inhomogeneous radial equilibrium solution $y_*(x) = \sqrt{\frac{1}{20}|x|^2 + \frac{19}{20}}\,\frac{x}{|x|} \ne x$ solving both Problems A and B on the inward 2D annulus $\{1 \le |x| \le 5\}$ where the Partition Condition fails.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2504.09600.lean` | Top-level export module importing all public paper modules |
| `Papers/arxiv-2504.09600/Defs.lean` | Matrix domains, constitutive inequalities, classical equilibria, mixed boundary regions, Partition Condition, Problems A and B |
| `Papers/arxiv-2504.09600/GreenIdentity.lean` | Eshelby energy-momentum tensor and Green's identity (Lemma 2.2) |
| `Papers/arxiv-2504.09600/DeadLoadUniqueness.lean` | Knops--Stuart theorem (Theorem 3.1), energy/gradient lemma (Lemma 3.4), and uniqueness for Problem A (Propositions 3.5 & 3.6) |
| `Papers/arxiv-2504.09600/PrincipalStretches.lean` | Principal stretches, isotropic representations, simultaneous $\mathrm{Orth}_+$ SVD of $F$ and $S(F)$, isolated points of convexity |
| `Papers/arxiv-2504.09600/IsotropicConvexity.lean` | Signed von Neumann trace bound and Šilhavý's convexity characterization (Lemma 4.1) |
| `Papers/arxiv-2504.09600/IsotropicUniqueness.lean` | Global uniqueness for Problem A in dimensions $N = 2, 3$ under isolated stretch convexity (Proposition 4.3) |
| `Papers/arxiv-2504.09600/ConformalRigidity.lean` | Piola cofactor identity, determinant Fréchet derivative, and conformal boundary-extension rigidity ($N \ge 2$) |
| `Papers/arxiv-2504.09600/ConformalRigidity/InteriorRegularity.lean` | Interior $C^3$ regularity of $C^2$ conformal mappings in dimension $N \ge 3$ |
| `Papers/arxiv-2504.09600/DilatationMinimization.lean` | Strict Baker--Ericksen inequalities and Mizel's dilatation minimization theorem (Lemma 5.1) |
| `Papers/arxiv-2504.09600/CauchyPressure.lean` | Cauchy stress, dilatation hydrostatic pressure, and uniqueness for Problem B (Proposition 5.3) |
| `Papers/arxiv-2504.09600/Domains.lean` | Pure-displacement balls and inward/outward spherical shells (Sections 3 & 6) |
| `Papers/arxiv-2504.09600/Domains/PolarGaussGreen.lean` | Polar Gauss--Green divergence theorem on balls and open shells |
| `Papers/arxiv-2504.09600/Domains/DilatedApprox.lean` | Radial dilation approximation for piecewise-$C^1$ domains |
| `Papers/arxiv-2504.09600/NeoHookeanExample.lean` | 2D compressible Neo-Hookean convexity analysis and hydrostatic pressure comparison (Section 6.3) |
| `Papers/arxiv-2504.09600/Examples.lean` | Outward-annulus uniqueness and inward-annulus nonuniqueness counterexample (Section 6.4) |

## Source Correspondence

| Source (`UniquenessMixed.tex`) | Lean Declaration (`Papers.arxiv_2504_09600`) |
|:--- |:--- |
| Definition 2.1 | `IsRankOneConvexEnergy`, `IsStrictRankOneConvexEnergy`, `IsConvexAt`, `IsStrictConvexAt`, `IsQuasiconvexAt`, `IsStrictQuasiconvexAt`, `IsClassicalEquilibrium` |
| Lemma 2.2 (Green's identity, Eshelby tensor) | `eshelbyTensor`, `matrixDiv_eshelbyTensor_eq_zero`, `greens_identity_sub_origin`, `greens_identity` |
| Problem A | `SolvesProblemA`, `homogeneous_isClassicalEquilibrium`, `homogeneous_solvesProblemA` |
| Theorem 3.1 (Knops--Stuart) | `knops_stuart_uniqueness` |
| Definition 3.2 (Partition Condition) | `MixedBoundaryRegion.IsOriginPartitioned` |
| Lemma 3.4 | `energy_eq_of_solvesProblemA`, `deformationGradOn_eq_on_dirichlet_of_solvesProblemA` |
| Proposition 3.5 | `uniqueness_of_min_on_orthPos` |
| Proposition 3.6 | `uniqueness_of_isStrictConvexAt` |
| Lemma 4.1 (Šilhavý) | `isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt`, `stretchPartial_ge_of_isConvexAt`, `frobInner_piolaStress_le_sum_mul_principalStretches` |
| Definition 4.2 | `IsIsolatedConvexAt` |
| Proposition 4.3 | `uniqueness_of_isotropic_isolatedConvex` |
| Lemma 5.1 (Mizel) | `strict_min_dilatationEnergy_on_detLevelSet`, `ge_dilatationEnergy_of_mem_linPos`, `eq_dilatationEnergy_iff_mem_conformalSet` |
| Problem B | `cauchyStress`, `piolaStress_eq_cauchyStress_mul_cofactorMatrix`, `cauchyStress_dilatation`, `SolvesProblemB`, `homogeneous_solvesProblemB` |
| Proposition 5.3 | `uniqueness_problemB` |
| Section 6.2 | `shellOutwardRegion`, `isAdmissibleMixedRegion_shellOutwardRegion`, `isOriginPartitioned_shellOutwardRegion` |
| Section 6.3 | `neoHookeanEnergy2D`, `isStrictConvexAt_neoHookeanEnergy2D_of_one_lt_det`, `not_isConvexAt_neoHookeanEnergy2D_of_det_lt_one`, `not_isConvexAt_dilatation_of_deriv_neg` |
| Section 6.4 (Varga counterexample) | `shellInwardRegion`, `not_isOriginPartitioned_shellInwardRegion`, `vargaCounterexampleEnergy`, `vargaRadialDeformation`, `vargaCounterexample_outward_uniqueness`, `vargaCounterexample_inward_nonuniqueness` |
