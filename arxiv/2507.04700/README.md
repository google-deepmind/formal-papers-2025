# Joint Numerical Radius of Tuples: Extreme Points, Subdifferential Set and Gateaux Derivative

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arpita Mal, *Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative* (`arXiv:2507.04700v1`, 2025-07-07).

## Source & Attribution

- **Title**: *Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative*
- **Author(s)**: Arpita Mal
- **Copyright**: Copyright © 2025 Arpita Mal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04700 (`arXiv:2507.04700v1`, submitted 2025-07-07); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, and corollaries in the compiled body of `subdiff.tex` (Sections 1–4, lines 1–521, up to `\end{document}` at line 584) are formalized in Lean 4 with zero `sorry`s and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Sharp nonzero hypothesis $\mathcal{T} \neq 0$ ($w_p(\mathcal{T}) \neq 0$) in Section 3 (`Theorem 3.1`, `Corollaries 3.2–3.4, 3.8`)**: In `subdiff.tex` (`arXiv:2507.04700v1`, `Theorem 3.1` lines 306–332, `Corollary 3.2` lines 335–357, `Corollary 3.3` lines 361–376, `Corollary 3.4` lines 381–388, and `Corollary 3.8` lines 440–455), the subdifferential and directional-derivative formulas divide by $w_p(\mathcal{T})^{p-1}$ (or $w_2(\mathcal{T})$, $w(T)$) without an explicit nonzero hypothesis $\mathcal{T} \neq 0$ (equivalently $w_p(\mathcal{T}) \neq 0$, whereas `Theorem 4.1` at line 471 explicitly states $w_p(\mathcal{T}) \neq 0$). At $\mathcal{T} = 0$, $w_p(0) = 0$ and $p > 1$, so the prefactor $w_p(\mathcal{T})^{-(p-1)}$ is undefined (and under Lean's totalization `0⁻¹ = 0`, every generator vanishes while $J_{w_p}(0) = S_{\mathcal{Z}^*}$ is nonempty whenever $\mathcal{X} \neq \{0\}$ and $d \ge 1$). In Lean, `Papers.arxiv_2507_04700.supportingSet_zero_ne_convexHull_subdiffGeneratorSet` provides a formal counterexample at $\mathcal{T} = 0$ on `EuclideanSpace ℂ (Fin 2)` with $d = 1, p = 2$, and every repaired theorem and corollary (`supportingSet_eq_convexHull_subdiffGeneratorSet`, `rightGateaux_eq_sSup_dirCone`, `isGreatest_rightGateaux_dirCone`, `leftGateaux_eq_sInf_dirCone`, `isLeast_leftGateaux_dirCone`, `supportingSet_p2`, `rightGateaux_p2`, `isGreatest_rightGateaux_p2`, `leftGateaux_p2`, `isLeast_leftGateaux_p2`, `supportingSet_fin_one`, `supportingSet_hilbert_p2`, `rightGateaux_hilbert_p2`, `isGreatest_rightGateaux_hilbert_p2`, `leftGateaux_hilbert_p2`, `isLeast_leftGateaux_hilbert_p2`) includes `hT : T ≠ 0` (or `NormedSpace.spatialNumericalRadius 𝕜 T ≠ 0` in `supportingSet_fin_one`) and is proved together with all downstream results.
- **Standing numerical-radius norm assumption (`subdiff.tex`, line 85)**: As stated in Section 1, the paper restricts to spaces $\mathcal{X}$ for which the spatial numerical radius $w(\cdot)$ is a norm on $\mathcal{L}(\mathcal{X})$, formalized canonically via `[NormedSpace.IsNumericalRadiusNorm 𝕜 X]`.

## Module Map

### Supporting Library Modules (`PaperLib`)

- `PaperLib.Analysis.Convex.KreinMilman`: Krein–Milman theorem in locally convex Hausdorff topological vector spaces (`Convex.extremePoints_subset_closure_of_closure_convexHull_eq`, `Convex.convexHull_extremePoints`).
- `PaperLib.Analysis.Normed.BohnenblustKarlin`: spaces whose spatial numerical radius defines a norm (`NormedSpace.IsNumericalRadiusNorm`) and properties of `NormedSpace.spatialNumericalRadius`.
- `PaperLib.Analysis.Normed.SingerExtreme`: smoothness at a point (`NormedSpace.IsSmoothAt`), unit duality sets, and extreme-point characterizations.
- `PaperLib.Analysis.NormedSpace.Smoothness`: one-sided norm tangents (`NormedSpace.normTangentPos`, `NormedSpace.normTangentNeg`) and smooth norms (`NormedSpace.IsSmoothNorm`).
- `PaperLib.Analysis.NormedSpace.Polyhedral`: polyhedral normed spaces (`NormedSpace.IsPolyhedral`).

### Paper Formalization (`Papers.arxiv_2507_04700`)

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2507_04700.Defs` | Section 1 (Preliminaries) & §2 (`exposed`) | `lpNorm`, `piSet`, `unitBallExt`, `dualUnitBallExt`, `unitBallExposed`, `jointNumericalRadius`, `JointNumRadTuple`, `rankOneTupleLinearMap`, `rankOneTupleFunctional`, `supportingSet`, `attainingSet`, `rightGateaux`, `leftGateaux`, `IsGateauxDiffAt`, `gateauxDeriv` |
| `Papers.arxiv_2507_04700.ExtremePoints` | Section 2.1 (`Lemmas 2.1–2.2`, `Theorems 2.3–2.4`, `Corollary 2.5`) | `adSet`, `adSet_subset_closedBall`, `jointNumericalRadius_eq_sSup_adSet`, `dualUnitBallExt_subset_weakStarClosure_adSet`, `udSet`, `dualUnitBallExt_subset_udSet`, `closedBall_dual_eq_convexHull_udSet` |
| `Papers.arxiv_2507_04700.ExtremeCharacterization` | Section 2.2 (`Theorem 2.6`, `Corollaries 2.7–2.8`) | `rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth`, `rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed`, `dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two`, `dualUnitBallExt_hilbert`, `dualUnitBallExt_hilbert_fin_one`, `dualUnitBallExt_witness` |
| `Papers.arxiv_2507_04700.Subdifferential` | Section 3 (`Theorem 3.1`, `Corollaries 3.2–3.4`) | `subdiffGeneratorSet`, `supportingSet_eq_convexHull_subdiffGeneratorSet`, `supportingSet_zero_ne_convexHull_subdiffGeneratorSet`, `dirConeSet`, `rightGateaux_eq_sSup_dirCone`, `isGreatest_rightGateaux_dirCone`, `leftGateaux_eq_sInf_dirCone`, `isLeast_leftGateaux_dirCone`, `supportingSet_p2`, `rightGateaux_p2`, `isGreatest_rightGateaux_p2`, `leftGateaux_p2`, `isLeast_leftGateaux_p2`, `supportingSet_fin_one`, `supportingSet_witness` |
| `Papers.arxiv_2507_04700.BirkhoffOrthogonality` | Section 3 (`Corollaries 3.5–3.9`) | `isBirkhoffOrthogonal_subspace_iff`, `isBirkhoffOrthogonal_coord_iff`, `isBirkhoffOrthogonal_subspace_p2_iff`, `supportingSet_hilbert_p2`, `rightGateaux_hilbert_p2`, `isGreatest_rightGateaux_hilbert_p2`, `leftGateaux_hilbert_p2`, `isLeast_leftGateaux_hilbert_p2`, `isBirkhoffOrthogonal_hilbert_p2_iff`, `isBirkhoffOrthogonal_subspace_witness` |
| `Papers.arxiv_2507_04700.GateauxDerivative` | Section 4 (`Theorem 4.1`, `Corollary 4.2`) | `isGateauxDiffAt_iff_attainingSet_eq_orbit`, `gateauxDeriv_eq_of_isGateauxDiffAt`, `gateauxDeriv_hilbert_of_isGateauxDiffAt`, `isGateauxDiffAt_witness` |
