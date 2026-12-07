# Formalization of `arxiv-2507.01904` (`arXiv:2507.01904v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. B. Alkalaev and Semyon Mandrygin, *Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions* (`arXiv:2507.01904v2`, compiled source `Arxiv_4.tex`).

## Scope & Overview

This package formalizes the definitions, diagrammatic algorithm, transianic matrices, polygonal hypergeometric basis functions, convergence domain analysis, propagator-power reduction tower, explicit $n = 4, 5, 6$ expansions (Sections 1–4 and Appendices A–B), and three minor source repairs (documented under `## Formalization Notes`), alongside two reusable library modules in `PaperLib/`:

1. **Conformal integrals, covariance, and ordered triples (`Defs.lean`, `PaperLib/Analysis/SpecialFunctions/StarTriangleIntegral.lean`)**:
   - Unit-sphere Euclidean inversion, chordal distance identity, Householder Jacobian determinant, and Symanzik's 3-point conformal star-triangle integral (`SpecialFunctions.starTriangleIntegral_eq`).
   - Parametric $n$-point conformal integral `conformalIntegral`, conformality condition `IsConformalWeights` ($\sum_{i=1}^n a_i = D$), full Euclidean conformal covariance (translations, linear isometries, positive dilations, and Euclidean inversion), symmetric-group permutation invariance, ordered index triples $R_n$ (`orderedTripleSet`, cardinality $\binom{n}{3}$), $\mathbb{Z}_n$-orbits and canonical master representatives $T_n$ (`masterTripleSet`), and Gamma triangle-factors $S_n^{\langle ijk\rangle}$ (`triangleFactor`).
2. **Conformal polygons, chambers, and leg-factors (`ConformalPolygon.lean`)**:
   - Interior angles $\alpha_i = \pi(1 - 2a_i/D)$ (`polygonAngle`), total angle sum $(n-2)\pi$, planar convex polygons and Carathéodory basis-triangle decomposition (`convexPolygon_eq_iUnion_basisTriangle`), open and closed chambers $\mathbb{C}_n^{(s)}$, $\bar{\mathbb{C}}_n^{(s)}$, chamber balance $L_n^{(i)} + L_n^{(j)} + L_n^{(k)} + 3 = n$, corrected closed-chamber angle sums, and leg-factors $\mathrm{V}_n^{\langle ijk\rangle}$ (`legFactor`) with conformal covariance and cyclic equivariance.
3. **Cross-ratios, bicolored diagrams, and transianic matrices (`CrossRatios.lean`)**:
   - Quadratic and cubic cross-ratios $U, W$ and their conformal invariance, bicolored diagrams (`CrossRatioDiagram`), the diagrammatic algorithm `algCrossRatios` ($\mathbf{Y}_n^{\langle ijk\rangle}$), exact counts ($2n - 6$ quadratic and $\binom{n-4}{2}$ cubic cross-ratios, total $\binom{n-2}{2}$), prefix embeddings $n \to n+1$, cyclic bijections, functional independence for $n \le D$ (`functionalIndependence_algCrossRatios`, sharpened to $n \le D + 2$ in `ConvergenceDomains.lean`), and transianic vertex/triangle matrices (`transianic_embed`).
4. **Cross-ratio orbits and Klein four-group stabilizers (`OrbitSymmetry.lean`)**:
   - Symmetric-group action on bicolored edge signatures, Klein four-group stabilizers $V \le \mathcal{S}_4$ and $V \le \mathcal{S}_5$ (`kleinFour4`, `kleinFour5`), orbit cardinalities $6$ and $30$, the 6-element $\mathcal{S}_5$-orbit block in Appendix A, and disproof plus sharp repair of eq. (A.3).
5. **Polygonal hypergeometric series and reconstruction (`PolygonalSeries.lean`, `PaperLib/Analysis/SpecialFunctions/AppellF4.lean`)**:
   - Integer-shifted Pochhammer symbols (`SpecialFunctions.intPochhammer`) and Appell's $F_4$ hypergeometric series (`SpecialFunctions.appellF4`, convergence on $\sqrt{|\xi_1|} + \sqrt{|\xi_2|} < 1$ and divergence outside).
   - Transianic exponents, polygonal series coefficients (`polygonalCoeff`) and sign invariance, polygonal functions `polygonalFunction` and basis functions `basisFunction`, $a_n = 0$ dimension reduction (`polygonalFunction_reduction`), and non-repeating orbit reconstruction sums (`nonRepeatingReconstructionSum`).
6. **Explicit $n = 4$ box, $n = 5$ pentagon, and $n = 6$ hexagon formulas (`BoxPentagon.lean`, `PentagonAppendix.lean`, `Hexagon.lean`, `HexagonReconstruction.lean`, `HexagonAppendixA.lean`, `HexagonAppendixB.lean`)**:
   - Complete explicit chamber decompositions, leg-factors, paper-to-algorithm cross-ratio bijections, cross-ratios, transianic matrices, hypergeometric series, cyclic orbits, and reconstructions for $n = 4$ (including unconditional Appell $F_4$ reductions and Horn summability for all four triples), $n = 5$ (2 master triples in `BoxPentagon.lean`, noting the source equation label typo `H5_122` for $H_5^{\langle 124\rangle}$ at `Arxiv_4.tex:1541`, plus all 8 non-master triples in `PentagonAppendix.lean`), and $n = 6$ (4 master triples in `Hexagon.lean`, the 20-term reconstruction and equilateral-orbit multiplicity repair in `HexagonReconstruction.lean`, and all 16 non-master triples in `HexagonAppendixA.lean` and `HexagonAppendixB.lean`).
7. **Propagator-power reductions (`ReductionProperties.lean`) and convergence domains (`ConvergenceDomains.lean`)**:
   - Conformal integral reduction eq. (2.13) (`conformalIntegral_reduction_last`, `conformalIntegral_reduction_subset`) and tower reduction to eq. (3.6) (`conformalIntegral_reduction_to_three`), chamber shift $L_n^{(j)} \to L_{n-1}^{(j)} = L_n^{(j)} - 1$, triangle-factor, leg-factor, and basis-function reductions ($k \neq n$) in Section 3.4.2, exact and analytic $a_n \to 0^+$ vanishing for $k = n$ (`tendsto_basisFunction_update_last_zero_right`), universal $n+1 \to n$ reconstruction reduction (`nonRepeatingReconstructionSum_reduction`), explicit $n = 4 \to 3, 5 \to 4, 6 \to 5$ checks, and necessity of the $\langle 135\rangle$ orbit (`omitted_135_orbit_violates_pentagon_reduction`).
   - Sharp functional independence up to $n \le D + 2$ (`functionalIndependence_algCrossRatios_of_le_add_two`), $\mathcal{S}_n$ generation by a transposition and longest cycle (`closure_swap_cycShift_eq_top`), universal convergence index vanishing $\Delta_q^{\langle ijk\rangle} = 0$ (`convergenceIndex_eq_zero`), Horn coefficient ratio limits (`tendsto_polygonalCoeffRatio`, `tendsto_inv_abs_polygonalCoeffRatio`), exact box Appell $F_4$ convergence boundary in Section 4.1 (`box_123_appellF4_convergence_boundary`), and pentagon/hexagon convergence indices.

## Modules

- `Papers/arxiv_2507_01904.lean` — Top-level umbrella re-exporting all package modules.
- `Papers/arxiv_2507_01904/Defs.lean` — Conformal integrals, conformal covariance, ordered triples $R_n$, $\mathbb{Z}_n$-orbits, master triples $T_n$, and triangle-factors $S_n^{\langle ijk\rangle}$.
- `Papers/arxiv_2507_01904/ConformalPolygon.lean` — Conformal polygon angles, Carathéodory triangulation, open/closed chambers, closed-chamber angle-sum repairs, and leg-factors $\mathrm{V}_n^{\langle ijk\rangle}$.
- `Papers/arxiv_2507_01904/CrossRatios.lean` — Quadratic/cubic cross-ratios, bicolored diagrams, diagrammatic algorithm, functional independence, and transianic matrices.
- `Papers/arxiv_2507_01904/OrbitSymmetry.lean` — Cross-ratio orbit stabilizers and sharp repair of eq. (A.3) (Appendix A).
- `Papers/arxiv_2507_01904/PolygonalSeries.lean` — Transianic exponents, polygonal hypergeometric series, basis functions, dimension reduction, and non-repeating reconstruction sums.
- `Papers/arxiv_2507_01904/BoxPentagon.lean` — Explicit $n = 4$ box and $n = 5$ pentagon master functions, Appell $F_4$ reductions, Horn convergence, and reconstructions.
- `Papers/arxiv_2507_01904/PentagonAppendix.lean` — Explicit non-master pentagon basis functions (Appendix B.1).
- `Papers/arxiv_2507_01904/Hexagon.lean` — Explicit $n = 6$ hexagon triples, orbits, master triangle-factors, and master polygonal functions.
- `Papers/arxiv_2507_01904/HexagonReconstruction.lean` — 20-term hexagon reconstruction sum, equilateral-orbit multiplicity identity, and counterexamples.
- `Papers/arxiv_2507_01904/HexagonAppendixA.lean` — Explicit non-master hexagon basis functions in the orbits of $\langle 123\rangle$ and $\langle 124\rangle$ (Appendix B.2).
- `Papers/arxiv_2507_01904/HexagonAppendixB.lean` — Explicit non-master hexagon basis functions in the orbits of $\langle 125\rangle$ and $\langle 135\rangle$ (Appendix B.2).
- `Papers/arxiv_2507_01904/ReductionProperties.lean` — Propagator-power reductions, $k = n$ vanishing as $a_n \to 0^+$, and explicit $n = 4 \to 3, 5 \to 4, 6 \to 5$ reconstruction reductions.
- `Papers/arxiv_2507_01904/ConvergenceDomains.lean` — Sharp functional independence for $n \le D + 2$, $\mathcal{S}_n$ generation, universal $\Delta_q^{\langle ijk\rangle} = 0$, Horn limits, and box/pentagon/hexagon convergence analysis.
- `PaperLib/Analysis/SpecialFunctions/StarTriangleIntegral.lean` — Reusable Euclidean inversion and 3-point conformal star-triangle integral identity.
- `PaperLib/Analysis/SpecialFunctions/AppellF4.lean` — Reusable integer-shifted Pochhammer symbol and Appell $F_4$ series with convergence/divergence domain theorems.

## Formalization Notes

Three minor discrepancies in `Arxiv_4.tex` (`arXiv:2507.01904v2`) are documented, demonstrated by explicit counterexamples on the paper's true domains under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and sharply repaired:

1. **Closed-chamber vertex count & angle-sum signs (`Arxiv_4.tex:649-654`, Section 3.1, eq. (3.5))**:
   - Because the closed chamber $\bar{\mathbb{C}}_n^{(k)}$ includes the two endpoints $j, k$ in addition to the $L_n^{(k)}$ interior vertices of $\mathbb{C}_n^{(k)}$, it has cardinality $L_n^{(k)} + 2$ (not $L_n^{(k)} + 1$), and the closed-chamber angle sum counts $\alpha_i + \alpha_j + \alpha_k$ twice. The sharp identities are $|\mathbf{a}_{i,j}| = \frac{D}{2\pi}(2\pi + \pi L_n^{(k)} - \mathcal{A}_n^{(k)})$, $|\mathbf{a}_{i,j}|' = \frac{D}{2\pi}(-\pi - \pi L_n^{(k)} + \mathcal{A}_n^{(k)})$, and $\mathcal{A}_n^{(i)} + \mathcal{A}_n^{(j)} + \mathcal{A}_n^{(k)} = (n - 2)\pi + (\alpha_i + \alpha_j + \alpha_k)$ (whereas $(n-2)\pi - (\alpha_i + \alpha_j + \alpha_k)$ is the open-chamber angle sum).
   - Counterexamples ($n = 4, D = 4, a_l = 1, t = \langle 1,2,3\rangle$): `Papers.arxiv_2507_01904.disproof_cycIntervalSum_angle`, `Papers.arxiv_2507_01904.disproof_cycIntervalDualSum_angle`, `Papers.arxiv_2507_01904.disproof_closedChamberAngleSum`.
   - Sharp repairs: `Papers.arxiv_2507_01904.cycIntervalSum_eq_closedChamberAngleSum`, `Papers.arxiv_2507_01904.cycIntervalDualSum_eq_closedChamberAngleSum`, `Papers.arxiv_2507_01904.sum_closedChamberAngleSum`, `Papers.arxiv_2507_01904.sum_openChamberAngleSum`.
2. **Equilateral-orbit multiplicity in eq. (4.49) (`Arxiv_4.tex:2032-2050`, Section 4.3)**:
   - Line 2037 writes an ordinary equality for the unweighted 6-fold cyclic sum over the four master functions instead of the non-repeating sum $\overset{\mathrm{nr}}{=}$ from eq. (2.12). Because $\langle 135 \rangle$ has $\mathbb{Z}_6$-orbit $\{\langle 135 \rangle, \langle 246 \rangle\}$ of size $2$, the unweighted 6-fold sum exceeds the 20-term reconstruction by $2(\Phi_6^{\langle 135\rangle} + \Phi_6^{\langle 246\rangle})$.
   - Exact discrepancy & counterexamples: `Papers.arxiv_2507_01904.naiveHexagonCyclicSum_eq_nonRepeating_add`, `Papers.arxiv_2507_01904.naiveHexagonCyclicSumAtZero_eq_nonRepeating_add`, `Papers.arxiv_2507_01904.disproof_seriesBasisAtZero` ($D = 6$, $\mathbf{a} = (\frac{3}{2}, \frac{1}{2}, \frac{3}{2}, \frac{1}{2}, \frac{3}{2}, \frac{1}{2})$, strictly positive weights, zero Gamma poles), `Papers.arxiv_2507_01904.disproof_basisFunction_boundary` ($D = 6$, $\mathbf{a} = (2, 0, 2, 0, 2, 0)$).
   - Sharp repair: `Papers.arxiv_2507_01904.nonRepeatingReconstructionSum_six_eq`.
3. **$\mathcal{S}_4$-orbit coset representatives in eq. (A.3) (`Arxiv_4.tex:2192-2209`, Appendix A)**:
   - Modulo the Klein four-group stabilizer $V \le \mathcal{S}_4$, $\sigma_{14} \in \sigma_{23} V$ and $\sigma_{24} \in \sigma_{13} V$, so $\{e, \sigma_{12}, \sigma_{13}, \sigma_{23}, \sigma_{14}, \sigma_{24}\}$ generates only $4$ distinct orbit elements and $\sigma_{14} \circ U[i_1,i_2,i_3,i_4] = U[i_4,i_2,i_3,i_1] = U[i_1,i_3,i_2,i_4] \neq U[i_1,i_4,i_2,i_3]$. Replacing $\{\sigma_{14}, \sigma_{24}\}$ with $\{(2\,4\,3) = \sigma_{34}\sigma_{23}, (2\,3\,4) = \sigma_{23}\sigma_{34}\}$ yields a bijection onto the 6-element orbit matching the quadratic cross-ratio orbit diagram in Appendix A.
   - Disproof & witness: `Papers.arxiv_2507_01904.disproof_sixU_sigma14` (with `Papers.arxiv_2507_01904.quadOrbitWitness`).
   - Sharp repair: `Papers.arxiv_2507_01904.sixURepairedPerms`, `Papers.arxiv_2507_01904.six_U_repaired`, `Papers.arxiv_2507_01904.six_U_repaired_witness_distinct`.

## Source & Attribution

- **Title**: *Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions*
- **Author(s)**: K. B. Alkalaev, Semyon Mandrygin
- **Copyright**: Copyright © 2025 K. B. Alkalaev, Semyon Mandrygin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01904 (`arXiv:2507.01904v2`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
