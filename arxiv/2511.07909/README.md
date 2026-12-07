# Constructive quasi-uniform sequences over triangles (`arXiv:2511.07909v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hengjun Xu and Takashi Goda, *"Constructive quasi-uniform sequences over triangles"* (`arXiv:2511.07909v2`, *Mathematics of Computation*, DOI `https://doi.org/10.1090/mcom/4259`).

All declarations in `Papers.arxiv_2511_07909` and the supporting geometry leaf `PaperLib.Geometry.Euclidean.TriangleSteiner` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem`s. Repairable discrepancies found in the Heron threshold display (`mcom-l-template_for_arxiv_v2.tex:499-509`), literal Theorem 3.9 (`lines 718-763`), and Remark 3.10 (`lines 765-771`) are accompanied by formal counterexamples, adjusted formulations, and downstream quasi-uniformity proofs in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean) and [`TriangularVanDerCorput.lean`](Papers/arxiv_2511_07909/TriangularVanDerCorput.lean); see [Formalization Notes](#formalization-notes).

## Formalization Notes

Source text: `mcom-l-template_for_arxiv_v2.tex` (`arXiv:2511.07909v2`, Hengjun Xu and Takashi Goda). All counterexamples and adjusted formulations below are proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean) and [`TriangularVanDerCorput.lean`](Papers/arxiv_2511_07909/TriangularVanDerCorput.lean).

### 1. Missing `1 / \pi` factor in the Heron threshold display (`mcom-l-template_for_arxiv_v2.tex:499-509`, `arXiv:2511.07909v2`)

- **Printed statement**: Following Theorem 3.3, the threshold $\lfloor (A_T + L_T q(P_3; T) + \pi q(P_3; T)^2) / (\pi q(P_3; T)^2) \rfloor$ for a triangle with edge lengths $a \ge b \ge c$ is printed as
  $$\left\lfloor \sqrt{\left(\frac{a+b}{c}+1\right)\left(\frac{a+b}{c}-1\right)\left(1+\frac{a-b}{c}\right)\left(1+\frac{b-a}{c}\right)} + \frac{2}{\pi}\left(\frac{a+b}{c}+1\right) + 1 \right\rfloor.$$
- **Note**: Substituting $q(P_3; T) = c / 2$ and Heron's formula gives $A_T / (\pi q(P_3; T)^2) = \frac{1}{\pi} \sqrt{(\dots)}$; the factor $1/\pi$ before the square root is omitted in the display. On the unit equilateral triangle ($a = b = c = 1$), the actual formula gives $\lfloor (\sqrt{3} + 6)/\pi + 1 \rfloor = 3$, whereas the printed display evaluates to $\lfloor \sqrt{3} + 6/\pi + 1 \rfloor = 4$.
- **Formal disproof and adjusted formulation**:
  - Disproof: `Papers.arxiv_2511_07909.vg_threshold_heron_printed_disproof` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean).
  - Adjusted formulation: `Papers.arxiv_2511_07909.vg_threshold_heron_eq_repaired` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean), proving equality with $\lfloor \frac{1}{\pi}\sqrt{(\dots)} + \frac{2}{\pi}((a+b)/c + 1) + 1 \rfloor$ for every planar triangle with $a \ge b \ge c$.

### 2. Upper bound and separation-radius scaling in Theorem 3.9 (`\label{thm:vdC}`, `mcom-l-template_for_arxiv_v2.tex:718-763`, `arXiv:2511.07909v2`)

- **Printed statement**: Theorem 3.9 states that for every triangle $T$ and all $n \ge 4$,
  $$\rho(P_n; T) \le 4 m_{\max} \min\left\{\frac{1}{m_{\min}}, \frac{2}{3 c_{\min}}\right\},$$
  and its proof (`lines 750-755`) asserts $q(P_{4^k}; T) = q(P_4; T) / 2^{k-1}$ for every filled level $k \ge 1$.
- **Discrepancies**:
  1. **Inverted $\min$ vs. $\max$ already at $k = 1$ ($n = 4$) and partial levels ($4^k < n < 4^{k+1}$)**: From Lemma 3.7 ($h(P_4; T) = m_{\max}/3$) and Lemma 3.8 ($q(P_4; T) = \min\{m_{\min}/6, c_{\min}/4\}$), the ratio is $\frac{h}{q} = \frac{m_{\max}/3}{\min\{m_{\min}/6, c_{\min}/4\}} = 2 m_{\max} \max\{\frac{1}{m_{\min}}, \frac{2}{3 c_{\min}}\}$, not $\min\{\dots\}$. Moreover, on the unit equilateral triangle at $n = 5$, $\rho(P_5; T) \ge 4 > 4/\sqrt{3}$.
  2. **Failure of $q(P_{4^k}; T) = q(P_4; T)/2^{k-1}$ at $k \ge 2$**: Adjacent level-$2$ subtriangles share points across level-$1$ edges whose separation is governed by the triangle's altitude rather than a single rescaled level-$1$ distance. On the nondegenerate triangle `skewTriangle` with vertices $(12, 0), (-6, 1), (0, 0)$ (side lengths $\sqrt{37}, 12, \sqrt{325}$, median lengths $\sqrt{901}/2, \sqrt{580}/2, \sqrt{37}/2$), the points $x_7 = (1/2, 1/12)$ and $x_{14} = (1/2, 7/12)$ satisfy $\|x_7 - x_{14}\| = 1/2$, so $q(P_{16}; T) \le 1/4 < \sqrt{37}/24 = q(P_4; T)/2$, while vertex $(12, 0)$ has distance $\ge 2$ from all points of $P_{16}$, yielding $\rho(P_{16}; T) \ge 8 > 4\sqrt{901}/(3\sqrt{37})$.
- **Formal disproofs and adjusted formulation**:
  - Disproofs: `Papers.arxiv_2511_07909.vdC_printed_meshRatio_disproof_equilateral_five`, `Papers.arxiv_2511_07909.vdC_printed_meshRatio_disproof_pow_four_sixteen`, and `Papers.arxiv_2511_07909.vdC_printed_separation_disproof` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean).
  - Adjusted formulation and downstream theorem: For every nondegenerate triangle $T$ and every $k \ge 1$, the barycentric lattice realization of $P_{4^k}$ satisfies $q(P_{4^k}; T) \ge \mathrm{Area}(T) / (3 \cdot 2^k \, c_{\max})$ where $c_{\max} = \max\{a,b,c\}$ (`Papers.arxiv_2511_07909.vdC_pow_four_separationRadius_ge`), yielding for all $n \ge 4$ the repaired uniform bound
    $$\rho(P_n; T) \le 4 m_{\max} \max\left\{\frac{2}{3 c_{\min}}, \frac{c_{\max}}{\mathrm{Area}(T)}\right\}$$
    (`Papers.arxiv_2511_07909.vdC_meshRatio_le_repaired`), from which quasi-uniformity of the triangular van der Corput sequence follows unconditionally (`Papers.arxiv_2511_07909.vdC_isQuasiUniformSeq`).

### 3. Exact mesh-ratio equalities in Remark 3.10 (`mcom-l-template_for_arxiv_v2.tex:765-771`, `arXiv:2511.07909v2`)

- **Printed statement**: Remark 3.10 (following Theorem 3.9) claims that for $n = 4^k$ ($k \ge 1$), $\rho(P_{4^k}; T) = 2 m_{\max} \min\{1/m_{\min}, 2/(3 c_{\min})\}$ in general, and $2/\sqrt{3}$ for equilateral triangles.
- **Note**: On any equilateral triangle, for every $k \ge 1$, the exact covering radius is $\sqrt{3}\, a / (3 \cdot 2^k)$ and the exact separation radius is $\sqrt{3}\, a / (6 \cdot 2^k)$, so $\rho(P_{4^k}; T) = 2 \ne 2/\sqrt{3}$; moreover, at $k = 1$ on the unit equilateral triangle, $2 m_{\max} \min\{1/m_{\min}, 2/(3 c_{\min})\} = 2/\sqrt{3} \ne 2 = \rho(P_4; T)$, and at $k = 2$ on `skewTriangle`, $\rho(P_{16}; T) \ge 8 \ne 2\sqrt{901}/(3\sqrt{37})$.
- **Formal disproofs and exact repair**:
  - Disproofs: `Papers.arxiv_2511_07909.vdC_printed_eq_equilateral_disproof`, `Papers.arxiv_2511_07909.vdC_printed_eq_general_disproof`, and `Papers.arxiv_2511_07909.vdC_printed_eq_general_disproof_skew` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean).
  - Exact equilateral value: `Papers.arxiv_2511_07909.vdC_pow_four_meshRatio_equilateral` in [`TriangularVanDerCorput.lean`](Papers/arxiv_2511_07909/TriangularVanDerCorput.lean) proves $\rho(P_{4^k}; T) = 2$ for every equilateral planar triangle $T$ and every $k \ge 1$.

## Source & Attribution

- **Title**: *Constructive quasi-uniform sequences over triangles*
- **Author(s)**: Hengjun Xu, Takashi Goda
- **Copyright**: Copyright © 2026 Hengjun Xu, Takashi Goda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07909 (`arXiv:2511.07909v2`); DOI: https://doi.org/10.1090/mcom/4259; *Mathematics of Computation*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| [`../arxiv-2511.07909.lean`](Papers/arxiv_2511_07909/) | Root umbrella exporting all formalization modules | Entire paper |
| [`Defs.lean`](Papers/arxiv_2511_07909/Defs.lean) | Sequence prefixes, `IsQuasiUniformSeq`, `IsQuasiUniformSetSeq`, `one_le_meshRatio`, `emptyRadius`, `maxEmptyRadius`, `IsLargestEmptyDiskCenter`, `fillDistance_eq_maxEmptyRadius`, `voronoiCellIn`, triangle angles/circumradius/isoperimetric quotient, Section 4 RBF kernels | §2.1–2.2 (Defs 2.1–2.3, 2.5; Lem 2.4; Rems 2.6–2.7), §4.1, §4.3 |
| [`PreliminaryVoronoi.lean`](Papers/arxiv_2511_07909/PreliminaryVoronoi.lean) | `IsVoronoiVertex`, `IsVoronoiBoundaryIntersection`, `vgCandidates`, `largestEmptyDiskCenter_classification`, `vgCandidates_finite`, `initialVertices_separationRadius`, `initialVertices_fillDistance`, `initialVertices_meshRatio_le` | §2.2 (Lem 2.8, Lem 2.9, Cor 2.10) |
| [`VoronoiGreedy.lean`](Papers/arxiv_2511_07909/VoronoiGreedy.lean) | `IsSimpleGreedySeq`, `IsVGSeq`, `vgSeq`, `isVGSeq_iff_isSimpleGreedySeq_from_vertices`, `vg_separationRadius_succ`, `vg_fillDistance_antitone`, `vg_fillDistance_strict_decrease_maximizers`, `vg_pairwise_dist_ge_of_meshRatio_gt_two`, `vg_meshRatio_le_two_eventually`, `vg_isQuasiUniformSeq`, `simpleGreedy_meshRatio_le_two_eventually` | §3.1 (Algs 1–2, Rem 3.1, Lem 3.2, Thm 3.3, Rem 3.4) |
| [`VoronoiQuality.lean`](Papers/arxiv_2511_07909/VoronoiQuality.lean) | `vg_voronoiVertex_triangle_sin_angle_ge`, `vg_voronoiVertex_triangle_angle_ge`, `voronoiPiecewiseConst_sup_le`, `voronoiPiecewiseConst_l2_le`, `vg_fillDistance_le_const_div_sqrt`, `voronoiPiecewiseConst_vg_holder_rate` | §3.1.1 (Prop 3.5, Rem 3.6, Hölder bounds) |
| [`TriangularVanDerCorput.lean`](Papers/arxiv_2511_07909/TriangularVanDerCorput.lean) | `vdCStepPts`, `vdCSubtriangle`, `vdCSeq`, `vdC_four_fillDistance`, `vdC_four_separationRadius`, `vdC_pow_four_fillDistance`, `vdC_pow_four_separationRadius_ge`, `vdC_meshRatio_le_repaired`, `vdC_isQuasiUniformSeq`, `vdC_pow_four_meshRatio_equilateral` | §3.2.1 (Alg 3, Lems 3.7–3.8, repaired Thm 3.9, Rem 3.10) |
| [`TriangularSequences.lean`](Papers/arxiv_2511_07909/TriangularSequences.lean) | `scaledRightTriangle`, `exists_int_mem_isoscelesRightTriangle_sqrtTwoAddOne`, `dist_nearest_int_mem_isoscelesRightTriangle_le`, `kroneckerRefSet`, `kroneckerPointSet`, `kronecker_meshRatio_le`, `kronecker_isQuasiUniformSetSeq` | §3.2.2 (Alg 4, Rem 3.11, Lem 3.12, Thm 3.13, Rem 3.14) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2511_07909/ErrataCounterexamples.lean) | `vg_threshold_heron_eq_repaired`, `vg_threshold_heron_printed_disproof`, `skewTriangle`, `vdC_printed_meshRatio_disproof_equilateral_five`, `vdC_printed_meshRatio_disproof_pow_four_sixteen`, `vdC_printed_separation_disproof`, `vdC_printed_eq_equilateral_disproof`, `vdC_printed_eq_general_disproof`, `vdC_printed_eq_general_disproof_skew` | Disproofs & repairs for §§3.1, 3.2.1 (`## Formalization Notes`) |

## Supporting Shared Modules

- `PaperLib.Geometry.Euclidean.TriangleSteiner`: side lengths, medians, area, perimeter, Heron's formula, Apollonius's formula, acute/obtuse circumcenter characterization, and the planar Steiner formula for closed and open Euclidean thickenings of nondegenerate triangles (used in Theorem 3.3 and `vg_fillDistance_le_const_div_sqrt`), alongside reused shared modules `PaperLib.NumericalAnalysis.Approximation.{Kernel,Shepard.MeshPacking}`, `PaperLib.Probability.StochasticGeometry.VoronoiTessellation`, `PaperLib.Geometry.Euclidean.{Barycentric,EquilateralTriangle}`, and `PaperLib.Analysis.Matrix.Perturbation`.

## Numerical Experiments (Section 4)

Section 4 (`mcom-l-template_for_arxiv_v2.tex:909-1050`) presents empirical experiments—geometric sensitivity of the VG algorithm across isoperimetric quotients, comparisons across six point constructions, and RBF interpolation error plots—with no new mathematical theorems. The exact triangle isoperimetric quotient (`isoperimetricQuotient`, `isoperimetricQuotient_equilateral`) and the three evaluated RBF kernels (`gaussianKernel`, `matern52Kernel`, `wendlandC2Kernel`) are defined in [`Defs.lean`](Papers/arxiv_2511_07909/Defs.lean).
