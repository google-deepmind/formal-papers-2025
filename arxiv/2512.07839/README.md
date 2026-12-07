# Equilateral n-gons in planar integer lattices (`arXiv:2512.07839v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghaura Mahabaduge, *"Equilateral n-gons in planar integer lattices"* (`arXiv:2512.07839v1`, submitted 2025-11-20), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reviewed source: *Equilateral n-gons in planar integer lattices*, by Ghaura Mahabaduge (`arXiv:2512.07839v1`, submitted `2025-11-20`, compiled content of `Equilateral_n-gons.tex` strictly preceding `\end{document}`).

None.

## Source & Attribution

- **Title**: *Equilateral n-gons in planar integer lattices*
- **Author(s)**: Ghaura Mahabaduge
- **Copyright**: Copyright © 2025 Ghaura Mahabaduge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07839 (`arXiv:2512.07839v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, cited background results, main theorems, figures, and open questions in `Equilateral_n-gons.tex` (`arXiv:2512.07839v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Planar integer lattices and Maehara's classification (Sections 1–2)**:
   - Planar lattices $L[\mathbf{a}, \mathbf{b}] \subset \mathbb{R}^2$, rectangular lattices $\Lambda(m) = L[(1, 0), (0, \sqrt{m})]$, integrality (`ZLattice.IsIntegral`), covolume $D(L) = |\det(\mathbf{a}, \mathbf{b})|$ (`ZLattice.covolume`), determinant $\det(L) = D(L)^2$ (`ZLattice.det`), and the square-free invariant $\nu(L)$ (`latticeSqFreeInvariant`).
   - Mutual similarity (`ZLattice.AreSimilar`) between any planar integral full lattice $L$ and full sublattices of $\Lambda(\nu(L))$, and transport of equilateral, simple, weakly convex, and strictly convex lattice polygons across inclusions and similarities.
   - Complete proofs of Maehara's background theorems (Hiroshi Maehara, *European Journal of Combinatorics* 80, 277–286, 2019): existence of strictly positively convex equilateral $n$-gons for all even $n \ge 4$, $(n + 2)$-gon extension lemmas, vector-sum characterizations (`Polygon.ofEdgeVectors`), and the odd-$n$ parity theorem ($L$ contains an odd equilateral $n$-gon iff $\nu(L) \equiv 3 \pmod{4}$).
2. **Existence proof of Theorem 1 and Figure 1 (Section 3)**:
   - Even-$n$ parallelogram construction (`evenParallelogram`, `evenParallelogramCCW`) for all even $n > 2$ and the $n = 12$ witness of Figure 1, including its $5:1$ side-repetition ratio and reflection across the $x$-axis.
   - Five-vector closed-walk template (`walkVectors`) with parameters $c = (m^2 + 5m + 4)/2$, $b_1 = m + 2$, $a_1 = (m^2 + 3m + 4)/2$, $b_2 = m + 4$, $a_2 = (m^2 + 3m - 4)/2$, proof that $\gcd(a_1, a_2) = 1$, Bézout solvability of $-c = 2(a_1 t_1 + a_2 t_2)$, polar-angle polygon reconstruction, and $(n + 2k)$ extension to all $n \ge N$ (`theorem1_existence`).
3. **Explicit construction and Figure 2 (Section 4)**:
   - Explicit formulas $m = 4k - 1$, $k = 4k' + i$ ($i \in \{-1, 0, 1, 2\}$), $\chi_i = k' - i(k - 1)/2$, $t_1 = -\chi_i(16k' + 4i + 3)$, and $t_2 = -t_1 - i$, verification of $-c = 2(a_1 t_1 + a_2 t_2)$ (`explicitBalance_eq`), explicit bound $N = 1 + 2(|t_1| + |t_2|)$ (`explicitOddBound`), and constructive proof (`theorem1_explicit`).
   - Explicit verification of the $m = 7$ construction ($c = 44$, $a_1 = 37$, $b_1 = 9$, $a_2 = 33$, $b_2 = 11$, $t_1 = 11$, $t_2 = -13$, $N = 49$) and Figure 2.
4. **Main theorem consolidation and Section 5 open problems (`Open Problems`)**:
   - Consolidated statements of Theorem 1 (`theorem_new_theorem`, `theorem_new_theorem_explicit`, `integralLattice_eventually_equilateral_of_modEq_three`, `integralLattice_equilateral_classification`).
   - Open Problems 1–3 formalized as explicit `Prop` definitions (`ConvexEquilateralThresholdQuestion`, `LargestPrimeEquilateralQuestion`, `LargestPrimeConvexEquilateralQuestion`) using `Nat.maxPrimeFac` with zero extra axioms, together with proven equivalences between the square-free and unrestricted $m \equiv 3 \pmod{4}$ formulations (`*_iff_unrestricted`), logical implications (`largestPrimeConvex_implies_largestPrimeEquilateral`, `largestPrimeConvex_implies_convexEquilateralThreshold`), and concrete witnesses at $m = 3$ and $m = 11$.

Following Section 2 ($\Lambda(m) = L[(1, 0), (0, \sqrt{m})]$ for $m > 0$), `theorem_new_theorem`, `theorem_new_theorem_explicit`, and the Section 5 open problem definitions explicitly include `0 < m`, while `figIllustrationPolygon` uses the unscaled lattice coordinates in `rectLattice 7` (homothetic by `10` to the decimal TikZ grid coordinates in `\label{Illustration}`). See `## Formalization Notes` (`None.`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2512_07839.lean`](Papers/arxiv_2512_07839/) | Top-level umbrella exporting all formalization modules |
| [`Papers/arxiv_2512_07839/Background.lean`](Papers/arxiv_2512_07839/Background.lean) | Planar lattices `planarLattice`, rectangular lattices `rectLattice`, `ZLattice.AreSimilar` bridges, invariant `latticeSqFreeInvariant`, polygon predicates, and Section 3 parameters & walk template |
| [`Papers/arxiv_2512_07839/Similarity.lean`](Papers/arxiv_2512_07839/Similarity.lean) | Covolume $D(L) = |\det(\mathbf{a}, \mathbf{b})|$, Maehara's mutual similarity reductions, and polygon transport across inclusions and `ZLattice.AreSimilar` |
| [`Papers/arxiv_2512_07839/Classification.lean`](Papers/arxiv_2512_07839/Classification.lean) | Strictly convex even $n \ge 4$ polygons, $(n + 2)$-gon extensions, vector characterizations, and odd-$n$ $\nu(L) \equiv 3 \pmod{4}$ necessity |
| [`Papers/arxiv_2512_07839/EvenPolygons.lean`](Papers/arxiv_2512_07839/EvenPolygons.lean) | Section 3 even-$n$ parallelogram construction and Figure 1 witness |
| [`Papers/arxiv_2512_07839/Existence.lean`](Papers/arxiv_2512_07839/Existence.lean) | Section 3 coprimality $\gcd(a_1, a_2) = 1$, Bézout walk parameters, and `theorem1_existence` |
| [`Papers/arxiv_2512_07839/Construction.lean`](Papers/arxiv_2512_07839/Construction.lean) | Section 4 explicit formulas (`explicitT₁`, `explicitT₂`, `explicitOddBound`), `theorem1_explicit`, and Figure 2 $m = 7$ 49-gon |
| [`Papers/arxiv_2512_07839/MainTheorems.lean`](Papers/arxiv_2512_07839/MainTheorems.lean) | Consolidated `theorem_new_theorem`, general integral lattice classification, Section 5 open problems (`Prop` definitions + equivalences), and $m = 3, 11$ witnesses |

## Key Formalized Statements

| Source Reference | Lean Declaration (`Papers.arxiv_2512_07839.*`) |
|:--- |:--- |
| Section 1, Theorem 1 | `theorem_new_theorem`, `theorem_new_theorem_explicit`, `integralLattice_eventually_equilateral_of_modEq_three` |
| Section 2, $D(L) = |\det(\mathbf{a}, \mathbf{b})|$ | `planarLattice_covolume_of_linearIndependent`, `planarLattice_det_of_linearIndependent`, `rectLattice_covolume`, `rectLattice_det` |
| Section 2, Mutual similarity with $\Lambda(\nu(L))$ | `integralLattice_similar_sublattice_rectLattice`, `rectLattice_similar_sublattice_integralLattice`, `latticeSqFreeInvariant_eq_of_areSimilar` |
| Section 2, Even $n \ge 4$ convex polygons | `rectLattice_even_exists_convex_equilateral`, `integralLattice_even_exists_convex_equilateral` |
| Section 2, $(n + 2)$-gon extensions | `lattice_exists_equilateral_add_two`, `lattice_exists_weaklyConvex_add_two`, `rectLattice_exists_convex_add_two`, `integralLattice_exists_convex_add_two` |
| Section 2, Vector characterizations | `lattice_equilateral_iff_exists_vectors`, `lattice_convex_equilateral_iff_exists_vectors`, `lattice_weaklyConvex_equilateral_iff_exists_vectors` |
| Section 2, Odd-$n$ $\nu(L) \equiv 3 \pmod{4}$ | `rectLattice_odd_equilateral_imp_modEq_three`, `integralLattice_odd_equilateral_imp_modEq_three`, `integralLattice_exists_odd_equilateral_iff_modEq_three` |
| Section 3, Even-$n$ parallelogram & Figure 1 | `evenParallelogram_isSimple`, `evenParallelogramCCW_isWeaklyConvex`, `figParallelogram_twelve_isSimple` |
| Section 3, Coprimality & existence proof | `natAbs_gcd_paramA₁_paramA₂`, `exists_bezout_walk_params`, `exists_odd_equilateral_of_modEq_three`, `theorem1_existence` |
| Section 4, Explicit construction & Figure 2 | `explicitBalance_eq`, `explicitOddBound_spec`, `theorem1_explicit`, `figIllustration_m7_params`, `figIllustrationPolygon_isSimple` |
| Section 5, Open Problems 1–3 | `ConvexEquilateralThresholdQuestion`, `LargestPrimeEquilateralQuestion`, `LargestPrimeConvexEquilateralQuestion`, `largestPrimeConvex_implies_convexEquilateralThreshold` |
