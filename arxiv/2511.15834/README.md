# Formalization of *Circularity and Symmetries of $p$ and $p^{2}$-polygons*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rolf Haag's preprint *"Circularity and Symmetries of $p$ and $p^{2}$-polygons"* (`arXiv:2511.15834v2`, compiled source `p_und_pQuadrat_merged_for_Arxiv.tex`), classifying and enumerating rotational equivalence classes of Hamiltonian $p$- and $p^{2}$-polygons by reflection-axis symmetry and $p$-circularity.

## Formalization Notes

Notes on mathematical discrepancies observed while formalizing Rolf Haag's preprint *"Circularity and Symmetries of $p$ and $p^{2}$-polygons"* (`arXiv:2511.15834v2`, `p_und_pQuadrat_merged_for_Arxiv.tex`). All counterexamples and corrected statements below are verified in [`ExamplesAndTables.lean`](Papers/arxiv_2511_15834/ExamplesAndTables.lean) and [`PrimeSquareCircular.lean`](Papers/arxiv_2511_15834/PrimeSquareCircular.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Table 1 ($p = 13$): Missing Trailing Digit in $|X_0(13)|$

- **Source location**: Part II, Section 8 ("Table of the results"), Table 1, line 242 (`p_und_pQuadrat_merged_for_Arxiv.tex`).
- **Source statement**: For $p = 13$, Table 1 lists $|X(13)| = 18423144$, $|X_{13}(13)| = 6$, $|X_1(13)| = 23034$, and $|X_0(13)| = 1840010$.
- **Note**: $|X(13)| - |X_{13}(13)| - |X_1(13)| = 18423144 - 6 - 23034 = 18400104$, so the printed entry `1840010` omits the final digit `4`.
- **Lean verification**: `Papers.arxiv_2511_15834.table1_thirteen` and `Papers.arxiv_2511_15834.table1_p13_erratum` prove both `Nat.card (ZeroAxisPolygonClass 13) = 18400104` and `Nat.card (ZeroAxisPolygonClass 13) ≠ 1840010`.

### 2. Part III, Section 10.5 ($p = 3$): Class Count vs. Invariant Polygon Count (`|X_{c+}(9)|` vs. `|C_3(9)|`)

- **Source location**: Part III, Section 10.5 (Main Sentence (e), $p$-circular $p^{2}$-polygons), lines 515 and 524 (`p_und_pQuadrat_merged_for_Arxiv.tex`).
- **Source statement**: Step 1 of the $p^2 = 9$ specialization states *"the number of equivalence-classes of $9$-polygons with circularity, with no axis or with $3$ axes or $9$ axes is $|X_{c+}(9)| = 18$"*, and line 524 concludes $|X_{c+}(9)| = 18$.
- **Note**: `18` is the number $|C_3(9)| = \frac{3 - 1}{2} \cdot 3^{3 - 1} \cdot (3 - 1)!$ of *individual* $2\pi/3$-invariant $9$-polygons, not the number of rotational equivalence classes. Among those `18` polygons, the `3` regular classes each have `1` representative (`1 * 3 = 3`), the `3` $3$-axial classes each have `3` representatives (`3 * 3 = 9`), and the `2` $3$-circular classes each have `3` representatives (`2 * 3 = 6`), giving `3 + 9 + 6 = 18` individual polygons spanning `3 + 3 + 2 = 8` rotational equivalence classes.
- **Note on downstream impact**: Main Sentence (e) (`|X_c(p^2)|`) itself is unaffected because the subsequent proof steps correctly subtract `1 * |X_{p^2}(p^2)|` and `p * |X_p(p^2)|` from $|C_p(p^2)|$ before dividing by `p`.
- **Lean verification**: `Papers.arxiv_2511_15834.card_pCircular_or_pAxialOrRegular_prime_sq`, `card_pCircular_or_pAxialOrRegular_three_sq`, and `table2_p3_circular_union_erratum` prove:
  - `Nat.card { C : InscribedPolygonClass (3 ^ 2) // C.IsPCircular ∨ 3 ≤ C.numSymmetryAxes } = 8` (and `≠ 18`), and
  - `Nat.card { P : InscribedPolygon (3 ^ 2) // DihedralGroup.r (3 : ZMod (3 ^ 2)) • P = P } = 18`.
  All `8` classes are additionally exhibited explicitly in `nineRegularReps`, `nineThreeAxialReps`, and `nineThreeCircularReps`.

### 3. Formalization Note: Table 2 ($p^2 = 49$) Rounding of $|X_1(49)|$

- **Source location**: Part III, Section 11 ("Table of the results of part III"), Table 2, line 581 (`p_und_pQuadrat_merged_for_Arxiv.tex`).
- **Observation**: Table 2 displays $|X_1(49)| \approx 5.21 \cdot 10^{30}$. The exact natural-number value proved in `table2_fortyNine` is `5204698426366666226930810830608` ($\approx 5.2047 \cdot 10^{30}$), which satisfies $5.20 \cdot 10^{30} \le |X_1(49)| < 5.21 \cdot 10^{30}$ and therefore rounds to $5.20 \cdot 10^{30}$ at two decimal places.

## Source & Attribution

- **Title**: *Circularity and Symmetries of $p$ and $p^{2}$-polygons*
- **Author(s)**: Rolf Haag
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.15834 (`arXiv:2511.15834v2`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited external results proved directly**: Both cited enumerations—Euler–Coxeter's count $|X_n(n)| = \varphi(n)/2$ for regular $n$-polygons ($n \ge 3$) and Golomb–Welch's (1960) formula for $|X(n)|$ (odd $n \ge 3$)—are proved directly in [`GolombWelch.lean`](Papers/arxiv_2511_15834/GolombWelch.lean) from Burnside's lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`) and `ZMod` antipodal coset decompositions.
- **Scope**: All compiled mathematical definitions, constructions, symmetry classifications, exact enumeration formulas (Parts I–III), numerical checks in Tables 1–2, concrete text examples, and complete rotational representative sets for $n = 5$ (`4` classes) and the regular, $3$-axial, and $3$-circular classes for $n = 9$ (`3 + 3 + 2` classes), plus an explicit $5$-circular $25$-polygon witness, are formalized. External `.pdf` illustration files referenced in Sections 9 and 12 are not bundled in the source archive; for $p = 7$ (`|X(7)| = 54`) and $1$-axial $9$-polygons (`|X_1(9)| = 186`), exact cardinalities are verified in `ExamplesAndTables.lean`.
- **Source discrepancies**: Two numerical/counting discrepancies in the source preprint (in Table 1 at $p = 13$ and Section 10.5 at $p = 3$), along with a last-digit rounding difference in Table 2 at $p^2 = 49$, are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2511_15834/Defs.lean) | `DihedralGroup n` action on `ZMod n`, `zmodCycleGraph`, `InscribedPolygon` ($C(n)$ as Hamiltonian cycles), vertex-cycle parametrization `ofEquiv`, directed edge steps `edgeStep`, 2-to-1 rooted fiber counting (`2 * |C(n)| = (n - 1)!`) |
| [`Classes.lean`](Papers/arxiv_2511_15834/Classes.lean) | `RotEquiv`, rotational classes `InscribedPolygonClass` ($X(n)$), `symmetryAxes`, `numSymmetryAxes`, Burnside's lemma, `IsPCircular`, symmetry-category subtypes and partitions |
| [`CircleIsometry.lean`](Papers/arxiv_2511_15834/CircleIsometry.lean) | Unit-circle vertices `circleVertex` ($V_n \subset S^1 \subset \mathbb{C}$) and planar Euclidean isometries `dihedralComplexIsometry` |
| [`Geometry.lean`](Papers/arxiv_2511_15834/Geometry.lean) | Closed segment chord sets `chordSet`, polygonal loci `locus`, faithfulness (`locus_injective`), and continuous planar characterizations of rotational, reflectional, and $p$-circular symmetries |
| [`AntipodalEquiv.lean`](Papers/arxiv_2511_15834/AntipodalEquiv.lean) | Odd-order `sr 0`-fixed representatives, antipodal bijection/function counting (`|X_{1+}(n)|`), and antipodal coset decomposition `cosetAntipodalEquiv` |
| [`GolombWelch.lean`](Papers/arxiv_2511_15834/GolombWelch.lean) | Rotational stabilizers (`|Stab| = numSymmetryAxes`), chirality of `0`-axis polygons, Euler–Coxeter regular-polygon theorem, and Golomb–Welch (1960) formula for odd $n \ge 3$ |
| [`PrimePolygons.lean`](Papers/arxiv_2511_15834/PrimePolygons.lean) | Part II ($p \ge 5$ prime): `{0, 1, p}` axis dichotomy and exact counts $|X(p)|$, $|X_p(p)|$, $|X_{1+}(p)|$, $|X_1(p)|$, $|X_0(p)|$ |
| [`PrimeSquareSymmetry.lean`](Papers/arxiv_2511_15834/PrimeSquareSymmetry.lean) | Part III ($p \ge 3$ prime): `{0, 1, p, p^2}` dichotomy, $2\pi/p$-invariance characterization, and Main Sentences (a)–(d) |
| [`PrimeSquareCircular.lean`](Papers/arxiv_2511_15834/PrimeSquareCircular.lean) | Part III ($p \ge 3$ prime): $2\pi/p$-invariant polygon count $|C_p(p^2)|$, fiber sizes (`1`, `p`, `p`), and Main Sentences (e)–(f) |
| [`ExamplesAndTables.lean`](Papers/arxiv_2511_15834/ExamplesAndTables.lean) | Concrete `9`- and `25`-polygon examples, Table 1 (`p = 5, 7, 11, 13`), `5`-polygon representative bijection, Table 2 (`p^2 = 9, 25, 49, 121`), `9`-polygon representative bijections, and formalization notes proofs |
