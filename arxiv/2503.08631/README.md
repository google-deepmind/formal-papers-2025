# On Positive Integer Descartes–Steiner Curvature Quintuplets (`arXiv:2503.08631v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wolfdieter Lang**, *"On Positive Integer Descartes-Steiner Curvature Quintuplets"* (`arXiv:2503.08631v1`).

## Formalization Notes

Formalization notes for Wolfdieter Lang, *"On Positive Integer Descartes-Steiner Curvature Quintuplets"* (`arXiv:2503.08631v1`, `DescartesSteiner.tex`), documenting seven statement discrepancies verified in Lean together with compiling counterexamples and amended formulations:

1. **Section 2, Exercise 1 (`DescartesSteiner.tex`, line 153) — Third circle vertical coordinate for `[1, 2, 3]`**
   - *Source text*: For $[c_1, c_2, c_3] = [1, 2, 3]$, the text writes $M_3 = \left(\frac{10}{9}, \frac{2}{3}\sqrt{11}\right)$.
   - *Discrepancy and repair*: Equation (4) (`DescartesSteiner.tex`, line 151) gives $y_3 = \frac{2 q}{(c_1 + c_2) c_3}$, so for $q = \sqrt{11}$ and $c_3 = 3$ the vertical coordinate is $\frac{2}{9}\sqrt{11}$ (omitting the factor $c_3 = 3$ gives $(10 / 9)^2 + (\frac{2}{3}\sqrt{11})^2 = 496 / 81 \neq (1 + 1 / 3)^2 = 16 / 9$).
   - *Lean verification*: `circleCenter3_1_2_3` proves `circleCenter3 1 2 3 = (10 / 9, 2 / 9 * Real.sqrt 11)` and `circleCenter3_1_2_3_snd_ne` proves the inequality and failure of tangency in `Papers/arxiv-2503.08631/CircleGeometry.lean`.

2. **Section 4, Lemma 10, Equation (43) (`DescartesSteiner.tex`, line 620) — Off-diagonal Chebyshev indices in $(\mathbf{Auto}')^n$**
   - *Source text*: States $(\mathbf{Auto}')^n = \begin{pmatrix} S(n, 6) - 3 S(n - 1, 6) & 4 S(n, 6) \\ 2 S(n, 6) & S(n, 6) - 3 S(n - 1, 6) \end{pmatrix}$ for $n \in \mathbb{Z}$.
   - *Discrepancy and repair*: The off-diagonal entries require index $n - 1$ rather than $n$, namely $4 S(n - 1, 6)$ and $2 S(n - 1, 6)$. At $n = 1$, the printed formula evaluates to $\begin{pmatrix} 3 & 24 \\ 12 & 3 \end{pmatrix}$ (determinant $-279 \neq 1$) rather than $\mathbf{Auto}' = \begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix}$, and disagrees with $(\mathbf{Auto}')^n$ for all $n \in \mathbb{Z}$.
   - *Lean verification*: `coe_matrixAutoPrimeSL_zpow` proves the corrected identity for all $n \in \mathbb{Z}$, while `coe_matrixAutoPrimeSL_pow_one_ne_literal` and `coe_matrixAutoPrimeSL_zpow_ne_literal` formalize the counterexamples in `Papers/arxiv-2503.08631/IndefiniteForms.lean`.

3. **Section 4A, Corollary 5 b) (`DescartesSteiner.tex`, lines 883–886, 892–893) — Boundary case $a = 2$ for $0 < X' < \widehat{Y}'$**
   - *Source text*: States that for every representable $a$ in Equation (55) (Lemma 18 a), which includes $a = 2$, each conjugate pair contains a fundamental proper solution $(X', \widehat{Y}')$ with $0 < X' < \widehat{Y}' < \sqrt{a}$, giving $2^{P_1 + P_7 - 1}$ solutions.
   - *Discrepancy and repair*: For $a = 2$, the unique fundamental proper solution in $|X| < \widehat{Y}$ is $(0, 1)$, so $0 < X' < \widehat{Y}'$ has zero solutions (this case is separately excluded later on line 1007). Strict positivity $0 < X'$ and the exact count $2^{P_1(a) + P_7(a) - 1}$ hold for every solvable $a \ge 3$.
   - *Lean verification*: `fundProperIndefSolutions_two` verifies `fundProperIndefSolutions 2 = {(0, 1)}` and `posFundProperIndefSolutions 2 = ∅`, and `card_posFundProperIndefSolutions` proves the $a \ge 3$ result in `Papers/arxiv-2503.08631/IndefiniteOrbits.lean`.

4. **Section 4, Case ii) and Section 4C (`DescartesSteiner.tex`, lines 780, 980) — Printed upper bounds on $k$**
   - *Source text*: States $1 \le k < \sqrt{2 x^2 + y^2}$ (line 780) and $1 \le k < \sqrt{X^2 + Y^2}$ (line 980) for Case ii) ($q = c_3 - k < c_3$, $X = y - x$, $Y = x + y$).
   - *Discrepancy and repair*: Both upper bounds fail for primitive Case ii triples appearing in the paper's own tables, including `[2, 3, 15]` ($q = 9$, $k = 6 > \sqrt{26} > \sqrt{17}$, Table 2 line 1445 / Table 4 line 1595) and `[1, 4, 33]` ($q = 13$, $k = 20 > \sqrt{34} > \sqrt{18}$, Table 2 line 1448 / Table 4 line 1616).
   - *Lean verification*: `caseII_k_bound_counterexamples` formalizes both counterexamples in `Papers/arxiv-2503.08631/DistinctSubRoot.lean`.

5. **Section 4C, Proposition 8, Example 13, and Section 4, Case iii), Proposition 9 (`DescartesSteiner.tex`, lines 984, 1005, 1021, 1058, 1060, 1062, 1064, 1156) — Omitted Type d, shared prime divisors, and Example 13 slips**
   - *Coprime-improper fourth class (Type d)*: Line 984 (carried over to Proposition 9 on line 1156) asserts that doubly improper solutions of $X^2 - 2 \widehat{Y}^2 = -a$ and $t^2 + 2 k^2 = a$ cannot yield primitive curvature triples. In fact, primitivity of $[c_1, c_2, c_3]$ holds if and only if $\gcd(\gcd(X, \widehat{Y}), \gcd(t, k)) = 1$ (`caseII_gcd_one_iff_coprime`, `caseIII_gcd_one_iff_coprime`), yielding a genuine fourth class (Type d: $g_1 = \gcd(X, \widehat{Y}) > 1$, $g_2 = \gcd(t, k) > 1$, $\gcd(g_1, g_2) = 1$, $b \ge 1$) alongside Types a–c (`caseII_type_classification`, `caseIII_type_classification`). Counterexamples: `[4, 13, 61]` in Case ii (`caseII_type_d_counterexample_4_13_61`, $g_1 = 9, g_2 = 7, b = 1$) and `[55, 67, 82]` in Case iii (`caseIII_type_d_counterexample_55_67_82`, $g_1 = 3, g_2 = 7, b = 34$), plus $b = 1$ and $b = 2$ instances (`caseIII_type_d_b_one_583_610_658`, `caseIII_type_d_b_two_12_148_157`).
   - *Shared primes $p \equiv 1 \pmod 8$ between $A$ and $\tilde{a}$*: Lines 1005 and 1021 (and line 1156) assert $P_1' + P_1'' = P_1$ for prime divisors $p \equiv 1 \pmod 8$ of $A$ and $\tilde{a}$ in $a = A^2 \tilde{a}$. However, the same prime $p \equiv 1 \pmod 8$ can divide both $A$ and $\tilde{a}$, as verified for $17$ in Case ii Type c `[2, 18, 95]` at $a = 9826 = 17^2 \cdot 34$ (`caseII_shared_prime_counterexample_2_18_95`, $1 + 1 \neq 1$) and Case iii Type b `[77, 128, 149]` at $a = 44217 = 51^2 \cdot 17$ (`caseIII_shared_prime_counterexample_77_128_149`).
   - *Example 13 arithmetic and solution slips*: For $a = 2 \cdot 17^3 = 9826$, line 1058 concludes there is no Type a solution from $2 \mid (X, Y) = (16, 26)$, whereas `[5, 21, 96]` ($q = 51 < 96$) is a valid primitive Type a triple (`example_13_type_c_9826`), and line 1060 writes $17 \cdot (4, 5) = (66, 85)$ instead of $(68, 85)$. For $a = 240737 = 7^2 \cdot 17^3$ (line 1062), the second fundamental solution is $(151, 363)$ with $Y_2 = 125$, rather than $(115, 363)$ ($115^2 - 2 \cdot 363^2 \neq -240737$) with $Y_2 = 98$ (`example_13_type_c_240737`). On line 1064, `[36, 45, 464]` has $a = 7^2 \cdot 17^3 = 240737$, not $34391 = 7 \cdot 17^3$ (which admits no Case ii primitive $DS$-triple, `example_13_type_c_34391_erratum`).
   - *Lean verification*: `Papers/arxiv-2503.08631/DistinctSubRoot.lean` and `Papers/arxiv-2503.08631/DistinctSuperRoot.lean`.

6. **Section 4, Case iii), Lemma 20 (`DescartesSteiner.tex`, line 1107) — Strictness of $k < \sqrt{(a - 1) / 2}$**
   - *Source text*: Infers the strict bound $k < \sqrt{(a - 1) / 2}$ from $t^2 > 0$.
   - *Discrepancy and repair*: Since $t > 0$ permits $t = 1$, equality $k = \sqrt{(a - 1) / 2}$ occurs, e.g., at $a = 73$ with $(X, \widehat{Y}, t, k) = (5, 7, 1, 6)$. The valid general bound for $t > 0$ is $k \le \sqrt{(a - 1) / 2}$ (with $k < \sqrt{a / 2}$), while strict inequality $k < \sqrt{(a - 1) / 2}$ holds whenever $t \ge 2$.
   - *Lean verification*: `caseIII_k_bounds` and `caseIII_k_lt_sqrt_sub_one_counterexample_73` in `Papers/arxiv-2503.08631/DistinctSuperRoot.lean`.

7. **Section 4, Case iii), Lemma 23 Conjecture and Example 14 Type c iii) (`DescartesSteiner.tex`, lines 1125, 1147–1152, 1260)**
   - *Family II curvature conjecture and reformulated inequality*: The geometric conjecture ($c_3 < c_2$, equivalently $X_i > t - 2 k$, at $i = i'' + 1$ in Family II) holds unconditionally (`caseIII_familyII_conjecture_true`). However, the standalone inequality $X'(3 X' - 4 \widehat{Y}') + t^2 \ge 0$ stated on line 1151 (derived from $\widehat{Y}' - X' \ge k$) fails even for primes $a \equiv 1 \pmod 8$ with $t - 2 k > 0$, e.g., at $a = 113$ with $(X', \widehat{Y}') = (7, 9)$ and $(t, k) = (9, 4)$ ($t - 2 k = 1 > 0$, $7(21 - 36) + 81 = -24 < 0$, while $c_2 = 16 > 9 = c_3$) and at $a = 41$ (`caseIII_conjecture_ineq_counterexample_113`, `caseIII_conjecture_ineq_counterexample_41`).
   - *Example 14 Type c iii) (`DescartesSteiner.tex`, line 1260)*: For $a = 28322 = 7^2 \cdot 17^2 \cdot 2$ with Family I solutions $(44, 123)$ and $(96, 137)$, line 1260 lists $(624, 457)$ and $(220, 219)$ as the first positive Family II elements; in fact $(624, 457)$ is the Family I step `familyIOrbit 44 123 1` (Family II is `(360, 281)`), and $(220, 219)$ does not solve $X^2 - 2\widehat{Y}^2 = -28322$ ($220^2 - 2 \cdot 219^2 = -47522$), whereas `familyIIOrbit 96 137 1 = ![260, 219]`.
   - *Lean verification*: `Papers/arxiv-2503.08631/DistinctSuperRoot.lean` (`example_14_type_c_28322`).

## Source & Attribution

- **Title**: *On Positive Integer Descartes-Steiner Curvature Quintuplets*
- **Author(s)**: Wolfdieter Lang
- **Copyright**: Copyright © 2025 Wolfdieter Lang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08631 (`arXiv:2503.08631`, version `arXiv:2503.08631v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, geometric constructions, lemmas, propositions, corollaries, examples, and the Family II curvature conjecture in `arXiv:2503.08631v1` are formalized inside `namespace Papers.arxiv_2503_08631` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses. The formalization reuses canonical upstream representations from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.NumberTheory.BinaryQuadraticForm`, `PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.GaussReduction`, `Mathlib.NumberTheory.Pell`, `Mathlib.RingTheory.Polynomial.Chebyshev`, `Mathlib.NumberTheory.PythagoreanTriples`, `Mathlib.Data.Nat.Totient`, and `ZMod` quadratic reciprocity).

Scope notes:
- Empirical search tables (`Table 1`–`Table 6`) beyond the cited benchmarks, structural checks (`table2_c3_eight_empty`), and Examples 1–14 are not tabulated row-by-row; embedded illustration files (`Figures 1–6`) are formalized analytically via their exact center, radius, area, and common-tangent coordinates.
- Seven verified statement discrepancies in `arXiv:2503.08631v1` — together with compiling counterexamples and adjusted formulations, as well as the unconditional proof of the Family II curvature conjecture from Lemma 23 — are documented in `## Formalization Notes`.

Summary of formalized mathematical content:

1. **Four-circle polynomial, $DS$-triples, and planar circle geometry (Sections 1–2)**:
   - `descartesSteinerPoly`, `IsDSTriple`, `IsPrimitiveDSTriple`, Propositions 1–3, parity modulo $4$, pairwise-sum coprimality, and the distinct-curvature trichotomy (`Basic.lean`).
   - Cartesian centers $M_1, M_2, M_3$, degenerate straight-line criterion $c_3 = c_1 + c_2 + 2\sqrt{c_1 c_2}$, Sawaguchi–Seki area formulas $\hat{F}(a)/\pi$ and $\hat{F}'(a)/\pi$, complex Descartes equation and fourth/fifth circle centers $M_{4,\pm}$ (`CircleGeometry.lean`), and the Thales common-tangent construction with unique single-point disk contact (`CommonTangent.lean`).
2. **Equal-curvature and degenerate $DS$-triples (Section 3)**:
   - Complete Type I / Type II parametrization of primitive $[c, c, d]$ and $[c, d, d]$ triples via primitive Pythagorean parameters $(n, m) \in \mathcal{M}$, $\varphi(2 n)/2$ fiber counts, and infinite families (Definition 2, Lemma 1, Proposition 4, Corollary 1, `EqualCurvatures.lean`).
   - AM–GM bound $4\sqrt{c_1 c_2} \le c_3$, $[M^2, N^2, (M + N)^2]$ classification of primitive degenerate triples ($c_{4,-} = 0$, Proposition 5), and Euler totient multiplicity $m_3(n) = \varphi(n)/2$ for $n \ge 3$ (Proposition 6, `DegenerateTriples.lean`).
3. **Binary quadratic forms, Pell orbits, and congruence root-counting (Section 4, 4A, 4B)**:
   - Reduction of Case i ($q = c_3$) to $x^2 + 6 x y + y^2 = s^2$ and $X^2 - 2 Y^2 = -s^2$, triangular-number form, half-reduced right-neighbor chains reaching Gauss-reduced forms, discriminant-$8$ cycle, automorphic matrices $\mathbf{Auto}$ and $\mathbf{Auto}'$, and Chebyshev $S(n, 6)$ power formulas (`IndefiniteForms.lean`).
   - Hensel lifting and CRT root-counting for $j^2 \equiv \pm 2 \pmod m$ (`CongruenceRoots.lean`), discriminant-$-8$ definite reduction and unique reduced form `[1, 0, 2]` with Lemma 19 (`DefiniteForms.lean`), and Equation (39) orbits, Lemma 18, Corollary 5, and Family I/II orbit structure (`IndefiniteOrbits.lean`).
4. **Distinct-curvature classifications: Cases i, ii, and iii (Section 4, 4C)**:
   - Case i ($q = c_3$): Lemmata 8 and 11–14, Corollary 3, Proposition 7 ($2^{P_1(s) + P_7(s) - 1}$), and the bijection with primitive Case i $DS$-triples (`DistinctEqualRoot.lean`).
   - Case ii ($q < c_3$): Lemmata 15–17, Corollary 4, Note 3, repaired four-type classification including coprime-improper Type d (Proposition 8), and Example 13 (`DistinctSubRoot.lean`).
   - Case iii ($q > c_3$): Equation (63), Lemmata 20–23, unconditional proof of Lang's Family II curvature conjecture ($c_3 < c_2$ at $i = i'' + 1$), repaired four-type classification (Proposition 9), and Example 14 (`DistinctSuperRoot.lean`).

## Module Map

- `Papers/arxiv-2503.08631/Basic.lean`: four-circle quadratic equation, `IsDSTriple`, `IsPrimitiveDSTriple`, Propositions 1–3, and the Case i/ii/iii trichotomy.
- `Papers/arxiv-2503.08631/CircleGeometry.lean`: Cartesian centers, straight-line criterion, Sawaguchi–Seki area formulas, complex Descartes equation, and fourth/fifth circle centers.
- `Papers/arxiv-2503.08631/CommonTangent.lean`: Thales common-tangent line and single-point tangency to all three circles in the degenerate case.
- `Papers/arxiv-2503.08631/EqualCurvatures.lean`: Definition 2, Lemma 1, Proposition 4, Corollary 1, Example 2, and Note 1.
- `Papers/arxiv-2503.08631/DegenerateTriples.lean`: AM–GM bound, Proposition 5, Proposition 6 ($m_3(n)$), and Example 3.
- `Papers/arxiv-2503.08631/IndefiniteForms.lean`: Lemmata 2–6, 9, 10, Corollary 2, Example 4, Gauss reduction chains, and Chebyshev matrix powers.
- `Papers/arxiv-2503.08631/CongruenceRoots.lean`: Hensel lifting and CRT enumeration for $j^2 \equiv \pm 2 \pmod m$.
- `Papers/arxiv-2503.08631/DefiniteForms.lean`: Section 4B positive definite forms of discriminant $-8$, Equation (58), Lemma 19, and Examples 10–12.
- `Papers/arxiv-2503.08631/IndefiniteOrbits.lean`: Lemma 7, Equation (39), Section 4A (Lemma 18, Corollary 5), Family I/II orbits, and Examples 5, 6, and 9.
- `Papers/arxiv-2503.08631/DistinctEqualRoot.lean`: Lemmata 8, 11–14, Definition 3, Corollary 3, Proposition 7, Case i $DS$-triple bijection, and Examples 7–8.
- `Papers/arxiv-2503.08631/DistinctSubRoot.lean`: Section 4 Case ii (Lemmata 15–17, Corollary 4, Note 3), amended Proposition 8 (Types a–d), and Example 13.
- `Papers/arxiv-2503.08631/DistinctSuperRoot.lean`: Section 4 Case iii (Equation (63), Lemmata 20–23), unconditional Family II theorem, amended Proposition 9 (Types a–d), and Example 14.
- `Papers/arxiv-2503.08631.lean`: top-level umbrella module re-exporting all 12 submodules.
- `## Formalization Notes`: documented statement discrepancies, Lean counterexamples, and amended formulations.
