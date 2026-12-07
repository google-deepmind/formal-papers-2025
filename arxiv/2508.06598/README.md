# Formalization of `arXiv:2508.06598`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Vladimir Gurvich and Mariya Naumova, *On pairs of triangular numbers whose product
is a perfect square and pairs of intervals of successive integers with equal sums of squares*
(`arXiv:2508.06598v4`). All declarations reside in `namespace Papers.arxiv_2508_06598`, using
canonical `Mathlib` and `PaperLib` results (`Finset.Icc`, `IsSquare`, `PythagoreanTriple`,
`Pell.Solution₁`, `Pell.IsFundamental`, `Pell.Solution₁.x_pow_eq_chebyshevT`, `Polynomial`,
`Polynomial.Chebyshev.T`, `Nat.doubleFactorial`, `Nat.choose`, `Squarefree`, and
`Filter.Tendsto`).

## Source & Attribution

- **Title**: *On pairs of triangular numbers whose product is a perfect square and pairs of intervals of successive integers with equal sums of squares*
- **Author(s)**: Vladimir Gurvich, Mariya Naumova
- **Copyright**: Copyright © 2026 Vladimir Gurvich, Mariya Naumova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06598 (`arXiv:2508.06598v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every compiled definition, observation, lemma, proposition, theorem, polynomial construction,
bijection, worked table, and counterexample in `main.tex`
(`arXiv:2508.06598v4`, up to `\end{document}` at line 3160) is formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axiomatized theorems or
open-conjecture hypotheses:

- **Section 1 (`oddRad`, basic rows, and Table 2, `main.tex:153–405`)**: `OddRadicalBasicRows.lean`
  formalizes the odd radical partition of `ℤ_+` and triangular numbers (Observations 1 and 2), the
  Pell reduction (Equations (1)–(2)), exclusion of `d = 2` and infinitude for every squarefree
  `d ≠ 2` (Proposition 1, `main.tex:291–298`), polynomial rows `k_i = polyKNat i k`, the subset
  property `row_subset_of_mem`, the fundamental-solution characterization of basic rows, the 1-to-1
  equivalence `basicRowEquivSquarefreeNeTwo`, and completeness `isSquarePair_iff_exists_basicRow`
  for all square pairs. `TableConjectures.lean` verifies all `8 × 9` `k_i` entries of Table 2
  (`main.tex:358–381`) and proves `row_eight_mem_iff_even` and `row_eight_proper_subset_row_one`.
- **Section 8.5 (`k = 1`, Lucas' Square Pyramid equation, `main.tex:2347–2372`)**: We prove the
  single-square interval-sum equivalence `equalIntervalSumSq_one_right` and Lucas' Square Pyramid
  identity `1^2 + ⋯ + 24^2 = 70^2` (`lucas_square_pyramid`, `equalIntervalSumSq_lucas_pyramid`).
  As in the source preprint, the complete elliptic-curve classification of all solutions to this
  equation is a literature citation to Bremner, Stroeker, and Tzanakis (1997, *J. Number Theory*
  62:1, 39–70) rather than a theorem proved in the preprint.
- **Tables 4 and 5 (Sections 8.6–8.7, `main.tex:2387–2986`)**:
  - For Table 4 (`j = 0`, `1 ≤ m, k ≤ 100`), `table4_rational_and_integer_solutions`,
    `table4_box_discriminant_isSquare_iff`, and `table4_box_complete` verify all 10 listed `(m, k)`
    pairs, 20 rational roots, and 11 integer solutions, prove exhaustiveness across all `10^4` pairs
    in `[1, 100]^2` via `checkDiscBox`, and `not_isSquare_discriminant_zero_of_lt_seven` /
    `not_exists_equalIntervalSumSq_zero_of_lt_seven` unconditionally prove nonexistence for
    `0 < m < 7` and `k ≥ 1`.
  - For Table 5 (`1 ≤ j ≤ 18`, `1 ≤ m, k ≤ 100`), `table5_counts`, `table5_entries_bounds`,
    `table5_nodup`, `table5_entries_verified`, `table5_int_solutions_verified`,
    `table5_int_solutions_complete_in_entries`, `table5_box_discriminant_isSquare_iff`, and
    `table5_box_complete` verify all 139 quadratic triples (275 table rows), all 138 integer-root
    solutions, domain bounds, deduplication, mutual consistency, and full exhaustiveness across all
    `1.8 × 10^5` triples in `[1, 18] × [1, 100]^2`.
- **Open problems and excluded `%`-commented `v4` draft text**: The general classification of
  `s`-vector type-(i)/(ii) solutions for `s ≥ 2` in Section 7 (`main.tex:1778`) remains open in
  the paper. In `v4`, the earlier bi-Pythagorean conjecture and the abstract same-parity remark
  were removed, while the "Summary and conjectures" section (including the earlier main uniqueness
  conjecture at `main.tex:1677–1681`, resolved in Section 1 via `oddRad` basic-row uniqueness
  `basicRow_inj_oddRad`, and the IMC 2025 remark at `main.tex:1682–1694`) was `%`-commented out
  and is therefore excluded from the compiled `v4` scope. `TableConjectures.lean` retains the
  verified non-polynomial bi-Pythagorean opposite-parity examples (`(8, 41)`, `(8, 1673)`,
  `(8, 57113)` in `row_eight_opposite_parity_exceptions`) as Section 8.4.3 / Table 2 facts.
- **Compiled TeX scope & source notes**: Draft `%`-comments and post-`\end{document}` notes in
  `main.tex` are excluded. Statement and typographical discrepancies
  in the compiled `v4` preprint are documented with compiling counterexamples and repaired
  statements in [Formalization Notes](#formalization-notes).

## Module Structure

Root export barrel: [`Papers/arxiv_2508_06598.lean`](Papers/arxiv_2508_06598/).

1. `Defs.lean` — Core definitions (`intervalSumSq`, `EqualIntervalSumSq`, `quadCoeffA/B/C`,
   `discriminant`, `triangularNumber`, `quadraticNumber`, `IsSquareTriangular`, `IsSquarePair`,
   `IsBiPythagoreanPair`, `pellX`, `sqTriangularIndex`, `pellTD`, `IsNearIsoscelesTriple`,
   `evenCoeffA/B/C`, `oddCoeffA/B/C`, `polyA/B/C/J`) and `@[simp]` / `_def` / `_iff` APIs.
2. `IntervalReduction.lean` — Sections 3 & 8.1–8.4.1: overlap cancellation
   (`overlap_reduction_gap_eq_card`) and WLOG reduction to `EqualIntervalSumSq j m k n`
   (`0 ≤ j, m`, `0 < k`), quadratic transformation and discriminant formulas over `ℚ` and `ℤ`,
   Dostor's (1879) identity (`k = 1..6` examples), `m = 0` root equivalences, consecutive-product
   non-squareness (`a(a+1)(a+2)`, `a(a+1)(a+2)(a+3)`), and Section 8 / Observation 5 counterexamples.
3. `PellPythagorean.lean` — Sections 2 & 8.4.2–8.4.3: Euler–Pell theory of square triangular
   numbers via `Pell.Solution₁ 2`, Binet formula and ratio limit `1 + √2`, near-isosceles
   Pythagorean triples and bijection with positive square-triangular indices, second-root repair,
   and bi-Pythagorean pairs (`(8, 41)`).
4. `EvenIdentities.lean` — Sections 3–4: binomial rewritings, double-factorial unification, coupled
   recurrences, shifted Chebyshev ODE (`2 C_{2ℓ}(X) - 1 = T_{2ℓ+1}(2X + 1)`), existence and
   positive-coefficient uniqueness for `i = 2ℓ`, and small-`t` / `τ = 1, 2` formulas.
5. `OddIdentities.lean` — Sections 3 & 5: odd-index (`i = 2ℓ + 1`) binomial/factorial theory,
   unified Chebyshev representation `2 C_i(X) - 1 = T_{i+1}(2X + 1)`, natural-number `polyJNat`
   square-pair API, uniqueness, and small-`t` / `τ = 1, 2` specializations + repairs.
6. `SmallIndexIdentities.lean` — Sections 6 & 8.4.4: explicit polynomial and `Π_i` identities for
   `1 ≤ i ≤ 8`, `i = 3` cubic derivation `(a₀ - 2)^2 (a₀ - 4) = 0`, exact integer root
   classifications for `1 ≤ i ≤ 5`, and `i = 1` consecutive-square sum examples (`k = 1..4`).
7. `ExtensionsDiscriminant.lean` — Sections 7 & 8.5–8.7: `s`-vector type-(i)/(ii) extensions
   (`s = 1`, `2 ↔ 3` swap including `(3, 24)` note, Euler doubling, 8 sporadic `s = 2` pairs),
   `k = 1` & Lucas' Square Pyramid identity, denominator divisibility into `2(m + 1)`,
   `j = 0, m > 0` bounds and `0 < m < 7` nonexistence, box-complete Table 4 verification, and
   Table 5 degenerate `D = 0` unique integer roots.
8. `TableFive.lean` — Section 8.7: box-complete exhaustive verification across `[1, 18] × [1, 100]^2`
   of all 139 `(j, m, k)` entries (275 rows) and 138 integer-root solutions in Table 5.
9. `TableConjectures.lean` — Sections 1 & 8.4.3: `8 × 9` Table 2 (`k_i`) verification, Chebyshev
   row-index law `t_r + j_i(t_r) = t_{r(i+1)}`, monotonicity and exponential/cubic growth bounds,
   row `k = 8` even characterization (`row_eight_mem_iff_even`), proper subset relation
   `row_eight_proper_subset_row_one`, non-polynomial bi-Pythagorean exceptions, and intra-row
   square pairs (`isSquarePair_row_diff`).
10. `TailIdentities.lean` — Remaining Section 3–8 results: Section 8.3 `j = 0` `R` specialization
    repair, Section 8.4.1 real-root `Real.sqrt` characterization (`m = 0`), Section 8.4.2 Euclid
    Pythagorean triple parametrization, Section 3 even/odd `j_i` subscript correspondence,
    Sections 4–5 `τ = 3, 4, 5` near-leading coefficient formulas and convolutions, Section 6 `i = 3`
    derivation typo, and Section 8.6 `m = 4, 5, 6` discriminant repairs.
11. `GeneralConvolutions.lean` — Section 8.1 discriminant square-root counterexample, Section 3
    generalized `E_i` polynomial rigidity (`E = 1` over `ℕ`, `ℤ[X]`, and `IsUnit E` over `ℚ[X]`)
    and impossibility of swapped forms over `ℝ[X]`, and Sections 4–5 general-index (`t = 2u, 2u + 1`
    and `τ = 2u, 2u + 1`) coefficient convolution identities and counterexamples.
12. `OddRadicalBasicRows.lean` — Section 1 (`main.tex:153–405`): `oddRad` equivalence partition of
    `ℤ_+` and triangular numbers (Observations 1 and 2), Pell reduction (Equations (1)–(2)),
    `d = 2` exclusion (`not_exists_pell_eq_b_two`) and infinitude for squarefree `d ≠ 2`,
    polynomial rows `polyKNat` (`k_0..k_6`, `row_subset_of_mem`), fundamental-solution
    characterization of basic rows (`isBasicRow_iff_isFundamental`, `isBasicRow_iff_minimal`),
    bijection `basicRowEquivSquarefreeNeTwo`, and completeness `isSquarePair_iff_exists_basicRow`.

## Verification

Verified on Lean `v4.36.0` (`module` system) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2508_06598
```

## Formalization Notes

This section records typographical and mathematical discrepancies identified during the Lean 4
formalization of Vladimir Gurvich and Mariya Naumova, *On pairs of triangular numbers whose product
is a perfect square and pairs of intervals of successive integers with equal sums of squares*
(`arXiv:2508.06598v4`, source file `main.tex` up to `\end{document}`
at line 3160). Note that `v4` resolved several earlier `v3` typos (removing the earlier
bi-Pythagorean conjecture, the abstract's same-parity parenthetical and `D = Π(k, j)` mention,
Dostor's trailing `= 0` at line 1883, the swapped `j_{2ℓ+1}`/`j_{2ℓ}` subscripts at lines
659–662, the `k_6 - k` outer brackets at line 1624, and the second `τ = 3, 4` even convolution
displays at lines 1096–1097 and 1115–1116). Each remaining `v4` discrepancy below cites its exact
compiled location, supplies a compiling counterexample theorem inside
`namespace Papers.arxiv_2508_06598`, and points to the repaired statement proved in the library.

1. **Section 8 introduction `m = 0` discriminant shorthand `D = Π(k, j)`** (`main.tex:1796`)
   - *Discrepancy*: In the Section 8 introduction (line 1796), the paper writes `D = Π(k, j)`
     for `m = 0` rather than `D(j, 0, k) = 4 Π(k, j)` (which is stated accurately in Section
     8.4.1, lines 1999 and 2025). At `(j, k) = (0, 1)`, `D(0, 0, 1) = 16 ≠ 4 = Π(1, 0)`.
   - *Counterexample and repair*: `discriminant_zero_middle_paper_counterexample` and
     `discriminant_zero_middle` (`IntervalReduction.lean`).

2. **Observation 5 intersection-overlap gap parameter** (`main.tex:1825–1826`)
   - *Discrepancy*: In the proof of Observation 5 (Section 8.1), lines 1825–1826 assert that after
     deleting the overlap of two intersecting intervals, `j` equals the size `s` of the intersection
     plus `1`. When `[a₁, b₁]` and `[a₂, b₂]` overlap (`a₁ < a₂ ≤ b₁ < b₂`) with intersection
     `[a₂, b₁]` of cardinality `s = b₁ - a₂ + 1 ≥ 1`, deleting the intersection leaves
     `[a₁, a₂ - 1]` and `[b₁ + 1, b₂]` at endpoint distance `(b₁ + 1) - (a₂ - 1) = s + 1 = j + 1`,
     so **`j = s`** rather than `s + 1`. At `I₁ = [-5, 5]` and `I₂ = [5, 7]`, the overlap `{5}` has
     size `1`, and the deleted intervals `[-5, 4]` and `[6, 7]` satisfy
     `EqualIntervalSumSq 1 7 2 2` (`j = 1 ≠ 1 + 1`, while `EqualIntervalSumSq 2 7 2 2` fails).
   - *Counterexample and repair*: `overlap_reduction_gap_eq_card`,
     `observation1_overlap_gap_paper_counterexample`, and `intervalSumSq_eq_classification`
     (`IntervalReduction.lean`).

3. **Quadratic discriminant square-root typo** (`main.tex:1855–1858`)
   - *Discrepancy*: Section 8.1 defines `D = √(b^2 - 4ac)` alongside
     `n = (-b ± √D)/(2a)` instead of `D = b^2 - 4ac`. At `(j, m, k) = (0, 0, 1)`,
     `b^2 - 4ac = 16 ≠ √16 = 4`, and substituting `D = √16` into `(-b + √D)/(2a)` yields `2`
     (which fails `EqualIntervalSumSq 0 0 1 2`) rather than the true root `3`.
   - *Counterexample and repair*: `discriminant_sqrt_typo_counterexample`
     (`GeneralConvolutions.lean`), and `discriminant_eq_quadCoeff_rat` / `quad_rat_eq_zero_iff_of_sq`
     (`IntervalReduction.lean`, `ExtensionsDiscriminant.lean`).

4. **Right-hand side `R` specialization at `j = 0`** (`main.tex:1955`)
   - *Discrepancy*: Following Equation (20), `R = k(j + k)(j + 2k + 2n + 1)`, line 1955 prints
     "In particular, `R = k(k + 1)` if `j = 0`" instead of `R = k^2 (2k + 2n + 1)`. At `k = 1,
     n = 3`, the sum evaluates to `9 ≠ 1(1 + 1) = 2`.
   - *Counterexample and repair*: `sum_sq_sub_sq_zero_left_paper_counterexample` and
     `sum_sq_sub_sq_zero_left` (`TailIdentities.lean`).

5. **Second root `n'_i` near-isosceles Pythagorean triple sign typo** (`main.tex:2121–2124`)
   - *Discrepancy*: For `i > 1`, line 2123 writes that
     `n'_i = (j_i + 1) - √(2(j_i + 1)(j_i + 2))` generates the triple
     `(-n_{i-1} + 1, -n_{i-1}, -(n_{i-1} + j_{i-1} + 2))`. Since `n'_i = -(n_{i-1} + 1)`, the
     consecutive legs are `(-(n_{i-1} + 1), -n_{i-1})`; at `i = 2` (`n_1 = 3, j_1 = 0`), the
     printed tuple `(-2, -3, -5)` satisfies `(-2)^2 + (-3)^2 = 13 ≠ 25 = (-5)^2`.
   - *Counterexample and repair*: `second_root_paper_formula_counterexample` and
     `second_root_nearIsosceles_repaired` (`PellPythagorean.lean`).

6. **Euclid Pythagorean triple first-leg square typo** (`main.tex:2156`)
   - *Discrepancy*: Line 2156 prints `a^2 = y^2 - z^2, b = 2yz, c = y^2 + z^2` instead of
     `a = y^2 - z^2`. For `(a, b, c) = (3, 4, 5)` and `(y, z) = (2, 1)`, `3^2 = 9 ≠ 2^2 - 1^2 = 3`.
   - *Counterexample and repair*: `euclid_pythagorean_triple_paper_counterexample` and
     `euclid_pythagorean_triple` (`TailIdentities.lean`).

7. **Even-index (`i = 2ℓ`) convolution displays and `τ = 3, 4, 5` coefficient formulas**
   (`main.tex:828–829, 1004, 1012–1014, 1021–1025, 1031–1037, 1089, 1108, 1127–1128, 1139`)
   - *Discrepancy*:
     - At `t = 2u` (lines 828–829), the `B`-convolution omits the penultimate term
       `2 b_{u-1} b_{u+1}` (`ℓ = 4, u = 2, t = 4`: `114048 ≠ 78208`).
     - At `τ = 3`, the earlier `B`-convolution display (line 1004) omits `2 b_{ℓ-1} b_{ℓ-2}`
       (`ℓ = 3, t = 4`: `13440 ≠ 9600`; the second display at lines 1096–1097 was fixed in `v4`),
       and `b_{ℓ-3}` (line 1089) still prints `2^{2ℓ-8}` instead of `2^{2ℓ-6}` (`ℓ = 3`:
       `1 ≠ 1/4`).
     - At `τ = 4`, the earlier `B`-convolution display (lines 1012–1014) still prints
       `2 b_{ℓ-1} b_{ℓ-2}` instead of `2 b_{ℓ-1} b_{ℓ-2} + 2 b_{ℓ-1} b_{ℓ-3}` (`ℓ = 4, t = 5`:
       `329472 ≠ 293632`; the second display at lines 1115–1116 was fixed in `v4`), and `b_{ℓ-4}`
       (line 1108) still omits `/ 3` (`ℓ = 4`: `1 ≠ 3`).
     - At general `τ = 2u` (lines 1021–1025), the `B`-convolution omits `2 b_{ℓ-u+1} b_{ℓ-u-1}`
       (for `u ≥ 2`), and at general `τ = 2u + 1` (lines 1031–1037), the `B`-convolution repeats
       the `τ = 2u` indexing instead of `2 b_{ℓ-u} b_{ℓ-u-1}` without `b_{ℓ-u}^2` (`ℓ = 3, u = 1,
       t = 4`: `13440 ≠ 19712`).
     - At `τ = 5` (lines 1127–1128, 1139), `b_{ℓ-5}` prints a corrupted expression (`ℓ = 5`:
       `1 ≠ 42042`) instead of `(2^{2ℓ-11}/15)(2ℓ - 9)(ℓ - 4)(2ℓ - 7)(ℓ - 3)(2ℓ - 5)`, and
       `c_{2ℓ-4}` prints `2^{4ℓ-6}` instead of `2^{4ℓ-9}` (`ℓ = 5`: `8200192 ≠ 65601536`).
   - *Counterexamples and repairs*: `evenCoeff_tau_three_paper_counterexample`, `evenCoeff_sub_three`,
     `evenCoeff_sub_four_paper_counterexample`, `evenCoeff_sub_four`,
     `evenCoeff_sub_five_paper_counterexample`, `evenCoeff_sub_five` (`TailIdentities.lean`);
     `general_conv_paper_counterexamples`, `evenCoeffC_conv_two_mul`,
     `evenCoeffC_conv_sub_two_mul`, and `evenCoeffC_conv_sub_two_mul_add_one`
     (`GeneralConvolutions.lean`).

8. **Odd-index (`i = 2ℓ + 1`) Observation 4, small-`t`, `τ = 4, 5`, and general `t = 2u` displays**
   (`main.tex:1174, 1247–1248, 1268–1270, 1275, 1335, 1348–1349, 1405, 1424`)
   - *Discrepancy*:
     - Proof of Observation 4 (Section 5, line 1174): prints `b_t / 2^{2t+1}` instead
       of `b_t / 2^{2t-1}` (`ℓ = 0, t = 1` gives `b_1 = 2`, `2 / 8 = 1/4 ∉ ℤ`).
     - Small-`t` simplifications (lines 1268–1270, 1275): `a_1` and `a_3` carry an extra `(2ℓ + 1)`
       factor, `a_2` has `(2ℓ + 1)` instead of `(ℓ + 3)`, and `b_3` has `(ℓ - 2)` instead of the
       second `(ℓ + 1)` factor.
     - General `t = 2u` convolution (lines 1247–1248): ends with `(2 a_u a_{u-1} + a_u^2)` instead
       of `(2 a_{u-1} a_u + a_{u-1}^2)` (`ℓ = 1, u = 1, t = 2`: `80 ≠ 128`; `ℓ = 3, u = 2, t = 4`:
       `42240 ≠ 72704`).
     - Near-leading `τ = 4` (line 1405): the `A`-side omits `+ a_{ℓ-2}^2` (`ℓ = 4, t = 6`:
       `2329600 ≠ 1878016`).
     - Near-leading `τ = 5` (lines 1335, 1348–1349, 1424): `a_{ℓ-5}` prints `/ 45` instead of
       `/ 15` (`ℓ = 5`: `12 ≠ 4`); `b_{ℓ-4}` prints `/ 3` instead of `/ 15` with an extra `ℓ`
       (`ℓ = 5`: `72 ≠ 1800`); `b_{ℓ-5}` has an extra `ℓ` (`ℓ = 5`: `1 ≠ 5`); and `c_{2ℓ-3}` prints
       `2^{4ℓ-9}` instead of `2^{4ℓ-6}` (`ℓ = 5`: `60162048 ≠ 7520256`).
   - *Counterexamples and repairs*: `oddCoeffB_div_two_pow_add_one_not_int`,
     `oddCoeffB_div_two_pow_pos_nat`, `oddCoeffA_{one,two,three}_paper_counterexample`,
     `oddCoeffB_three_paper_counterexample`, `oddCoeffA_{one,two,three}`, `oddCoeffB_three`
     (`OddIdentities.lean`); `oddCoeff_tau_four_paper_counterexample`, `oddCoeff_sub_four`,
     `oddCoeff_sub_five_paper_counterexample`, `oddCoeff_sub_five` (`TailIdentities.lean`);
     `general_conv_paper_counterexamples` and `oddCoeffC_conv_two_mul` (`GeneralConvolutions.lean`).

9. **Small-index (`1 ≤ i ≤ 8`) displays, `i = 3` derivation, `i = 1, k = 4` sum, and `Π_7`**
   (`main.tex:1498, 1538–1539, 1553, 1567, 1584, 1641, 1651, 1658, 2254, 2262, 2287`)
   - *Discrepancy*:
     - Both displays for `Π_7` and `√Π_7` (lines 1498, 1651) omit the leading factor `8` inside
       `[8 k(k + 1)(2k + 1)(8k^2 + 8k + 1)(128k^4 + 256k^3 + 160k^2 + 32k + 1)]^2` (at `k = 1`, off
       by `64`).
     - In the `i = 3` coefficient derivation, lines 1538–1539 print `a_0^2 / 4 - a_0^2` (for
       `a_0^4 / 4 - a_0^2`) and `a_1^2 = a_0^2 - 2 a_0` (for `a_1 = a_0^2 - 2 a_0`), and line 1553
       prints `8 k(k + 1)(2k + 1)^2 + 1` instead of `16 k(k + 1)(2k + 1)^2 + 1` (`k = 1`: `145 ≠
       289`).
     - Section 6 step formulas added in `v4` omit the leading factor `k` in `k_7 - k` (line 1641)
       and print `k_8` rather than `k_8 - k` on the left-hand side of the `k_8 - k` expansion (line
       1658).
     - At `i = 1, k = 4` (line 2254), `680^2 + 681^2 + 682^2 + 683^2 + 684^2 = 761^2 + 762^2 +
       763^2 + 764^2 = 2,325,630`, printed as `2,325,690`.
     - Intermediate displays in Sections 6 and 8.4.4 print `k_2 - k = k[(4k)^2 + 3(4k) + 8]` /
       `j_2(k) = k[(4k)^2 + 3(4k) + 8]` (lines 1567, 2262, missing factor `6` on `4k`; `k = 1`:
       `48 ≠ 36`) and `k_3` / `k + j_3(k) = 8 √Π_1` (lines 1584, 2287, missing `(2k + 1)`; `k = 1`:
       `288 ≠ 96`).
   - *Counterexamples and repairs*: `pi7_paper_formula_counterexample`, `pi7_quadraticNumber_eq_sq`,
     `i3_cubic_conclusion_paper_counterexample`, `i3_cubic_conclusion_repaired`,
     `polyJ7_step_paper_counterexample`, `polyK8_step_paper_counterexample`,
     `i1_example_k4_paper_counterexample`, `i1_examples_one_to_four`,
     `polyJ2_paper_display_counterexample`, `polyJ3_step_paper_counterexample`
     (`SmallIndexIdentities.lean`); and `i3_coeff_derivation_paper_counterexample`
     (`TailIdentities.lean`).

10. **Inclusion of `(3, 24)` among non-swap, non-doubling `s = 2` type-(ii) examples**
    (`main.tex:1760–1765`)
    - *Discrepancy*: Lines 1760–1765 introduce eight `s = 2` type-(ii) examples as solutions
      *"that do not arise from the above two families"*, listing `2 · (3 · 4)(24 · 25) =
      (2^3 · 3 · 5)^2 = 120^2` first. However, lines 1737–1745 explicitly obtain the type-(i)
      solution `(2, 24)` (`60^2`) from `(3, 24)` via the `2 ↔ 3` entry swap (`![3, 24] =
      Function.update ![2, 24] 0 3`). Only the remaining seven listed pairs `(4, 9), (5, 15),
      (6, 27), (7, 63), (9, 80), (11, 32), (15, 120)` lie outside both families.
    - *Counterexamples and characterizations*: `type_two_3_24_swap_paper_counterexample`,
      `typeVec_swap_example_3_24_and_2_24`, and `sporadic_typeTwo_not_swap_or_euler_doubling`
      (`ExtensionsDiscriminant.lean`).

11. **Decimal square typo in sporadic `s = 2` type-(ii) pair `(7, 63)`** (`main.tex:1769`)
    - *Discrepancy*: Line 1769 prints `2 · (7 · 8)(63 · 64) = (2^5 · 3 · 7)^2 = 777^2`. The
      factored integer base `2^5 · 3 · 7` equals `672`, with `672^2 = 451584`, whereas
      `777^2 = 603729 ≠ 451584`.
    - *Counterexample and repair*: `type_two_7_63_paper_decimal_counterexample` and
      `sporadic_typeTwo_pairs_two` (`ExtensionsDiscriminant.lean`).

12. **Argument order and `(k + 4)` copy-paste typos in `D(0, m, k)` for `1 ≤ m ≤ 6`**
    (`main.tex:2435–2454`)
    - *Discrepancy*: Lines 2435–2454 print `D(m, 0, k)` instead of `D(0, m, k)` for `1 ≤ m ≤ 6`,
      and lines 2446, 2450, 2454 print `(2k(k + 4))^2` instead of `(2k(k + m + 1))^2` for
      `m = 4, 5, 6`.
    - *Counterexamples and repairs*: `discriminant_zero_four_five_six_paper_counterexamples` and
      `discriminant_zero_four_five_six` (`TailIdentities.lean`), alongside `discriminant_zero_left`
      and `discriminant_zero_small_m_bounds` (`ExtensionsDiscriminant.lean`).
