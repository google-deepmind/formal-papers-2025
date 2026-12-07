# Formalization of *Extending Recent Congruence Results on $t$-Schur overpartitions* (`arXiv:2508.16346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Extending Recent Congruence Results on $t$-Schur overpartitions*
- **Author(s)**: K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, S. Chandankumar
- **Copyright**: Copyright © 2025 K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, S. Chandankumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16346 (`arXiv:2508.16346v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This folder contains a formalization in Lean 4 (`v4.36.0`) of every definition, combinatorial bijection, $q$-series dissection, and congruence theorem in the compiled source `t-_Schur_Overpartions.tex` of `arXiv:2508.16346v1`. All declarations live inside `namespace Papers.arxiv_2508_16346`, compile with zero `sorry`s, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Several intermediate equations and three theorem-level statements (Theorem 1.1, Eq. (1.6); Theorem 4.2, Eq. (4.29); and Theorem 4.4, Eq. (4.79)) in the preprint contain typographical or algebraic errors as literally printed. For each discrepancy, a `0`-sorry counterexample theorem is proved under standard Lean axioms together with the sharp repaired theorem and all downstream results; see [Formalization Notes](#formalization-notes) for the complete item-by-item account.

## Module Architecture

- [Defs.lean](Papers/arxiv_2508_16346/Defs.lean): Combinatorial definitions of $t$-Schur partitions (`schurPartitions`, `schurCount`), distinct $t$-Schur partitions (`schurDistincts`), $t$-Schur overpartitions (`IsSchurOverpartition`, `schurOverpartitions`, `schurOverpartitionCount`), $r$-tuples (`schurOverpartitionTuples`, `schurOverpartitionTupleCount`), and their generating series on `PaperLib.Combinatorics.Overpartition.GeneratingSeries`.
- [GeneratingSeries.lean](Papers/arxiv_2508_16346/GeneratingSeries.lean): Infinite-product and denominator-free Euler-product generating function identities (Eqs. (1.2), (1.3)), built on `PaperLib.NumberTheory.QSeries.ThetaAsymptotics`.
- [Equivalences.lean](Papers/arxiv_2508_16346/Equivalences.lean): Combinatorial equivalences for $S_t(n)$ (2-regular $t$-distinct partitions and distinct parts not divisible by $t$), Nadji–Ahmia's $2n$-partition equivalence for $\overline{S_t}(n)$, explicit check $\overline{S_5}(6) = 8$, and non-vacuity witnesses for `IsSchurOverpartition`.
- [BinomialAndThetaPrelims.lean](Papers/arxiv_2508_16346/BinomialAndThetaPrelims.lean): Prime-power binomial congruence (Lemma 2.1, Eq. (2.5)), `Ring.inverse`/`expand` algebra, and triangular/quadratic theta identities.
- [CuiGuLiuWang.lean](Papers/arxiv_2508_16346/CuiGuLiuWang.lean): Ramanujan's general theta function $f(a,b)$ (`ramanujanF`), Cui–Gu $p$-dissections of $f_1$ (Lemma 2.11, Eq. (2.22)) and $\psi(q)$ (Lemma 2.12, Eq. (2.23)), and Liu–Wang's $p$-dissection of $f_1^3$ (Lemma 2.13, Eq. (2.24)).
- [TwoDissectionsBasic.lean](Papers/arxiv_2508_16346/TwoDissectionsBasic.lean): $2$-dissections Eqs. (2.6), (2.7), (2.14), (2.9), repaired Eq. (2.11) in the proof of Lemma 2.4 (with counterexample `gr_literal_false`), Eq. (2.10), and the $3$-dissection Eq. (2.19) of $\psi(q)$.
- [TwoDissectionsExtended.lean](Papers/arxiv_2508_16346/TwoDissectionsExtended.lean): $2$-dissections Eqs. (2.8), (2.11) (Lemma 2.5), (2.12), (2.13), and repaired Eq. (2.15) (with counterexample `inv_sq_mul_expand_three_sq_literal_false`).
- [ThreeDissections.lean](Papers/arxiv_2508_16346/ThreeDissections.lean): Ramanujan $\varphi/\psi$ Euler products and $3$-dissections Eqs. (2.16), (2.17), (2.18), (2.20), and (2.21), using `PaperLib.NumberTheory.QSeries.ThetaDissection`.
- [NadjiAhmiaAndTm1.lean](Papers/arxiv_2508_16346/NadjiAhmiaAndTm1.lean): Lemma 1.1 (Eqs. (1.4), (1.5)) and Theorem 1.1 (Eq. (4.1), repaired Eq. (1.6) with counterexample `tm1_literal_false`, Eqs. (1.7), (1.8)).
- [QuadraticVanishing.lean](Papers/arxiv_2508_16346/QuadraticVanishing.lean): Binary quadratic form divisibility modulo $p$, Legendre-symbol equivalences, and $p$-dissection coefficient vanishing theorems for $f_1 f_3$, $f_1 f_2$, $\psi(q)\psi(q^3)$, $\psi(q) f_d$, $f_d \psi(q^3)$, $f_1^3$, $\psi(q) f_1^3$, and $f_2^2$.
- [CongruencesS9Basic.lean](Papers/arxiv_2508_16346/CongruencesS9Basic.lean): Section 3 general congruence Theorem 3.1 (Eq. (3.1)), generating series Eq. (3.7), repaired Eq. (3.8) (with counterexample `tsp91_literal_false`), $6$-dissections Theorem 3.2 (Eqs. (3.4)–(3.6)), and congruences Theorem 3.3 (Eqs. (3.9)–(3.12)) modulo $8, 16, 32$.
- [CongruencesS9Families.lean](Papers/arxiv_2508_16346/CongruencesS9Families.lean): All 6 infinite prime families of Section 3 (Theorem 3.4 / Eq. (3.21), Theorem 3.5 / Eq. (3.34), Theorems 3.6–3.8 / Eqs. (3.36), (3.38), (3.39), and Theorem 3.9 / Eq. (3.41)) with their modulo-$3, 8, 16, 32$ reductions.
- [CongruencesS3Mod4And8.lean](Papers/arxiv_2508_16346/CongruencesS3Mod4And8.lean): Section 4 congruences Theorem 4.1 (Eqs. (4.2)–(4.4)) modulo $4$ and $8$ along with intermediate series identities Eqs. (4.5)–(4.25) (plus counterexamples and repairs for Eqs. (4.19) and (4.25)).
- [CongruencesS3Mod12And24.lean](Papers/arxiv_2508_16346/CongruencesS3Mod12And24.lean): Section 4 congruences Theorem 4.2 (Eqs. (4.26)–(4.36)) modulo $4, 8, 9, 12, 16, 24$ (including repaired Eq. (4.29) with `res23_literal_false`, repaired Eq. (4.41) with `s35n_literal_false`, repaired Eq. (4.54) with `s37n2_middle_literal_false`, the unnumbered congruence $\overline{S_3}(24n+14) \equiv 0 \pmod{8}$, Eq. (4.60), and Eq. (4.64)) and Theorem 4.3 (Eq. (4.76)) relating $\overline{S_3^2}(2n+1)$ to $2 \overline{S_3}(4n+2)$.
- [CongruencesS3Families.lean](Papers/arxiv_2508_16346/CongruencesS3Families.lean): All 8 Section 4 infinite prime families (Theorem 4.5 / Eqs. (4.92)–(4.93), Theorem 4.6 / Eq. (4.97), Theorem 4.7 / Eq. (4.98), Theorem 4.8 / Eq. (4.100), Theorem 4.9 / Eq. (4.101), Theorem 4.10 / Eq. (4.103), Theorem 4.11 / Eq. (4.104), and the sharp repair of Theorem 4.4 / Eq. (4.79) alongside counterexamples `s55_literal_false`, `d42_literal_false`, and `d41_literal_false`).

## Source-to-Lean Result Index

| Source Location | Paper Claim | Lean Declaration (`Papers.arxiv_2508_16346.*`) |
| :--- | :--- | :--- |
| Sec. 1 | $S_t(n)$, $\overline{S_t}(n)$, $\overline{S_t^r}(n)$, Eqs. (1.2)–(1.3) | `schurCount`, `schurOverpartitionCount`, `schurOverpartitionTupleCount`, `schurOverpartitionSeries_eq_euler_ringInverse`, `schurOverpartitionTupleSeries_eq_euler_ringInverse` |
| Sec. 1 | Partition equivalences & $\overline{S_5}(6) = 8$ | `schurCount_eq_card_twoRegularTDistinct`, `schurCount_eq_card_distinctNotDivisible`, `schurOverpartitionCount_eq_card_nadjiDoublePartitions`, `schurOverpartitionCount_five_six` |
| Sec. 1, Lemma 1.1 | Eqs. (1.4)–(1.5) | `dissect_twelve_seven_schurOverpartitionSeries_three`, `dissect_twelve_eleven_schurOverpartitionSeries_three` |
| Sec. 1 & 4, Theorem 1.1 | Eqs. (1.6)–(1.8), (4.1) | `dissect_three_zero_schurOverpartitionSeries_three_mul` (repaired; `tm1_literal_false`), `dissect_three_one_schurOverpartitionSeries_three_mul`, `dissect_three_two_schurOverpartitionSeries_three_mul` |
| Sec. 2, Lemmas 2.1–2.13 | Preliminaries (Eq. (2.5), $2$-, $3$-, and $p$-dissections) | `map_expand_pentagonalSeries_pow_eq_zmod`, `TwoDissectionsBasic`, `TwoDissectionsExtended`, `ThreeDissections`, `CuiGuLiuWang` |
| Sec. 3, Theorem 3.1 | Eq. (3.1): $\overline{S_t^{2^\zeta m + \eta}}(n) \equiv \overline{S_t^\eta}(n) \pmod{2^{\zeta+1}}$ | `schurOverpartitionTupleCount_two_pow_mul_add_modEq` |
| Sec. 3, Theorem 3.2 | Eqs. (3.4)–(3.8) | `dissect_two_one_schurOverpartitionSeries_nine` (`tsp91_literal_false`), `dissect_six_{one,three,five}_schurOverpartitionSeries_nine` |
| Sec. 3, Theorem 3.3 | Eqs. (3.9)–(3.12) | `schurOverpartitionCount_nine_{twelve_add_seven,six_add_three,six_add_five,twentyFour_add_twentyThree}_modEq` |
| Sec. 3, Theorems 3.4–3.9 | Eqs. (3.21), (3.34), (3.36), (3.38), (3.39), (3.41) | `schurOverpartitionCount_nine_six_p_family_mod3`, `schurOverpartitionCount_nine_six_three_p_family_mod3`, `schurOverpartitionTupleCount_nine_{twentyFour_eleven_p_family_mod32,eighteen_three_p_family_mod16,twelve_five_p_family_mod16,six_one_p_family_mod8}` |
| Sec. 4, Theorem 4.1 | Eqs. (4.2)–(4.4) | `schurOverpartitionCount_three_{three_mul,two_pow_mul,two_pow_even_add}_modEq` (`tsp3n3220x_literal_false`, `tsp3n2new3_literal_false`) |
| Sec. 4, Theorem 4.2 | Eqs. (4.26)–(4.36), unnumbered $\overline{S_3}(24n+14) \equiv 0 \pmod{8}$, Eq. (4.60), and Eq. (4.64) | `schurOverpartitionCount_three_two_pow_two_mul_modEq`, `..._three_pow_odd_modEq`, `..._thirtyTwo_add_twenty_modEq`, `..._ninetySix_add_sixteen_mul_add_twelve_modEq` (`res23_literal_false`), `..._three_pow_twelve_add_six_mod9`, `..._three_pow_twelve_add_six_mod12`, `..._oneFortyFour_add_mod12`, `..._fortyEight_add_{thirty,fortyTwo}_mod12`, `..._fortyEight_add_fortySix_modEq`, `..._twentyFour_add_twentyTwo_mod24`, `..._twentyFour_add_fourteen_modEq`, `..._thirtySix_add_thirty_mod12`, `..._fortyEight_add_six_three_pow_mod12` |
| Sec. 4, Theorem 4.3 | Eq. (4.76): $\overline{S_3^2}(2n+1) = 2\overline{S_3}(4n+2)$ | `schurOverpartitionTupleCount_three_two_two_mul_add_one` |
| Sec. 4, Theorem 4.4 | Repaired Eq. (4.79) (`24p^{2\alpha+2}n + (24i+11p)p^{2\alpha+1}`) | `schurOverpartitionTupleCount_three_twentyFour_eleven_p_family_mod32` (`s55_literal_false`, `d42_literal_false`, `d41_literal_false`) |
| Sec. 4, Theorems 4.5–4.11 | Eqs. (4.92)–(4.93), (4.97), (4.98), (4.100), (4.101), (4.103), (4.104) | `schurOverpartitionCount_three_twentyFour_seven_p_family_mod32`, `schurOverpartitionTupleCount_three_twentyFour_nineteen_p_family_mod32`, `schurOverpartitionCount_three_fortyEight_ten_p_family_mod24`, `schurOverpartitionTupleCount_three_fortyEight_twentyTwo_p_family_mod16`, `schurOverpartitionCount_three_thirtySix_six_p_family_mod12`, `schurOverpartitionCount_three_fortyEight_six_p_family_mod12`, `schurOverpartitionTupleCount_three_six_one_p_family_mod8`, `schurOverpartitionTupleCount_three_twentyFour_six_p_family_mod8` |

## Formalization Notes

This document records typographical and algebraic discrepancies found in the compiled LaTeX source
`t-_Schur_Overpartions.tex`
of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar, *Extending Recent Congruence
Results on $t$-Schur overpartitions* (`arXiv:2508.16346v1`). In every case, a formal counterexample
is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
the sharp repaired statement is proved alongside all downstream consequences.

### Minor Domain Generalizations

- **Natural index lower bounds**: Theorems 1.1 (`t-_Schur_Overpartions.tex:145`), 3.2 (`t-_Schur_Overpartions.tex:375`), 3.3 (`t-_Schur_Overpartions.tex:395`), and 4.2 (`t-_Schur_Overpartions.tex:745`) state "for any positive integer $n$" while implicitly including $n = 0$ in the $q$-series expansions; the Lean theorems prove the congruences and identities for all `n : ℕ` ($n \ge 0$). Likewise, Theorem 3.1 (`t-_Schur_Overpartions.tex:355–360`) is proved for all $\zeta, \eta \ge 0$ (generalizing $\zeta, \eta \ge 1$), and Theorem 4.1 Eq. (4.4) (`t-_Schur_Overpartions.tex:589–590`) as well as Eq. (4.64) (`t-_Schur_Overpartions.tex:884–887`) are proved for all $\beta \ge 0$ (generalizing $\beta \ge 1$).
- **Theorem 4.9, Eq. (4.101)** (`t-_Schur_Overpartions.tex:1095–1100`): The condition $\left(\frac{-1}{p}\right) = -1$ is omitted in `schurOverpartitionCount_three_fortyEight_six_p_family_mod12` (`CongruencesS3Families.lean`), because the reduction `6 f_1^3` modulo $12$ already vanishes at all $p$-dissection progressions $p^2 n + p i + (p^2 - 1)/8$ ($1 \le i < p$) for every prime $p \ge 5$ (Lemma 2.13, Eq. (2.24)).

### Summary of Verified Discrepancies

1. **Theorem 1.1, Eq. (1.6) — Spurious $f_4$ in first numerator**
   - **Printed formula**:
     $$\sum_{n=0}^\infty \overline{S}_{3\ell}(3n) q^n = \frac{f_2^4 f_4 f_3^6 f_\ell^2 f_{4\ell}}{f_1^8 f_6 f_{12} f_{2\ell}^3} - 4q \frac{f_2^4 f_3^3 f_{12}^2 f_\ell^2 f_{4\ell}}{f_1^7 f_4 f_6 f_{2\ell}^3}.$$
   - **Discrepancy**: The factor $f_4$ in the numerator of the first term is extraneous (as verified by the proof expansion Eq. (4.1), where $f_{18}^2/f_{36}$ cancels against $f_9^6 / (f_3^8 f_{18}^3)$ without introducing $f_4$).
   - **Counterexample**: `Papers.arxiv_2508_16346.tm1_literal_false` (`NadjiAhmiaAndTm1.lean`) shows at $\ell = 1$, $n = 4$ that the literal RHS yields $21$ instead of $\overline{S_3}(12) = 22$ (difference $-1$).
   - **Repair**: `Papers.arxiv_2508_16346.dissect_three_zero_schurOverpartitionSeries_three_mul` proves the exact identity without $f_4$ in the first numerator. Downstream congruences in Section 4 (such as Theorem 4.1, Eq. (4.2)) hold unchanged under the repaired formula.

2. **Section 2, proof of Lemma 2.4, Eq. (2.11) — Exponent of $f_4$ in second denominator**
   - **Printed formula**:
     $$\frac{f_1^3}{f_3} = \frac{f_4^3}{f_{12}} - 3q \frac{f_2^2 f_{12}^3}{f_4^2 f_6^2}.$$
   - **Discrepancy**: The denominator of the second term should contain $f_4$ rather than $f_4^2$ (the paper's Lemma 2.4, Eq. (2.10), already has the correct exponents after $q \mapsto -q$).
   - **Counterexample**: `Papers.arxiv_2508_16346.gr_literal_false` (`TwoDissectionsBasic.lean`) shows a mismatch at $q^5$: the cleared-denominator polynomials disagree with $6 \neq 3$ (corresponding to $0 \neq -3$ in the uncleared Eq. (2.11), difference $3$).
   - **Repair**: `Papers.arxiv_2508_16346.pentagonalSeries_cube_mul_inv_expand_three_dissect_two` proves the corrected identity with $f_4 f_6^2$ in the second denominator, and `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_mul_inv_cube_dissect_two` proves Eq. (2.10) in full.

3. **Section 2, Lemma 2.5, Eq. (2.15) — Exponent of $f_{16}$ in third numerator**
   - **Printed formula**:
     $$\frac{1}{f_1^2 f_3^2} = \frac{f_8^5 f_{24}^5}{f_2^5 f_6^5 f_{16}^2 f_{48}^2} + 2q \frac{f_4^4 f_{12}^4}{f_2^6 f_6^6} + 4q^4 \frac{f_4^2 f_{12}^2 f_{16}^4 f_{48}^2}{f_2^5 f_6^5 f_8 f_{24}}.$$
   - **Discrepancy**: In the third term, $f_{16}^4$ should be $f_{16}^2$ (matching the symmetry with $f_{48}^2$).
   - **Counterexample**: `Papers.arxiv_2508_16346.inv_sq_mul_expand_three_sq_literal_false` (`TwoDissectionsExtended.lean`) proves a mismatch at $q^{20}$: the cleared-denominator polynomials disagree with $-551 \neq -559$ (corresponding to $67948 \neq 67940$ in the uncleared Eq. (2.15), difference $8$).
   - **Repair**: `Papers.arxiv_2508_16346.ringInverse_sq_mul_expand_three_sq_dissect_two` proves the identity with $f_{16}^2 f_{48}^2$.

4. **Section 3, proof of Theorem 3.2, Eq. (3.8) — Missing factor of $2$**
   - **Printed formula**:
     $$\sum_{n \ge 0} \overline{S_9}(2n+1) q^n = \frac{f_2 f_6^2 f_{18}}{f_1^2 f_9^2}.$$
   - **Discrepancy**: A factor of $2$ is omitted from the right-hand side (the $3$-dissection consequences Eqs. (3.4)–(3.6) retain the correct factor $2$).
   - **Counterexample**: `Papers.arxiv_2508_16346.tsp91_literal_false` (`CongruencesS9Basic.lean`) verifies at $n = 0$ that $\overline{S_9}(1) = 2 \neq 1$.
   - **Repair**: `Papers.arxiv_2508_16346.dissect_two_one_schurOverpartitionSeries_nine` proves the exact $2$-dissection with the leading factor $2$.

5. **Section 4, proof of Theorem 4.1, Eq. (4.19) — Exponent in modulo-$4$ reduction of $\overline{S_3}(6n+1)$**
   - **Printed formula**:
     $$\sum_{n=0}^\infty \overline{S_3}(6n+1) q^n \equiv 2 f_2^4 \equiv 2 f_8 \pmod{4}.$$
   - **Discrepancy**: Applying Eq. (2.9) to `2 f_3^3 / f_1`, extracting even powers ($q^{2n}$), and substituting $q^2 \mapsto q$ gives $2 f_2^3 f_3^2 / (f_1^2 f_6) \equiv 2 f_2^2 \equiv 2 f_4 \pmod{4}$, not $2 f_2^4 \equiv 2 f_8 \pmod{4}$.
   - **Counterexample**: `Papers.arxiv_2508_16346.tsp3n3220x_literal_false` (`CongruencesS3Mod4And8.lean`) exhibits the discrepancy at $n = 4$: $\overline{S_3}(25) \equiv 2 \not\equiv 0 \pmod{4}$.
   - **Repair**: `Papers.arxiv_2508_16346.dissect_six_one_schurOverpartitionSeries_three_zmod4` establishes the exact reduction $2 f_4$ in $(\mathbb{Z}/4\mathbb{Z})\llbracket q \rrbracket$. Downstream Eq. (4.3) does not rely on Eq. (4.19) and holds as stated.

6. **Section 4, proof of Theorem 4.1, Eq. (4.25) — Index $12n+6$ instead of $12n+8$**
   - **Printed formula**:
     $$\sum_{n=0}^\infty \overline{S_3}(12n+6) q^n \equiv 4 \frac{f_6^3}{f_2} - 2 \frac{f_6^4}{f_1^2 f_3^2} \pmod{8}.$$
   - **Discrepancy**: Extracting the odd-power ($q^{2n+1}$) terms from $\sum_{n \ge 0} \overline{S_3}(6n+2) q^n$ (Eq. (4.24)) yields $6(2n+1) + 2 = 12n + 8$, not $12n + 6$.
   - **Counterexample**: `Papers.arxiv_2508_16346.tsp3n2new3_literal_false` (`CongruencesS3Mod4And8.lean`) shows at $n = 0$ that $\overline{S_3}(6) \equiv 6 \not\equiv 2 \pmod{8}$.
   - **Repair**: `Papers.arxiv_2508_16346.dissect_twelve_eight_schurOverpartitionSeries_three_zmod8` proves the modulo-$8$ identity for $\sum_{n \ge 0} \overline{S_3}(12n+8) q^n$, which yields the downstream theorem Eq. (4.4) (`schurOverpartitionCount_three_two_pow_even_add_modEq`).

7. **Section 4, Theorem 4.2, Eq. (4.29) — Progression step $12j$ instead of $16j$**
   - **Printed statement**:
     $$\overline{S_3}(96n + 12j + 12) \equiv 0 \pmod{4} \quad \text{for } j \in \{1, 2, 3, 4, 5\}.$$
   - **Discrepancy**: Substituting $n \mapsto 6n + j$ ($j \in \{1,\dots,5\}$) into the $16$-dissection Eq. (4.48) ($\sum_{n \ge 0} \overline{S_3}(16n+12) q^n \equiv 2 f_6^3 \pmod{4}$) yields $16(6n+j) + 12 = 96n + 16j + 12$, not $96n + 12j + 12$.
   - **Counterexample**: `Papers.arxiv_2508_16346.res23_literal_false` (`CongruencesS3Mod12And24.lean`) refutes the literal statement at $n = 1, j = 3$ (index $144$), where Eqs. (4.26) and (4.63) give $\overline{S_3}(144) \equiv \overline{S_3}(18) \equiv 2 \not\equiv 0 \pmod{4}$.
   - **Repair**: `Papers.arxiv_2508_16346.schurOverpartitionCount_three_ninetySix_add_sixteen_mul_add_twelve_modEq` proves $\overline{S_3}(96n + 16j + 12) \equiv 0 \pmod{4}$ for all $n \ge 0$ and $1 \le j \le 5$.

8. **Section 4, proof of Theorem 4.2, Eq. (4.41) — Inherited typo from Lemma 2.5, Eq. (2.15)**
   - **Printed formula**:
     $$\sum_{n=0}^\infty \overline{S_3}(4n) q^n = \frac{f_4^5 f_{12}^5}{f_1^2 f_3^2 f_2 f_6 f_8^2 f_{24}^2} + 4q \frac{f_2 f_6 f_8^4 f_{24}^2}{f_1^2 f_3^2 f_4 f_{12}}.$$
   - **Discrepancy**: Propagating the typo in Eq. (2.15) (where $4q^4 f_4^2 f_{12}^2 f_{16}^2 f_{48}^2 / \dots$ contributes to the even part via $q^4 \mapsto q^2$ and $f_{16}^2 \mapsto f_8^2$), the second term should be $4q^2 \frac{f_2 f_6 f_8^2 f_{24}^2}{f_1^2 f_3^2 f_4 f_{12}}$.
   - **Counterexample**: `Papers.arxiv_2508_16346.s35n_literal_false` (`CongruencesS3Mod12And24.lean`) proves a mismatch at $q^1$ (difference $4$).
   - **Repair**: `Papers.arxiv_2508_16346.dissect_four_zero_schurOverpartitionSeries_three` proves the exact $4$-dissection with $4q^2 f_8^2$; the modulo-$4$ consequence Eq. (4.43) is unaffected.

9. **Section 4, proof of Theorem 4.2, Eq. (4.54) middle expression — Repeated middle expression**
   - **Printed chain**:
     $$\sum_{n=0}^\infty \overline{S_3}(24n+6) q^n \equiv 6 \frac{f_2^3 f_6 f_3}{f_1^3} \equiv 6 \frac{f_2^6 f_3^4}{f_1^6 f_6^2} \equiv 6 \psi(q) f_1^3 \pmod{8}.$$
   - **Discrepancy**: The outer equality $\sum_{n \ge 0} \overline{S_3}(24n+6) q^n \equiv 6 \psi(q) f_1^3 \pmod{8}$ (and the third expression $6 f_2^6 f_3^4 / (f_1^6 f_6^2)$) is valid, whereas the middle expression $6 f_2^3 f_6 f_3 / f_1^3$ was copy-pasted from Eq. (4.53) and differs modulo $8$.
   - **Counterexample**: `Papers.arxiv_2508_16346.s37n2_middle_literal_false` (`CongruencesS3Mod12And24.lean`) exhibits a mismatch at $q^1$ modulo $8$ ($2 \neq 4$).
   - **Repair**: `Papers.arxiv_2508_16346.dissect_twentyFour_six_schurOverpartitionSeries_three_zmod8` proves the modulo-$8$ identity equating the LHS to $6 \psi(q) f_1^3$.

10. **Section 4, Theorem 4.4, Eqs. (4.79), (4.80), and (4.81) — Missing $f_8$ factor in modulo-$32$ reduction**
    - **Printed statements**:
      - Eq. (4.80): $\sum_{n=0}^\infty \overline{S_3^{16m+1}}(12n+11) q^n \equiv 16 \frac{f_2^3 f_3^3}{f_1} \pmod{32}$.
      - Eq. (4.81): $\sum_{n=0}^\infty \overline{S_3^{16m+1}}(24n+11) q^n \equiv 16 \psi(q) f_4 \pmod{32}$.
      - Theorem 4.4, Eq. (4.79): For prime $p \equiv 5 \pmod{6}$, $\alpha, n \ge 0$, and $1 \le i \le p - 1$, $\overline{S_3^{16m+1}}\big(24 p^{2\alpha+2} n + (24i + 7p) p^{2\alpha+1} + 4\big) \equiv 0 \pmod{32}$.
    - **Discrepancy**: In Eq. (1.5), $f_1^9 \equiv f_1 f_8 \pmod{2}$ and $f_4^4 \equiv f_8^2 \pmod{2}$, leaving a surviving factor $f_8$ in the numerator of Eq. (4.80): $\frac{f_2^3 f_3 f_4^4 f_6}{f_1^9} \equiv \frac{f_2^3 f_3^3 f_8}{f_1} \pmod{2}$. Extracting $q^{2n}$-terms via Eq. (2.9) therefore gives $16 \psi(q) f_8 \pmod{32}$ rather than $16 \psi(q) f_4 \pmod{32}$. Since the $p$-dissection of $\psi(q) f_8$ shifts the invariant quadratic residue to $\frac{11(p^2 - 1)}{24}$ under $\left(\frac{-24}{p}\right) = \left(\frac{-6}{p}\right) = -1$ (rather than $\frac{7(p^2-1)}{24}$ under $\left(\frac{-12}{p}\right) = -1$), the printed congruence Eq. (4.79) fails.
    - **Counterexamples**:
      - `Papers.arxiv_2508_16346.s55_literal_false` (`CongruencesS3Families.lean`): Eq. (4.80) fails at $n = 8$ (difference $16 \pmod{32}$).
      - `Papers.arxiv_2508_16346.d42_literal_false` (`CongruencesS3Families.lean`): Eq. (4.81) fails at $n = 4$ ($0 \neq 16 \pmod{32}$).
      - `Papers.arxiv_2508_16346.d41_literal_false` (`CongruencesS3Families.lean`): Eq. (4.79) fails at $p = 5, m = 0, \alpha = 0, n = 0, i = 2$ (argument $419$), where $\overline{S_3}(419) \equiv 16 \not\equiv 0 \pmod{32}$.
    - **Repair**: `Papers.arxiv_2508_16346.dissect_twelve_eleven_schurOverpartitionSeries_three_zmod32` and `Papers.arxiv_2508_16346.dissect_twentyFour_eleven_schurOverpartitionSeries_three_zmod32` establish the exact reductions $16 f_2^3 f_3^3 f_8 / f_1$ and $16 \psi(q) f_8$ modulo $32$, and `Papers.arxiv_2508_16346.schurOverpartitionTupleCount_three_twentyFour_eleven_p_family_mod32` proves the sharp family congruence
      $$\overline{S_3^{16m+1}}\big(24 p^{2\alpha+2} n + (24i + 11p) p^{2\alpha+1}\big) \equiv 0 \pmod{32}$$
      for all primes $p \ge 5$ with $\left(\frac{-6}{p}\right) = -1$, $\alpha, m, n \ge 0$, and $1 \le i < p$.

### Unnumbered Proof-Prose Typo

- **Section 2, proof of Lemma 2.4 (`t-_Schur_Overpartions.tex`, line 222)**: The proof text prints $(-q; -q)_\infty = f_2^3 / (f_1 f_4^4)$ instead of $f_2^3 / (f_1 f_4)$. The true identity $f_1(-q) f_1(q) f_4(q) = f_2(q)^3$ is proved in `Papers.arxiv_2508_16346.rescale_neg_one_pentagonalSeries_mul` (`BinomialAndThetaPrelims.lean`), and Lemma 2.4 Eq. (2.10) itself holds in full (`Papers.arxiv_2508_16346.expand_three_pentagonalSeries_mul_inv_cube_dissect_two`).

