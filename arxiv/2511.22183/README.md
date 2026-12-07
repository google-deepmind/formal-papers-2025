# Constructions of Block MDS LDPC Codes from Punctured Circulant Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, concrete
constructions, and statement-discrepancy counterexamples in **`arXiv:2511.22183v1`**, verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Constructions of block MDS LDPC codes from punctured circulant matrices*
- **Author(s)**: Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, Shu-Tao Xia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.22183 (`arXiv:2511.22183v1`); arXiv cs.IT, math.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Shared mathematical foundations**: Array codes and the MDS property are stated directly on
  `TauCeti.LinearArrayCode` and `TauCeti.IsMDSArrayCode`
  (`PaperLib.InformationTheory.Coding.ArrayCode`); quasi-cyclic codes use
  `TauCeti.IsQuasiCyclicCode` (`PaperLib.InformationTheory.Coding.ConstacyclicCode`); cyclic
  shifts and polynomial quotient representations use `TauCeti.cyclicShift` and
  `TauCeti.cyclicQuotLinearEquiv` (`PaperLib.InformationTheory.Coding.CyclicIdempotent`);
  Golomb rulers are defined via `Set.IsAddSidon` (`PaperLib.Combinatorics.Additive.Sidon`);
  block determinants, row-circulant matrices, and Frobenius Moore determinants use `Matrix.comp`,
  `Matrix.rowCirculant`, `Matrix.circulantPoly`, and `Matrix.frobeniusMooreMatrix` from
  `PaperLib`; modular sumsets and difference sets use Mathlib's `Pointwise` `Finset` operations
  `A + B` and `A - B`; Tanner-graph girth uses `SimpleGraph.egirth` and `SimpleGraph.girth` from
  `Mathlib`.
- **Empirical simulation plots**: The AWGN sum-product decoding BER/BLER simulation curves in
  Figures 1–6 (`TruncVand1.png`, `6-girth_00.png`, `NonBinary3.png`, `Xiao_0000.png`,
  `JuaneLarge5.png`, `11n_0000.png`) are empirical decoding benchmarks rather than mathematical
  theorems. All algebraic constructions, parameter and girth claims, and valid concrete examples in
  the paper—including Examples 7 and 8 ($N = 67$, exact girths $8$ and $6$), Example 10
  ($\mathbb{F}_{128}$, $N = m = 67$, $r = 3$), Example 17 Part 1 ($N = 239$, $m = 12$, exact
  girth $6$), and Example 19 ($N = 163$, $m = 12$)—are formally proved in Lean, while the
  mathematical statement discrepancies in Theorem 4, Section 3.1 Eq. (10), Theorem 9, Theorem 15,
  Example 17 Part 2 ($N = 133$), and Example 18 ($N = 1453$) are documented with compiling
  counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map & Theorem Correspondence (`arXiv:2511.22183v1`)

| Module | Paper Section | Key Formalized Results (`namespace Papers.arxiv_2511_22183`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2511_22183.lean` | Umbrella | Publicly re-exports all seven formalization modules |
| `Papers/arxiv_2511_22183/ArrayCodes.lean` | Sections 2.1–2.3 | `arrayWeight`, `arrayDist`, `minArrayDist`; Theorem 1 (`singleton_bound_card`, `singleton_bound_logb`, `singleton_bound_logb_of_field`, `singleton_bound_finrank`); Proposition 2 (`isMDSArrayCode_blockArrayCode_iff_linearIndependent`, `isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix`, `isMDSArrayCode_blockArrayCode_iff_isUnit_det_blockSubmatrix`); quasi-cyclic polynomial structure via `TauCeti.IsQuasiCyclicCode` (`qcInterleaveEquiv`, `qcPolyEquiv`, `qcPolyEquiv_blockCyclicShift`, `isQuasiCyclicCode_qcInterleaveEquiv_blockArrayCode_rowCirculant`); Lemma 3 (`det_blockSubmatrix_of_mem_subring`, `det_blockSubmatrix_of_pairwise_commute`, `det_blockSubmatrix_rowCirculant`); `circulantShiftMatrix`, `IsCirculantWeight`, `punctureMatrix` |
| `Papers/arxiv_2511_22183/TannerGirth.lean` | Sections 1, 2.4–2.6 | `tannerGraph`, `IsFourCycleFree`, `six_le_egirth_tannerGraph_iff_isFourCycleFree`, `egirth_tannerGraph_le_six_of_sixCycle`, `egirth_tannerGraph_le_eight_of_eightCycle`, `tannerGraph_girth_eq_of_egirth_eq_natCast`; Fossorier's rank bound (`rank_cpmBlockMatrix_le`, `not_isMDSArrayCode_cpmBlockMatrix`); Theorem 4 (`isFourCycleFree_csmBlockMatrix_iff`, `six_le_egirth_csmBlockMatrix_iff`, `isFourCycleFree_cpmBlockMatrix_iff`, `six_le_egirth_cpmBlockMatrix_iff`, and vacuous-subset counterexample `exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset`); Golomb rulers via `Set.IsAddSidon` (`IsGolombRuler`, `IsModularGolombRuler`, `IsGolombRuler.isModularGolombRuler`, `example17_gr12_133_witness`); Vandermonde and Moore determinants (`rectVandermonde`, `det_rectVandermonde_self`, `rectMooreMatrix`, `directionVectors`, `det_frobeniusMooreMatrix_eq_prod_add`, `det_frobeniusMooreMatrix_eq_prod_sub`, `det_frobeniusMooreMatrix_eq_prod_directionVectors`) |
| `Papers/arxiv_2511_22183/PuncturedCpm.lean` | Section 3.1 | `cpmVandermondeBlock`, `puncturedVandermondeBlock`, `puncturedCpmVandermondeBlock`; Lemma 5 (`isMDSArrayCode_puncturedVandermonde_of_gcd_eq`); Theorem 6 (`isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime`, `thmfirst_isFourCycleFree`, `thmfirst_six_le_egirth`, `thmfirst_isMDSArrayCode`, `thmfirst_isMDSArrayCode_and_isFourCycleFree`); exact unpunctured rank $r N - r + 1$ for prime $N$ (`rank_cpmVandermondeBlock`) and composite-$N$ counterexample (`exists_composite_cpmVandermondeBlock_rank_ne`); Example 7 (`example7_zmod2_N67_J3_witness`, plus `thmfirst_zmod2_N5_J3_witness`); Fan's $6$-cycle theorem & Example 8 (`NoSixCycleCondition`, `eight_le_egirth_cpmColumnSubmatrix_of_prime`, `eight_le_egirth_puncturedCpmColumnSubmatrix_of_prime`, `example8_noSixCycleCondition`, `example8_eight_le_egirth`, `example8_girth_eq_eight`, `example8_first13_girth_eq_six`) |
| `Papers/arxiv_2511_22183/UnpuncturedCsm.lean` | Section 3.2 | `csmVandermondeBlock`, `isCoprime_C_mul_X_pow_sub_of_pow_ne`; Theorem 9 (`taurefine_isMDSArrayCode`, `taurefine_minArrayDist_eq`, `taurefine_isMDSArrayCode_of_coprime_card_sub_one`, `taurefine_isFourCycleFree_of_prime`, `taurefine_six_le_egirth_of_prime`, `taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime`, `taurefine_isFourCycleFree_of_r_le_two`, witness `taurefine_zmod5_N3_witness`, and composite-$N$ counterexample `exists_composite_taurefine_not_isFourCycleFree`); Example 10 (`example10Poly`, `irreducible_example10Poly`, `Example10Field`, `card_example10Field`, `example10Elem`, `example10Elem_15`, `example10S2Nat`, `example10_f128_N67_r3_witness`) |
| `Papers/arxiv_2511_22183/CycleAvoidance.lean` | Section 4 (lines 527–644) | `indexVec`, `cmOfIndexSet`, `shiftLine`, `cmOfIndexSet_entry_ne_zero_iff_mem_shiftLine`, `modDiffSet`, `card_modDiffSet_eq_iff_isModularGolombRuler`; $N = 7$ cube example (`isFourCycleFree_cmOfIndexSet_zero_one_fin7`, `not_isFourCycleFree_cmOfIndexSet_zero_one_cube_fin7`); Lemma 11 (`egirth_tannerGraph_cmOfIndexSet_pair_eq`, `girth_tannerGraph_cmOfIndexSet_pair_eq`, `isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler`, `six_le_egirth_cmOfIndexSet_of_isModularGolombRuler`); Lemma 12 (`isFourCycleFree_horizontal_two_cmOfIndexSet`, `six_le_egirth_horizontal_two_cmOfIndexSet`, `isFourCycleFree_vertical_two_cmOfIndexSet`, `six_le_egirth_vertical_two_cmOfIndexSet`); Lemma 13 (`TwoByTwoGolombSumDisjoint` via `Pointwise` `+`/`-`, `isFourCycleFree_twoByTwo_cmOfIndexSet`, `six_le_egirth_twoByTwo_cmOfIndexSet`); `cmOfIndexSet_pow_two_pow` |
| `Papers/arxiv_2511_22183/MooreCodes.lean` | Section 4 (lines 645–784) | Lemma 14 (`det_frobeniusMooreMatrix_quot_eq_prod_directionVectors`, `det_frobeniusMooreMatrix_quot_eq_prod_sub`, `det_blockMoore_rowCirculant_eq_prod_det_directionVectors`, `det_blockMoore_rowCirculant_eq_prod_det_sub`); `puncturedMooreBlock`, `mooreProdPoly`; Theorem 15 (`mimiLv1_charTwo_zeroRowSum_isMDSArrayCode`, `mimiLv1_evenWeight_zmod2_isMDSArrayCode`, `mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode`, `mimiLv1_isMDSArrayCode`, and $\mathbb{F}_4$ counterexample `charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four`, `exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode`); Theorem 16 (`thmsec_isMDSArrayCode_and_isFourCycleFree`, `thmsec_six_le_egirth`); $q = 2, r = 2$ binomial scheme (`binomial_r2_isMDSArrayCode_and_isFourCycleFree`) |
| `Papers/arxiv_2511_22183/BinomialExamples.lean` | Section 4 (lines 785–907) | Concrete $N = 19, m = 3$ witness (`binomial_r2_N19_m3_witness`); Example 17 Part 1 ($N = 239, m = 12$, `example17_zmod2_N239_m12_witness`, MDS and exact girth $6$); Example 17 Part 2 disproof ($N = 133$, `example17_N133_a4_gcd_ne_X_sub_one`); Example 18 disproof ($N = 1453$, `example18_N1453_a3_eq_a4`); Example 19 ($N = 163, m = 12$, `example19_zmod2_N163_m12_witness`) |

## Formalization Notes

### Source Statement Notes and Discrepancies (`arXiv:2511.22183v1`)

This section records mathematical statement discrepancies identified while formalizing Hongwei Zhu,
Xuantai Wu, Jingjie Lv, Qinshan Zhang, and Shu-Tao Xia, *"Constructions of block MDS LDPC codes
from punctured circulant matrices"* (`arXiv:2511.22183v1`, compiled file
`2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 1–1024). Each item below is accompanied by a
machine-checked counterexample to the literal printed statement under the standing assumptions and
the corresponding repaired theorem proved under standard Lean axioms in
`namespace Papers.arxiv_2511_22183`.

---

### 1. Theorem 4 (Section 2.4, lines 377–383)

- **Printed statement**: Let $\mathcal{M}_1 = \{f(i, j) \mid i \in [r], j \in [n]\}$. The Tanner
  graph of the CSM-QC parity-check matrix $H$ has girth $\ge 6$ if and only if
  $f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_3, j_2) - f(i_2, j_2) \pmod{N}$ holds for all
  $\{f(i_1, j_1), f(i_2, j_1), f(i_3, j_2), f(i_2, j_2)\} \in \binom{\mathcal{M}_1}{4}$ with
  $i_1 \ne i_2$ and $j_1 \ne j_2$.
- **Discrepancy**: On the right-hand side, $i_3$ is a typographical slip for $i_1$; moreover,
  restricting the quantifier to $4$-element subsets of the exponent value set $\mathcal{M}_1$ makes
  the condition vacuously true whenever $|\mathcal{M}_1| < 4$. For example, when $N = 3$,
  $F = \mathbb{F}_2$ ($\gcd(3, 2) = 1$), $r = n = 2$, and $f \equiv 0$, the value set
  $\mathcal{M}_1 = \{0\}$ has cardinality $1 < 4$ so $\binom{\mathcal{M}_1}{4}$ is empty, yet every
  block equals $I_3$ and the parity-check matrix contains $4$-cycles.
- **Counterexample in Lean**: `Papers.arxiv_2511_22183.exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset`
  (`Papers/arxiv_2511_22183/TannerGirth.lean`).
- **Repaired statements in Lean**: Quantifying over all pairs of distinct block rows $i_1 \ne i_2$
  and distinct block columns $j_1 \ne j_2$ (with $i_1$ on both sides and nonzero scaling entries
  $s_{i, j} \ne 0$, which is the form used in the paper's own proofs of Theorems 6 and 9) yields the
  exact necessary and sufficient condition in `isFourCycleFree_csmBlockMatrix_iff`,
  `six_le_egirth_csmBlockMatrix_iff`, `isFourCycleFree_cpmBlockMatrix_iff`, and
  `six_le_egirth_cpmBlockMatrix_iff` (`Papers/arxiv_2511_22183/TannerGirth.lean`).

---

### 2. Section 3.1, Eq. (10) Rank Formula (lines 417–428)

- **Printed statement**: For $r \le N - 1$ (under the standing assumption $\gcd(N, q) = 1$ on
  line 211), the unpunctured $r \times N$ CPM Vandermonde matrix
  $V(I_N, P_N, \dots, P_N^{N-1}; r)$ of Eq. (10) has rank $N r - r + 1$.
- **Discrepancy**: The rank formula $N r - r + 1$ holds for every prime $N$, $1 \le r < N$, and
  field $F$ with $(N : F) \ne 0$, but fails for composite $N$ once $r$ exceeds the smallest prime
  factor of $N$ (because blocks $P_N^{j d}$ preserve cosets modulo a proper divisor $d \mid N$).
  Specifically, for $N = 4$, $r = 3$ ($1 \le r \le N - 1$), and $F = \mathbb{F}_3$
  ($\gcd(4, 3) = 1$), the matrix $V(I_4, P_4, P_4^2, P_4^3; 3)$ has rank $9 \ne 10 = 3 \cdot 4 - 3 + 1$.
- **Counterexample in Lean**: `Papers.arxiv_2511_22183.exists_composite_cpmVandermondeBlock_rank_ne`
  (`Papers/arxiv_2511_22183/PuncturedCpm.lean`).
- **Repaired statement in Lean**: Under the prime-$N$ assumption (`N.Prime`), $1 \le r < N$, and
  arbitrary field $F$ with $(N : F) \ne 0$ (without assuming $q$ is a primitive root modulo $N$),
  `rank_cpmVandermondeBlock` proves
  `(blockParityCheckMatrix (cpmVandermondeBlock N r F)).rank = r * N - r + 1`
  (`Papers/arxiv_2511_22183/PuncturedCpm.lean`).

---

### 3. Theorem 9 (Section 3.2, lines 508–515)

- **Printed statement**: For positive integers $N \ge m > r$ and a non-binary finite field
  $\mathbb{F}_q$ with $q - 1 \ge m$, if $S_1 = \{t_1, \dots, t_m\} \in \binom{[N]}{m}$ and
  $S_2 = \{s_{t_1}, \dots, s_{t_m}\} \in \binom{\mathbb{F}_q^*}{m}$ satisfy
  $\gcd(s_{t_i} x^{t_i} - s_{t_j} x^{t_j}, x^N - 1) = 1$ for all $\{i, j\} \in \binom{[m]}{2}$, then
  the unpunctured CSM Vandermonde parity-check matrix $V(s_{t_1} P_N^{t_1}, \dots, s_{t_m} P_N^{t_m}; r)$
  defines both an $(m, m - r)$ MDS array code with $d_A(\mathcal{C}) = r + 1$ and a $4$-cycle-free
  Tanner graph (followed on line 515 by the remark that one may restrict $N$ to an odd prime).
- **Discrepancy**: While the MDS property and $d_A(\mathcal{C}) = r + 1$ hold for every integer
  $N \ge 1$, Fossorier's $4$-cycle condition requires
  $(i_1 - i_2)(t_{j_1} - t_{j_2}) \not\equiv 0 \pmod{N}$ for all $0 \le i_1 < i_2 < r$ and
  $j_1 \ne j_2$. When $N$ is composite and $r > 2$ shares a nontrivial divisor with $N$, distinct
  shifts $t_{j_1} \ne t_{j_2}$ in $[N]$ can violate this congruence even when all pairwise binomial
  $\gcd$ conditions hold. Specifically, for $N = 9$, $F = \mathbb{F}_{11}$ ($\gcd(9, 11) = 1$,
  $q - 1 = 10 \ge m = 5$), $r = 4 < m = 5$, $s = (1, 2, 3, 4, 5)$, and $t = (1, 4, 2, 3, 5)$, all
  hypotheses of Theorem 9 hold and the code is MDS, but $(0 - 3)(1 - 4) = 9 \equiv 0 \pmod{9}$
  produces a $4$-cycle.
- **Counterexample in Lean**: `Papers.arxiv_2511_22183.exists_composite_taurefine_not_isFourCycleFree`
  (`Papers/arxiv_2511_22183/UnpuncturedCsm.lean`).
- **Repaired statements in Lean**: The MDS property for general $N \ge 1$ is proved in
  `taurefine_isMDSArrayCode`, `taurefine_minArrayDist_eq`, and
  `taurefine_isMDSArrayCode_of_coprime_card_sub_one`; $4$-cycle-freeness is proved when $N$ is prime
  (`taurefine_isFourCycleFree_of_prime`, `taurefine_six_le_egirth_of_prime`,
  `taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime`) and for arbitrary $N \ge 1$ when
  $r \le 2$ (`taurefine_isFourCycleFree_of_r_le_two`) in
  `Papers/arxiv_2511_22183/UnpuncturedCsm.lean`.

---

### 4. Theorem 15 (Section 4, lines 699–766, Eqs. (18)–(19))

- **Printed statement**: Let $r < m$, $N > 1$ with $\gcd(N, q) = 1$ where $\mathrm{char}(\mathbb{F}_q) = 2$,
  and let $A_1, \dots, A_m$ be $N \times N$ circulant matrices over $\mathbb{F}_q$ whose associated
  polynomials $a_1(x), \dots, a_m(x)$ have even Hamming weight $t$. Assuming that for every
  $r$-subset $\{i_1, \dots, i_r\} \subseteq [m]$ the $q$-Moore product polynomial satisfies Eq. (18)
  ($\gcd = x - 1$ with $x^N - 1$), the $1$-punctured block matrix $H = (\mathrm{Pu}(A_j^{2^i}, 1))$
  of Eq. (19) defines an $(m, m - r)$ MDS array code of sub-packetization level $N - 1$.
- **Discrepancy**: In the proof (line 755), the authors deduce that each row of $A_j^{2^k}$ sums to
  $0$ (so its last column is a linear combination of the first $N - 1$ columns) from even Hamming
  weight $t$ and $\mathrm{char}(\mathbb{F}_q) = 2$. Over $\mathbb{F}_2$ (or for $\{0, 1\}$-valued
  circulant matrices over $\mathbb{F}_q$, as introduced on line 555), even weight is equivalent to
  $\sum_{k=0}^{N-1} a_{j, k} = 0$, and the $2$-Moore determinant divides the $q$-Moore determinant.
  Over a proper extension $\mathbb{F}_q$ ($q = 2^e \ge 4$), however, a polynomial of even Hamming
  weight with general $\mathbb{F}_q$-coefficients need not have $a_j(1) = 0$: over
  $\mathbb{F}_4 = \mathbb{F}_2(\omega)$ ($\omega^2 + \omega + 1 = 0$) with $N = 5$ ($\gcd(5, 4) = 1$),
  $r = 2 < m = 3$, and weight $t = 2$, the polynomials $a_0(x) = x^3 + x^4$,
  $a_1(x) = \omega x^3 + (\omega + 1) x^4$, and $a_2(x) = x^3 + (\omega + 1) x^4$ satisfy Eq. (18)
  for every ordered pair, yet the $2 \times 2$ punctured block on columns $\{0, 1\}$ in Eq. (19) is
  singular.
- **Counterexamples in Lean**: `Papers.arxiv_2511_22183.charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four`
  and `Papers.arxiv_2511_22183.exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode`
  (`Papers/arxiv_2511_22183/MooreCodes.lean`).
- **Repaired statements in Lean**: Replacing even Hamming weight by the zero-row-sum condition
  $\sum_{k=0}^{N-1} a_{j, k} = 0$ yields Eq. (19) with exact $2^i$ exponents over any finite field
  of characteristic $2$ (`mimiLv1_charTwo_zeroRowSum_isMDSArrayCode`), which immediately covers
  even-weight binary circulants over $\mathbb{F}_2$ (`mimiLv1_evenWeight_zmod2_isMDSArrayCode`) and
  even-cardinality `{0, 1}` index-set circulants over any finite field of characteristic $2$
  (`mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode` and Theorem 16 in
  `thmsec_isMDSArrayCode_and_isFourCycleFree`), while `mimiLv1_isMDSArrayCode` establishes the
  $|F|^i$-exponent Frobenius Moore analogue over arbitrary finite fields
  (`Papers/arxiv_2511_22183/MooreCodes.lean`).

---

### 5. Examples 17 & 18 (Section 4, lines 811–826 and 834–870)

- **Printed statements**:
  1. In the second part of Example 17 (lines 811–826, $q = 2, r = 2, N = 133$),
     twelve binomials $a_1(x), \dots, a_{12}(x)$ (with $a_4(x) = x^{46} + x^{116}$) are stated to
     satisfy the constraints of Theorem 16 to form an MDS array code $\mathcal{C}_{11}$.
  2. In Example 18 (lines 834–870, $q = 2, r = 2, N = 1453$), binomials including
     $a_3(x) = x^{1322} + x^{63}$ and $a_4(x) = x^{1322} + x^{63}$ (with the label $a_{27}(x)$ also
     printed twice on lines 863–864) are stated to satisfy Theorem 16.
- **Discrepancies**:
  1. For $N = 133 = 7 \times 19$, $a_4(x) = x^{46}(1 + x^{70})$ has $70 = 7 \times 10$, so $x^7 - 1$
     divides both $a_4(x)$ and $x^{133} - 1$ over $\mathbb{F}_2$, giving
     $\gcd(a_4(x), x^{133} - 1) = x^7 - 1 \ne x - 1$ (and hence Eq. (18) fails on every pair
     containing $a_4$). By contrast, the first construction in Example 17 ($N = 239$, $\mathcal{C}_{10}$)
     satisfies all hypotheses of Theorem 16 with exact girth $6$
     (`example17_zmod2_N239_m12_witness`), and the $12$-mark ruler $\mathrm{GR}(12, 133)$ on line
     809 is a valid $133$-modular Golomb ruler (`example17_gr12_133_witness`).
  2. In Example 18 ($N = 1453$), $a_3(x)$ and $a_4(x)$ are identical, so $a_4(x) - a_3(x) = 0$ and
     $\gcd(a_3(x) a_4(x) (a_4(x) - a_3(x)), x^{1453} - 1) = x^{1453} - 1 \ne x - 1$.
- **Disproofs & verified counterparts in Lean**: `Papers.arxiv_2511_22183.example17_N133_a4_gcd_ne_X_sub_one`
  and `Papers.arxiv_2511_22183.example18_N1453_a3_eq_a4` establish both $\gcd$ failures, while
  `Papers.arxiv_2511_22183.example17_zmod2_N239_m12_witness` (Example 17 Part 1, $N = 239$,
  $m = 12$) and `Papers.arxiv_2511_22183.example19_zmod2_N163_m12_witness` (Example 19,
  $N = 163$, $m = 12$) verify all hypotheses and conclusions of Theorem 16 and the
  $q = 2, r = 2$ binomial construction (`Papers/arxiv_2511_22183/BinomialExamples.lean`).
