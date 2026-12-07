# Formalization of `arXiv:2502.01343v1` (Roswitha Hofer)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roswitha Hofer's preprint *"A note on matrices over $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once pure and once taken modulo $2$"* (`arXiv:2502.01343v1`).

## Formalization Notes

The notes below record statement discrepancies identified during formalization of Roswitha Hofer's preprint *"A note on matrices over $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once pure and once taken modulo $2$"* (`arXiv:2502.01343v1`, dated 2025-02-03, Hofer.tex).

### 1. Left-Hand Side of the Second Continued Fraction in Section 3 (`Proposition`)

- **Source location**: `Hofer.tex` (`arXiv:2502.01343v1`), Section 3, unlabelled `proposition` environment, line 261.
- **Note**:
  In Section 3 (`Hofer.tex`, lines 259–268), the proposition introduces the two formal Laurent series over $\mathbb{Q}$,
  $$\mathcal{L}_1 = \sum_{k \ge 0} c_k X^{-k-1} \quad \text{and} \quad \mathcal{L}_2 = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1},$$
  where $c_{2k} = (-1)^k C_k$ and $c_{2k+1} = 0$, and then displays the two continued fraction identities (line 261):
  $$\mathcal{L}_1 = [0; \overline{X}] \quad \text{and} \quad \mathcal{L}_1 = [0; s_1 X, s_2 X, s_3 X, \ldots].$$
  The second displayed equality contains a typographical misprint on the left-hand side: it prints $\mathcal{L}_1$ rather than $\mathcal{L}_2$ (as confirmed by the proof on line 267, which writes $[0, s_1 X, s_2 X, s_3 X, \ldots] = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1}$). Since $\mathcal{L}_1$ and $\mathcal{L}_2$ are distinct formal Laurent series (for instance, their $X^{-3}$ coefficients are $c_2 = -C_1 = -1$ and $c_2 \bmod 2 = 1$, respectively), the literal equality $\mathcal{L}_1 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ does not hold in $\mathbb{Q}((X^{-1}))$.

- **Formal Lean counterexample**:
  In [ContinuedFractions.lean](Papers/arxiv_2502_01343/ContinuedFractions.lean), over the canonical Laurent series field `LaurentSeries ℚ` (`HahnSeries ℤ ℚ`) with the paper's exact sequences `catalanSignedSeq`, `catalanSignedModTwoSeq`, and `paperfoldSeq`:
  - `Papers.arxiv_2502_01343.laurentSeriesPure_ne_laurentSeriesModTwo` proves `laurentSeriesPure ≠ laurentSeriesModTwo` by evaluating both series at exponent `3` (`X^{-3}`), where `laurentSeriesPure.coeff 3 = -1` and `laurentSeriesModTwo.coeff 3 = 1`.
  - `Papers.arxiv_2502_01343.erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold` proves `laurentSeriesPure ≠ LaurentSeries.cfLimit paperfoldCFSeq`, providing a counterexample to the literal second equality as printed in line 261.

- **Amended formal statement**:
  `Papers.arxiv_2502_01343.laurentSeriesModTwo_eq_cfLimit` in [ContinuedFractions.lean](Papers/arxiv_2502_01343/ContinuedFractions.lean) proves the intended second identity in $\mathbb{Q}((X^{-1}))$:
  $$\mathcal{L}_2 = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1} = [0; s_1 X, s_2 X, s_3 X, \ldots].$$

## Source & Attribution

- **Title**: *A note on matrices over $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once pure and once taken modulo $2$*
- **Author(s)**: Roswitha Hofer
- **Copyright**: Copyright © 2025 Roswitha Hofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01343 (`arXiv:2502.01343v1`, dated 2025-02-03); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, lemmas, propositions, corollaries, and quantitative remarks are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or conditional hypotheses.

- **Formalized coverage**: All mathematical definitions and proved/quantitative claims across Sections 1–4 of Hofer.tex (`arXiv:2502.01343v1`).
- **Repaired source discrepancy**: In Section 3 (`Hofer.tex`, line 261), the second identity of Proposition 1 prints $\mathcal{L}_1 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ with $\mathcal{L}_1$ on the left-hand side instead of $\mathcal{L}_2 = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1}$. We prove the amended identity `laurentSeriesModTwo_eq_cfLimit` for $\mathcal{L}_2$ together with the formal counterexample `erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold` showing $\mathcal{L}_1 \neq [0; s_1 X, s_2 X, s_3 X, \ldots]$; see `## Formalization Notes`.
- **Unformalized prose remarks**: Theorem A Item 5 (base-$p$ normal numbers from $P_2 \bmod p$) and Item (III) (base-$b$ normal numbers from $M_2$) are background literature citations in Section 2 without a formal discrepancy definition in the preprint and are not formalized.

## Module Structure

| Module | Mathematical Content |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2502_01343/Defs.lean) | Submatrix extractors (`upperSubmatrix`, `upperSquareSubmatrix`, `principalSubmatrix`), pure and modulo-2 Pascal matrices (`pascalUpper`, `pascalSymm`, `pascalUpperFamily`, `pascalUpperModTwo`, `pascalSymmModTwo`, `pascalUpperModTwoFamily`), Thue–Morse sequence (`thueMorse`), Catalan Hankel matrices (`catalanHankel`, `catalanHankelModTwo`), paperfolding sequence (`paperfoldWord`, `paperfoldSeq`), and formal Laurent series (`laurentSeriesPure`, `laurentSeriesModTwo`). |
| [PascalPure.lean](Papers/arxiv_2502_01343/PascalPure.lean) | Pure Pascal identities (`Theorem A`, Items 1–3 and 6–8): $P_1^T P_1 = P_2$, one-parameter group law $P_1(a) P_1(b) = P_1(a + b)$, unit structure and integer powers $P_1^a = P_1(a)$, and $\det(P_1^{(n, k)}) = \det(P_2^{(n, k)}) = \det(P_2^{(n)}) = 1$. |
| [PascalModTwo.lean](Papers/arxiv_2502_01343/PascalModTwo.lean) | Modulo-2 Pascal identities (`Theorem 1`, `Lemma 1`, Items (I)–(II), `Corollary 1`, `Corollary 2`, and Section 4 column reflection): semigroup law $M_1(a) M_1(b) = M_1(a + b)$, Thue–Morse $LDU$ factorization $M_1^T \mathrm{diag}((-1)^{t_i})_{i \ge 0} M_1 = M_2$, $\det(M_2^{(n)}) = \prod_{i=0}^{n-1} (-1)^{s_2(i)}$, $\det(M_1^{(n, k)}) = \pm 1$, $\det(M_1^{(n, k)}(a)) = \pm \prod_{i=0}^{n-1} a^{s_2(i+k) - s_2(i)}$, and $[M_2]_{i, j} = [M_1]_{i, 2^n - 1 - j}$ for $i, j < 2^n$. |
| [NiederreiterSeq.lean](Papers/arxiv_2502_01343/NiederreiterSeq.lean) | Digital $(t, s)$-sequence qualification (`Remark 1`, `Theorem A` Item 4, `Corollary 3`, `Remark 2`): row-independence, rank, determinant, and right-triangular invariance criteria; $(0, p)$-qualification of $(P_1(0), \dots, P_1(p - 1)) \bmod p$; $(0, 2)$-qualification of $(M_1(a), M_1(b)) \bmod p$ for $a \not\equiv b \pmod{p}$; and the $3$-dimensional contrast between $(P_1(0), P_1(1), P_1(2)) \bmod p$ ($p \ge 3$) and $(M_1(0), M_1(1), M_1(2)) \bmod p$. |
| [CatalanHankel.lean](Papers/arxiv_2502_01343/CatalanHankel.lean) | Catalan Hankel matrices (`Theorem 2`, `Figure 1`, `Remark 3`, and Section 4 Apwenian sequences): Lucas support characterization $h^{(2)}_{i, j} = 1 \iff \exists k \ge 1,\, i + j = 2^k - 2$, $\det(H_1^{(n)}) = \pm 1$ via ballot-triangle Vandermonde factorizations, explicit block reduction of $H_2^{(2^k - 1 + l)}$ to $\mathrm{diag}(H_2^{(2^k - l)}, J_{2l - 1})$, $\det(H_2^{(n)}) = \pm 1$, unique unit-triangular $LDU$ decompositions with $U = L^T$ for $H_1$ and $H_2$, and proof that $(c_k \bmod 2)_{k \ge 0}$ is Apwenian. |
| [ContinuedFractions.lean](Papers/arxiv_2502_01343/ContinuedFractions.lean) | Continued fractions in $\mathbb{Q}((X^{-1}))$ (`Proposition 1`, `Remark 3`, and Section 3 formalization note): closed-form $2$-adic formula $s_{2^a(2m+1)} = (-1)^m$ ($a = 0$) or $-(-1)^m$ ($a \ge 1$), $\mathcal{L}_1 = [0; \overline{X}]$, repaired $\mathcal{L}_2 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ via dyadic convergents at $2^r - 1$, degree-$1$ partial quotients, irrationality over $\mathbb{Q}(X)$, and counterexample to the literal $\mathcal{L}_1$ misprint in `Hofer.tex` line 261. |
| [arxiv-2502.01343.lean](Papers/arxiv_2502_01343/) | Umbrella module re-exporting all six formalization modules under `namespace Papers.arxiv_2502_01343`. |

## Key Formal Declarations

### Section 2: Pure and Modulo-2 Pascal Matrices and Niederreiter Sequences
- `pascalUpper_transpose_mul_pascalUpper`: $P_1^T P_1 = P_2$ (`Theorem A`, Item 1).
- `pascalUpperFamily_mul`, `pascalUpperUnit_zpow`: $P_1(a) P_1(b) = P_1(a + b)$ and $P_1^a = P_1(a)$ (`Theorem A`, Items 2–3).
- `det_upperSquareSubmatrix_pascalUpper`, `det_upperSquareSubmatrix_pascalSymm`, `det_principalSubmatrix_pascalSymm`: $\det(P_1^{(n, k)}) = \det(P_2^{(n, k)}) = \det(P_2^{(n)}) = 1$ (`Theorem A`, Items 6–8).
- `IsQualifiedTSSeq`, `isQualifiedTSSeq_iff_rank`, `isQualifiedZeroSSeq_iff_det`, `isQualifiedZeroSSeq_right_mul`: digital $(t, s)$-sequence qualification criteria over finite prime fields (`Remark 1`).
- `theoremA_item4_pascalUpperFamily_qualified`: $(P_1(0), P_1(1), \dots, P_1(p - 1)) \bmod p$ is qualified to construct a $(0, p)$-sequence over $\mathbb{F}_p$ (`Theorem A`, Item 4).
- `pascalUpperModTwoFamily_mul`: $M_1(a) M_1(b) = M_1(a + b)$ for all $a, b \in \mathbb{Z}$ (`Theorem 1`).
- `pascalUpperModTwo_transpose_mul_diag_mul`: $M_1^T \mathrm{diag}((-1)^{t_i})_{i \ge 0} M_1 = M_2$ (`Lemma 1`).
- `det_principalSubmatrix_pascalSymmModTwo`: $\det(M_2^{(n)}) = \prod_{i=0}^{n-1} (-1)^{s_2(i)}$ (`Item (I)`, `Corollary 1`).
- `det_upperSquareSubmatrix_pascalUpperModTwo`: $\det(M_1^{(n, k)}) = \pm 1$ (`Item (II)`).
- `sum_popcount_le_sum_popcount_add`, `det_upperSquareSubmatrix_pascalUpperModTwoFamily_int`, `det_upperSquareSubmatrix_pascalUpperModTwoFamily`: $\det(M_1^{(n, k)}(a)) = \pm \prod_{i=0}^{n-1} a^{s_2(i+k) - s_2(i)}$ (`Corollary 2`).
- `corollary3_pascalUpperModTwoFamily_qualified`: $(M_1(a), M_1(b)) \bmod p$ is qualified to construct a $(0, 2)$-sequence over $\mathbb{F}_p$ whenever $a \not\equiv b \pmod{p}$ (`Corollary 3`).
- `remark2_pure_dim3_qualified`, `remark2_modTwo_dim3_not_qualified`: $(P_1(0), P_1(1), P_1(2)) \bmod p$ is qualified for $(0, 3)$-sequences when $p \ge 3$, whereas $(M_1(0), M_1(1), M_1(2)) \bmod p$ is not qualified for $(0, 3)$-sequences for any prime $p$ (`Remark 2`).

### Sections 3 & 4: Catalan Hankel Matrices, Continued Fractions, Column Reflection, and Apwenian Sequences
- `catalanHankelModTwo_apply_eq_one_iff`, `catalanHankelModTwo_apply_eq_zero_of_not`: $h^{(2)}_{i, j} = 1 \iff \exists k \ge 1,\, i + j = 2^k - 2$.
- `det_principalSubmatrix_catalanHankel_eq_neg_one_pow`, `det_principalSubmatrix_catalanHankel`: $\det(H_1^{(n)}) = (-1)^{n(n-1)/2} = \pm 1$ (`Theorem 2`, part 1).
- `catalanHankelModTwo_block_reduction`, `det_principalSubmatrix_catalanHankelModTwo`: explicit unit-determinant block reduction of $H_2^{(2^k - 1 + l)}$ to $\mathrm{diag}(H_2^{(2^k - l)}, J_{2l - 1})$ and $\det(H_2^{(n)}) = \pm 1$ (`Theorem 2`, part 2, and `Figure 1`).
- `existsUnique_ldu_infinite_of_unit_principalMinors`, `eq_transpose_of_ldu_infinite_of_isSymm`, `catalanHankel_existsUnique_ldu`, `catalanHankel_ldu_isSymm`, `catalanHankelModTwo_existsUnique_ldu`, `catalanHankelModTwo_ldu_isSymm`: unique unit-triangular $LDU$ decompositions with $U = L^T$ for $H_1$ and $H_2$ (`Remark 3`).
- `paperfoldSeq_two_pow_mul_two_mul_add_one`: closed-form $2$-adic formula $s_{2^a (2m + 1)} = (-1)^m$ ($a = 0$) or $-(-1)^m$ ($a \ge 1$).
- `laurentSeriesPure_sq_add_mul`, `laurentSeriesPure_eq_cfLimit`: $\mathcal{L}_1^2 + X \mathcal{L}_1 = 1$ and $\mathcal{L}_1 = [0; \overline{X}]$ in $\mathbb{Q}((X^{-1}))$ (`Proposition 1`, first identity).
- `cfDen_paperfoldCFSeq_two_pow_sub_one`, `cfNum_paperfoldCFSeq_two_pow_sub_one`, `cfConv_paperfoldCFSeq_two_pow_sub_one`, `laurentSeriesModTwo_eq_cfLimit`: dyadic convergents and repaired continued fraction $\mathcal{L}_2 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ (`Proposition 1`, second identity).
- `natDegree_cfPartialQuot_laurentSeriesPure`, `natDegree_cfPartialQuot_laurentSeriesModTwo`, `laurentSeriesPure_irrational`, `laurentSeriesModTwo_irrational`: degree-$1$ partial quotients (`Remark 3`) and irrationality over $\mathbb{Q}(X)$.
- `laurentSeriesPure_ne_laurentSeriesModTwo`, `erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold`: formal counterexample showing $\mathcal{L}_1 \neq [0; s_1 X, s_2 X, s_3 X, \ldots]$ at the $X^{-3}$ coefficient (`Hofer.tex`, line 261).
- `pascalSymmModTwo_eq_pascalUpperModTwo_colRev`, `principalSubmatrix_pascalSymmModTwo_eq_submatrix_rev`: dyadic column reflection between $M_2^{(2^n)}$ and $M_1^{(2^n)}$ (Section 4).
- `IsApwenianSeq`, `isApwenianSeq_catalanSignedModTwoSeq`: $(c_k \bmod 2)_{k \ge 0}$ is an Apwenian sequence (Section 4).
