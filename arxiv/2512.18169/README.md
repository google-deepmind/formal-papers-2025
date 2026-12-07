# Lean 4 Formalization of *Alternating Power Difference and Matrix Symmetry* (`arXiv:2512.18169v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Alternating Power Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
- **Author(s)**: Kenichi Takemura
- **Copyright**: Copyright © 2025 Kenichi Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18169 (`arXiv:2512.18169v1`, submitted 2025-12-20); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Highlights

This directory formalizes in Lean 4 all definitions, propositions, theorems, remarks, numerical
verification tables, and **all 17 conjectured closed-form formulas** of `arXiv:2512.18169v1` strictly
inside `namespace Papers.arxiv_2512_18169`. Every theorem and every conjectured formula in the
paper is proved unconditionally for all orders $n$ (and all positive shifts $d$) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms.

### Mathematical Highlights

1. **Universal APD Vanishing, Determinantal Expansion, and Multiset PTE (`Defs.lean`, `UniversalMatrixApd.lean`, Sections 3–4 & 13)**:
   - Formalizes the $m$-th Alternating Power Difference
     $\mathrm{APD}_m(f) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma) f(\sigma)^m$, the even/odd
     power-sum and multiset PTE balance characterizations (`apd_eq_zero_iff_sum_alternating`,
     `apd_eq_zero_iff_sum_alternatingGroup`, `apd_eq_zero_iff_multiset_pow_sum_eq`,
     `isMultisetPteSolution_even_odd_iff_apd_eq_zero`), the first appearance degree
     $m_1(f) \in \mathbb{N} \cup \{\infty\}$ (`firstAppearanceDegree`), the trace-permutation
     correspondence $f_A(\sigma) = \mathrm{tr}(A P_\sigma) = \sum_i A_{i,\sigma(i)}$
     (`matrixPermFunc`), and the proper-set and multiset Prouhet–Tarry–Escott relations
     (`IsPteSolution`, `IsMultisetPteSolution`).
   - Proves that for *every* $n \times n$ matrix $A$ over a commutative ring, $\mathrm{APD}_m(A) = 0$
     for all $m < n - 1$ (`matrixApd_eq_zero_of_lt`) and
     $\mathrm{APD}_{n-1}(A) = (n - 1)! \sum_{u} \det(A^{(u)})$, where $A^{(u)}$ replaces row $u$ of
     $A$ with $(1, \dots, 1)$ (`matrixApd_pred_eq_factorial_mul_sum_det`).

2. **Identity Matrix $I_n$ and Standard Circulant Matrix $C_n$ (`IdentityAndCirculant.lean`, Sections 5–6)**:
   - Formalizes $C_n$ on canonical `Matrix.backCirculant` (`stdCirculantMatrix`) and relates it to
     `Matrix.circulant`, proving unconditionally Conjectures 1–4 for all $n \ge 2$:
     $m_1(I_n) = m_1(\mathrm{fix}) = n - 1$, $\mathrm{APD}_{n-1}(I_n) = n!$,
     $m_1(C_n) = m_1(\mathrm{fix}) = n - 1$, and
     $\mathrm{APD}_{n-1}(C_n) = (-1)^{T_{n-1}} n^{n-2} \mathrm{APD}_{n-1}(\mathrm{fix}) =
     (-1)^{T_{n-1}} n^{n-2} n!$, plus exact verification of Tables 1 and 2 for $2 \le n \le 10$.

3. **Row-Shifted Power Lattices, Multiplication Table Lattices & Superfactorial Family (`PowerLattices.lean`, `LatticeAndMultTable.lean`, `SuperfactorialFamily.lean`, Sections 7, 9, 11 & 13.2)**:
   - Formalizes $A_{d,r}[i, j] = (j + (i-1)d)^r$ for both natural (`rowShiftedPowerLattice`) and
     integer (`zpowRowShiftedPowerLattice`) exponents, $M^{(r)}_n[i, j] = (i \cdot j)^r$, canonical
     Hankel symmetry at $d = 1$ (`rowShiftedPowerLattice_one_shift_eq_hankelMatrix` via
     `NumericalAnalysis.hankelMatrix`), $4 \times 4$ benchmark examples, and Proposition 1
     ($m_1(A_{d,1}) = \infty$, plus multiset PTE corollary `isMultisetPteSolution_rowShiftedPowerLattice_one`).
   - Proves unconditionally Conjectures 5–6 and 10–12 for all $n \ge 2$ and $d \ge 1$:
     $m_1(M_n) = m_1(A_{d,2}) = T_{n-1}$, $\mathrm{APD}_{T_{n-1}}(M_n) = V_{\mathrm{Core}}(n) =
     T_{n-1}! \prod_{k=1}^{n-1} k!$, and
     $\mathrm{APD}_{T_{n-1}}(A_{d,2}) = (2d)^{T_{n-1}} V_{\mathrm{Core}}(n)$, together with the
     unified superfactorial-family theorem (Table 9), multiset PTE characterization
     (`isMultisetPteSolution_multTableMatrix_and_rowShifted_two`), and Tables 3, 4, and 7 ($2 \le n \le 7$).

4. **Hilbert Matrix $H_n$ and Harmonic Relation (`HilbertInverse.lean`, `HilbertMatrix.lean`, Section 8)**:
   - Reuses canonical `Matrix.hilbertMatrix`, proves $H_n = A_{1,-1}$
     (`hilbertMatrix_eq_zpowRowShiftedPowerLattice`), Cauchy's factorial determinant formula
     (`det_hilbertMatrix_eq_prod_Icc`), the closed-form integer inverse matrix $H_n^{-1}$
     (`hilbertMatrix_inv`), and unconditionally Conjectures 7–9 for all $n$:
     $m_1(H_n) = n - 1$ ($n \ge 2$), $\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot n!$ ($n \ge 1$),
     and the Harmonic Relation $\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot \mathrm{APD}_{n-1}(I_n)$,
     alongside exact rational verification of Tables 5 and 6 for $n \le 7$ (see
     `## Formalization Notes` below regarding three floating-point-rounded denominators printed in
     Table 5).

5. **Standard Vandermonde Matrix $V_n$ and Symmetric Pascal Matrix $P_n$ (`VandermondeAndPascal.lean`, Sections 10 & 12)**:
   - Formalizes $V_n$ via `Matrix.vandermonde` and $P_n$ via canonical `Matrix.symmPascal`
     (recalling `Matrix.det_symmPascal`), proves the three-way Fact 1 identity
     $\det(V_n) = \prod_{i < j} (j - i) = \prod_{k=1}^{n-1} k!$ (`det_stdVandermondeMatrix_three_way`),
     the full $7 \times 7$ evaluation of $P_7$ (`pascalMatrix_seven`), and unconditionally Conjectures 13–17
     for all $n \ge 2$: $m_1(V_n) = n - 1$,
     $\mathrm{APD}_{n-1}(V_n) = (n-1)! \det(V_n) = (n-1)! \prod_{k=1}^{n-1} k!$,
     $m_1(P_n) = n - 1$, $\mathrm{APD}_{n-1}(P_n) = (n-1)!$, and
     $\mathrm{APD}_{n-1}(I_n) = n \cdot \mathrm{APD}_{n-1}(P_n)$, plus Tables 8 and 10 ($2 \le n \le 7$).

## File Layout

| File | Paper Sections | Description |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_18169.lean` | All | Top-level umbrella export module |
| `Papers/arxiv_2512_18169/Defs.lean` | Sections 3, 4, 13 | Triangular numbers, APD, $m_1$, $f_A$, and PTE relations |
| `Papers/arxiv_2512_18169/UniversalMatrixApd.lean` | Sections 3, 4, 13.2 | Alternating/multiset PTE equivalences, universal low-degree vanishing & determinantal expansion |
| `Papers/arxiv_2512_18169/PowerLattices.lean` | Sections 7.1–7.3, 8.2, 9.1, 9.4 | Row-shifted $r$-th power lattices ($\mathbb{N}$ & $\mathbb{Z}$), canonical Hankel bridge, $4 \times 4$ examples, $M^{(r)}_n$, $V_{\mathrm{Core}}$ |
| `Papers/arxiv_2512_18169/HilbertInverse.lean` | Section 8.3 | Cauchy's determinant formula (`Theorem 1`, `Eq. (1)`) and explicit integer inverse $H_n^{-1}$ |
| `Papers/arxiv_2512_18169/IdentityAndCirculant.lean` | Sections 5, 6 | Identity matrix $I_n$, fixed-point count $\mathrm{fix}$, standard circulant matrix $C_n$ via `Matrix.backCirculant` |
| `Papers/arxiv_2512_18169/LatticeAndMultTable.lean` | Sections 7.4, 7.5 | Proposition 1 ($r = 1$ perfect symmetry & multiset PTE), multinomial engine, $A_{d,2}$ formulas |
| `Papers/arxiv_2512_18169/HilbertMatrix.lean` | Section 8 | $H_n = A_{1,-1}$ identity, Hilbert APD & Harmonic Relation, Tables 5 & 6 |
| `Papers/arxiv_2512_18169/VandermondeAndPascal.lean` | Sections 10, 12 | Standard Vandermonde matrix $V_n$, three-way Fact 1, symmetric Pascal matrix $P_n$ via `Matrix.symmPascal` |
| `Papers/arxiv_2512_18169/SuperfactorialFamily.lean` | Sections 7.5, 9, 11, 13.2 | Multiplication table $M_n$ APD, core reconstruction, superfactorial family, multiset PTE, Tables 3, 4, 7 |

## Formalization Notes

All mathematical definitions, propositions, theorems, and all 17 conjectured closed-form formulas in
`arXiv:2512.18169v1` (`main.tex`) hold as stated and are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Numerical Precision Note in Table 5 (`main.tex:534–536`, `arXiv:2512.18169v1`)**:
  While Cauchy's closed-form determinant formula in Theorem 1, Eq. (1) (`main.tex:506–512`) and all
  exact rational APD entries in Table 6 (`main.tex:553–558`) are exact, the denominators
  $|\det(H_n)|^{-1}$ printed in rows $n = 5, 6, 7$ of Table 5 reflect floating-point rounding on
  the ill-conditioned Hilbert matrix rather than exact rational arithmetic:
  - $n = 5$: Table 5 prints $2{,}679{,}261{,}248{,}000$, whereas Cauchy's exact formula gives
    $(\det(H_5))^{-1} = 266{,}716{,}800{,}000$ (consistent with Table 6's exact entry
    $\mathrm{APD}_4(H_5) = \det(H_5) \cdot 5 \cdot 5! = 600 / 266{,}716{,}800{,}000 = 1 / 444{,}528{,}000$).
  - $n = 6$: Table 5 prints $18{,}659{,}174{,}577{,}488{,}960{,}000$, whereas Cauchy's exact formula gives
    $(\det(H_6))^{-1} = 186{,}313{,}420{,}339{,}200{,}000$ (consistent with Table 6's exact entry
    $\mathrm{APD}_5(H_6) = 4{,}320 / 186{,}313{,}420{,}339{,}200{,}000 = 1 / 43{,}128{,}106{,}560{,}000$).
  - $n = 7$: Table 5 prints $2{,}338{,}902{,}891{,}334{,}648{,}719{,}872{,}000{,}000$, whereas Cauchy's exact
    formula gives $(\det(H_7))^{-1} = 2{,}067{,}909{,}047{,}925{,}770{,}649{,}600{,}000$ (consistent with Table 6's
    exact entry $\mathrm{APD}_6(H_7) = 35{,}280 / 2{,}067{,}909{,}047{,}925{,}770{,}649{,}600{,}000 =
    1 / 58{,}614{,}202{,}038{,}712{,}320{,}000$).
  - Both the exact rational determinants and reciprocals for $1 \le n \le 7$
    (`Papers.arxiv_2512_18169.table_hilbert_det`) and the inequality against the three printed
    figures (`Papers.arxiv_2512_18169.table_hilbert_det_printed_ne`, proved under standard Lean
    axioms) are formalized over `ℚ` in `Papers/arxiv_2512_18169/HilbertMatrix.lean`, together with
    all six exact rational APD entries of Table 6 (`Papers.arxiv_2512_18169.table_hilbert_apd`).
