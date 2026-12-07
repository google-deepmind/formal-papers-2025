# The Bracket Polynomial of the Celtic Link Shadow $\mathit{CK}_4^{2n}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All counterexamples and adjusted formulations below are formalized and machine-checked in [`Papers/arxiv_2508_10410/Errata.lean`](Papers/arxiv_2508_10410/Errata.lean) and [`Papers/arxiv_2508_10410/FourTangleClosedForm.lean`](Papers/arxiv_2508_10410/FourTangleClosedForm.lean).

### 1. Missing factor $r$ in the constant term of $a_6^{(n)}$ and $a_7^{(n)}$

* **Source location**: `main.tex`, lines 656 and 658 (`arXiv:2508.10410v1`, Section 4).
* **Note**: In the closed-form expressions for $a_6^{(n)}$ and $a_7^{(n)}$, the final constant term inside the numerator brackets is printed as $+ 4 r x^2 - 4$ instead of $+ 4 r x^2 - 4 r$. Since $G_0 = g_1$, we have $a_6^{(0)} = a_7^{(0)} = 0$, whereas the printed numerator evaluates at $n = 0$ to $- 4 r x^2 + 4 r + 4 r x^2 - 4 \ne 0$ (for example, at $x = 3$, $r = \sqrt{2x+3} = 3$, the printed RHS evaluates to $24 \ne 0$).
* **Formalized counterexample**: `Papers.arxiv_2508_10410.erratum_a6_a7_counterexample` in [`Errata.lean`](Papers/arxiv_2508_10410/Errata.lean).
* **Formalization**: Replacing $+ 4 r x^2 - 4$ with $+ 4 r x^2 - 4 r$ makes the closed forms for $a_6^{(n)}$ and $a_7^{(n)}$ hold for all $n \ge 0$ (`Papers.arxiv_2508_10410.fundamentalCoeff_repaired_closedForms` in [`FourTangleClosedForm.lean`](Papers/arxiv_2508_10410/FourTangleClosedForm.lean)).

### 2. Missing factor $r$ in the constant term of $a_9^{(n)}$

* **Source location**: `main.tex`, line 664 (`arXiv:2508.10410v1`, Section 4).
* **Note**: In the closed-form expression for $a_9^{(n)}$, the final term inside the numerator is printed as $- 4 q x^2$ instead of $- 4 q r x^2$. At $x = 3$, $r = 3$, $q = \sqrt{369}$, $n = 0$, the true coefficient $a_9^{(0)} = 0$ gives LHS $0$, whereas the published RHS evaluates to $72\sqrt{369} \ne 0$.
* **Formalized counterexample**: `Papers.arxiv_2508_10410.erratum_a9_counterexample` in [`Errata.lean`](Papers/arxiv_2508_10410/Errata.lean).
* **Formalization**: Replacing $- 4 q x^2$ with $- 4 q r x^2$ makes the closed form for $a_9^{(n)}$ hold uniformly for all $n \ge 0$ (`Papers.arxiv_2508_10410.fundamentalCoeff_repaired_closedForms` in [`FourTangleClosedForm.lean`](Papers/arxiv_2508_10410/FourTangleClosedForm.lean)).

### 3. Sign typo in the definition of the eigenvalue $\lambda_4$

* **Source location**: `main.tex`, line 687 (`arXiv:2508.10410v1`, Section 4).
* **Note**: The eigenvalue $\lambda_4$ is printed as $\lambda_4 := \frac{1}{2}\left(x^2 + 4x + 4 + \sqrt{x^4 + 4x^3 + 12x^2 + 20x + 12}\right)$, which duplicates $\lambda_5$ on line 688 instead of giving the conjugate root of $\lambda^2 - (x+2)^2\lambda + (x+1)^3 = 0$. At $x = 1$, $q = 7$, the printed value gives $\lambda_4 + \lambda_5 = 16 \ne 9 = (x+2)^2$.
* **Formalized counterexample & repair**: `Papers.arxiv_2508_10410.erratum_lambda4_counterexample_and_repair` in [`Errata.lean`](Papers/arxiv_2508_10410/Errata.lean).
* **Formalization**: Setting $\lambda_4 := \frac{1}{2}\left(x^2 + 4x + 4 - \sqrt{x^4 + 4x^3 + 12x^2 + 20x + 12}\right)$ gives $\lambda_4 + \lambda_5 = (x+2)^2$ and $\lambda_4 \lambda_5 = (x+1)^3$.

### 4. Sign typo in the base of the second power in $\langle \overline{G_n} \rangle$

* **Source location**: `main.tex`, line 743 (`arXiv:2508.10410v1`, Section 4).
* **Note**: In the closed-form expression for $\langle \overline{G_n} \rangle$, the second term prints $\left(\frac{p + q}{2}\right)^n (x^3 + 2x^2 - (q - 2)x + 2)$ instead of $\left(\frac{p - q}{2}\right)^n (x^3 + 2x^2 - (q - 2)x + 2)$. At $x = -1$, $q = 1$, $n = 1$, where $\langle \overline{G_1} \rangle = x(x+1)^3 = 0$, the left-hand side $2q\langle \overline{G_1} \rangle$ equals $0$, whereas the printed right-hand side evaluates to $2 \ne 0$.
* **Formalized counterexample**: `Papers.arxiv_2508_10410.erratum_G_closure_counterexample` in [`Errata.lean`](Papers/arxiv_2508_10410/Errata.lean).
* **Formalization**: Replacing $\left(\frac{p + q}{2}\right)^n$ in the second term with $\left(\frac{p - q}{2}\right)^n$ makes the closed form hold for all $n \ge 0$ (`Papers.arxiv_2508_10410.shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul` in [`FourTangleClosedForm.lean`](Papers/arxiv_2508_10410/FourTangleClosedForm.lean)).

## Source & Attribution

- **Title**: *The bracket polynomial of the Celtic link shadow $CK_4^{2n}$*
- **Author(s)**: Franck Ramaharo
- **Copyright**: Copyright © 2025 Franck Ramaharo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10410 (`arXiv:2508.10410v1`); arXiv math.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

* **Verification**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, tables, and derivations in `arXiv:2508.10410v1` (Sections 1–4):

* **Section 2 (Shadow bracket polynomial)**: Single-variable shadow bracket $\langle D \rangle \in \mathbb{Z}[x]$ on planar diagram codes (`TauCeti.PDCode`), skein axioms `(K1)`–`(K3)`, state-sum expansion $\langle D \rangle = \sum_S x^{|S|}$, and connected-sum multiplicativity $\langle D_1 \# D_2 \rangle = x^{-1} \langle D_1 \rangle \langle D_2 \rangle$.
* **Section 3 (Recurrence relations & closed form for $\mathit{CK}_4^{2n}$)**:
  * Inductive construction of the barrier-free Celtic link shadow $\mathit{CK}_4^{2n}$ (`celticShadow`, indexed by $n \ge 0$ corresponding to $\mathit{CK}_4^{2(n+1)}$) and its smoothed intermediate shadows $H_2^{2n+1}\mathit{CK}_4^{2(n+1)}$, $V_2^{2n+1}\mathit{CK}_4^{2(n+1)}$, $V_1^{2n}\mathit{CK}_4^{2n}$, $H_3^{2n}H_1^{2n}\mathit{CK}_4^{2n}$, and $V_3^{2n}H_1^{2n}\mathit{CK}_4^{2n}$ (Remark 1, Equation (3.1)).
  * **Lemma 3.1** (Equations (3.2)–(3.5)): Four coupled linear recurrences relating $\langle \mathit{CK}_4^{2n} \rangle$ and its smoothed descendants.
  * **Lemma 3.2** (Equations (3.6)–(3.9)): Elimination to the coupled $2 \times 2$ system and second-order constant-coefficient linear recurrences.
  * **Theorem 3.3** (Equations (3.10)–(3.13) and Table 1): $2 \times 2$ transfer-matrix representation (3.11), characteristic polynomial, Binet closed-form expression (3.10) for $\langle \mathit{CK}_4^{2n} \rangle$, companion closed form for $\langle V_2^{2n-1} \mathit{CK}_4^{2n} \rangle$, rational generating function (3.12)–(3.13), and exact polynomial coefficients for $n = 1, \dots, 7$ (Table 1).
  * **Remark 2 & Remark 3** (Equations (3.14)–(3.15)): Closed formulas for $m$-foil shadows, $\langle \mathit{CK}_4^4 \rangle = x^2(x+1)^2$, $\langle \mathit{CK}_4^6 \rangle = \langle F_6 \rangle + \langle F_3 \# F_3 \rangle$, and the dihedral $\mathcal{D}_2$-orbit decomposition (`[2, 2, 2, 1, 4, 4]`) of the 15 single-circle states of $\mathit{CK}_4^6$.
* **Section 4 (4-tangle framework & diagram monoid $\mathcal{K}_4$)**:
  * **Definition 4.1** (Equation (4.1)): 4-tangles, the 14 crossingless basis elements $g_1, \dots, g_{14}$ of $\mathcal{K}_4$, numerator closure $\overline{T}$, vertical concatenation $T T'$, and iterated self-concatenation $G_n = G \cdots G$ of the fundamental 3-crossing tangle $G$ (Equation (4.2)).
  * **Table 2**: Exact multiplication rules $g_i g_{i_j}$ for all $i \in \{1, \dots, 14\}$ and $j \in \{1, \dots, 8\}$.
  * **Lemmas 4.1, 4.3, and 4.4** (Equations (4.3), (4.4)–(4.5), and (4.6)–(4.7)): State-vector recurrence $A_{n+1} = M A_n$, explicit $14 \times 14$ transfer matrix $M$, and numerator closure dot-product formula.
  * **Theorem 4.5** (Equations (4.8)–(4.9)): $\langle \overline{G_n} \rangle = (x + 1)^2 \langle \mathit{CK}_4^{2n} \rangle$ for all $n \ge 1$.
  * **Spectral & closed-form analysis**: Characteristic polynomial $\chi(M, \lambda)$, reflection symmetries of $a_1^{(n)}, \dots, a_{14}^{(n)}$, sharp repaired closed forms for all 14 coefficients $a_i^{(n)}$ and $\langle \overline{G_n} \rangle$, and the algebraic derivation of Theorem 3.3 from Theorem 4.5.

Four minor typographical slips in display equations of Section 4 (`arXiv:2508.10410v1`) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and [`Papers/arxiv_2508_10410/Errata.lean`](Papers/arxiv_2508_10410/Errata.lean).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (`(K1)`–`(K3)`, state sum, connected sum) | [`ShadowBracket.lean`](Papers/arxiv_2508_10410/ShadowBracket.lean) | `shadowBracket`, `shadowBracket_circle`, `shadowBracket_circle_disjointUnion`, `shadowBracket_insertCrossing`, `shadowBracketAt_connectedSum` |
| Section 3 (Celtic shadow $\mathit{CK}_4^{2n}$ & smoothings) | [`CelticDiagram.lean`](Papers/arxiv_2508_10410/CelticDiagram.lean) | `celticShadow`, `h2Celtic`, `v21Celtic`, `hCeltic`, `vvCeltic`, `hhvCeltic`, `vhvCeltic` |
| Section 3 (Lemmas 3.1 & 3.2) | [`CelticRecursion.lean`](Papers/arxiv_2508_10410/CelticRecursion.lean) | `shadowBracket_celticShadow_rec_R1`..`R4`, `shadowBracket_celticShadow_rec2`, `shadowBracket_celticShadow_rec5` |
| Section 3 (Remarks 2 & 3) | [`CelticExamples.lean`](Papers/arxiv_2508_10410/CelticExamples.lean) | `shadowBracket_foilPDCode`, `shadowBracket_celticShadow_one`, `shadowBracket_celticShadow_two`, `celtic6_orbit_count`, `celtic6_orbit_sizes` |
| Section 3 (Theorem 3.3, generating function, Table 1) | [`CelticClosedForm.lean`](Papers/arxiv_2508_10410/CelticClosedForm.lean) | `celticBracket_matrix_form`, `celticStatesMatrix2_charpoly`, `shadowBracket_celticShadow_closedForm`, `shadowBracket_celticShadow_real_closedForm`, `celticGeneratingSeries_pq_eq`, `shadowBracket_celticShadow_table1` |
| Section 4 (Perfect-matching gluing infrastructure) | [`MatchingGluing.lean`](Papers/arxiv_2508_10410/MatchingGluing.lean), [`MatchingGluingAlgebra.lean`](Papers/arxiv_2508_10410/MatchingGluingAlgebra.lean) | `glueMatching`, `glueLoopCount`, `glueMatching_sumAssoc`, `glueLoopCount_sumAssoc`, `orbitCount_involutive_mul_div_two` |
| Section 4 (Definition 4.1, $\mathcal{K}_4$, tangle $G$) | [`FourTangle.lean`](Papers/arxiv_2508_10410/FourTangle.lean) | `FourTangle`, `basisG`, `FourTangle.closure`, `closureLoopCount_basisG`, `FourTangle.concat`, `FourTangle.iterConcat`, `fundamentalTangle`, `fundamentalTangle_bracketVec`, `statesMatrix14` |
| Section 4 (Table 2, Lemmas 4.1, 4.3, 4.4, Theorem 4.5) | [`TangleConcatRecursion.lean`](Papers/arxiv_2508_10410/TangleConcatRecursion.lean) | `basisConcat_basisG`, `FourTangle.coeff_concat`, `fundamentalTangle_iterConcat_bracketVec_succ`, `fundamentalTangle_iterConcat_bracketVec`, `shadowBracket_fundamentalTangle_iterConcat_closure`, `shadowBracket_fundamentalTangle_iterConcat_closure_eq_celtic` |
| Section 4 ($\chi(M)$, symmetries, minimal recurrences) | [`FourTangleSpectral.lean`](Papers/arxiv_2508_10410/FourTangleSpectral.lean) | `statesMatrix14Over_charpoly`, `statesMatrix14Over_charpoly_factored`, `fundamentalCoeff_symmetries`, `statesMatrix14_upper_rec4`, `statesMatrix14_rec6` |
| Section 4 (6-step recurrence solver & eigenvalue powers) | [`FourTangleRecurrenceSolver.lean`](Papers/arxiv_2508_10410/FourTangleRecurrenceSolver.lean) | `stepEval_1`..`12`, `solve_rec6_r_coord`, `solve_rec6_rq_coord`, `solve_rec6_rq_coord_succ` |
| Section 4 ($a_i^{(n)}$, $\langle \overline{G_n} \rangle$, Theorem 3.3 re-derivation) | [`FourTangleClosedForm.lean`](Papers/arxiv_2508_10410/FourTangleClosedForm.lean) | `fundamentalCoeff_repaired_closedForms`, `shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul`, `shadowBracket_celticShadow_closedForm_from_tangleClosure` |
| Section 4 typographical formalization notes & repairs | [`Errata.lean`](Papers/arxiv_2508_10410/Errata.lean) | `erratum_a6_a7_counterexample`, `erratum_a9_counterexample`, `erratum_lambda4_counterexample_and_repair`, `erratum_G_closure_counterexample` |
