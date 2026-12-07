# Formalization of `arxiv-2510.01572`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James A. Sellers, *"Elementary Proofs and Generalizations of Recent
Congruences of Thejitha and Fathima"* (`arXiv:2510.01572v1`, submitted 2025-10-02; published in
*Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas
(RACSAM)* 120 (2026), Article 119).

## Source & Attribution

- **Title**: *Elementary Proofs and Generalizations of Recent Congruences of Thejitha and Fathima*
- **Author(s)**: James A. Sellers
- **Copyright**: Copyright © 2025 James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01572v1 (`arXiv:2510.01572v1`); Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas (RACSAM) 120 (2026), Article 119
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All compiled mathematical definitions, generating-function identities, $q$-series dissections,
lemmas, theorems, and corollaries in
`Thejitha_Fathima_ElementaryProofs_Oct1_2025.tex` (up to
`\end{document}` at line 1173; post-`\end{document}` draft material at lines 1175–1207 and
commented lines 185–194 are excluded) are formalized and proved in full with zero `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 4, the paper invokes Hirschhorn–Sellers (`[HS2005]`) for the $t = 0$ case
($a_2(27n + 18) \equiv 0 \pmod{3}$ and $a_2(27n) \equiv a_2(3n) \pmod{3}$); this formalization
proves all nine cases $0 \le t \le 8$ uniformly and directly under standard Lean axioms. See
[Formalization Notes](#formalization-notes) below for additional details.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2510.01572.lean`](Papers/arxiv_2510_01572/) | Root export module re-exporting all formalization submodules. |
| [`Papers/arxiv-2510.01572/Basic.lean`](Papers/arxiv_2510_01572/Basic.lean) | Odd-colored partition weight `oddColorWeight` and count `oddColoredPartitionCount` ($a_k(n)$), specialization identities $a_1(n) = p(n)$ and $a_2(n) = \overline{p}(n)$, generating series `oddColoredPartitionSeries`, denominator-cleared and infinite-product identities, theta series `DSeries` and `YSeries`, Lemma 2.1, Lemma 2.2, Lemma 2.3 (Frobenius congruence), and coefficient-extraction bridges. |
| [`Papers/arxiv-2510.01572/ModFiveAndSeven.lean`](Papers/arxiv_2510_01572/ModFiveAndSeven.lean) | Theorem 1.1 (`thm_infinite_families_mod7` and `_part1`–`_part5`), Theorem 1.2 (`thm_TF_mod5`), and Corollary 3.1 (`cor_infinite_family_mod5`). |
| [`Papers/arxiv-2510.01572/ModThreeDissections.lean`](Papers/arxiv_2510_01572/ModThreeDissections.lean) | Section 4 $3$-, $9$-, and $27$-dissections over `ZMod 3`, including the $(3, 1)$-dissection equation (`3n1_mod3`, `dissect_three_one_a5_mod_three`), `dissect_27_mod3_divisibility_zero`, `rShift`, `sShift`, and `dissect_27_eq_dissect_3_mod_three`. |
| [`Papers/arxiv-2510.01572/ModThreeCongruences.lean`](Papers/arxiv_2510_01572/ModThreeCongruences.lean) | Theorem 4.1 (`thm_mod3_divisibilities`), the Section 4 internal congruence theorem (`thm_mod3_internal_congruences`), intermediate $a_5$ congruences, exact division guards, Theorem 1.3 (`thm_TF_mod3`), Corollary 4.3 (`cor_new_inf_families_mod3`, `_a20`, `_a23`), and Corollary 4.4 (`cor_mod3_fullgeneralization`). |

## Source-to-Lean Correspondence

- **Section 1 (Definitions, Generating Functions, Main Theorems)**:
  - $a_k(n)$ (Equation (1.1), `genfn_general`): `oddColoredPartitionCount`, `oddColoredPartitionCount_one`,
    `oddColoredPartitionCount_two`, `oddColoredPartitionSeries_mul_pentagonalSeries_pow`,
    `oddColoredPartitionSeries_mul_tprod`, `oddColoredPartitionSeries_eq_fUnit`.
  - Theorem 1.1 (`thm:infinite_families_mod7`): `thm_infinite_families_mod7`
    (`thm_infinite_families_mod7_part1` through `thm_infinite_families_mod7_part5`).
  - Theorem 1.2 (`thm:TF_mod5`): `thm_TF_mod5`.
  - Theorem 1.3 (`thm:TF_mod3`): `thm_TF_mod3`.
- **Section 2 (Necessary Tools)**:
  - $D(q)$ and $Y(q)$ (Equations (2.1)–(2.2), `D_prod` and `Y_prod`): `DSeries`, `DSeries_eq_tsum`,
    `DSeries_mul_f_two`, `DSeries_eq_fUnit`, `YSeries`, `YSeries_eq_tsum`,
    `YSeries_mul_f_two_mul_f_three`, `YSeries_eq_fUnit`.
  - Lemma 2.1 (`lem:f2overf1squared_3diss`): `f2_div_f1_sq_three_dissect_mod_three_mul`,
    `f2_div_f1_sq_three_dissect_mod_three`.
  - Lemma 2.2 (`lem:psi_3diss`): `f2_sq_div_f1_three_dissect_mul`, `f2_sq_div_f1_three_dissect`.
  - Lemma 2.3 (`lem:FD`): `frobenius_f_pow_mod_prime`, `coeff_frobenius_f_pow_modEq`.
- **Section 3 (Modulo-5 Congruences)**:
  - Proof of Theorem 1.2: `thm_TF_mod5`.
  - Corollary 3.1 (`cor:infinite_family_mod5`): `cor_infinite_family_mod5`.
- **Section 4 (Modulo-3 Congruences)**:
  - Equation `3n1_mod3`: `dissect_three_one_a5_mod_three`.
  - Intermediate congruences for $a_5$: `a5_27n_19_mod_three`, `a5_27n_10_eq_3n_1_mod_three`,
    `a5_81n_10_eq_9n_1_mod_three`.
  - Theorem 4.1 (`thm:mod3_divisibilities`): `thm_mod3_divisibilities`
    (from `dissect_27_mod3_divisibility_zero`).
  - Section 4 internal congruence theorem (Theorem 4.2): `thm_mod3_internal_congruences`
    (from `dissect_27_eq_dissect_3_mod_three`, `rShift`, `sShift`).
  - Corollary 4.3 (`cor:new_inf_families_mod3`): `cor_new_inf_families_mod3_a20`,
    `cor_new_inf_families_mod3_a23`, `cor_new_inf_families_mod3`.
  - Corollary 4.4 (`mod3_fullgeneralization`): `cor_mod3_fullgeneralization`.

## Formalization Notes

- **Direct proof of the $t = 0$ case in Section 4**: For Theorem 4.1 and the Section 4 internal
  congruence theorem, the manuscript cites Hirschhorn–Sellers (`[HS2005]`) for $t = 0$
  ($a_2(27n + 18) \equiv 0 \pmod{3}$ and $a_2(27n) \equiv a_2(3n) \pmod{3}$). The
  formalization proves all nine cases $0 \le t \le 8$ uniformly and directly from the $D(q)$ and
  $Y(q)$ dissections.
- **Intermediate display index in $t = 8$ of Theorem 4.2**: In the Section 4 proof of
  $a_{26}(27n + 8) \equiv a_{26}(3n) \pmod{3}$, the manuscript writes $a_{26}(n)$ in place of
  $a_{26}(3n)$ in the intermediate $q$-series display; the formalization
  (`dissect_27_eq_dissect_3_mod_three`) proves the intended $3n$ congruence.
- **Slight generalization in Lemma 2.3 (`lem:FD`)**: `frobenius_f_pow_mod_prime` and
  `coeff_frobenius_f_pow_modEq` are stated for all $b \in \mathbb{N}$ rather than restricting to
  $b \ge 1$.
