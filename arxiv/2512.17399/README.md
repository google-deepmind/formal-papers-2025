# Minimizing Numerical Radius of Weighted Cyclic Matrices under Permutation of the Weights

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Marionnet's paper classifying the permutations in $S_6 / H_6$ that minimize the numerical radius $w(A_\sigma)$ of a $6 \times 6$ weighted cyclic matrix over strictly increasing nonnegative weights $0 \le a_1 < a_2 < a_3 < a_4 < a_5 < a_6$.

## Formalization Notes

Source: Simon Marionnet, *Minimizing numerical radius of weighted cyclic matrices under permutation of the weights*, `arXiv:2512.17399v2` (`main.tex`, DOI `10.1016/j.laa.2026.02.007`).

All main results of the paper (Theorems 3.1 and 3.2, Propositions 2.3–2.6, 2.8, 4.5, 4.7, Remark 2.7, and Lemma 2.1) hold verbatim as stated for all $a \in \mathcal{A}_6$. Two minor repairable discrepancies in intermediate displayed formulas and one proof boundary case were identified during formalization:

### 1. Sign of the $2 a_1 a_2 a_3 a_4 a_5 a_6$ term in $\mathcal{P}_{\sigma,a}(x)$ and $P_{\sigma,a}(x)$ (`main.tex:294, 306`)

- **Source statement**: In Section 2 (`main.tex:291–295` and `main.tex:304–307`), the characteristic polynomial $\mathcal{P}_{\sigma,a}(x) = \det(x I_6 - 2\,\mathrm{Re}(A_\sigma))$ and its reduced cubic $P_{\sigma,a}(x)$ are written with constant term
  $$-a_{\sigma(1)}^2 a_{\sigma(3)}^2 a_{\sigma(5)}^2 - a_{\sigma(2)}^2 a_{\sigma(4)}^2 a_{\sigma(6)}^2 + 2 a_1 a_2 a_3 a_4 a_5 a_6.$$
- **Note**: Because the two 6-cycles in $S_6$ have odd parity ($\mathrm{sgn} = -1$) and $-2\,\mathrm{Re}(A_\sigma)$ contributes six minus signs (an even number), the true constant term of $\det(x I_6 - 2\,\mathrm{Re}(A_\sigma))$ has $-2 a_1 a_2 a_3 a_4 a_5 a_6$ rather than $+2 a_1 a_2 a_3 a_4 a_5 a_6$.
- **Counterexample**: At $a = (1, 2, 3, 4, 5, 6) \in \mathcal{A}_6$, $\sigma = \mathrm{id}$, and $x = 0$, the exact determinant evaluates to $-3969$, whereas the formula with $+2 a_1 a_2 a_3 a_4 a_5 a_6$ evaluates to $-1089$. Formalized in `Papers.arxiv_2512_17399.charpoly_twoReWeightedCyclic_ne_paper_plus_sign` (`Spectral.lean`).
- **Repair & downstream impact**: Replace $+2 a_1 a_2 a_3 a_4 a_5 a_6$ by $-2 a_1 a_2 a_3 a_4 a_5 a_6$ in `charPolyTwoRe` and `reducedPoly` (`Defs.lean`), proved equal to `(twoReWeightedCyclic a σ).charpoly` in `charpoly_twoReWeightedCyclic` (`Spectral.lean`). Because the term is independent of both $x$ and $\sigma$, it cancels identically in all polynomial differences $P_{\sigma,a}(x) - P_{\mu,a}(x)$ and in the derivative $P'_{\sigma,a}(x)$, so no downstream proposition or theorem is affected.

### 2. Index range typo in Lemma 2.2 (`main.tex:330`)

- **Source statement**: Equation (2.1) (`main.tex:330`) writes
  $$2\left(\sum_{1<\leq i<j\leq 6,\; 2\leq j-i\leq 5} a_i^2 a_j^2 + \sum_{k=1}^6 a_k^2 a_{k+1}^2\right) = \left(\sum_{i=1}^6 a_i^2\right)^2 - \sum_{i=1}^6 a_i^4.$$
- **Note**: In addition to the typesetting typo `1<\leq i`, the upper bound $j - i \le 5$ includes the pair $(i, j) = (1, 6)$, which is already counted as $k = 6$ ($a_6^2 a_7^2 = a_6^2 a_1^2$) in the cyclic adjacent sum $\sum_{k=1}^6 a_k^2 a_{k+1}^2$.
- **Counterexample**: At $a = (1, 2, 3, 4, 5, 6) \in \mathcal{A}_6$, the literal left-hand side exceeds the right-hand side by $2 a_1^2 a_6^2 = 72$. Formalized in `Papers.arxiv_2512_17399.lemma_id_remar_literal_upper_five_false` (`FamiliesAndAlgebra.lean`).
- **Repair & downstream impact**: Tighten the upper bound to $2 \le j - i \le 4$ (the 9 non-adjacent pairs on the 6-cycle, matching `main.tex:293`). Formalized in `Papers.arxiv_2512_17399.lemma_id_remar` (`FamiliesAndAlgebra.lean`). All downstream applications (Propositions 2.3, 2.4, and 4.5) use only the 9 non-adjacent pairs and hold unchanged.

### 3. Proof boundary case at $a_1 = 0$ in Theorem 3.1, Step 3 (`main.tex:700–705`)

- **Note (statement unaffected)**: In Step 3 of the proof of Theorem 3.1 (`main.tex:689–705`), comparing $\sigma = (1\,3\,6\,2\,4\,5)$ and $\mu = (1\,3\,6\,2\,5\,4)$, the proof asserts that $(a_1 + a_3)^2 - a_3^2 > 0$ so that $\gamma < g_\sigma^2 = (a_1 + a_3)^2$. For $a \in \mathcal{A}_6$ with $a_1 = 0$ (which is permitted by the definition $0 \le a_1 < a_2 < \dots < a_6$), $(a_1 + a_3)^2 - a_3^2 = 0$ and $\gamma = g_\sigma^2 = a_3^2$ (formalized in `Papers.arxiv_2512_17399.gamma_p36245_p36254_eq_sq_of_zero`, with strict inequality for $a_1 > 0$ in `gamma_p36245_p36254_lt_sq_of_pos`).
- **Repair in proof**: Because $2\,\mathrm{Re}(A_\sigma)$ is irreducible even when $a_1 = 0$ (`isIrreducible_twoReWeightedCyclic`) and its row sums are not all equal, Proposition 2.6 holds strictly: $g_\sigma / 2 < w(A_\sigma) < G_\sigma / 2$ (`prop_loc_rayon_num_strict`). Consequently, Proposition 2.8 holds with the non-strict hypothesis $\gamma \le g_\sigma^2$ (`prop_gershgo_alpha_pos_le`), yielding $w(A_\sigma) < w(A_\mu)$ for every $a \in \mathcal{A}_6$ including $a_1 = 0$ (`numericalRadius_p36245_lt_p36254`). Thus Theorem 3.1 holds verbatim for all $a \in \mathcal{A}_6$.

## Source & Attribution

- **Title**: *Minimizing numerical radius of weighted cyclic matrices under permutation of the weights*
- **Author(s)**: Simon Marionnet
- **Copyright**: Copyright © 2026 Simon Marionnet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17399 (`arXiv:2512.17399v2`); DOI: https://doi.org/10.1016/j.laa.2026.02.007; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every numbered lemma, proposition, theorem, and mathematical remark proved in `main.tex` (Lemma 2.1, Lemma 2.2, Propositions 2.3, 2.4, 2.5, 2.6, Remark 2.7, Proposition 2.8, Theorem 3.1, Theorem 3.2, Proposition 4.5, and Proposition 4.7), together with the introductory dihedral-quotient reduction, Perron–Frobenius numerical-radius identity, and exact characteristic polynomial computation, is formalized in `namespace Papers.arxiv_2512_17399` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Two minor repairable typographical/sign discrepancies in `main.tex` (the sign of the $2 a_1 a_2 a_3 a_4 a_5 a_6$ term in $\mathcal{P}_{\sigma,a}$ and $P_{\sigma,a}$, and the index upper bound $j - i \le 5$ in Lemma 2.2) plus one proof boundary case at $a_1 = 0$ in step 3 of Theorem 3.1 are documented with formalized counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes). All main theorems of the paper hold verbatim as stated for all $a \in \mathcal{A}_6$.
- Section 4 also contains expository and empirical-experiment remarks (Remarks 4.1–4.4, 4.6, 4.8–4.10) reporting random numerical simulations (100,000 and 1,000,000 sampled sequences) and heuristic conjectures for $n > 6$; these numerical observations are non-theorem commentary and are not formalized as theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2512.17399.lean` | Umbrella export of all five submodules. |
| `Papers/arxiv-2512.17399/Defs.lean` | Weight set $\mathcal{A}_n$ (`IsValidWeights`), matrices $A_\sigma$ and $2\,\mathrm{Re}(A_\sigma)$, dihedral subgroup $H_n$ (`dihedralSubgroup`), canonical representatives (`IsCanonicalRep`), minimizing sets $\mathcal{M}_n$ (`minimizingReps`, `minimizingQuot`), polynomials $\mathcal{P}_{\sigma,a}$ and $P_{\sigma,a}$, discriminant $\Delta$, critical point $x_M$, adjacent sums $g_\sigma, G_\sigma$, and the 10-element (`familyMinimizers`) and 5-element (`finalFive`) permutation sets. |
| `Papers/arxiv-2512.17399/Spectral.lean` | Dihedral invariance of $W(A_\sigma)$ and $w(A_\sigma)$, cardinality $|H_6| = 12$ and $|S_6 / H_6| = 60$, Perron–Frobenius identification $2 w(A_\sigma) = \rho(2\,\mathrm{Re}(A_\sigma))$, irreducibility of $2\,\mathrm{Re}(A_\sigma)$, exact characteristic polynomial `charpoly_twoReWeightedCyclic`, counterexample to the paper's $+2\prod a_i$ sign, and simplicity of the largest root $(2 w(A_\sigma))^2$ of $P_{\sigma,a}$. |
| `Papers/arxiv-2512.17399/FamiliesAndAlgebra.lean` | Lemma 2.1 (`lemma_trivial_one`, `lemma_trivial_two`), Lemma 2.2 (`lemma_id_remar`) with counterexample to literal $j - i \le 5$, algebraic minimization within the 10 odd-index families, Remark 2.7 (`not_maxAdjSum_lt_minAdjSum`), Proposition 4.5 (`prop_min_coeff_x2`, `prop_max_nonAdjSqSum`), and Proposition 4.7 (`prop_min_coeff_cst`). |
| `Papers/arxiv-2512.17399/Criteria.lean` | Proposition 2.3 (`prop_same_oddIndexSet_le_iff`, `prop_same_oddIndexSet_lt_iff`), Proposition 2.4 (`prop_min_des_familles`, `mem_familyMinimizers_of_mem_minimizingReps`), Proposition 2.5 (`discriminantDelta_pos`, `critPointMax_lt_four_mul_sq`, `prop_delta_*`), Proposition 2.6 (`prop_loc_rayon_num` and strict refinement `prop_loc_rayon_num_strict`), and Proposition 2.8 (`prop_gershgo_*` and non-strict refinements). |
| `Papers/arxiv-2512.17399/MainTheorems.lean` | Theorem 3.1 (`thm_il_en_reste_5`, `thm_il_en_reste_5_quot`) via the five explicit elimination steps, Theorem 3.2 (`thm_final`, `thm_final_quot`) via the five exact rational witness sequences, and exact cardinality `ncard_minimizingReps_six`, `ncard_minimizingQuot_six`, `card_minimizingReps_six_gt_one`. |

## Result Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2512_17399`.

| Paper Result (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1: Dihedral invariance of $W(A_\sigma)$ & $S_6/H_6$ bijection (`main.tex:247-253`) | `numericalRange_weightedCyclic_mul_mem_dihedral`, `card_dihedralSubgroup_six`, `card_canonicalReps_six`, `coe_mem_minimizingQuot_iff_mem_minimizingReps` | `Spectral.lean` |
| Section 2: $2 w(A_\sigma) = \rho(2\,\mathrm{Re}(A_\sigma))$ & irreducibility (`main.tex:286`) | `two_mul_numericalRadius_weightedCyclic`, `isIrreducible_twoReWeightedCyclic` | `Spectral.lean` |
| Section 2: Characteristic polynomial $\mathcal{P}_{\sigma,a}$ & reduced cubic $P_{\sigma,a}$ (`main.tex:290-307`) | `charpoly_twoReWeightedCyclic`, `reducedPoly_splits_and_simple_top_root` (see `## Formalization Notes` #1) | `Spectral.lean` |
| Lemma 2.1 (`main.tex:311-317`) | `lemma_trivial_one`, `lemma_trivial_two` | `FamiliesAndAlgebra.lean` |
| Lemma 2.2 (`main.tex:327-332`) | `lemma_id_remar`, `nonAdjSqSum_ge_iff_adjSqSum_le` (see `## Formalization Notes` #2) | `FamiliesAndAlgebra.lean` |
| Proposition 2.3 (`main.tex:335-337`) | `prop_same_oddIndexSet_le_iff`, `prop_same_oddIndexSet_lt_iff` | `Criteria.lean` |
| Proposition 2.4 (`main.tex:360-500`) | `prop_min_des_familles`, `prop_min_des_familles_strict`, `mem_familyMinimizers_of_mem_minimizingReps` | `Criteria.lean` |
| Proposition 2.5 (`main.tex:504-550`) | `discriminantDelta_pos`, `critPointMax_lt_four_mul_sq`, `prop_delta_alpha_zero_beta_pos`, `prop_delta_alpha_zero_beta_neg`, `prop_delta_alpha_neg`, `prop_delta_alpha_pos` | `Criteria.lean` |
| Proposition 2.6 (`main.tex:552-577`) | `prop_loc_rayon_num`, `prop_loc_rayon_num_strict` | `Criteria.lean` |
| Remark 2.7 (`main.tex:579-595`) | `minAdjSum_p53426`, `maxAdjSum_p53426`, `minAdjSum_le_maxAdjSum`, `not_maxAdjSum_lt_minAdjSum` | `FamiliesAndAlgebra.lean` |
| Proposition 2.8 (`main.tex:597-620`) | `prop_gershgo_alpha_neg`, `prop_gershgo_alpha_pos`, `prop_gershgo_alpha_neg_le`, `prop_gershgo_alpha_pos_le` | `Criteria.lean` |
| Theorem 3.1 (`main.tex:624-810`) | `numericalRadius_p45236_lt_p46325`, `numericalRadius_p45236_lt_p46235`, `numericalRadius_p36245_lt_p36254`, `numericalRadius_p45236_lt_p35246`, `numericalRadius_p45236_lt_p36245`, `thm_il_en_reste_5`, `thm_il_en_reste_5_quot` | `MainTheorems.lean` |
| Theorem 3.2 (`main.tex:812-888`) & $|\mathcal{M}_6| > 1$ (`main.tex:282`) | `thm_final`, `thm_final_quot`, `ncard_minimizingReps_six`, `ncard_minimizingQuot_six`, `card_minimizingReps_six_gt_one` | `MainTheorems.lean` |
| Proposition 4.5 (`main.tex:908-950`) | `prop_min_coeff_x2`, `prop_max_nonAdjSqSum` | `FamiliesAndAlgebra.lean` |
| Proposition 4.7 (`main.tex:956-968`) | `prop_min_coeff_cst`, `prop_min_coeff_cst_canonical` | `FamiliesAndAlgebra.lean` |
