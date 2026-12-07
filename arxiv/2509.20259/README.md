# Counting $2 \times 2$ integer matrices with a given determinant (`arXiv:2509.20259`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jonathan Chapman and Akshat Mudgal, *Counting $2 \times 2$ integer matrices with a given determinant* (`arXiv:2509.20259v3`).

## Source & Attribution

- **Title**: *Counting $2 \times 2$ integer matrices with a given determinant*
- **Author(s)**: Jonathan Chapman, Akshat Mudgal
- **Copyright**: Copyright © 2026 Jonathan Chapman, Akshat Mudgal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20259 (`arXiv:2509.20259v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, auxiliary lemmas, preliminary congruence reductions, main asymptotic results, and error-term lower bounds in Sections 1–4 of `Paper_1.tex` (`arXiv:2509.20259v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

For positive integers $h, N \in \mathbb{N}$ with $1 \le h \le 2N^2$, let
$$T(h, N) = \bigl|\{(a, b, c, d) \in [-N, N]^4 \cap \mathbb{Z}^4 : ad - bc = h\}\bigr| = \frac{16}{\zeta(2)} N^2 \Bigl(\sum_{d \mid h} \frac{1}{d}\Bigr) + E_{\ell^\infty}(h, N).$$
The formalization establishes:
1. The exact restricted-divisor correlation identity $T(h, N) = \sum_{n \in \mathbb{Z}} d'(n) d'(n + h)$ (`Basic.lean`).
2. The four elementary number-theoretic lemmas of Section 2 (`Auxiliary.lean`) together with Abel-summation asymptotics for weighted Euler totient partial sums (`TotientAsymptotics.lean`).
3. The preliminary reduction of $T(h, N)$ to coprime line-solution counts $r_{u,v}(h/d)$ (`MatrixReduction.lean`) and their modular approximations $\tilde{r}_{u,v}(h/d)$, establishing $|T(h, N) - \tilde{T}(h, N)| \ll_\varepsilon N^\varepsilon(h + N)$ (`Preliminary.lean`).
4. The asymptotic evaluation of $\tilde{T}(h, N)$, Main Theorem 1.1 showing $E_{\ell^\infty}(h, N) \ll_\varepsilon N^\varepsilon(h + N)$ for $1 \le h \le 2N^2$, and the square-root cancellation bound $E_{\ell^\infty}(h, N) \ll_\varepsilon N^{1 + \varepsilon}$ for $1 \le h \le N$ (`MainTheorem.lean`).
5. Theorem 1.2 showing $E_{\ell^\infty}(h, N) \le -ch$ and hence $|E_{\ell^\infty}(h, N)| \gg h$ whenever $N^{1 + \delta} \le h \le 2N^2$ for fixed $\delta \in (0, 1]$ and sufficiently large $N$ (`LowerBound.lean`).
6. The singular-matrix asymptotic $T(0, N) = \frac{16}{\zeta(2)} N^2 \log N + O(N^2)$ (`ZeroDeterminant.lean`).

*(Convention note: in `Paper_1.tex`, $\mathbb{N}$ denotes positive integers $\mathbb{Z}_{\ge 1}$; in Lean `ℕ` starts at `0`, so positivity $1 \le h$ is written explicitly where the source writes $h \in \mathbb{N}$.)*

## Module & Section Correspondence

All declarations live in `namespace Papers.arxiv_2509_20259` and are re-exported by `Papers/arxiv_2509_20259.lean`.

| Paper reference (`Paper_1.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1: $\mathcal{D}_h$, $T(h, N)$, $d'(n)$, Equation (1.5) | `Papers/arxiv_2509_20259/Basic.lean` | `detMatrixSet`, `detMatrixEquivQuadruple`, `boxMatrices`, `detMatrixBox`, `matrixDetCount`, `restrictedDivisorCount`, `matrixDetCount_eq_sum_restrictedDivisorCount`, `matrixDetCount_eq_tsum_restrictedDivisorCount`, `detCountMainTerm`, `detCountError`, `matrixDetCount_eq_main_add_error` |
| Section 2: Lemmas 2.1–2.4 | `Papers/arxiv_2509_20259/Auxiliary.lean` | `sum_coprime_range_modEq_eq_totient_div`, `sum_coprime_Ico_modEq_eq_totient_div`, `not_forall_sum_coprime_Ico_modEq_eq_totient_div`, `card_units_mul_modEq_le_gcd`, `card_units_mul_modEq_nat_le_gcd`, `card_units_mul_eq_zmod_le_gcd`, `natCard_units_mul_modEq_le_gcd`, `natCard_units_mul_eq_zmod_le_gcd`, `exists_sum_Icc_gcd_le_rpow`, `squarefreeDivisorCount`, `squarefreeDivisorCount_eq_sum_abs_moebius`, `squarefreeDivisorCount_eq_card_filter_squarefree`, `abs_sum_coprime_Ico_sub_le`, `abs_card_coprime_Icc_symm_sub_le` |
| Section 2 & Section 4: Weighted Euler totient partial sums | `Papers/arxiv_2509_20259/TotientAsymptotics.lean` | `exists_abs_sum_totient_div_sub_le`, `exists_abs_sum_totient_div_sq_sub_le` |
| Section 3: $r_{u,v}(n)$ and Equation (3.1) | `Papers/arxiv_2509_20259/MatrixReduction.lean` | `restrictedLineCount`, `restrictedLineCount_swap`, `exists_abs_matrixDetCount_sub_reduced_le` |
| Section 3: $\tilde{r}_{u,v}(n)$, Equation (3.2), Lemma 3.1 | `Papers/arxiv_2509_20259/Preliminary.lean` | `approxLineCount`, `restrictedLineCount_eq_approxLineCount_of_lt`, `restrictedLineCount_eq_zero_of_gt`, `abs_approxLineCount_sub_le`, `abs_card_Ioc_approxLine_sub_le`, `approxLineCount_sub_restrictedLineCount_le`, `approxLineCount_sub_restrictedLineCount_eq_of_mem_Icc`, `approxDetCount`, `exists_abs_matrixDetCount_sub_approxDetCount_le` |
| Section 4: Congruence-sum uniformisation | `Papers/arxiv_2509_20259/CongruenceReduction.lean` | `sum_coprime_approxLineCount_eq` |
| Section 4 & Section 1: Lemma 4.1, Theorem 1.1, Equation (1.8) | `Papers/arxiv_2509_20259/MainTheorem.lean` | `exists_abs_approxDetCount_sub_mainTerm_le`, `exists_abs_matrixDetCount_sub_mainTerm_le`, `exists_abs_detCountError_le`, `exists_abs_detCountError_le_of_le` |
| Section 1 & Section 4: Theorem 1.2 | `Papers/arxiv_2509_20259/LowerBound.lean` | `exists_detCountError_le_neg`, `exists_le_abs_detCountError` |
| Section 1: Singular-matrix count Equation (1.9) ($h = 0$) | `Papers/arxiv_2509_20259/ZeroDeterminant.lean` | `exists_abs_matrixDetCount_zero_sub_le`, `exists_abs_matrixDetCount_zero_sub_pi_sq_le` |

## Formalization Notes

- **Lemma 2.1 (Section 2, `Paper_1.tex:279–282`, `arXiv:2509.20259v3`)**: The statement allows $1 \le q \le u$ while indexing the sum over $1 \le v < u$. At the boundary case $u = q = r = 1$, the strict range $1 \le v < 1$ is empty (giving $0$), whereas $\varphi(1)/\varphi(1) = 1$ (formalized under standard Lean axioms in `Papers.arxiv_2509_20259.sum_coprime_Ico_modEq_one_ne` and `Papers.arxiv_2509_20259.not_forall_sum_coprime_Ico_modEq_eq_totient_div`). The source proof's group-homomorphism argument on $(\mathbb{Z}/u\mathbb{Z})^\times$ holds verbatim for all $1 \le q \le u$ when indexing over $0 \le v < u$ (`Papers.arxiv_2509_20259.sum_coprime_range_modEq_eq_totient_div`), and the $1 \le v < u$ formulation holds under the sharp condition $u \ge 2$ (`Papers.arxiv_2509_20259.sum_coprime_Ico_modEq_eq_totient_div`, `Papers.arxiv_2509_20259.cast_sum_coprime_Ico_modEq_eq_totient_div`), which covers every downstream application in Sections 2 and 4 (where $u > 1$). No main results are affected.
