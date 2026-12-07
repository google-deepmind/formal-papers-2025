# Arithmetic and Asymptotic Properties of Restricted Totient Sums (`arXiv:2509.07004v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Es-said En-naoui, *Arithmetic and Asymptotic Properties of Restricted Totient Sums* (`arXiv:2509.07004v1`).

## Formalization Notes

1. **Numerical evaluation in Subsection 2.4 (`Totient_Sums.tex:150-155`, `arXiv:2509.07004v1`)**:
   - **Note**: For $x = 10$ and $p = 2$, Subsection 2.4 evaluates
     $$\Upsilon(10, 2) = \varphi(1) + \varphi(3) + \varphi(5) + \varphi(7) + \varphi(9) = 16$$
     and
     $$\Delta(10, 2) = \varphi(2) + \varphi(4) + \varphi(6) + \varphi(8) + \varphi(10) = 16.$$
     Since $\varphi(1) = 1$, $\varphi(3) = 2$, $\varphi(5) = 4$, $\varphi(7) = 6$, and $\varphi(9) = 6$, the odd-index sum equals $19$, whereas since $\varphi(2) = 1$, $\varphi(4) = 2$, $\varphi(6) = 2$, $\varphi(8) = 4$, and $\varphi(10) = 4$, the even-index sum equals $13$. Their sum remains $\Psi(10) = 19 + 13 = 32$.
   - **Formalized counterexamples and amended statements** (`Papers/arxiv_2509_07004/Defs.lean`):
     - `Papers.arxiv_2509_07004.coprimeTotientSum_ten_two_ne_sixteen`: `coprimeTotientSum 10 2 ≠ 16`
     - `Papers.arxiv_2509_07004.divisibleTotientSum_ten_two_ne_sixteen`: `divisibleTotientSum 10 2 ≠ 16`
     - `Papers.arxiv_2509_07004.coprimeTotientSum_ten_two`: `coprimeTotientSum 10 2 = 19`
     - `Papers.arxiv_2509_07004.divisibleTotientSum_ten_two`: `divisibleTotientSum 10 2 = 13`
     - `Papers.arxiv_2509_07004.decomposition_ten_two`: `summatoryTotient 10 = coprimeTotientSumReal 10 2 + divisibleTotientSumReal 10 2 ∧ coprimeTotientSumReal 10 2 + divisibleTotientSumReal 10 2 = 32`

## Source & Attribution

- **Title**: *Arithmetic and Asymptotic Properties of Restricted Totient Sums*
- **Author(s)**: Es-said En-naoui
- **Copyright**: Copyright © 2025 Es-said En-naoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07004 (`arXiv:2509.07004v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems from the compiled manuscript (`Totient_Sums.tex`, `arXiv:2509.07004v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a self-contained proof of the recursive summatory expansion $\Delta(n, p) = (p - 1) \sum_{\alpha=1}^{\lfloor \ln n / \ln p \rfloor} \Psi(\lfloor n / p^\alpha \rfloor)$ cited from earlier work in the preprint.

## Module Structure & Source Mapping

| Module | Paper Section | Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2509_07004.Defs` | Section 2.1–2.4 | Card and Euler-product formulas for $\varphi(n)$; summatory totient $\Psi(x)$ (`summatoryTotient`) and Dirichlet's asymptotic $\Psi(x) = \frac{3}{\pi^2} x^2 + O(x \log x)$ (`exists_abs_summatoryTotient_sub_le`, `summatoryTotient_isBigO`); restricted totient sums $\Upsilon(x, p)$ and $\Delta(x, p)$ (`coprimeTotientSum`, `divisibleTotientSum`, `coprimeTotientSumReal`, `divisibleTotientSumReal`); prime-divisibility decomposition $\Psi(x) = \Upsilon(x, p) + \Delta(x, p)$ (`totientPartialSum_eq_add`, `summatoryTotient_eq_add`); exact evaluations at $x = 10, p = 2$ (correcting the arithmetic values in Subsection 2.4). |
| `Papers.arxiv_2509_07004.Identities` | Sections 2.4, 3, 4 | Representation $\Delta(N, p) = \sum_{m=1}^{\lfloor N/p \rfloor} \varphi(pm)$ (`divisibleTotientSum_eq_sum_Icc`); recursive expansion $\Delta(n, p) = (p - 1) \sum_{\alpha=1}^{\lfloor \ln n / \ln p \rfloor} \Psi(\lfloor n / p^\alpha \rfloor)$ (`divisibleTotientSum_eq_mul_sum_log`); finite-difference recurrence $\Delta(n+1, p) - \Delta(n, p)$ (`divisibleTotientSum_succ_sub`, `cast_divisibleTotientSum_succ_sub`); divisibility $\Delta(n, p) \equiv 0 \pmod{p - 1}$ (`sub_one_dvd_divisibleTotientSum`, `divisibleTotientSum_modEq_zero`); prime-sum identity $\sum_p \Delta(n, p) = \sum_{k=1}^n \varphi(k)\,\omega(k)$ (`sum_primes_divisibleTotientSum`, `tsum_primes_divisibleTotientSum`); gcd-weighted sum $\sum_{k=1}^n \gcd(k, p)\,\varphi(k) = \Psi(n) + (p - 1)\,\Delta(n, p)$ (`sum_gcd_mul_totient`); finite ordinary generating function identities at $x \ne 1$ and $x = 1$ (`sum_divisibleTotientSum_mul_pow`, `sum_divisibleTotientSum_eq`). |
| `Papers.arxiv_2509_07004.Asymptotics` | Section 5 | Main asymptotic $\Delta(x, p) = \frac{3}{\pi^2(p+1)} x^2 + O(x \log x)$ with an implied constant independent of $p$ and $x \ge 2$ (`exists_abs_divisibleTotientSum_sub_le`, `exists_abs_divisibleTotientSumReal_sub_le`, `divisibleTotientSum_isBigO`, `divisibleTotientSumReal_isBigO`); cumulative sum asymptotic $\sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2(p+1)} n^3 + O(n^2 \log n)$ (`exists_abs_sum_divisibleTotientSum_sub_le`, `sum_divisibleTotientSum_isBigO`); average-order asymptotic $\frac{1}{n}\sum_{k=1}^n \Delta(k, p) = \frac{1}{\pi^2(p+1)} n^2 + O(n \log n)$ (`exists_abs_avg_divisibleTotientSum_sub_le`, `avg_divisibleTotientSum_isBigO`). |
| `Papers.arxiv_2509_07004` | All | Root export module re-exporting `Defs`, `Identities`, and `Asymptotics`. |
