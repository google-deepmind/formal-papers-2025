# A Note on the Binomial Distribution Motivated by Chvátal's Theorem and Tomaszewski's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Zheng-Yan Guo, Ze-Chun Hu, and Run-Yu Wang, *A note on the binomial distribution motivated by Chvátal's theorem and Tomaszewski's theorem* (`arXiv:2503.15899v1`, submitted 2025-03-20), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in `main.tex` (`arXiv:2503.15899v1`, submitted 2025-03-20) during Lean 4 formalization, together with compiling Lean 4 counterexamples and amended bounds.

1. **Numerical evaluation of $f_{40}(1)$ in Subsection 2.2 (`main.tex`, line 188)**:
   - **Compiled source claim**: In Subsection 2.2 (p. 4, line 188), after recalling $f_n(1) = \left(\frac{n-1}{n}\right)^{n-1}$, the preprint states $f_{40}(1) \approx 0.36323244 < 0.38239958$.
   - **Note**: Evaluating $f_{40}(1) = \left(\frac{39}{40}\right)^{39}$ yields $f_{40}(1) \approx 0.37254609 > 0.37$, whereas $0.3632324398\ldots$ is $\left(\frac{39}{40}\right)^{40}$. The required downstream inequality $f_{40}(1) < 0.38239958$ remains valid.
   - **Counterexample and formalization**: `Papers.arxiv_2503_15899.zero_point_three_seven_lt_stdDevProb_forty_one` (`Papers/arxiv_2503_15899/LargeK.lean`) proves `0.37 < stdDevProb 40 1 _`, and `Papers.arxiv_2503_15899.stdDevProb_forty_one_lt` proves the corrected bound `stdDevProb 40 1 _ < 0.373`.

2. **Summation upper limit in Case 5 (`main.tex`, eq. `(2.15)` at line 318 and display at line 335)**:
   - **Compiled source claim**: In Subsection 2.3, Case 5 ($k = 9$, p. 6), eq. `(2.15)` (line 318) and the displayed evaluation at line 335 restrict the index range to $i = 7, 8, 9$ and state
     $$\sum_{i=7}^{9} \frac{9^i}{i!}\left(1 - \frac{8}{n-1}\right)^{n-2} \ge \sum_{i=7}^{9} \frac{9^i}{i!}\left(1 - \frac{8}{99}\right)^{98} \approx 1.25277 > 1 \quad (n \ge 100).$$
   - **Note**: For the 3-term sum $i \in \{7, 8, 9\}$ at $n = 100$, $\sum_{i=7}^{9} \frac{9^i}{i!} \left(\frac{91}{99}\right)^{98} \approx 0.799756 < 1$ (indeed the 3-term product remains strictly below $1$ for all $100 \le n \le 711$). The value $\approx 1.252765 > 1$ is instead the full 5-term sum $\sum_{i=7}^{11} \frac{9^i}{i!} \left(\frac{91}{99}\right)^{98}$ over all five indices $i \in \{7, 8, 9, 10, 11\}$ covered by eq. `(2.16)`.
   - **Counterexample and formalization**: `Papers.arxiv_2503_15899.case5_truncated_sum_lt_one_at_100` (`Papers/arxiv_2503_15899/SmallK.lean`) proves $\sum_{i=7}^{9} \frac{9^i}{i!} (1 - 8/99)^{98} < 1$, and `Papers.arxiv_2503_15899.stdDevProb_one_le_nine_of_hundred_le` establishes $\sum_{i=7}^{11} \frac{9^i}{i!} (1 - 8/99)^{98} \ge 1$ and $f_n(1) \le f_n(9)$ for all $n \ge 100$.

## Source & Attribution

- **Title**: *A note on the binomial distribution motivated by Chvátal's theorem and Tomaszewski's theorem*
- **Author(s)**: Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang
- **Copyright**: Copyright © 2025 Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15899 (`arXiv:2503.15899v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For any integer $n \ge 1$ and $k \in \{0, 1, \dots, n\}$, let $X_{n,k} \sim \mathrm{Bin}(n, k/n)$ have mean $k$ and variance $\mathrm{Var}(X_{n,k}) = k(n - k)/n$, and define the one-standard-deviation concentration probability
$$f_n(k) := \mathbb{P}\!\left(|X_{n,k} - k| \le \sqrt{\mathrm{Var}(X_{n,k})}\right).$$
This formalization proves every definition, proposition, case decomposition, and theorem of `arXiv:2503.15899v1` under standard Lean axioms:

- **Proposition 2.1 (`stdDevProb_symm`)**: Reflection symmetry $f_n(n - k) = f_n(k)$ for all $n \ge 1$ and $0 \le k \le n$, together with the boundary identities $f_n(0) = f_n(n) = 1$ and $f_n(1) = f_n(n - 1) = ((n - 1)/n)^{n - 1}$.
- **Subsection 2.2 (`stdDevProb_one_le_of_forty_le_of_ten_le`)**: For $n \ge 40$ and $10 \le k \le n / 2$, formalizes both the paper's Berry–Esseen concentration chain (via i.i.d. Bernoulli moments, Lyapunov ratio bounds, and an explicit Berry–Esseen rate as well as the conditional bound under Shevtsova's constant $C_0 \le 0.4748$) and an unconditional lower bound $0.38 < f_n(k)$ via Stirling's sequence and central binomial term estimates, combined with antitonicity $f_n(1) \le f_{40}(1) < 0.373$.
- **Subsection 2.3 (`stdDevProb_one_le_of_forty_le_of_lt_ten`)**: For $n \ge 40$ and $k < 10$, proves $f_n(1) \le f_n(k)$ across all five cases ($k = 2$, $k = 3$, $k = 4$, $k \in \{5, 6, 7, 8\}$, and $k = 9$ for both $40 \le n \le 99$ and $n \ge 100$).
- **Subsection 2.4 (`stdDevProb_one_le_of_lt_forty`)**: For $1 \le n < 40$ and $0 \le k \le n$, proves $f_n(1) \le f_n(k)$ by exact rational/integer verification for $1 \le n \le 39$ and symmetry.
- **Theorem 1.1 (`min_stdDevProb_eq_stdDevProb_one`, `min_stdDevProb_eq_stdDevProb_sub_one`, `min_stdDevProb_eq_closed_form`, `min_stdDevProb_eq_piecewise`)**: For every $n \ge 1$,
  $$\min_{k = 0, 1, \dots, n} f_n(k) = f_n(1) = f_n(n - 1) = \begin{cases} 1, & \text{if } n = 1, \\ \left(\frac{n - 1}{n}\right)^{n - 1}, & \text{if } n \ge 1. \end{cases}$$

See `## Formalization Notes` for two minor numerical/index discrepancies in the source preprint along with compiling Lean 4 counterexamples and amended bounds.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_15899.lean` | Public root export importing all formalization modules |
| `Papers/arxiv_2503_15899/Defs.lean` | `binomialParam`, `binomialRVMeasure`, mean/variance identities, `stdDevProb`, `natScaledProb`, boundary values, and Proposition 2.1 (`stdDevProb_symm`) |
| `Papers/arxiv_2503_15899/LargeK.lean` | Subsection 2.2 (`n ≥ 40`, `k ≥ 10`): i.i.d. Bernoulli moments, Lyapunov ratio, Berry–Esseen concentration, antitonicity of `f_n(1)`, and Stirling lower bound |
| `Papers/arxiv_2503_15899/SmallK.lean` | Subsection 2.3 (`n ≥ 40`, `k < 10`): exact formulas and monotonicity bounds for Cases 1–5 (`k = 2, 3, 4`, `k ∈ {5, 6, 7, 8}`, and `k = 9`) |
| `Papers/arxiv_2503_15899/SmallN.lean` | Subsection 2.4 (`1 ≤ n < 40`): exact integer-numerator verification across `1 ≤ n ≤ 39` |
| `Papers/arxiv_2503_15899/Main.lean` | Theorem 1.1 (`stdDevProb_one_le`, `stdDevProb_sub_one_le`, and `Finset.inf'` minimum identities) |
