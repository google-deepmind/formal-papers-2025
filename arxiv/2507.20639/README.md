# The Coverage Depth Problem in DNA Storage Over Small Alphabets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, and examples from:

> Matteo Bertuzzo, Alberto Ravagnani, and Eitan Yaakobi, *"The Coverage Depth Problem in DNA Storage Over Small Alphabets"*, `arXiv:2507.20639v1` (2025).

## Formalization Notes

### 1. Free Variable $r$ on the Right-Hand Side of the Ratio Limit in Section VI, Proposition 6

- **Source location**: `final_version_isit.tex`, lines 669–678 (Section VI, Proposition 6, second displayed formula, `arXiv:2507.20639v1`).
- **Paper statement**: For the binary Hamming code $\mathcal{C} \subseteq \mathbb{F}_2^n$ of redundancy $r$ and length $n = 2^r - 1$, the second part of Proposition 6 writes
  $$\lim_{r \to \infty} \frac{\mathbb{E}[\mathcal{C}]}{\widehat{\mathbb{E}}[n, n - r]_2} \le H_{2^r - 1} - H_r.$$
- **Mathematical observation**: The parameter $r$ is bound by $\lim_{r \to \infty}$ on the left-hand side while appearing as a free parameter on the right-hand side $H_{2^r - 1} - H_r$. By Theorem 4, every term subtracted from $n H_n$ in $\mathbb{E}[\mathcal{C}]$ is strictly positive and the $\ell = 1$ summand equals $\frac{1}{\binom{n-1}{n-1}} \frac{2^r - 1}{1!} = n = 2^r - 1$, so
  $$0 \le \mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_2 \le (H_r - 1)(2^r - 1).$$
  Since $\widehat{\mathbb{E}}[n, n - r]_2 = (2^r - 1)(H_{2^r - 1} - H_r)$ and $(H_r - 1) / (H_{2^r - 1} - H_r) \to 0$ as $r \to \infty$, the exact limit of the ratio on the left-hand side is
  $$\lim_{r \to \infty} \frac{\mathbb{E}[\mathcal{C}]}{\widehat{\mathbb{E}}[n, n - r]_2} = 1.$$
  When $r = 3$, the binary Hamming code $\mathcal{C} \subseteq \mathbb{F}_2^7$ has length $n = 2^3 - 1 = 7$ and dimension $k = n - r = 4$, which satisfies the paper's standing assumption $2 \le k \le n$ (`final_version_isit.tex`, line 97). At $r = 3$, however,
  $$H_{2^3 - 1} - H_3 = H_7 - H_3 = \frac{363}{140} - \frac{11}{6} = \frac{319}{420} < 1 \le \frac{\mathbb{E}[\mathcal{C}]}{\widehat{\mathbb{E}}[7, 4]_2},$$
  so the expression $H_{2^r - 1} - H_r$ is strictly smaller than both the limit $1$ and the finite-$r$ ratio at $r = 3$. For every $r \ge 4$, by contrast, $1 \le H_{2^r - 1} - H_r$ holds.
- **Lean formalization (`Papers/arxiv_2507_20639/HammingAsymptotics.lean`, `Papers/arxiv_2507_20639/CodeAsymptotics.lean`)**:
  - `Papers.arxiv_2507_20639.expectedReadsCode_binaryHammingCode_three_erratum` and `Papers.arxiv_2507_20639.harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one`: prove on the genuine $[7, 4]_2$ binary Hamming code `TauCeti.binaryHammingCode 3` ($r = 3$, $n = 7$, $k = 4 \ge 2$) that $H_{2^3 - 1} - H_3 = 319 / 420 < 1 < \mathbb{E}[\mathcal{H}_3] / \widehat{\mathbb{E}}[7, 4]_2$.
  - `Papers.arxiv_2507_20639.tendsto_expectedReadsCode_binaryHammingCode_div_mdsLowerBound` and `Papers.arxiv_2507_20639.tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound`: prove the exact asymptotic ratio limit $\lim_{r \to \infty} \mathbb{E}[\mathcal{H}_r] / \widehat{\mathbb{E}}[2^r - 1, 2^r - 1 - r]_2 = 1$.
  - `Papers.arxiv_2507_20639.one_le_harmonic_two_pow_sub_one_sub_harmonic` and `Papers.arxiv_2507_20639.tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound_and_one_le`: prove that $1 \le H_{2^r - 1} - H_r$ holds for all $r \ge 4$, so the limit of the ratio as the redundancy tends to infinity is bounded above by $H_{2^r - 1} - H_r$ for every $r \ge 4$.

## Source & Attribution

- **Title**: *The Coverage Depth Problem in DNA Storage Over Small Alphabets*
- **Authors**: Matteo Bertuzzo (Department of Mathematics and Computer Science, Eindhoven University of Technology), Alberto Ravagnani (Department of Mathematics and Computer Science, Eindhoven University of Technology), and Eitan Yaakobi (Faculty of Computer Science, Technion—Israel Institute of Technology)
- **Copyright**: Copyright © 2025 Matteo Bertuzzo, Alberto Ravagnani, and Eitan Yaakobi, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2507.20639 (`arXiv:2507.20639v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` on an "as-is" and "as-available" basis without warranties or representations of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_20639.lean` and `Papers/arxiv_2507_20639/*.lean`) and companion documentation (`Papers/arxiv_2507_20639/README.md`) are an AI-generated formalization adapted from `arXiv:2507.20639v1` by translating its mathematical definitions, theorem statements, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results from `arXiv:2507.20639v1` are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms:

1. **Problem Statement & Duality (Sections II and IV, `Papers/arxiv_2507_20639/CoverageDepth.lean`)**:
   - **Problem A (The Coverage Depth Problem)**: Expected number of uniformly random column draws with replacement needed to span $\mathbb{F}_q^k$ (`expectedReadsMatrix`) or recover an information set of a linear code (`expectedReadsCode`).
   - **Proposition 1 (Row-Space Invariance)**: Row-space invariance $\mathbb{E}[G] = \mathbb{E}[G'] = \mathbb{E}[\mathcal{C}]$ (`expectedReadsMatrix_eq_of_generatedBy_eq`, `expectedReadsMatrix_eq_expectedReadsCode`).
   - **Problem B (The Optimal Coverage Depth Problem)**: Minimum expected coverage depth $\mathbb{E}_{\mathrm{opt}}[n, k]_q$ (`optimalExpectedReads`) and attainment existence over finite fields (`exists_code_optimalExpectedReads`).
   - **Theorem 1, Remark 1, and Example 2**: The coupon-collector lower bound $\mathbb{E}[\mathcal{C}] \ge \sum_{i=0}^{k-1} \frac{n}{n-i} = n(H_n - H_{n-k})$ (`le_expectedReadsCode_of_harmonic`, `sum_div_le_expectedReadsCode`), equality characterization $\mathbb{E}[\mathcal{C}] = n(H_n - H_{n-k}) \iff \mathcal{C}$ is MDS (`expectedReadsCode_eq_harmonic_iff_isMDS`), and $\mathbb{E}_{\mathrm{opt}}[n, k]_q = n(H_n - H_{n-k})$ whenever an $[n, k]_q$ MDS code exists (`optimalExpectedReads_eq_of_exists_isMDS`).
   - **Definitions 1–2, Proposition 2, Remark 2, Notation 1, and Lemma 1**: Information sets of arbitrary cardinality (`IsCodeInformationSet`, `IsSpanningColSet`), counts $\alpha(\mathcal{C}, s)$ (`alphaCode`) and $\beta_\ell(\mathcal{C}, s)$ (`betaCode`), the combinatorial expectation formula $\mathbb{E}[\mathcal{C}] = n H_n - \sum_{s=k}^{n-1} \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}$ (`expectedReadsCode_eq_sub_sum_alphaCode`), rank-nullity and support-constrained subcode duality (`finrank_puncture_add_finrank_supportedSubcode_compl`, `finrank_supportedSubcode_add_card`, `natCard_supportedSubcode_mul_pow`), and $\beta_\ell(\mathcal{C}, s) = \beta_{\ell + s - k}(\mathcal{C}^\perp, n - s)$ (`betaCode_eq_betaCode_euclideanDual`, `alphaCode_eq_betaCode_euclideanDual`).
2. **Closed-Form Expectations for Simplex and Hamming Codes (Sections III and V, `Papers/arxiv_2507_20639/SimplexHamming.lean`)**:
   - **Theorem 3**: For the $q$-ary simplex code $\mathcal{C} \subseteq \mathbb{F}_q^n$ of dimension $k$ and projective length $n = (q^k - 1)/(q - 1)$, $\mathbb{E}[\mathcal{C}] = k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}$ (`expectedReadsCode_simplexCode`, `expectedReadsCode_simplexCodeWith`).
   - **Section III, Example 1**: Monotonicity of $\mathbb{E}[G]$ under replacing a zero column with a non-zero column (`expectedReadsMatrix_le_of_col_eq_zero`), evaluation $\mathbb{E}[\mathcal{C}] = 47/12$ on the $[7, 3]_2$ binary simplex code (`expectedReadsCode_simplexCode_fin_three_zmod_two`), lower bound $\mathbb{E}[\mathcal{C}] \ge 17/4$ on non-simplex $[7, 3]_2$ codes, and $\mathbb{E}_{\mathrm{opt}}[7, 3]_2 = 47/12$ (`optimalExpectedReads_seven_three_zmod_two`).
   - **Theorem 4**: For the $q$-ary Hamming code $\mathcal{C} \subseteq \mathbb{F}_q^n$ of redundancy $r$ and length $n = (q^r - 1)/(q - 1)$, $\mathbb{E}[\mathcal{C}] = n H_n - \sum_{\ell=1}^r \frac{1}{\binom{n-1}{n-\ell}} \frac{\prod_{i=0}^{\ell-1} (q^r - q^i)/(q - 1)}{\ell!}$ (`expectedReadsCode_projectiveHammingCode`, `expectedReadsCode_binaryHammingCode`).
3. **Asymptotic Estimates for MDS and Simplex Codes (Section II Theorem 2 and Section VI Propositions 3 and 5, `Papers/arxiv_2507_20639/Asymptotics.lean` and `Papers/arxiv_2507_20639/CodeAsymptotics.lean`)**:
   - **Theorem 2**: Constant-rate limit $\lim_{n \to \infty} \mathbb{E}[\mathcal{C}_n] / \lfloor n R \rfloor = \frac{1}{R} \log\left(\frac{1}{1 - R}\right)$ for $0 < R < 1$ (`tendsto_mdsLowerBound_div_floor_rate`, `tendsto_expectedReadsCode_div_floor_rate_of_isMDS`) and vanishing-rate limit $\lim_{i \to \infty} \mathbb{E}[\mathcal{C}_i] / k_i = 1$ when $k_i / n_i \to 0$ (`tendsto_mdsLowerBound_div_of_tendsto_zero`, `tendsto_expectedReadsCode_div_of_isMDS_of_tendsto_zero`).
   - **Proposition 3**: Fixed-dimension ($k \ge 3$) large-alphabet ($q \to \infty$) expansion $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, k]_q = \frac{1}{q - 1} + O(1 / q^2)$ (`isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound`, `isBigO_expectedReadsCode_simplexCode_sub_mdsLowerBound`), exact ratio decomposition, and limits $\lim_{q \to \infty} (\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, k]_q) = 0$ and $\lim_{q \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[n, k]_q = 1$.
   - **Proposition 5**: Fixed-alphabet ($q \ge 2$) large-dimension ($k \to \infty$) limits $\lim_{k \to \infty} (\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, k]_q) = \sum_{i=1}^\infty \frac{1}{q^i - 1}$ and $\lim_{k \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[n, k]_q = 1$.
4. **Asymptotic Estimates for Hamming Codes (Section VI Propositions 4 and 6, `Papers/arxiv_2507_20639/HammingAsymptotics.lean` and `Papers/arxiv_2507_20639/CodeAsymptotics.lean`)**:
   - **Proposition 4**: Fixed-redundancy ($r \ge 2$) large-alphabet ($q \to \infty$) asymptotic bound $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_q \le \left(H_r - \frac{r - 1}{r}\right) q^{r - 2} + O(q^{r - 3})$ (`exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le`, `exists_isBigO_expectedReadsCode_projectiveHammingCode_sub_mdsLowerBound_le`) and ratio limit $\lim_{q \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[n, n - r]_q = 1$.
   - **Proposition 6**: Binary Hamming code ($q = 2$, $r \to \infty$) difference bounds $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_2 \le (H_r - 1)(2^r - 1)$ and $\mathbb{E}[\mathcal{C}] - \widehat{\mathbb{E}}[n, n - r]_2 \le (H_{2^r - 1} - H_r - 1) 2^r + O(2^{r - 1})$ (`exists_isBigO_hammingExpectedReadsFormula_two_sub_mdsLowerBound_le`, `exists_isBigO_expectedReadsCode_binaryHammingCode_sub_mdsLowerBound_le`), exact ratio limit $\lim_{r \to \infty} \mathbb{E}[\mathcal{C}] / \widehat{\mathbb{E}}[n, n - r]_2 = 1$, and comparison with $H_{2^r - 1} - H_r$ (see `## Formalization Notes`).

## Module Structure

| Module | Sections Covered |
|:--- |:--- |
| `Papers/arxiv_2507_20639/CoverageDepth.lean` | Sections II & IV: Problems A & B, Proposition 1, Theorem 1, Remark 1, Definitions 1–2, Proposition 2, Remark 2, Example 2, Notation 1, Lemma 1 |
| `Papers/arxiv_2507_20639/SimplexHamming.lean` | Sections III & V: Theorem 3 (simplex code formula), Example 1 ($[7, 3]_2$ optimality), and Theorem 4 (Hamming code formula) |
| `Papers/arxiv_2507_20639/Asymptotics.lean` | Section II Theorem 2 (MDS asymptotics) and Section VI Notation 2 & Propositions 3 and 5 (simplex code formula asymptotics as $q \to \infty$ and $k \to \infty$) |
| `Papers/arxiv_2507_20639/HammingAsymptotics.lean` | Section VI Propositions 4 and 6 (Hamming code formula asymptotics as $q \to \infty$ and binary Hamming asymptotics as $r \to \infty$) |
| `Papers/arxiv_2507_20639/CodeAsymptotics.lean` | Code-level theorems for Section II Theorem 2 and Section VI Propositions 3–6 (MDS, simplex, projective Hamming, and binary Hamming codes) |
| `Papers/arxiv_2507_20639.lean` | Top-level paper umbrella re-exporting all modules |
