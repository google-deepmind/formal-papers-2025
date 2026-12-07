# Formalization of `arXiv:2501.15707`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Proof of Existence of Integers Excluding Two Residue Values in a Specific Range*
- **Author**: Liang Zhao (Department of Bioengineering and Therapeutic Sciences, School of Pharmacy and Medicine, University of California San Francisco)
- **Source**: `arXiv:2501.15707` (dated January 25, 2025; staged source snapshot in `main.tex`; CC BY 4.0)
- **Umbrella module**: `Papers.arxiv_2501_15707` (`Papers/arxiv-2501.15707.lean`)

## Formalization Notes

- **Remark 3 leading constant and strict cutoff**: Remark 3 (`main.tex` lines 485–486) writes $\Delta_k^{(c)} \approx h p_k / (\ln p_k)^c$ for real $c > 0$, suppressing the positive leading constant. `Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le` makes the exact leading coefficient explicit as $c_{\mathrm{gen}}(c)^c / 2^{c - 1} \cdot h$ (where $c_{\mathrm{gen}}(c)$ is `EulerProduct.mertensGenConst c`), using the strict cutoff $c < p$ (which also excludes $p = c$ when $c$ is prime) under the range condition $c < p_k^2$.
- **Prime enumeration indexing**: Lean's canonical prime enumeration `Nat.nth Nat.Prime` is $0$-indexed (`Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, ...), whereas informal exposition often uses $1$-indexed $p_1 = 2$. Shifting the index by $1$ leaves all prime-gap conditions $p_{k+1} - p_k = h$ and asymptotic statements invariant.
- **Concrete prime-gap witnesses**: `Papers.arxiv_2501_15707.nth_prime_gap_two_witness`, `Papers.arxiv_2501_15707.nth_prime_gap_four_witness`, `Papers.arxiv_2501_15707.nth_prime_gap_six_witness`, and `Papers.arxiv_2501_15707.exists_deltaTwoResidue_witness` verify that the hypotheses of the unconditional Section 2 bounds are jointly inhabited on concrete prime gaps.

The notes below record four mathematical discrepancies found during the formalization of Liang Zhao's *Proof of Existence of Integers Excluding Two Residue Values in a Specific Range* (`main.tex`, `arXiv:2501.15707`, dated January 25, 2025), together with their Lean counterexamples and amended statements.

---

### 1. Unproved Existence Claim and Inclusion of $p = 2$

- **Source location**: `main.tex` (Abstract, lines 13–15; Introduction, lines 22–24; Conclusion, lines 498–500).
- **Statement in source**: The Abstract, Introduction, and Conclusion state that for any choices of two residue classes $r_1, r_2 \pmod p$ for primes $p \le p_k$, there always exists at least one integer in $[p_k^2, p_{k+1}^2]$ avoiding all chosen residue classes.
- **Note**:
  1. If $p = 2$ is included ("for any prime $p \le x$" / "modulo primes up to $p_k$"), selecting two distinct residue classes $r_1 \not\equiv r_2 \pmod 2$ covers every integer in $\mathbb{Z}$, leaving no uncovered integers in any interval.
  2. Even after restricting to odd primes $2 < p \le p_k$ (as done for the Euler product $P(x)$ in the Section 1 Remark, line 184), no lower-bound sieve or existence theorem for uncovered integers in $[p_k^2, p_{k+1}^2]$ is formulated or proved in the body of the paper; the body proves only the asymptotic behavior of $P(x)$ and $\Delta_k$.
- **Lean witness**: `Papers.arxiv_2501_15707.not_exists_avoiding_residues_mod_two` and `Papers.arxiv_2501_15707.not_exists_avoiding_two_residues_mod_two` (`Papers/arxiv_2501_15707/PrimeGapEstimates.lean`).
- **Resolution**: Restrict the Euler product $P(x)$ strictly to primes $p > 2$ (`Papers.arxiv_2501_15707.twoResidueProd`) and formalize all analytic results proved in Sections 1–2 and Remarks 1–3.

---

### 2. Omitted Cubic-and-Higher Tail Sum in the Constant $\widetilde{C}_2$

- **Source location**: `main.tex` (Section 1 Theorem, lines 46–56; proof lines 83–93 and 130–179; Section 2 Theorem 2, lines 237–239).
- **Statement in source**: The paper writes the asymptotic constant in $P(x) = \widetilde{C}_2 (\ln x)^{-2}[1 + O(1/\ln x)]$ and in $\Delta_k = \frac{\widetilde{C}_2 h}{2} \frac{p_k}{(\ln p_k)^2}[1 + O(1/\ln p_k)]$ as
  $$\widetilde{C}_2 = \exp\bigl(1.5 - 2[M_1 + S]\bigr) \approx 1.07,$$
  where $M_1$ is the Meissel–Mertens constant and $S = \sum_p 1/p^2$.
- **Note**: In lines 83–93 and 130–137, the proof expands $\ln(1 - 2/p) = -2/p - 2/p^2 + O(1/p^3)$ and treats the cumulative $O(1)$ series of cubic-and-higher remainder terms as absorbed into $O(1/\ln x)$ inside $\ln P(x)$. In fact, every term
  $$\delta_3(p) := -\ln\!\left(1 - \frac{2}{p}\right) - \frac{2}{p} - \frac{2}{p^2} = \sum_{m=3}^{\infty} \frac{(2/p)^m}{m} \quad (p > 2 \text{ prime})$$
  is strictly positive, and the convergent series $T := \sum_{p > 2} \delta_3(p) > (2/3)^3 / 3 > 0$ shifts the exponent by $-T$. Consequently, the true constant is
  $$C_2 = \exp\bigl(\tfrac{3}{2} - 2(M_1 + S) - T\bigr) = 4 e^{-2\gamma} \prod_{p > 2} \left(1 - \frac{1}{(p-1)^2}\right),$$
  which is strictly smaller than $\exp(3/2 - 2(M_1 + S))$.
- **Lean counterexamples**:
  - `Papers.arxiv_2501_15707.twoResidueConst_lt_claimedTwoResidueConst` (`MertensTwoResidue.lean`): proves `twoResidueConst < claimedTwoResidueConst`.
  - `Papers.arxiv_2501_15707.not_tendsto_twoResidueProd_mul_log_sq_claimedConst` and `Papers.arxiv_2501_15707.not_twoResidueProd_asymptotic_claimedConst` (`MertensTwoResidue.lean`): refute Theorem 1 with `claimedTwoResidueConst`.
  - `Papers.arxiv_2501_15707.not_deltaTwoResidue_asymptotic_claimedConst` (`TelescopingDifference.lean`): refutes Theorem 2 with `claimedTwoResidueConst`.
- **Amended theorems**: `Papers.arxiv_2501_15707.twoResidueConst_eq_exp_sub_tail`, `Papers.arxiv_2501_15707.twoResidueConst_eq_four_exp_neg_two_gamma_mul_tprod`, `Papers.arxiv_2501_15707.twoResidueProd_asymptotic` (`MertensTwoResidue.lean`), and `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap` (`TelescopingDifference.lean`).

---

### 3. Combination of $O(1 / \ln p)$ Relative Errors Across a Difference

- **Source location**: `main.tex` (Section 2, subsection "Telescoping Difference $\Delta_k$", lines 284–302).
- **Statement in source**: From
  $$p_{k+1}^2 P(p_{k+1}^2) = \widetilde{R}(p_{k+1})\Bigl(1 + O\!\bigl(\tfrac{1}{\ln p_{k+1}}\bigr)\Bigr), \qquad p_k^2 P(p_k^2) = \widetilde{R}(p_k)\Bigl(1 + O\!\bigl(\tfrac{1}{\ln p_k}\bigr)\Bigr)$$
  and $p_{k+1} \sim p_k$, the proof infers
  $$\Delta_k = \bigl[\widetilde{R}(p_{k+1}) - \widetilde{R}(p_k)\bigr]\Bigl(1 + O\!\bigl(\tfrac{1}{\ln p_k}\bigr)\Bigr).$$
- **Note**: Subtracting two approximations with independent $O(1/\ln p)$ relative errors does not preserve $O(1/\ln p)$ relative accuracy on the difference. Any oscillation of magnitude $\asymp \widetilde{R}(p) / \ln p \asymp p^2 / (\ln p)^3$ between $p_k$ and $p_{k+1}$ contributes order $p_k^2 / (\ln p_k)^3$ to $\Delta_k$, dominating the target difference $\widetilde{R}(p_{k+1}) - \widetilde{R}(p_k) \asymp p_k / (\ln p_k)^2$. Validating Theorem 2 requires exploiting the Euler product factorization $P(p_{k+1}^2) = P(p_k^2) \prod_{p_k^2 < q \le p_{k+1}^2} (1 - 2/q)$ together with a short-interval prime count bound across $(p_k^2, p_{k+1}^2]$.
- **Lean counterexamples** (`Papers/arxiv_2501_15707/ErrataWitnesses.lean`):
  - `Papers.arxiv_2501_15707.exists_perturbed_real_diff_not_isBigO`: for every $h \ge 1$, exhibits $f(x) = \widetilde{R}(x)(1 + O(1/\ln x))$ whose step difference $f(x + h) - f(x)$ fails to satisfy $O(x / (\ln x)^2)$.
  - `Papers.arxiv_2501_15707.perturbedTwoResidueProd`, `Papers.arxiv_2501_15707.perturbedTwoResidueProd_asymptotic`, `Papers.arxiv_2501_15707.not_isBigO_perturbed_delta_on_gap`, and `Papers.arxiv_2501_15707.not_perturbed_delta_asymptotic_on_gap`: constructs $P^*(x) = P(x)\bigl(1 + (-1)^{\pi(\lfloor \sqrt{x} \rfloor)} / \ln x\bigr)$ satisfying the exact Theorem 1 asymptotic $C_2 (\ln x)^{-2}(1 + O(1/\ln x))$, yet failing Theorem 2's $O(p_k / (\ln p_k)^2)$ and $[1 + O(1/\ln p_k)]$ conclusions along every infinite prime-gap set $\{k \mid p_{k+1} - p_k = h\}$.
- **Amended proof and theorems**: `Papers.arxiv_2501_15707.card_primes_Ioc_sq_prime_succ_le` (`PrimeGapEstimates.lean`), `Papers.arxiv_2501_15707.strictMertensProd_sq_prime_succ_eq_mul`, `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le`, and `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap` (`TelescopingDifference.lean`).

---

### 4. Big-$O$ Comparisons in the Inverse-Log-Squared Parenthetical Remark

- **Source location**: `main.tex` (Section 2, subsection "Discrete difference of $\widetilde{R}(p)$", lines 388–389).
- **Statement in source**: Immediately after deriving $\frac{1}{(\ln(p+h))^2} = \frac{1}{(\ln p)^2} + O\bigl(\frac{1}{p(\ln p)^3}\bigr)$, the parenthetical remark states:
  > "(One may view this as a standard binomial expansion: if $(\ln(p+h))^2 = (\ln p)^2 + O(\frac{1}{p})$, then $1/(\ln(p+h))^2 = 1/(\ln p)^2 + O(\frac{1}{p(\ln p)^2})$, which is $O(\frac{1}{p(\ln p)^3})$ to match notation.)"
- **Note**:
  1. Line 373 gives $(\ln(p+h))^2 = (\ln p)^2 + 2\frac{h \ln p}{p} + O\bigl(\frac{1}{p}\bigr)$, so the premise $(\ln(p+h))^2 = (\ln p)^2 + O(1/p)$ does not hold ($\frac{\ln p}{p} \notin O(1/p)$).
  2. The asserted inclusion $O\bigl(\frac{1}{p(\ln p)^2}\bigr) \subseteq O\bigl(\frac{1}{p(\ln p)^3}\bigr)$ does not hold as $p \to \infty$, because the ratio of the two functions is $\ln p \to \infty$.
  (The displayed bound $\frac{1}{(\ln(p+h))^2} = \frac{1}{(\ln p)^2} + O\bigl(\frac{1}{p(\ln p)^3}\bigr)$ itself is true and follows unconditionally from the mean value theorem.)
- **Lean counterexamples** (`Papers/arxiv_2501_15707/ErrataWitnesses.lean`):
  - `Papers.arxiv_2501_15707.not_log_div_self_isBigO_inv`: $\frac{\ln x}{x} \notin O\bigl(\frac{1}{x}\bigr)$.
  - `Papers.arxiv_2501_15707.not_log_add_sq_sub_log_sq_isBigO_inv`: $(\ln(x + h))^2 - (\ln x)^2 \notin O\bigl(\frac{1}{x}\bigr)$ for every $h \ge 1$.
  - `Papers.arxiv_2501_15707.not_inv_mul_log_sq_isBigO_inv_mul_log_cube`: $\frac{1}{x(\ln x)^2} \notin O\bigl(\frac{1}{x(\ln x)^3}\bigr)$.
- **Amended bound**: `Papers.arxiv_2501_15707.exists_abs_inv_rpow_log_add_sub_le` (`PrimeGapEstimates.lean`).

## Source & Attribution

- **Title**: *Proof of Existence of Integers Excluding Two Residue Values in a Specific Range*
- **Author(s)**: Liang Zhao
- **Copyright**: Copyright © 2025 Liang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15707v1 (`arXiv:2501.15707v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and counterexamples in this formalization are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no additional axioms, and no external axiomatized pillars.

This formalization covers **every theorem, asymptotic estimate, and remark proved in the body of the paper**:
1. **Section 1 (Theorem 1 and $p = 2$ Exclusion Remark)**: the two-residue exclusion Euler product $P(x) = \prod_{2 < p < x} (1 - 2/p)$ (`Papers.arxiv_2501_15707.twoResidueProd`), its generalized strict-cutoff extension $P_b^<(x) = \prod_{b < p < x} (1 - b/p)$ (`Papers.arxiv_2501_15707.strictMertensProd`), the $1 + O(1/\ln x)$ Mertens asymptotic with the exact positive constant $C_2 = \exp(3/2 - 2(M_1 + S) - T) = 4 e^{-2\gamma} \prod_{p > 2} (1 - 1/(p-1)^2)$ (`Papers.arxiv_2501_15707.twoResidueConst`), and refutation of the closed form claimed in the paper.
2. **Section 2 (Evaluation of $p^2 P(p^2)$ and Theorem 2)**: the main approximation $\widetilde{R}_c(p) = \frac{c_{\mathrm{gen}}(c)^c}{2^c} \frac{p^2}{(\ln p)^c}$ (`Papers.arxiv_2501_15707.mainApprox`), quantitative mean-value discrete differences, a rigorous short-interval Brun–Titchmarsh bridge across $(p_k^2, p_{k+1}^2]$, and the telescoping difference theorem `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap` (alongside an unconditional quantitative bound `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le` valid on every prime gap $p_{k+1} - p_k = h \ge 2$).
3. **Remarks 1–3**: parity counting on $[p_k^2, p_{k+1}^2)$ (`Papers.arxiv_2501_15707.abs_odd_count_Ico_sq_nth_prime_sub_half_le`), comparison between fixed gaps $h$ and average gaps $\sim \ln p_k$ (`Papers.arxiv_2501_15707.fixedGap_div_avgGap_isLittleO`, `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_log_sub_div`, `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap`), and full extension to $(1 - c/p)$ for real $c > 0$ (`Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le`).
4. **Source Discrepancy Witnesses and Concrete Non-Vacuity Checks**: compiling counterexamples in `ErrataWitnesses.lean` and `MertensTwoResidue.lean` documenting every statement and proof discrepancy (`## Formalization Notes`), together with concrete prime-gap witnesses at $(h, k) = (2, 1), (4, 3), (6, 8)$ (`Papers.arxiv_2501_15707.exists_deltaTwoResidue_witness`).

**Important scope boundary**: The Abstract, Introduction, and Conclusion describe demonstrating the existence of integers in $[p_k^2, p_{k+1}^2]$ excluding two residue classes modulo primes up to $p_k$. No sieve existence theorem for integers avoiding two residues per prime in $[p_k^2, p_{k+1}^2]$ is formulated or proved in the body of the paper; moreover, if $p = 2$ is included, two distinct residues modulo $2$ cover all integers (`Papers.arxiv_2501_15707.not_exists_avoiding_two_residues_mod_two`). Conditional results (`Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap` and `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap`) retain the paper's infinite prime-gap and average-gap assumptions explicitly as theorem hypotheses.

## Module Structure and Source Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Lines 13–25, 184, 498–500 | Exclusion of $p = 2$; impossibility of avoiding two distinct residues mod $2$ | `PrimeGapEstimates.lean` | `Papers.arxiv_2501_15707.not_exists_avoiding_residues_mod_two`, `Papers.arxiv_2501_15707.not_exists_avoiding_two_residues_mod_two` |
| Lines 28–180 | Theorem 1: $P(x) = C_2 (\ln x)^{-2}[1 + O(1/\ln x)]$, exact constant $C_2$, twin-prime product identity, claimed-constant refutation | `MertensTwoResidue.lean` | `Papers.arxiv_2501_15707.twoResidueProd`, `Papers.arxiv_2501_15707.twoResidueConst`, `Papers.arxiv_2501_15707.exists_abs_twoResidueProd_mul_log_sq_sub_le`, `Papers.arxiv_2501_15707.twoResidueProd_asymptotic`, `Papers.arxiv_2501_15707.twoResidueConst_eq_exp_sub_tail`, `Papers.arxiv_2501_15707.twoResidueConst_eq_four_exp_neg_two_gamma_mul_tprod`, `Papers.arxiv_2501_15707.not_twoResidueProd_asymptotic_claimedConst` |
| Lines 243–269 | Evaluating $p^2 P(p^2) = \widetilde{R}(p)[1 + O(1/\ln p)]$ | `PrimeGapEstimates.lean`, `TelescopingDifference.lean` | `Papers.arxiv_2501_15707.mainApprox`, `Papers.arxiv_2501_15707.mainApprox_two_eq`, `Papers.arxiv_2501_15707.exists_abs_sq_mul_twoResidueProd_sq_sub_le`, `Papers.arxiv_2501_15707.sq_mul_twoResidueProd_sq_asymptotic` |
| Lines 310–456 | Calculus discrete differences of $(\ln x)^{-c}$, $x^2 / (\ln x)^2$, and $\widetilde{R}_c(x)$ | `PrimeGapEstimates.lean` | `Papers.arxiv_2501_15707.exists_abs_inv_rpow_log_add_sub_le`, `Papers.arxiv_2501_15707.exists_abs_sq_div_log_sq_add_sub_le`, `Papers.arxiv_2501_15707.exists_abs_mainApprox_add_sub_le`, `Papers.arxiv_2501_15707.mainApprox_two_add_sub_asymptotic` |
| Lines 189–240, 271–309, 457–468 | Theorem 2: short-interval Brun–Titchmarsh bridge and telescoping asymptotic for $\Delta_k$ | `PrimeGapEstimates.lean`, `TelescopingDifference.lean` | `Papers.arxiv_2501_15707.card_primes_Ioc_sq_prime_succ_le`, `Papers.arxiv_2501_15707.deltaTwoResidue`, `Papers.arxiv_2501_15707.strictMertensProd_sq_prime_succ_eq_mul`, `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le`, `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap`, `Papers.arxiv_2501_15707.not_deltaTwoResidue_asymptotic_claimedConst` |
| Lines 472–480 | Remark 1: odd-integer count parity discrepancy on $[p_k^2, p_{k+1}^2)$ | `PrimeGapEstimates.lean` | `Papers.arxiv_2501_15707.abs_odd_count_Ico_sub_half_le`, `Papers.arxiv_2501_15707.abs_odd_count_Ico_sq_nth_prime_sub_half_le` |
| Lines 482–483 | Remark 2: fixed-gap vs. average-gap scaling ($p_k / (\ln p_k)^2$ vs. $p_k / \ln p_k$) | `TelescopingDifference.lean` | `Papers.arxiv_2501_15707.tendsto_fixedGap_div_avgGap_mul_log`, `Papers.arxiv_2501_15707.fixedGap_div_avgGap_isLittleO`, `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_log_sub_div`, `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap` |
| Lines 485–486 | Remark 3: extension to $\prod_{c < p < x}(1 - c/p)$ for real $c > 0$ | `MertensTwoResidue.lean`, `PrimeGapEstimates.lean`, `TelescopingDifference.lean` | `Papers.arxiv_2501_15707.strictMertensProd`, `Papers.arxiv_2501_15707.strictMertensProd_asymptotic`, `Papers.arxiv_2501_15707.exists_abs_mainApprox_add_sub_le`, `Papers.arxiv_2501_15707.deltaPrimeSq`, `Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le` |
| Lines 284–302, 388–389 | Counterexamples to invalid difference error-combination and parenthetical Big-$O$ bounds | `ErrataWitnesses.lean` | `Papers.arxiv_2501_15707.exists_perturbed_real_diff_not_isBigO`, `Papers.arxiv_2501_15707.perturbedTwoResidueProd_asymptotic`, `Papers.arxiv_2501_15707.not_isBigO_perturbed_delta_on_gap`, `Papers.arxiv_2501_15707.not_perturbed_delta_asymptotic_on_gap`, `Papers.arxiv_2501_15707.not_log_div_self_isBigO_inv`, `Papers.arxiv_2501_15707.not_log_add_sq_sub_log_sq_isBigO_inv`, `Papers.arxiv_2501_15707.not_inv_mul_log_sq_isBigO_inv_mul_log_cube` |

## Building and Auditing

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_15707'
```
