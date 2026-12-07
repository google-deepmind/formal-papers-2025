# On Asymptotic Formula of the Partition Function $p_A(n)$ (`arXiv:2509.17193v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of A. David Christopher and M. Davamani Christober, *On asymptotic formula of the partition function $p_A(n)$* (`arXiv:2509.17193v1`), proved unconditionally under standard Lean axioms.

## Formalization Notes

Source: A. David Christopher and M. Davamani Christober, *On asymptotic formula of the partition function $p_A(n)$*, `arXiv:2509.17193v1` (`p_A_n_.tex`, originally published in *INTEGERS*, Vol. 14 (2014), #A2).

The main asymptotic theorem (`Abstract`, lines 77–79, and `Eq. (2)`, lines 104–106) holds as stated for every finite set $A$ of positive integers with $\gcd(A) = 1$, and is formalized without modification in `Papers.arxiv_2509_17193.partCount_isEquivalent` ([`Asymptotics.lean`](Papers/arxiv_2509_17193/Asymptotics.lean)). Below we record two minor statement discrepancies in intermediate definitions and proof steps of `arXiv:2509.17193v1`, together with their machine-checked counterexamples and amended statements in [`Errata.lean`](Papers/arxiv_2509_17193/Errata.lean) and [`QuasiPoly.lean`](Papers/arxiv_2509_17193/QuasiPoly.lean).

---

### 1. Quasi-period $\alpha > 1$ condition in Definition 1.0.1 at $|A| = 1$

- **Source location**: `arXiv:2509.17193v1`, `p_A_n_.tex`, Section 1 (standing assumption line 101, Definition 1.0.1 lines 117–119, and summary lines 121–122) together with Section 2.2, Statement 1 (lines 149–152).
- **Note**: Definition 1.0.1 defines an arithmetical function $f$ to be a quasi-polynomial with quasi-period $\alpha$ only when $\alpha$ is a positive integer strictly greater than $1$ ($\alpha > 1$). Under the paper's standing assumption that $A = \{a_1, \dots, a_k\}$ is a finite set of positive integers with $\gcd(a_1, \dots, a_k) = 1$ (line 101), the singleton $A = \{1\}$ ($k = 1$) is admissible, and for $A = \{1\}$ the product $a_1 \cdots a_k = 1$ does not satisfy $\alpha > 1$ (likewise the exponent $k - 2$ in $(a_1 \cdots a_k)^{k - 2} / (k - 1)!$ is $-1$, although $1^{-1} / 0! = 1$ numerically agrees with $p_{\{1\}}(n) = 1$). Note that the authors' inductive proof in Section 2.2 begins at the base case $k = 2$ (line 160), where $a_1 \cdots a_k > 1$ holds automatically.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2509_17193.erratum_singleton_one_counterexample` proves that $A = \{1\}$ is a nonempty finite set of positive integers with `A.gcd id = 1` and `A.card = 1` for which `¬ (1 < ∏ a ∈ A, a)` and `¬ IsPaperQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a) (fun n ↦ (partCount (A : Set ℕ) n : ℚ))`.
  - `Papers.arxiv_2509_17193.card_restricted_singleton_one` proves that $p_{\{1\}}(n) = 1$ for every $n \in \mathbb{N}$.
- **Amended statements (`Errata.lean`, `QuasiPoly.lean`, `Asymptotics.lean`)**:
  - `Papers.arxiv_2509_17193.one_lt_prod_of_two_le_card` proves `1 < ∏ a ∈ A, a` for every finite set $A$ of positive integers with `2 ≤ A.card`.
  - `Papers.arxiv_2509_17193.exists_constituent_poly_partCount` and `isPaperQuasiPolynomialOfPeriod_partCount` state `2 ≤ A.card` explicitly when using Definition 1.0.1's `α > 1` convention (`IsPaperQuasiPolynomialOfPeriod`).
  - Under the standard convention allowing positive quasi-periods $\alpha \ge 1$ (`IsQuasiPolynomialOfPeriod`), `Papers.arxiv_2509_17193.isQuasiPolynomialOfPeriod_partCount_prod` covers all nonempty finite sets $A$ of positive integers (including $|A| = 1$ and $\gcd(A) > 1$), and `Papers.arxiv_2509_17193.partCount_isEquivalent` proves the asymptotic equivalence uniformly for all finite sets $A$ of positive integers with `A.gcd id = 1` (both $|A| = 1$ and $|A| \ge 2$).

---

### 2. Typographic summand count and reduced-GCD index in the inductive step (`k ≥ 3`)

- **Source location**: `arXiv:2509.17193v1`, `p_A_n_.tex`, Section 2.2, line 187 (following `Eq. (5)` and `Eq. (6)`, lines 176–186).
- **Note**: For $A = \{a_1, \dots, a_k\}$ with $k \ge 3$, $\gcd(a_1, \dots, a_k) = 1$, and $s = \gcd(a_1, \dots, a_{k - 1})$, `Eq. (5)` sums over indices $0 \le i \le a_1 \cdots a_{k - 1} - 1$ satisfying $s \mid (r - i a_k)$. Because $\gcd(a_k, s) = 1$, the linear congruence $a_k x \equiv r \pmod{s}$ has a unique solution modulo $s$ in each of the $(a_1 \cdots a_{k - 1}) / s$ complete residue blocks of length $s$ inside $\{0, \dots, a_1 \cdots a_{k - 1} - 1\}$. On line 187, two minor typographic slips appear:
  1. The number of polynomial summands on the right-hand side of `Eq. (5)` is written as $\frac{a_1 \cdots a_k}{s}$ instead of $\frac{a_1 \cdots a_{k - 1}}{s}$ (differing by a factor of $a_k$). Multiplying the true count $\frac{a_1 \cdots a_{k - 1}}{s}$ by each summand's leading coefficient $\left(\frac{a_1 \cdots a_{k - 1}}{s^{k - 1}}\right)^{k - 3} \frac{a_k^{k - 2} s^{(k - 2)^2}}{(k - 2)!}$ yields $\frac{(a_1 \cdots a_k)^{k - 2}}{(k - 2)!}$, matching line 189 of the paper, whereas multiplying by $\frac{a_1 \cdots a_k}{s}$ would introduce an extraneous factor of $a_k$.
  2. The coprimality hypothesis for applying the induction assumption to the reduced $(k - 1)$-element set $\left\{\frac{a_1}{s}, \dots, \frac{a_{k - 1}}{s}\right\}$ is printed as $\gcd\left(\frac{a_1}{s}, \dots, \frac{a_k}{s}\right) = 1$ instead of $\gcd\left(\frac{a_1}{s}, \dots, \frac{a_{k - 1}}{s}\right) = 1$ (note that when $s > 1$, $\gcd(a_k, s) = 1$ implies $s \nmid a_k$).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2509_17193.erratum_summand_count_counterexample` and `erratum_leading_coeff_product_counterexample`: for $A = \{2, 3, 5\}$ ($a_1 = 2$, $a_2 = 3$, $a_3 = 5$, $\gcd(A) = 1$, $s = \gcd(2, 3) = 1$, $r = 0$), the index set $\{0 \le i < 6 : s \mid (0 - 5 i)\}$ has cardinality $6 = (2 \cdot 3) / 1 \ne (2 \cdot 3 \cdot 5) / 1 = 30$, and multiplying $30$ by the summand leading coefficient $5$ gives $150 \ne 30 = (2 \cdot 3 \cdot 5)^1 / 1!$.
  - `Papers.arxiv_2509_17193.erratum_gcd_div_last_counterexample`: for $A = \{2, 4, 3\}$ ($\gcd(A) = 1$, $s = \gcd(2, 4) = 2$), $s \nmid 3$ while $\gcd(2 / s, 4 / s) = 1$.
- **Amended statements (`Errata.lean`, `Basic.lean`, `QuasiPoly.lean`)**:
  - `Papers.arxiv_2509_17193.card_filter_dvd_sub_mul` proves that for `0 < s`, `s ∣ P`, and `Nat.Coprime ak s`, the filtered index set `{i ∈ Finset.range P | (s : ℤ) ∣ ((r : ℤ) - (i : ℤ) * (ak : ℤ))}` has exact cardinality `P / s`.
  - `Papers.arxiv_2509_17193.repaired_leading_coeff_product` proves that `(P / s)` times the common summand leading coefficient equals `(P * ak) ^ (k - 2) / (k - 2)!` for `0 < s` and `3 ≤ k`.
  - `Papers.arxiv_2509_17193.gcd_image_div_gcd_eq_one` proves $\gcd(B / s) = 1$ for $B = A \setminus \{a_k\}$ and $s = \gcd(B)$, completing the inductive step in `exists_constituent_poly_partCount`.

## Source & Attribution

- **Title**: *On asymptotic formula of the partition function $p_A(n)$*
- **Authors**: A. David Christopher and M. Davamani Christober (Department of Mathematics, The American College, Madurai, India)
- **Copyright**: Copyright © 2025 A. David Christopher and M. Davamani Christober (retained under Creative Commons Attribution 4.0 International)
- **Source**: [https://arxiv.org/abs/2509.17193](https://arxiv.org/abs/2509.17193) (`arXiv:2509.17193v1`, posted 2025-09-21; originally published in *INTEGERS*, Vol. 14 (2014), #A2; `p_A_n_.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2509.17193.lean` and `Papers/arxiv-2509.17193/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, recurrence equations, and asymptotic theorem into machine-checked Lean 4 statements and proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Every formalizable definition, generating-function identity, GCD reduction, additive recurrence, linear congruence lemma, constituent-polynomial construction, and asymptotic theorem in the compiled paper `p_A_n_.tex` is formalized on canonical `Mathlib` and `PaperLib` carriers (`Nat.Partition`, `PowerSeries`, `Polynomial`, `Asymptotics.IsEquivalent`, `IsQuasiPolynomialOfPeriod`) strictly inside `namespace Papers.arxiv_2509_17193`.
- **Formalization notes / statement discrepancies**: Two minor discrepancies in `arXiv:2509.17193v1` (the $|A| = 1$ boundary of Definition 1.0.1's $\alpha > 1$ condition, and a typographic factor of $a_k$ in the intermediate summand count on line 187 of `p_A_n_.tex`) are documented with counterexamples and amended statements in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2509_17193/Errata.lean). The main asymptotic equivalence `Papers.arxiv_2509_17193.partCount_isEquivalent` holds without modification for every finite set $A$ of positive integers with $\gcd(A) = 1$ (including $|A| = 1$).

## Section-to-Module Mapping

- **Umbrella module**: [`Papers/arxiv-2509.17193.lean`](Papers/arxiv_2509_17193/) (`'Papers.arxiv_2509_17193'`)
- **Reusable `PaperLib` theory imported**:
  - `PaperLib.Combinatorics.Enumerative.QuasiPolynomial`: `IsQuasiPolynomialOfPeriod` and `IsQuasiPolynomial`.
  - `PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic`: unit-disc summability and infinite-product convergence for weighted restricted partitions.
  - `PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference`: polynomial discrete antidifferentiation `Polynomial.discreteAntidiff`, telescoping sums, and degree/leading-coefficient shift formulas.

| Module | Source section (`p_A_n_.tex`) | Key Lean declarations (`Papers.arxiv_2509_17193`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2509_17193/Basic.lean) | Section 1 (`Eq. (1)`, GCD scaling, Definition 1.0.1) & Section 2.1 (`Lemma 2.1.1`) | `partCount`, `powerSeries_partCount_mul_prod`, `summable_partCount_mul_pow`, `tsum_partCount_mul_pow_eq_tprod`, `tsum_partCount_mul_pow_eq_prod`, `divSet`, `partCount_eq_div_of_dvd`, `partCount_eq_div_gcd`, `partWithPartEquiv`, `partCount_recurrence`, `partCount_sub_mul_eq_sum`, `IsPaperQuasiPolynomialOfPeriod`, `isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod` |
| [`RecurrenceStep.lean`](Papers/arxiv_2509_17193/RecurrenceStep.lean) | Section 2.2 (`Eq. (4)`, `Eq. (6)`, `Eq. (5)`, lines 160–186) | `partCount_pair_diff_eq_sum`, `partCount_pair_succ_mul_add`, `sum_partCount_singleton_eq_one`, `partCount_pair_mul_add`, `exists_mul_modEq_iff_gcd_dvd`, `card_filter_mul_modEq_eq_gcd`, `card_filter_mul_modEq_eq_one`, `existsUnique_ediv_emod_decomp`, `partCount_diff_eq_sum_dvd`, `partCount_succ_mul_add_eq_sum_dvd`, `partCount_diff_eq_sum_scaled`, `partCount_succ_mul_add_eq_sum_scaled` |
| [`QuasiPoly.lean`](Papers/arxiv_2509_17193/QuasiPoly.lean) | Section 2.2 (Statements 1–2, induction on $k$, lines 148–152, 172–194) | `exists_constituent_poly_partCount`, `isPaperQuasiPolynomialOfPeriod_partCount`, `isPaperQuasiPolynomial_partCount`, `isQuasiPolynomialOfPeriod_partCount_prod` |
| [`Asymptotics.lean`](Papers/arxiv_2509_17193/Asymptotics.lean) | Abstract, Section 1 (`Eq. (2)`, Erdős's case), Section 2.2 (lines 153–156), sharpness & instantiations | `tendsto_partCount_residue_div_pow`, `tendsto_partCount_div_pow`, `tendsto_partCount_div_target_one`, `partCount_isEquivalent`, `partCount_Icc_isEquivalent`, `not_isEquivalent_of_one_lt_gcd`, `not_partCount_isEquivalent_two_four`, `partCount_two_four_three_isEquivalent`, `joint_nonvacuity_two_four_three` |
| [`Errata.lean`](Papers/arxiv_2509_17193/Errata.lean) | Section 1 (Definition 1.0.1) & Section 2.2 (line 187) statement discrepancies & repairs | `erratum_singleton_one_counterexample`, `card_restricted_singleton_one`, `one_lt_prod_of_two_le_card`, `erratum_summand_count_counterexample`, `erratum_leading_coeff_product_counterexample`, `erratum_gcd_div_last_counterexample`, `card_filter_dvd_sub_mul`, `repaired_leading_coeff_product` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2509_17193'
```
