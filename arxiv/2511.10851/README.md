# A Number-Theoretic Conjecture Implying Faster Algorithms for Polynomial Factorization and Integer Factorization (`arXiv:2511.10851`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of *"A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer factorization"* by Chris Umans and Siki Wang (`arXiv:2511.10851`), exported via [`Papers/arxiv_2511_10851.lean`](Papers/arxiv_2511_10851/) under `namespace Papers.arxiv_2511_10851`.

## Source & Attribution

- **Title**: *A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer factorization*
- **Author(s)**: Chris Umans, Siki Wang
- **Copyright**: Copyright © 2025 Chris Umans, Siki Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10851 (`arXiv:2511.10851v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The paper's number-theoretic conjectures (`DivisorConjecture`, `StrongDivisorConjecture`, and `StrongPrefactoredDivisorConjecture` in `DivisorConjectures.lean`) are defined as `Prop` predicates and passed explicitly as hypotheses to the conditional algorithmic theorems (Theorems 4.4, 4.9, and 5.5). All modular-composition complexity models (`Computability.quasiLinearMcCost` and Kedlaya–Umans `Computability.kuMcCost ε`) are likewise explicit cost-schedule parameters.

## Shared `PaperLib` Foundations

Reusable textbook-general definitions and theorems developed for this formalization live in `PaperLib` (`namespace PaperLib`) under standard Lean axioms:

- `PaperLib.Algebra.Polynomial.SubproductTree`: binary subproduct trees, fast multipoint evaluation, fast univariate interpolation, and baby-steps–giant-steps bivariate difference products (`fastBivariateDiffProd`).
- `PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression`: finite one-dimensional (`PaperLib.Nat.ArithProg`) and multi-dimensional (`PaperLib.Nat.GeneralizedAP`) generalized arithmetic progressions, formal Cartesian-sum lists, properness, singleton-shift decomposition, and geometric prefix-product bounds.
- `PaperLib.NumberTheory.Divisor.WigertBound`: Ramanujan–Wigert explicit upper bound on `Nat.divisors.card` (`\log d(x) = O(\log x / \log\log x)`).

## Module & Theorem Correspondence

| Paper Reference (`distinct_degree_factor.tex`) | Module | Key Declarations (`Papers.arxiv_2511_10851`) |
| :--- | :--- | :--- |
| §1.1 Proposition 1.2 & §2 Computation model | `AlgebraicComputation.lean`, `HighQPower.lean` | `Computability.AlgExpr`, `Computability.AlgProg`, `Computability.RandAlgProg`, `highQPowerProg`, `highQPowerProg_eval`, `highQPowerProg_bitCost_quasiLinear_le`, `highQPowerProg_bitCost_ku_le` |
| §2 Theorem 2.1 | `BalancedGrouping.lean`, `MajorityAmplification.lean`, `WorklistSplit.lean`, `RecursiveSplitting.lean`, `RecursiveSplittingWitness.lean` | `recurSplitProg`, `recursive_splitting_ddf`, `recursive_splitting_ddf_of_dvd`, `recursive_splitting_ddf_rpow`, `zmod2_recursive_splitting_witness` |
| §3 Definition 3.1, Conjectures 3.2–3.3, Chebyshev barrier | `DivisorConjectures.lean` | `HasDivisorProperty`, `IsStrongDivisorPair`, `DivisorConjecture`, `StrongDivisorConjecture`, `StrongPrefactoredDivisorConjecture`, `DivisorConjecture.one_sub_two_mul_le` |
| §3 Proposition 3.4 & elementary divisor covering | `ArithmeticProgressions.lean` | `divisorConjecture_one_sub_add_pos`, `arithProg_split_strong_pair`, `strongDivisorConjecture_add_eps_of_arithProg`, `strongDivisorConjecture_half` |
| §1.1 Lemma 1.3 & §4 Proposition 4.1 | `FrobeniusBase.lean`, `IntervalPolynomials.lean` | `distinctDegreeFactors`, `difference_polys_gcd`, `dvd_prod_diffPolySeq_of_hasDivisorProperty`, `dvd_prod_Icc_diffPolySeq1_of_isStrongDivisorPair` |
| §4.1 Lemmas 4.2–4.3 & Theorem 4.4 | `IntervalPolynomials.lean`, `BSGSInterval.lean`, `IntervalPolyTheorem.lean` | `gapPreprocessProg`, `bsgsIntervalProg`, `intervalPolyProg`, `interval_polynomials_of_strongDivisorConjecture` |
| §4.2 Lemma 4.5 | `TwoVarRecurrence.lean` | `twoVarRecurrence`, `twoVarRecurrence_le`, `twoVarRecurrence_le_of_convexOn` |
| §4.2 Lemma 4.6 | `SmoothDegreeDDF.lean`, `SmallRDDF.lean` | `ddfSmallRProg`, `ddfSmallRProg_eval`, `ddfSmallRProg_bitCost_quasiLinear_le`, `ddfSmallRProg_bitCost_ku_le` |
| §4.2 Lemma 4.7 | `SmoothPrimeFactors.lean`, `FisherYatesDDF.lean` | `shrink_R_recursive_step_one_seventh`, `shrink_R_recursive_step`, `sampleSubsetCoins_prob_ge_one_eighth`, `fisherYatesSampleProg`, `fisherYatesSample_alg_prob_ge_one_eighth` |
| §4.2 Theorem 4.8 & smooth corollary | `RandomizedDDF.lean`, `RandomizedDDFOuter.lean`, `RandomizedDDFTheorem.lean`, `RandomizedDDFFromInt.lean` | `randomizedDDFProg`, `randomizedDDFFromIntProg`, `randomized_ddf_quasiLinear`, `randomized_ddf_ku`, `smoothDegreeDDFProg`, `smooth_degree_polynomial_ddf` |
| §4.2 Theorem 4.9 & unconditional `n^(3/2 + o(1))` DDF | `PolynomialDDFLeaf.lean`, `MainPolynomialDDF.lean` | `mainPolynomialDDFProg`, `polynomial_ddf_strongDivisorPair_quasiLinear`, `polynomial_ddf_strongDivisorPair_ku`, `polynomial_ddf_of_strongDivisorConjecture`, `unconditional_three_halves_polynomial_ddf`, `zmod2_main_polynomial_ddf_witness` |
| §5 Conjecture 5.1, Theorem 5.2, Lemmas 5.3–5.4, Theorem 5.5 | `IntegerPreprocess.lean`, `IntegerIntervals.lean`, `IntegerFactoring.lean`, `IntegerFactoringMain.lean`, `IntegerFactoringUnconditional.lean` | `recurSplitIntProg`, `recur_split_int`, `intGapPreprocessProg`, `intBsgsIntervalProg`, `intFactorMainProg`, `integer_factoring_of_strongPrefactoredDivisorConjecture_rpow`, `integer_factoring_of_strongPrefactoredDivisorConjecture`, `unconditional_quarter_exponent_int_factoring` |
| §6 Lemmas 6.1–6.3 | `ArithmeticProgressions.lean` | `combine_two_arithProg_int`, `combineArithProgGAP_spec`, `arithProg_prime_divisors_iff_crt`, `ap_divisor_embedding_card_le`, `ap_divisor_embedding_lower_bound` |

## Formalization Notes

During formalization of the compiled `arXiv:2511.10851` TeX source (`distinct_degree_factor.tex` lines 1–630), four localized boundary or asymptotic-slack conditions were identified and accompanied by machine-checked counterexamples and sharp repairs:

1. **Proposition 3.4 (`distinct_degree_factor.tex` lines 155–160, fixed-`n` shift boundary):** If a 1D arithmetic progression `A ⊆ (0, \exp(n^\alpha)]` of size `n^{2\beta}` is split into positive-integer sets `S, T` with `S - T = A`, positivity of `T` requires `\max S \ge \max A + \min T \ge \max A + 1`, which can exceed `\exp(n^\alpha)` by an additive shift at a fixed `n`. We verify this boundary case at `n = 4` in `Papers.arxiv_2511_10851.arithProg_fixed_n_four_counterexample` (`ArithmeticProgressions.lean`) and formalize the intended asymptotic implication `StrongDivisorConjecture (α + ε) (β + ε)` for every `ε > 0` in `Papers.arxiv_2511_10851.strongDivisorConjecture_add_eps_of_arithProg` (as well as exact zero-loss `StrongDivisorConjecture α (1 / 2)` for every `α > 0` in `Papers.arxiv_2511_10851.strongDivisorConjecture_half`).
2. **Lemma 4.5 (`distinct_degree_factor.tex` lines 250–266, base-case normalization):** As literally written without `f(1) > 0`, `g(1) > 0`, or an additive `+ 1` on `\log_{1/(1-\epsilon)}(a)`, the RHS `O(f(a) g(b) \log_{1/(1-\epsilon)}(a) b)` vanishes at `a = 1` (`\log 1 = 0`) even when base-case work `T(1, b) > 0`, and constant `f(x) = 1`, `g(b) = 1` violates the constant-factor bound along `a = 2^k`. We prove both witnesses in `Papers.arxiv_2511_10851.twoVarRecurrenceLiteral_counterexample_one` and `Papers.arxiv_2511_10851.twoVarRecurrenceLiteral_counterexample_const` (`TwoVarRecurrence.lean`), and prove the sharp closed-form bound `f(2a) g(b) (\log_{1/(1-\epsilon)}(a) + 1) b` under superadditivity (`f(x) + f(y) \le f(x + y)`) or convexity with `f(0) \le 0` in `Papers.arxiv_2511_10851.twoVarRecurrence_le` and `Papers.arxiv_2511_10851.twoVarRecurrence_le_of_convexOn`.
3. **Lemma 4.6 / Algorithm 1 (`distinct_degree_factor.tex` lines 273–285, `|R| = 1` base case):** Line 1 of Algorithm 1 returns `(w(X), r)` whenever `R = \{r\}` has cardinality `1` (prime `r`). When `w` is a product of distinct irreducibles of degrees `1` and `r` (whose degrees both divide `r`), `w` is reducible of degree `1 + r`, as witnessed over `\mathbb{F}_2` by `w(X) = X (X^2 + X + 1)` and `R = [2]` in `Papers.arxiv_2511_10851.euclid_base_case_card_one_counterexample` (`SmoothDegreeDDF.lean`). Splitting `w` at `R = [r]` via `\gcd(X^q - X, w(X))` into its degree-`1` and degree-`r` parts repairs the base case cleanly in `Papers.arxiv_2511_10851.ddfSmallRProg_eval` (`SmallRDDF.lean`).
4. **Lemma 6.3 (`distinct_degree_factor.tex` lines 579–592, constant `\ell` regime):** At fixed `\ell = 2`, every pair `(a_1, a_2) \in \{1, \dots, M\}^2` is already a `2`-term arithmetic progression (`\ell' = 2`, `M' = M`), which is incompatible with the disjunction `\ell' \ge M^{\Omega(1)} \lor M' \ge M^{\omega(1)}` unless `\ell` grows at least `\Omega(\log\log M)` so `2 \log M'` is absorbed by `\ell \log M`. We record the `\ell = 2` witness in `Papers.arxiv_2511_10851.ap_divisor_embedding_counterexample_ell_two` (`ArithmeticProgressions.lean`) and prove both the unconditional finite counting inequality `M^\ell \le (M')^2 (\ell' \max_{x \le M'} d(x))^\ell` (`ap_divisor_embedding_card_le`) and the sharp asymptotic dichotomy for `\ell \ge \lceil 20 \log\log M \rceil` (`ap_divisor_embedding_lower_bound`).
