# Recurrence Relations for k-Fold Nested Power Sums (`arXiv:2511.15729v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexander R. Povolotsky**, *"Recurrence Relations for k-Fold Nested Power Sums"*, `arXiv:2511.15729v1` (2025).

## Formalization Notes

Source: Alexander R. Povolotsky, *"Recurrence Relations for k-Fold Nested Power Sums"*, `arXiv:2511.15729v1` (`nested_sums.tex`).

None.

## Source & Attribution

- **Title**: *Recurrence Relations for k-Fold Nested Power Sums*
- **Author(s)**: Alexander R. Povolotsky
- **Copyright**: Copyright © 2025 Alexander R. Povolotsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15729 (`arXiv:2511.15729v1`, formalized version `arXiv:2511.15729v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, closed-form representation, recurrence identity, literature correspondence, telescoping equivalence, boundary case, and special-case formula in `nested_sums.tex` (`arXiv:2511.15729v1`) is formalized inside `namespace Papers.arxiv_2511_15729`.

## Module Map

- `Papers/arxiv_2511_15729.lean` (`Papers.arxiv_2511_15729`): top-level module exporting the formalization.
- `Papers/arxiv_2511_15729/Defs.lean` (`Papers.arxiv_2511_15729.Defs`):
  - `nestedPowerSum`: recursive definition of $F(n, m, k)$ (`nestedPowerSum_one`, `nestedPowerSum_rec`).
  - `nestedPowerSum_sub_pred` and `nestedPowerSum_add_pred_level`: discrete difference / accumulation identity $F(n, m, k) - F(n - 1, m, k) = F(n, m, k - 1)$ for $n \ge 1$, $k \ge 2$.
  - `nestedPowerSum_eq_sum_choose`: binomial-kernel representation $F(n, m, k) = \sum_{r=1}^n \binom{n - r + k - 1}{k - 1} r^m$ for $k \ge 1$.
  - `nestedPowerSum_zero_pow_eq_sum_choose`, `nestedPowerSum_zero_pow`, `nestedPowerSum_zero_pow_eq_multichoose`, `nestedPowerSum_zero_pow_recurrence`, `nestedPowerSum_zero_pow_one`, `nestedPowerSum_zero_zero_left`: hockey-stick identity $F(n, 0, k) = \binom{n + k - 1}{k}$, multichoose form, and boundary recurrence at $m = 0$.
  - `nestedPartialSum`, `nestedPowerSum_succ_eq_iterate_partialSum`, `nestedPowerSum_eq_iterate_partialSum`, `nestedPowerSum_one_eq_bernoulli_sub`: $k$-fold iterated partial-sum characterization and Bernoulli polynomial Faulhaber evaluation at $k = 1$.
  - `butlerKarasikSum` and `butlerKarasikSum_eq_nestedPowerSum`: Butler and Karasik (2010) recursive formulation $S_k(n)$ and its equality with $F(n, m, k)$.
- `Papers/arxiv_2511_15729/Recurrence.lean` (`Papers.arxiv_2511_15729.Recurrence`):
  - `mul_choose_sub_mul_choose_eq` and `sum_Icc_pred_choose_eq_sum_Icc`: binomial-kernel identity $n\binom{a}{k-1} - k\binom{a}{k} = r\binom{a}{k-1}$ for $a = n - r + k - 1$ and upper-limit sum extension.
  - `nestedPowerSum_recurrence` (together with `nestedPowerSum_add_mul_eq`, `nestedPowerSum_recurrence_nat`, `butlerKarasikSum_recurrence`, `nestedPowerSum_zero_pow_ne_recurrence_rhs`, and `nestedPowerSum_zero_pow_ne_recurrence_rhs_of_two_le`): main recurrence $F(n, m, k) = n\,F(n, m - 1, k) - k\,F(n - 1, m - 1, k + 1)$ for $n, k, m \ge 1$ and non-applicability at $m = 0$.
  - `cereceda_recurrence_pointwise_iff`, `cereceda_recurrence_iff_recurrence`, `nestedPowerSum_cereceda_recurrence`, and `add_mul_nestedPowerSum_cereceda_eq`: pointwise and global telescoping equivalence with Cereceda's (2014) hypersum recurrence $F(n, m, k) = \frac{k}{n + k} F(n, m, k + 1) + \frac{1}{n + k} F(n, m + 1, k)$ for $n, k \ge 1$ and $m \ge 0$.
  - `nestedPowerSum_one_pow`, `nestedPowerSum_one_one_rat`, `nestedPowerSum_one_two_rat` (OEIS A000292), `nestedPowerSum_one_three_rat` (OEIS A000332), and `nestedPowerSum_three_one_rat` (OEIS A000537), together with their `ℕ` counterparts and `nestedPowerSum_intended_domain_witness`.
- `## Formalization Notes`: statement discrepancy log (`None.`).
