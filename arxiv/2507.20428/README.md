# Formalization of *A BBP-type formula for the remainder of the Madhava-Gregory-Leibniz series*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benoit Cloitre, *A BBP-type formula for the remainder of the
Madhava-Gregory-Leibniz series* (`arXiv:2507.20428`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *A BBP-type formula for the remainder of the Madhava-Gregory-Leibniz series*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2025 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20428 (`arXiv:2507.20428v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, proof step, worked `n = 1` example, and
structural identity in `BBPP_V16.tex` is formalized in
`namespace Papers.arxiv_2507_20428` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Real.pi`, `Real.log`, `Complex.digamma`, `Real.digamma`, `Nat.ascFactorial`,
`Real.Gamma`, `Complex.betaIntegral`, `intervalIntegral`, `Polynomial`) under standard Lean
axioms. The brief decimal-digit illustrations (`-0.214601836...` and `0.693147180...`) and
informal bibliographic/research-outlook remarks in Sections 1 and 5 are non-theorem prose.

## Module Structure

- `Papers/arxiv_2507_20428.lean`: root export module for the formalization.
- `Papers/arxiv_2507_20428/Defs.lean`: definitions and convergence of the Leibniz partial sums
  `Sₙ`, remainders `Rₙ = π / 4 - Sₙ`, alternating harmonic partial sums and remainders `R'ₙ` for
  `log 2`, base-16 Pochhammer series components `S_{q,n}`, BBP series terms and unconditional
  summability, and the real Gamma ratio formula `(a)_m = Γ(a + m) / Γ(a)`.
- `Papers/arxiv_2507_20428/DigammaIdentities.lean`: Lemma 2.1 (alternating reciprocal series via
  `Complex.digamma` and `Real.digamma`), Lemma 2.2 (Gauss's multiplication formula in averaged
  form), Section 3 digamma identities for `4 * Rₙ`, and the Section 5 analytic difference
  `digammaQuarterDiff`.
- `Papers/arxiv_2507_20428/BetaIntegrals.lean`: beta-integral representation of `S_{q,n}`, the
  weight polynomials `P(u)` and `P'(u)` with their Sophie Germain rational reductions, and the
  remainder integrals for `Rₙ` and `R'ₙ`.
- `Papers/arxiv_2507_20428/MainTheorems.lean`: Theorem 1.1 (`leibnizRemainder_eq_bbpSum`,
  `leibnizRemainder_eq_tsum`, `hasSum_leibnizRemainder`), Example `n = 1` for `π / 4 - 1`
  (`pi_div_four_sub_one_eq_bbp`), Theorem 4.1 (`log2Remainder_eq_bbpSum`,
  `log2Remainder_eq_tsum`, `hasSum_log2Remainder`), Example `n = 1` for `log 2`
  (`log_two_eq_bbp`), and the Section 5 digamma-BBP equivalence and rational linear-form
  identities (`digammaQuarterDiff_two_mul_eq_bbp`, `exists_rat_linear_form_integral_even_poly`).

## Source-to-Lean Map

| Paper item (`BBPP_V16.tex`) | Lean declaration (`Papers.arxiv_2507_20428`) |
| --- | --- |
| Section 1: `Sₙ`, `Rₙ` | `leibnizPartialSum`, `leibnizPartialSum_eq_sum_Icc`, `leibnizRemainder`, `tendsto_sum_leibnizRemainder` |
| Section 1, Notation: `(a)_m = Γ(a+m)/Γ(a)` | `ascFactorial_eq_real_Gamma_div` |
| Section 1, Theorem 1.1 | `leibnizRemainder_eq_bbpSum`, `leibnizRemainder_eq_tsum`, `hasSum_leibnizRemainder` |
| Section 1, Example `n = 1` | `pi_div_four_sub_one_eq_bbp` |
| Section 2, Lemma 2.1 | `tendsto_alternating_reciprocal_eq_digamma`, `tendsto_alternating_reciprocal_real_eq_digamma` |
| Section 2, Lemma 2.2 | `digamma_nat_mul_eq_avg`, `digamma_nat_mul_eq_avg_of_re_pos`, `real_digamma_nat_mul_eq_avg`, `real_digamma_nat_mul_eq_avg_of_pos` |
| Section 3, `(3.1)` | `four_mul_leibnizRemainder_eq_digamma`, `four_mul_leibnizRemainder_eq_complex_digamma` |
| Section 3, `(3.2)` | `four_mul_leibnizRemainder_eq_avg_digamma` |
| Section 3, `(3.3)` | `integral_beta_nat_eq_inv_ascFactorial`, `bbpSeriesComponent_eq_integral` |
| Section 3, `P(u)` and Sophie Germain reduction | `leibnizPoly`, `leibnizPoly_div_eq`, `sophieGermain_div_eq`, `leibnizPoly_div_eq_of_mem_Icc`, `leibnizBBPSum_eq_integral`, `leibnizBBPSum_eq_remainder_integral` |
| Section 3, remainder integral | `integral_pow_div_one_add_sq_eq_leibnizRemainder`, `integral_one_sub_pow_div_sq_eq_leibnizRemainder`, `tendsto_sum_pow_div_one_add_sq` |
| Section 4: `R'ₙ` | `log2PartialSum`, `log2Remainder`, `tendsto_sum_log2Remainder`, `tendsto_sum_log2Remainder_shift` |
| Section 4, Theorem 4.1 | `log2Remainder_eq_bbpSum`, `log2Remainder_eq_tsum`, `hasSum_log2Remainder` |
| Section 4, `(4.1)` and integral | `log2Poly`, `log2Poly_div_eq`, `log2Poly_div_eq_of_mem_Icc`, `log2BBPSum_eq_integral`, `log2BBPSum_eq_remainder_integral`, `integral_two_mul_pow_div_one_add_sq_eq_log2Remainder`, `integral_one_sub_pow_mul_two_div_sq_eq_log2Remainder`, `tendsto_sum_two_div_two_mul` |
| Section 4, Example `n = 1` | `log_two_eq_bbp` |
| Section 5, `f(z)` and linear forms `L_{n,m}` | `digammaQuarterDiff`, `four_mul_leibnizRemainder_eq_digammaQuarterDiff`, `digammaQuarterDiff_two_mul_eq_bbp`, `exists_rat_linear_form_integral_even_poly` |

## Formalization Notes

Source: Benoit Cloitre, *A BBP-type formula for the remainder of the Madhava-Gregory-Leibniz
series* (`arXiv:2507.20428`, `BBPP_V16.tex`).
