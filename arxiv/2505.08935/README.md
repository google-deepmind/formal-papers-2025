# Formalization of arXiv:2505.08935

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms of Max A. Alekseyev, Tewodros Amdeberhan, Jeffrey Shallit, and Ingrid Vukusic,
*On the $p$-adic valuations of values of Legendre polynomials* (`arXiv:2505.08935`,
`legendre.tex`).

## Source & Attribution

- **Title**: *On the $p$-adic valuations of values of Legendre polynomials*
- **Author(s)**: Max A. Alekseyev, Tewodros Amdeberhan, Jeffrey Shallit, Ingrid Vukusic
- **Copyright**: Copyright © 2026 Max A. Alekseyev, Tewodros Amdeberhan, Jeffrey Shallit, Ingrid Vukusic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08935 (`arXiv:2505.08935v1`); DOI: https://doi.org/10.1007/s40993-026-00743-0; Research in Number Theory (Rank #121)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open Conjecture 2 (`franelCubeSumConjecture`)**: Defined as an explicit `Prop` predicate in
  `Papers.arxiv_2505_08935.Preliminaries` alongside small-case verifications (`n = 0..5`) and
  never assumed by any theorem.

## Module Layout

### Shared Reusable Infrastructure (`PaperLib/`)

- `PaperLib.RingTheory.OrthogonalPolynomial.Legendre` &
  `PaperLib.RingTheory.OrthogonalPolynomial.LegendreBinomial`: classical Legendre polynomials
  `Polynomial.legendre n ∈ ℚ[X]`, Rodrigues' formula, Bonnet recurrence, binomial/Rodrigues sums
  (`\eqref{useful}`, `\eqref{eq:Rodrigues}`, `\eqref{eq:Rodrigues_Cigler}`), and coefficients of
  `2^n P_n`.
- `PaperLib.Combinatorics.WeightedDelannoy.Basic`: central Delannoy numbers
  `Nat.centralDelannoyNumber`.
- `PaperLib.Computability.RegularSequence.{Basic,Closure,ModularReduction}`: `(R, k)`-regular
  sequences `TauCeti.IsKRegular`, invariant finitely generated submodule characterization, and
  integral-rational equivalence.

### Paper Formalization (`Papers/arxiv_2505_08935/`)

- `Papers/arxiv_2505_08935.lean`: root module publicly importing all five submodules.
- `Papers.arxiv_2505_08935.Preliminaries`:
  - `padicValTop` (`WithTop ℤ`, `⊤` at `0`), algebraic and ultrametric finset-sum API;
  - Legendre factorial formulas (`\eqref{leg1}`, `\eqref{leg2}`), Kummer binomial valuation formula
    (`\eqref{eq:Kummer_nnover2}`), base-`p` digit-sum shift (`\eqref{eq:Sp_pna}`), and Lemma
    `\label{lem:v_odd}`;
  - central Delannoy formula `a(n) = P_n(3)` (`\eqref{leg}`), Cigler polynomials `ciglerPoly`
    (`\eqref{eq:Cigler_def}`) and Möbius identity `\eqref{eq:MA}`, cleared-denominator polynomials
    `rodriguesLegendreQ` (`\eqref{eq:def_Q}`), and `franelCubeSumConjecture`.
- `Papers.arxiv_2505_08935.RodriguesValuations`:
  - even and odd cleared-denominator lemmas.
- `Papers.arxiv_2505_08935.PrimeValuations`:
  - non-vanishing `P_n(p) ≠ 0` and general rational valuation formula;
  - explicit odd-prime formula and `2`-adic formula.
- `Papers.arxiv_2505_08935.Recurrence`:
  - Section 1 remark: `ℤ`- and `ℚ`-span equality and `p`-regularity of `(ν_p(C(2n, n)))_{n ≥ 0}`;
  - Theorem 6: base-`p` affine recurrence for `ν_p(P_n(p))` (`p ≥ 3`);
  - Conjecture 1 (`\label{jeffcon}`, proved): Shallit's `3`-adic recurrence for `ν_3(a(n))`.
- `Papers.arxiv_2505_08935.RegularityCigler`:
  - Corollary 7: `p`-regularity of `(ν_p(P_n(p)))_{n ≥ 0}` for all primes `p`;
  - Theorem 8: `ν_p(M_n(p)) = ν_p(P_n(p))` for all `n : ℕ` and primes `p ≥ 3`.

## Source Correspondence Table

| Source label / item | Lean declaration(s) (in `Papers.arxiv_2505_08935` unless noted) |
|:--- |:--- |
| `\eqref{leg1}`, `\eqref{leg2}` | `legendre_multiplicity_factorial`, `legendre_multiplicity_factorial_digitSum`, `legendre_multiplicity_factorial_rat` |
| `\eqref{eq:Kummer_nnover2}`, `\eqref{eq:Sp_pna}` | `kummer_multiplicity_choose`, `sum_digits_mul_add` |
| §1 Remark ($c(n) = \binom{2n}{n}$) | `kernel_multiplicity_centralBinom_span_eq`, `kernel_padicValRat_centralBinom_span_eq`, `isKRegular_int_multiplicity_centralBinom`, `isKRegular_rat_padicValRat_centralBinom` |
| `\eqref{leg}`, $P_n(3) = a(n)$ | `centralDelannoyNumber_eq_sum_choose_mul`, `legendre_eval_three_eq_centralDelannoyNumber` |
| Conjecture 1 | `shallitConjecture`, `shallitConjecture_multiplicity` |
| `\eqref{eq:Cigler_def}`, `\eqref{eq:MA}` | `ciglerPoly`, `ciglerPoly_eval_eq_mul_legendre` |
| Open Conjecture 2 | `franelCubeSum`, `franelCubeSumConjecture`, `franelCubeSum_small_cases` |
| Theorem 3 | `padicValTop_legendre_eval_piecewise`, `padicValTop_legendre_eval_eq`, `padicValTop_legendre_eval_eq_unified`, `padicValRat_legendre_eval_eq` |
| Theorem 4 | `padicValRat_legendre_eval_even_prime`, `padicValRat_legendre_eval_odd_prime`, `padicValRat_legendre_eval_prime_eq_digits`, `sub_one_mul_padicValRat_legendre_eval_prime` |
| Theorem 5 | `padicValRat_legendre_eval_two`, `padicValTop_legendre_eval_two` |
| Theorem 6 | `padicValRat_legendre_eval_mul_add`, `padicValTop_legendre_eval_mul_add` |
| Corollary 7 ($p$-regularity) | `isKRegular_int_padicValRat_legendre_eval`, `isKRegular_rat_padicValRat_legendre_eval` |
| Theorem 8 | `padicValTop_ciglerPoly_eval_prime`, `ciglerPoly_eval_prime_ne_zero`, `padicValRat_ciglerPoly_eval_prime` |
| `\eqref{useful}`, `\eqref{eq:Rodrigues}`, `\eqref{eq:Rodrigues_Cigler}` | `Polynomial.legendre_eval_eq_sum_choose_mul`, `Polynomial.legendre_eval_eq_sum_rodrigues`, `Polynomial.legendre_eval_eq_sum_choose_sq` (`PaperLib`) |
| Lemma `\label{lem:v_odd}` | `multiplicity_two_mul_add_one_add_choose_eq`, `multiplicity_two_mul_add_one_add_choose` |
| `\eqref{eq:def_Q}`, Lemma `\label{lem:main_even}`, `\label{lem:main_odd}` | `rodriguesLegendreQ`, `padicValTop_rodriguesLegendreQ_even`, `padicValTop_rodriguesLegendreQ_odd` |
