# A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Roberto Tauraso's preprint *A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values* (`arXiv:2511.18034`, 2025-11-22), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes`. All compiled statements in `qKLgf.tex` (`arXiv:2511.18034`) are mathematically sound as stated.

## Source & Attribution

- **Title**: *A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
- **Author(s)**: Roberto Tauraso
- **Copyright**: Copyright © 2025 Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18034 (`arXiv:2511.18034v1`, 2025-11-22); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, finite telescoping identities, infinite-series limits on the open unit disk `‖q‖ < 1`, power-series coefficient equivalences, even-zeta identities, and classical `q ↑ 1⁻` limits in `qKLgf.tex` (Sections 1–2) are formalized and verified in Lean 4 with zero `sorry`s.

All declarations are encapsulated inside `namespace Papers.arxiv_2511_18034` and built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `MultipleZeta.multipleHarmonic`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, and `riemannZeta`).

## Module Overview & Source Correspondence

- **`Papers/arxiv_2511_18034.lean`**: Root module re-exporting all seven paper modules below.
- **`Papers/arxiv_2511_18034/QMultipleHarmonic.lean`** (`qKLgf.tex` lines 80, 120–133, 146–149, 165, 218–221, 229–231):
  - `qHarmonicTwo`: multiple harmonic $q$-sum $H_{q,k}(\{2\}^s)$ with $H_{q,k}(\{2\}^0) = 1$, ordered-tuple expansion `qHarmonicTwo_eq_sum_strictMono`, and $q = 1$ identification `qHarmonicTwo_one_eq_multipleHarmonic` with `MultipleZeta.multipleHarmonic`.
  - `qHarmonicTwo_succ_succ`: step recurrence $H_{q,k}(\{2\}^s) - H_{q,k-1}(\{2\}^s) = (q^k / [k]_q^2) H_{q,k-1}(\{2\}^{s-1})$.
  - `prod_one_sub_mul_qInt_sq`, `prod_one_sub_sq_mul_qInt_sq`: generating product expansion $\prod_{m=1}^k (1 - t q^m / [m]_q^2) = \sum_{s=0}^k (-1)^s H_{q,k}(\{2\}^s) t^s$.
  - `qInt_two_mul`, `qInt_sq_sub_mul_qInt`, `one_add_pow_mul_qInt_eq_sub`, `prod_Icc_qInt_div_qBinom_eq`: characteristic-free and field $q$-integer and $q$-binomial identities used in the double-telescoping proof.
- **`Papers/arxiv_2511_18034/QBinomialBounds.lean`** (analytic prerequisites for `qKLgf.tex` line 144 and Section 1 classical limits):
  - `two_pow_le_two_mul_choose`, `choose_two_le_mul_of_le`, `div_two_add_one_le_remainder_exp`: central binomial and remainder-exponent bounds.
  - `exists_pos_le_norm_qBinom_of_norm_lt_one`, `norm_qHarmonicTwo_le_exp_of_norm_lt_one`, `norm_prod_one_sub_sq_mul_qInt_sq_le_exp`: uniform norm bounds on `‖q‖ < 1` over any normed field `𝕜`.
  - `choose_mul_sqrt_pow_le_qBinom`, `qHarmonicTwo_le_one`, `tendsto_qHarmonicTwo_nhdsLT_one`: real unit-interval (`0 ≤ q ≤ 1`) comparison bounds and $q \uparrow 1^-$ limits.
- **`Papers/arxiv_2511_18034/FiniteIdentity.lean`** (`qKLgf.tex` lines 134–245):
  - `qHarmonicTwo_weighted_rec`, `qHarmonicTwo_inner_telescope_step`, `qHarmonicTwo_inner_sum_eq`, `qHarmonicTwo_rescaled_sum_eq`, `outer_qInt_prod_telescope`: step-by-step formalization of Section 2's double-telescoping proof.
  - `finite_qMarkovApery_of_pos`, `finite_qMarkovApery`: finite $q$-Markov--Apéry identity with explicit $q$-binomial remainder for all $r, N \in \mathbb{N}$ over any field `K`.
  - `finite_qKoecherLeshchiner`: finite $q$-Koecher--Leshchiner generating function identity deduced by formal power-series coefficient extraction.
- **`Papers/arxiv_2511_18034/InfiniteIdentity.lean`** (`qKLgf.tex` lines 106–110, 112–119, 122–125, 144):
  - `tendsto_qMarkovApery_remainder_zero`, `hasSum_qMarkovApery`, `tsum_qMarkovApery`, `tsum_qMarkovApery_zero`: $N \to \infty$ limit establishing `\eqref{qMarkovAperyr}` and its $r = 0$ specialization on `‖q‖ < 1` over any complete normed field `𝕜`.
  - `tendsto_qKoecherLeshchiner_remainder_zero`, `hasSum_qKoecherLeshchiner`, `tsum_qKoecherLeshchiner`: infinite $q$-Koecher--Leshchiner generating function identity on `‖q‖ < 1` for all non-pole $x \in \mathbb{k}$.
- **`Papers/arxiv_2511_18034/PowerSeriesEquivalence.lean`** (`qKLgf.tex` lines 111–119):
  - `hasSum_qKoecherLeshchinerLHS_pow`, `hasSum_qKoecherLeshchinerRHS_pow`: power-series expansions in $x^{2r}$ on `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`.
  - `eq_of_hasSum_mul_pow_two_mul_normed`, `tsum_qKoecherLeshchiner_iff_forall_qMarkovApery`: equivalence between the $q$-Koecher--Leshchiner generating function and the $r$-indexed $q$-Markov--Apéry family over any nontrivial complete normed field `𝕜`.
- **`Papers/arxiv_2511_18034/EvenZeta.lean`** (`qKLgf.tex` lines 82–102):
  - `hasSum_qEvenZeta`, `tsum_qEvenZeta`, `tsum_qEvenZeta_zero`: Hessami Pilehrood--Hessami Pilehrood $q$-analogue (`\eqref{qeven}`) and its $x = 0$ specialization on `‖q‖ < 1`.
  - `tsum_bbb`, `hasSum_riemannZeta_even_pow`, `tsum_riemannZeta_even_pow_eq_bbb`: Bailey--Borwein--Bradley generating function identity via $q \uparrow 1^-$ dominated convergence.
- **`Papers/arxiv_2511_18034/ClassicalLimit.lean`** (`qKLgf.tex` lines 55–80):
  - `summable_markovShiftedRHS`, `tsum_markovShifted`, `riemannZeta_three_eq_markovApery`, `riemannZeta_three_complex_eq_markovApery`: Markov's shifted $\zeta(3)$ series and Apéry's identity (`\eqref{MarkovApery}`).
  - `tsum_koecherLeshchiner`, `hasSum_riemannZeta_odd_pow`, `tsum_riemannZeta_odd_pow_eq_kl`: classical Koecher--Leshchiner generating function (`\eqref{KL}`) via $q \uparrow 1^-$ dominated convergence.
  - `tsum_oddZeta_eq_koecherLeshchiner`, `riemannZeta_odd_eq_koecherLeshchiner`: odd-zeta acceleration identity for $\zeta(2r + 3)$ for every $r \in \mathbb{N}$.
