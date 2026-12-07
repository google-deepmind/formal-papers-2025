# Three-parameter generalizations of formulas due to Guillera (`arXiv:2502.15249`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell's paper introducing three-parameter Wilf--Zeilberger
accelerations for Ramanujan-type series of convergence rates `-1/4` and `-1/1024`.

## Source & Attribution

- **Title**: *Three-parameter generalizations of formulas due to Guillera*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15249 (`arXiv:2502.15249v1`); DOI: https://doi.org/10.1007/s11139-026-01417-2; The Ramanujan Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope & Notes

All definitions, theorems, closed-form seed evaluations, and series applications in
`main.tex` are formalized in `namespace Papers.arxiv_2502_15249`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with two
discrepancies in Theorem 2 formally refuted and repaired as documented in
[Formalization Notes](#formalization-notes):

- **Parameter domain**: Theorems are stated over real parameters `(a b n : ℝ)` with explicit
  Gamma non-vanishing conditions avoiding Pochhammer poles (`Real.Gamma (a + b) ≠ 0`,
  `Real.Gamma (1 + n - a) ≠ 0`, and `Real.Gamma (1 + n - a + b) ≠ 0` in Theorem 2).
- **Chu--Zhang background observation (`main.tex:185, 215-218`)**: `chuZhang_omega_denom_zero`
  verifies that `(1 - a - c)_k` vanishes at `a = c = 1/2` for all `k ≥ 1`.
- **Example 7 (`main.tex:548-560`)**: Because `F (-1/2) (-3) (3/2) 0 = 0`, we have
  `f (-1/2) (-3) (3/2) = f (-1/2) (-2) (3/2)`. `example7` derives `-8192 / (5 * π²)` from the
  literal triple `(-1/2, -3, 3/2)` via `f_b_succ`, while `example7_termwise` matches the target
  series termwise at `(-1/2, -2, 3/2)`.
- **Summation variable notation in Examples 10 and 11 (`main.tex:677, 692`)**: The source prints
  `j` inside the `\sum_{k=0}^\infty` polynomial factors; `example10` and `example11` bind the
  summation variable `k` consistently.

## Module Map

- `Papers/arxiv_2502_15249.lean`: Root export module importing all seven submodules.
- `Papers/arxiv_2502_15249/Defs.lean`: Real-indexed `pochhammer`, `hypergeomBracket`, bivariate
  summand `F`, sum `f`, WZ certificate `R`, pole-cancelled companion `G`, recursion coefficients
  `p₁, p₂, r₁, r₂, r₃, r₄, r₄Literal`, and Theorem 1 / Theorem 2 summands (`thm1Term`,
  `thm2TermLiteral`, `thm2Term`).
- `Papers/arxiv_2502_15249/WilfTelescoping.lean`: `chuZhang_omega_denom_zero`, abstract Wilf
  telescoping (`wilf_recursion_of_telescoping`), `summable_F`, `tendsto_G_atTop_zero`,
  `telescoping_step`, `f_add_one_eq_r₁_add_r₂_mul`, `f_b_succ`, `f_b_sub_one`, and
  `f_shift_a_b_n`.
- `Papers/arxiv_2502_15249/MainTheorem.lean`: Proof of Theorem 1 (`hasSum_thm1Term`,
  `mainTheorem`) and Guillera's 2011 Identity 8 (`guillera2011_identity8`).
- `Papers/arxiv_2502_15249/SeedEvaluations.lean`: Closed-form partial sums and asymptotic limits
  (`partialSum_guillera_seed`, `f_half_zero_three_halves` through `f_half_zero_eleven_halves`,
  `partialSum_one_zero_five_halves`, `f_one_zero_five_halves`, `f_one_one_five_halves`,
  `f_one_zero_two`, `f_half_zero_one`).
- `Papers/arxiv_2502_15249/QuarterSeriesExamples.lean`: `-1/4` convergence-rate identities
  (`guillera_2006_pi_sq`, `example1_chuZhang`, `example2_campbellLevrie`, `example3`, `example4`,
  `example5_motivating`, `example6`, `example7_termwise`, `example7`, `example8`).
- `Papers/arxiv_2502_15249/DoubleAcceleration.lean`: Theorem 2 discrepancy refutations
  (`not_summable_thm2TermLiteral`, `not_hasSum_thm2TermLiteral`, `r4Literal_ne_double_step`,
  `theoremDouble_hypotheses_nonvacuous`) and repaired double acceleration (`f_double_step`,
  `hasSum_thm2Term`, `theoremDouble`).
- `Papers/arxiv_2502_15249/RapidSeriesExamples.lean`: `-1/1024` convergence-rate identities
  (`guillera_2002_1024`, `example9_motivating2`, `example10`, `example11`,
  `amdeberhanZeilberger_zeta_three`, `chuZhang_ex62_zeta_three`, `pi_sq_81_div_16_series`).

## Formalization Notes

This section documents formalization repairs for statement and proof discrepancies observed in
`main.tex` (John M. Campbell, *Three-parameter generalizations of
formulas due to Guillera*, `arXiv:2502.15249v1`, DOI `10.1007/s11139-026-01417-2`).

### 1. Missing Denominator Multiplicities in Theorem 2 (`main.tex:624`)

- **Source location**: Theorem 2 (`main.tex:606-628`, line 624).
- **Discrepancy**: In the second hypergeometric bracket of Theorem 2, the source prints a single
  denominator parameter `n + j - a + 2`:
  $$\left[\begin{matrix} a, a, a, a \\ n + j - a + 2 \end{matrix}\right]_{j+b+1}.$$
  With only one denominator Pochhammer factor `(n + j - a + 2)_{j+b+1}` instead of four, the
  summand grows super-exponentially as $j \to \infty$, so the series diverges even at valid
  parameter values satisfying all standing and Theorem 2 hypotheses.
- **Formal refutations** (under standard Lean axioms):
  - `Papers.arxiv_2502_15249.thm2TermLiteral` models the literal printed summand (`main.tex:624`).
  - `Papers.arxiv_2502_15249.theoremDouble_hypotheses_nonvacuous` witnesses that
    `(a, b, n) = (1/2, 0, 3/2)` satisfies `a < (2n + 1)/4` and all Gamma non-vanishing conditions.
  - `Papers.arxiv_2502_15249.not_summable_thm2TermLiteral` and
    `Papers.arxiv_2502_15249.not_hasSum_thm2TermLiteral` prove that the literal printed series at
    `(1/2, 0, 3/2)` is neither summable nor has any `HasSum` value.
- **Repair**: Repeating `n + j - a + 2` four times in the denominator
  (`Papers.arxiv_2502_15249.thm2Term`) restores `4^{-4j}` factorial balance and yields the valid
  identity `Papers.arxiv_2502_15249.theoremDouble` together with all seven `-1/1024` applications
  in `Papers/arxiv_2502_15249/RapidSeriesExamples.lean`.

### 2. Sign Discrepancy in `r_4(n, b)` in the Proof of Theorem 2 (`main.tex:643`)

- **Source location**: Proof of Theorem 2 (`main.tex:643`).
- **Discrepancy**: The proof writes `r_4(n, b) = r_1(n, b) + r_2(n, b) r_3(n + 1, b)` and
  concludes `f(n, b) = r_4(n, b) + r_2(n, b) f(n + 1, b + 1)` (`main.tex:646`). However, since
  `f(n + 1, b + 1) - f(n + 1, b) = r_3(n + 1, b)` (`main.tex:631-641`), substituting
  `f(n + 1, b) = f(n + 1, b + 1) - r_3(n + 1, b)` into `f(n, b) = r_1(n, b) + r_2(n, b) f(n + 1, b)`
  gives `- r_2(n, b) r_3(n + 1, b)`.
- **Formal refutation** (under standard Lean axioms):
  - `Papers.arxiv_2502_15249.r₄Literal` encodes `r₁(n, b) + r₂(n) r₃(n + 1, b)`.
  - `Papers.arxiv_2502_15249.r4Literal_ne_double_step` proves that the `+` formula fails at
    `(a, b, n) = (1/2, 1, 3/2)`.
- **Repair**: `Papers.arxiv_2502_15249.r₄` defines `r₁(n, b) - r₂(n) r₃(n + 1, b)`, and
  `Papers.arxiv_2502_15249.f_double_step` proves `f(a, b, n) = r₄(a, b, n) + r₂(a, n) f(a, b + 1, n + 1)`.
