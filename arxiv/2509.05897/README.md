# Formalization of *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies identified in the compiled LaTeX source `qRamanujanV267.tex` (`arXiv:2509.05897v1`, version `v1`, dated `2025-09-07`), together with compiling counterexamples on the paper's actual series terms and the repaired Lean 4 statements proved in `Papers/arxiv_2509_05897/`.

### 1. Origin (`q = 0`) in Section 1.2 and Theorem 5

- **Source location**: `qRamanujanV267.tex`, Section 1.2 (`\label{subsectionmotivating}`, lines 207–215) and Section 5, Theorem 5 (`\label{Theoremposquart1}`, lines 1133–1135).
- **Note**: Theorem 5 states that the motivating $q$-series identity of Section 1.2 holds for $|q| < 1$. However, at $q = 0$, the right-hand side prefactor $\frac{(1 - q)^2 (1 + q)}{q}$ divides by zero, while the $n = 0$ factor $(1 - q^{2n - 1})$ in the left-hand side summand equals $1 - q^{-1}$ (which also appears in the $q$-Pochhammer numerator $[q^{-1}; q^2]_0$).
- **Counterexample in Lean**: `Papers.arxiv_2509_05897.qGenOne_zero_counterexample` (and component theorems `qGenOneTerm_zero_zero`, `qGenOneTerm_succ_zero`, `hasSum_qGenOneTerm_zero`, `not_hasSum_qGenOneTerm_zero`) in `Papers/arxiv_2509_05897/QGeneratorOne.lean` proves under `‖(0 : ℂ)‖ < 1` that:
  - `qGenOneTerm 0 0 = -1` and `qGenOneTerm (m + 1) 0 = 0` for all `m : ℕ`, so `HasSum (fun n ↦ qGenOneTerm n 0) (-1)`;
  - the right-hand side expression `((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0` evaluates to `0`;
  - hence `¬ HasSum (fun n ↦ qGenOneTerm n 0) (((1 - (0 : ℂ)) ^ 2 * (1 + (0 : ℂ)) / (0 : ℂ)) * rhsRatioTwo 0)`.
- **Formalized statement**: `Papers.arxiv_2509_05897.theorem_posquart1` in `Papers/arxiv_2509_05897/QGeneratorOne.lean` proves the identity on the punctured open unit disk `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}` (matching Theorems 1 and 2).

### 2. Missing Second `5/3` Denominator Parameter in Section 6 (`128 / π²`)

- **Source location**: `qRamanujanV267.tex`, Section 6 (`\label{sectionConclusion}`, lines 1274–1286), where the $(1/2, 1, 2, 0, 1, 1, 1, 0)$ case of `\eqref{inputfor2764}` (lines 1257–1263) is applied to evaluate $128/\pi^2$.
- **Note**: The displayed series on lines 1278–1286 prints nine numerator Pochhammer parameters $(1/4)^3, (1/2)^3, (3/4)^3$ over eight denominator parameters $1^5, (4/3)^2, 5/3$, omitting the second copy of $5/3$. Without that ninth denominator parameter $(5/3)_n$, the summand grows asymptotically like $(5/3)_n$ times the convergent balanced ${}_9F_8$-summand and diverges to $+\infty$.
- **Counterexample in Lean**: In `Papers/arxiv_2509_05897/HypergeometricSeries.lean`, `campbell128PiSqUnrepairedTerm` encodes the exact printed eight-denominator summand, `campbell128PiSqUnrepairedTerm_eq_mul_ascPochhammer` proves `campbell128PiSqUnrepairedTerm n = campbell128PiSqTerm n * (ascPochhammer ℝ n).eval (5 / 3)`, `not_summable_campbell128PiSqUnrepairedTerm` proves `¬ Summable campbell128PiSqUnrepairedTerm` (monotone growth from `n ≥ 75` with strictly positive terms), and `not_hasSum_campbell128PiSqUnrepairedTerm` proves `¬ HasSum campbell128PiSqUnrepairedTerm (128 / Real.pi ^ 2)`.
- **Formalized statement**: Restoring the missing denominator parameter $(5/3)^2$ (matching the nine numerator parameters and the triplication of $(1)_n / ((4/3)_n (5/3)_n) \sim 27^{-n}$ in the `256/729` convergence rate) yields `Papers.arxiv_2509_05897.theorem_campbell_128_div_pi_sq : HasSum campbell128PiSqTerm (128 / Real.pi ^ 2)` in `Papers/arxiv_2509_05897/HypergeometricSeries.lean`.

## Source & Attribution

- **Title**: *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2025 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05897 (`arXiv:2509.05897v1`, `qRamanujanV267.tex`, dated `2025-09-07`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in this formalization are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no `sorry`, no external megatheorems, and no open-conjecture hypotheses. Every declaration resides inside `namespace Papers.arxiv_2509_05897` and uses canonical upstream `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QCalculus.complexQPochhammer`, `QCalculus.qGamma`, `Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift`, `ascPochhammer`, and `Hypergeometric.generalizedCoeff` carriers.

Formalized results cover:
- **Section 1 & Section 2.2 / 2.4**: WZ pair relations (`IsWZPair`, `wzCompanionH`, `hasSum_wzCompanionH_of_hasSum_G`), general `EKHAD`-normalization (`ekhadNormalizeF`, `ekhadNormalizeG`, `isWZPair_ekhadNormalize`), WZ seeds (`wz_seeds_identity`), right-half-plane Carlson specialization, and analytic continuation across the punctured open unit disk.
- **Section 3 (Theorems 1 & 2)**: Both $q$-analogues of Ramanujan's formulas for $1/\pi$ (`theorem_qnegquarttheorem`, convergence rate $-1/4$, and `theorem_q64theorem`, rate $1/64$) across `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`.
- **Section 4 (Theorems 3 & 4)**: Both $q$-analogues of Guillera's formulas for $1/\pi^2$ (`theorem_qGuillerafirst`, rate $1/16$, and `theorem_qGuillerasecond`, rate $-1/1024$) across the full open unit disk `{q : ℂ | ‖q‖ < 1}` (including `q = 0`).
- **Section 1.2 & Section 5 (Theorems 5 & 6)**: Both $q$-generator identities (`theorem_posquart1` on `0 < ‖q‖ ∧ ‖q‖ < 1`, repairing the origin domain statement, and `theorem_posquart2` on `‖q‖ < 1`).
- **Section 1.1 & Sections 1.2, 3, 4, 5 ($q \to 1^-$ classical limits)**: Fundamental $q$-Pochhammer and $q$-Gamma limits (`\eqref{limitqPochhammer}`, `\eqref{limitqGammaGamma}`, `\eqref{closedqGamma}`) plus termwise and right-hand side limits along `𝓝[<] (1 : ℝ)` for Theorems 1–6 (matching the paper's termwise and RHS limit arguments without claiming a separate uniform interchange theorem not stated in the source).
- **Section 6 (Hypergeometric evaluations)**: Both one-parameter evaluations (`theorem_campbell_2048_div_pi_sq` for $2048/\pi^2$ and `theorem_campbell_2048_div_pi` for $2048/\pi$, rate $1/729$), Guillera's $48/\pi^2$ evaluation (`theorem_guillera_48_div_pi_sq`, rate $27/64$), and the repaired $128/\pi^2$ evaluation (`theorem_campbell_128_div_pi_sq`, rate $256/729$).

For the two statement discrepancies in `qRamanujanV267.tex`—the `q = 0` singularity in Section 1.2 / Theorem 5 and the omitted second `5/3` denominator parameter in Section 6's $128/\pi^2$ series—see `## Formalization Notes` and the compiling counterexamples `qGenOne_zero_counterexample` and `not_summable_campbell128PiSqUnrepairedTerm`.

## Module Map

- [Papers/arxiv_2509_05897.lean](Papers/arxiv_2509_05897/): root module importing all 15 leaf modules.
- [Defs.lean](Papers/arxiv_2509_05897/Defs.lean): half-order $q$-Pochhammer ratios (`qPochhammerHalf`, `rhsRatioTwo`, `rhsRatioThree`), negative-exponent reversal identities, `IsWZPair`, `ekhadNormalizeF`/`G`, `wz_seeds_identity`, Carlson specialization, and punctured-disk analytic continuation.
- [RamanujanSeries.lean](Papers/arxiv_2509_05897/RamanujanSeries.lean), [RamanujanCarlson.lean](Papers/arxiv_2509_05897/RamanujanCarlson.lean), [RamanujanTheorems.lean](Papers/arxiv_2509_05897/RamanujanTheorems.lean): WZ pairs, Carlson specialization, and proofs of Theorem 1 (`theorem_qnegquarttheorem`) and Theorem 2 (`theorem_q64theorem`).
- [GuilleraSeries.lean](Papers/arxiv_2509_05897/GuilleraSeries.lean), [GuilleraCarlson.lean](Papers/arxiv_2509_05897/GuilleraCarlson.lean), [GuilleraTheorems.lean](Papers/arxiv_2509_05897/GuilleraTheorems.lean): WZ pairs, Carlson specialization, and proofs of Theorem 3 (`theorem_qGuillerafirst`) and Theorem 4 (`theorem_qGuillerasecond`).
- [QGeneratorShared.lean](Papers/arxiv_2509_05897/QGeneratorShared.lean), [QGeneratorOne.lean](Papers/arxiv_2509_05897/QGeneratorOne.lean), [QGeneratorTwo.lean](Papers/arxiv_2509_05897/QGeneratorTwo.lean): shared $q$-generator analyticity, Theorem 5 (`theorem_posquart1`) with `q = 0` counterexample (`qGenOne_zero_counterexample`), and Theorem 6 (`theorem_posquart2`).
- [HypergeometricSeries.lean](Papers/arxiv_2509_05897/HypergeometricSeries.lean): `guillera2764*`, `theorem_guillera_48_div_pi_sq` ($48/\pi^2$), `hypergeomGenTwo`, repaired `theorem_campbell_128_div_pi_sq` ($128/\pi^2$), and divergence of the printed eight-denominator summand (`not_summable_campbell128PiSqUnrepairedTerm`).
- [HypergeometricKernel.lean](Papers/arxiv_2509_05897/HypergeometricKernel.lean), [Hypergeometric2048PiSq.lean](Papers/arxiv_2509_05897/Hypergeometric2048PiSq.lean), [Hypergeometric2048Pi.lean](Papers/arxiv_2509_05897/Hypergeometric2048Pi.lean): `hypergeomGenOne`, shared Beta/Pochhammer analytic Carlson engine, `theorem_campbell_2048_div_pi_sq` ($2048/\pi^2$), and `theorem_campbell_2048_div_pi` ($2048/\pi$).
- [QLimits.lean](Papers/arxiv_2509_05897/QLimits.lean): Section 1.1 fundamental limits and Sections 1.2, 3, 4, 5 termwise and right-hand side $q \to 1^-$ limits for Theorems 1–6.
