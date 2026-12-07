# An $n$th-Cousin Mating Model and the $n$-anacci Numbers (`arXiv:2506.16577v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of all definitions, recurrence identities, generating functions, complex singularity characterizations, propositions, corollaries, and asymptotic growth results in Elisa Heinrich Mora and Noah A. Rosenberg, *An $n$th-cousin mating model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. Every compiled proposition, corollary, and recurrence identity in Elisa Heinrich Mora and Noah A. Rosenberg, *An $n$th-cousin mating model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), holds as stated under standard Lean axioms.

## Source & Attribution

- **Title**: *An nth-cousin mating model and the n-anacci numbers*
- **Author(s)**: Elisa Heinrich Mora, Noah A. Rosenberg
- **Copyright**: Copyright © 2025 Elisa Heinrich Mora, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16577 (`arXiv:2506.16577v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Structure

All paper declarations reside inside `namespace Papers.arxiv_2506_16577` and are stated on canonical carriers including `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`), `PowerSeries` (`Mathlib.RingTheory.PowerSeries.Basic`), `LaurentSeries` (`Mathlib.RingTheory.LaurentSeries`), `Nat.kBonacci` and `Nat.tribonacci` (`PaperLib.NumberTheory.KBonacci.Basic`), `Real.geomSumRoot` (`PaperLib.Analysis.Real.GeomSumRoot`), `Real.tribonacciConstant` (`PaperLib.NumberTheory.KBonacci.TribonacciRatio`), and `Polynomial.kBonacciPoly`, `Polynomial.kBonacciDenomPoly`, and `LinearRecurrence.kBonacciRec` (`PaperLib.NumberTheory.KBonacci.DominantRoot`).

1. **[`Defs.lean`](Papers/arxiv_2506_16577/Defs.lean)** — Sections 2–5:
   - Outbred ancestor sequence `outbredAncestors` ($A_t = 2 A_{t-1}$, $A_0 = 1$) and closed form `outbredAncestors_eq_two_pow` ($A_t = 2^t$).
   - Inbred $n$th-cousin distinct ancestor sequence `ancestors` ($A_t = 2^t$ for $0 \le t \le g$ and $A_t = 2 A_{t-1} - A_{t-g}$ for $t \ge g + 1$, where $g = n + 1$), together with sib, first-cousin ($A_2 = 4$, $A_3 = 6 < 2^3$), and second-cousin ($A_4 = 14$) evaluations.
   - Inhomogeneous modified $n$-anacci sequence `modifiedNacci` ($B_t = (\sum_{i=1}^{g-1} B_{t-i}) + 2$ for $t \ge g + 1$) and generalized Fibonacci ($n$-anacci) sequence `nAnacci` ($f_t^{(n)}$) with bridges `nAnacci_eq_kBonacci`, `nAnacci_two_eq_fib`, and `nAnacci_three_eq_tribonacci`.
   - Characteristic polynomial `pedigreeCharPoly` ($X^g - 2 X^{g-1} + 1$) and formal/complex generating functions `ancestorsGenSeries`, `ancestorsGenFun` ($G_g(z)$), `nAnacciDenomPoly` ($Q_n(z)$), `nAnacciGenSeries`, and `nAnacciRational` ($F_n(z)$).

2. **[`RecurrenceEquivalence.lean`](Papers/arxiv_2506_16577/RecurrenceEquivalence.lean)** — Sections 2–3:
   - **Proposition 1** (`ancestors_eq_modifiedNacci`, `ancestors_eq_modifiedNacci_all`): $A_t = B_t$ for all $g \ge 2$ (and unconditionally across all $g, t \in \mathbb{N}$), plus the unified inhomogeneous identity $A_t = (\sum_{i=1}^{g-1} A_{t-i}) + 2$ for $t \ge g$.
   - Positivity, non-truncating natural-number lift `ancestorsNat`, strict monotonicity (`ancestors_strictMono`), and exact inbreeding duplication threshold `ancestors_lt_two_pow_iff` ($A_t < 2^t \iff g + 1 \le t$).
   - First-cousin linear closed form `ancestors_two_eq_two_mul` ($A_t = 2 t$), **Corollary 2** (`ancestors_three_eq_two_mul_fib_sub_two`, `ancestorsNat_three_eq_two_mul_fib_sub_two`: $A_t = 2 f_{t+2} - 2$ for $g = 3, t \ge 1$), homogeneous shift law `shifted_ancestors_homog_rec`, and Table 1 generation-$10$ verification (`table1_generation_ten`).

3. **[`GeneratingFunction.lean`](Papers/arxiv_2506_16577/GeneratingFunction.lean)** — Section 4:
   - **Proposition 3**: rational generating function $G_g(z) = (1 + z^g) / (1 - 2 z + z^g)$ established as a formal power series (`mul_ancestorsGenSeries_eq`, `ancestorsGenSeries_eq_mul_inv`), in `LaurentSeries K` (`coe_ancestorsGenSeries_laurent`), at every complex point of summability (`hasSum_ancestors_mul_pow_of_summable`, `ancestorsGenFun_eq_of_summable`), and unconditionally on $\lVert z \rVert < 1 / 2$ (`ancestorsGenFun_eq_of_norm_lt_half`).
   - Formal and analytic generating function $F_n(z) = z / (1 - z - \dots - z^n)$ of `nAnacci` (`mul_nAnacciGenSeries_eq`, `mul_fib_genSeries_eq`, `hasSum_nAnacci_mul_pow_of_norm_lt_half`), denominator factorization `pedigreeDenomPoly_succ_eq_mul`, and generating-function factorization $G_{n+1}(z) = \frac{1 + z^{n+1}}{z(1 - z)} F_n(z)$ (`mul_X_mul_one_sub_X_ancestorsGenSeries`, `pedigreeRational_eq_mul_nAnacciRational`, `ancestorsGenFun_succ_eq_mul_nAnacciRational`).

4. **[`SingularityAsymptotics.lean`](Papers/arxiv_2506_16577/SingularityAsymptotics.lean)** — Section 5:
   - Complex singularity sets `nAnacciSingularities` and `pedigreeSingularities` defined directly via failure of complex differentiability, proved to consist exclusively of non-removable poles at the zeros of $Q_n(z)$ and $1 - 2 z + z^g$, with decomposition `pedigreeSingularities_succ_eq`.
   - Smallest-modulus singularity `minSingularity` ($c_n = \inf \{\lVert z \rVert : z \in \mathrm{Sing}(F_n)\}$), unique complex attainment at $z = c_n \in (1/2, 1]$ (`isLeast_norm_nAnacciSingularities`, `minSingularity_lt_norm_of_mem`), and unique coincidence with the smallest-modulus singularity of $G_{n+1}(z)$ (`isLeast_norm_pedigreeSingularities_succ`, `minSingularity_lt_norm_of_mem_pedigreeSingularities`).
   - **Proposition 4** (`minSingularity_succ_lt`, `tendsto_minSingularity_atTop`): $c_1 = 1$, $c_{n+1} < c_n$ for all $n \ge 1$, logarithmic localization $c_n \in (1/2, 1/2 + \varepsilon)$ for $n > -\log_2 \varepsilon$ (`minSingularity_mem_Ioo_of_gt_neg_logb`), and $\lim_{n \to \infty} c_n = 1 / 2$.

5. **[`PedigreeGrowthRate.lean`](Papers/arxiv_2506_16577/PedigreeGrowthRate.lean)** — Sections 1, 2.2, 5, and 6:
   - Asymptotic consecutive-generation growth rates `pedigreeGrowthRate` ($r_g = \lim_{t \to \infty} A_t / A_{t-1}$) and `nAnacciGrowthRate` ($\lim_{t \to \infty} f_t^{(n)} / f_{t-1}^{(n)}$), exponential Binet asymptotics (`exists_pos_tendsto_ancestors_div_pow`), unconditional ratio convergence (`tendsto_ancestors_ratio`), reciprocal singularity law $c_n = 1 / r_{n+1}$ (`minSingularity_eq_one_div_pedigreeGrowthRate`), and exact identity $r_{n+1} = \mathrm{nAnacciGrowthRate}\;n$ (`pedigreeGrowthRate_succ_eq_nAnacciGrowthRate`).
   - Largest-real-root characterization of $r^g = 2 r^{g-1} - 1$ (`isGreatest_pedigreeCharPoly_root`, `isGreatest_characteristic_eq`), special values $r_1 = r_2 = 1$, $r_3 = \phi = (1 + \sqrt{5}) / 2$ (`pedigreeGrowthRate_three_eq_goldenRatio`, `pedigreeGrowthRate_three_eq_one_add_sqrt_five_div_two`), and $r_4 = \tau$ (`pedigreeGrowthRate_four_eq_tribonacciConstant`), strict monotone increase $r_g < r_{g+1}$ (`pedigreeGrowthRate_lt_succ`), convergence $\lim_{g \to \infty} r_g = 2$ (`tendsto_pedigreeGrowthRate_atTop`), Table 1 four-decimal growth-rate bounds (`table1_growth_rate_bounds`), two-term $n$-anacci recurrence (`nAnacci_eq_two_mul_sub`), and third-cousin tribonacci closed form (`ancestors_four_eq_tribonacci`).

6. **[`../arxiv-2506.16577.lean`](Papers/arxiv_2506_16577/)** — root re-export module `Papers.arxiv_2506_16577`.
