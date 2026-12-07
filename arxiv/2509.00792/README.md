# Constructions of Sequences of Alternating Sum and Difference Dominated Sets (`arXiv:2509.00792`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller, and Steven Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated Sets"* (`arXiv:2509.00792`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom axioms.

## Formalization Notes

All discrepancies below refer to the compiled preprint `ConstructionsOfAlternatingSequences.tex` (`arXiv:2509.00792`). Each item includes a machine-checked Lean counterexample on genuine objects satisfying the stated source hypotheses together with the amended statement proved in the formalization.

1. **Section 2.1, Theorem 2.3 — Difference-set interval typo `[-m + 1, m + 1]`**
   - **Compiled source statement**: In Theorem 2.3, for `B ⊆ [0, m - 1]`, the difference-set hypothesis is written `B - B = [-m + 1, m + 1]`.
   - **Note**: Because every `x, y ∈ B ⊆ [0, m - 1]` satisfies `-(m - 1) ≤ x - y ≤ m - 1`, we always have `B - B ⊆ [-(m - 1), m - 1] = [-m + 1, m - 1]`, so neither `m` nor `m + 1` can belong to `B - B`. No subset `B ⊆ [0, m - 1]` satisfies the literal equality `B - B = [-m + 1, m + 1]`.
   - **Counterexample and formalization**: `thm_2_3_literal_false` and `thm_2_3_literal_counterexample` (`m = 5`, `B = {0, 1, 3, 4}`) in `Papers/arxiv_2509_00792/FillingInMethod1.lean` refute the literal statement, and `nathanson_mstd_extension` proves the theorem under the intended symmetric difference-set condition `B - B = [-(m - 1), m - 1]`.

2. **Section 2.2, Theorem 2.7 — Missing-element gap bound `k + 1` vs. `k`**
   - **Compiled source statement**: Theorem 2.7 states that `M ⊆ [n + k + 1, n + k + m]` "does not have a run of more than `k` missing elements" (i.e., forbids runs of `k + 1` consecutive missing integers, `NoMissingRun (k + 1)`), while allowing runs of `k` consecutive missing integers.
   - **Note**: Allowing runs of `k` consecutive missing integers in `M` breaks the bridge across the gap between `[n + 1, n + k]` and `[n + k + m + 1, n + 2k + m]` in the sumset `A(M; k) + A(M; k)`. Using the paper's own `P₁₀` MSTD seed `A₁ = {1, 3, 4, 8, 9, 12, 13, 15, 18, 19, 20}` (`n = 10`, `k = 10`, `21 ∉ M`):
     - With `m = 22` and `M = {31, 42}` (missing runs `[21, 30]` and `[32, 41]`, each of length `10 = k`), all literal hypotheses hold, yet `#(B + B) = #(B - B) = 121`, so `B` is not MSTD.
     - With `m = 33` and `M = {31, 42, 53}` (missing runs `[21, 30]`, `[32, 41]`, and `[43, 52]`, each of length `10 = k`), all literal hypotheses hold, yet `#(B + B) = 142 < 143 = #(B - B)`, so `B` is MDTS rather than MSTD.
   - **Counterexample and formalization**: `thm_2_7_literal_counterexample_not_mstd` and `thm_2_7_literal_counterexample_mdts` verify both counterexamples, and `miller_scheinerman_orosz_thm1_1` proves the theorem under the sharp gap condition `NoMissingRun k` (forbidding runs of `k` consecutive missing elements) in `Papers/arxiv_2509_00792/FillingInMethod2.lean`.

3. **Section 2.2, Table 2.9 — Printed diameter of `A₁`**
   - **Compiled source statement**: Table 2.9 lists the diameter of `A₁ = {1, 3, 4, 8, 9, 12, 13, 15, 18, 19, 20}` as `16` (and the diameter ratio `D(A₂)/D(A₁)` as `1.875 = 30/16`).
   - **Note**: By definition of diameter (`max A₁ - min A₁`), `max A₁ - min A₁ = 20 - 1 = 19` (so `D(A₂)/D(A₁) = 30/19 ≈ 1.579`). Table 4.1 (in Section 4) prints the true value `A₁ Diam. = 19`.
   - **Lean verification**: `intDiam_method2ExampleSeq_one_to_seven` (`Papers/arxiv_2509_00792/FillingInMethod2.lean`) and `fillingInMethod2_growth_rates` (`Papers/arxiv_2509_00792/GrowthRates.lean`) prove `intDiam (method2ExampleSeq 1) = 19`.

## Source & Attribution

- **Title**: *Constructions of Sequences of Alternating Sum and Difference Dominated Sets*
- **Author(s)**: Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller, Steven Senger
- **Copyright**: Copyright © 2025 Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller, Steven Senger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00792 (`arXiv:2509.00792v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all four sections of the compiled preprint `ConstructionsOfAlternatingSequences.tex` (`arXiv:2509.00792`):

1. **Section 1 — Introduction (`Basic.lean`)**: Definitions of MSTD (`#(A - A) < #(A + A)`) and MDTS (`#(A + A) < #(A - A)`) sets, integer diameter (`intDiam A = max A - min A`), dilation-translation invariance (`B = x · A + {y}` for `x ≠ 0`), sumset/difference-set formulas on discrete intervals, reflection symmetry (`a* - A = A`), and classical benchmark MSTD sets (Conway's 8-element set, Marica's set, and Freiman–Pigarev's set).
2. **Section 2.1 — Filling in Method 1 (`FillingInMethod1.lean`)**: Nathanson's punctured-interval lemma (`[0, m - 1] \ {r}`), `d`-dimensional arithmetic progressions (`IsMdimAP`), Nathanson's MSTD extension theorem (together with refutation of the typographical difference-set interval `[-m + 1, m + 1]` and proof of the amended statement with `[-(m - 1), m - 1]`), the MDTS construction `A = [0, m] ∪ {p}`, the inductive sequence `method1Seq`, its arbitrary-shift generalization `method1GeneralSeq`, and Conway's concrete sequence `A₁`–`A₇` (`Table 2.5`) with super-tripling cardinality and diameter growth.
3. **Section 2.2 — Filling in Method 2 (`FillingInMethod2.lean`)**: The `P_n` property (`IsPnOn`), the Miller–Scheinerman–Orosz extension `millerSet`, explicit Lean-verified counterexamples (`M = {31, 42}` and `M = {31, 42, 53}` on the paper's `P₁₀` seed) showing that forbidding runs of `k + 1` missing elements is insufficient for `IsMSTD`, proof of the amended theorem under `NoMissingRun k`, the alternating sequence `method2Seq`, linear cardinality/diameter step theorems, and concrete verification of `A₁`–`A₇` (`Table 2.9`).
4. **Section 3 — Non-Filling in Method (`NonFillingInMethod.lean`)**: The non-filling-in condition (`IsNonFillingIn`), the explicit linear-growth sequence `nfiSeq` (`n = 8`, `m = 10`, `A₁`–`A₇` in `Table 3.1`), the general non-filling-in MSTD and MDTS interpolation theorems (`Theorem 3.2`), and the generalized slowest-growing construction `slowNfiSeq` (Section 3 Remark, `n = 7`, `m = 8`).
5. **Section 4 — Growth Rates (`GrowthRates.lean`)**: Verification of all rows of `Table 4.1` (*Minimal Method Growth Characteristics*) and formal cross-method comparison theorems.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Root umbrella | `Papers/arxiv_2509_00792.lean` | Re-exports all paper modules |
| Section 1 | `Papers/arxiv_2509_00792/Basic.lean` | `IsMSTD`, `IsMDTS`, `intDiam`, `isMSTD_intDilation_add`, `card_add_eq_card_sub_of_reflectAt`, `conwaySet`, `maricaSet`, `freimanPigarevSet` |
| Section 2.1 | `Papers/arxiv_2509_00792/FillingInMethod1.lean` | `nathanson_punctured_interval_sum_sub`, `IsMdimAP`, `nathanson_mstd_extension`, `mdts_interval_union_singleton`, `method1Seq_spec`, `method1GeneralSeq_spec`, `conwayMethod1Seq_table` |
| Section 2.2 | `Papers/arxiv_2509_00792/FillingInMethod2.lean` | `IsPnOn`, `millerSet`, `NoMissingRun`, `thm_2_7_literal_counterexample_mdts`, `miller_scheinerman_orosz_thm1_1`, `method2Seq_isMDTS_even`, `method2Seq_isMSTD_odd`, `card_add_sub_method2ExampleSeq_one_to_seven` |
| Section 3 | `Papers/arxiv_2509_00792/NonFillingInMethod.lean` | `IsNonFillingIn`, `nfiSeq`, `isNonFillingIn_nfiSeq`, `nfi_method2_theorem`, `nfi_mdts_interpolation`, `nfi_generalized_theorem`, `slowNfiSeq` |
| Section 4 | `Papers/arxiv_2509_00792/GrowthRates.lean` | `MethodGrowthCharacteristics`, `fillingInMethod1_growth_rates`, `fillingInMethod2_growth_rates`, `nonFillingInMethod_growth_rates`, `nonFillingInSlow_growth_rates`, `minimal_method_growth_characteristics`, `method_growth_comparison` |

## Building & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2509_00792
```
