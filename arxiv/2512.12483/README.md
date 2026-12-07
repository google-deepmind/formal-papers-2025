# Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers (`arXiv:2512.12483`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, probability formulas, optimizer
update equations, and cryptographic scaling calculations in Lily Erickson,
*Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers* (`arXiv:2512.12483`).

## Source & Attribution

- **Title**: *Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers*
- **Author(s)**: Lily Erickson
- **Copyright**: Copyright © 2025 Lily Erickson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12483 (`arXiv:2512.12483`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`main.tex`, `arXiv:2512.12483`) is primarily an
empirical machine-learning and cryptography study evaluating a 784M-parameter Cross-Axis
Transformer on `secp256r1` keypairs (Sections 2–3), accompanied by analytical formulas and
cycle-complexity scaling tables in Sections 1, 2, 4, 5, and 6. The experimental training runs and
loss plots in Sections 2–3 are empirical observations rather than mathematical theorems; every
mathematical identity, optimizer equation, probability model, and quantitative scaling calculation
presented in `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Several quantitative formulas and table calculations in the source manuscript (the population
inversion formula in Section 5.1, keyspace and cycle products in Table 4, the square-root scaling
and `100`-keypair comparison in Table 6 and Section 6, and the multi-target compromise
probabilities in Table 7 and Section 6) do not hold literally as written under the paper's own
definitions; each discrepancy is formally established by a theorem under standard Lean axioms
alongside its repaired bound or formula (see `## Formalization Notes`).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_12483/Defs.lean` | `secp256r1` keyspace (`256 ^ 32`), NIST 128-bit resistance (`2 ^ 128`), and Tables 2–4 CPU-cycle constants and exact arithmetic identities. |
| `Papers/arxiv_2512_12483/OptimizerAndModulo.lean` | Section 1 Euclidean remainder wrap-around (`a % n = a - n * ⌊a / n⌋`), rainbow-table zettabyte bounds, Section 2.2 uniform byte guessing (`1 / 256`), and Section 2.3 AdamW Equation (1) and `β₁ = 0` momentum-free reduction. |
| `Papers/arxiv_2512_12483/BirthdayAndMultiTarget.lean` | Section 5.1 exact finite-set birthday collision probability, exponential lower bound (`1 - exp(-n(n - 1) / 730)`), Table 5 intervals, `√(2 ln 2)` constant bounds, multi-target compromise probability `1 - (1 - m / a) ^ n`, and inversion refutation and repair. |
| `Papers/arxiv_2512_12483/ScalingAnalysis.lean` | Section 4–6 verification of Tables 2–3 and Cross-Axis Attention savings, plus formal refutations and repaired bounds for Tables 4, 6, 7, and Section 6. |
| `Papers/arxiv_2512_12483.lean` | Top-level public re-export umbrella for `Papers.arxiv_2512_12483`. |

## Source Correspondence

| Source location (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2512_12483` | Status |
| :--- | :--- | :--- |
| §1 (`main.tex:75-77`), remainder `r = a % n = a - n * ⌊a / n⌋` and wrap-around | `intRemainder`, `intRemainder_eq_emod`, `intRemainder_eq_sub_mul_floor`, `intRemainder_mem_range`, `intRemainder_add_mul`, `intRemainder_not_injective` | Formalized |
| §1 (`main.tex:100`), 32-byte keyspace & `~7.41 * 10^57 ZB` rainbow table | `secp256r1_keyspace_card`, `rainbowTableTotalBytes_eq_two_pow`, `rainbowTable_zettabytes_bounds` | Formalized |
| §2.2 (`main.tex:140`), random byte guessing `1 / 256 ≈ 0.0039` | `uniformByteGuessProb`, `uniformByteGuessProb_eq`, `uniformByteGuessProb_bounds`, `uniformFullKeyGuessProb_eq` | Formalized |
| §2.2–2.3 (`main.tex:130-148`), Equation (1) AdamW & `β₁ = 0` reduction | `adamWDenom`, `adamWStep`, `adamWNoMomentumStep`, `adamW_denom_pos`, `adamWStep_beta1_zero`, `adamWNoMomentumStep_zero_grad`, `adamWNoMomentumStep_step_abs_le_div_eps`, `adamWNoMomentumStep_step_abs_lt`, `adamWNoMomentumStep_descent_direction`, `adamWStep_momentum_reversal`, `adamWStep_momentum_reversal_witness`, `adamWNoMomentumStep_descent_witness` | Formalized |
| §4 Table 2 (`main.tex:248-268`), keypair generation CPU cycles | `cyclesPerFieldMult_eq`, `cyclesPerFieldSqr_eq`, `multCyclesPerKeypair_eq`, `sqrCyclesPerKeypair_eq`, `totalKeygenCycles_eq`, `table2_cycle_bounds` | Formalized |
| §4 Table 3 (`main.tex:273-294`), CAT & LLaMA-3 405B memorization cycles | `bf16MemMultiplier_eq`, `catCyclesPerKeypair_eq`, `llamaCyclesPerKeypair_eq`, `table3_cycle_bounds` | Formalized |
| §5 Table 4 (`main.tex:307-325`), NIST resistance & full-keyspace totals | `nistSecurityOps_bounds`, `table4_nist_cycles_discrepancy`, `table4_keyspace_discrepancy`, `table4_full_keyspace_cycles_bounds` | Formalized (with notes) |
| §5.1 (`main.tex:336`, `359`), Table 5 (`main.tex:338-353`), Birthday Paradox | `birthdayExactProb`, `birthdayApproxProb`, `birthdayFiftyThreshold`, `exactFiftyThreshold`, `card_nonInjective_fun_eq`, `birthdayExactProb_eq_nonInjective_ratio`, `birthdayExactProb_eq_one_sub_prod`, `birthdayApproxProb_le_birthdayExactProb`, `birthdayApproxProb_365_eq`, `sqrt_two_mul_log_two_bounds`, `birthdayApproxProb_ge_half_iff`, `birthdayExactProb_ge_half_of_threshold`, `birthday_table5_n2`, `birthday_table5_n5`, `birthday_table5_n10`, `birthday_table5_n25` | Formalized |
| §5.1 (`main.tex:382`), Cross-Axis Attention FLOP savings (`33.25%`) | `cat_attention_savings_bounds` | Formalized |
| §5.1 (`main.tex:393`), multi-target solve probability `p = 1 - (1 - m / a) ^ n` | `multiTargetSolveProb`, `multiTargetSolveProbReal`, `card_hit_fun_eq`, `multiTargetSolveProb_eq_uniform_hit_prob`, `multiTargetSolveProb_mem_Icc`, `multiTargetSolveProb_mem_Ioo`, `multiTargetSolveProb_mono_m`, `multiTargetSolveProb_mono_n`, `multiTargetSolveProb_le_union_bound`, `one_sub_exp_le_multiTargetSolveProb`, `multiTarget_half_product_lower_bound` | Formalized |
| §5.1 (`main.tex:392`), target population formula `n = ln(p) / ln(1 - m / a)` | `paperTargetPopFormula`, `repairedTargetPopFormula`, `paperTargetPopFormula_eval_eq_one_sub`, `paperTargetPopFormula_ne_inverse`, `paperTargetPopFormula_strictAnti_p`, `paperTargetPopFormula_counterexample`, `multiTargetSolveProbReal_eq_iff`, `multiTargetSolveProb_ge_iff_repaired`, `repairedTargetPopFormula_pos`, `repairedTargetPopFormula_strictMono_p` | Repaired (see notes) |
| §5.1 Table 6 & §6 (`main.tex:363-380`, `402`), `50%` cycle scaling & `100`-keypair claim | `sqrt_total_cycles_lt_sqrt_keys_mul_cycles`, `single_target_half_cycles_refutes_100`, `multi_target_half_cycles_refutes_100`, `multi_target_half_cycles_witness` | Refuted (see notes) |
| §6 (`main.tex:404`, `414-433`), Table 7 practical breakpoints & compressed storage | `table7YearlyAuthPop`, `compressedTrillionBytes`, `compressedTrillionBits`, `table7_population_product_refutation`, `table7_quintillion_prob_refutation`, `section6_sextillion_prob_refutation`, `section6_trillion_storage_exact` | Refuted (see notes) |

## Formalization Notes

1. **Population-inversion complement typo in Section 5.1 (`main.tex:392`, `arXiv:2512.12483`):**
   To invert `p = 1 - (1 - m / a) ^ n` (`main.tex:393`) for `n`, the preprint writes
   `n = ln(p) / ln(1 - m / a)` (`main.tex:392`). Substituting that expression back into
   `1 - (1 - m / a) ^ n` yields `1 - p` rather than `p`, making `n` strictly decreasing in `p`
   (`Papers.arxiv_2512_12483.paperTargetPopFormula_eval_eq_one_sub`,
   `Papers.arxiv_2512_12483.paperTargetPopFormula_ne_inverse`,
   `Papers.arxiv_2512_12483.paperTargetPopFormula_strictAnti_p`, and the concrete witness
   `Papers.arxiv_2512_12483.paperTargetPopFormula_counterexample` at `a = 4`, `m = 1`,
   `p = 3 / 4`). The sharp repaired inverse is `n = ln(1 - p) / ln(1 - m / a)`, proved equivalent
   to `main.tex:393` in `Papers.arxiv_2512_12483.multiTargetSolveProbReal_eq_iff` and
   `Papers.arxiv_2512_12483.multiTargetSolveProb_ge_iff_repaired`.

2. **Arithmetic discrepancies in Table 4 (`main.tex:317-322`, `arXiv:2512.12483`):**
   Table 4 prints `256 ^ 32 = 1.57 * 10 ^ 77` (`main.tex:319`, omitting the leading `1` of
   `1.1579... * 10 ^ 77`) and `3.4 * 10 ^ 38 * 1169 = 3.4 * 10 ^ 41` (`main.tex:317`,
   `main.tex:374`, effectively multiplying by `1000` instead of `1169`). Exact bounds are
   established in `Papers.arxiv_2512_12483.table4_keyspace_discrepancy`
   (`1.157 * 10 ^ 77 < 256 ^ 32 < 1.158 * 10 ^ 77`),
   `Papers.arxiv_2512_12483.table4_nist_cycles_discrepancy`
   (`3.97 * 10 ^ 41 < 2 ^ 128 * 1169 < 3.98 * 10 ^ 41`), and
   `Papers.arxiv_2512_12483.table4_full_keyspace_cycles_bounds`. In addition, Table 2
   (`main.tex:264`) labels `1408 * 501 = 705,408 ≈ 7.05 * 10 ^ 5` as "Add Cycles per Keypair",
   whereas the value is the squaring cycle product (`fieldSqrsPerKeypair * cyclesPerFieldSqr`);
   Table 4 (`main.tex:321`) prints `4.75 * 10 ^ 6` in the CAT memorization product expression
   while computing with `6.84 * 10 ^ 9`.

3. **Square-root-of-cycles scaling in Table 6 and Section 6 (`main.tex:376-377`, `main.tex:402`,
   `arXiv:2512.12483`):**
   Table 6 applies `1.17 * √(·)` directly to total full-keyspace *CPU cycles* `a * c` rather than
   to the keyspace cardinality `a` before multiplying by per-keypair cost `c`, underestimating the
   cost of memorizing `√a` keys by a factor of `√c`
   (`Papers.arxiv_2512_12483.sqrt_total_cycles_lt_sqrt_keys_mul_cycles`). Consequently, the
   Section 6 conclusion (`main.tex:402`) that a CAT model could compromise `50%` of private keys
   with the work of `100` traditional breaks does not hold: `50%` single-target compromise
   requires `> 10 ^ 44` times `nistResistanceCycles`
   (`Papers.arxiv_2512_12483.single_target_half_cycles_refutes_100`), and even a balanced
   `m = n` multi-target attack achieving `50%` hit probability requires `> 4 * 10 ^ 6` times
   `nistResistanceCycles` (`Papers.arxiv_2512_12483.multi_target_half_cycles_refutes_100`).

4. **Table 7 and Section 6 practical breakpoints and storage arithmetic (`main.tex:404`,
   `main.tex:423-433`, `arXiv:2512.12483`):**
   Table 7 (`main.tex:423`) writes `200,000 * 365 * 500 = 7.3 * 10 ^ 7`, omitting the factor of
   `500` (`Papers.arxiv_2512_12483.table7_population_product_refutation`; the product is
   `3.65 * 10 ^ 10`). Under the paper's own formula `p = 1 - (1 - m / a) ^ n` (`main.tex:393`)
   with `a = 256 ^ 32`, neither `m = 10 ^ 18` nor `m = 10 ^ 21` reaches the stated `0.00024%`
   (`main.tex:426`) or `0.14%` (`main.tex:433`): by the union bound
   `multiTargetSolveProb a m n ≤ n * (m / a)`, the true probabilities are strictly below
   `10 ^ (-48)` and `10 ^ (-45)` respectively, even at `n = 3.65 * 10 ^ 10`
   (`Papers.arxiv_2512_12483.table7_quintillion_prob_refutation`,
   `Papers.arxiv_2512_12483.section6_sextillion_prob_refutation`). Similarly, for `10 ^ 12`
   compressed `(33 + 32)`-byte keypairs (`main.tex:404`), the exact size is `65 * 10 ^ 12` bytes
   (`65` TB, or `5.2 * 10 ^ 14` bits;
   `Papers.arxiv_2512_12483.section6_trillion_storage_exact`).

## Verification

Verified with:

```bash
lake build
lake exe module-system Papers.arxiv_2512_12483
lake exe axioms --module Papers.arxiv_2512_12483
lake exe runLinter --no-build
```
