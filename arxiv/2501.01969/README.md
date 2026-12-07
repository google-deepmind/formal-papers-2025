# Optimal Bounds for Dissatisfaction in Perpetual Voting (`arXiv:2501.01969`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal bounds for dissatisfaction in perpetual voting* by Alexander Kozachinskiy, Alexander Shen, and Tomasz Steifer (`arXiv:2501.01969`). Every compiled result in `main.tex` is formalized in `namespace Papers.arxiv_2501_01969` and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal bounds for dissatisfaction in perpetual voting*
- **Author(s)**: Alexander Kozachinskiy, Alexander Shen, Tomasz Steifer
- **Copyright**: Copyright © 2025 Alexander Kozachinskiy, Alexander Shen, Tomasz Steifer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01969 (`arXiv:2501.01969v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Opening observation (`main.tex:279-282`) | `Papers.arxiv_2501_01969.observation_lower_bound` | `LowerBounds.lean` |
| Theorem 1 (, `main.tex:284-287`) | `Papers.arxiv_2501_01969.thm_kolmogorov`, `thm_kolmogorov_tuple`, `thm_kolmogorov_all`, `thm_kolmogorov_tuple_all` | `KolmogorovBound.lean` |
| Remark 1 (`main.tex:291-293`) | `Papers.arxiv_2501_01969.remark_unknown_C_T`, `remark_unknown_C_T_tuple`, `remark_unknown_C_T_all`, `remark_unknown_C_T_tuple_all` | `AnytimeAndWitnesses.lean` |
| Proposition 1 (, `main.tex:296-310`) | `Papers.arxiv_2501_01969.prop_lower`, `prop_lower_rpow`, `prop_lower_bound_eq` | `LowerBounds.lean` |
| Theorem 2 (, `main.tex:315-319`, Section 3) | `Papers.arxiv_2501_01969.thm_combi`, `thm_combi_tuple`, `thm_combi_all` | `ExponentialWeights.lean` |
| Theorem 3 (, `main.tex:334-339`, Section 5) | `Papers.arxiv_2501_01969.thm_lower`, `thm_lower_approval`, `thm_lower_compassionate`, `isCompassionate_of_isPerpetualEquality` | `LowerBounds.lean` |
| Proposition 2 (, `main.tex:443-535`) | `Papers.arxiv_2501_01969.rom_gen` | `Romashchenko.lean` |
| Lemma 1 (, `main.tex:538-544`) | `Papers.arxiv_2501_01969.lemma_numbers` | `Defs.lean` |

## Module Architecture

- `Papers/arxiv_2501_01969.lean`: package entrypoint re-exporting all submodules.
- `Papers/arxiv_2501_01969/Defs.lean`: perpetual voting profiles (`Profile`), plays (`Play`), online Decision Maker and adaptive Adversary strategies (`DMStrategy`, `AdvStrategy`), dissatisfaction (`dissatisfaction`, `histDissatisfaction`), subset and tuple conflict numbers (`conflictNumber`, `tupleConflictNumber`), and Lemma 1 (`lemma_numbers`).
- `Papers/arxiv_2501_01969/LowerBounds.lean`: opening observation (`observation_lower_bound`), Proposition 1 (`prop_lower`, `prop_lower_rpow`), Approval Vote / Perpetual Equality / compassionate rules (`IsApprovalVote`, `IsPerpetualEquality`, `IsCompassionate`), Theorem 3 (`thm_lower`), and small-parameter boundary counterexamples.
- `Papers/arxiv_2501_01969/ExponentialWeights.lean`: Exponential Weights voting rule (`expWeightsStrategy`) and Theorem 2 (`thm_combi_tuple`, `thm_combi`, `thm_combi_all`) with explicit constant `20`.
- `Papers/arxiv_2501_01969/KolmogorovEncoding.lean`: plain and conditional Kolmogorov complexity (`K`, `Kcond`), `k`-dimensional binary-string parallelepipeds (`parallelepiped`), irregularity (`irregularity`), and self-delimiting encodings built on `CslibFrontier.Computability.Kolmogorov.*` and `CslibFrontier.Foundations.Data.Nat.*`.
- `Papers/arxiv_2501_01969/Romashchenko.lean`: Proposition 2 (`rom_gen`) proved directly via the typization counting argument and `CslibFrontier.Foundations.Computability.DistinctValues` (`Nat.nthDistinctValue`, `Partrec.nthDistinctValue`).
- `Papers/arxiv_2501_01969/GameDeterminacy.lean`: finite game determinacy (`tuple_game_determinacy`), minimax dissatisfaction `minTupleDissat`, monotonicity (`minTupleDissat_mono`), and the `T ↦ min T (C * N ^ k)` reduction (`minTupleDissat_le_min_T`).
- `Papers/arxiv_2501_01969/AdvEncoding.lean`: primitive recursive encodings of Adversary strategies (`AdvAssoc`, `isValidWinningAdv`), dummy-agent padding (`paddedDisapproving`), and conflict checks.
- `Papers/arxiv_2501_01969/SimDecoders.lean`: canonical Kolmogorov-simulation verifier (`isValidSimTrace`) and partial recursive decoders (`decSet`, `decIrr`) for bounding `C(Π^r)` and `i(Π^r)`.
- `Papers/arxiv_2501_01969/KolmogorovBound.lean`: tuple injectivity, non-termination (`not_exists_full_simTrace`), diverging round (`exists_diverging_round`), power-of-two bound (`minTupleDissat_pow2_bound`), and Theorem 1 (`thm_kolmogorov`, `thm_kolmogorov_tuple`, `thm_kolmogorov_all`, `thm_kolmogorov_tuple_all`).
- `Papers/arxiv_2501_01969/AnytimeAndWitnesses.lean`: Remark 1 (`remark_unknown_C_T`, `remark_unknown_C_T_tuple`, `remark_unknown_C_T_all`, `remark_unknown_C_T_tuple_all`) via nested doubling over `C` and `T`, plus concrete non-degenerate witnesses (`witness_isApprovalVote`, `witness_isPerpetualEquality_and_compassionate`, `witness_perpetual_voting_play`, `witness_thm_kolmogorov_params`, `witness_rom_gen_parallelepiped`).

## Upstream Libraries Reused

- **Mathlib**: finite sets and cardinalities (`Finset`, `Fintype.piFinset`), real logarithms and real powers (`Real.log`, `Real.rpow`), power-mean inequality (`Real.pow_arith_mean_le_arith_mean_pow`), exponential bounds (`Real.exp_one_lt_d9`, `Real.exp_one_gt_d9`), geometric sums (`geom_sum_eq`), natural-number logarithms (`Nat.log`, `Nat.clog`), and computability (`Primrec`, `Partrec`, `Nat.rfind`).
- **CslibFrontier**:
  - `CslibFrontier.Computability.Kolmogorov.{Basic,Partrec,ConditionalPartrec,SymmetryOfInformation,Incompressibility,SelfDelimiting,Uncomputability}`: universal decompressors `universal` and `condUniversal`, symmetry of information (`exists_abs_complexity_universal_pair_sub_le`), incompressibility (`encard_setOf_ecomplexity_lt`, `exists_mem_le_ecomplexity`), self-delimiting coding (`selfDelimitingCode`, `decodeSelfDelimiting`), and universal step execution (`primrec₂_universal_runFor`).
  - `CslibFrontier.Foundations.Computability.DistinctValues`: `Nat.nthDistinctValue`, `Partrec.nthDistinctValue`, and `Nat.exists_mem_nthDistinctValue_of_finite`.
  - `CslibFrontier.Foundations.Data.Nat.{BinarySize,Bits,Primrec}`: binary size/bit bounds and primitive recursive bit folding.

## Formalization Notes

- **Small-parameter boundary in Theorem 1 and Remark 1 (`main.tex:284-287`, `main.tex:291-293`, `arXiv:2501.01969`)**: The statement of Theorem 1 uses the factor $(\ln N \cdot \ln C)^W$ for arbitrary $N, T, C$ without an explicit lower bound on $\ln N \cdot \ln C$. Whenever $N \ge 1$, $C \ge 1$, and $\ln N \cdot \ln C < 1$ (for instance $N = 1$, $C = 1$, or $N = C = 2$), every exponent $W > 0$ satisfies $(\ln N \cdot \ln C)^W < 1$, so at $T = C$ the literal bound $T^{1 - 1/k} C^{1/k} (\ln N \cdot \ln C)^W = C (\ln N \cdot \ln C)^W < C$ cannot be guaranteed when agent $0$ disapproves all options in every round. This boundary failure is proved under standard Lean axioms in `Papers.arxiv_2501_01969.thm_kolmogorov_small_counterexample` and concretely at $N = C = T = 2$ in `Papers.arxiv_2501_01969.thm_kolmogorov_two_counterexample`. Accordingly, `thm_kolmogorov`, `thm_kolmogorov_tuple`, `remark_unknown_C_T`, and `remark_unknown_C_T_tuple` state the literal $(\ln N \cdot \ln C)^W$ bound under the sharp domain hypothesis `1 < Real.log N * Real.log C`, while `thm_kolmogorov_all`, `thm_kolmogorov_tuple_all`, `remark_unknown_C_T_all`, and `remark_unknown_C_T_tuple_all` establish the smoothed-logarithm bound with $(\ln(N + 2) \cdot \ln(C + 2))^W$ unconditionally for all `N, T, C : ℕ`.
- **Single-agent boundary in Theorem 2 (`main.tex:315-319`, `arXiv:2501.01969`)**: The asymptotic expression $O(T^{1 - 1/(k+1)} (C k \ln N)^{1/(k+1)})$ vanishes identically at $N = 1$ since $\ln 1 = 0$, whereas a single agent disapproving all options at $T = C = 1$ necessarily incurs dissatisfaction $1$. This is verified under standard Lean axioms in `Papers.arxiv_2501_01969.thm_combi_one_agent_counterexample`. Accordingly, `thm_combi` and `thm_combi_tuple` hold for all `k ≥ 1` and `N ≥ 2` (with explicit constant `20`), and `thm_combi_all` covers all `N ≥ 1` with `Real.log (N + 1)`.
