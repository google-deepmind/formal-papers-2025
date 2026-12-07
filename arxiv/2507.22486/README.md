# Deterministic Longest Common Subsequence Approximation in Near-Linear Time (`arXiv:2507.22486`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the deterministic near-linear-time longest common subsequence (LCS) approximation algorithms and data structures from Itai Boneh, Shay Golan, and Matan Kraus, *Deterministic Longest Common Subsequence Approximation in Near-Linear Time* (`arXiv:2507.22486v1`).

All declarations live under `namespace Papers.arxiv_2507_22486` and are verified with zero `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Deterministic Longest Common Subsequence Approximation in Near-Linear Time*
- **Author(s)**: Itai Boneh, Shay Golan, Matan Kraus
- **Copyright**: Copyright (c) 2025 Itai Boneh, Shay Golan, Matan Kraus (the staged arXiv TeX source retains the unedited LIPIcs template line `\Copyright{Jane Open Access and Joan R. Public}`).
- **Source**: https://arxiv.org/abs/2507.22486v1 (`arXiv:2507.22486v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Implementation Notes

- **Unconditional results:** Every combinatorial definition (`Match`, `BestMatch`, `Project`, `Exclude`, `RF`, frequency buckets, order induced by a repetition-free sequence, `LIS_π`, `LDS_π`), Lemma 2 (`lem:ES`, Erdős–Szekeres), static `O(m log m)` patience-sorting LIS/LDS with exact traceback, Appendix A Lemma (`lem:occ-ds`, dynamic symbol-occurrences data structure `OccIndex` built on subtree-size-augmented AVL trees and realized via `Cslib.DataStructure.StateTransitionSpec` and `Bound`), Algorithm 1 (`Approx-LCS`, `alg:warmup`), Claim 1 (`lem:notbadexists`), the `4 n^{4/5}` approximation guarantee, Algorithm 2 (`Better-Approx-LCS`, `alg:better`), Lemma 3 (`lem:goodf`), Claim 2 (`lem:notbadexists_better`), the `O(n^{3/4} log n)` and unit-constant `n^{3/4} log₂ n` approximation guarantees, and all near-linear-time balanced-tree / `OccIndex` subroutines are proved unconditionally under standard Lean axioms.
- **External dynamic LIS citation (Lemma 1, `lem:dynamic-lis`, `[GJ21]`):** The paper cites Gawrychowski and Janczewski (STOC 2021, Theorem 1) for a fully dynamic `2`-approximate LIS data structure with `Õ(1)` worst-case update time and `O(k)` witness reporting. Because that STOC 2021 data structure is not formalized in upstream libraries and no custom axioms are introduced, the timed peeling algorithms (`approxLCSTimed`, `betterApproxLCSTimed`, `mainApproxLCSTimed`) are parameterized over the explicit `DynamicLDS` data-structure interface. We provide an unconditional concrete inhabitant `patienceDynamicLDS` (`O(m log m)` initialization/deletion, `O(|τ| + 1)` witness reporting), yielding unconditional correctness and approximation for `mainApproxLCSTimed_patience_spec`, and prove Theorem 1 (`thm:main`, `thm_main_of_polylog_dynamicLDS`) as the exact `Õ(n)` (`O(n · (log₂(n + 1) + 1)^{d + 2})`) time-complexity reduction to any `DynamicLDS` satisfying polylogarithmic initialization and deletion bounds.
- **Proof-step details:** In Claim 1 (`lem:notbadexists`, `main.tex:555-559`), summing the exact arithmetic progression over `z = ⌈4 n^{1/5 + t}⌉` steps proves the stated `n^t / 4` threshold cleanly. In Claim 2 (`lem:notbadexists_better`, `main.tex:700-704`), choosing integer `z = ⌊25 n^{1/4}⌋` gives `|D_j| ≥ n^{3/4} / (8 f)` for all `j ≤ z` and `|x^z| < 0` for all `n ≥ 2`. Since `Better-Approx-LCS` directly achieves `|LCS(x, y)| / (max(200, log₂ n) · n^{3/4})` for all `n ≥ 2` — and therefore the literal unit-constant `|LCS(x, y)| / (n^{3/4} log₂ n)` bound of Theorem 1 (`thm:main`) for all `n ≥ 2^{200}` — `mainApproxLCS` / `mainApproxLCSTimed` runs exact bottom-up DP (`exactLCSTimed`) for the bounded range `n < 2^{200}` (constant overhead) and `betterApproxLCSTimed` for `n ≥ 2^{200}`.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating definitions:

- `CslibFrontier.Algorithms.Lean.EditDistance.LCS`: `lcsLength`, `lcs`, `lcs_spec`, `length_le_lcsLength`, `lcsLength_le_left`, `lcsLength_le_right`.
- `CslibFrontier.Foundations.Combinatorics.ErdosSzekeres`: `exists_strictMonoOn_or_strictAntiOn_of_mul_lt` (used to prove Lemma 2, `lem:ES`).
- `CslibFrontier.Foundations.Data.List.EraseDups`: `List.eraseDups_sublist`, `List.nodup_eraseDups`, `List.toFinset_eraseDups`, `List.length_eraseDups` (for `RF(x)`).
- `Cslib.Algorithms.Lean.TimeM`: operation-count monad `TimeM ℕ`.
- `CslibFrontier.DataStructure.AVLTree.Erase`: `AVLTree`, `Valid`, `valid_insert`, `valid_erase`, `Valid.cachedHeight_le_two_mul_log`, `card_elements`.
- `CslibFrontier.DataStructure.StateTransition.{Resource,StepFunction}`: `StateTransitionSpec`, `StateTransitionImpl`, `Bound`, `Execution.ofStep`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_22486/Defs.lean` | `matchCount`, `bestMatch` (`lem:BestMatch`), `project`, `exclude`, `rf`, `freqInRange`, `freqAtLeast`, `orderBy`, `lisLengthBy`, `ldsLengthBy`, and `erdos_szekeres_orderBy` (Lemma 2, `lem:ES`) |
| `Papers/arxiv_2507_22486/PatienceLIS.lean` | Deterministic `O(m log(m + 1))` patience-sorting LIS/LDS (`patienceLISTimed`, `patienceLISPairsTimed`, `patienceLISBy`, `patienceLDSBy`) |
| `Papers/arxiv_2507_22486/AugAVLTree.lean` | Height- and subtree-size-augmented key-value AVL tree (`AugAVLTree`) inheriting height bounds from `Cslib.DataStructure.AVLTree` |
| `Papers/arxiv_2507_22486/OccDS.lean` | Appendix A `OccIndex` (`lem:occ-ds`: `initTimed`, `occTimed`, `deleteTimed`) and `StateTransitionSpec`/`Bound` realization (`occSpec`, `occImpl`, `occBound`) |
| `Papers/arxiv_2507_22486/Warmup.lean` | Section 3 `approxLCSWith`, `approxLCS` (Algorithm 1, `alg:warmup`), `peelTrace_disjoint_and_bounds`, `exists_good_iteration_warmup` (Claim 1, `lem:notbadexists`), and `approxLCSWith_approx` / `approxLCS_approx` (`4 n^{4/5}`) |
| `Papers/arxiv_2507_22486/MainAlgorithm.lean` | Section 4 `exists_good_freq_bucket` (Lemma 3, `lem:goodf`), `betterApproxLCSWith`, `betterApproxLCS` (Algorithm 2, `alg:better`), `exists_good_iteration_better` (Claim 2, `lem:notbadexists_better`), `betterApproxLCSWith_approx`, and `mainApproxLCS_approx` |
| `Papers/arxiv_2507_22486/TimedSubroutines.lean` | `O(m log(m + 1))` balanced-tree and `OccIndex` routines (`bestMatchTimed`, `rfTimed`, `filterFreqAtLeastTimed`, `lisByTimed`, `ldsByTimed`, `lisByOccTimed`, `foldl_eraseIdx_reverse_occ`) |
| `Papers/arxiv_2507_22486/TimedAnalysis.lean` | `DynamicLDS` (Lemma 1, `lem:dynamic-lis`), `patienceDynamicLDS`, `approxLCSTimed`, `betterApproxLCSTimed`, `exactLCSTimed`, `mainApproxLCSTimed`, `thm_main_of_polylog_dynamicLDS` (Theorem 1, `thm:main`), `mainApproxLCSTimed_patience_spec`, and `nonvacuity_witness` |
| `Papers/arxiv_2507_22486.lean` | Root umbrella re-exporting all submodules |

## Paper-to-Lean Map

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_22486` |
| :--- | :--- |
| Definition `Match(x, y, σ)` (`main.tex:244-245`) | `matchCount` |
| Definition `BestMatch(x, y)` (`lem:BestMatch`, `main.tex:247-250`) | `bestMatch`, `bestMatch_sublist_left`, `bestMatch_sublist_right`, `matchCount_le_length_bestMatch`, `bestMatchTimed`, `bestMatchTimed_spec` |
| Static `O(m log m)` LIS/LDS (`main.tex:264`) | `patienceLISTimed`, `patienceLIS_spec`, `patienceLISTimed_time_le`, `lisByTimed_spec`, `ldsByTimed_spec` |
| Lemma 1 (`lem:dynamic-lis`, `main.tex:268-271`) | `DynamicLDS` (interface), `patienceDynamicLDS` (unconditional inhabitant) |
| Lemma 2 (`lem:ES`, `main.tex:292-296`) | `erdos_szekeres_list`, `erdos_szekeres_orderBy` |
| Algorithm 1 (`alg:warmup`, `main.tex:350-370`) | `approxLCSWith`, `approxLCS`, `approxLCSWith_correct`, `approxLCSWith_approx`, `approxLCS_approx_div`, `approxLCSTimed`, `approxLCSTimed_spec` |
| Lemma (`lem:occ-ds`) & Appendix A (`main.tex:383-393, 724-740`) | `OccIndex`, `OccIndex.initTimed_spec`, `OccIndex.occTimed_spec`, `OccIndex.deleteTimed_spec`, `occSpec`, `occImpl`, `occBound` |
| Claim 1 (`lem:notbadexists`, `main.tex:531-560`) | `exists_good_iteration_warmup` |
| Algorithm 2 (`alg:better`, `main.tex:569-582`) | `betterApproxLCSWith`, `betterApproxLCS`, `betterApproxLCSWith_correct`, `betterApproxLCSWith_approx`, `betterApproxLCSWith_approx_large`, `betterApproxLCSTimed`, `betterApproxLCSTimed_spec` |
| Lemma 3 (`lem:goodf`, `main.tex:610-626`) | `exists_good_freq_bucket` |
| Claim 2 (`lem:notbadexists_better`, `main.tex:676-705`) | `exists_good_iteration_better` |
| Theorem 1 (`thm:main`, `main.tex:214-216`) | `mainApproxLCS_correct`, `mainApproxLCS_approx`, `mainApproxLCSTimed_patience_spec`, `thm_main_of_polylog_dynamicLDS` |
| Joint non-vacuity witness | `nonvacuity_witness` |
