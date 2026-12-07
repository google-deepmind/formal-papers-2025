# Formalization: *A Min-Entropy Approach to Multi-Party Communication Lower Bounds* (`lipics-ccc-2025-33`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2025.33`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo Wang, Guangxu Yang, and Jiapeng Zhang, *"A Min-Entropy Approach to Multi-Party Communication Lower Bounds"*, LIPIcs CCC 2025 (`10.4230/LIPIcs.CCC.2025.33`).

## Source & Attribution

- **Title**: *A Min-Entropy Approach to Multi-Party Communication Lower Bounds*
- **Author(s)**: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo Wang, Guangxu Yang, and Jiapeng Zhang
- **Copyright**: Copyright © 2025 Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo Wang, Guangxu Yang, and Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2025-33`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33; LIPIcs CCC 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/lipics-ccc-2025-33.lean`: Umbrella export module.
- `Papers/lipics-ccc-2025-33/Defs.lean`: Core definitions (min-entropy, density deficiency, `γ`-blockwise density, structured rectangles, Set Intersection hardness distributions, `TPJ` tree/evaluation and `ReverseRoundTree`, `CHAININD` promise/target/distributions and `OneWayTree`).
- `Papers/lipics-ccc-2025-33/Prelims.lean`: Pinsker's inequality (`Lemma 1`), density-restoring partition (`Lemma 13`), partition log bound (`Proposition 14`), dense product intersection bound (`Lemma 15`), and protocol rectangle property (`Fact 23`).
- `Papers/lipics-ccc-2025-33/SetIntersectionTree.lean`: Recursive Set Intersection decomposition-and-sampling tree (`Algorithm 1`), `Lemma 17` (`bad` structured rectangle probability bound), and `Lemma 18` (`good` rectangle accuracy bound).
- `Papers/lipics-ccc-2025-33/SetIntersectionLower.lean`: `Theorem 16` (`hardnessDist1` deterministic & randomized lower bounds), `Lemma 19`, and `Lemma 20`.
- `Papers/lipics-ccc-2025-33/SetIntersectionProtocol.lean`: Explicit Set Intersection sampling protocol (`Theorem 21`) and exact probability/cost lemmas.
- `Papers/lipics-ccc-2025-33/SetIntersectionUpper.lean`: Proofs of `Theorem 21` (Bernoulli & general distributions), `Theorem 3` (lower and upper bounds), and `setInterParams_nondegenerate_witness`.
- `Papers/lipics-ccc-2025-33/TreePointerJumping.lean`: Complete from-scratch proof of `Theorem 5` (`TPJ_{k,t}` deterministic and randomized lower bounds `Ω(t / k)`) and `tpj_nondegenerate_witness`.
- `Papers/lipics-ccc-2025-33/ChainedIndexDS.lean`: `Algorithm 2` (`DS`), `Lemma 24` (loop invariant), `Definition 25` (`avgFixedSize`), per-round bit counts (`treePartyBits`), and exact `χ_k` child-density step (`chiNextDensity`).
- `Papers/lipics-ccc-2025-33/ChainedIndexLower.lean`: `Claim 30` / `Claim 33`, `Remark 27`, `Lemma 28`, `Lemma 29`, `Lemma 26`, and Hamming-weight Rademacher tail bound (`card_badX_div_le`).
- `Papers/lipics-ccc-2025-33/ChainedIndexTheorem.lean`: `base2_tail_sum_gt_one`, `Claim 32`, `Lemma 31`, `Theorem 22`, `Theorem 7` (depth-based `P.depth ≤ R`), and `chainedIndex_nondegenerate_witness`.

## Formalization Notes

1. **Tree Pointer Jumping transition phrasing (`paper.md:94`, §1.1.2):** The display for `g_φ(v)` writes "if `v` is not an internal node" in the first branch where "if `v` is an internal node" (and not a leaf) is intended; `tpjNode` and `tpjEval` formalize the intended transition down the `k`-level `t`-ary tree.
2. **Natural-log vs. base-2 in `Remark 27` (`paper.md:703`, §4.1):** The proof text writes `log(1 + x) ≤ x` (which holds for natural logarithm `ln`), whereas the endpoint inequality `log₂(1 + ((1 - 2ε)/(1 + 2ε))^{1/k}) ≤ 1 - 2ε/k` holds directly in base 2 (`remark_27_gamma_bound`).
3. **Natural-log vs. base-2 in `Claim 32` & `Lemma 31` (`paper.md:799,804,844`, §4.2):** Equations (5) and (6) use base-2 logarithms, while Equation (7) cites `∫₀¹ log(1/(1-x)) dx = 1` (true for `ln`; in base 2 the sharp bound is `(Real.log 2)⁻¹ ≈ 1.4427 > 1`). `base2_tail_sum_gt_one` exhibits an explicit `m = 8` uniform distribution (`p_j = 1/8`) strictly exceeding `1` in base 2. Accordingly, `claim_32_avg_fixed_le` and `lemma_31_sum_avg_fixed_le` formalize the sharp base-2 density-increment factor `(1 + (Real.log 2)⁻¹) / (1 - γ)` in place of `2 / (1 - γ)`. Because `1 + (Real.log 2)⁻¹ < 3 ≤ 4`, Equation (9) and **Theorem 22** hold verbatim with the paper's exact constants `max{(1/32) ε² n / k, (1/8) ε √n}`.
4. **Talking-party parameter in `Lemma 26` and `Theorem 22` (`paper.md:692,899–910`, §4.1 & §4.3):** To avoid any `k'` silent-party reduction gap in Case 2 of Theorem 22, `lemma_26_acc_le_avg_fixed` is proved directly with `m = max 1 (talkingParties P).card` in the threshold on `γ`, yielding `∑ C_t ≥ ε² n / (3 m)`, which combines immediately with `m ≤ k` and `m ≤ ∑ C_t` to give both `(1/32) ε² n / k` and `(1/8) ε √n`.
5. **Proof of `Theorem 5` (`paper.md:111`, §1.1.2):** The source paper omits the proof of Theorem 5 and refers to [33]; this formalization proves `theorem_5_tpj_lower_bound` and `theorem_5_tpj_lower_bound_randomized` completely from first principles on standard Lean axioms.
6. **Total depth vs. signature sum in `Theorem 7` (`paper.md:127`, §1.1.3):** **Theorem 7** (`theorem_7_chained_index_randomized`) is formalized under total protocol tree depth `P.depth ≤ R` rather than signature sum `∑ C_t ≤ R`, using the path-averaged per-round bit counts `treePartyBits` and exact `χ_k` child-density weighting so every protocol of total depth `R` satisfies `R ≥ max{(1/4608) n / k, (1/96) √n}`.

## Coverage

| Source Claim | Location | Lean Name | Module | Axiom Scope | Fidelity | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 | `paper.md:44` | `pinsker_inequality` | `Prelims.lean` | Standard Lean axioms | Exact | Via `PaperLib` `two_mul_pmfTV_sq_le_pmfKL` |
| Theorem 2 | `paper.md:75` | — | — | — | Cited prior work | [7] Bauer–Farshim–Mazaheri background |
| Theorem 3 (lower) | `paper.md:83` | `theorem_3_set_intersection_lower`, `theorem_3_set_intersection_rand_lower` | `SetIntersectionUpper.lean` | Standard Lean axioms | Exact | Deterministic & randomized under `SetInterParams` |
| Theorem 3 (upper) | `paper.md:86` | `theorem_3_set_intersection_upper` | `SetIntersectionUpper.lean` | Standard Lean axioms | Exact | Explicit `O(k log N · N^{∑ α_i - max α_i})` protocol |
| Theorem 4 | `paper.md:105` | — | — | — | Cited prior work | [16] Chakrabarti–Cormode–McGregor background |
| Theorem 5 | `paper.md:109` | `theorem_5_tpj_lower_bound`, `theorem_5_tpj_lower_bound_randomized` | `TreePointerJumping.lean` | Standard Lean axioms | Exact | Complete proof from scratch |
| Theorem 6 | `paper.md:123` | — | — | — | Cited prior work | [21] Cormode–Dark–Konrad background |
| Theorem 7 | `paper.md:127` | `theorem_7_chained_index_randomized` | `ChainedIndexTheorem.lean` | Standard Lean axioms | Exact | Randomized `Ω(n/k + √n)` lower bound under `P.depth ≤ R` |
| Definition 8 | `paper.md:140` | `StructuredRectangle` | `Defs.lean` | Standard Lean axioms | Exact | Structured rectangle structure |
| Definition 9 | `paper.md:222` | `minEntropy` | `Defs.lean` | Standard Lean axioms | Exact | Via `Cslib.Probability.PMF.minEntropy` |
| Definition 10 | `paper.md:230` | `densityFn` | `Defs.lean` | Standard Lean axioms | Exact | Min-entropy deficiency |
| Definition 11 | `paper.md:240` | `kSideDensity` | `Defs.lean` | Standard Lean axioms | Exact | Sum of per-party deficiencies |
| Definition 12 | `paper.md:248` | `IsBlockwiseDense` | `Defs.lean` | Standard Lean axioms | Exact | Via `PaperLib` `IsGammaDense` |
| Lemma 13 / Lemma 34 | `paper.md:254, 978` | `density_restoring_partition` | `Prelims.lean` | Standard Lean axioms | Exact | Via `PaperLib` `exists_densityRestoringPartition` |
| Proposition 14 | `paper.md:269` | `prop_14_partition_log_bound` | `Prelims.lean` | Standard Lean axioms | Exact | Partition log lower bound |
| Lemma 15 | `paper.md:277` | `lemma_15_dense_prod_inter_bound` | `Prelims.lean` | Standard Lean axioms | Exact | Dense coordinate intersection bound |
| Theorem 16 | `paper.md:301` | `theorem_16_dist1_lower_bound`, `theorem_16_dist1_rand_lower_bound` | `SetIntersectionLower.lean` | Standard Lean axioms | Exact | Distribution 1 lower bound |
| Lemma 17 | `paper.md:363` | `lemma_17_bad_rect_prob_le` | `SetIntersectionTree.lean` | Standard Lean axioms | Exact | Bad structured rectangle probability ≤ 0.05 |
| Lemma 18 | `paper.md:367` | `lemma_18_good_rect_acc_le` | `SetIntersectionTree.lean` | Standard Lean axioms | Exact | Good structured rectangle accuracy ≤ 0.05 |
| Lemma 19 | `paper.md:468` | `lemma_19_dist3_to_dist2` | `SetIntersectionLower.lean` | Standard Lean axioms | Exact | Bernoulli to fixed-size reduction |
| Lemma 20 | `paper.md:492` | `lemma_20_dist2_to_dist1` | `SetIntersectionLower.lean` | Standard Lean axioms | Exact | Fixed-size to vector sampling reduction |
| Theorem 21 | `paper.md:529` | `theorem_21_dist3_protocol`, `theorem_21_general_protocol` | `SetIntersectionUpper.lean` | Standard Lean axioms | Exact | Bernoulli & general upper bounds |
| Theorem 22 | `paper.md:611` | `theorem_22_chained_index_lower`, `theorem_22_chained_index_rand_lower` | `ChainedIndexTheorem.lean` | Standard Lean axioms | Exact | Exact literal signature lower bound |
| Fact 23 | `paper.md:636` | `fact_23_nih_leaf_rectangle`, `fact_23_oneWay_vertex_rectangle` | `Prelims.lean` | Standard Lean axioms | Exact | Leaf/vertex rectangle property |
| Lemma 24 | `paper.md:673` | `lemma_24_loop_invariant` | `ChainedIndexDS.lean` | Standard Lean axioms | Exact | Algorithm 2 (`DS`) invariant |
| Definition 25 | `paper.md:686` | `avgFixedSize` | `ChainedIndexDS.lean` | Standard Lean axioms | Exact | `Unif_t` expected fixed size |
| Lemma 26 | `paper.md:692` | `lemma_26_acc_le_avg_fixed` | `ChainedIndexLower.lean` | Standard Lean axioms | Exact | With sharp `m = max 1 #(talkingParties P)` |
| Remark 27 | `paper.md:700` | `remark_27_gamma_bound` | `ChainedIndexLower.lean` | Standard Lean axioms | Exact | Base-2 endpoint inequality |
| Lemma 28 | `paper.md:710` | `lemma_28_good_leaf_acc` | `ChainedIndexLower.lean` | Standard Lean axioms | Exact | Good leaf accuracy ≤ 1/2 + ε |
| Lemma 29 | `paper.md:716` | `lemma_29_bad_prob_le` | `ChainedIndexLower.lean` | Standard Lean axioms | Exact | Bad leaf weight ≤ (2/n) ∑ avgFixedSize |
| Claim 30 / 33 | `paper.md:783,916` | `claim_30_chi_ratio_le_two_unif` | `ChainedIndexLower.lean` | Standard Lean axioms | Exact | `χ_k` vs `U_k` stage ratio ≤ 2 |
| Lemma 31 | `paper.md:796` | `lemma_31_sum_avg_fixed_le` | `ChainedIndexTheorem.lean` | Standard Lean axioms | Repaired (Case 1) | Sharp base-2 factor `(1 + (Real.log 2)⁻¹)/(1 - γ)` |
| Claim 32 | `paper.md:804` | `claim_32_avg_fixed_le` | `ChainedIndexTheorem.lean` | Standard Lean axioms | Repaired (Case 1) | Sharp base-2 factor `(1 + (Real.log 2)⁻¹)/(1 - γ)` |
| Witness (SI) | — | `setInterParams_nondegenerate_witness` | `SetIntersectionUpper.lean` | Standard Lean axioms | Non-vacuity | `k = 2, N = 64000000, α = 1/2` |
| Witness (TPJ) | — | `tpj_nondegenerate_witness` | `TreePointerJumping.lean` | Standard Lean axioms | Non-vacuity | `k = 2, t = 2`, exact protocol |
| Witness (CI) | — | `chainedIndex_nondegenerate_witness` | `ChainedIndexTheorem.lean` | Standard Lean axioms | Non-vacuity | `k = 2, n = 2`, signature `(2, 0)` |
