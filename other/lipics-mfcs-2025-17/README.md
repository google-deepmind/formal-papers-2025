# Sensitivity and Query Complexity Under Uncertainty (`lipics-mfcs-2025-17`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2025.17`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sensitivity and Query Complexity Under Uncertainty*
- **Author(s)**: Deepu Benson, Balagopal Komarath, Nikhil Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah
- **Copyright**: Copyright © Deepu Benson, Balagopal Komarath, Nikhil Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2025-17`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.17; LIPIcs MFCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper Reference | Lean 4 Declaration | Module | Summary |
|---|---|---|---|
| Table 1 | `table1_k3_ops` | `Sensitivity.lean` | Kleene 3-valued logic operations (`¬`, `∧`, `∨`) match hazard-free extensions |
| Theorem 1 | `theorem_1_boolean_sensitivity` | `Sensitivity.lean` | Classical Boolean sensitivity / block-sensitivity / decision-tree hierarchy (`s(f) ≤ bs(f) ≤ C(f) ≤ D(f) ≤ s(f)^4`, Huang's theorem via `CslibFrontier`) |
| Theorem 3 (repaired & witness) | `theorem_3_repaired`, `theorem_3_linear_du_counterexample` | `BallAndTribes.lean` | `D_u(f) ≤ 4 s_u(f)^2` and `s_u(f) ≤ D_u(f)`; quadratic separation on `TRIBES_k` (`s_u = k` vs `D_u ≥ k^2`) |
| Lemma 4 | `lemma_4_monotone` | `Monotone.lean` | For monotone `f`, `D(f) ≤ D_u(f) ≤ 2 D(f)`, `R(f) ≤ R_u(f) ≤ O(R(f))`, `Q(f) ≤ 2 Q_u(f)`, and `Q_u(f) ≤ O(Q(f))` |
| Theorem 5 | `monotone_mMUX`, `complexity_mMUX`, `complexityU_mMUX_le`, `flippedMMUX_not_monotone_and_complexityU_le` | `Monotone.lean` | Monotone multiplexer `mMUX_k` and non-monotone `flippedMMUX_k` with `D_u = O(D)` |
| Theorem 6 | `theorem_6_muxFun` | `MuxQuantum.lean` | For `MUX_n`: `D = n + 1`, `D_u = 2^n + n`, `R_u = Θ(2^n)`, and `Q_u = Θ(2^(n/2))` |
| Theorems 7 & 28 | `theorem_7_and_28` | `Sensitivity.lean` | Polynomial equivalence of `s_u`, `bs_u`, `C_u`, `D_u`, `R_u`, and `Q_u` (`D_u ≤ 4 s_u^2`, `D_u = O(R_u^2)`, `D_u = O(Q_u^4)`) |
| Theorem 8 | `theorem_8_treeSizeU_muxFun` | `TreeSize.lean` | `2 · 4^n ≤ size_u(MUX_n) ≤ 4^(n + 1) - 3^n` |
| Theorem 9 | `theorem_9_treeSizeU_andFun` | `TreeSize.lean` | `size(AND_n) = n + 1` vs `size_u(AND_n) = 2^(n + 1) - 1` |
| Theorem 10 | `theorem_10_treeSizeU_bounds`, `theorem_10_tightness` | `LimitedUncertainty.lean` | `2 · size(f) - 1 ≤ size_u(f) ≤ 2^(size(f)) - 1`, tight on `PARITY_n` and `AND_n` |
| Theorem 11 | `theorem_11`, `eq_of_hfExt_eq_on_ball_two_mul` | `BallAndTribes.lean` | Uniqueness of Boolean functions agreeing on hazard-free evaluations within Hamming ball of radius `4 s_u` (and sharper `2 s_u`) |
| Theorem 12 | `theorem_12_limited_uncertainty`, `theorem_12_k0_counterexample` | `LimitedUncertainty.lean` | Limited uncertainty (`≤ k` unknowns): `D_{u, ≤ k}(f) ≤ 2^k D(f)`, `size_{u, ≤ k}(f) ≤ size(f)^(2^(k+1) - 1)` for `k ≥ 1`, and `size_{u, ≤ 0}(f) ≤ 2 size(f) - 1` |
| Line-160 witness | `line_160_witness` | `LimitedUncertainty.lean` | `C(3k, k) · C(2k, k) ≤ size_u(Th_{2k}^{3k})` for all `k > 0` |
| Theorem 19 | `theorem_19` | `Sensitivity.lean` | `s_u(f) ≤ bs_u(f) ≤ C_u(f) ≤ 2 s_u(f)` and prime implicant / implicate characterization |
| Observations 21–22 & Lemma 23 | `observation_21`, `observation_22`, `lemma_23_block_bound` | `Sensitivity.lean` | Partial-assignment extension monotonicity and block-intersection bound for Algorithm 1 |
| Algorithm 1 & Theorem 24 | `theorem_24`, `complexityU_le_four_mul_sensitivityU_sq` | `Sensitivity.lean` | `D_u(f) ≤ bs_u(f) · C_u(f) ≤ 4 s_u(f)^2` |
| Lemma 25 | `lemma_25_yao_minimax` | `Sensitivity.lean` | Yao minimax principle for ternary randomized decision trees |
| Theorem 26 | `theorem_26_ambainis_adversary` | `Sensitivity.lean` | Ambainis adversary lower bound for quantum value-query complexity `Q_u` |
| Lemma 27 | `lemma_27_randomized`, `lemma_27_quantum` | `Sensitivity.lean` | `bs_u(f) ≤ 3 R_u(f)` and `√(bs_u(f)) = O(Q_u(f))` |
| Theorem 29 | `theorem_29_muxFun_limited` | `Mux.lean` | Exact limited-uncertainty complexity `D_{u, ≤ k}(MUX_n) = min (2^k + n) (2^n + n)` |

## Architecture & Upstream Reuse

The formalization builds directly on upstream `Cslib` and `CslibFrontier` libraries:
- Kleene 3-valued logic (`Cslib.Logic.Kleene.Value`)
- Classical Boolean decision trees, sensitivity, block sensitivity, and Huang's sensitivity theorem (`CslibFrontier.Computability.QueryComplexity.*`)
- Quantum value-query model (`Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`), Ambainis adversary method (`CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary`), and Grover / OR search (`CslibFrontier.Computability.QueryComplexity.Quantum.Search`)
- Independent repeated trials and Chernoff bounds (`CslibFrontier.Probability.IID`)

## Formalization Notes

1. **Deterministic u-query complexity vs. sensitivity (Theorem 3)**:
   The introduction informally states a linear relationship between `D_u(f)` and `s_u(f)`, whereas the proof of Theorem 24 establishes the quadratic upper bound `D_u(f) ≤ bs_u(f) · C_u(f) ≤ 4 · s_u(f)^2`. For the balanced `k × k` tribes function `tribesFun k` (conjunction of `k` clauses of `k` variables each, or dually disjunction of `k` terms), every prime implicant and prime implicate has size at most `k`, yielding `s_u(tribesFun k) ≤ k` while `complexityU (tribesFun k) ≥ k^2`. This quadratic separation is witnessed unconditionally by `theorem_3_linear_du_counterexample`, and the sharp quadratic upper bound is formalized in `theorem_3_repaired` and `theorem_24`.

2. **Limited-uncertainty tree size at `k = 0` (Theorem 12)**:
   For every `k ≥ 1`, the recursive product construction `limitedHF` establishes `treeSizeUOn k f ≤ treeSize f ^ (2^(k + 1) - 1)` (proved in `theorem_12_limited_uncertainty`). At the boundary `k = 0`, counting all leaves of a full ternary tree includes the unreachable `.unknown` child of every internal node, giving the exact formula `(limitedHF 0 t).leafCount = 2 · t.leafCount - 1`. On the 1-bit identity function `idBit1`, `treeSize idBit1 = 2` while `treeSizeUOn 0 idBit1 = 3 > 2^(2^1 - 1) = 2`, witnessed unconditionally by `theorem_12_k0_counterexample`. Accordingly, `theorem_12_limited_uncertainty` records both the `k ≥ 1` bound `size(f)^(2^(k+1) - 1)` and the sharp `k = 0` bound `2 · size(f) - 1`.

3. **Hamming-ball uniqueness radius (Theorem 11)**:
   In addition to the stated radius `4 · s_u(f)` (`theorem_11`), the same prime-implicant / prime-implicate argument yields uniqueness already at radius `2 · s_u(f)` (`eq_of_hfExt_eq_on_ball_two_mul`), since any differing input admits a minimal witness of weight at most `2 · s_u(f)`.

4. **Boundary cases of prime implicant / implicate sums (Theorem 19)**:
   When `f` is constant, either prime implicants or prime implicates are empty (maximum size `0`); `certificateComplexityU_le_prime_sum_sub_one` handles both non-constant (`k₁ + k₂ - 1`) and constant (`0`) cases cleanly via saturating subtraction in `ℕ`.
