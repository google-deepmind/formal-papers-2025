# Formalization of arXiv:2510.15721

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Divesh Aggarwal and Dexter Kwan, *"Quantum Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication"* (`arXiv:2510.15721`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Quantum Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication*
- **Author(s)**: Divesh Aggarwal, Dexter Kwan
- **Copyright**: Copyright © 2025 Divesh Aggarwal, Dexter Kwan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15721 (`arXiv:2510.15721v1`, v2)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a quantum query algorithm `A` that computes the matrix-vector product `M *ᵥ v` over a finite commutative ring `F` (in particular any prime field `ZMod p`) with average-case success probability at least `α ∈ (0, 1]` over uniform `(M, v) ∈ F^{n × n} × F^n`, this formalization constructs an explicit worst-case quantum query algorithm `ALG'` that succeeds on **every** input `(M, v)` with probability at least `1 - δ` while making at most

$$O_\delta\!\left((Q(n) + n^{3/2}) \cdot \alpha^{-2} \cdot \log^2(1/\alpha) \cdot \log\log(1/\alpha)\right)$$

queries to the matrix oracle `U_M` and its inverse `U_M†`.

The formalization faithfully models unitary quantum query algorithms (`QuantumQueryAlg`), reversible controlled-oracle quantum circuits (`CtrlCircuit`), unitary matrix/vector oracle concatenation and extraction circuits (Section 4), noisy quantum matrix-vector product verification via Grover search (`MvPV`, Lemma 3.7, reusing `Cslib.Quantum.Grover`), direct-product query graphs and hardness self-amplification (Section 3.5, reusing `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`), two-phase MvPV verification without spurious logarithmic overhead (`TwoPhaseVerify`), the four-stage reduction `ALG₁ → ALG₂ → ALG₃ → ALG₄` (Section 5.1), and the final block decomposition and majority-vote aggregation (`MainReduction`).

## Main Results

All declarations live in `namespace Papers.arxiv_2510_15721` and are re-exported by [Papers/arxiv_2510_15721.lean](Papers/arxiv_2510_15721/).

| Source Paper Item | Lean Declaration | Module |
|---|---|---|
| Theorem 1.1 (Informal Main Theorem) | `Papers.arxiv_2510_15721.main_theorem_informal` | `MainReduction.lean` |
| Lemma 3.1 (Union bound) | `Papers.arxiv_2510_15721.union_bound`, `union_bound_fin_inter` | `Preliminaries.lean` |
| Definition 3.2 (Quantum query algorithm & success probability) | `Papers.arxiv_2510_15721.QuantumQueryAlg`, `QuantumMvMAlg`, `successProb`, `avgSuccessProb` | `QuantumOracles.lean` |
| Definition 3.3 (Weighted sampler) | `Papers.arxiv_2510_15721.WeightedBipartiteGraph.IsSampler` | `Preliminaries.lean` |
| Definition 3.4 (Unweighted sampler) | `Papers.arxiv_2510_15721.WeightedBipartiteGraph.IsUnweightedSampler`, `IsSampler.toUnweighted` | `Preliminaries.lean` |
| Lemma 3.5 (Direct Product Lemma) | `Papers.arxiv_2510_15721.direct_product_lemma`, `direct_product_lemma_sharp` | `Preliminaries.lean` |
| Lemma 3.6 (Direct Product Theorem for Verifiable Problems) | `Papers.arxiv_2510_15721.direct_product_theorem_verifiable` | `Preliminaries.lean` |
| Lemma 3.7 (Noisy Quantum MvPV) | `Papers.arxiv_2510_15721.noisy_quantum_mvpv`, `noisy_quantum_mvpv_oracle` | `MvPV.lean` |
| Lemma 4.1 (Row Concatenation Lemma) | `Papers.arxiv_2510_15721.concat_lemma` | `QuantumOracles.lean` |
| Corollary 4.2 (Column Concatenation Lemma) | `Papers.arxiv_2510_15721.concat_lemma_col` | `QuantumOracles.lean` |
| Lemma 4.3 (Matrix Extraction Lemma) | `Papers.arxiv_2510_15721.extraction_lemma` | `QuantumOracles.lean` |
| Corollary 4.4 (Vector Extraction Lemma) | `Papers.arxiv_2510_15721.extraction_lemma_vector` | `QuantumOracles.lean` |
| Section 5.1 (Good vectors) & Lemma 5.1 | `Papers.arxiv_2510_15721.IsGoodVector`, `good_vectors_density` | `Section5Stage12.lean` |
| Lemma 5.2 (`ALG₁`) | `Papers.arxiv_2510_15721.alg1Circuit`, `alg1_exists` | `Section5Stage12.lean` |
| Corollary 5.3 (`ALG₂`) | `Papers.arxiv_2510_15721.alg2Circuit`, `alg2_exists` | `Section5Stage12.lean` |
| Lemma 5.4 (`ALG₃`) | `Papers.arxiv_2510_15721.alg3Circuit`, `alg3_exists` | `Section5Stages.lean` |
| Corollary 5.6 (`ALG₄`) | `Papers.arxiv_2510_15721.alg4Circuit`, `alg4_exists` | `Section5Stages.lean` |
| Theorem 5.7 (Main Theorem) | `Papers.arxiv_2510_15721.main_theorem` | `MainReduction.lean` |
| Non-vacuity witness (`ZMod 2`, `n = 2`) | `Papers.arxiv_2510_15721.main_theorem_nonvacuous` | `MainReduction.lean` |

## Module Structure

- `Preliminaries.lean`: Union bound, weighted bipartite graphs, samplers (Definitions 3.3–3.4), direct product query graph, Direct Product Lemma (Lemma 3.5), and Direct Product Theorem for Verifiable Problems (Lemma 3.6).
- `QuantumOracles.lean`: Unitary matrix/vector oracles `U_M, U_v`, `QuantumQueryAlg` / `QuantumMvMAlg`, noisy oracle composition, and the oracle concatenation and extraction circuits (Lemmas 4.1, 4.3 and Corollaries 4.2, 4.4).
- `CtrlCircuit.lean` & `CtrlCircuitOps.lean`: Controlled-oracle quantum circuits (`CtrlCircuit`) with exact probability-preserving combinators (`ofRaw`, `toRaw`, `nop`, `mapOut`, `uniformMix`, `seq`, `liftLocal`) and exact oracle-readout circuits (`readVectorCircuit`, `readMatrixCircuit`).
- `MvPV.lean`: Phase-oracle compilation of Grover search (`Cslib.Quantum.Grover`) into `CtrlCircuit` and complete proof of Lemma 3.7 (`noisy_quantum_mvpv` and `noisy_quantum_mvpv_oracle`).
- `ReductionCore.lean`: Independent repetition (`repeatDrawCircuit`), Chernoff-boosted majority voting (`majorityVoteCircuit`), and sequential sum folding (`seqSumCircuit`).
- `TwoPhaseVerify.lean`: Two-phase MvPV candidate amplification (`twoPhaseVerifyCircuit`) using a finite-state supermartingale and linear progress potential to avoid any spurious `log(1/α)` factor in Lemmas 5.2 and 5.4.
- `Section5Stage12.lean`: Density of good vectors (Lemma 5.1), `ALG₁` (Lemma 5.2), and `ALG₂` (Corollary 5.3) for general `k * d ≤ n`.
- `Section5Stages.lean`: `ALG₃` (Lemma 5.4) and `ALG₄` (Corollary 5.6) for general `k * d ≤ n`.
- `MainReduction.lean`: Zero-padded `d × d` block decomposition, exact small-dimension base case, Theorem 5.7 (`main_theorem`), Theorem 1.1 (`main_theorem_informal`), intended-domain non-vacuity witness, and compiling witnesses for the notes below.

## Formalization Notes

1. **Query count to `ALG` in Theorem 5.7 / Theorem 1.1 (`main.tex:90, 465` vs. `main.tex:491`).**
   The statements of Theorems 1.1 and 5.7 mention `O(α⁻²)` queries to `ALG` alongside `O((Q(n) + n^{3/2}) · α⁻² · log²(1/α) · log log(1/α))` queries to `U_M` and `U_M†`, whereas the proof (`main.tex:491`) invokes `ALG₄` (which itself makes `O(α⁻²)` calls to `ALG`) a total of `O(k² log k) = O(log²(1/α) · log log(1/α))` times across the `k²` sub-blocks, yielding `O(α⁻² · log²(1/α) · log log(1/α))` total calls to `ALG` — matching the stated `U_M` query complexity. The compiling witness `Papers.arxiv_2510_15721.thm56_algCalls_superlinear` records that `(log(1/α))² · log(log(1/α)) · α⁻²` grows strictly faster than any constant multiple of `α⁻²` as `α → 0⁺`. Our formalized `main_theorem` and `main_theorem_informal` establish the exact matrix-query bound `O_δ((Q(n) + n^{3/2}) · α⁻² · log²(22/α) · log(log(22/α)))` (with the harmless shift `22 / α` ensuring positivity of both iterated logarithms across the entire range `α ∈ (0, 1]`).
2. **Sampler parameter ordering in Definitions 3.3–3.4 (`main.tex:155, 160` vs. `main.tex:438`).**
   Definitions 3.3 and 3.4 write `0 < c < δ` when introducing `(δ, c)`-samplers, while Lemma 3.5 (`main.tex:166`) and Lemma 5.4 (`main.tex:438`) instantiate `(δ, c) = (0.01, 0.5)` with `c > δ` (as in Hirahara–Shimizu 2023). Our `WeightedBipartiteGraph.IsSampler` and `direct_product_lemma` / `direct_product_lemma_sharp` take the standard conditions `0 < c < 1` and `0 ≤ δ` without requiring `c < δ`; the compiling witness `Papers.arxiv_2510_15721.sampler_param_order_witness` records that `(1/100, 1/2)` satisfies `δ < c`.
3. **General `n ≥ 1` without assuming `k ∣ n` and typo in Corollary 4.4 (`main.tex:335, 473`).**
   In `main.tex:335`, Corollary 4.4 writes `v'_i = M_{p+i}` for `v_{p+i}`; `extraction_lemma_vector` formalizes the intended vector slice `v_{p+i}`. In Section 5, `main.tex:473` assumes `k ∣ n` by padding; our formalization handles every `n ≥ 1` directly without any divisibility assumption by padding the `n - k * d` remainder coordinates with uniform randomness in `ALG₁`–`ALG₄` and covering `[n] × [n]` with `⌈n / d⌉² ≤ 4 k²` zero-padded `d × d` blocks in `main_theorem` (with an exact `n²`-query base case for `n < k`).
4. **General ring coefficient domain.**
   All results through Theorem 5.7 hold over any finite commutative ring `F` (`[CommRing F] [Fintype F] [DecidableEq F]`), strictly generalizing prime fields `ZMod p`, which is recovered as `main_theorem_informal`.
