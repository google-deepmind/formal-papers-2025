# Practical and Private Hybrid ML Inference with Fully Homomorphic Encryption (`arXiv:2509.01253`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algebraic trace-extraction
identities, linear-layer model-confidentiality analysis, and privacy-amplification-by-shuffling
theorem from Sayan Biswas, Philippe Chartier, Akash Dhasade, Tom Jurien, David Kerriou,
Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie, Martijn de Vos, and Milos Vujasinovic,
*"Practical and Private Hybrid ML Inference with Fully Homomorphic Encryption"*
(`arXiv:2509.01253`).

## Source & Attribution

- **Title**: *Practical and Private Hybrid ML Inference with Fully Homomorphic Encryption*
- **Author(s)**: Sayan Biswas, Philippe Chartier, Akash Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie, Martijn de Vos, Milos Vujasinovic
- **Copyright**: Copyright © 2025 Sayan Biswas, Philippe Chartier, Akash Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie, Martijn de Vos, Milos Vujasinovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01253 (`arXiv:2509.01253`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All formal mathematical definitions, lemmas, and theorems in `main.tex`
are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2509_01253`, including a self-contained Lean 4 proof of
Theorem 2 (`th:DP_amp_gen`, Feldman–McMillan–Talwar Theorem 3.8) via the clones reduction, exact
two-point mixture contraction, multiplicative Chernoff and Hoeffding tail bounds, and
approximate-to-pure LDP coupling. Sections 6–7 (CNN latency, communication, and accuracy
benchmarks) and the two empirical remarks in Section 5 / Appendix D (`rem:DP_amplification` and
the empirical fast-packing noise-histogram observation) report experimental measurements rather
than formal mathematical theorems.

## Module Structure

- [`Papers/arxiv_2509_01253.lean`](Papers/arxiv_2509_01253/): public umbrella exporting all four
  modules below.
- [`Papers/arxiv_2509_01253/CyclotomicTrace.lean`](Papers/arxiv_2509_01253/CyclotomicTrace.lean): discrete-torus
  projection and LWE/RLWE decryption correctness (Section 2.1), prime-power cyclotomic tower
  `K_0 ⊂ K_1 ⊂ ⋯ ⊂ K_α = ℚ(ζ_{t^α})`, explicit two-term dual basis biorthogonality
  (Sections 2.3 and 4.4), Lemma 1 (`lem:partial_trace_extraction`, Section 4.4 and Appendix B),
  exact agreement with Mathlib's `Algebra.trace`, full-trace factorization, fast-packing kernel
  invariance, the `γ = 1` key-switch count bound, and a concrete joint non-vacuity witness.
- [`Papers/arxiv_2509_01253/ModelConfidentiality.lean`](Papers/arxiv_2509_01253/ModelConfidentiality.lean): Section 5
  linear-layer model-extraction attack without shuffling (`(i)`), midpoint probe recovery and
  row-permutation invariance under output shuffling (`(ii)`), and row-/column-permutation
  invariance under input and output shuffling (`(iii)`).
- [`Papers/arxiv_2509_01253/ShuffleCoupling.lean`](Papers/arxiv_2509_01253/ShuffleCoupling.lean): independent tuple
  products over arbitrary output types, uniform random shuffling, permutation invariance,
  data-processing and product TV subadditivity, exact two-point mixture hockey-stick contraction,
  and approximate-to-pure LDP coupling lemmas.
- [`Papers/arxiv_2509_01253/ShuffleDP.lean`](Papers/arxiv_2509_01253/ShuffleDP.lean): self-contained proof of Theorem 2
  (`th:DP_amp_gen`, Section 5 and Appendix C) via the clones reduction, Chernoff lower-tail and
  Hoeffding upper-tail bounds, and a concrete binary randomized-response non-vacuity witness
  achieving strict privacy amplification.

## Correspondence with `main.tex`

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_01253`) | Notes |
| :--- | :--- | :--- |
| Section 2.1 (`main.tex:253–255`): Discrete-torus projection `π_p` & LWE decryption correctness for `\|e\| < 1/(2p)` | `torusProj`, `torusProj_add_err_eq`, `lwe_decrypt_correct` | Proved modulo `1` for any `p > 0` and finite key index type `ι`. |
| Section 2.1 (`main.tex:257–261`): RLWE coefficient-wise decryption correctness for `‖err‖_∞ < 1/(2p)` | `rlwe_decrypt_correct` | Exact per-coefficient recovery for all `N` coordinates. |
| Sections 2.3 & 4.4 (`main.tex:275–276, 381–383`): Cyclotomic field `K = ℚ(ζ_{t^α})`, Galois automorphisms, conjugation `P(X^{M-1})`, subfield tower `K_0 ⊂ ⋯ ⊂ K_α`, explicit two-term dual basis `Ω_i^*`, biorthogonality & coefficient extraction | `zeta`, `galoisAut`, `conj`, `subField`, `traceInner`, `dualBasis`, `traceInner_pow_dualBasis`, `traceInner_linearComb_dualBasis` | Built directly on Mathlib's `CyclotomicField`, `IsCyclotomicExtension.autEquivPow`, `IntermediateField`, and `Algebra.trace`. |
| **Lemma 1** (`lem:partial_trace_extraction`, `main.tex:386–393`; Appendix B, `main.tex:878–888`): Partial trace extraction formulas for `γ = 1` and `γ = 2` | `stepTrace`, `partialTraceLift`, `partial_trace_extraction_gamma_one`, `partial_trace_extraction_gamma_two`, `partialTraceLift_eq_algebraTrace_on_subField`, `algebraTrace_subField_comp_partialTraceLift`, `extract_coeff_via_partialTraceLift` | Proves both explicit sum formulas, agreement of `partialTraceLift` with `Algebra.trace ℚ K_γ` on `K_γ`, full-trace factorization `Tr_{K/K_γ} ∘ partialTraceLift_γ = Tr_{K/ℚ}`, and end-to-end coefficient extraction; witnessed non-vacuously at `(t, α) = (3, 2)` by `partial_trace_extraction_nonvacuous`. |
| Section 4.4 (`main.tex:417–419`): Fast-packing kernel invariance under `B ∈ ker(Tr_{K/K_γ})` | `fast_packing_kernel_invariant` | Proved for all `1 ≤ α` and `γ ≤ α`. |
| Sections 2.4 & 4.4 (`main.tex:283, 443`, Table 1): Key-switch count bound `∈ [1, 1.5)` at `γ = 1` | `keySwitches_gamma_one_bounds` | Proved for all odd primes `t ≥ 3` and `α ≥ 1` (the non-trivial `K_1 / K_0` regime, covering Table 1's `t ∈ {3, 5, 7}`). |
| Section 5, Interface `(i)` (`main.tex:479–481`): Exact linear-layer extraction without shuffling | `affine_recovery_no_shuffling` | Recovers `b = f(0)` and every column `a_j = f(e_j) - f(0)`. |
| Section 5, Interface `(ii)` (`main.tex:482–483`): Output-shuffled affine oracle — midpoint probe recovery and row-permutation invariance | `outputShuffledAffine`, `output_shuffle_row_perm_invariant`, `output_shuffle_midpoint_probe` | Exact distributional invariance under unknown row permutations `τ ∈ S_m`, plus the `(0, e_i, 2e_i)` midpoint probe identity. |
| Section 5, Interface `(iii)` (`main.tex:484–485`): Input- and output-shuffled affine oracle invariance | `ioShuffledAffine`, `io_shuffle_row_col_perm_invariant` | Exact distributional invariance under arbitrary row and column permutations `(τ_out, τ_in) ∈ S_m × S_d`. |
| **Theorem 2** (`th:DP_amp_gen`, `main.tex:494–497`; Appendix C, `main.tex:890–892`): Privacy amplification by shuffling | `shufflePMF`, `shuffleMechanism`, `amplifiedEps`, `amplifiedDelta`, `shuffle_dp_amplification`, `shuffle_dp_amplification_exists` | Proved unconditionally for arbitrary input/output types `X, Y`, `n ≥ 1`, `ε₀ ≥ 0`, `δ₀ ≥ 0`, and `δ ∈ (0, 1]` satisfying `ε₀ ≤ ln(n / (16 ln(2/δ)))`; witnessed with strict amplification (`ε < ε₀`) by `shuffle_dp_amplification_nonvacuous` on binary randomized response at `n = 1000, ε₀ = 1, δ₀ = 0, δ = 1/2`. |

## Upstream Libraries Reused

- **Mathlib**: `CyclotomicField`, `IsCyclotomicExtension.autEquivPow`, `IntermediateField`,
  `Algebra.trace`, `Algebra.trace_comp_trace`, `trace_eq_sum_automorphisms`, `round_eq_iff`,
  `Matrix.mulVec`, `PMF`, and real exponential/logarithm bounds (`Real.exp_one_gt_d9`,
  `Real.log_two_gt_d9`, `Real.log_two_lt_d9`).
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_map_equiv`.
- **CslibFrontier**: `Cslib.Privacy.DifferentiallyPrivate` (`.iff_hockeyStick_le`, `.iff_apply_le`),
  `Cslib.Privacy.HammingAdjacent` (`.eq_update`), `Cslib.Probability.PMF.hockeyStick`
  (`hockeyStick_self`, `hockeyStick_anti`, `hockeyStick_le_one`, `hockeyStick_one_comm`,
  `hockeyStick_bind_le`, `hockeyStick_map_le`, `hockeyStick_mul_le`),
  `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.toOuterMeasure_ne_top`,
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (Chernoff lower tail), and
  `Cslib.Probability.PMF.pi_sum_ge_mean_add` (Hoeffding upper tail).
