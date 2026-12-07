# Improved Hamiltonian Learning and Sparsity Testing Through Bell Sampling (`arXiv:2509.07937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Improved Hamiltonian learning and sparsity testing through Bell sampling*
by Savar D. Sinha and Yu Tong (`arXiv:2509.07937`). Every Fact, Lemma, Algorithm, and Theorem in
`main.tex` (Sections 2–5 and Appendix A) is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
concrete non-degenerate multi-qubit joint non-vacuity witnesses.

## Source & Attribution

- **Title**: *Improved Hamiltonian learning and sparsity testing through Bell sampling*
- **Author(s)**: Savar D. Sinha, Yu Tong
- **Copyright**: Copyright © 2025 Savar D. Sinha, Yu Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07937 (`arXiv:2509.07937v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2509_07937` and are re-exported by
`Papers/arxiv_2509_07937.lean`:

- `Papers/arxiv_2509_07937/Pauli.lean`: `n`-qubit Pauli operators, Pauli decomposition, sparsity,
  normalized Frobenius and spectral norms, maximally entangled Bell basis (`Cslib.Quantum`),
  Bell-sampling distribution (`bellSamplingPMF`), Fact 1, and Fact 2.
- `Papers/arxiv_2509_07937/KLDivergence.lean`: Bernoulli Kullback-Leibler divergence, Appendix A
  Lemma (`lem_kl`), exact Chernoff-Hoeffding tail bounds, and Bernoulli midpoint threshold testing.
- `Papers/arxiv_2509_07937/IdentityBounds.lean`: Hamiltonian time-evolution `timeEvol`, unique root
  `t*(c)`, Theorem 1 (`thm_identity_bounds`), and the counterexample
  `thm_identity_bounds_left_counterexample` to the literal leftmost inequality `0 ≤ 1 - ‖H‖_F² t²`.
- `Papers/arxiv_2509_07937/EmptinessTesting.lean`: Algorithm 1 and Theorem 2 (intolerant emptiness
  testing), general Bell-sampling empirical threshold testing (`bellThresholdTestPMF`), and
  Algorithm 2 and Theorem 3 (tolerant emptiness testing).
- `Papers/arxiv_2509_07937/Trotter.lean`: Lie-Trotter error bound on the maximally entangled state
  (Lemma 2, `lem_trotter`), Pauli `ℓ¹`/`ℓ∞` Taylor remainder bound, second-order Heisenberg
  conjugation bound, and exact single-Pauli evolution.
- `Papers/arxiv_2509_07937/HamiltonianReshaping.lean`: Pauli commuting subgroup `commSubgroup`,
  exact Pauli twirling (`pauli_reshaping_effective_ham`), iterated Heisenberg reshaping error bound,
  and ideal binary-observable expectations.
- `Papers/arxiv_2509_07937/CoeffLearning.lean`: Randomized reshaping unitary sampling, projective
  binary-observable measurement (`reshapingShotPMF`), and Algorithm 4 (`coeffLearnPMF`,
  `coeffLearnTotalTime_le`, `coeffLearnPMF_correct`).
- `Papers/arxiv_2509_07937/SupportLearning.lean`: Orthogonal-projection Bell amplitude perturbation
  bound (`abs_sqrt_nonId_sub_le_normFrob`), sparse norm inequalities, Lemma 1
  (`lem_learning_sample`), and Algorithm 3 (`supportLearnPMF`, `supportLearnPMF_correct`).
- `Papers/arxiv_2509_07937/SparsityLearning.lean`: Sequential coefficient learning, `M`-sparse
  truncation `keepTopM`, Algorithm 5 (`sparseLearnPMF`, `sparseLearnTotalTime`), unconditional
  support invariants (`sparseLearnPMF_support_props`), and Theorem 4 (`thm_intol_learn`).
- `Papers/arxiv_2509_07937/SparsityTesting.lean`: `IsEpsFarFromMSparse`, Algorithm 6
  (`intolSparseTestPMF`, `intolSparseTestTotalTime`), Theorem 5 (`thm_intol_sparse` and
  `thm_intol_sparse_of_one_le`), and multi-qubit joint non-vacuity witness
  `witness_all_main_theorems`.

## Main Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_07937.*`) | Module |
| :--- | :--- | :--- |
| Fact 1 (`fact:bell_sampling`, L208) | `fact_bell_sampling`, `bellSamplingPMF` | `Pauli.lean` |
| Fact 2 (`fact:bell_norm`, L224) | `fact_bell_norm` | `Pauli.lean` |
| Theorem 1 (`thm:identity_bounds`, L240) | `thm_identity_bounds`, `thm_identity_bounds_lower`, `thm_identity_bounds_upper`, `thm_identity_bounds_left_counterexample` | `IdentityBounds.lean` |
| Algorithm 1 & Theorem 2 (`alg:intol_empt`, `thm:intol_empt`, L299, L322) | `intolEmptinessPMF`, `thm_intol_empt` | `EmptinessTesting.lean` |
| Algorithm 2 & Theorem 3 (`alg:tol_empt`, `thm:tol_empt`, L351, L400) | `tolEmptinessPMF`, `thm_tol_empt` | `EmptinessTesting.lean` |
| Algorithm 3 (`alg:intol_sparse_learn_i`, L449) | `supportLearnPMF`, `supportLearnPMF_correct` | `SupportLearning.lean` |
| Algorithm 4 (`alg:intol_sparse_learn_ii`, L490) | `coeffLearnPMF`, `coeffLearnPMF_correct`, `coeffLearnTotalTime_le` | `CoeffLearning.lean` |
| Lemma 1 (`lem:learning_sample`, L535) | `lem_learning_sample` | `SupportLearning.lean` |
| Algorithm 5 & Theorem 4 (`alg:intol_sparse_learn`, `thm:intol_learn`, L430, L515) | `sparseLearnPMF`, `sparseLearnTotalTime_le`, `thm_intol_learn` | `SparsityLearning.lean` |
| Lemma 2 (`lem:trotter`, L585) | `lem_trotter` | `Trotter.lean` |
| Algorithm 6 & Theorem 5 (`alg:intol_sparse_test`, `thm:intol_sparse`, L625, L664) | `intolSparseTestPMF`, `intolSparseTestTotalTime_le`, `thm_intol_sparse`, `thm_intol_sparse_of_one_le` | `SparsityTesting.lean` |
| Appendix A Lemma (`lem:kl`, L690) | `lem_kl`, `lem_kl_real` | `KLDivergence.lean` |

## Formalization Notes

1. **Theorem 1 leftmost inequality (`thm:identity_bounds`, `main.tex:240-244`, `arXiv:2509.07937`)**:
   The displayed inequality `0 ≤ 1 - ‖H‖_F² t² ≤ Pr[I] ≤ 1 - 2 c ‖H‖_F² t²` states `0 ≤ 1 - ‖H‖_F² t²`
   for arbitrary `c ∈ (0, 1/2)` and `t ≤ t*(c) / (2 L)`. Because `t*(c) → 2π` as `c → 0`, one can
   have `‖H‖_F t > 1` while still satisfying `t ≤ t*(c) / (2 L)`, making `1 - ‖H‖_F² t² < 0`.
   `Papers.arxiv_2509_07937.thm_identity_bounds_left_counterexample` proves this concretely on one
   qubit (`H = Z`, `L = 1`, `c = 2 / π²`, `t* = π`, `t = 3 / 2`, where `1 - ‖H‖_F² t² = -5 / 4 < 0`)
   under standard Lean axioms. The sharp repaired result `Papers.arxiv_2509_07937.thm_identity_bounds`
   establishes `0 ≤ Pr[I]` and `1 - ‖H‖_F² t² ≤ Pr[I] ≤ 1 - 2 c ‖H‖_F² t²` together with the exact
   equivalence `0 ≤ 1 - ‖H‖_F² t² ↔ ‖H‖_F |t| ≤ 1`. All downstream proofs in Sections 3–5 use only
   `1 - ‖H‖_F² t² ≤ Pr[I] ≤ 1 - 2 c ‖H‖_F² t²` and hold unchanged.

2. **Theorem 5 `L`-scaling (`thm:intol_sparse`, `main.tex:625-661`, `arXiv:2509.07937`)**:
   Rescaling `H` by `1/L` before invoking Algorithm 5 (so each query to `exp(-i (H / L) τ)` costs
   `H`-evolution time `τ / L`) gives Phase-1 `H`-evolution time `O~(M^{3/2} / ε)` without an extra
   prefactor of `L`. `Papers.arxiv_2509_07937.thm_intol_sparse` proves the dimensionally uniform
   bound `O~(M^{3/2} / ε + L M / ε²)` for all `L > 0`, and
   `Papers.arxiv_2509_07937.thm_intol_sparse_of_one_le` records the paper's displayed bound
   `O~(L M^{3/2} / ε + L M / ε²)` for all `L ≥ 1`.
