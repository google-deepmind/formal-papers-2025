# Few Single-Qubit Measurements Suffice to Certify Any Quantum State

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions, claims, algorithms, and theorems from Meghal Gupta, William He, and Ryan O'Donnell, *"Few Single-Qubit Measurements Suffice to Certify Any Quantum State"* (`arXiv:2506.11355`).

All declarations live in `namespace Papers.arxiv_2506_11355` and are exported through [Papers/arxiv_2506_11355.lean](Papers/arxiv_2506_11355/).

## Source & Attribution

- **Title**: *Few Single-Qubit Measurements Suffice to Certify Any Quantum State*
- **Author(s)**: Meghal Gupta, William He, Ryan O'Donnell
- **Copyright**: Copyright © 2025 Meghal Gupta, William He, Ryan O'Donnell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11355 (`arXiv:2506.11355v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2506_11355/Defs.lean) | `Qubit`, `SingleQubitBasis`, `DTBasis` (**Definition 3**), `IsPhaseState` (**Definition 5**), `ProductProjectorQuery`, `stateOracle` (**Definition 15**), `SingleQubitAdaptive`, `OracleSingleQubitProtocol`, `pureStateFidelity`, spectral mixed-state decomposition. |
| [Bloch.lean](Papers/arxiv_2506_11355/Bloch.lean) | Pauli/Bloch sphere bijection (`blochVec`, `densityOfBloch`, `ketOfBloch`), **Lemma 6**, and **Corollary 7**. |
| [Subtest.lean](Papers/arxiv_2506_11355/Subtest.lean) | `subtestAcceptProb`, `subtestRejectProb` (**Definition 8**), `fidelityGap` (**Definition 9**), **Proposition 13**, **Proposition 14** (Section 2.3 fidelity-gap identity), **Remark 10**, **Theorem 11**, and `subtest_literal_lab_counterexample`. |
| [OracleDT.lean](Papers/arxiv_2506_11355/OracleDT.lean) | Online Pauli tomography from product-projector oracle queries, **Lemma 16**, and single-oracle `onlineDTLoop` / `onlineDTBasis`. |
| [Certify.lean](Papers/arxiv_2506_11355/Certify.lean) | Fidelity potential `Φ^k`, **Proposition 12** (Section 2.2), **Algorithm 1**, **Theorem 1**, and **Main Theorem**. |
| [SICPOVM.lean](Papers/arxiv_2506_11355/SICPOVM.lean) | Regular-tetrahedron SIC-POVM states `|χ₀⟩..|χ₃⟩`, **Claim 17**, path-`P₄` companion bound, code states `v_C, |ψ_C⟩, ρ_C` (**Definition 18**), **Lemma 19**, and **Lemma 20**. |
| [AdaptiveBasis.lean](Papers/arxiv_2506_11355/AdaptiveBasis.lean) | `LAdaptiveBasis`, single-pair Cauchy–Schwarz/Parseval reduction, 3-edge non-triangle extraction and 4-color labeling, and triangle cross-term bound (used for **Lemma 21**). |
| [LowerBound.lean](Papers/arxiv_2506_11355/LowerBound.lean) | **Lemma 21**, `LAdaptiveAlgorithm` with adaptive TV coupling, **Theorem 2**, non-vacuous regime companion, and 2-qubit joint non-vacuity witness. |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2506_11355.*`) |
| :--- | :--- |
| **Main Theorem** (`main.tex:390`) | `certifyCopies`, `certifyMultiCopy`, `certify_with_repetitions` |
| **Theorem 1** (`main.tex:400`) | `certifySingleCopyPOVM`, `certify_single_copy` |
| **Theorem 2** (`main.tex:417`) | `LAdaptiveAlgorithm`, `adaptive_certification_lower_bound_of_ge`, `adaptive_certification_lower_bound`, `adaptive_certification_lower_bound_nonvacuous_regime` |
| **Definition 3** (DT basis, `main.tex:454`) | `DTBasis`, `DTBasis.toOrthonormalBasis`, `DTBasis.toPOVM` |
| **Definition 5** (phase state, `main.tex:469`) | `IsPhaseState`, `isPhaseState_iff` |
| **Lemma 6** (`main.tex:506`) | `exists_balanced_singleQubitBasis` |
| **Corollary 7** (`main.tex:522`) | `exists_dtBasis_both_phaseState` |
| **Algorithm 1** (`main.tex:602`) | `certifyBranch`, `certifySingleCopyPOVM` |
| **Definition 8** (`SubTest`, `main.tex:619`) | `subtestAcceptProb`, `subtestRejectProb` |
| **Definition 9** (fidelity gap `Δ`, `main.tex:630`) | `fidelityGap` |
| **Remark 10** (`main.tex:638`) | `fidelityGap_nonneg` |
| **Theorem 11** (`main.tex:645`) | `subtest_accept_ge`, `subtest_reject_ge` (plus counterexample `subtest_literal_lab_counterexample` to literal `main.tex:646`) |
| **Proposition 12** (Section 2.2 telescoping gap, `main.tex:658`) | `fidelityPotential`, `expected_fidelityGap_eq`, `expected_prefix_fidelity_ge` |
| **Proposition 13** (`main.tex:705`) | `exists_rotated_subtest_eq` |
| **Proposition 14** (Section 2.3 fidelity-gap identity, `main.tex:742`) | `fidelityGap_eq_norm_sq` |
| **Definition 15** (access model, `main.tex:773`) | `SingleQubitProjector`, `ProductProjectorQuery`, `stateOracle` |
| **Lemma 16** (`main.tex:784`) | `TwoOracleSingleQubitProtocol`, `onlineDTProtocolTwo`, `computational_efficiency_dtBasis` |
| **Claim 17** (`main.tex:802`) | `sicBloch`, `sicState`, `singleQubitCrossTerm`, `sicPOVM_uncertainty_one_particle` |
| **Definition 18** (`v_C`, `|ψ_C⟩`, `ρ_C`, `main.tex:817`) | `codeSize`, `codewordState`, `codeVector`, `codePureState`, `codeMixedState` |
| **Lemma 19** (`main.tex:825`) | `almost_state_goodDist_prob_ge`, `almost_state_prob_ge` |
| **Lemma 20** (`main.tex:844`) | `distinguishing_tv_le_cross_terms` |
| Definition of `ℓ`-adaptive basis (`main.tex:862`) | `LAdaptiveBasis`, `LAdaptiveBasis.toOrthonormalBasis`, `LAdaptiveBasis.toPOVM` |
| **Lemma 21** (`main.tex:869`) | `lower_bound_from_concentration_strong`, `lower_bound_from_concentration` |

## Upstream Libraries Reused

- **Cslib / CslibFrontier**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM` (including `POVM.mixture`, `POVM.densityProb`, `POVM.measureDensity`), `Cslib.Probability.PMF` (`uniformOfFintype`, `iid`, `pi`, `dist_eq`, `dist_bind_le`, `dist_map_le`, `dist_bind_pair`, `uniformOfFintype_pi_map_restrict`), multiplicative Chernoff bounds (`CslibFrontier.Probability.Chernoff`), and Hoeffding concentration (`CslibFrontier.Probability.Concentration`).
- **Mathlib**: finite-dimensional inner product spaces, `OrthonormalBasis`, spectral theorem for Hermitian matrices, matrix trace and positivity (`Matrix.PosSemidef`), real powers and logarithms.

## Formalization Notes

### Theorem 11 (`main.tex:646` in `arXiv:2506.11355`)

In the statement of **Theorem 11** (`main.tex:646`), the hypothesis writes *"With `T_x` being a (DT) basis in which `|hyp^{x0}⟩` and `|lab^{x1}⟩` are both phase states"* rather than requiring `|hyp^{x0}⟩` and `|hyp^{x1}⟩` to be phase states (which is what **Corollary 7** constructs, what **Algorithm 1** uses, and what Section 2.3 assumes as `|U^0⟩, |U^1⟩`).

Under the literal `|lab^{x1}⟩` reading, the rejection inequality (Equation (1)) does not hold in general. The public theorem `Papers.arxiv_2506_11355.subtest_literal_lab_counterexample` in [Subtest.lean](Papers/arxiv_2506_11355/Subtest.lean) constructs an explicit 2-qubit unit pair `(U, V)` and 1-qubit DT basis `T` (computational basis) satisfying `‖U‖ = 1`, `‖V‖ = 1`, `IsPhaseState T.toOrthonormalBasis (condFirstQubit U false)`, and `IsPhaseState T.toOrthonormalBasis (condFirstQubit V true)` for which `subtestRejectProb = 1 / 3 < 1 / 2 = fidelityGap V U`.

Both `Papers.arxiv_2506_11355.subtest_accept_ge` and `Papers.arxiv_2506_11355.subtest_reject_ge` formalize the intended statement with `IsPhaseState L (condFirstQubit U false)` and `IsPhaseState L (condFirstQubit U true)`, which cleanly drives the full proof of the **Main Theorem** and **Theorem 1** in [Certify.lean](Papers/arxiv_2506_11355/Certify.lean).

### Proof Realization Notes

- **Main Theorem (`certify_with_repetitions`)**: Realizes the `O(n ε⁻¹ ln(1/δ))` copy complexity with explicit bound `certifyCopies n ε δ ≤ 35 * n * ε⁻¹ * Real.log (1 / δ)` and at most `7 * n` total oracle-query + single-qubit measurement steps per copy, using the multiplicative Chernoff bounds from `CslibFrontier.Probability.Chernoff`.
- **Lemma 19 (`almost_state_prob_ge`)**: The theorem statement holds unconditionally for every `n ≥ 1`. In the proof, distinct SIC-POVM states satisfy `|⟨χ_a | χ_b⟩| = 1 / √3` (with `|⟨χ_a | χ_b⟩|² = 1 / 3`), and a random codebook of size `N = ⌊2^{10⁻¹⁰ n}⌋` satisfies pairwise Hamming distance `≥ n / 2` with probability `≥ 0.9` by Hoeffding's inequality, yielding `‖v_C‖² ∈ [1 - 2^{-0.1 n}, 1 + 2^{-0.1 n}]`.
- **Lemma 21 (`lower_bound_from_concentration`) & Theorem 2 (`adaptive_certification_lower_bound`)**: The theorem statements hold as written for `n ≥ 10¹¹` (Lemma 21) and all `n ≥ 1` (Theorem 2, with explicit constants `c₁ = 10⁻¹¹`, `c₂ = 10⁻⁸`, `c₃ = 1 / (2 · 10¹¹)`, `c₄ = 10⁻¹¹`, and non-vacuity companion `adaptive_certification_lower_bound_nonvacuous_regime` showing `1/2 + 2^{-c₃ n} ≤ 3/4` for `n ≥ 4 · 10¹¹`). In the proof of Lemma 21, any set of `≥ 4` non-bad unordered pairs contains a 3-edge non-triangle subgraph (covering either a `K_{1,3}`/`3 K₂`/`K_{1,2} + K₂` star-pattern or a `P₄` path, handled by `sicPOVM_uncertainty_one_particle` and `sicPOVM_uncertainty_path4`), while the remaining `≤ 3` non-bad pairs either consist of `≤ 2` unordered edges (contributing `≤ 4`) or a single triangle `K₃` (bounded via the pointwise inequality `3|A - B| ≤ 4B + (A - B)` and Parseval in `triangle_cross_term_le` to `≤ 4.5`), yielding the exact total bound `≤ 5`.
