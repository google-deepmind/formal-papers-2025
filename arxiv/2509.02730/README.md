# Lower Bounds for Linear Operators (`arXiv:2509.02730v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Young Kun Ko, *Lower Bounds for Linear Operators* (`arXiv:2509.02730v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Lower Bounds for Linear Operators*
- **Author(s)**: Young Kun Ko
- **Copyright**: Copyright © 2025 Young Kun Ko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02730v1 (`arXiv:2509.02730v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2509_02730` and build directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`Cslib.DecisionTree`, `Cslib.CellProbe.ProbeTree`, `Cslib.Circuits.Circuit`, `Cslib.Probability.PMF.{entropy, conditionalEntropy, mutualInformation, condMutualInformation, minEntropy, collisionProbability}`, and `CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey`).

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2509_02730.lean](Papers/arxiv_2509_02730/) | Root re-export module for the entire formalization |
| [InfoTheory.lean](Papers/arxiv_2509_02730/InfoTheory.lean) | Section 2 (`preliminary.tex`): entropy, mutual information, KL-divergence, Pinsker, chain rules, Rényi-2 & average min-entropy (Lemma 2.16, Proposition 2.15, Lemma 2.13), and Lindsey's Lemma (Claim 2.17) |
| [Defs.lean](Papers/arxiv_2509_02730/Defs.lean) | Computational models: `StaticCellProbeDS`, `FullDecisionTree`, `FixedPath`, `MultiphaseNOFProcess`, `DynamicMultiphaseDS`, `CompressedProcess`, `arbitraryGateSignature`, `circuitWireCount`, `invAckermannLambda` |
| [CombinatorialLemma.lean](Papers/arxiv_2509_02730/CombinatorialLemma.lean) | Section 3.2 (`main_proof.tex`): Hadamard discrepancy bound and `combinatorial_lemma` (Lemma 3.10) |
| [RandomProcess.lean](Papers/arxiv_2509_02730/RandomProcess.lean) | Section 3.1 (`main_proof.tex`): compressed communication sample space and `lemma_S` (Lemma 3.3) |
| [MinEntropy.lean](Papers/arxiv_2509_02730/MinEntropy.lean) | Section 3.1 (`main_proof.tex`): conditioning event `E`, `prop_El2` (Proposition 3.5), `prop_Tl2` (Proposition 3.6), `lemma_l2S` (Lemma 3.4), and small-`β` boundary witness |
| [Correlation.lean](Papers/arxiv_2509_02730/Correlation.lean) | Section 3.1 (`main_proof.tex`): low-correlation bound `lemma_corr` (Lemma 3.7) |
| [MasterContradiction.lean](Papers/arxiv_2509_02730/MasterContradiction.lean) | Sections 3.1–3.3 (`main_proof.tex`): advantage preservation (`lemma_advantage`, Lemma 3.8; `cor_advantage`, Corollary 3.9) and unified contradiction engine `compressedProcess_impossible` |
| [MainTheorem.lean](Papers/arxiv_2509_02730/MainTheorem.lean) | Sections 1 & 3 (`new_introduction.tex`, `main_proof.tex`): static cell-probe lower bounds (Theorem 3.1, Theorem 1.3, and the full-space trade-off in Section 1), 3-party NOF lower bound (Remark 3.2), and dynamic Multiphase Problem lower bound (Corollary 1.4) |
| [ArbitraryGates.lean](Papers/arxiv_2509_02730/ArbitraryGates.lean) | Section 4 (`arbitrary_gates.tex`): unconditional proof of Viola's reduction (Theorem 4.3), tight `Ω(log n)` lower bound (Lemma 4.4), `Ω(n · log^{1/d} n)` arbitrary-gate circuit wire lower bound (Theorem 4.2), and non-vacuity witnesses |

## Main Results

Every compiled definition, fact, claim, proposition, lemma, theorem, and corollary in `arXiv:2509.02730v1` is formalized under `Papers.arxiv_2509_02730`:

- **Information Theory & Discrepancy (`preliminary.tex`, `main_proof.tex`)**
  - `shannonEntropy`, `condEntropy`, `mutualInformation`, `condMutualInformation`, `klDivBits`, `minEntropy`, `renyi2Entropy`, `avgMinEntropy`, `chi`, `hadamardMatrix`.
  - `conditioning_decreases_entropy` (Fact 2.2), `condMutualInformation_eq_expect_klDivBits` (Fact 2.5), `pinsker_inequality` (Fact 2.6), `condMutualInformation_chain_rule` (Fact 2.7), `condMutualInformation_le_of_cond_indep` (Fact 2.8), `condMutualInformation_ge_of_cond_indep` (Fact 2.9), `minEntropy_le_renyi2Entropy` & `renyi2Entropy_le_shannonEntropy` (Fact 2.11).
  - `exists_event_high_minEntropy_of_klDivBits_lt` (Claim 2.12), `expect_collisionProbability_le_two_pow_neg_avgMinEntropy` (Proposition 2.15), `avgMinEntropy_ge_minEntropy_sub` (Lemma 2.16), `expect_collisionProbability_le_two_pow_neg_minEntropy_add` (Lemma 2.13), `lindsey_hadamard_l2` & `lindsey_hadamard_pmf` (Claim 2.17).
  - `combinatorial_lemma` (Lemma 3.10), `lemma_S` (Lemma 3.3), `prop_El2` (Proposition 3.5), `prop_Tl2` (Proposition 3.6), `lemma_l2S` (Lemma 3.4), `lemma_corr` (Lemma 3.7), `lemma_advantage` (Lemma 3.8), `cor_advantage` (Corollary 3.9), and `compressedProcess_impossible`.
- **Static Cell-Probe & Dynamic Multiphase Lower Bounds (`new_introduction.tex`, `main_proof.tex`)**
  - `main_theorem_density` & `main_theorem_sharp` (Theorem 3.1, explicit thresholds `s ≥ 100`, `t ≥ 100`, `m ≥ s · 2^{3t}`, `40 t log₂ s ≤ log₂ |S|`), implying `main_theorem` (Theorem 1.3, under the paper's constants `m ≥ s · 2^{5t}` and `10^4 t log₂ s ≤ log₂ |S|`) and `main_tradeoff_full_space` (the full-space trade-off in Section 1).
  - `multiphase_nof_lower_bound` (Remark 3.2): lower bound for general `t`-round 3-party NOF protocols.
  - `dynamicMultiphase_lower_bound` & `corollary_multiphase` (Corollary 1.4): for `m = 2^{⌊√n⌋}` and total update time `n · t_u ≤ C · m^{0.99}`, any dynamic Multiphase data structure requires `t_q ≥ Ω(√n)` query probes, with no restriction on total cell count `cells`.
- **Circuits with Arbitrary Gates (`arbitrary_gates.tex`)**
  - `viola_circuit_to_decisionTrees`, `viola_circuit_to_cellProbe`, and `viola_circuit_to_cellProbe_of_le_wires` (Theorem 4.3, Viola 2018 Theorem 2.3): proved unconditionally on `Cslib.Circuits.Circuit`.
  - `tight_log_bound_general` & `tight_log_bound` (Lemma 4.4, explicit threshold `n ≥ 16384`, `m ≥ 10^9 n`, `s ≤ 1.01 n`, `t ≤ 0.1 log₂ n`, per-bit accuracy `2/3`).
  - `circuit_wire_lower_bound_approx` (Remark, `arbitrary_gates.tex:83-89`) & `circuit_wire_lower_bound` (Theorem 4.2): for `n ≥ 16384`, `m ≥ 10^9 n`, `d ≥ 1`, strictly more than half of all linear operators `M : 𝔽₂ⁿ → 𝔽₂ᵐ` require strictly more than `(1 / 2000) · n · (log₂ n)^{1/d}` wires in any depth-`≤ d` circuit with arbitrary gates (even with `2/3` per-bit accuracy).
  - Non-vacuity witnesses on non-degenerate `n = 2, m = 2` objects: `nonvacuity_staticCellProbeDS`, `nonvacuity_dynamicMultiphaseDS`, `nonvacuity_multiphaseNOFProcess`, `nonvacuity_arbitraryGateCircuit`, and `nonvacuity_invAckermannLambda`.

## Formalization Notes

1. **Lower bound on `β` in Proposition 3.5 (`main_proof.tex:130-140`, `arXiv:2509.02730v1`)**:
   Proposition 3.5 states that `D_KL(M_{ρ_j} |_{Z_Alice = z_Alice} ‖ M_{ρ_j}) ≤ β` implies the existence of an event `E` with `Pr[E = 1 | Z_Alice = z_Alice] ≥ 3/4` and `H_∞(M_{ρ_j} | Z_Alice = z_Alice, E = 1) ≥ log₂ |S| - 8β` (invoking Claim 2.12 with `α = 4`), without explicitly recording the hypothesis `1 < β` from Claim 2.12. For `0 < β < 1`, no event `E` satisfying the min-entropy bound `H_∞(p|_E) ≥ log₂ |S| - 8β` (equivalently, conditional point probability at most `2^{8β} / |S|`) need have probability at least `3/4`, as witnessed under standard Lean axioms by `Papers.arxiv_2509_02730.prop_El2_counterexample_small_beta` (using the binary distribution `p(0) = 21/40, p(1) = 19/40` on `|S| = 2` and `β = 1/200`, where `D_KL(p ‖ U) < β` yet `p(0) = 21/40 > 2^{8β} / 2`, forcing `0 ∉ E` and hence `p(E) ≤ 19/40 < 3/4`). Adding the standing condition `1 < β` — which holds in all applications in the paper (Lemma 3.4 assumes `β > 2`, and the main proof uses `β = Θ(t log s)`) — yields `Pr[E = 1 | Z_Alice = z_Alice] ≥ 3/4` and `H_∞(M_{ρ_j} | Z_Alice = z_Alice, E = 1) ≥ log₂ |S| - 8β` (`Papers.arxiv_2509_02730.prop_El2`) as well as `Pr[E = 1] ≥ 3/4` (`Papers.arxiv_2509_02730.eventE_prob_ge`).

2. **Small-wire boundary in Theorem 4.3 (`arbitrary_gates.tex:57-60`, `arXiv:2509.02730v1`)**:
   Theorem 4.3 (quoting Theorem 2.3 of Viola 2018) states that a depth-`d`, `w`-wire circuit with arbitrary gates admits a static cell-probe data structure with space `s = n + r` and query time `(w / r)^d` for any `r`. When `w < r` and `d ≥ 1`, integer division `⌊w / r⌋ = 0` gives `0` probes, which cannot compute any non-constant output bit; this boundary is witnessed under standard Lean axioms by `Papers.arxiv_2509_02730.viola_small_wires_boundary_witness` (`n = 1, m = 1, w = 1, r = 2, d = 1`). Our unconditional formalization establishes query time `(max 1 (w / r))^d` for every `r > 0` (`Papers.arxiv_2509_02730.viola_circuit_to_cellProbe`), which coincides with `(w / r)^d` whenever `r ≤ w` (`Papers.arxiv_2509_02730.viola_circuit_to_cellProbe_of_le_wires`) and implies Theorem 4.2 directly.
