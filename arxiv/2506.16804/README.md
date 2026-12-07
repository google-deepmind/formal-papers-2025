# Quantum versus Classical Separation in Simultaneous Number-on-Forehead Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum versus Classical Separation in Simultaneous Number-on-Forehead Communication* by Guangxu Yang and Jiapeng Zhang (`arXiv:2506.16804`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum versus Classical Separation in Simultaneous Number-on-Forehead Communication*
- **Author(s)**: Guangxu Yang, Jiapeng Zhang
- **Copyright**: Copyright © 2025 Guangxu Yang, Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16804 (`arXiv:2506.16804v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization establishes the exponential separation between zero-error simultaneous quantum communication and bounded-error public-coin randomized simultaneous communication in the three-party Number-on-Forehead (NOF) model for the Gadgeted Hidden Matching problem (`GHM ∘ g`) on input length `n = 2m` (`m ≥ 1`):

- **Randomized simultaneous NOF lower bound (`Ω(n^{1/16})`):** Using an explicit computable rich gadget `explicitRichGadget`, every public-coin randomized simultaneous NOF protocol solving `GHM ∘ g` with error at most `1 / 8` (in particular `< 1 / 8`) requires at least `c · (2m)^{1/16}` bits of communication (`theorem_main_randomized_lower_bound`, `theorem_main_ecomplexity_lower_bound`).
- **Simultaneous quantum NOF upper bound (`O(log n)` qubits, zero error):** Alice transmits the uniform phase state embedded in `⌈log₂(2m)⌉ ≤ ⌊log₂(2m)⌋ + 1` qubits, Bob transmits `0` qubits, and Charlie performs a projective matching-basis measurement (`Cslib.Quantum.POVM`) that outputs a valid solution to `GHM ∘ g` with probability `1` (`ghm_quantum_protocol_zero_error`, `ghm_qubit_protocol_zero_error`, `quantum_vs_classical_sim_nof_separation`).
- **Open problems:** The two conjectures from Section 4 (`Discussion.tex`) are stated as `Prop` definitions (`SimultaneousNOFGHMSqrtConjecture` and `OneWayNOFGHMPolyConjecture`), with no axioms assumed.

## Module Structure

- [Papers/arxiv_2506_16804.lean](Papers/arxiv_2506_16804/): Root export module re-exporting all formalization modules.
- [Defs.lean](Papers/arxiv_2506_16804/Defs.lean): Information-theoretic preliminaries (binary entropy in bits, subadditivity of entropy, Markov-chain data processing inequality, Hamming-distance Fano lemma), shifted matchings and `GHM`, deterministic/randomized simultaneous and one-way NOF models via `Cslib.RandomizedCost`, rich gadgets (`IsRichGadget`, `explicitRichGadget`), hard product distributions (`hardDist`), and local independentization (`DetSimNOFProtocol.localIndependentize`, Claim 3.5).
- [Periodic.lean](Papers/arxiv_2506_16804/Periodic.lean): Modular multiplicative cycle (`mul_cycle_eq_univ`), `β`-periodic-free subsets (`IsPeriodicFree`), existence of `(8 log m)`-periodic-free subsets (`exists_periodicFree_subset`), and the bipartite expansion lemma (`exists_bipartite_expanding_subset_large`, `lemma_bipartite`).
- [LowerBound.lean](Papers/arxiv_2506_16804/LowerBound.lean): Without-loss-of-generality valid-matching normalization, low-error transcript entropy loss (`entropy_loss_of_threshold`, `lemma_entropy_loss`), local-independent information complexity lower bound (`theorem_information_complexity_of_error`, `theorem_information_complexity`), and the main randomized simultaneous NOF lower bound (`theorem_main_randomized_lower_bound`, `theorem_main_ecomplexity_lower_bound`).
- [Quantum.lean](Papers/arxiv_2506_16804/Quantum.lean): Alice's uniform phase state, Charlie's orthonormal matching-basis `POVM`, exact measurement probabilities, `⌈log₂(2m)⌉`-qubit register embedding, combined exponential separation (`quantum_vs_classical_sim_nof_separation`), Section 4 open conjectures, and non-vacuity witnesses (`witness_nonvacuity_ghm`).

## Source-to-Lean Correspondence

| Paper item (`arXiv:2506.16804`) | Lean declaration (`Papers.arxiv_2506_16804`) |
| :--- | :--- |
| Definition 1.1 (`Introduction.tex`, Gadgeted Hidden Matching) | `matchingRight`, `InMatching`, `GHM`, `ghm_nonempty` |
| Theorem 1.2 & Theorem 3.1 (`Introduction.tex`, `Proof.tex`) | `theorem_main_randomized_lower_bound`, `theorem_main_ecomplexity_lower_bound` |
| Section 2.1 Simultaneous NOF model (`Preliminaries.tex`) | `DetSimNOFProtocol`, `DetSimNOFProtocol.randomizedCost`, `RandSimNOFProtocol`, `simNOFecomplexity` |
| Definitions 2.1 & 2.3 (`Preliminaries.tex`, Entropy & Mutual Information) | `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.conditionalEntropy`, `Cslib.Probability.PMF.mutualInfo`, `binEntropyBits` |
| Lemma 2.2 (`Preliminaries.tex`, Subadditivity of Entropy) | `entropy_subadditivity` |
| Lemma 2.4 (`Preliminaries.tex`, Data Processing Inequality) | `IsMarkovChain`, `data_processing_inequality` |
| Definition 2.5 (`Preliminaries.tex`, Hamming Distance) | `hammingDist` (`Mathlib.InformationTheory.Hamming`) |
| Definition 3.2 (`Proof.tex`, Rich gadgets) | `IsRichGadget`, `explicitRichGadget`, `isRichGadget_explicitRichGadget` |
| Definition 3.3 (`Proof.tex`, Hard distribution `μ(S, T)`) | `hardDist` |
| Definition 3.4 (`Proof.tex`, Local independent protocols) | `DetSimNOFProtocol.localIndependentize` |
| Claim 3.5 (`Proof.tex`, Properties of local independentization) | `localIndependentize_distributionalError`, `localIndependentize_commCost`, `localIndependentize_alice_indep`, `localIndependentize_bob_indep` |
| Theorem 3.6 (`Proof.tex`, Information complexity lower bound) | `theorem_information_complexity`, `theorem_information_complexity_of_error` |
| Lemma 3.7 & Lemma 3.10 (`Proof.tex`, Bipartite expansion) | `exists_bipartite_expanding_subset_large`, `lemma_bipartite` |
| Lemma 3.8 (`Proof.tex`, Entropy loss for low-error transcripts) | `lemma_entropy_loss`, `entropy_loss_of_threshold` |
| Lemma 3.9 (`Proof.tex`, Hamming-distance Fano inequality) | `hamming_fano_inequality` |
| Definition 3.11 (`Proof.tex`, `β`-periodic-free subsets) | `IsPeriodicSubset`, `IsPeriodicFree` |
| Lemma 3.12 (`Proof.tex`, Existence of periodic-free subsets) | `exists_periodicFree_subset` |
| Claim 3.13 (`Proof.tex`, Modular multiplicative cycle) | `mul_cycle_eq_univ` |
| Conjectures 4.1 & 4.2 (`Discussion.tex`) | `SimultaneousNOFGHMSqrtConjecture`, `OneWayNOFGHMPolyConjecture` |
| Appendix quantum protocol (`appendix.tex`) | `ghmAliceState`, `ghmMatchingPOVM`, `ghmMatchingPOVM_prob_eq`, `ghm_quantum_protocol_zero_error`, `ghm_qubit_protocol_zero_error`, `quantum_vs_classical_sim_nof_separation` |

## Implementation Notes

- **Integer parameter alignment:** We set `n = 2m` (`m ≥ 1`), `s = ⌊m^{1/4}⌋ = Nat.sqrt (Nat.sqrt m)` (`gadgetSide m`), and `α = s²` (`gadgetAlpha m`), so that `|S| = |T| = √α = s` is an exact integer and `g` restricts to a bijection between `S × T` and `Q` of size `α`.
- **Combinatorial proof of Lemma 3.12 (`exists_periodicFree_subset`):** Lemma 3.12 is proved unconditionally for all `m ≥ 2` (prime or composite) by greedy 3-coloring of the fixed-point-free shift permutation `a ↦ (a + b) mod m` so every color class consists of pairwise disjoint pairs, followed by an exact union bound over `k`-tuples of disjoint pairs.
- **Direct error-threshold handling (`≤ 1 / 8`):** Parameterizing the Markov threshold `t₁ = (δ + 1 / 4) / 2` in `entropy_loss_of_threshold` and `theorem_information_complexity_of_error` yields both Lemma 3.8 / Theorem 3.6 verbatim (`t₁ = 1 / 8`, `δ = 1 / 16`) and the direct `δ = 1 / 8` lower bound (`t₁ = 3 / 16`) for `theorem_main_randomized_lower_bound`.
- **Uniform `t`-handling in Lemma 3.7 / Lemma 3.10:** In `exists_bipartite_expanding_subset_large`, choosing `j₀ = ⌊m^{9/64}⌋` handles both `t ≤ j₀` (using the single largest block `R₁`) and `j₀ < t` (applying Bonferroni inclusion-exclusion to the top `j₀` blocks).
