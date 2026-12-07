# Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement (`arXiv:2505.16457v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Atsuya Hasegawa, François Le Gall, and Augusto Modanese, *Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement* (`arXiv:2505.16457v1`, 2025), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

The formalization establishes all definitions, facts, propositions, lemmas, and main theorems of `arXiv:2505.16457v1` on canonical `Mathlib`, `Cslib`, and `CslibFrontier` mathematical carriers (including `Cslib.PCP.TwoProverGame`, `Cslib.PCP.TwoProverGame.magicSquare`, `Cslib.PCP.TwoProverGame.chsh`, `Cslib.Quantum.POVM`, `Cslib.Quantum.relativeEntropy`, and `Cslib.PCP.TwoProverGame.parallel_repetition`):

- **Theorem 1** (`theorem_main`): On the `n`-fold parallel repetition of the Mermin–Peres magic square game (`TwoProverGame.magicSquare.pow n`), entanglement-assisted zero-error communication complexity is `0`, while unentangled public-coin quantum communication complexity satisfies `Q_2^{pub} ≤ 2n` and `Q_2^{pub} = Ω(n)` for every bounded error `ε < 1`.
- **Theorem 2** (`theorem_function`, `theorem_function_promise`): For any partial or total function `F`, if `Q^*_ε(F) = 0` for some `ε < 1/2`, then `Q_2(F) = 0` with zero error (via no-signaling marginals and deterministic local modes).
- **Theorem 3** (`theorem_chsh`): On the `n`-fold parallel repetition of the CHSH game (`TwoProverGame.chsh.pow n`), non-signaling communication complexity is `0` (via `n` independent PR boxes), while entanglement-assisted quantum communication complexity satisfies `Q^*_ε ≤ n` and `Q^*_ε = Ω(n)` for every `ε < 1`.
- **Theorem 6** (`theorem_direct_product_explicit`, `theorem_direct_product`): Self-contained proof of the interactive entanglement-assisted direct product theorem for product-distribution two-prover games (`G.pow n` with at most `c n` qubits of interactive communication).

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2505_16457` and are re-exported by [Papers/arxiv_2505_16457.lean](Papers/arxiv_2505_16457/):

| Module | Contents |
| :--- | :--- |
| [Models.lean](Papers/arxiv_2505_16457/Models.lean) | Classical deterministic/public-coin/private-coin protocols, interactive quantum protocols (entangled, unentangled, public-coin), communication complexities, non-signaling strategies, PR boxes, Non-local Deutsch–Jozsa (Definition 1), Non-local Hidden Matching (Definition 2). |
| [Prelims.lean](Papers/arxiv_2505_16457/Prelims.lean) | Newman's theorem for functions (Fact 1) and relations (Proposition 4), Hoeffding's inequality (Fact 2), parallel repetition (Theorem 5), Magic Square parallel repetition bound (Lemma 7), Tsirelson's bound for CHSH, zero-communication entangled magic square strategy, linear one-way quantum upper bounds. |
| [ClassicalAndQuantumLowerBounds.lean](Papers/arxiv_2505_16457/ClassicalAndQuantumLowerBounds.lean) | Classical (`2^c`) and unentangled quantum (`2^{2q}` and `2^{4q}`) protocol-to-strategy reductions, Theorem 8, Theorem 9, Theorem 1, and Theorem 2 (for both promise/partial and total functions). |
| [QuantumInfoHelpers.lean](Papers/arxiv_2505_16457/QuantumInfoHelpers.lean) | Operator partial-trace domination (`T ≤ \|κ\|^2 • (Tr_B T ⊗ π_κ)`), classical block-diagonal domination, coordinate-wise CQ relative-entropy superadditivity, pure-state trace-distance bound. |
| [DirectProductCore.lean](Papers/arxiv_2505_16457/DirectProductCore.lean) | Single-coordinate Uhlmann/Pinsker reduction bounding excess winning probability by `√D_B + √D_A`. |
| [DirectProductProtocol.lean](Papers/arxiv_2505_16457/DirectProductProtocol.lean) | Inductive Bob-side operator domination across interactive communication qubits (`4^{q_A}`). |
| [DirectProductSymmetry.lean](Papers/arxiv_2505_16457/DirectProductSymmetry.lean) | Party-exchange Alice-side domination (`4^{q_B}`), subset winning probability `winProbOn`, block-diagonal CQ relative-entropy domination, coordinate marginal matching. |
| [DirectProductStep.lean](Papers/arxiv_2505_16457/DirectProductStep.lean) | Single-step conditional winning-probability bound (`protocol_cond_winProb_exists_coord`). |
| [DirectProduct.lean](Papers/arxiv_2505_16457/DirectProduct.lean) | Coordinate-selection induction for Theorem 6, Theorem 3 (`CHSH^{\otimes n}` separation), and unconditional non-degenerate joint-hypothesis non-vacuity witnesses. |

## Paper-to-Lean Correspondence

The numbering below follows the compiled paper (`main.tex` inputting `body.tex`). See [Formalization Notes](#formalization-notes) for the correspondence with standalone `body.tex` numbering.

| Compiled item (`arXiv:2505.16457v1`) | Source TeX label | Lean declaration(s) in `Papers.arxiv_2505_16457` |
| :--- | :--- | :--- |
| Theorem 1 (Section 1, restated in Section 3) | `thm:main` | `theorem_main` |
| Theorem 2 (Section 1, restated in Section 3) | `thm:function` | `theorem_function`, `theorem_function_promise`, `exists_deterministic_of_nonSignaling_promiseFunc` |
| Theorem 3 (Section 1, restated in Section 3) | `thm:chsh` | `theorem_chsh` |
| Definition 1 (Non-local Deutsch–Jozsa problem) | *(unlabeled)* | `NonLocalDeutschJozsa`, `NonLocalDeutschJozsaPromise` |
| Definition 2 (Non-local Hidden Matching problem) | *(unlabeled)* | `NonLocalHiddenMatching`, `PerfectMatching` |
| Fact 1 (Newman's theorem for functions) | *(unlabeled)* | `fact_newman_function` |
| Fact 2 (Hoeffding's bound) | `fact:hoeffding` | `fact_hoeffding` |
| Proposition 4 (Newman's theorem for relations; Proposition 1 in `body.tex`) | *(unlabeled)* | `proposition_newman_relation`, `newman_relation_exists_privateCoin` |
| Theorem 5 (Parallel repetition theorem; Theorem 2 in `body.tex`) | `thm:parallel_repetition` | `theorem_parallel_repetition` |
| Theorem 6 (Direct product theorem; Theorem 3 in `body.tex`) | `thm:dpt` | `theorem_direct_product_explicit`, `theorem_direct_product` |
| Lemma 7 (Magic square parallel repetition; Lemma 4 in `body.tex`) | `lem:parallel_repetition_magic` | `lemma_parallel_repetition_magic`, `lemma_parallel_repetition_magic_explicit` |
| Theorem 8 (Classical lower bound; Theorem 5 in `body.tex`) | `thm:classical_lower_bound` | `theorem_classical_lower_bound_decay`, `theorem_classical_lower_bound`, `theorem_classical_lower_bound_complexity` |
| Theorem 9 (Unentangled quantum lower bound; Theorem 6 in `body.tex`) | `thm:lower_bound` | `theorem_lower_bound_decay`, `theorem_lower_bound`, `theorem_lower_bound_complexity` |

## Formalization Notes

- **Compiled vs. standalone numbering:** In `main.tex`, the environments `theorem`, `lemma`, and `proposition` share the `theorem` counter, while `definition` and `fact` each use independent counters. Because `main.tex` introduces Theorems 1–3 (`thm:main`, `thm:function`, `thm:chsh`) before inputting `body.tex`, the shared-counter environments inside `body.tex` compile as Proposition 4, Theorem 5 (`thm:parallel_repetition`), Theorem 6 (`thm:dpt`), Lemma 7 (`lem:parallel_repetition_magic`), Theorem 8 (`thm:classical_lower_bound`), and Theorem 9 (`thm:lower_bound`). When inspecting `body.tex` in isolation (without the three headline theorems in `main.tex`), those six items correspond to Proposition 1, Theorems 2–3, Lemma 4, and Theorems 5–6.
- **Axioms and completeness:** All results in `Papers.arxiv_2505_16457` are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** *Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement*
- **Author(s):** Atsuya Hasegawa, François Le Gall, Augusto Modanese
- **Year:** 2025
- **Copyright:** Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source:** https://arxiv.org/abs/2505.16457v1 (`arXiv:2505.16457v1`)
- **Source Paper License:** CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
