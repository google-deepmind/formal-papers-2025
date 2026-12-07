# Cyclic Equalizability of Words and Its Application to Card-Based Cryptography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kazumasa Shinagawa and Koji Nuida, *Cyclic Equalizability of Words and Its Application to Card-Based Cryptography* (`arXiv:2507.04916v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external hypotheses.

## Source & Attribution

- **Title**: *Cyclic Equalizability of Words and Its Application to Card-Based Cryptography*
- **Author(s)**: Kazumasa Shinagawa, Koji Nuida
- **Copyright**: Copyright © 2025 Kazumasa Shinagawa, Koji Nuida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04916 (`arXiv:2507.04916v1`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all definitions, theorems, lemmas, corollaries, remarks, concrete protocols, counterexamples, and Appendix A constructions in the compiled source `main_arXiv.tex` (`arXiv:2507.04916v1`). Standing positivity hypotheses (`n ≥ 1` for modular random cuts, information erasure, and commitment protocols; nonempty words or `k ≥ 2` in the cyclic-orbit bound) are stated explicitly where needed.

## Module Architecture

| Module | Contents |
|---|---|
| [`PaperLib.Combinatorics.Words.CyclicEqualizability.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/CyclicEqualizability/Basic.lean) | Cyclic equality, `List.IsRotated` integer-shift equivalence, cyclic-orbit cardinality bound, gap-wise simultaneous `Δ`-insertions, single-column decomposition, initial-gap normalization, and insertion invariance |
| [`PaperLib.Combinatorics.Words.CyclicEqualizability.PeriodicCirculation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/CyclicEqualizability/PeriodicCirculation.lean) | Periodic monotone interval sequences of period `m`, strong connectivity of shifted interval digraphs on `ℤ / mℤ`, and positive integer circulations |
| [`PaperLib.Combinatorics.Words.CyclicEqualizability`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/CyclicEqualizability.lean) | Exact Hamming-weight characterization of `{true}`-cyclic equalizability for pairs of binary words and sharpness witnesses |
| [`Papers.arxiv_2507_04916.Words`](Papers/arxiv_2507_04916/Words.lean) | Sections 2–3: paper definitions, fixed-length vector bridges, unconditional initial-gap normalization, and insertion/deletion invariance |
| [`Papers.arxiv_2507_04916.BinaryEqualization`](Papers/arxiv_2507_04916/BinaryEqualization.lean) | Section 4: paper-faithful constructive admissible-pair / slot-consistency algorithm (`equalizeSlots`), column-stripping reduction via Corollary 3.3, and Theorem 4.1 (`two_binary_words_cyclicallyEqualizableList_iff`, `two_binary_words_cyclicallyEqualizable_iff`, plus `{true}`-equalizability) |
| [`Papers.arxiv_2507_04916.CardCryptography`](Papers/arxiv_2507_04916/CardCryptography.lean) | Sections 1.2 & 5: random-cut `PMF` and discrete probability measures, information erasure equivalence (general sets, `k`-tuples, and binary pairs), single-cut full-open protocols, and the `max(N_0(f), N_1(f))` lower bound |
| [`Papers.arxiv_2507_04916.Examples`](Papers/arxiv_2507_04916/Examples.lean) | Sections 1.2, 5.2, 6, Appendix A: 5-card trick (and non-vacuity witnesses for `CyclicallyEqualFamily`, `SingleColDeltaInsert`, `IsInformationErasure`), 4-card 2-bit EQ, 6-card 3-bit EQ tightness, `(1001, 1010, 1100)` counterexample, constructive `equalizeSlots` match for Appendix A Steps 4–7, and length-114 / length-76 witnesses |
| [`Papers.arxiv_2507_04916`](Papers/arxiv_2507_04916/) | Root export umbrella |

## Source Fidelity Table

| Paper Ref | Source Statement (summary) | Lean Declaration | Module | Carrier / Signature | Fidelity | Notes |
|---|---|---|---|---|---|---|
| Sec. 1.2 | Random cut distribution & 5-card trick (`a ∧ b`) | `randomCutDist`, `randomCutMeasure`, `fiveCardTrick`, `fiveCardTrick_three_words_cyclicallyEqualizable`, `fiveCardTrick_step3_cyclicallyEqualFamily`, `fiveCardTrick_singleColDeltaInsert` | `CardCryptography.lean`, `Examples.lean` | Uniform `PMF` / discrete measure on `List α`; `SingleCutFullOpenProtocol and2` | Faithful | Exact card patterns (`10101, 10110, 01101, 01110`) verified by `decide` |
| Sec. 2 (wt) | Hamming weight `wt(w)` on `{0, 1}^*` | `hammingWeight` | `Words.lean` | `List Bool → ℕ` (`false` = `0`, `true` = `1`) | Faithful | `hammingWeight_eq_count_true` |
| Def. 2.1 | Cyclically equal pairs & `k`-tuples (`a_{2,j} = a_{1, j + δ mod n}`) | `CyclicallyEqualPair`, `CyclicallyEqualFamily`, `cyclicallyEqualPair_equiv`, `cyclicallyEqualPair_iff_isRotated` | `Words.lean` | `Fin n → α` / `Fin k → Fin n → α` | Faithful | Equivalent to `List.IsRotated`; non-degenerate witness in `Examples.lean` |
| Def. 2.2, Rem. 2.3 | Simultaneous `Δ`-insertion & decomposition into column insertions | `SimDeltaInsert`, `SingleColDeltaInsert`, `simDeltaInsert_iff_reflTransGen_singleColDeltaInsert` | `Words.lean` | `Set α → (Fin k → List α) → (Fin k → List α) → Prop` | Faithful | Proved via gap-wise insertion `List.insertAtGaps` |
| Def. 2.4, Rem. 2.5 | `Δ`-cyclically equalizable & `u_0 = ε` normalization | `CyclicallyEqualizable`, `cyclicallyEqualizable_iff_head_nil` | `Words.lean` | `Set α → (Fin k → List α) → Prop` | Faithful | Unconditional normalization (covers both `n = 0` and `n ≥ 1`) |
| Lem. 3.2 | Equal `c^μ` spacing preserves cyclic equality | `cyclicallyEqual_insertConst` | `Words.lean` | `List.IsCyclicallyEqual` stability under `a ↦ a :: c^μ` | Faithful | Used to prove insertion invariance |
| Thm. 3.1, Cor. 3.3 | `Δ`-insertion and `Δ`-deletion invariance of `Δ`-cyclic equalizability | `cyclicallyEqualizable_iff_of_simDeltaInsert`, `cyclicallyEqualizable_iff_of_simDeltaDelete` | `Words.lean` | Equivalence under `SimDeltaInsert Δ w w'` | Faithful | Unconditional for any `k` and alphabet `α` |
| Thm. 4.1 | Two binary words of equal length are cyclically equalizable iff `wt(w₁) = wt(w₂)` | `admissibleWord1`, `admissibleWord2`, `ConsistentUpTo`, `equalizeSlots`, `two_binary_words_cyclicallyEqualizable_iff`, `two_binary_words_cyclicallyEqualizableList_iff` | `BinaryEqualization.lean` | `Bool` words, proved via Corollary 3.3 column deletion & constructive slot-consistency algorithm `equalizeSlots` | Faithful | Follows Section 4 proof directly; also exports `{true}`-equalizability (`two_binary_words_true_cyclicallyEqualizable_iff`) |
| Sec. 5.1 | Information erasure possible iff words are cyclically equalizable; `k`-tuple & binary pair criteria | `IsInformationErasure`, `exists_isInformationErasure_iff_isCyclicallyEqualizable`, `exists_isInformationErasure_range_iff_cyclicallyEqualizable`, `exists_isInformationErasure_pair_iff`, `fiveCardTrick_isInformationErasure` | `CardCryptography.lean`, `Examples.lean` | Discrete probability measure `randomCutMeasure` on `arrangeInsertion u x` | Faithful | Standing `0 < n` makes random-cut lengths positive; non-degenerate 3-word witness in `Examples.lean` |
| Sec. 5.2 (Def.) | Single-cut full-open protocol, 4-card EQ₂, 6-card EQ₃ | `commitVec`, `SingleCutFullOpenProtocol`, `fourCardEq2`, `sixCardEq3` | `CardCryptography.lean`, `Examples.lean` | Genuine commitment `commitVec`, `Equiv.Perm (Fin (2*n))`, non-rotated `targetZero, targetOne` | Faithful | `randomCutMeasure_eq_iff` links protocol outputs to `f x = f y` |
| Lem. 5.1 | `k` distinct cyclically equal words have length `≥ k` | `cyclic_num_le_length`, `cyclic_num_le_length_of_two_le` | `CardCryptography.lean` | Finite injective `w : ι → List α` | Faithful | Explicit nonemptiness / `2 ≤ k` handles `k = 1, w = ε` cleanly |
| Thm. 5.2 | Lower bound `max(N₀(f), N₁(f)) ≤ |s(x)|` | `SingleCutFullOpenProtocol.max_numInputsWithOutput_le_numCards`, `sixCardEq3_tight_lower_bound` | `CardCryptography.lean`, `Examples.lean` | `P : SingleCutFullOpenProtocol f` (`0 < n`) | Faithful | Tightness attained by `sixCardEq3` (`6 = max(6, 2)`) |
| Sec. 6 | `1001, 1010, 1100` are not `0`-cyclically equalizable | `not_zero_cyclicallyEqualizable_1001_1010_1100` | `Examples.lean` | `CyclicallyEqualizable {false} ![[...], [...], [...]]` | Faithful | Contradiction from cyclic `false`-run invariants |
| App. A | 20-bit example, Steps 1–10 (length 114) and `0`-first remark (length 76) | `appA_reduction_and_step7`, `appA_equalizeSlots_eq_step7`, `appA_u'''_witness`, `appA_v'''_witness` | `Examples.lean` | Explicit gap vectors, `equalizeSlots`, and `flatMap` encodings | Faithful | Exact match for Steps 4–7 (`equalizeSlots`), length 114, and length 76 |
