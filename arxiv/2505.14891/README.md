# On the (in)security of Proofs-of-Space based Longest-Chain Blockchains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based Longest-Chain Blockchains* (`arXiv:2505.14891`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the (in)security of Proofs-of-Space based Longest-Chain Blockchains*
- **Author(s)**: Mirza Ahad Baig, Krzysztof Pietrzak
- **Copyright**: Copyright © 2025 Mirza Ahad Baig, Krzysztof Pietrzak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14891 (`arXiv:2505.14891v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2505_14891` and are re-exported by [Papers/arxiv_2505_14891.lean](Papers/arxiv_2505_14891/):

- [Defs.lean](Papers/arxiv_2505_14891/Defs.lean): Blocks (`Block`, `genesisBlock`), chains (`Chain`), common prefix / fork length (`Chain.commonPrefixLen`, `Chain.forkLength`), chain selection rules (`ChainSelectionRule`, `IsOrderIndependent`, `IsAntisymmetricRule`), highest-weight rule `Λ_w` (`highestWeightRule`), Ouroboros Genesis rule `Λ_genesis^k` (`genesisRule`), and tents / tent chain selection rules `Λ_tent` (`tentValue`, `CoversTent`, `maxTentSize`, `tentRule`, `tentRuleLiberal`, `tentRulePaper`).
- [ForkingGame.lean](Papers/arxiv_2505_14891/ForkingGame.lean): Step-by-step operational semantics of the `(φ, ε, ρ, Λ)`-forking game (`GameState`, `GameStep`, `Reachable`, `IsWinningState`, `CanWin`), the inductive ratio and replot-accounting invariants (`Reachable.invariant`, `Reachable.honest_space_le_mul_pow_dist`), and reusable adversary strategy combinators (`reach_const_idle`, `reach_const_lockWait`, `reach_const_replot_cycle`, `reach_build_block_by_replot`, `reach_build_blocks_by_replot`).
- [ExistingRules.lean](Papers/arxiv_2505_14891/ExistingRules.lean): Section 2.5 attacks on `Λ_w` and `Λ_genesis^k` (Lemma 1 counterexample + sharp repair, and Lemma 2 `lem:genesis`).
- [Impossibility.lean](Papers/arxiv_2505_14891/Impossibility.lean): Section 2.6 & Appendix A.1 mirrored space profiles `chainS` / `chainSTilde`, replot budget bound (`tent_replot_rounds_le_flatLength`), Lemma 3 (`lem:Sprof1toSprof2`), Lemma 4 (`lem:Sprof2toSprof1`), and Theorem 1 (`thm:main`).
- [TentLowerBound.lean](Papers/arxiv_2505_14891/TentLowerBound.lean): Section 2.6 & Appendix A.2 lower bound for `Λ_tent` (`tentRuleLiberal_lowerBound`, `tentRule_lowerBound`, `tentRulePaper_lowerBound`, `exists_chainSelectionRule_lowerBound`) and concrete intended-domain non-vacuity witnesses (`nonvacuity_tentLowerBound_pos`, `nonvacuity_small_eps_highestWeightRule`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2505_14891`) | Status |
| :--- | :--- | :--- |
| §2.1–2.2 Chains & rules (`main.tex:317–370`) | `Block`, `Chain`, `highestWeightRule`, `genesisRule` | Formalized |
| §2.4 Forking game (`main.tex:399–454`) | `GameState`, `GameStep`, `Reachable`, `IsWinningState`, `CanWin` | Formalized |
| Lemma 1 (`main.tex:457–471`, `Λ_w`) | `highestWeightRule_literal_counterexample`, `highestWeightRule_not_canWin_of_lt`, `highestWeightRule_canWin_of_ge`, `highestWeightRule_canWin`, `highestWeightRule_canWin_literal_of_small_eps` | Repaired (see Formalization Notes) |
| Lemma 2 (`lem:genesis`, `main.tex:473–498`, `Λ_genesis^k`) | `genesisRule_canWin` | Formalized |
| Lemma 3 (`lem:Sprof1toSprof2`, `main.tex:615–645`) | `adversary_creates_profileSTilde_from_profileS` | Formalized |
| Lemma 4 (`lem:Sprof2toSprof1`, `main.tex:648–668`) | `adversary_creates_profileS_from_profileSTilde` | Formalized |
| Theorem 1 (`thm:main`, `main.tex:503–509, 670–672`) | `impossibility_result` | Formalized |
| Theorem 2 (`thm:lowerBound`, `main.tex:529–537, 675–705`) | `tentRuleLiberal_lowerBound`, `tentRule_lowerBound`, `tentRulePaper_lowerBound`, `exists_chainSelectionRule_lowerBound` | Formalized |

## Formalization Notes

1. **Lemma 1 (`main.tex:457–471`, highest-weight rule `Λ_w`) — counterexample and sharp repair**:
   In the proof sketch of Lemma 1 (`main.tex:463–468`), the adversary decreases the honest space by `(1 + ε)⁻¹` in round `i = 1` (producing honest weights `1, (1 + ε)⁻¹, ..., (1 + ε)⁻ʲ`), while simultaneously bootstrapping `b̃_1, ..., b̃_j` using the pre-decrease round-`0` adversarial space `1 / φ`. Under the step-by-step rules of Section 2.4 (`main.tex:420–445`), round `1` updates `s^A_1 = s^A_0 · γ_1` before bootstrapping, so the literal fork length `ℓ = ⌈φ / ε⌉₊` is not universally achievable across all `(φ, ε, ρ)` with `φ > 1`, `ε > 0`, `ρ ≥ 2`.
   - **Disproof / counterexample**: `highestWeightRule_not_canWin_of_lt` proves that whenever `ℓ < ρ` and `ℓ < φ · ((1 + ε) / ε) · (1 - ((1 + ε)^ℓ)⁻¹)`, no adversary can `ℓ`-win the `(φ, ε, ρ, Λ_w)`-game. In particular, `highestWeightRule_literal_counterexample` verifies at `(φ = 2, ε = 1, ρ = 3)` that `⌈2 / 1⌉₊ = 2` and `¬ CanWin 2 1 3 highestWeightRule 2`.
   - **Sharp repair**: Bootstrapping at round `1` with `γ_1 = 1` and decreasing maximally thereafter wins for every `ℓ ≥ 1` satisfying `ℓ ≥ φ · ((1 + ε) / ε) · (1 - ((1 + ε)^ℓ)⁻¹)` (`highestWeightRule_canWin_of_ge`). This yields the unconditional bound `ℓ = ⌈φ · (1 + ε) / ε⌉₊` for all `φ > 1`, `ε > 0`, `ρ ≥ 1` (`highestWeightRule_canWin`), and recovers the paper's literal bound `ℓ = ⌈φ / ε⌉₊` whenever `(1 + ε) · (1 - ((1 + ε)^⌈φ / ε⌉₊)⁻¹) ≤ 1` (`highestWeightRule_canWin_literal_of_small_eps`), verified concretely on Figure 1's parameters `(φ = 2, ε = 1 / 100, ρ = 4)` in `nonvacuity_small_eps_highestWeightRule`.

2. **Order-independence of chain selection rules (`main.tex:230, 503–509, 670`)**:
   Theorem 1's indistinguishability argument swaps the honest and adversarial chains `(C_0^ℓ, C̃_0^ℓ)` and relies on the rule selecting a winner from the unordered pair without knowing which argument is honest. A biased rule such as `fun _ _ ↦ false` (which always favors its first argument) cannot be won (`alwaysHonestRule_not_canWin`). We therefore state `impossibility_result` for every order-independent rule `IsOrderIndependent Λ` (for distinct equal-length chains, `Λ C₁ C₂ = false → Λ C₂ C₁ = true`), which holds for `highestWeightRule`, `genesisRule k`, and `tentRule ε`. In Theorem 2, we prove the lower bound first for `tentRuleLiberal ε` (where ties between distinct chains go to the adversary), which immediately implies the same lower bound for both the strictly antisymmetric rule `tentRule ε` (matching Theorem 1's rule class) and the paper's literal `tentRulePaper ε` (`μ ≥ μ̃ ↦ 0`).

3. **Clarified conventions and typographical normalizations in `main.tex`**:
   - **Parameter range**: `main.tex:406` writes `ε > 1` in prose whereas the Glossary (`main.tex:337`), Section 1.2 (`main.tex:223`), and Section 2.5 (`main.tex:456`) specify `ε > 0`; all theorems use `ε > 0`.
   - **Instantaneous bootstrapping**: Matching `main.tex:391–396`, `488`, and `633`, bootstrapping in an unlocked round (`lock = 0`) takes zero lock steps and may be followed by a `replot` on the tip in the same round, so `r` replots on a new block consume `r · ρ` rounds (ending with `lock = 0`).
   - **Fork point in `Λ_genesis^k`**: `main.tex:362` writes `λ := min { i : b_i ≠ b̃_i }` while `main.tex:366` and the proof of Lemma 2 (`main.tex:496`) sum over `i = λ + 1, ..., min(j, λ + k)` with `λ = 0` when chains diverge at index `1`. We define `commonPrefixLen` as the last shared block index (`λ = max { k : ∀ t ≤ k, b_t = b̃_t }`), matching `main.tex:453` and `main.tex:496`.
   - **Profile `S̃` and tent definition**: In `main.tex:609`, the rising exponent in `S̃` is printed as `i - l - 1`, whereas both Lemma 3 (`main.tex:627`) and Lemma 4 (`main.tex:662–664`) use `i - l`; we use `i - l`. In `main.tex:526`, the tent sequence is written with ratio `φ` and `y_{2x - i}` for `i < x`, while its parenthetical example (`main.tex:526`) and the proof of Theorem 2 (`main.tex:694`) use the symmetric `(1 + ε)`-decay `y_i = y / (1 + ε)^{|i - x|}`; we use `y / (1 + ε)^{|i - x|}`.
   - **Peak inequality in Lemmas 3–4**: `main.tex:637` and `main.tex:663` mention `⌈φ⌉ ≤ (1 + ε)^k`, which does not hold in general for non-integer `φ` and small `ε`; the actual proofs only require `φ ≤ (1 + ε)^k < φ · (1 + ε)` (`le_one_add_pow_tentHalfWidth`, `one_add_pow_tentHalfWidth_lt`).
