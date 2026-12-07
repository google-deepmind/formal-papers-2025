# Formalization of `arXiv:2501.00784v1`: *Cloitre's Self-Generating Sequence*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record two mathematical discrepancies observed in the compiled source `cloitre.tex` (`arXiv:2501.00784v1`) together with compiling counterexamples and proved repairs in the Lean 4 formalization.

### 1. Strict Inequality `t < y` in the Section 4 Verification Criterion `ep5`

- **Source location**: `cloitre.tex` (`arXiv:2501.00784v1`), Section 4, lines 403–427 (`ep1`–`ep6`, and the omitted-details reference for `e` at lines 479–480).
- **Note**: Check `ep5` writes
  ```
  eval ep5 "?lsd_2 An,x,y,t ($ep(n-1,x) & $ep(n,y) & t>=x+2 & t<y) => DP[t]=DP[x+1]":
  ```
  Because the upper bound `t < y` is strict, the range `x + 2 ≤ t < y` is empty whenever a run has length `2` (`y = x + 2`). Thus `ep1`–`ep6` impose no requirement that `d'_y = d'_{x+1}` when `y = x + 2`, allowing an increasing sequence of run endpoints to skip a run of length `1` (such as `e'_4 = 5` after `e'_3 = 4`, since `d'_5 = 0` and `d'_6 = 1`). The analogous verification remark for `e` at lines 479–480 inherits this boundary subtlety if transcribed verbatim with `t < y`.
- **Counterexample (`SynchronizedAutomata.lean`)**: `epCounterexample` (`ePrime n` for `n ≤ 3` and `ePrime (n + 1)` for `n ≥ 4`, skipping `ePrime 4 = 5`) satisfies all six checks `ShallitEPChecks` (`shallitEPChecks_epCounterexample`), while `epCounterexample_four_ne : epCounterexample 4 ≠ ePrime 4` (`6 ≠ 5`).
- **Repair (`SynchronizedAutomata.lean`)**: Replacing `t < y` with `t ≤ y` in `ep5` (`RepairedEPChecks`) is both satisfied by `fun n x ↦ x = ePrime n` (`repairedEPChecks_ePrime`) and forces uniqueness (`eq_ePrime_of_repairedEPChecks`). (In the formalization of `eSeq` and `dfaE`, correctness is proved directly via the six-run decomposition in `RunDecomposition.lean` and the `dfaOk` certificate in `SynchronizedAutomata.lean`.)

### 2. Section 7 Extension of Theorem 1 and OEIS A091960 to Arbitrary Paperfolding Sequences

- **Source location**: `cloitre.tex` (`arXiv:2501.00784v1`), Section 7, lines 607–610:
  *"Although there is no obvious analogue of the self-generating property for an arbitrary paperfolding sequence, all of the other results hold for an arbitrary paperfolding sequence, including Theorem `\ref{thm1}`."*
- **Discrepancies**:
  1. **Lower bound in Theorem 1 (`0 ≤ 3 g_n - 2 n ≤ 4`)**: Whenever `f : ℕ → {-1, 1}` satisfies `f 0 ≠ f 1`, the first run length of `genDPrime f` is `genBSeq f 1 = 2`, so `genGSeq f 1 = 0` and `3 * genGSeq f 1 - 2 * 1 = -2 < 0`. Furthermore, `3 * genGSeq f 2 - 2 * 2` can reach `-4`.
  2. **OEIS A091960 even-index recurrence (`w_{2n} = w_{2n-1} + (w_n mod 2)`)**: For `genWSeq f n = min {t ≥ 1 | genEPrime f t ≥ n}`, when `f 0 ≠ f 1` we have `genWSeq f 2 = 1 ≠ 2 = genWSeq f 1 + genWSeq f 1 % 2`. Even under `f 0 = f 1`, choosing `f 2 ≠ f 1` breaks the `n = 2` instance `genWSeq f 4 = genWSeq f 3 + genWSeq f 2 % 2`.
- **Counterexamples (`GeneralPaperfolding.lean`)**:
  - `altFoldStep` (`f 1 = -1`, `1` elsewhere): satisfies `∀ i, f i = 1 ∨ f i = -1`, gives `altFoldStep_discrepancy_one : 3 * (genGSeq altFoldStep 1 : ℤ) - 2 = -2` (counterexample to the universal lower bound `0 ≤ 3 * genGSeq f n - 2 * n` in `not_genGSeq_bounds_universal`), and gives `altFoldStep_wSeq_two_ne : genWSeq altFoldStep (2 * 1) ≠ genWSeq altFoldStep (2 * 1 - 1) + genWSeq altFoldStep 1 % 2`.
  - `altFoldPair` (`f 1 = f 2 = -1`, `1` elsewhere): satisfies `∀ i, f i = 1 ∨ f i = -1` and achieves `altFoldPair_discrepancy_two : 3 * (genGSeq altFoldPair 2 : ℤ) - 2 * 2 = -4`.
  - `altFoldThird` (`f 2 = -1`, `1` elsewhere): satisfies `altFoldThird 0 = altFoldThird 1 = 1` yet fails OEIS A091960 at `n = 2` (`altFoldThird_wSeq_four_ne : genWSeq altFoldThird 4 ≠ genWSeq altFoldThird 3 + genWSeq altFoldThird 2 % 2`, `4 ≠ 3`).
- **Adjusted formulations (`GeneralPaperfolding.lean`)**:
  - For every `f : ℕ → {-1, 1}` with `f 0 = f 1`, `0 ≤ 3 * genGSeq f n - 2 * n ≤ 4` holds for all `n` (`genGSeq_bounds_of_eq`).
  - For every `f : ℕ → {-1, 1}` with `f 0 ≠ f 1`, `-4 ≤ 3 * genGSeq f n - 2 * n ≤ 0` holds for all `n` (`genGSeq_bounds_of_ne`), with `-4` attained by `altFoldPair`.
  - Uniformly over all `f : ℕ → {-1, 1}`, `-4 ≤ 3 * genGSeq f n - 2 * n ≤ 4` (`genGSeq_bounds`), so the asymptotic density `lim_{n → ∞} genGSeq f n / n = 2 / 3` (`genGSeq_tendsto`) remains valid for every paperfolding sequence.
  - The odd-index identity `genWSeq f (2 * n + 1) = genWSeq f (2 * n) + 1` (`genWSeq_two_mul_add_one`) and even-index step bounds `genWSeq f (2 * n - 1) ≤ genWSeq f (2 * n) ≤ genWSeq f (2 * n - 1) + 1` (`genWSeq_two_mul_bounds`) hold for every `f : ℕ → {-1, 1}` and `n ≥ 1`.

## Source & Attribution

- **Title**: *Cloitre's Self-Generating Sequence*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2025 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00784 (`arXiv:2501.00784v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled mathematical definitions, constructions, sequences, finite automata, Table 1 evaluations, main proofs, and Section 7 extensions in `cloitre.tex` (`arXiv:2501.00784v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s. In Section 7, this includes all remaining general paperfolding sequence analogues (`genSPrime` through `genHSeq`), the run-length theorem `genRSeq f n ∈ {1, 2, 4}`, alternating run-sum formulas for `genSigmaSeq`, the explicit non-self-generation witness `altFoldThird`, and the `14` single universal multi-track finite automata (`universal_table1_infinite_prefix` and `universal_table1_finite_word`) computing every Table 1 analogue and `genWSeq` across all finite unfolding instruction words.

Two mathematical discrepancies identified in the source preprint are documented in `## Formalization Notes` with compiling counterexamples and sharp proved repairs:
1. **Section 4 (`ep1`–`ep6` verification criterion)**: strict inequality `t < y` in `ep5` omits checking the endpoint `d'_y` when a run has length `2` (for example, skipping `e'_4 = 5`), repaired by changing `t < y` to `t ≤ y`.
2. **Section 7 (general paperfolding sequences)**: the claim that Theorem 1 (`0 ≤ 3 g_n - 2 n ≤ 4`) and all earlier results extend unchanged to arbitrary unfolding sequences fails when `f 0 ≠ f 1` (`3 g_n - 2 n` ranges in `[-4, 0]`, giving uniform sharp bounds `-4 ≤ 3 g_n - 2 n ≤ 4` while preserving density `2 / 3`), and the OEIS A091960 recurrence for `w_n` can fail both when `f 0 ≠ f 1` and when `f 0 = f 1` (`f 2 ≠ f 1`).

### Automaton Diagrams and States

- **Kernel DFAOs (Figures 1, 2, 3, 5)**: `autQ` (4 states), `autD` (12 states), `autDP` (9 states), and `autB` (22 states) match the transitions of Figures 1–3 and 5 state-for-state. In Figure 5 (`B.pdf`), the all-zero states `{0, 1, 3, 7, 13}` output `1` from the Walnut specification `$b(0, 1)`; `autB` assigns output `0` on those states to match `bSeq 0 = 0` (`InfiniteWord.runLength dPrime 0 = 0`) and agrees identically with Figure 5 on all positive indices `n ≥ 1`.
- **Synchronized DFAs (Figures 4, 6, 7 and `w_n`)**: `dfaEP` (20 states, dead state `11`), `dfaE` (31 states, dead state `6`), `dfaG` (17 states, dead state `12`), and `dfaW` (19 states, dead state `15`) represent complete transition functions including explicit dead states (omitted in Figures 4, 6, and 7) and are certified equivalent on all binary words `w : List (Fin 2 × Fin 2)` to the graph predicates of `ePrime`, `eSeq`, `gSeq`, and `wSeq`.

## Module Map

- [Papers/arxiv_2501_00784.lean](Papers/arxiv_2501_00784/): top-level module importing and exporting the complete paper formalization.
- [Paperfolding.lean](Papers/arxiv_2501_00784/Paperfolding.lean): Section 2 finite paperfolding words `paperfoldingWord` (Equation `(1)`), prefix monotonicity, `2`-adic indexing formula, infinite paperfolding sequences `infPaperfolding`, uncountability `not_countable_infPaperfolding`, regular sequences `regPaperfolding` and `regQ` (on `TauCeti.higherPaperfolding 1`), and general `{0, 1}` sequences `genQ`.
- [RunDecomposition.lean](Papers/arxiv_2501_00784/RunDecomposition.lean): Section 3 sequence hierarchy (`dSeq`, `dPrime`, `ePrime`, `sPrime`, `bSeq`, `eSeq`, `sSeq`, `rSeq`, `sigmaSeq`, `gSeq`, `hSeq`, `epsSeq`) on `InfiniteWord`, closed-form `3`-run and `6`-run decompositions, self-generation identity `sigmaSeq n = 2 * bSeq n`, closed-form prefix count `gSeq`, and exact Table 1 verification (`table1_values`).
- [CloitreDensity.lean](Papers/arxiv_2501_00784/CloitreDensity.lean): Section 1 characterization `IsCloitreSeq` and uniqueness (`existsUnique_isCloitreSeq`, `bSeq_eq_cloitreSeq`), Section 5 Theorem 1 (`theorem_one_bounds`, `theorem_one_nat_bounds`, `theorem_one_tendsto`, `cloitre_theorem_one_bounds`, `cloitre_theorem_one_tendsto`), and Section 6 inverse sequence `wSeq` and OEIS A091960 characterization (`wSeq_two_mul`, `wSeq_two_mul_add_one`, `existsUnique_a091960`).
- [GeneralPaperfolding.lean](Papers/arxiv_2501_00784/GeneralPaperfolding.lean): Section 7 universal `5`-state multi-track DFAO (`genQDFAO`), arbitrary-unfolding sequence hierarchy (`genD`, `genDPrime`, `genEPrime`, `genBSeq`, `genGSeq`, `genWSeq`), sharp regime bounds (`genGSeq_bounds_of_eq`, `genGSeq_bounds_of_ne`, `genGSeq_bounds`, `genGSeq_tendsto`), and counterexamples (`altFoldStep`, `altFoldPair`, `altFoldThird`).
- [GeneralPaperfoldingRuns.lean](Papers/arxiv_2501_00784/GeneralPaperfoldingRuns.lean): remaining Section 7 sequence analogues (`genSPrime`, `genESeq`, `genSSeq`, `genRSeq`, `genSigmaSeq`, `genHSeq`), block formula `genESeq_eq_block`, run-length membership `genRSeq_mem_one_two_four`, alternating run sums (`genSigmaSeq_odd_of_eq`..`genSigmaSeq_even_of_ne`), non-self-generation witness `altFoldThird_sigmaSeq_one_ne`, and sharp bounds `genHSeq_bounds`.
- [AutomataEngine.lean](Papers/arxiv_2501_00784/AutomataEngine.lean): shared `QLinear` and `QLinearSeq` verification engine (`dfaoOk`, `dfaOk`, `qlinear12_of_mod3`, `isSynchronizedSeq_of_succ`).
- [KernelAutomata.lean](Papers/arxiv_2501_00784/KernelAutomata.lean): explicit `2`-kernel DFAOs `autQ`, `autD`, `autDP`, `autB` and `TauCeti.IsAutomatic 2` proofs.
- [SynchronizedAutomata.lean](Papers/arxiv_2501_00784/SynchronizedAutomata.lean): explicit `2`-synchronized DFAs `dfaEP`, `dfaE`, `dfaG`, `dfaW` (`Computability.IsSynchronizedSeq 2`), closures for `sPrime`, `sSeq`, `rSeq`, and `sigmaSeq`, Section 5 Walnut checks (`gSeq_eq_pred_iff_bSeq_eq_two`, `dfaG_step_eq_pred_iff_autB_eq_two`, `dfaG_accepts_bounds`), and the Section 4 `ep1`–`ep6` formalization note (`ShallitEPChecks`, `epCounterexample`, `RepairedEPChecks`).
- [MultiTrackEngine.lean](Papers/arxiv_2501_00784/MultiTrackEngine.lean): shared Section 7 multi-track finite-automaton engine (`ofFoldBits`, `zipMulti`, `HasMultiTrackDFA`, linear arithmetic, bounded quantifiers, `dfaQShift3Succ` for `genEps`, and universal DFAO/DFA extraction).
- [UniversalAutomata.lean](Papers/arxiv_2501_00784/UniversalAutomata.lean): universal multi-track DFAOs (`universal_dfao_infPaperfolding`, `universal_dfao_genQ`, `universal_dfao_genD`, `universal_dfao_genDPrime`, `universal_dfao_genBSeq`) and synchronized DFAs (`universal_dfa_genEPrime`, `universal_dfa_genSPrime`, `universal_dfa_genESeq`, `universal_dfa_genSSeq`).
- [UniversalRunAutomata.lean](Papers/arxiv_2501_00784/UniversalRunAutomata.lean): remaining universal multi-track DFAOs (`universal_dfao_genRSeq`, `universal_dfao_genSigmaSeq`, `universal_dfao_genHSeq`), synchronized DFAs (`universal_dfa_genGSeq`, `universal_dfa_genWSeq`), and the combined `14`-automaton Section 7 theorems (`universal_table1_infinite_prefix`, `universal_table1_finite_word`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, scoped `lake exe module-system`, and `lake exe axioms --module`.
