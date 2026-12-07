# Formalization of `arXiv:2507.06896`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Example 1 (Section 3, `samplepaper.tex:160-162, 172, 185`, `arXiv:2507.06896`)

- **Compiled claim**: With `u_n = (f_R)^n g (f_L)^n` and `w_n = u_1 ... u_n` for `n ≥ 1`, the rule distribution `θ = ... w_3 w_2 w_1 w_2 w_3 ...` is stated to be spatially recurrent (`samplepaper.tex:162`, repeated at lines `172` and `185`, `arXiv:2507.06896`).
- **Note**: Expanding each `w_n = u_1 ... u_n` gives `... (u_1 u_2 u_3)(u_1 u_2)(u_1)(u_1 u_2)(u_1 u_2 u_3) ...`. Since `f_L`, `f_R`, `g` are pairwise distinct, every occurrence of `g` is the center of a `u_k` block (`k ≥ 1`); inside any `u_k` with `k ≥ 2`, `g` is followed two cells to the right by `f_L`, while the leading `u_1` of every `w_m` with `m ≥ 2` is followed immediately by `u_2` (which places `f_R` three cells to the right of `u_1`'s center). Hence the finite pattern `(g, *, f_R, g)` occurs uniquely across the central `w_1 w_2` boundary, so the literal `θ` is not spatially recurrent under any origin alignment.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2507_06896.literal_example1_not_recurrent` (defined on `Papers.arxiv_2507_06896.literalEx1Dist` in `Papers/arxiv_2507_06896/ReversibilityExample.lean`) proves strictly under standard Lean axioms that the literal distribution `... w_3 w_2 w_1 w_2 w_3 ...` takes values in `exRuleSet = {f_L, f_R, g}` yet satisfies `¬ IsSpatiallyRecurrent (intShift m literalEx1Dist)` for every `m : ℤ`.
  - `Papers.arxiv_2507_06896.example_recurrent_bijective_not_reversible` gives a repaired construction over the exact same rule set `{f_L, f_R, g}` using the Toeplitz-like 5-block symmetric recursion `v_0 = u_1`, `v_{n+1} = v_n u_{n+2} v_n u_{n+2} v_n`, which preserves bijectivity and non-reversibility while making the rule distribution spatially recurrent.

### 2. Definition of Positive Expansivity (Section 6, `samplepaper.tex:643`, `arXiv:2507.06896`)

- **Compiled claim**: Definition 17 defines `H_θ` to be positively expansive when there exists a finite domain `E ⊆ ℤ` such that for any distinct `c, e ∈ Σ^ℤ`, there exists `n ∈ ℤ_+` (`0 < n`) with `H_θ^n(e) ∉ Cyl(H_θ^n(c), E)` (`samplepaper.tex:643`, `arXiv:2507.06896`). In Theorem 7's proof, the positive expansivity branch asserts `"If H_θ is positively expansive, it is clearly sensitive by definition"` (`samplepaper.tex:699`), while `"If n ≥ 0 the proof is complete"` (`samplepaper.tex:701`) sits inside the two-sided expansivity (`n ∈ ℤ`) branch.
- **Note**: Requiring `n > 0` makes positive expansivity impossible for every nontrivial finite alphabet `Σ`: forcing separation at some `n ≥ 1` makes `H_θ` injective, so the one-sided itinerary map `c ↦ (H_θ^{m+1}(c)|_E)_{m ≥ 0}` embeds the infinite compact space `Σ^ℤ` into a compact one-sided subshift with injective left shift, which forces finiteness and contradicts `|Σ| ≥ 2`. It also excludes standard positively expansive 1D CAs such as the binary XOR rule `f(a,b,c) = a ⊕ c` over `ZMod 2` (for which `H(0^∞) = H(1^∞) = 0^∞`). With `n : ℕ` (`0 ≤ n`), Theorem 7 (`samplepaper.tex:699`) holds because picking `e ∈ Cyl(c, D ∪ E)` with `e ≠ c` forces `n > 0`.
- **Lean 4 counterexamples and formalization**:
  - `Papers.arxiv_2507_06896.xor_not_strictlyPositivelyExpansive` (`Papers/arxiv_2507_06896/ExpansivityWitness.lean`) proves strictly under standard Lean axioms that the uniform binary XOR rule over `ZMod 2` fails the literal `0 < n` variant of Definition 17.
  - `Papers.arxiv_2507_06896.not_strictlyPositivelyExpansive_of_finite_nontrivial` (`Papers/arxiv_2507_06896/ExpansivityWitness.lean`) proves strictly under standard Lean axioms that for every finite nontrivial state set `S` and every 1D NUCA `θ`, no finite window `E` satisfies the literal `0 < n` condition.
  - `Papers.arxiv_2507_06896.IsPositivelyExpansive` quantifies over `n : ℕ` (`0 ≤ n`), matching standard symbolic dynamics (`PaperLib.Dynamics.Topological.Expansivity`). Both `Papers.arxiv_2507_06896.isSensitive_of_isPositivelyExpansive` and the binary XOR non-vacuity witness `Papers.arxiv_2507_06896.xor_isPositivelyExpansive_witness` hold on this definition under standard Lean axioms.

## Source & Attribution

- **Title**: *Reversibility, balance and expansivity of non-uniform cellular automata*
- **Author(s)**: Katariina Paturi
- **Copyright**: Copyright © 2025 Katariina Paturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06896 (`arXiv:2507.06896v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100%** of the compiled definitions, examples, lemmas, and theorems in Sections 2–6 of `samplepaper.tex` (`arXiv:2507.06896`), verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In particular, the cited external ingredients used in Section 3—surjectivity of spatially recurrent injective 1D NUCA (Garden of Eden) and compactness/sliding-window extraction for stably injective bijective 1D NUCA—are proved directly in Lean from Mathlib and `PaperLib.Dynamics.CellularAutomaton.Basic`.

Standing formalization conventions:
- Local rule radii are typed as `r : ℕ`, naturally encompassing `r = 0` as well as positive radii.
- Spatial recurrence `IsSpatiallyRecurrent` quantifies over finite domains `D : Finset ℤ` via nonzero translates `k ≠ 0` (which coincides with `D + k ≠ D` on nonempty finite domains while remaining consistent at `D = ∅`).
- Positive expansivity `IsPositivelyExpansive` quantifies over `n : ℕ` (`0 ≤ n`), consistent with standard symbolic dynamics, so positively expansive CAs (such as binary XOR) are non-vacuously included (`Papers.arxiv_2507_06896.not_strictlyPositivelyExpansive_of_finite_nontrivial` proves the literal `0 < n` variant fails for every nontrivial finite alphabet).
- Sensitivity of expansive and positively expansive NUCA (`isSensitive_of_isExpansive_or_isPositivelyExpansive`) includes the standard nontrivial-alphabet hypothesis `[Nontrivial S]` (`|Σ| ≥ 2`), as sensitivity fails vacuously on one-state alphabets.
- **Example 1 (`## Formalization Notes`)**: In Section 3 (`samplepaper.tex:160-162, 172, 185`, `arXiv:2507.06896`), the literal rule distribution `θ = ... w_3 w_2 w_1 w_2 w_3 ...` (`w_n = u_1 ... u_n`) fails spatial recurrence (`Papers.arxiv_2507_06896.literal_example1_not_recurrent`); `Papers.arxiv_2507_06896.example_recurrent_bijective_not_reversible` repairs this over the same rule set `{f_L, f_R, g}` via a Toeplitz-like block arrangement.

## Module Overview

- [`Papers/arxiv_2507_06896.lean`](Papers/arxiv_2507_06896/): Root module re-exporting all formalization submodules.
- [`Defs.lean`](Papers/arxiv_2507_06896/Defs.lean): Foundational definitions for 1D NUCA over `ℤ` (`LocalRule`, `GradedLocalRule`, `RuleSet`, `globalTransition`, `cellNeighborhood`, `domainNeighborhood`, `leftShift`, `rightShift`, `IsTranslatedCopy`, `IsSpatiallyRecurrent`, `IsUniformlyRecurrent`, `IsReversible`, `orbit`, `orbitClosure`, `IsStablyInjective`, `AreIdenticalRules`, `localTransition`, `IsBalanced`, `cylinder`, `IsEquicontinuityPoint`, `equicontinuityPoints`, `IsEquicontinuous`, `IsAlmostEquicontinuous`, `IsSensitive`, `IsPositivelyExpansive`, `IsExpansive`, `IsTemporallyRecurrent`).
- [`ReversibilityExample.lean`](Papers/arxiv_2507_06896/ReversibilityExample.lean): Section 3 Example 1: disproof of spatial recurrence for the literal `... w_3 w_2 w_1 w_2 w_3 ...` distribution (`literal_example1_not_recurrent`) and repaired spatially recurrent, bijective, non-reversible 1D NUCA over `ZMod 2` (`example_recurrent_bijective_not_reversible`).
- [`ReversibilityBase.lean`](Papers/arxiv_2507_06896/ReversibilityBase.lean): Section 3 Theorem 2 (`unif_revers_unif`).
- [`ReversibilityCopies.lean`](Papers/arxiv_2507_06896/ReversibilityCopies.lean): Counting and disjoint spatial-copy helper lemmas (`nat_pow_sub_one_bound`, `exists_disjoint_rule_copies`).
- [`ReversibilitySurj.lean`](Papers/arxiv_2507_06896/ReversibilitySurj.lean): 1D Garden-of-Eden surjectivity (`surjective_of_recurrent_of_injective`).
- [`Reversibility.lean`](Papers/arxiv_2507_06896/Reversibility.lean): Section 3 Lemma 1 (`lemma_inj`) and Theorem 1 (`unif_revers_fin`), re-exporting `ReversibilityBase` and `ReversibilitySurj`.
- [`ReversibilityWitness.lean`](Papers/arxiv_2507_06896/ReversibilityWitness.lean): Unconditional joint-hypothesis witness for Section 3 (`alternatingFlip_isUniformlyRecurrent_witness`).
- [`BalanceExample.lean`](Papers/arxiv_2507_06896/BalanceExample.lean): Section 4 Example 2 (`example_surjective_not_balanced`) and Lemma 2 (`ineq2`, `ineq2_nat`).
- [`Balance.lean`](Papers/arxiv_2507_06896/Balance.lean): Section 4 main results: Theorem 3 (`balanced_of_recurrent_of_surjective`) and Theorem 4 (`bij_bal`).
- [`Equicontinuity.lean`](Papers/arxiv_2507_06896/Equicontinuity.lean): Section 5 counterexamples to the 1D CA dichotomy: Theorem 5 (`equicounter`) and Theorem 6 (`equicounter2`).
- [`ExpansivityProjective.lean`](Papers/arxiv_2507_06896/ExpansivityProjective.lean): Finite-dimensional uniform projective measure family (`uniformFinsetMeasure`, `isProjectiveMeasureFamily_uniformFinsetMeasure`).
- [`ExpansivityMeasure.lean`](Papers/arxiv_2507_06896/ExpansivityMeasure.lean): Section 6 uniform Bernoulli product measure (`uniformConfigMeasure`, `IsMeasureInvariant`, `uniformConfigMeasure_cylinder`).
- [`ExpansivityInvariance.lean`](Papers/arxiv_2507_06896/ExpansivityInvariance.lean): Section 6 Lemma 3 (`measurePreserving_uniformConfigMeasure`).
- [`ExpansivityRecurrence.lean`](Papers/arxiv_2507_06896/ExpansivityRecurrence.lean): Section 6 Lemma 4 (`dense_isTemporallyRecurrent`, `poincare`).
- [`Expansivity.lean`](Papers/arxiv_2507_06896/Expansivity.lean): Section 6 Theorem 7 (`isSensitive_of_isPositivelyExpansive`, `isSensitive_of_isExpansive`, `isSensitive_of_isExpansive_or_isPositivelyExpansive`).
- [`ExpansivityWitness.lean`](Papers/arxiv_2507_06896/ExpansivityWitness.lean): Concrete binary non-vacuity witnesses and `0 < n` Definition 17 disproofs for Section 6 (`leftShift_isExpansive_witness`, `xor_isPositivelyExpansive_witness`, `xor_not_strictlyPositivelyExpansive`, `not_strictlyPositivelyExpansive_of_finite_nontrivial`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_06896'
lake exe axioms --module 'Papers.arxiv_2507_06896'
```
